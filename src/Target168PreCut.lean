import Target168PreTriple
import Target168PreMean
import Target168PeriodFrontTails

/- Exact function-level projection of formal/Target168PeriodFrontPoisson.lean,
through progression_hasSum. The later class DFT imports a different 186 slice. -/
noncomputable section
open Finset Filter Asymptotics
open scoped SchwartzMap FourierTransform ContDiff
namespace PrimeGap37.PrePoisson.AxisSource
open PrimeGap37.MovingFarey

def sample (q : ℕ) (N : ℝ) (F : 𝓢(ℝ,ℂ)) (k : ℤ) :=
  ((N/(q:ℝ):ℝ):ℂ)*(𝓕 F) ((k:ℝ)*N/q)

def progression (q : ℕ) [NeZero q] (N : ℝ) (F : 𝓢(ℝ,ℂ)) (r : ZMod q) :=
  ∑' j : ℤ, F (((r.val:ℝ)+q*(j:ℝ))/N)

theorem wave_std {q : ℕ} [NeZero q] (r : ZMod q) (k : ℤ) :
    wave ((k:ℝ)*(r.val/(q:ℝ)))=ZMod.stdAddChar (r*(k:ZMod q)) := by
  have hr : r*(k:ZMod q) = (((r.val:ℤ)*k:ℤ):ZMod q) := by simp
  rw [hr,ZMod.stdAddChar_coe,wave,Real.fourierChar_apply]
  push_cast
  congr 1
  ring

theorem converted {q : ℕ} [NeZero q] {N : ℝ} (hn : 0<N) (F : 𝓢(ℝ,ℂ)) (k : ℤ) :
    𝓕 (input F (q/N) 0) (k:ℝ) = sample q N F k := by
  have hq : (0:ℝ)<q := Nat.cast_pos.mpr (NeZero.pos q)
  rw [input_fourier F (div_pos hq hn),sub_zero,inv_div,div_div_eq_mul_div,
    Complex.real_smul,sample,SchwartzMap.fourier_coe]

theorem summable_sample (q : ℕ) [NeZero q] {N : ℝ} (hn : 0<N)
    (F : 𝓢(ℝ,ℂ)) (hf : HasCompactSupport F) :
    Summable (sample q N F) := by
  have hq : (0:ℝ)<q := Nat.cast_pos.mpr (NeZero.pos q)
  let G := (input_compact F hf (div_pos hq hn).ne' 0).toSchwartzMap
    (input_smooth F (F.smooth ⊤) _ _)
  have hs : Summable (fun k : ℤ => (𝓕 G) (k:ℝ)) := summable_of_isBigO
    (Real.summable_abs_int_rpow one_lt_two)
    (((𝓕 G).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
  refine hs.congr fun k => ?_
  rw [SchwartzMap.fourier_coe]
  exact converted hn F k

theorem progression_hasSum (q : ℕ) [NeZero q] {N : ℝ} (hn : 0<N)
    (F : 𝓢(ℝ,ℂ)) (hf : HasCompactSupport F) (r : ZMod q) :
    HasSum (fun k : ℤ => sample q N F k * ZMod.stdAddChar (r*(k:ZMod q)))
      (progression q N F r) := by
  have hq : (0:ℝ)<q := Nat.cast_pos.mpr (NeZero.pos q)
  have hs : Summable (fun k : ℤ => sample q N F k * ZMod.stdAddChar (r*(k:ZMod q))) := by
    refine Summable.of_norm_bounded (summable_sample q hn F hf).norm (fun k => ?_)
    rw [norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]
  have hp := scaled_poisson F hf (F.smooth ⊤) (div_pos hq hn) 0 (r.val/q:ℝ)
  have hval : progression q N F r =
      ∑' k : ℤ, sample q N F k * ZMod.stdAddChar (r*(k:ZMod q)) := by
    refine Eq.trans ?_ (Eq.trans hp ?_)
    · refine tsum_congr fun j => ?_
      rw [zero_mul,show wave 0=1 by simpa using wave_integer 0,one_mul]
      congr 1
      field_simp
    · refine tsum_congr fun k => ?_
      rw [wave_std,← input_fourier F (div_pos hq hn),converted hn F]
  rw [hval]
  exact hs.hasSum

end PrimeGap37.PrePoisson.AxisSource
end

/-! rough_initial §2. The cut is Q*x^(ε/2)/N with Q≤q<2Q.
Preserve q in the additive character and Q in the frequency support. -/
open Finset
open scoped Classical FourierTransform SchwartzMap
noncomputable section
namespace PrimeGap37.PrePoisson
open RoughInitial ExtV PeriodFront.Window AxisSource
variable {q : ℕ} [NeZero q]

def tailCost (F : 𝓢(ℝ,ℂ)) (J : ℕ) (q : ℕ) (N T : ℝ) :=
  (N / q) * (tailCap F J ((q:ℝ)/N) T * ∑' k : ℤ, 1/(k:ℝ)^2)

theorem axis_cut (F : 𝓢(ℝ,ℂ)) (hc : HasCompactSupport F) (J : ℕ)
    {N T L : ℝ} (hn : 0 < N) (ht : 0 < T) (hcut : T*(q/N) ≤ L) (u : Root q) :
    ‖lattice F N u - low (𝓕 F : 𝓢(ℝ,ℂ)) N L u‖ ≤ tailCost F J q N T := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let S := insert (0:ℤ) (freqBox L)
  let f := fun k : ℤ => sample q N F k * ZMod.stdAddChar ((u:ZMod q)*(k:ZMod q))
  have hsum : HasSum (fun k => if k ∈ S then f k else 0) (∑ k ∈ S, f k) := by
    have he : (∑ k ∈ S, f k) = ∑ k ∈ S, if k ∈ S then f k else 0 :=
      sum_congr rfl fun k hk => (ite_eq_left hk).symm
    rw [he]
    exact hasSum_sum_of_ne_finset_zero fun k hk => ite_eq_right hk
  have he : low (𝓕 F : 𝓢(ℝ,ℂ)) N L u = ∑ k ∈ S, f k := by
    unfold low partialAxis
    refine sum_congr rfl fun k _ => ?_
    dsimp only [mode,axisWeight,RoughInitial.phase,f,sample]
    rw [Complex.ofReal_div, Complex.ofReal_natCast,mul_comm (u : ZMod q)]
  rw [he]
  have hall := (progression_hasSum q hn F hc (u : ZMod q)).sub hsum
  obtain ⟨hts,hpr⟩ := tail_price F J (div_pos hq hn) ht
  apply le_trans _ (mul_le_mul_of_nonneg_left hpr (div_nonneg hn.le hq.le))
  refine hall.norm_le_of_bounded (hts.hasSum.mul_left (N/q)) ?_
  intro k
  change ‖f k - (if k∈S then f k else 0)‖ ≤ (N/q)*truncError F (q/N) T k
  by_cases hk : k ∈ S
  · rw [ite_eq_left hk,sub_self,norm_zero]
    unfold truncError
    split <;> positivity
  · have hz : k ≠ 0 := fun e => hk (e.symm ▸ mem_insert_self _ _)
    have hu : T*(q/N) < |(k:ℝ)| := by
      apply lt_of_le_of_lt hcut
      exact lt_of_not_ge fun h => hk (mem_insert_of_mem (mem_freqBox.mpr ⟨hz,
        by simpa using h⟩))
    rw [ite_eq_right hk,sub_zero,truncError,ite_eq_left hu,div_div_eq_mul_div]
    unfold f sample
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]

theorem dyadic_cut (F : 𝓢(ℝ,ℂ)) (hc : HasCompactSupport F) (J : ℕ)
    (q : ℕ+) {N t : ℝ} (hn : 0 < N) (ht : 0 < t) (u : Root q.val) :
    ‖lattice F N u - low (𝓕 F : 𝓢(ℝ,ℂ)) N (t * scale q/N) u‖ ≤ tailCost F J q.val N (t/2) := by
  apply axis_cut F hc J hn (by positivity)
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  gcongr
  have hh := (in_band q).2
  nlinarith

#print axioms axis_cut
#print axioms dyadic_cut
end PrimeGap37.PrePoisson
end

import Target168PeriodFrontPhysical
import Target168MovingPoisson

/-! target168_periodfront_bilinear.md §§3, 5, 10.
The same compact Schwartz progression formula for both original Poisson steps. -/
noncomputable section
open Finset Filter Asymptotics
open scoped SchwartzMap FourierTransform ContDiff
namespace PrimeGap37.PeriodFront.Window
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

theorem class_hasSum {C L : ℕ} [NeZero C] [NeZero L] {N : ℝ} (hn : 0<N)
    (F : 𝓢(ℝ,ℂ)) (hf : HasCompactSupport F) (n₀ : ZMod C) (f : PrimeData) :
    HasSum (fun k : ℤ => sample (C*L) N F k * class_dft L n₀ f k)
      (∑ r : ZMod (C*L), if reduced C r=n₀ then mask L f r*progression (C*L) N F r
                            else 0) := by
  let weight (r : ZMod (C*L)) := if reduced C r=n₀ then mask L f r else 0
  have hp := hasSum_sum (s:=univ) (fun r (_ : r ∈ (univ : Finset (ZMod (C*L)))) =>
    (progression_hasSum (C*L) hn F hf r).mul_left (weight r))
  have hleft : (fun k : ℤ => sample (C*L) N F k * class_dft L n₀ f k) =
      (fun k : ℤ => ∑ r : ZMod (C*L),
        weight r * (sample (C*L) N F k * ZMod.stdAddChar (r*(k:ZMod (C*L))))) := by
    funext k
    rw [class_dft,mul_sum]
    refine sum_congr rfl fun r _ => ?_
    unfold weight
    split <;> ring
  rw [hleft]
  simpa only [weight,ite_mul,zero_mul] using hp

theorem physical_hasSum {M d c e E : ℕ} [NeZero (c*e)] [NeZero (M*d)]
    {N : ℝ} (hn : 0<N) (χ : 𝓢(ℝ,ℂ)) (hf : HasCompactSupport χ)
    (n₀ : ZMod (c*e)) (A ρ : Points) (B : ℤ) :
    HasSum (fun k : ℤ =>
      ((N:ℂ)/(((c*e:ℕ):ℂ)*(Real.sqrt (M*d:ℕ):ℂ))) *
        (𝓕 χ) ((k:ℝ)*N/(c*e*(M*d):ℕ)) * completed M d c e E n₀ A ρ B k)
      (∑ r : ZMod (c*e*(M*d)), if reduced (c*e) r=n₀ then
       mask (M*d) (polar (M*d) d c E A ρ B) r*progression (c*e*(M*d)) N χ r else 0) := by
  have hp := class_hasSum (L:=M*d) hn χ hf n₀ (polar (M*d) d c E A ρ B)
  have hL : (0:ℝ)<(M*d:ℕ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hs : (Real.sqrt (M*d:ℕ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hL).ne'
  have he : (((c*e:ℕ):ℂ))≠0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hsq : ((Real.sqrt (M*d:ℕ)):ℂ)^2=((M*d:ℕ):ℂ) := by
    exact_mod_cast Real.sq_sqrt hL.le
  refine hp.congr_fun fun k => ?_
  rw [completed,dite_eq_left (NeZero.ne (M*d)),sample,Complex.ofReal_div,Complex.ofReal_natCast,
    show ((c*e*(M*d):ℕ):ℂ)=((c*e:ℕ):ℂ)*((M*d:ℕ):ℂ) by rw [Nat.cast_mul],←hsq]
  field_simp

#print axioms wave_std
#print axioms converted
#print axioms summable_sample
#print axioms progression_hasSum
#print axioms class_hasSum
#print axioms physical_hasSum
#print axioms PrimeGap37.MovingFarey.scaled_poisson
end PrimeGap37.PeriodFront.Window



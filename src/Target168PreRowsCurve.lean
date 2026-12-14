import Target168PreThreeAxis
/-! PrimeGap186, sifted_short_geometric_profiles, projected in
Target168PreThreeSource. This keeps the profile at Θ=1+1/R for every j. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical SchwartzMap ContDiff FourierTransform
namespace PrimeGap37.PreCurve
open PreThree PrePoisson
open scoped NNReal
set_option maxHeartbeats 3000000


theorem derivative_caps :
    ∃ B : ℕ → ℝ, (∀ l, 0 < B l) ∧
      ∀ (R : ℕ) (hR : 1 ≤ R) (k l : ℕ), SchwartzMap.seminorm ℝ k l (shaped hR) ≤
        2^k * B l * (R:ℝ)^l := by
  obtain ⟨B,hB,hm⟩ := PrimeGap186.sifted_short_geometric_profiles
  refine ⟨B,hB,?_⟩
  intro R hR k l
  have hp := theta_range hR
  have he := (hm _ hp.1 hp.2).2.2.2
  have h0 := hB l
  refine SchwartzMap.seminorm_le_bound' ℝ k l _ (by positivity) ?_
  intro d
  change |d|^k * ‖iteratedDeriv l (curve R) d‖ ≤ _
  by_cases h : |d| ≤ 2
  · have hv : ‖iteratedDeriv l (curve R) d‖ ≤ B l / (theta R-1)^l := he l d
    rw [theta,add_sub_cancel_left,one_div,inv_pow,div_inv_eq_mul] at hv
    exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg d) h k) hv
      (norm_nonneg _) (by positivity)).trans_eq (mul_assoc _ _ _).symm
  have heq : curve R =ᶠ[nhds d] (fun _ => (0:ℂ)) := by
    filter_upwards [(continuous_abs.continuousAt (x:=d)).eventually
      (lt_mem_nhds (not_le.mp h))] with y hy
    by_contra hn
    have h' : y ∈ Function.support (curve R) := hn
    rw [(curve_smooth hR).2] at h'
    have hy' := lt_trans (inv_pos.mpr (zero_lt_one.trans hp.1)) h'.1
    exact (not_le.mpr (show 2 < |y| from hy)) (by rw [abs_of_pos hy'];exact h'.2.le.trans hp.2)
  rw [heq.iteratedDeriv_eq]
  simp
  positivity


theorem fourier_caps (k l : ℕ) :
    ∃ (D : ℝ) (d : ℕ), 0 ≤ D ∧ ∀ (R : ℕ) (hR : 1 ≤ R),
      SchwartzMap.seminorm ℝ k l (𝓕 (shaped hR)) ≤ D * (R:ℝ)^d := by
  let p := schwartzSeminormFamily ℝ ℝ ℂ
  let L : 𝓢(ℝ,ℂ) →L[ℝ] 𝓢(ℝ,ℂ) := SchwartzMap.fourierTransformCLM ℝ
  let q := (p (k,l)).comp L.toLinearMap
  have hq : Continuous q :=
    ((schwartz_withSeminorms ℝ ℝ ℂ).continuous_seminorm (k,l)).comp L.continuous
  obtain ⟨s,C,_,hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ ℝ ℂ) q hq
  obtain ⟨B,hB,h⟩ := derivative_caps
  let a := fun i : ℕ × ℕ => (2:ℝ)^i.1 * B i.2
  let D := ∑ i ∈ s, a i
  have ha (i : ℕ × ℕ) : 0 ≤ a i := mul_nonneg (by positivity) (hB _).le
  have hd : 0 ≤ D := sum_nonneg fun i _ => ha i
  refine ⟨C*D,s.sup Prod.snd,mul_nonneg C.property hd,?_⟩
  intro R hR
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have he := Seminorm.le_def.mp hC (shaped hR)
  rw [smul_apply,NNReal.smul_def,smul_eq_mul,Seminorm.finset_sup_apply] at he
  refine (show SchwartzMap.seminorm ℝ k l (𝓕 (shaped hR)) ≤ _ from he).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ C.property
  have hn : 0 ≤ D * (R:ℝ)^(s.sup Prod.snd) := by positivity
  refine NNReal.coe_le_coe.mpr (show _ ≤ (⟨_,hn⟩:ℝ≥0) from ?_)
  apply Finset.sup_le (α:=ℝ≥0)
  intro i hi
  apply NNReal.coe_le_coe.mp
  change SchwartzMap.seminorm ℝ i.1 i.2 (shaped hR) ≤ D * (R:ℝ)^(s.sup Prod.snd)
  have hi' : i.2 ≤ s.sup Prod.snd := Finset.le_sup (f:=Prod.snd) hi
  exact (h R hR i.1 i.2).trans (mul_le_mul
    (show a i ≤ D from single_le_sum (f:=a) (fun k _ => ha k) hi)
    (pow_le_pow_right₀ hR' hi') (by positivity) hd)

theorem curve_log (k l e : ℕ) :
    ∃ B : ℕ, ∀ᶠ X : ℕ in atTop, ∀ (j R : ℕ) (hR : 1 ≤ R),
      (R:ℝ) ≤ Real.log X ^ e →
      SchwartzMap.seminorm ℝ k l (𝓕 (realAxis hR j).F) ≤ Real.log X ^ B := by
  obtain ⟨D,d,hD,h⟩ := fourier_caps k l
  have he : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨1+e*d,?_⟩
  filter_upwards [he.eventually (eventually_ge_atTop D)] with X hX
  intro j R hR hr
  refine (h R hR).trans ?_
  rw [pow_add,pow_one,pow_mul]
  exact mul_le_mul hX (pow_le_pow_left₀ (Nat.cast_nonneg R) hr d)
    (by positivity) (hD.trans hX)

theorem curve_X (k l e : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ (j R : ℕ) (hR : 1 ≤ R),
      (R:ℝ) ≤ Real.log X ^ e →
      SchwartzMap.seminorm ℝ k l (𝓕 (realAxis hR j).F) ≤ X := by
  obtain ⟨B,h⟩ := curve_log k l e
  filter_upwards [h,PreX.power_log zero_lt_one 1 zero_le_one B] with X hX hB
  intro j R hR hr
  rw [Real.rpow_zero,Real.rpow_one,one_mul,one_mul] at hB
  exact (hX j R hR hr).trans ((pow_le_pow_left₀ (Real.log_natCast_nonneg _)
    (show Real.log X ≤ PreX.logCap X from le_add_of_nonneg_left zero_le_one) B).trans hB)

theorem curve_three (e : ℕ) :
    ∃ B : ℕ, ∀ᶠ X : ℕ in atTop, ∀ (j R : ℕ) (hR : 1 ≤ R),
      (R:ℝ) ≤ Real.log X ^ e → ∀ k : ℕ, k ≤ 3 →
      SchwartzMap.seminorm ℝ k k (𝓕 (realAxis hR j).F) ≤ Real.log X ^ B := by
  choose b hb using fun i : ℕ => curve_log i i e
  have he : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨(range 4).sup b,?_⟩
  filter_upwards [he.eventually (eventually_ge_atTop 1),hb 0,hb 1,hb 2,hb 3] with
    X hx h₀ h₁ h₂ h₃
  intro j R hR hr k hk
  have hh : SchwartzMap.seminorm ℝ k k (𝓕 (realAxis hR j).F) ≤ Real.log X ^ b k := by
    interval_cases k
    · exact h₀ j R hR hr
    · exact h₁ j R hR hr
    · exact h₂ j R hR hr
    · exact h₃ j R hR hr
  exact hh.trans (pow_le_pow_right₀ hx (le_sup (f:=b) (mem_range.mpr (by omega))))

end PrimeGap37.PreCurve
end

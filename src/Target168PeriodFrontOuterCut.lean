import Target168PeriodFrontOuterBound
import Target168PeriodFrontTails

/-! target168_periodfront_outer.md §7. One common cutoff for each c,
before either of the two short legs is chosen for the second square. -/
noncomputable section
open Finset PrimeGap186
open scoped SchwartzMap FourierTransform
namespace PrimeGap37.PeriodFront.Outer
open Opening Window

def cap (A : ℝ) (c : ℕ) : Finset ℤ := Icc (-⌊A/c⌋) ⌊A/c⌋

def band (A M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a i j q₁ q₂ r n₁ n₂ : ℕ) :=
  ∑ h ∈ (cap A (q₁.gcd q₂)).erase 0, firstWave M ψ a i j h q₁ q₂ r n₁ n₂

def tailConstant (ψ : 𝓢(ℝ,ℂ)) (J : ℕ) :=
  SchwartzMap.seminorm ℝ (J+2) 0 (𝓕 ψ) * ∑' h : ℤ, 1/(h:ℝ)^2

theorem cap_iff (A : ℝ) (c : ℕ) (h : ℤ) :
    h ∈ cap A c ↔ |(h:ℝ)| ≤ A/c := by
  rw [cap,mem_Icc,← abs_le,Int.le_floor,Int.cast_abs]

theorem cap_scale {q₁ q₂ r : ℕ} [NeZero q₁] {M T R Q : ℝ}
    (hm : 0<M) (ht : 0<T) (hr : (r:ℝ)≤2*R) (hq : (q₁:ℝ)≤2*Q)
    (hq' : (q₂:ℝ)≤2*Q) :
    T*(((r*Nat.lcm q₁ q₂:ℕ):ℝ)/M) ≤ (8*T*R*Q^2/M)/(q₁.gcd q₂:ℝ) := by
  have hc : (0:ℝ)<(q₁.gcd q₂:ℝ) := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ (NeZero.pos _))
  have he : (q₁.gcd q₂:ℝ)*((r*Nat.lcm q₁ q₂:ℕ):ℝ) = (r:ℝ)*q₁*q₂ := by
    have hn : q₁.gcd q₂ * (r*Nat.lcm q₁ q₂) = r*q₁*q₂ := by
      rw [mul_left_comm,Nat.gcd_mul_lcm,mul_assoc]
    exact_mod_cast hn
  have hq0 := (Nat.cast_nonneg q₁).trans hq
  have hr0 := (Nat.cast_nonneg r).trans hr
  apply (le_div_iff₀ hc).mpr
  calc
    _ = T*((q₁.gcd q₂:ℝ)*((r*Nat.lcm q₁ q₂:ℕ):ℝ))/M := by ring
    _ ≤ T*(2*R*(2*Q)*(2*Q))/M := by
      rw [he]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul hr hq (Nat.cast_nonneg _) hr0) hq'
          (Nat.cast_nonneg _) (mul_nonneg hr0 hq0)) ht.le) hm.le
    _ = _ := by ring

theorem firstWave_norm {q₁ q₂ r : ℕ} [NeZero q₁] [NeZero q₂] [NeZero r]
    {M : ℝ} (hm : 0<M) (ψ : 𝓢(ℝ,ℂ)) (a i j : ℕ) (h : ℤ) (n₁ n₂ : ℕ) :
    ‖firstWave M ψ a i j h q₁ q₂ r n₁ n₂‖ ≤
      M/(r*Nat.lcm q₁ q₂:ℕ)*‖(𝓕 ψ) ((h:ℝ)*M/(r*Nat.lcm q₁ q₂:ℕ))‖ := by
  have hp := Nat.mul_ne_zero (NeZero.ne r) (Nat.lcm_ne_zero (NeZero.ne q₁) (NeZero.ne q₂))
  let : NeZero (r * Nat.lcm q₁ q₂) := ⟨hp⟩
  rw [firstWave,dite_eq_left hp]
  split
  · rw [sample,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]
  · rw [norm_zero]
    positivity

theorem band_error {q₁ q₂ r a i j : ℕ} [NeZero q₁] [NeZero q₂] [NeZero r]
    {sm : Finset ℕ} {w : ℕ → ℝ} {M T A : ℝ} {ψ : 𝓢(ℝ,ℂ)}
    (hM : 0<M) (hc : HasCompactSupport ψ) (hs : sampled sm w M ψ)
    (h₁ : q₁.Coprime r) (h₂ : q₂.Coprime r) (ha : a.Coprime r)
    (hb : i.Coprime q₁) (hb' : j.Coprime q₂)
    (ht : 0<T) (hA : 0≤A) (hcut :
      T*(((r*Nat.lcm q₁ q₂:ℕ):ℝ)/M) ≤ A/(q₁.gcd q₂:ℝ))
    (J : ℕ) (n₁ n₂ : ℕ) :
    ‖(mixedFiberMass sm w q₁ q₂ r a i j n₁ n₂:ℂ) -
      firstWave M ψ a i j 0 q₁ q₂ r n₁ n₂ - band A M ψ a i j q₁ q₂ r n₁ n₂‖ ≤
    tailConstant ψ J * (((r*Nat.lcm q₁ q₂:ℕ):ℝ)/M)/T^J := by
  let H := cap A (q₁.gcd q₂)
  let P := r * Nat.lcm q₁ q₂
  let f (h : ℤ) := firstWave M ψ a i j h q₁ q₂ r n₁ n₂
  have hp : (0:ℝ)<P := Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos r)
    (Nat.lcm_pos (NeZero.pos q₁) (NeZero.pos q₂)))
  have h0 : (0:ℤ) ∈ H := (cap_iff _ _ _).mpr (by rw [Int.cast_zero,abs_zero]; positivity)
  have hsum : HasSum (fun h => if h∈H then f h else 0) (∑ h ∈ H, f h) := by
    have he : (∑ h ∈ H, f h) = ∑ h ∈ H, if h∈H then f h else 0 :=
      sum_congr rfl fun h hh => (ite_eq_left hh).symm
    rw [he]
    apply hasSum_sum_of_ne_finset_zero
    intro h hh
    rw [ite_eq_right hh]
  have hall := (firstWave_sum hM hc hs h₁ h₂ ha hb hb' n₁ n₂).sub hsum
  obtain ⟨hts,hpr⟩ := tail_price ψ J (div_pos hp hM) ht
  have hprice := hall.norm_le_of_bounded (hts.hasSum.mul_left (M/P)) (by
    intro h
    change ‖f h - (if h∈H then f h else 0)‖ ≤ (M/P)*truncError ψ (P/M) T h
    by_cases hh : h∈H
    · rw [ite_eq_left hh,sub_self,norm_zero]
      unfold truncError
      split <;> positivity
    · have hu : T*(P/M) < |(h:ℝ)| :=
        lt_of_le_of_lt hcut (lt_of_not_ge (mt (cap_iff _ _ h).mpr hh))
      rw [ite_eq_right hh,sub_zero,truncError,ite_eq_left hu,div_div_eq_mul_div]
      exact firstWave_norm hM ψ a i j h n₁ n₂)
  have he : (∑ h ∈ H, f h) =
      firstWave M ψ a i j 0 q₁ q₂ r n₁ n₂ + band A M ψ a i j q₁ q₂ r n₁ n₂ :=
    (add_sum_erase H f h0).symm
  rw [←sub_add_eq_sub_sub,←he]
  refine hprice.trans ((mul_le_mul_of_nonneg_left hpr (div_nonneg hM.le hp.le)).trans_eq ?_)
  unfold tailConstant tailCap
  change _ = _ * ((P:ℝ)/M) / T^J
  field_simp

#print axioms cap_iff
#print axioms cap_scale
#print axioms firstWave_norm
#print axioms band_error
end PrimeGap37.PeriodFront.Outer



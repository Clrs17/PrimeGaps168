import Target168PreFull
/-! Sum the paid Fourier tails over the true modulus set. Use the coarse
bounds φ(q), τ(q) ≤ q; the common weight is still τ(q)^7. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PrePoisson
open ExtH
set_option maxHeartbeats 1400000

theorem total_small (X : ℕ) (hX : 1 ≤ (X:ℝ))
    (Q : Finset ℕ) (hq : Q ⊆ Icc 1 X)
    (ms : Finset ℕ+) (α : ℕ+ → ℂ) (hw : ∑ m ∈ ms, ‖α m‖ ≤ (X:ℝ)^3) :
    tailPrice Q ms α (1/(X:ℝ)^40) ((X:ℝ)^3) ≤ 6 := by
  have hx := zero_lt_one.trans_le hX
  have hc : (positives Q).card ≤ X := by
    have hu : (positives Q).card ≤ (Icc 1 X).card :=
      card_le_card_of_injOn (fun q => q.val)
        (fun q h => hq ((mem_positives _ q).mp h)) (fun _ _ _ _ h => Subtype.ext h)
    rwa [Nat.card_Icc,Nat.add_sub_cancel] at hu
  let R := (X:ℝ)^7*((X:ℝ)^3*(6*(X:ℝ)^2*((X:ℝ)^3)^2*(1/(X:ℝ)^40)))
  refine le_trans (b:=∑ _q ∈ positives Q, R) ?_ ?_
  · refine sum_le_sum fun q h => ?_
    have hq1 := (mem_Icc.mp (hq ((mem_positives _ q).mp h))).2
    have ht : tau q ≤ X := Nat.cast_le.mpr ((Nat.card_divisors_le_self _).trans hq1)
    have hp : (q.val.totient:ℝ) ≤ X := Nat.cast_le.mpr ((Nat.totient_le _).trans hq1)
    have hτ := tau_nonneg q
    unfold R
    gcongr
  · rw [sum_const,nsmul_eq_mul]
    have hr : 0 ≤ R := by unfold R; positivity
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hr).trans ?_
    unfold R
    have h : (X:ℝ)^19 ≤ (X:ℝ)^40 := pow_le_pow_right₀ hX (by norm_num)
    rw [show (X:ℝ)*((X:ℝ)^7*(X^3*(6*X^2*(X^3)^2*(1/(X:ℝ)^40)))) =
      6*((X:ℝ)^19/(X:ℝ)^40) by ring]
    exact mul_le_of_le_one_right (by norm_num) ((div_le_one (by positivity)).mpr h)

theorem weighted_decay (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ Q : Finset ℕ, Q ⊆ Icc 1 X →
      ∀ (ms : Finset ℕ+) (α : ℕ+ → ℂ), (∑ m ∈ ms, ‖α m‖) ≤ (X:ℝ)^3 →
        tailPrice Q ms α (1/(X:ℝ)^40) ((X:ℝ)^3) ≤ (X:ℝ)/(Real.log X)^A := by
  have h := ((isLittleO_log_rpow_rpow_atTop (A:ℝ) (by norm_num : (0:ℝ)<1)).const_mul_left
    6).eventuallyLE
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_gt_atTop 1] with X h' hx
  intro Q hq ms α hw
  have hx1 : 1 < (X:ℝ) := by exact_mod_cast hx
  have hl := Real.log_pos hx1
  refine (total_small X hx1.le Q hq ms α hw).trans ?_
  rw [le_div_iff₀ (by positivity)]
  rw [Real.rpow_natCast,Real.rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 6 * Real.log X ^ A),abs_of_nonneg (Nat.cast_nonneg X)] at h'
  exact h'

#print axioms total_small
#print axioms weighted_decay
end PrimeGap37.PrePoisson
end

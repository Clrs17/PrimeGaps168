import Target168PrePowerSave
/-! Uniform divisor caps from the already imported harmonic moment
of 186. First fix R,ε. No per-sample choice of x. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 1600000

theorem tau_cap (R : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ n : ℕ, n ≤ x^R → tau n ≤ (x:ℝ)^ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((R:ℝ)/ε)
  have ht : (R:ℝ) < ε*k := by rw [mul_comm]; exact (div_lt_iff₀ he).mp hk
  have hk' : k ≠ 0 := by
    intro h
    rw [h,Nat.cast_zero,mul_zero] at ht
    exact (Nat.cast_nonneg R).not_gt ht
  have hlog := power_log ht ((1+(R:ℝ))^(2^k:ℕ)) (by positivity) (2^k)
  filter_upwards [hlog,eventually_gt_atTop 1] with x hh hx
  intro n hn
  by_cases h : n=0
  · simp [h,tau]; positivity
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hL := Real.log_pos hx1
  have hl : logCap (x^R) ≤ (1+R)*logCap x := by
    unfold logCap
    rw [Nat.cast_pow,Real.log_pow]
    nlinarith [Nat.cast_nonneg (α:=ℝ) R]
  have hn0 : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero h
  have h1 : tau n^k/(n:ℝ) ≤ logCap (x^R)^(2^k) :=
    (single_le_sum (f:=fun m => tau m^k/(m:ℝ)) (fun _ _ => by unfold tau; positivity)
      (mem_Icc.mpr ⟨Nat.pos_of_ne_zero h,hn⟩)).trans
    (weighted_tau _ _ (Finset.Subset.refl _) k)
  have h2 : 0 ≤ logCap (x^R) := by
    unfold logCap
    exact add_nonneg zero_le_one (Real.log_natCast_nonneg _)
  apply le_of_pow_le_pow_left₀ hk' (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity)]
  refine ((div_le_iff₀ hn0).mp h1).trans ?_
  refine (mul_le_mul (pow_le_pow_left₀ h2 hl _) (Nat.cast_le.mpr hn) hn0.le
    (pow_nonneg (h2.trans hl) _)).trans ?_
  rw [mul_pow,Nat.cast_pow]
  rw [Real.rpow_natCast] at hh
  exact le_trans (le_of_eq (by ring)) hh
#print axioms tau_cap

end PrimeGap37.PreX
end


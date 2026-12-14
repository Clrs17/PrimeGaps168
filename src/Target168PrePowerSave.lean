import Target168PreSpan
/-! Common absorption for free short divisors and both choices in
the repeated-prime enumeration. Every exponent is fixed before x. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 1600000

theorem power_log {s t : ℝ} (hst : s < t) (D : ℝ) (hd : 0 ≤ D) (n : ℕ) :
    ∀ᶠ x : ℕ in atTop, D*(x:ℝ)^s*logCap x^n ≤ (x:ℝ)^t := by
  have h := ((isLittleO_log_rpow_rpow_atTop (n:ℝ) (sub_pos.mpr hst)).const_mul_left
    (D*2^n)).eventuallyLE
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_gt_atTop 1,
    hlog.eventually (eventually_ge_atTop 1)] with x h' hx hl
  change 1 ≤ Real.log (x:ℝ) at hl
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hp := zero_lt_one.trans hx1
  have hL := zero_lt_one.trans_le hl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hp _),
    Real.rpow_natCast] at h'
  have hh : logCap x ^ n ≤ (2*Real.log x)^n :=
    pow_le_pow_left₀ (by unfold logCap; positivity) (by unfold logCap; linarith) _
  rw [mul_pow] at hh
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hp s).le).trans_eq
    (show (x:ℝ)^(t-s)*(x:ℝ)^s = (x:ℝ)^t by rw [← Real.rpow_add hp,sub_add_cancel])
  exact (mul_le_mul_of_nonneg_left hh hd).trans
    ((le_of_eq (by ring)).trans ((le_abs_self _).trans h'))

theorem weighted_tau (x : ℕ) (Q : Finset ℕ) (hq : Q ⊆ Icc 1 x) (k : ℕ) :
    (∑ q ∈ Q, tau q^k/(q:ℝ)) ≤ logCap x^(2^k) :=
  (sum_le_sum_of_subset_of_nonneg hq (fun _ _ _ => by unfold tau; positivity)).trans
    (PrimeGap186.sum_card_divisors_pow_div_le_log_pow k x)

theorem short_weight (x : ℕ) (Q : Finset ℕ) (hx : 1 ≤ (x:ℝ))
    (hq : ∀ q ∈ Q, 0 < q ∧ (q:ℝ) ≤ (x:ℝ)^(0.539:ℝ)) (k : ℕ) :
    (∑ q ∈ Q, tau q^k) ≤ (x:ℝ)^(0.539:ℝ)*logCap x^(2^k) := by
  have hh : Q ⊆ Icc 1 x := by
    intro q h
    refine mem_Icc.mpr ⟨(hq q h).1,Nat.cast_le (α:=ℝ) |>.mp ?_⟩
    exact (hq q h).2.trans ((Real.rpow_le_rpow_of_exponent_le hx
      (by norm_num : (0.539:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weighted_tau x Q hh k) (by positivity :
    (0:ℝ) ≤ (x:ℝ)^(0.539:ℝ)))
  rw [mul_sum]
  refine sum_le_sum fun q h => ?_
  have hp : (0:ℝ) < q := by exact_mod_cast (hq q h).1
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hq q h).2
    (show 0 ≤ tau q^k/q by unfold tau; positivity))
  field_simp
#print axioms power_log
#print axioms weighted_tau
#print axioms short_weight

end PrimeGap37.PreX
end


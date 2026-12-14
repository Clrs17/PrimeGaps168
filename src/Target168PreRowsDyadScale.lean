import Target168PreRowsSize
/-! A dyadic distance from the reference K in each g-fibre.
y = x·2^n controls the true integers even in arbitrarily remote shells. -/
noncomputable section
namespace PrimeGap37.PreMoving
open PreRows PreTV ExtT
variable {H u s l m : ℝ} {Y : Physical}
  (S : SixthSelection Y H u s l m (lossD H l)) (a : Packet) {n : ℕ}
set_option maxHeartbeats 2400000

def dyadic (K C : ℝ) (n : ℕ) := C = K * (2:ℝ)^n ∨ C = K / (2:ℝ)^n
def remote (x n : ℕ) := x * 2^n

theorem remote_ge (x n : ℕ) : x ≤ remote x n := Nat.le_mul_of_pos_right _ (by positivity)

theorem geometric (h : dyadic ((Y.x:ℝ)^Leg.logK S a.h a.partner) a.C n) :
    (Y.x:ℝ)^|(datum S a).z| = (2:ℝ)^n := by
  have hx := base_gt_one Y
  have hp := base_pos Y
  have hz : (Y.x:ℝ)^(datum S a).z = a.C/(Y.x:ℝ)^Leg.logK S a.h a.partner := by
    dsimp only [datum,Leg.peeled]
    rw [Real.rpow_sub hp,Real.rpow_def_of_pos hp,mul_div_cancel₀ _ Y.log_x_ne,Real.exp_log a.Cpos]
  have ht : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  rcases h with h|h
  · rw [h,mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hp _).ne'] at hz
    have h' : 0 ≤ (datum S a).z := by
      by_contra! ha
      exact (Real.rpow_lt_one_of_one_lt_of_neg hx ha).not_ge (ht.trans_eq hz.symm)
    rwa [abs_of_nonneg h']
  · rw [h,div_right_comm,div_self (Real.rpow_pos_of_pos hp _).ne',one_div] at hz
    have h' : (datum S a).z ≤ 0 := by
      by_contra! ha
      exact (Real.one_lt_rpow hx ha).not_ge (hz.le.trans (inv_le_one_of_one_le₀ ht))
    rw [abs_of_nonpos h',Real.rpow_neg hp.le,hz,inv_inv]

theorem remote_power (h : dyadic ((Y.x:ℝ)^Leg.logK S a.h a.partner) a.C n) (η : ℝ) :
    (remote Y.x n:ℝ)^(η/100) = (Y.x:ℝ)^((η*(1+|(datum S a).z|))/100) := by
  have hx := base_pos Y
  rw [remote,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← geometric S a h]
  have eq : (Y.x:ℝ) * (Y.x:ℝ)^|(datum S a).z| = (Y.x:ℝ)^(1+|(datum S a).z|) := by
    rw [Real.rpow_add hx,Real.rpow_one]
  rw [eq,← Real.rpow_mul hx.le]
  congr 1
  ring

theorem remote_c (h : dyadic ((Y.x:ℝ)^Leg.logK S a.h a.partner) a.C n)
    (hk : Leg.logK S a.h a.partner ≤ 5) :
    2*Czero S a ≤ (remote Y.x n:ℝ)^6 := by
  have hx := base_gt_one Y
  have hp := base_pos Y
  have hx2 : (2:ℝ) ≤ Y.x := by exact_mod_cast Y.hx
  have hy : (Y.x:ℝ) ≤ remote Y.x n := by exact_mod_cast remote_ge Y.x n
  have h1 : Czero S a ≤ a.C := by
    have he := (tv_scales S a).2.2.2.1
    rw [Czero,he]
    exact div_le_self a.Cpos.le (by exact_mod_cast Leg.e_pos S a.h a.partner a.c)
  have h2 : a.C ≤ (Y.x:ℝ)^Leg.logK S a.h a.partner * (2:ℝ)^n := by
    rcases h with h|h
    · exact h.le
    · have hh := one_le_pow₀ (n:=n) (by norm_num : (1:ℝ) ≤ 2)
      rw [h]
      exact (div_le_self (by positivity) hh).trans (le_mul_of_one_le_right (by positivity) hh)
  have h3 : (Y.x:ℝ)^Leg.logK S a.h a.partner ≤ (Y.x:ℝ)^5 :=
    (Real.rpow_le_rpow_of_exponent_le hx.le hk).trans_eq (by norm_num)
  have h4 : a.C ≤ (remote Y.x n:ℝ)^5 := by
    rw [remote,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
    exact h2.trans (mul_le_mul h3 (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))
      (by positivity) (by positivity))
  exact (mul_le_mul (hx2.trans hy) (h1.trans h4) (div_nonneg a.Cpos.le (by positivity)) (by positivity)).trans_eq (by ring)

end PrimeGap37.PreMoving
end

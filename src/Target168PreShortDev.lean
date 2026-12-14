import Target168PreUnitClass
import Target168PreMarkInterval
/-! The remaining free divisor contributes at most two roundings at
a given q, including the common presieving factor and the coprime mean. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 1600000

theorem binary_dev {q d a : ℕ} (hq : 0 < q) (hd : 0 < d) (ha : a.Coprime q)
    (l r : ℕ) : |discrepancy (Icc l r) (mark d) q a| ≤ 2 := by
  refine dev_bound hq _ _ fun b hb => abs_le.mpr ⟨?_,?_⟩
  · linarith [mark_shift hq hd l r b a hb]
  · linarith [mark_shift hq hd l r a b ha]

theorem free_dev {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q)
    (l r : ℕ) (F : ℕ → ℝ) (D : Finset ℕ) (hd : ∀ d ∈ D, 0 < d)
    (f : ℕ → ℝ) (he : ∀ n ∈ Icc l r, f n = ∑ d ∈ D, F d * mark d n) :
    |discrepancy (Icc l r) f q a| ≤ 2*∑ d ∈ D, |F d| := by
  have h : discrepancy (Icc l r) f q a =
      ∑ d ∈ D, F d * discrepancy (Icc l r) (mark d) q a := by
    simp only [discrepancy_eq, mul_sum]
    rw [sum_comm (s:=D)]
    exact sum_congr rfl fun n hn => by
      rw [he n hn,mul_sum]
      exact sum_congr rfl fun d _ => by ring
  rw [h,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hh => ?_)
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (binary_dev hq (hd d hh) ha l r) (abs_nonneg _)

theorem short_sum {d : ℕ} {x : ℕ} (hx : 1 ≤ (x:ℝ))
    (hd : (d:ℝ) ≤ (x:ℝ)^(0.44858:ℝ)) (F : ℕ → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ n ∈ Icc 1 d, |F n| ≤ B*tau n) :
    (∑ n ∈ Icc 1 d, |F n|) ≤ B*(x:ℝ)^(0.44858:ℝ)*logCap x^2 := by
  have h1 : d ≤ x := Nat.cast_le (α:=ℝ) |>.mp
    (hd.trans ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (0.44858:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)))
  have hu : (∑ n ∈ Icc 1 d, tau n/n) ≤ logCap x^2 := by
    refine (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h1)
      (fun _ _ _ => by unfold tau; positivity)).trans ?_
    simpa [tau,logCap] using PrimeGap186.sum_card_divisors_pow_div_le_log_pow 1 x
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ B*(x:ℝ)^(0.44858:ℝ)))
  rw [mul_sum]
  refine sum_le_sum fun n h => (hf n h).trans ?_
  have hp : 0 < n := (mem_Icc.mp h).1
  have hn := (Nat.cast_le.mpr (mem_Icc.mp h).2).trans hd
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn hb) (show 0 ≤ tau n/n by unfold tau; positivity))
  field_simp
#print axioms binary_dev
#print axioms free_dev
#print axioms short_sum

end PrimeGap37.PreX
end


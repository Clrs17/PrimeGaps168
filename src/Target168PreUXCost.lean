import Target168PreUXFreeze
import Target168PrePairPrice

/-! Pointwise total cost of the actual first-crossing cells. Count
the two integer divisors and the terminal prime. No factor for the
total number of cells is inserted into the discrepancy bound. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open SwitchStopping
open ExtQ (factorProduct)
open PreX (divisorWeight exceptional)
variable {Z B M : ℝ} {p R m y x : ℕ} {A : ℕ → ℝ}

def tau (m : ℕ) := (m.divisors.card:ℝ)

theorem bound_by_card {τ : Type*} (U : Finset τ) (f : τ → ℝ)
    (h : ∀ d ∈ U, |f d| ≤ M) :
    |∑ d ∈ U, f d| ≤ (U.card:ℝ)*M := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

theorem tau_mono (hm : 0 < m) (hy : y ∣ m) : tau y ≤ tau m := by
  apply Nat.cast_le.mpr
  exact card_le_card fun d hd => Nat.mem_divisors.mpr
    ⟨dvd_trans (Nat.mem_divisors.mp hd).1 hy,hm.ne'⟩

theorem subproducts_le (U : Finset (Finset ℕ))
    (hu : ∀ S ∈ U, ∀ q ∈ S, q.Prime) (hm : 0 < m)
    (hdiv : ∀ S ∈ U, factorProduct S ∣ m) : (U.card:ℝ) ≤ tau m := by
  refine Nat.cast_le.mpr (card_le_card_of_injOn factorProduct ?_ ?_)
  · exact fun S h => Nat.mem_divisors.mpr ⟨hdiv S h,hm.ne'⟩
  intro S hS T hT he
  have hs : (factorProduct S).primeFactors = S := Nat.primeFactors_prod (hu S hS)
  have ht : (factorProduct T).primeFactors = T := Nat.primeFactors_prod (hu T hT)
  exact hs.symm.trans ((congrArg Nat.primeFactors he).trans ht)

theorem cross_bound (hM : 0 ≤ M) (hm : 0 < m)
    (hA : ∀ d, d ∣ m → |A d| ≤ M) (hy : y ∣ m) (Z B : ℝ) (p : ℕ) :
    |crossCoeff A Z B p y| ≤ tau m*M := by
  rw [crossCoeff,←sum_filter]
  apply le_trans (bound_by_card _ _ ?_) (mul_le_mul_of_nonneg_right ?_ hM)
  · intro S hS
    have hv := hA _ (dvd_trans (Nat.div_dvd_of_dvd (mem_filter.mp hS).2) hy)
    unfold crossHead
    split
    · rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans hv
      exact_mod_cast (show |-(ArithmeticFunction.moebius (factorProduct S):ℤ)| ≤ 1 by
        rw [abs_neg]; exact ArithmeticFunction.abs_moebius_le_one)
    rw [abs_zero]
    exact hM
  · apply subproducts_le _ _ hm
    · exact fun S hS => dvd_trans (dvd_of_mul_right_dvd (mem_filter.mp hS).2) hy
    · exact fun S hS q hq =>
        (mem_smallPrimes.mp (mem_filter.mp (mem_powerset.mp (mem_filter.mp hS).1 hq)).1).1

theorem after_difference (Z : ℝ) (R p w : ℕ) :
    |after Z p w - frozenAfter Z R (bin R p) w| ≤ 1 := by
  unfold after frozenAfter
  split_ifs <;> norm_num

theorem freeze_cost_point (hM : 0 ≤ M) (hm : 0 < m)
    (hA : ∀ d, d ∣ m → |A d| ≤ M) (Z B : ℝ) (R : ℕ) :
    |stopped A Z B m - frozen A Z B R m| ≤ tau m^3 * M * exceptional (pairMarks R Z) m := by
  by_cases he : ∃ d ∈ pairMarks R Z, d ∣ m
  swap
  · simp [frozen_off A B he,exceptional,he]
  rw [exceptional,ite_eq_left he,mul_one,stopped,frozen_expand,add_sub_add_right_eq_sub,
    ←sum_sub_distrib]
  let P := (smallPrimes Z).filter fun p => p ∣ m
  have hp : (P.card:ℝ) ≤ tau m := by
    exact Nat.cast_le.mpr (card_le_card fun _ h =>
      Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hm.ne'⟩)
  have ht : 0 ≤ tau m := Nat.cast_nonneg _
  rw [← sum_subset (show P ⊆ smallPrimes Z from filter_subset _ _) (fun p hp h => by
    rw [conv,conv,←sum_sub_distrib]
    refine sum_eq_zero fun y hy => ?_
    have hz : crossCoeff A Z B p y = 0 := by
      by_contra hn
      exact h (mem_filter.mpr ⟨hp,dvd_trans (cross_dvd A hn) (Nat.mem_divisors.mp hy).1⟩)
    rw [hz,zero_mul,zero_mul,sub_self])]
  refine (bound_by_card _ _ (M:=tau m*(tau m*M)) ?_).trans ?_
  · intro p _
    rw [conv,conv,←sum_sub_distrib]
    refine bound_by_card _ _ ?_
    intro y hy
    rw [←mul_sub,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (after_difference _ _ _ _)).trans
      (cross_bound hM hm hA (Nat.mem_divisors.mp hy).1 Z B p)
  · exact (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ tau m*(tau m*M))).trans_eq (by ring)

theorem freeze_cost_divisor {r : ℕ} (hl : 1 ≤ Real.log x) (hm : 0 < m)
    (hA : ∀ d, d ∣ m → |A d| ≤ divisorWeight r (Real.log x) d) (Z B : ℝ) (R : ℕ) :
    |stopped A Z B m - frozen A Z B R m| ≤
      divisorWeight (r+3) (Real.log x) m * exceptional (pairMarks R Z) m := by
  have ht : 0 ≤ tau m := Nat.cast_nonneg _
  have hlog := zero_le_one.trans hl
  have hf : ∀ d, d ∣ m → |A d| ≤ tau m^r*(Real.log x)^r := by
    intro d hd
    exact (hA _ hd).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (tau_mono hm hd) _) (by positivity))
  apply (freeze_cost_point (by positivity) hm hf Z B R).trans
  apply mul_le_mul_of_nonneg_right _ (by unfold exceptional; split <;> norm_num)
  change _ ≤ tau m^(r+3)*(Real.log x)^(r+3)
  rw [pow_add,pow_add]
  calc
    _ = tau m ^ r * tau m ^ 3 * ((Real.log x)^r*1) := by ring
    _ ≤ _ := by gcongr; exact one_le_pow₀ hl

#print axioms cross_bound
#print axioms freeze_cost_point
#print axioms freeze_cost_divisor
end PrimeGap37.PreUX

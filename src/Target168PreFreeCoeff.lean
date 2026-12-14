import Target168PreShortDev
import Target168PreUXResidual
import Target168PreUXHead
import Target168PreUXHeight
/-! Short unsubdivided quotient of the original P and Q first-crossing
expansion. The short coefficient is evaluated on the original labelled
subsets. No squarefree restriction on the complementary variable. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 1600000

open PreUX (freeCoeff freeHead free head cutoff target conv subproducts_le)
open SwitchStopping
open ExtQ (factorProduct)
theorem coeff_bound (A : ℕ → ℝ) {C : ℝ} (hc : 0 ≤ C) (ha : ∀ d, |A d| ≤ C)
    (Z B : ℝ) {y : ℕ} (hy : 0 < y) :
    |freeCoeff A Z B y| ≤ C*tau y := by
  rw [freeCoeff,← sum_filter,mul_comm]
  apply le_trans (PreUX.bound_by_card _ _ ?_) (mul_le_mul_of_nonneg_right ?_ hc)
  · intro S _
    unfold freeHead
    split
    · rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (ha _)
      exact_mod_cast (show |(ArithmeticFunction.moebius (factorProduct S):ℤ)| ≤ 1 from
        ArithmeticFunction.abs_moebius_le_one)
    rw [abs_zero]
    exact hc
  · apply subproducts_le _ _ hy
    · exact fun _ h => (mem_filter.mp h).2
    · exact fun S h q hq => (mem_smallPrimes.mp (mem_powerset.mp (mem_filter.mp h).1 hq)).1

theorem coeff_zero (A : ℕ → ℝ) (Z B : ℝ) {y : ℕ} (hy : B ≤ y) :
    freeCoeff A Z B y = 0 := by
  refine sum_eq_zero fun S _ => ?_
  split
  next hd =>
    rw [freeHead,Nat.div_mul_cancel hd,ite_eq_right (not_lt.mpr hy)]
  rfl

theorem free_expand (T : GateAuditCenter.Test) {x n : ℕ} (hn : 0 < n) :
    free T x n = ∑ d ∈ Icc 1 ⌊target T x⌋₊,
      freeCoeff (head T x) (cutoff T x) (target T x) d * mark d n := by
  let M := Icc 1 ⌊target T x⌋₊
  rw [free,conv]
  simp only [mul_one]
  have hM : ∀ d ∈ n.divisors, d ∉ M →
      freeCoeff (head T x) (cutoff T x) (target T x) d = 0 := by
    intro d h hd
    apply coeff_zero
    exact le_of_not_gt (fun h' => hd (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,Nat.le_floor h'.le⟩))
  rw [← sum_subset (inter_subset_left (s₁:=n.divisors) (s₂:=M)) (fun d h h' =>
    hM d h (fun hd => h' (mem_inter.mpr ⟨h,hd⟩)))]
  change _ = ∑ d ∈ M, _
  rw [inter_comm,← filter_mem_eq_inter,sum_filter]
  exact sum_congr rfl fun d _ => by simp [mark,Nat.mem_divisors,hn.ne',mul_ite]
#print axioms coeff_bound
#print axioms coeff_zero
#print axioms free_expand

end PrimeGap37.PreX
end


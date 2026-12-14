import Target168RoughUpperD

/-! target168_rough_integer.md §1. From the rounded complete erasures
    back to finiteBase on both sides of the sign change. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughCost
open Helmert.SmallTail
open Helmert.SmallGram
open RoughMass (upper delta delta_pos mass_le upper_le_one)
open RoughDice (uniform finiteBase)
variable {k j : ℕ}

attribute [local irreducible] phi theta trialAt
def upperN := step * ∑ x ∈ activeCells 36, uniform 36 (40*size x) * roundedLabel x

theorem by_exact_size (y : ℕ) (hy : y ≤ 1421) :
    jointUnit .original phi theta y =
      step * ∑ x : Codes 36, if size x = y then actualLabel x else 0 := by
  have hu := priced_formula .original phi (erasedRows phi theta) 36 hy
  rw [jointUnit,mul_comm (36:ℝ),mul_assoc]
  exact congrArg (step * ·) hu

theorem true_N :
    finiteBase = step * ∑ x ∈ activeCells 36, uniform 36 (40*size x) * actualLabel x := by
  rw [RoughDice.finiteBase,activeCells,sum_filter]
  have h (y : ℕ) (hy : y ∈ range 1422) :
      uniform 36 (40*y) * jointUnit .original phi theta y =
      step * ∑ x : Codes 36, if size x = y then uniform 36 (40*y) * actualLabel x else 0 := by
    rw [by_exact_size y (Nat.le_of_lt_succ (mem_range.mp hy)),mul_left_comm]
    simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_congr rfl h,←mul_sum,sum_comm]
  refine congrArg (step * ·) (sum_congr rfl fun x _ => ?_)
  rw [sum_ite_eq]
  simp only [mem_range,show size x < 1422 ↔ size x ≤ 1421 by omega]

def loss := step * (cost * (37 * RoughBook.denom))
theorem transfer_N (hd : upperD ≤ RoughBook.denom) : upperN - loss ≤ finiteBase := by
  rw [sub_le_iff_le_add,upperN,true_N,loss,←mul_add]
  apply mul_le_mul_of_nonneg_left _ step_pos.le
  have hl := sum_le_sum (s:=activeCells 36) fun x _ => priced_loss x
  rw [sum_add_distrib,←mul_sum,slice_D] at hl
  exact hl.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hd (by norm_num)) cost_nonneg))

theorem loss_le : loss ≤ 42337501915 / (10:ℝ)^30 := by
  norm_num [loss,step,cost,major,RoughMass.delta,RoughBook.denom,RoughBook.ticks]

#print axioms by_exact_size
#print axioms true_N
#print axioms transfer_N
#print axioms loss_le
end PrimeGap37.RoughCost
end

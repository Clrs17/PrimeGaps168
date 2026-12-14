import Target168RoughGramWord

/-! target168_rough_integer.md §4. Sum the exact cells and recover
    the physical normalization for each of the two matrices. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughCost
open Helmert.SmallTail hiding scaled profile
open Helmert.SmallGram
open RoughMass (upper delta delta_pos mass_le upper_le_one)
open RoughDice (uniform finiteBase)
variable {k j : ℕ}

attribute [local irreducible] phi theta trialAt RoughWitness.weight RoughMass.word
def dWord := ∑ y ∈ range 1422, pairSum 37 y RoughWitness.weight
def dDiv : ℕ := (2^42)^2 * radix^37
def nDiv : ℕ := 5000 * 36 * radix^38 * avgDiv

theorem dDiv_pos : 0 < (dDiv:ℝ) := by
  have h := radix_pos
  unfold dDiv
  positivity

theorem nDiv_pos : 0 < (nDiv:ℝ) := by
  have h := radix_pos
  have hp : 0 < avgDiv := Nat.cast_pos (α:=ℝ) |>.mp avgDiv_pos
  unfold nDiv
  positivity

theorem mother_sum : (∑ y ∈ range 1422, boxSum 37 y theta) = 37 * upperD := by
  simp only [boxSum]
  rw [total_D,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq,value37,mother]
  simp only [mem_range,show size x < 1422 ↔ size x ≤ 1421 by omega]

theorem weight_cast (l : Slot) (j : ℕ) :
    (RoughWitness.weight l j:ℝ) = 2^42 * theta l j := by
  rw [theta,scaled,mul_div_cancel₀ _ (by norm_num : (2:ℝ)^42 ≠ 0)]

theorem dWord_real : (dWord:ℝ) = dDiv * upperD := by
  have h (y : ℕ) (hy : y ∈ range 1422) :=
    word_at_level 37 (Nat.le_of_lt_succ (mem_range.mp hy)) weight_cast
  have hs := sum_congr rfl h
  rw [←mul_sum,←mul_sum,←mul_sum,mother_sum] at hs
  rw [dWord,Int.cast_sum,dDiv]
  push_cast at hs ⊢
  exact mul_left_cancel₀ (by norm_num : (37:ℝ) ≠ 0)
    (hs.trans (by ring))

theorem erase_sum :
    step * ∑ y ∈ range 1422, gridRate y * boxSum 36 y (withGrid upper) = roundedN := by
  rw [roundedN,activeCells,sum_filter]
  apply congrArg (step * ·)
  simp only [boxSum,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq,roundedLabel,round]
  simp only [mem_range,show size x < 1422 ↔ size x ≤ 1421 by omega]

theorem nDiv_scale :
    (nDiv:ℝ) * step = avgDiv * (36 * (radix:ℝ)^38) := by
  rw [nDiv,step]
  push_cast
  ring

#print axioms dDiv_pos
#print axioms nDiv_pos
#print axioms mother_sum
#print axioms weight_cast
#print axioms dWord_real
#print axioms erase_sum
#print axioms nDiv_scale
end PrimeGap37.RoughCost
end

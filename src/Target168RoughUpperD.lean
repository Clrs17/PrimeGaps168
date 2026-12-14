import Target168RoughMassLoss

/-! target168_rough_integer.md §1. All 37 positions and the complete
    square of the unprojected frozen witness, with upward cell rounding. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughCost
open Helmert.SmallTail
open Helmert.SmallGram
open RoughMass (upper delta delta_pos mass_le upper_le_one)
open RoughDice (uniform finiteBase)
variable {k j : ℕ}

def mother (x : Codes 37) := trialAt phi theta (vector x)
def value37 (x : Codes 37) :=
  if size x ≤ 1421 then vol x * mother x ^ 2 else 0
def upperD := (∑ x : Codes 37, value37 x) / 37

attribute [local irreducible] phi theta trialAt
theorem total_D : 37*upperD = ∑ x : Codes 37, value37 x :=
  mul_div_cancel₀ _ (by norm_num)

theorem upper_D : D ≤ upperD := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<37)
  rw [total_D,unscaled_D]
  apply sum_le_sum
  intro x _
  rw [fullTerm,value37,mother]
  split
  · exact mul_le_mul_of_nonneg_right (label_le x) (sq_nonneg _)
  exact le_rfl

theorem first_vol (x : Codes 36) (j : Label) :
    vol (Fin.cons j x : Codes 37) = vol x * upper j.val := by
  rw [vol,vol,Fin.prod_univ_succ,mul_comm]
  simp [vector]

def firstTerm (x : Codes 36) (j : ℕ) :=
  if j + size x ≤ 1421 then vol x * upper j * restoredTerm x j ^ 2 else 0
theorem first_part (x : Codes 36) (j : Label) :
    value37 (Fin.cons j x) = firstTerm x j := by
  rw [value37,first_size,first_vol,mother,first_vector,firstTerm,restoredTerm]

theorem firstSum (x : Codes 36) :
    (∑ j ∈ range 1422, firstTerm x j) =
    if size x ≤ 1421 then upperSlice x else 0 := by
  by_cases h : size x ≤ 1421
  · rw [ite_eq_left h,upperSlice,cols]
    have ht : (range 1422).filter (fun j => j + size x ≤ 1421) =
        range (1421-size x+1) := by ext j; simp; omega
    rw [←ht,sum_filter]
    rfl
  rw [ite_eq_right h]
  exact sum_eq_zero fun _ _ => ite_eq_right (by omega)

theorem slice_D : (∑ x ∈ activeCells 36, upperSlice x) = 37 * upperD := by
  have h := (Fin.consEquiv (fun _ : Fin 37 => Label)).sum_comp value37
  rw [Fintype.sum_prod_type,sum_comm] at h
  rw [total_D,←h,activeCells,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  change _ = ∑ j : Label, value37 (Fin.cons j x)
  simp_rw [first_part]
  rw [Fin.sum_univ_eq_sum_range (firstTerm x),firstSum]

#print axioms total_D
#print axioms upper_D
#print axioms first_vol
#print axioms first_part
#print axioms firstSum
#print axioms slice_D
end PrimeGap37.RoughCost
end

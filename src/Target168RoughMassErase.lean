import Target168RoughMassGrid

/-! target168_rough_integer.md §1. Read both signed erasures from the
    actual first-axis expansion. Absolute values are on the completed rows. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughCost
open Helmert.SmallTail hiding fee
open Helmert.SmallGram hiding delta
open RoughMass (upper delta delta_pos mass_le upper_le_one)
open RoughDice (uniform finiteBase)
variable {k j : ℕ}

def cols (x : Codes 36) := range (1421-size x+1)
def norm (x : Codes 36) :=
  ∑ j ∈ cols x, upper j * |restoredTerm x j|
def round (x : Codes 36) :=
  trialAt phi (withGrid upper) (vector x)
def trueErase (x : Codes 36) :=
  trialAt phi (erasedRows phi theta) (vector x)
def upperSlice (x : Codes 36) :=
  ∑ j ∈ cols x, vol x * upper j * restoredTerm x j ^ 2

attribute [local irreducible] phi theta trialAt restoredTerm
variable {x : Codes 36}

theorem cols_bound (hj : j ∈ cols x) : j ≤ 1421 := by
  have := mem_range.mp hj
  omega

theorem round_eq (x : Codes 36) :
    round x = ∑ j ∈ cols x, upper j * restoredTerm x j := fibre_on_grid upper x

theorem true_eq (x : Codes 36) :
    trueErase x = ∑ j ∈ cols x, mass j * restoredTerm x j := fibre_on_grid mass x

theorem round_norm (x : Codes 36) : |round x| ≤ norm x := by
  rw [round_eq]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun j hj => by rw [abs_mul,abs_of_nonneg (upper_nonneg (cols_bound hj))]

theorem true_norm (x : Codes 36) : |trueErase x| ≤ norm x := by
  rw [true_eq]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j hj => ?_
  rw [abs_mul,abs_of_nonneg (mass_bounds (cols_bound hj)).1]
  exact mul_le_mul_of_nonneg_right (mass_le (cols_bound hj)) (abs_nonneg _)

theorem joint_norm (x : Codes 36) : |round x - trueErase x| ≤ 4*delta * norm x := by
  rw [round_eq,true_eq,←sum_sub_distrib,norm,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j hj => ?_
  rw [←sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (mass_le (cols_bound hj))),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (relative (cols_bound hj)) (abs_nonneg _)

theorem square_norm (x : Codes 36) : |round x ^ 2 - trueErase x ^ 2| ≤ 8*delta * norm x ^ 2 := by
  have h : |round x + trueErase x| ≤ 2*norm x := by
    rw [two_mul]
    exact (abs_add_le _ _).trans (add_le_add (round_norm x) (true_norm x))
  rw [sq_sub_sq,abs_mul]
  refine (mul_le_mul h (joint_norm x) (abs_nonneg _) ((abs_nonneg _).trans h)).trans ?_
  exact le_of_eq (by ring)

theorem upperSlice_nonneg (x : Codes 36) : 0 ≤ upperSlice x :=
  sum_nonneg fun _ hj => mul_nonneg (mul_nonneg (vol_nonneg x)
    (upper_nonneg (cols_bound hj))) (sq_nonneg _)

theorem norm_square (x : Codes 36) : vol x * norm x ^ 2 ≤ 1422 * upperSlice x := by
  have h := sq_sum_le_card_mul_sum_sq (s:=cols x) (f:=fun j => upper j * |restoredTerm x j|)
  have hn : ((cols x).card:ℝ) ≤ 1422 := by
    rw [cols,card_range]
    exact_mod_cast (show 1421 - size x + 1 ≤ 1422 by omega)
  have hu := h.trans (mul_le_mul_of_nonneg_right hn (sum_nonneg fun _ _ => sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left hu (vol_nonneg x)).trans ?_
  rw [mul_left_comm,upperSlice]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [mul_pow,sq_abs,←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one (upper_nonneg (cols_bound hj)) (upper_le_one _) (by decide : 2 ≠ 0))
      (vol_nonneg x)) (sq_nonneg _)

#print axioms cols_bound
#print axioms round_eq
#print axioms true_eq
#print axioms round_norm
#print axioms true_norm
#print axioms joint_norm
#print axioms square_norm
#print axioms upperSlice_nonneg
#print axioms norm_square
end PrimeGap37.RoughCost
end

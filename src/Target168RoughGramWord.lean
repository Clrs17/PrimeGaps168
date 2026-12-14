import Target168RoughMatrixRow

/-! target168_rough_integer.md §§2,4. All nine signed coefficient
    pairs, retaining both ways the distinguished coordinates can coincide. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughCost
open Helmert.SmallTail hiding scaled profile
open Helmert.SmallGram
open RoughMass (upper delta delta_pos mass_le upper_le_one)
open RoughDice (uniform finiteBase)
variable {k j : ℕ}

open RoughWitness (profile)
def pairWord (l t : Slot) (j : ℕ) : ℤ :=
  RoughMass.word j * profile l j * profile t j
def matrix (l t : Slot) : Polynomial ℤ :=
  ∑ z : Label, Polynomial.monomial z.val (pairWord l t z.val)
def gram (k : ℕ) (l t : Slot) : Polynomial ℤ :=
  matrix l t * matrix 0 0 ^ (k-1) +
    (k-1) • (matrix l 0 * matrix 0 t * matrix 0 0 ^ (k-2))
def pairSum (k y : ℕ) (A : IntegerTable) : ℤ :=
  ∑ l, ∑ t, A l y * A t y * (gram k l t).coeff y
def includeZ := Polynomial.mapRingHom (Int.castRingHom ℝ)
attribute [local irreducible] RoughMass.word profile

theorem row_scale (hj : j ≤ 1421) (l t : Slot) :
    mass j * rows l j * rows t j = (pairWord l t j:ℝ) := by
  rw [rows,rows,mul_assoc (mass j),mul_mul_mul_comm (sigma j) _ (sigma j)]
  have h : (radix:ℝ) = RoughMass.base * (2:ℝ)^84 := by
    norm_num [radix,RoughMass.base]
  rw [←sq,←mul_assoc (mass j),sigma_square hj,h,RoughMass.upper,
    RoughMass.U_word,pairWord,phi,scaled,scaled]
  push_cast
  have hp := RoughMass.base_pos
  field_simp

theorem mark_matrix (l t : Slot) :
    P none rows l t = ∑ z : Label, Polynomial.monomial z.val
      (mass z.val * rows l z.val * rows t z.val) := by
  rw [P,Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  let _ : Unique (Fin (width none)) := (inferInstance : Unique (Fin 1))
  rw [Fintype.sum_unique]
  change Polynomial.monomial (1*z.val+0) _ = _
  rw [one_mul,add_zero]
  rfl

theorem matrix_real (l t : Slot) : includeZ (matrix l t) = P none rows l t := by
  rw [matrix,map_sum,mark_matrix]
  refine sum_congr rfl fun z _ => ?_
  rw [row_scale (Nat.le_of_lt_succ z.isLt)]
  exact Polynomial.map_monomial (Int.castRingHom ℝ)

attribute [local irreducible] matrix P includeZ

private theorem move_poly (f : Polynomial ℤ →+* Polynomial ℝ)
    (a b c d : Polynomial ℤ) (k : ℕ) :
    f (a * b ^ (k-1) + (k-1) • (c*d*b^(k-2))) =
      f a * f b ^ (k-1) + (k-1) • (f c*f d*f b^(k-2)) := by
  simp only [map_add,map_mul,map_pow,map_nsmul]

theorem gram_real (k : ℕ) (l t : Slot) :
    includeZ (gram k l t) = G none rows k l t := by
  have h := move_poly includeZ (matrix l t) (matrix 0 0) (matrix l 0) (matrix 0 t) k
  rw [matrix_real,matrix_real,matrix_real,matrix_real] at h
  exact h

theorem gram_coeff (k y : ℕ) (l t : Slot) :
    ((gram k l t).coeff y:ℝ) = (G none rows k l t).coeff y := by
  rw [←gram_real,includeZ]
  change _ = ((gram k l t).map (Int.castRingHom ℝ)).coeff y
  rw [Polynomial.coeff_map]
  rfl

theorem pair_real (k y : ℕ) {A : IntegerTable} {α : Entries} {c : ℝ}
    (he : ∀ l y, (A l y:ℝ) = c * α l y) :
    (pairSum k y A:ℝ) = c^2 * contracted none rows α k y 0 := by
  rw [pairSum,Int.cast_sum,contracted,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [Int.cast_sum,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Int.cast_mul,Int.cast_mul,he,he,gram_coeff,width,one_mul,add_zero]
  ring

theorem word_at_level (k : ℕ) {y : ℕ} (hy : y ≤ 1421)
    {A : IntegerTable} {α : Entries} {c : ℝ}
    (he : ∀ l y, (A l y:ℝ) = c * α l y) :
    (k:ℝ) * (pairSum k y A:ℝ) = c^2 * ((radix:ℝ)^k * boxSum k y α) := by
  rw [pair_real k y he,mul_left_comm,same_boxes α k hy]

#print axioms row_scale
#print axioms mark_matrix
#print axioms matrix_real
#print axioms gram_real
#print axioms gram_coeff
#print axioms pair_real
#print axioms word_at_level
end PrimeGap37.RoughCost
end

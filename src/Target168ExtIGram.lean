import Target168ExtIData

/-! Package I, contraction layer. target168_rough_integer.md §6.

    The nine slot pairs are contracted against the reversed finite
    polynomial of the same length 1422, so that the whole denominator sum
    is the single coefficient of degree 1421 of one product.  Nothing is
    truncated here: the coefficient identity is exact. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtI
open PrimeGap37.RoughCost
open PrimeGap37.RoughPack
set_option exponentiation.threshold 100000
set_option maxRecDepth 3200
set_option maxHeartbeats 1600000
attribute [local irreducible] matrix pairWord RoughWitness.weight RoughMass.word

theorem matrix_coeff (l t : Fin 9) {i : ℕ} (hi : i ≤ 1421) :
    (matrix l t).coeff i = pairWord l t i := by
  have h : i < 1422 := by omega
  rw [matrix, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (⟨i, h⟩ : Fin 1422)]
  · rw [Polynomial.coeff_monomial, ite_eq_left rfl]
  · intro z _ hz
    rw [Polynomial.coeff_monomial, ite_eq_right]
    intro he
    exact hz (Fin.ext he)
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- The signed contraction weights of the denominator, on the original table. -/
def qD (l t : Fin 9) (y : ℕ) : ℤ :=
  RoughWitness.weight l y * RoughWitness.weight t y

noncomputable def QD (l t : Fin 9) : Polynomial ℤ := back 1421 (qD l t)

/-- The inner sum of §6: the 37 axis normalization is still inside. -/
noncomputable def SD : Polynomial ℤ :=
  ∑ l : Fin 9, ∑ t : Fin 9,
    (matrix l t * matrix 0 0 + 36 • (matrix l 0 * matrix 0 t)) * QD l t

private theorem gram37_identity (A B C : Polynomial ℤ) :
    A * B ^ 36 + 36 • (C * B ^ 35) = B ^ 35 * (A * B + 36 • C) := by
  simp only [nsmul_eq_mul]
  ring

theorem gram37_eq (l t : Fin 9) :
    gram 37 l t = matrix 0 0 ^ 35 * (matrix l t * matrix 0 0 + 36 • (matrix l 0 * matrix 0 t)) :=
  gram37_identity (matrix l t) (matrix 0 0) (matrix l 0 * matrix 0 t)

/-- The denominator word is the coefficient of degree 1421 of one product. -/
theorem dWord_eq : dWord = (matrix 0 0 ^ 35 * SD).coeff 1421 := by
  have h1 : dWord = ∑ y ∈ range 1422, ∑ l : Fin 9, ∑ t : Fin 9,
      RoughWitness.weight l y * RoughWitness.weight t y * (gram 37 l t).coeff y := by
    rw [dWord]
    refine sum_congr rfl fun y _ => ?_
    rw [pairSum]
  rw [h1]
  have h2 : (∑ y ∈ range 1422, ∑ l : Fin 9, ∑ t : Fin 9,
      RoughWitness.weight l y * RoughWitness.weight t y * (gram 37 l t).coeff y) =
      ∑ l : Fin 9, ∑ t : Fin 9, ∑ y ∈ range 1422, qD l t y * (gram 37 l t).coeff y := by
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_comm]
    simp only [qD]
  rw [h2]
  have h3 : ∀ l t : Fin 9, (∑ y ∈ range 1422, qD l t y * (gram 37 l t).coeff y) =
      (gram 37 l t * QD l t).coeff 1421 := by
    intro l t
    rw [QD, back_contraction]
  simp only [h3]
  have h4 : (∑ l : Fin 9, ∑ t : Fin 9, (gram 37 l t * QD l t).coeff 1421) =
      (∑ l : Fin 9, ∑ t : Fin 9, gram 37 l t * QD l t).coeff 1421 := by
    simp only [Polynomial.finsetSum_coeff]
  rw [h4]
  have h5 : (∑ l : Fin 9, ∑ t : Fin 9, gram 37 l t * QD l t) = matrix 0 0 ^ 35 * SD := by
    simp only [gram37_eq, SD]
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_assoc]
  rw [h5]

/-! ### Signed coefficient envelopes, only through the read position -/

def capM : ℤ := 2^190
def capQ : ℤ := 2^98
def capM2 : ℤ := 1422 * (capM * capM)
def capS : ℤ := capM2 + 36 * capM2
def capInner : ℤ := 1422 * (capS * capQ)
def capSD : ℤ := (9:ℤ) * ((9:ℤ) * capInner)
def capPow : ℤ := (1422 * capM)^35
def capProd : ℤ := 1422 * (capPow * 2^574)

theorem matrix_small (l t : Fin 9) : Small (matrix l t) 1421 capM := by
  intro i hi
  rw [matrix_coeff l t hi]
  exact pairWord_cap l t hi

theorem QD_small (l t : Fin 9) : Small (QD l t) 1421 capQ := by
  intro i hi
  rw [QD, back_coeff _ hi, qD, abs_mul]
  have h1 : |RoughWitness.weight l (1421-i)| ≤ 2^49 := by
    rw [← wgtAt_eq l (by omega)]
    exact wgtAt_cap l _
  have h2 : |RoughWitness.weight t (1421-i)| ≤ 2^49 := by
    rw [← wgtAt_eq t (by omega)]
    exact wgtAt_cap t _
  calc |RoughWitness.weight l (1421-i)| * |RoughWitness.weight t (1421-i)|
      ≤ 2^49 * 2^49 := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    _ = capQ := by norm_num [capQ]

theorem inner_small (l t : Fin 9) :
    Small ((matrix l t * matrix 0 0 + 36 • (matrix l 0 * matrix 0 t)) * QD l t) 1421 capInner := by
  have h1 : Small (matrix l t * matrix 0 0) 1421 capM2 := (matrix_small l t).mul (matrix_small 0 0)
  have h2 : Small (matrix l 0 * matrix 0 t) 1421 capM2 := (matrix_small l 0).mul (matrix_small 0 t)
  have h3 : Small (36 • (matrix l 0 * matrix 0 t)) 1421 (36 * capM2) := h2.times 36
  exact (h1.add h3).mul (QD_small l t)

theorem SD_small_aux :
    Small (∑ l : Fin 9, ∑ t : Fin 9,
        (matrix l t * matrix 0 0 + 36 • (matrix l 0 * matrix 0 t)) * QD l t) 1421 capSD := by
  have h1 : ∀ l ∈ (univ : Finset (Fin 9)),
      Small (∑ t : Fin 9, (matrix l t * matrix 0 0 + 36 • (matrix l 0 * matrix 0 t)) * QD l t)
        1421 ((9:ℤ) * capInner) := by
    intro l _
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using
      (Small.sum (s := (univ : Finset (Fin 9)))
        (f := fun t => (matrix l t * matrix 0 0 + 36 • (matrix l 0 * matrix 0 t)) * QD l t)
        (fun t _ => inner_small l t))
  simpa only [capSD, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using
    (Small.sum (s := (univ : Finset (Fin 9)))
      (f := fun l => ∑ t : Fin 9,
        (matrix l t * matrix 0 0 + 36 • (matrix l 0 * matrix 0 t)) * QD l t)
      (fun l hl => h1 l hl))

theorem SD_small : Small SD 1421 capSD := by
  unfold SD
  exact SD_small_aux

/-- The inner base of the denominator readout is `2^576`. -/
theorem SD_lt_half : Small SD 1421 (2^574) :=
  SD_small.weaken (by decide +kernel)

theorem power_small : Small (matrix 0 0 ^ 35) 1421 capPow :=
  (matrix_small 0 0).pow 35

theorem product_small : Small (matrix 0 0 ^ 35 * SD) 1421 capProd :=
  power_small.mul SD_lt_half

/-- The outer base of the denominator readout is `2^8192`. -/
theorem product_lt_half : Small (matrix 0 0 ^ 35 * SD) 1421 (2^8190) :=
  product_small.weaken (by decide +kernel)

#print axioms gram37_eq
#print axioms inner_small
#print axioms SD_small_aux
#print axioms power_small
#print axioms matrix_coeff
#print axioms dWord_eq
#print axioms matrix_small
#print axioms QD_small
#print axioms SD_small
#print axioms SD_lt_half
#print axioms product_small
#print axioms product_lt_half
end PrimeGap37.ExtI
end

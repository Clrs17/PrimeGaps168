import Target168ExtIGram
import Target168ExtLStage
import Target168ExtJErase
import Target168RoughPriceRead

/-! target168_rough_integer.md §§2,4–6,9. The second contraction includes the
signed bin price and both copies of the original erased column. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtI
open RoughCost RoughPack Helmert.SmallGram
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 1050
set_option exponentiation.threshold 100000
set_option pp.maxSteps 350

attribute [local irreducible] RoughWitness.weight RoughWitness.profile matrix pairWord
  RoughMass.word eraseWord avgWord priceRadix nWord

theorem avg_bound {y : ℕ} (hy : y ≤ 1421) : |avgWord y| ≤ 2^319 := by
  unfold avgWord
  apply (abs_sum_le_sum_abs _ _).trans
  have h : ∀ i ∈ range 720, |(paired i : ℤ) * rate (20*y+i+1)| ≤
      (paired i : ℤ)*2^127 := by
    intro i hi
    have := mem_range.mp hi
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (paired i : ℤ))]
    exact mul_le_mul_of_nonneg_left (rate_bound (by omega)) (by positivity)
  apply (sum_le_sum h).trans
  rw [←sum_mul,←Nat.cast_sum,all_dice]
  decide +kernel

def qN (l t : Slot) (y : ℕ) : ℤ := avgWord y * (eraseWord l y * eraseWord t y)

theorem qN_small (l t : Slot) : Small (back 1421 (qN l t)) 1421 (2^751) := by
  apply back_small
  intro i hi
  rw [qN,abs_mul,abs_mul]
  have h := mul_le_mul (ExtA.erase_cap l hi) (ExtA.erase_cap t hi)
    (abs_nonneg _) (by positivity)
  exact (mul_le_mul (avg_bound hi) h (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (by positivity)).trans (by decide +kernel)

inductive Bill | den | num
def count : Bill → ℕ | .den => 36 | .num => 35
def degree : Bill → ℕ | .den => 35 | .num => 34
def innerBase : Bill → ℕ | .den => 2^576 | .num => 2^1280
def outerBase : ℕ := 2^8192
def weight : Bill → Slot → Slot → ℕ → ℤ | .den => qD | .num => qN
def billValue : Bill → ℤ | .den => dWord | .num => nWord

def factor (r : Bill) (l t : Slot) : Polynomial ℤ :=
  (matrix l t * matrix 0 0 + count r • (matrix l 0 * matrix 0 t)) *
    back 1421 (weight r l t)
def coreSum (r : Bill) := ∑ l, ∑ t, factor r l t
def receiptPoly (r : Bill) := matrix 0 0 ^ degree r * coreSum r

private theorem gram36_identity (A B C : Polynomial ℤ) :
    A*B^35 + 35 • (C*B^34) = B^34 * (A*B + 35 • C) := by
  simp only [nsmul_eq_mul]
  ring

theorem gram36_eq (l t : Slot) :
    gram 36 l t = matrix 0 0 ^ 34 * (matrix l t * matrix 0 0 + 35 • (matrix l 0 * matrix 0 t)) := by
  unfold gram
  exact gram36_identity (matrix l t) (matrix 0 0) (matrix l 0 * matrix 0 t)

attribute [local irreducible] gram dWord SD QD qD qN

theorem nWord_expansion : nWord = ∑ y ∈ range 1422, ∑ l : Slot, ∑ t : Slot,
    qN l t y * (gram 36 l t).coeff y := by
  rw [nWord]
  refine sum_congr rfl fun y _ => ?_
  rw [pairSum,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [qN, mul_assoc (avgWord y) (eraseWord l y * eraseWord t y)]

private theorem read_sum {k : ℕ} (r : Bill)
    (hg : ∀ l t : Slot, gram k l t =
      matrix 0 0 ^ degree r * (matrix l t * matrix 0 0 + count r • (matrix l 0 * matrix 0 t))) :
    (receiptPoly r).coeff 1421 =
    ∑ y ∈ range 1422, ∑ l : Slot, ∑ t : Slot, weight r l t y * (gram k l t).coeff y := by
  have h (l t : Slot) :
      (matrix 0 0 ^ degree r * factor r l t).coeff 1421 =
        ∑ y ∈ range 1422, weight r l t y * (gram k l t).coeff y := by
    unfold factor
    refine Eq.trans ?_ (back_contraction (gram k l t) 1421 (weight r l t))
    rw [←mul_assoc,←hg]
  unfold receiptPoly coreSum
  simp only [mul_sum,Polynomial.finsetSum_coeff]
  simp_rw [h]
  calc
    _ = ∑ l : Slot, ∑ y ∈ range 1422, ∑ t : Slot, weight r l t y * (gram k l t).coeff y := by
      apply sum_congr rfl
      intro l _
      rw [sum_comm]
    _ = _ := sum_comm

theorem nWord_eq : nWord = (receiptPoly .num).coeff 1421 := by
  have hg (l t : Slot) : gram 36 l t =
      matrix 0 0 ^ degree .num * (matrix l t * matrix 0 0 + count .num • (matrix l 0 * matrix 0 t)) := by
    rw [degree,count,gram36_eq]
  have h := read_sum .num hg
  simp only [weight] at h
  exact nWord_expansion.trans h.symm

theorem receipt_eq (r : Bill) : (receiptPoly r).coeff 1421 = billValue r := by
  cases r with
  | num => rw [billValue,nWord_eq]
  | den =>
    have hg (l t : Slot) : gram 37 l t =
        matrix 0 0 ^ degree .den * (matrix l t * matrix 0 0 + count .den • (matrix l 0 * matrix 0 t)) := by
      rw [degree,count,gram37_eq]
    rw [read_sum .den hg,billValue,dWord]
    simp only [pairSum,weight,qD]

#print axioms nWord_expansion
def qLimit : Bill → ℤ | .den => 2^98 | .num => 2^751
def factorLimit (r : Bill) := (1422:ℤ)*((capM2 + (count r:ℤ)*capM2) * qLimit r)
def sumLimit (r : Bill) := 9 * (9 * factorLimit r)
def totalLimit (r : Bill) := 1422 * (((1422*capM)^degree r)*sumLimit r)

set_option maxRecDepth 3200
theorem factor_small (r : Bill) (l t : Slot) : Small (factor r l t) 1421 (factorLimit r) := by
  have hw : Small (back 1421 (weight r l t)) 1421 (qLimit r) := by
    cases r
    · simpa only [weight,qLimit,QD,capQ] using QD_small l t
    · simpa only [weight,qLimit] using qN_small l t
  have h1 : Small (matrix l t * matrix 0 0) 1421 capM2 := (matrix_small l t).mul (matrix_small 0 0)
  have h2 : Small (matrix l 0 * matrix 0 t) 1421 capM2 := (matrix_small l 0).mul (matrix_small 0 t)
  unfold factor
  exact (h1.add (h2.times (count r))).mul hw

theorem core_small (r : Bill) : Small (coreSum r) 1421 (sumLimit r) := by
  have h (l : Slot) : Small (∑ t, factor r l t) 1421 (9 * factorLimit r) :=
    (Small.sum (s:=univ) (f:=factor r l) (fun t _ => factor_small r l t)).weaken (by simp)
  unfold coreSum
  exact (Small.sum (s:=univ) (f:=fun l => ∑ t, factor r l t)
    (fun l _ => h l)).weaken (by simp [sumLimit])

theorem outer_small (r : Bill) : Small (receiptPoly r) 1421 (totalLimit r) := by
  unfold receiptPoly
  exact ((matrix_small 0 0).pow (degree r)).mul (core_small r)

theorem base_limits (r : Bill) :
    1 < innerBase r ∧ sumLimit r < half (innerBase r) ∧ totalLimit r < half outerBase := by
  cases r <;> decide +kernel

#print axioms avg_bound
#print axioms qN_small
#print axioms gram36_eq
#print axioms nWord_eq
#print axioms receipt_eq
#print axioms factor_small
#print axioms core_small
#print axioms outer_small
#print axioms base_limits

end PrimeGap37.ExtI
end

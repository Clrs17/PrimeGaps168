import Target168RoughRoundedRate

/-! target168_rough_integer.md §4. The auxiliary square root appears
    only in a polynomial identity. The physical row is still trialAt
    on the frozen table with all 37 or the retained 36 coordinates. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughCost
open Helmert.SmallTail
open Helmert.SmallGram
open RoughMass (upper delta delta_pos mass_le upper_le_one)
open RoughDice (uniform finiteBase)
variable {k j : ℕ}

def sigma (j : ℕ) := Real.sqrt ((radix:ℝ)*upper j / mass j)
def factors (x : Codes k) := ∏ i, sigma (vector x i)
def rows : Entries := fun l j => sigma j * phi l j
attribute [local irreducible] RoughMass.U RoughMass.word phi theta

theorem sigma_square (hj : j ≤ 1421) :
    mass j * sigma j ^ 2 = radix * upper j := by
  have h := uniform_mass hj
  have hm : 0 < mass j := (by norm_num : (0:ℝ) < 1/4).trans_le h
  have hp := upper_nonneg hj
  rw [sigma,Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hm.ne']

theorem scale_factor (x : Codes k) :
    labelValue .original x * factors x ^ 2 = (radix:ℝ)^k * vol x := by
  have hp : (radix:ℝ)^k = ∏ _ : Fin k, (radix:ℝ) := by
    rw [prod_const,card_univ,Fintype.card_fin]
  rw [label_original,factors,←prod_pow,←prod_mul_distrib,hp,vol,←prod_mul_distrib]
  exact prod_congr rfl fun i _ => sigma_square (range_of x i)

theorem mark_eq (l : Slot) (a : Fin k) (x : Codes k) :
    line rows l a (vector x) = factors x * line phi l a (vector x) := by
  rw [line,line,factors,←prod_mul_distrib]
  rfl

theorem row_eq (l : Slot) (x : Codes k) :
    row rows l (vector x) = factors x * row phi l (vector x) := by
  simp only [row,mark_eq,mul_sum]

theorem row_combined (α : Entries) (x : Codes k) :
    trialAt rows α (vector x) = factors x * trialAt phi α (vector x) := by
  rw [trialAt,trialAt,mul_sum]
  exact sum_congr rfl fun l _ => by rw [row_eq,mul_left_comm]

theorem cell_eq (α : Entries) (x : Codes k) :
    labelValue .original x * trialAt rows α (vector x)^2 =
    (radix:ℝ)^k * (vol x * trialAt phi α (vector x)^2) := by
  rw [row_combined,mul_pow,←mul_assoc,scale_factor,mul_assoc]

theorem original_only (α : Entries) (y : ℕ) :
    pricedGram .original rows α k y = contracted none rows α k y 0 := by
  let _ : Unique (Fin (width (mode .original))) := (inferInstance : Unique (Fin 1))
  rw [pricedGram,Fintype.sum_unique,selectGrade,one_mul]
  rfl

def boxSum (k y : ℕ) (α : Entries) :=
  ∑ x : Codes k, if size x = y then vol x * trialAt phi α (vector x)^2 else 0

theorem same_boxes (α : Entries) (k : ℕ) {y : ℕ} (hy : y ≤ 1421) :
    (k:ℝ) * contracted none rows α k y 0 = (radix:ℝ)^k * boxSum k y α := by
  rw [←original_only,priced_formula _ _ _ _ hy,boxSum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [cell_eq,mul_ite,mul_zero]

#print axioms sigma_square
#print axioms scale_factor
#print axioms mark_eq
#print axioms row_eq
#print axioms row_combined
#print axioms cell_eq
#print axioms original_only
#print axioms same_boxes
end PrimeGap37.RoughCost
end

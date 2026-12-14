import Target168RoughMassErase

/-! target168_rough_integer.md §1. A single absolute error with
    constant 152 for the physical 36-axis product and its two erasures. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughCost
open Helmert.SmallTail hiding fee
open Helmert.SmallGram hiding delta
open RoughMass (upper delta delta_pos mass_le upper_le_one)
open RoughDice (uniform finiteBase)
variable {k j : ℕ}

open RoughPrice (physical outer auxCost units)
open RoughDice (Throws offered)
def major : ℝ := 2^31
def cost := major * (152 * delta * 1422)
attribute [local irreducible] units

theorem major_pos : 0 < major := by norm_num [major]
theorem cost_nonneg : 0 ≤ cost := by
  have h := delta_pos
  have k := major_pos
  unfold cost
  positivity

theorem max_rate (hj : j ≤ 29140) : |physical j| ≤ major := by
  rw [physical]
  split
  · rw [abs_of_nonneg (RoughPrice.inner_range _).1.le]
    exact (RoughPrice.inner_range _).2.trans (by norm_num [major])
  let u := (j-26249)/2
  have hp : 1 ≤ (units u:ℝ) := by
    exact_mod_cast (RoughPrice.units_pos u (by unfold u; omega))
  rw [abs_of_nonpos (RoughPrice.outer_nonpos _),outer,neg_div,neg_neg]
  exact (div_le_self (by norm_num [auxCost]) hp).trans (by norm_num [auxCost,major])

theorem max_uniform (n k : ℕ) : |uniform n k| ≤ major := by
  have h : ∀ d : Throws n, |offered (k+RoughDice.total d)| ≤ major :=
    fun _ => max_rate (min_le_right _ _)
  rw [uniform,abs_div,abs_of_pos (by positivity : (0:ℝ) < 40^n),
    div_le_iff₀ (by positivity : (0:ℝ) < 40^n),RoughDice.raw]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun d _ => h d)).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fun,nsmul_eq_mul,Fintype.card_fin,Fintype.card_fin]
  push_cast
  exact (mul_comm _ _).le

theorem squared_loss (x : Codes 36) :
    |vol x * round x ^ 2 - labelValue .original x * trueErase x ^ 2| ≤
    152 * delta * 1422 * upperSlice x := by
  have ht : trueErase x^2 ≤ norm x^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (true_norm x) 2
  have h₀ := mul_le_mul (box_loss x) ht (sq_nonneg _) ((sub_nonneg.mpr (label_le x)).trans
    (box_loss x))
  have h₁ := mul_le_mul_of_nonneg_left (square_norm x) (vol_nonneg x)
  have h₂ := mul_le_mul_of_nonneg_left (norm_square x)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 152) delta_pos.le)
  have id : vol x * round x ^ 2 - labelValue .original x * trueErase x ^ 2 =
      vol x * (round x ^ 2 - trueErase x ^ 2) +
        (vol x - labelValue .original x) * trueErase x ^ 2 := by ring
  rw [id]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (vol_nonneg x),abs_of_nonneg
    (mul_nonneg (sub_nonneg.mpr (label_le x)) (sq_nonneg _))]
  linear_combination h₀ + h₁ + h₂

def roundedLabel (x : Codes 36) := vol x * round x ^ 2
def actualLabel (x : Codes 36) := labelValue .original x * trueErase x ^ 2

theorem priced_loss (x : Codes 36) :
    uniform 36 (40*size x) * roundedLabel x ≤
      uniform 36 (40*size x) * actualLabel x + cost * upperSlice x := by
  rw [←sub_le_iff_le_add',←mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,cost,mul_assoc major]
  exact mul_le_mul (max_uniform _ _) (squared_loss x) (abs_nonneg _) major_pos.le

#print axioms major_pos
#print axioms cost_nonneg
#print axioms max_rate
#print axioms max_uniform
#print axioms squared_loss
#print axioms priced_loss
end PrimeGap37.RoughCost
end

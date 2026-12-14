import Target168RoughMassWord
import Target168RoughSigned

/-! target168_rough_integer.md §1. Complete retained boxes, before
    comparing either sign of the physical price. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughCost
open Helmert.SmallTail hiding fee
open Helmert.SmallGram hiding delta
open RoughMass (upper delta delta_pos mass_le upper_le_one)
open RoughDice (uniform finiteBase)
variable {k j : ℕ}

/- The identical rational erasure word is supplied by
   SmallGram.wordMass in Target168HelmCertSmallFixedMass. -/

theorem upper_nonneg (hj : j ≤ 1421) : 0 ≤ upper j :=
  (mass_bounds hj).1.trans (mass_le hj)

theorem relative (hj : j ≤ 1421) : upper j - mass j ≤ 4*delta*upper j := by
  have h := (uniform_mass hj).trans (mass_le hj)
  have ht := mul_le_mul_of_nonneg_left h delta_pos.le
  have hu := (le_abs_self _).trans (RoughMass.error hj)
  linarith only [hu,ht]

def vol (x : Codes k) := ∏ i, upper (vector x i)

theorem range_of (x : Codes k) (i : Fin k) : vector x i ≤ 1421 := Nat.le_of_lt_succ (x i).isLt

theorem vol_nonneg (x : Codes k) : 0 ≤ vol x :=
  prod_nonneg fun i _ => upper_nonneg (range_of x i)

theorem label_le (x : Codes k) : labelValue .original x ≤ vol x := by
  rw [label_original]
  exact prod_le_prod₀ (fun i _ => (mass_bounds (range_of x i)).1) (fun i _ => mass_le (range_of x i))

theorem prod_loss (x : Codes k) (s : Finset (Fin k)) :
    (∏ i ∈ s, upper (vector x i)) - (∏ i ∈ s, mass (vector x i)) ≤
      s.card * (4*delta) * (∏ i ∈ s, upper (vector x i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    have hm := (mass_bounds (range_of x i)).1
    have hp : 0 ≤ ∏ a ∈ s, upper (vector x a) :=
      prod_nonneg fun a _ => upper_nonneg (range_of x a)
    have h₀ := mul_le_mul_of_nonneg_right (relative (range_of x i)) hp
    have h₁ := mul_le_mul_of_nonneg_left ih hm
    have h₂ := mul_le_mul_of_nonneg_right (mass_le (range_of x i))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg s.card) (mul_nonneg
        (by norm_num : (0:ℝ) ≤ 4) delta_pos.le)) hp)
    linear_combination h₀ + h₁ + h₂

theorem box_loss (x : Codes 36) :
    vol x - labelValue .original x ≤ 144*delta*vol x := by
  rw [label_original,vol]
  have h := prod_loss x univ
  rw [card_univ,Fintype.card_fin,Nat.cast_ofNat,show (36:ℝ)*(4*delta)=144*delta by ring] at h
  exact h

#print axioms upper_nonneg
#print axioms relative
#print axioms range_of
#print axioms vol_nonneg
#print axioms label_le
#print axioms prod_loss
#print axioms box_loss
end PrimeGap37.RoughCost
end

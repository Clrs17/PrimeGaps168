import Target168ExtW6SmallPrimes

/-!
The corrected rank-two moving column of Song--Yue 80:1551--1553.
The zero extension at a nonunit short label is kept explicitly.
-/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtW6

open RoughInitial

section Prime
variable {p : ℕ} [Fact p.Prime] (χ : AddChar (ZMod p) ℂ)

/-- `t_p(z,m)` with the original unit support and scalar correction. -/
def correctedColumn (z : Root p) (m : ZMod p) : ℂ :=
  if h : IsUnit m then trace2 χ (z/h.unit) - threeHalfInv p else 0

theorem correctedColumn_of_unit (z : Root p) {m : ZMod p} (hm : IsUnit m) :
    correctedColumn χ z m = trace2 χ (z/hm.unit) - threeHalfInv p := by
  rw [correctedColumn, dite_eq_left hm]

theorem correctedColumn_of_not_unit (z : Root p) {m : ZMod p} (hm : ¬IsUnit m) :
    correctedColumn χ z m = 0 := by
  rw [correctedColumn, dite_eq_right hm]

theorem correctedColumn_zero (z : Root p) : correctedColumn χ z 0 = 0 := by
  apply correctedColumn_of_not_unit
  exact not_isUnit_zero

theorem normalizedTransform3_eq_correctedColumn (hi : Function.Injective χ)
    (A d : Root p) :
    normalizedTransform3 χ A (d : ZMod p) = correctedColumn χ (-A) (d : ZMod p) := by
  have hd : IsUnit (d : ZMod p) := isUnit_iff_ne_zero.mpr (Units.ne_zero d)
  have heq : hd.unit = d := Units.ext hd.unit_spec
  rw [normalizedTransform3_nonzero χ hi, correctedColumn, dite_eq_left hd, heq]

theorem correctedColumn_unit_norm_le (hi : Function.Injective χ)
    (z : Root p) {m : ZMod p} (hm : IsUnit m) :
    ‖correctedColumn χ z m‖ ≤ Real.sqrt p + 1 := by
  have h := normalizedTransform3_norm_le χ hi (-z) (m : ZMod p)
  rw [← hm.unit_spec, normalizedTransform3_eq_correctedColumn χ hi] at h
  simpa only [neg_neg, hm.unit_spec] using h

#print axioms correctedColumn_of_unit
#print axioms correctedColumn_of_not_unit
#print axioms correctedColumn_zero
#print axioms normalizedTransform3_eq_correctedColumn
#print axioms correctedColumn_unit_norm_le
end Prime
end PrimeGap37.ExtW6
end

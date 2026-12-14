import Target168HelmCertReplayExact

/-! Package J. target168_helmcert_smalltail.md §13.8 and §§14.5, 14.11–12.

The sharpest form of what is left. The upstream identity
`Spread.advanced_eq` needs only two packed inputs, so the twelve readout
equalities of formal/Target168RoughValues.lean are equivalent to

  (D) the two packed inputs are the original data
      (`inputMatrix`, `inputPrice`);
  (C) the widened readout of those inputs evaluates to the committed integer.

Neither obligation is assumed to be an equality of readouts, and neither is
discharged here. -/

open MeasureTheory Finset
open scoped Classical ENNReal

namespace PrimeGap37.ExtJ
noncomputable section
open Helmert.SmallGram
open Helmert.SmallTail

/-- One evaluated readout on verified inputs gives one requested equality. -/
theorem value_I_of_inputs (h : OriginalBounds) (p : Row)
    (a x : PackedPairs) (ha : inputMatrix p a) (hx : inputPrice p .I x)
    (hc : Spread.advanced p .I a x = committed p .I) : rawI p = readoutI p :=
  (Spread.advanced_eq h ha hx).symm.trans hc

theorem value_J_of_inputs (h : OriginalBounds) (p : Row)
    (a x : PackedPairs) (ha : inputMatrix p a) (hx : inputPrice p .J x)
    (hc : Spread.advanced p .J a x = committed p .J) : rawJ p = readoutJ p :=
  (Spread.advanced_eq h ha hx).symm.trans hc

theorem value_K_of_inputs (h : OriginalBounds) (p : Row)
    (a x : PackedPairs) (ha : inputMatrix p a) (hx : inputPrice p .K x)
    (hc : Spread.advanced p .K a x = committed p .K) : rawK p = readoutK p :=
  (Spread.advanced_eq h ha hx).symm.trans hc

/-- Obligations (D) and (C) give the twelve readout equalities. -/
theorem values_of_inputs (h : OriginalBounds)
    (A : Row → PackedPairs) (X : Row → ReceiptLine → PackedPairs)
    (ha : ∀ p, inputMatrix p (A p)) (hx : ∀ p r, inputPrice p r (X p r))
    (hc : ∀ p r, Spread.advanced p r (A p) (X p r) = committed p r) :
    (∀ p, rawI p = readoutI p) ∧ (∀ p, rawJ p = readoutJ p) ∧ (∀ p, rawK p = readoutK p) :=
  ⟨fun p => value_I_of_inputs h p (A p) (X p .I) (ha p) (hx p .I) (hc p .I),
   fun p => value_J_of_inputs h p (A p) (X p .J) (ha p) (hx p .J) (hc p .J),
   fun p => value_K_of_inputs h p (A p) (X p .K) (ha p) (hx p .K) (hc p .K)⟩

/-- The original integer criterion for every gate. -/
theorem receipt_of_inputs (h : OriginalBounds)
    (A : Row → PackedPairs) (X : Row → ReceiptLine → PackedPairs)
    (ha : ∀ p, inputMatrix p (A p)) (hx : ∀ p r, inputPrice p r (X p r))
    (hc : ∀ p r, Spread.advanced p r (A p) (X p r) = committed p r) (p : Row) :
    WordReceipt p :=
  integer_from_values p
    (value_I_of_inputs h p (A p) (X p .I) (ha p) (hx p .I) (hc p .I))
    (value_J_of_inputs h p (A p) (X p .J) (ha p) (hx p .J) (hc p .J))
    (value_K_of_inputs h p (A p) (X p .K) (ha p) (hx p .K) (hc p .K))

/-- The upstream conclusion of `through_values`. -/
theorem through_of_inputs (hD : D ≤ RoughBook.denom) (h : OriginalBounds)
    (A : Row → PackedPairs) (X : Row → ReceiptLine → PackedPairs)
    (ha : ∀ p, inputMatrix p (A p)) (hx : ∀ p r, inputPrice p r (X p r))
    (hc : ∀ p r, Spread.advanced p r (A p) (X p r) = committed p r) :
    signedBase - upperCuts -
      GateAuditFailures.Jfail GateAuditFrozen.fixed / divisor ≤ tierSigned true :=
  through_values hD (values_of_inputs h A X ha hx hc).1
    (values_of_inputs h A X ha hx hc).2.1 (values_of_inputs h A X ha hx hc).2.2

#print axioms value_I_of_inputs
#print axioms value_J_of_inputs
#print axioms value_K_of_inputs
#print axioms values_of_inputs
#print axioms receipt_of_inputs
#print axioms through_of_inputs

end
end PrimeGap37.ExtJ

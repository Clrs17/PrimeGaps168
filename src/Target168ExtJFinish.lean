import Target168ExtJBits
import Target168ExtJErase
/-! §14.8 and §14.12. Exact joins between nine modular rows,
the wide multiplication, and the original coefficient. -/
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 3000000
attribute [local irreducible] narrowMod splitBase largeBase smallBase edge
  bitPrice bitAxes rowValue Spread.stepWord intX intA intPrice intC powerMod

theorem nine_combine (p : Row) (r : ReceiptLine) (a x : PackedPairs)
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 : ℤ}
    (h0 : rowValue p r a x 0 = v0)
    (h1 : rowValue p r a x 1 = v1)
    (h2 : rowValue p r a x 2 = v2)
    (h3 : rowValue p r a x 3 = v3)
    (h4 : rowValue p r a x 4 = v4)
    (h5 : rowValue p r a x 5 = v5)
    (h6 : rowValue p r a x 6 = v6)
    (h7 : rowValue p r a x 7 = v7)
    (h8 : rowValue p r a x 8 = v8) :
    orderedPack p r a x = (v0 + (v1 + (v2 + (v3 + (v4 + (v5 + (v6 + (v7 + (v8 + (0)))))))))) % narrowMod p := by
  rw [byRows]
  simp only [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8]
  rfl

theorem bit_matrix (p : Row) {c : ℤ} (h : intC p = c) :
    inputMatrix p (bitAxes p c) := by
  rw [bitAxes_ok, ←axesWith_eq p h]
  exact matrix_ok p

theorem bit_tag (p : Row) (r : ReceiptLine) {v : ℤ} (h : intPrice p r = v)
    {w : Slot → ℤ} (hw : ∀ l, puts (weightRadix r) (firstEra r l) (w l))
    {b : ℕ} (hb : 2^b = weightRadix r) :
    inputPrice p r (bitPrice p b w v) := by
  have eq : pricedWith p r w v = fromWeights p r w := by
    funext l t
    unfold pricedWith fromWeights
    rw [← h,intPrice_eq]
  rw [bitPrice_ok p r w v b hb,eq]
  exact weight_read ExtA.originalBounds p r hw

theorem matrix00 (p : Row) {c z : ℤ} (h : intC p = c) (he : intA p 0 0 = z) :
    bitAxes p c 0 0 = z :=
  (congrArg (fun f : PackedPairs => f 0 0)
    ((bitAxes_ok p c).trans (axesWith_eq p h).symm)).trans he

def spreadAt (p : Row) := Spread.stepWord 1056 7104 (lengthN p) 17
def lastDigit (p : Row) (u v : ℤ) := center largeBase (edge p) (mulLo (splitBase p) u v)

theorem exact_wide (p : Row) (r : ReceiptLine) {a x : PackedPairs}
    (ha : inputMatrix p a) (hx : inputPrice p r x)
    {z w t s v : ℤ} (hz : a 0 0 = z) (hw : spreadAt p z = w)
    (ht : capPow p r w = t) (hs : orderedPack p r a x = s)
    (hv : spreadAt p s = v) :
    exactCharge p r = lastDigit p t v := by
  have ht' := (congrArg (capPow p r) ((congrArg (spreadAt p) hz).trans hw)).trans ht
  have hv' := (congrArg (spreadAt p) hs).trans hv
  exact (Spread.advanced_eq ExtA.originalBounds ha hx).symm.trans
    ((selected_eq p r a x).symm.trans (congrArg₂ (lastDigit p) ht' hv'))

theorem at_I (p : Row) {v : ℤ} (h : exactCharge p .I = v)
    (hv : v = committed p .I) : rawI p = readoutI p := h.trans hv
theorem at_J (p : Row) {v : ℤ} (h : exactCharge p .J = v)
    (hv : v = committed p .J) : rawJ p = readoutJ p := h.trans hv
theorem at_K (p : Row) {v : ℤ} (h : exactCharge p .K = v)
    (hv : v = committed p .K) : rawK p = readoutK p := h.trans hv

#print axioms nine_combine
#print axioms bit_matrix
#print axioms bit_tag
#print axioms matrix00
#print axioms exact_wide
#print axioms at_I
#print axioms at_J
#print axioms at_K

end
end PrimeGap37.ExtJ

import Target168ExtJQuick
import Target168ExtJBench
import Target168ExtJPairI0
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

set_option maxRecDepth 3500
set_option maxHeartbeats 2500000
attribute [local irreducible] intC intA intX powerMod bitAxes bitPrice rowValue

theorem fast_matrix (p : Row) {c : ℤ} (hc : intC p = c) :
    inputMatrix p (fastAxes p c) := by
  rw [fastAxes_eq]
  exact bit_matrix p hc

theorem fast_matrix00 (p : Row) {c z : ℤ} (hc : intC p = c) (he : intA p 0 0 = z) :
    fastAxes p c 0 0 = z := by
  rw [fastAxes_eq]
  exact matrix00 p hc he

theorem i_price (p : Row) {v : ℤ} (hv : intPrice p .I = v) :
    inputPrice p .I (bitPrice p 51 wTabVec v) := by
  rw [wTabVec_ok]
  exact bit_tag p .I hv (priceColumn_ok .I) rfl

theorem sameRows {p : Row} {r : ReceiptLine} {a x a' x' : PackedPairs}
    (ha : a = a') (hx : x = x') {i : Slot} {z : ℤ} (hz : rowValue p r a' x' i = z) :
    rowValue p r a x i = z :=
  (congrArg₂ (fun A X => rowValue p r A X i) ha hx).trans hz

theorem axes_first : fastAxes row0 cells0 = aa0 := fastAxes_eq row0 cells0
theorem price_first : bitPrice row0 51 wTabVec tagI0 = xxI0 :=
  congrArg (fun w => bitPrice row0 51 w tagI0) wTabVec_ok
theorem axes_old : fastAxes row0 cells0 = a0 :=
  axes_first.trans (bitAxes_ok row0 cells0)
theorem price_old : bitPrice row0 51 wTabVec tagI0 = xI0 :=
  price_first.trans (bitPrice_ok row0 .I (priceColumn .I) tagI0 51 rfl)

def insertedTag (p : Row) (c : ℤ) :=
  Helmert.DigitSplit.rebuild (fun _ : Unit => cellBase p) (cellBase p) 1422 11
    (fun i z => (LogInteger.actualQ (1421-i):ℤ) * turnLine p (z ()))
    (fun _ => runWord (cellBase p) 1422 c)
theorem insertedTag_ok (p : Row) {c : ℤ} (hc : intC p = c) :
    intPrice p .K = insertedTag p c := congrArg (insertedTag p) hc

#print axioms fast_matrix
#print axioms fast_matrix00
#print axioms i_price
#print axioms sameRows
#print axioms axes_first
#print axioms price_first
#print axioms axes_old
#print axioms price_old
#print axioms insertedTag_ok

end
end PrimeGap37.ExtJ

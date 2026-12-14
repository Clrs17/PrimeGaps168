import Target168ExtJC0
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

def axesWith (p : Row) (c : ℤ) : PackedPairs := fun l t =>
  columns p profileRadix (profileColumn l) (profileColumn t) c

theorem axesWith_eq (p : Row) {c : ℤ} (h : intC p = c) : intA p = axesWith p c :=
  congrArg (axesWith p) h

stageJ axis0 := axesWith row0 cells0 0 0

theorem axis0_ok : intA row0 0 0 = axis0 :=
  (congrArg (fun f : PackedPairs => f 0 0) (axesWith_eq row0 cells0_ok)).trans axis0_eq

def pricedWith (p : Row) (r : ReceiptLine) (b : Slot → ℤ) (c : ℤ) : PackedPairs := fun l t =>
  columns p (weightRadix r) (b l) (b t) c

theorem pricedWith_eq (p : Row) (r : ReceiptLine) {c : ℤ} (h : intPrice p r = c) :
    intX p r = pricedWith p r (priceColumn r) c :=
  congrArg (pricedWith p r (priceColumn r)) h

stageJ tagI0 := intPrice row0 .I
def a0 := axesWith row0 cells0
def xI0 := pricedWith row0 .I (priceColumn .I) tagI0

#print axioms axesWith_eq
#print axioms axis0_eq
#print axioms axis0_ok
#print axioms pricedWith_eq
#print axioms tagI0_eq

end
end PrimeGap37.ExtJ

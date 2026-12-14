import Target168ExtIDPairs
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtI
open RoughCost RoughPack Helmert.SmallGram
set_option Elab.async false
set_option maxHeartbeats 500000000
set_option maxRecDepth 700000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 350

stageJ slotD70 := contribution .den words ExtJ.erased convBits 7 0
#print axioms slotD70_eq
stageJ slotD71 := contribution .den words ExtJ.erased convBits 7 1
#print axioms slotD71_eq
stageJ slotD72 := contribution .den words ExtJ.erased convBits 7 2
#print axioms slotD72_eq
stageJ slotD73 := contribution .den words ExtJ.erased convBits 7 3
#print axioms slotD73_eq
stageJ slotD74 := contribution .den words ExtJ.erased convBits 7 4
#print axioms slotD74_eq
stageJ slotD75 := contribution .den words ExtJ.erased convBits 7 5
#print axioms slotD75_eq
stageJ slotD76 := contribution .den words ExtJ.erased convBits 7 6
#print axioms slotD76_eq
stageJ slotD77 := contribution .den words ExtJ.erased convBits 7 7
#print axioms slotD77_eq

stageJ literalD7 := (ExtL.multiplicity (7,0):ℤ)*slotD70 + ((ExtL.multiplicity (7,1):ℤ)*slotD71 + ((ExtL.multiplicity (7,2):ℤ)*slotD72 + ((ExtL.multiplicity (7,3):ℤ)*slotD73 + ((ExtL.multiplicity (7,4):ℤ)*slotD74 + ((ExtL.multiplicity (7,5):ℤ)*slotD75 + ((ExtL.multiplicity (7,6):ℤ)*slotD76 + ((ExtL.multiplicity (7,7):ℤ)*slotD77 + (0 + (0)))))))))
theorem lineD7_eq : oneRow .den words ExtJ.erased convBits 7 = literalD7 :=
  (collapse_nine (fun t => if t ≤ (7 : Slot) then (ExtL.multiplicity (7,t):ℤ) *
      contribution .den words ExtJ.erased convBits 7 t else 0)
    (dslot_le 7 0 (by decide) slotD70_eq)
    (dslot_le 7 1 (by decide) slotD71_eq)
    (dslot_le 7 2 (by decide) slotD72_eq)
    (dslot_le 7 3 (by decide) slotD73_eq)
    (dslot_le 7 4 (by decide) slotD74_eq)
    (dslot_le 7 5 (by decide) slotD75_eq)
    (dslot_le 7 6 (by decide) slotD76_eq)
    (dslot_le 7 7 (by decide) slotD77_eq)
    (dslot_gt 7 8 (by decide))).trans literalD7_eq
#print axioms literalD7_eq
#print axioms lineD7_eq


end PrimeGap37.ExtI
end

import Target168ExtIRowsDEarly
import Target168ExtIDR7
import Target168ExtIDR8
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

stageJ slotD60 := contribution .den words ExtJ.erased convBits 6 0
#print axioms slotD60_eq
stageJ slotD61 := contribution .den words ExtJ.erased convBits 6 1
#print axioms slotD61_eq
stageJ slotD62 := contribution .den words ExtJ.erased convBits 6 2
#print axioms slotD62_eq
stageJ slotD63 := contribution .den words ExtJ.erased convBits 6 3
#print axioms slotD63_eq
stageJ slotD64 := contribution .den words ExtJ.erased convBits 6 4
#print axioms slotD64_eq
stageJ slotD65 := contribution .den words ExtJ.erased convBits 6 5
#print axioms slotD65_eq
stageJ slotD66 := contribution .den words ExtJ.erased convBits 6 6
#print axioms slotD66_eq

stageJ literalD6 := (ExtL.multiplicity (6,0):ℤ)*slotD60 + ((ExtL.multiplicity (6,1):ℤ)*slotD61 + ((ExtL.multiplicity (6,2):ℤ)*slotD62 + ((ExtL.multiplicity (6,3):ℤ)*slotD63 + ((ExtL.multiplicity (6,4):ℤ)*slotD64 + ((ExtL.multiplicity (6,5):ℤ)*slotD65 + ((ExtL.multiplicity (6,6):ℤ)*slotD66 + (0 + (0 + (0)))))))))
theorem lineD6_eq : oneRow .den words ExtJ.erased convBits 6 = literalD6 :=
  (collapse_nine (fun t => if t ≤ (6 : Slot) then (ExtL.multiplicity (6,t):ℤ) *
      contribution .den words ExtJ.erased convBits 6 t else 0)
    (dslot_le 6 0 (by decide) slotD60_eq)
    (dslot_le 6 1 (by decide) slotD61_eq)
    (dslot_le 6 2 (by decide) slotD62_eq)
    (dslot_le 6 3 (by decide) slotD63_eq)
    (dslot_le 6 4 (by decide) slotD64_eq)
    (dslot_le 6 5 (by decide) slotD65_eq)
    (dslot_le 6 6 (by decide) slotD66_eq)
    (dslot_gt 6 7 (by decide))
    (dslot_gt 6 8 (by decide))).trans literalD6_eq
#print axioms literalD6_eq
#print axioms lineD6_eq


end PrimeGap37.ExtI
end

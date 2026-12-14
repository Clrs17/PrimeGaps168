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

stageJ slotD80 := contribution .den words ExtJ.erased convBits 8 0
#print axioms slotD80_eq
stageJ slotD81 := contribution .den words ExtJ.erased convBits 8 1
#print axioms slotD81_eq
stageJ slotD82 := contribution .den words ExtJ.erased convBits 8 2
#print axioms slotD82_eq
stageJ slotD83 := contribution .den words ExtJ.erased convBits 8 3
#print axioms slotD83_eq
stageJ slotD84 := contribution .den words ExtJ.erased convBits 8 4
#print axioms slotD84_eq
stageJ slotD85 := contribution .den words ExtJ.erased convBits 8 5
#print axioms slotD85_eq
stageJ slotD86 := contribution .den words ExtJ.erased convBits 8 6
#print axioms slotD86_eq
stageJ slotD87 := contribution .den words ExtJ.erased convBits 8 7
#print axioms slotD87_eq
stageJ slotD88 := contribution .den words ExtJ.erased convBits 8 8
#print axioms slotD88_eq

stageJ literalD8 := (ExtL.multiplicity (8,0):ℤ)*slotD80 + ((ExtL.multiplicity (8,1):ℤ)*slotD81 + ((ExtL.multiplicity (8,2):ℤ)*slotD82 + ((ExtL.multiplicity (8,3):ℤ)*slotD83 + ((ExtL.multiplicity (8,4):ℤ)*slotD84 + ((ExtL.multiplicity (8,5):ℤ)*slotD85 + ((ExtL.multiplicity (8,6):ℤ)*slotD86 + ((ExtL.multiplicity (8,7):ℤ)*slotD87 + ((ExtL.multiplicity (8,8):ℤ)*slotD88 + (0)))))))))
theorem lineD8_eq : oneRow .den words ExtJ.erased convBits 8 = literalD8 :=
  (collapse_nine (fun t => if t ≤ (8 : Slot) then (ExtL.multiplicity (8,t):ℤ) *
      contribution .den words ExtJ.erased convBits 8 t else 0)
    (dslot_le 8 0 (by decide) slotD80_eq)
    (dslot_le 8 1 (by decide) slotD81_eq)
    (dslot_le 8 2 (by decide) slotD82_eq)
    (dslot_le 8 3 (by decide) slotD83_eq)
    (dslot_le 8 4 (by decide) slotD84_eq)
    (dslot_le 8 5 (by decide) slotD85_eq)
    (dslot_le 8 6 (by decide) slotD86_eq)
    (dslot_le 8 7 (by decide) slotD87_eq)
    (dslot_le 8 8 (by decide) slotD88_eq)).trans literalD8_eq
#print axioms literalD8_eq
#print axioms lineD8_eq




end PrimeGap37.ExtI
end

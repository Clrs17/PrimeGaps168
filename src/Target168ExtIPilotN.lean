import Target168ExtIPairs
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

stageJ slotN00 := fastPiece words ExtJ.eTabVec conv 0 0
#print axioms slotN00_eq

stageJ literalN0 := (ExtL.multiplicity (0,0):ℤ)*slotN00 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0)))))))))
theorem lineN0_eq : oneRow .num words ExtJ.eTabVec conv 0 = literalN0 :=
  (collapse_nine (fun t => if t ≤ (0 : Slot) then (ExtL.multiplicity (0,t):ℤ) *
      contribution .num words ExtJ.eTabVec conv 0 t else 0)
    (slot_le 0 0 (by decide) slotN00_eq)
    (slot_gt 0 1 (by decide))
    (slot_gt 0 2 (by decide))
    (slot_gt 0 3 (by decide))
    (slot_gt 0 4 (by decide))
    (slot_gt 0 5 (by decide))
    (slot_gt 0 6 (by decide))
    (slot_gt 0 7 (by decide))
    (slot_gt 0 8 (by decide))).trans literalN0_eq
#print axioms literalN0_eq
#print axioms lineN0_eq



end PrimeGap37.ExtI
end

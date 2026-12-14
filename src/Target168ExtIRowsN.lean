import Target168ExtIPilotN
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

stageJ slotN60 := fastPiece words ExtJ.eTabVec conv 6 0
#print axioms slotN60_eq
stageJ slotN61 := fastPiece words ExtJ.eTabVec conv 6 1
#print axioms slotN61_eq
stageJ slotN62 := fastPiece words ExtJ.eTabVec conv 6 2
#print axioms slotN62_eq
stageJ slotN63 := fastPiece words ExtJ.eTabVec conv 6 3
#print axioms slotN63_eq
stageJ slotN64 := fastPiece words ExtJ.eTabVec conv 6 4
#print axioms slotN64_eq
stageJ slotN65 := fastPiece words ExtJ.eTabVec conv 6 5
#print axioms slotN65_eq
stageJ slotN66 := fastPiece words ExtJ.eTabVec conv 6 6
#print axioms slotN66_eq

stageJ literalN6 := (ExtL.multiplicity (6,0):ℤ)*slotN60 + ((ExtL.multiplicity (6,1):ℤ)*slotN61 + ((ExtL.multiplicity (6,2):ℤ)*slotN62 + ((ExtL.multiplicity (6,3):ℤ)*slotN63 + ((ExtL.multiplicity (6,4):ℤ)*slotN64 + ((ExtL.multiplicity (6,5):ℤ)*slotN65 + ((ExtL.multiplicity (6,6):ℤ)*slotN66 + (0 + (0 + (0)))))))))
theorem lineN6_eq : oneRow .num words ExtJ.eTabVec conv 6 = literalN6 :=
  (collapse_nine (fun t => if t ≤ (6 : Slot) then (ExtL.multiplicity (6,t):ℤ) *
      contribution .num words ExtJ.eTabVec conv 6 t else 0)
    (slot_le 6 0 (by decide) slotN60_eq)
    (slot_le 6 1 (by decide) slotN61_eq)
    (slot_le 6 2 (by decide) slotN62_eq)
    (slot_le 6 3 (by decide) slotN63_eq)
    (slot_le 6 4 (by decide) slotN64_eq)
    (slot_le 6 5 (by decide) slotN65_eq)
    (slot_le 6 6 (by decide) slotN66_eq)
    (slot_gt 6 7 (by decide))
    (slot_gt 6 8 (by decide))).trans literalN6_eq
#print axioms literalN6_eq
#print axioms lineN6_eq

stageJ slotN70 := fastPiece words ExtJ.eTabVec conv 7 0
#print axioms slotN70_eq
stageJ slotN71 := fastPiece words ExtJ.eTabVec conv 7 1
#print axioms slotN71_eq
stageJ slotN72 := fastPiece words ExtJ.eTabVec conv 7 2
#print axioms slotN72_eq
stageJ slotN73 := fastPiece words ExtJ.eTabVec conv 7 3
#print axioms slotN73_eq
stageJ slotN74 := fastPiece words ExtJ.eTabVec conv 7 4
#print axioms slotN74_eq
stageJ slotN75 := fastPiece words ExtJ.eTabVec conv 7 5
#print axioms slotN75_eq
stageJ slotN76 := fastPiece words ExtJ.eTabVec conv 7 6
#print axioms slotN76_eq
stageJ slotN77 := fastPiece words ExtJ.eTabVec conv 7 7
#print axioms slotN77_eq

stageJ literalN7 := (ExtL.multiplicity (7,0):ℤ)*slotN70 + ((ExtL.multiplicity (7,1):ℤ)*slotN71 + ((ExtL.multiplicity (7,2):ℤ)*slotN72 + ((ExtL.multiplicity (7,3):ℤ)*slotN73 + ((ExtL.multiplicity (7,4):ℤ)*slotN74 + ((ExtL.multiplicity (7,5):ℤ)*slotN75 + ((ExtL.multiplicity (7,6):ℤ)*slotN76 + ((ExtL.multiplicity (7,7):ℤ)*slotN77 + (0 + (0)))))))))
theorem lineN7_eq : oneRow .num words ExtJ.eTabVec conv 7 = literalN7 :=
  (collapse_nine (fun t => if t ≤ (7 : Slot) then (ExtL.multiplicity (7,t):ℤ) *
      contribution .num words ExtJ.eTabVec conv 7 t else 0)
    (slot_le 7 0 (by decide) slotN70_eq)
    (slot_le 7 1 (by decide) slotN71_eq)
    (slot_le 7 2 (by decide) slotN72_eq)
    (slot_le 7 3 (by decide) slotN73_eq)
    (slot_le 7 4 (by decide) slotN74_eq)
    (slot_le 7 5 (by decide) slotN75_eq)
    (slot_le 7 6 (by decide) slotN76_eq)
    (slot_le 7 7 (by decide) slotN77_eq)
    (slot_gt 7 8 (by decide))).trans literalN7_eq
#print axioms literalN7_eq
#print axioms lineN7_eq

stageJ slotN80 := fastPiece words ExtJ.eTabVec conv 8 0
#print axioms slotN80_eq
stageJ slotN81 := fastPiece words ExtJ.eTabVec conv 8 1
#print axioms slotN81_eq
stageJ slotN82 := fastPiece words ExtJ.eTabVec conv 8 2
#print axioms slotN82_eq
stageJ slotN83 := fastPiece words ExtJ.eTabVec conv 8 3
#print axioms slotN83_eq
stageJ slotN84 := fastPiece words ExtJ.eTabVec conv 8 4
#print axioms slotN84_eq
stageJ slotN85 := fastPiece words ExtJ.eTabVec conv 8 5
#print axioms slotN85_eq
stageJ slotN86 := fastPiece words ExtJ.eTabVec conv 8 6
#print axioms slotN86_eq
stageJ slotN87 := fastPiece words ExtJ.eTabVec conv 8 7
#print axioms slotN87_eq
stageJ slotN88 := fastPiece words ExtJ.eTabVec conv 8 8
#print axioms slotN88_eq

stageJ literalN8 := (ExtL.multiplicity (8,0):ℤ)*slotN80 + ((ExtL.multiplicity (8,1):ℤ)*slotN81 + ((ExtL.multiplicity (8,2):ℤ)*slotN82 + ((ExtL.multiplicity (8,3):ℤ)*slotN83 + ((ExtL.multiplicity (8,4):ℤ)*slotN84 + ((ExtL.multiplicity (8,5):ℤ)*slotN85 + ((ExtL.multiplicity (8,6):ℤ)*slotN86 + ((ExtL.multiplicity (8,7):ℤ)*slotN87 + ((ExtL.multiplicity (8,8):ℤ)*slotN88 + (0)))))))))
theorem lineN8_eq : oneRow .num words ExtJ.eTabVec conv 8 = literalN8 :=
  (collapse_nine (fun t => if t ≤ (8 : Slot) then (ExtL.multiplicity (8,t):ℤ) *
      contribution .num words ExtJ.eTabVec conv 8 t else 0)
    (slot_le 8 0 (by decide) slotN80_eq)
    (slot_le 8 1 (by decide) slotN81_eq)
    (slot_le 8 2 (by decide) slotN82_eq)
    (slot_le 8 3 (by decide) slotN83_eq)
    (slot_le 8 4 (by decide) slotN84_eq)
    (slot_le 8 5 (by decide) slotN85_eq)
    (slot_le 8 6 (by decide) slotN86_eq)
    (slot_le 8 7 (by decide) slotN87_eq)
    (slot_le 8 8 (by decide) slotN88_eq)).trans literalN8_eq
#print axioms literalN8_eq
#print axioms lineN8_eq



end PrimeGap37.ExtI
end

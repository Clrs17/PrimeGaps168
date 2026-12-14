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

stageJ slotN10 := fastPiece words ExtJ.eTabVec conv 1 0
#print axioms slotN10_eq
stageJ slotN11 := fastPiece words ExtJ.eTabVec conv 1 1
#print axioms slotN11_eq

stageJ literalN1 := (ExtL.multiplicity (1,0):ℤ)*slotN10 + ((ExtL.multiplicity (1,1):ℤ)*slotN11 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0)))))))))
theorem lineN1_eq : oneRow .num words ExtJ.eTabVec conv 1 = literalN1 :=
  (collapse_nine (fun t => if t ≤ (1 : Slot) then (ExtL.multiplicity (1,t):ℤ) *
      contribution .num words ExtJ.eTabVec conv 1 t else 0)
    (slot_le 1 0 (by decide) slotN10_eq)
    (slot_le 1 1 (by decide) slotN11_eq)
    (slot_gt 1 2 (by decide))
    (slot_gt 1 3 (by decide))
    (slot_gt 1 4 (by decide))
    (slot_gt 1 5 (by decide))
    (slot_gt 1 6 (by decide))
    (slot_gt 1 7 (by decide))
    (slot_gt 1 8 (by decide))).trans literalN1_eq
#print axioms literalN1_eq
#print axioms lineN1_eq

stageJ slotN20 := fastPiece words ExtJ.eTabVec conv 2 0
#print axioms slotN20_eq
stageJ slotN21 := fastPiece words ExtJ.eTabVec conv 2 1
#print axioms slotN21_eq
stageJ slotN22 := fastPiece words ExtJ.eTabVec conv 2 2
#print axioms slotN22_eq

stageJ literalN2 := (ExtL.multiplicity (2,0):ℤ)*slotN20 + ((ExtL.multiplicity (2,1):ℤ)*slotN21 + ((ExtL.multiplicity (2,2):ℤ)*slotN22 + (0 + (0 + (0 + (0 + (0 + (0 + (0)))))))))
theorem lineN2_eq : oneRow .num words ExtJ.eTabVec conv 2 = literalN2 :=
  (collapse_nine (fun t => if t ≤ (2 : Slot) then (ExtL.multiplicity (2,t):ℤ) *
      contribution .num words ExtJ.eTabVec conv 2 t else 0)
    (slot_le 2 0 (by decide) slotN20_eq)
    (slot_le 2 1 (by decide) slotN21_eq)
    (slot_le 2 2 (by decide) slotN22_eq)
    (slot_gt 2 3 (by decide))
    (slot_gt 2 4 (by decide))
    (slot_gt 2 5 (by decide))
    (slot_gt 2 6 (by decide))
    (slot_gt 2 7 (by decide))
    (slot_gt 2 8 (by decide))).trans literalN2_eq
#print axioms literalN2_eq
#print axioms lineN2_eq

stageJ slotN30 := fastPiece words ExtJ.eTabVec conv 3 0
#print axioms slotN30_eq
stageJ slotN31 := fastPiece words ExtJ.eTabVec conv 3 1
#print axioms slotN31_eq
stageJ slotN32 := fastPiece words ExtJ.eTabVec conv 3 2
#print axioms slotN32_eq
stageJ slotN33 := fastPiece words ExtJ.eTabVec conv 3 3
#print axioms slotN33_eq

stageJ literalN3 := (ExtL.multiplicity (3,0):ℤ)*slotN30 + ((ExtL.multiplicity (3,1):ℤ)*slotN31 + ((ExtL.multiplicity (3,2):ℤ)*slotN32 + ((ExtL.multiplicity (3,3):ℤ)*slotN33 + (0 + (0 + (0 + (0 + (0 + (0)))))))))
theorem lineN3_eq : oneRow .num words ExtJ.eTabVec conv 3 = literalN3 :=
  (collapse_nine (fun t => if t ≤ (3 : Slot) then (ExtL.multiplicity (3,t):ℤ) *
      contribution .num words ExtJ.eTabVec conv 3 t else 0)
    (slot_le 3 0 (by decide) slotN30_eq)
    (slot_le 3 1 (by decide) slotN31_eq)
    (slot_le 3 2 (by decide) slotN32_eq)
    (slot_le 3 3 (by decide) slotN33_eq)
    (slot_gt 3 4 (by decide))
    (slot_gt 3 5 (by decide))
    (slot_gt 3 6 (by decide))
    (slot_gt 3 7 (by decide))
    (slot_gt 3 8 (by decide))).trans literalN3_eq
#print axioms literalN3_eq
#print axioms lineN3_eq

stageJ slotN40 := fastPiece words ExtJ.eTabVec conv 4 0
#print axioms slotN40_eq
stageJ slotN41 := fastPiece words ExtJ.eTabVec conv 4 1
#print axioms slotN41_eq
stageJ slotN42 := fastPiece words ExtJ.eTabVec conv 4 2
#print axioms slotN42_eq
stageJ slotN43 := fastPiece words ExtJ.eTabVec conv 4 3
#print axioms slotN43_eq
stageJ slotN44 := fastPiece words ExtJ.eTabVec conv 4 4
#print axioms slotN44_eq

stageJ literalN4 := (ExtL.multiplicity (4,0):ℤ)*slotN40 + ((ExtL.multiplicity (4,1):ℤ)*slotN41 + ((ExtL.multiplicity (4,2):ℤ)*slotN42 + ((ExtL.multiplicity (4,3):ℤ)*slotN43 + ((ExtL.multiplicity (4,4):ℤ)*slotN44 + (0 + (0 + (0 + (0 + (0)))))))))
theorem lineN4_eq : oneRow .num words ExtJ.eTabVec conv 4 = literalN4 :=
  (collapse_nine (fun t => if t ≤ (4 : Slot) then (ExtL.multiplicity (4,t):ℤ) *
      contribution .num words ExtJ.eTabVec conv 4 t else 0)
    (slot_le 4 0 (by decide) slotN40_eq)
    (slot_le 4 1 (by decide) slotN41_eq)
    (slot_le 4 2 (by decide) slotN42_eq)
    (slot_le 4 3 (by decide) slotN43_eq)
    (slot_le 4 4 (by decide) slotN44_eq)
    (slot_gt 4 5 (by decide))
    (slot_gt 4 6 (by decide))
    (slot_gt 4 7 (by decide))
    (slot_gt 4 8 (by decide))).trans literalN4_eq
#print axioms literalN4_eq
#print axioms lineN4_eq

stageJ slotN50 := fastPiece words ExtJ.eTabVec conv 5 0
#print axioms slotN50_eq
stageJ slotN51 := fastPiece words ExtJ.eTabVec conv 5 1
#print axioms slotN51_eq
stageJ slotN52 := fastPiece words ExtJ.eTabVec conv 5 2
#print axioms slotN52_eq
stageJ slotN53 := fastPiece words ExtJ.eTabVec conv 5 3
#print axioms slotN53_eq
stageJ slotN54 := fastPiece words ExtJ.eTabVec conv 5 4
#print axioms slotN54_eq
stageJ slotN55 := fastPiece words ExtJ.eTabVec conv 5 5
#print axioms slotN55_eq

stageJ literalN5 := (ExtL.multiplicity (5,0):ℤ)*slotN50 + ((ExtL.multiplicity (5,1):ℤ)*slotN51 + ((ExtL.multiplicity (5,2):ℤ)*slotN52 + ((ExtL.multiplicity (5,3):ℤ)*slotN53 + ((ExtL.multiplicity (5,4):ℤ)*slotN54 + ((ExtL.multiplicity (5,5):ℤ)*slotN55 + (0 + (0 + (0 + (0)))))))))
theorem lineN5_eq : oneRow .num words ExtJ.eTabVec conv 5 = literalN5 :=
  (collapse_nine (fun t => if t ≤ (5 : Slot) then (ExtL.multiplicity (5,t):ℤ) *
      contribution .num words ExtJ.eTabVec conv 5 t else 0)
    (slot_le 5 0 (by decide) slotN50_eq)
    (slot_le 5 1 (by decide) slotN51_eq)
    (slot_le 5 2 (by decide) slotN52_eq)
    (slot_le 5 3 (by decide) slotN53_eq)
    (slot_le 5 4 (by decide) slotN54_eq)
    (slot_le 5 5 (by decide) slotN55_eq)
    (slot_gt 5 6 (by decide))
    (slot_gt 5 7 (by decide))
    (slot_gt 5 8 (by decide))).trans literalN5_eq
#print axioms literalN5_eq
#print axioms lineN5_eq



end PrimeGap37.ExtI
end

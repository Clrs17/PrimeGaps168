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

stageJ slotD10 := contribution .den words ExtJ.erased convBits 1 0
#print axioms slotD10_eq
stageJ slotD11 := contribution .den words ExtJ.erased convBits 1 1
#print axioms slotD11_eq

stageJ literalD1 := (ExtL.multiplicity (1,0):ℤ)*slotD10 + ((ExtL.multiplicity (1,1):ℤ)*slotD11 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0)))))))))
theorem lineD1_eq : oneRow .den words ExtJ.erased convBits 1 = literalD1 :=
  (collapse_nine (fun t => if t ≤ (1 : Slot) then (ExtL.multiplicity (1,t):ℤ) *
      contribution .den words ExtJ.erased convBits 1 t else 0)
    (dslot_le 1 0 (by decide) slotD10_eq)
    (dslot_le 1 1 (by decide) slotD11_eq)
    (dslot_gt 1 2 (by decide))
    (dslot_gt 1 3 (by decide))
    (dslot_gt 1 4 (by decide))
    (dslot_gt 1 5 (by decide))
    (dslot_gt 1 6 (by decide))
    (dslot_gt 1 7 (by decide))
    (dslot_gt 1 8 (by decide))).trans literalD1_eq
#print axioms literalD1_eq
#print axioms lineD1_eq

stageJ slotD20 := contribution .den words ExtJ.erased convBits 2 0
#print axioms slotD20_eq
stageJ slotD21 := contribution .den words ExtJ.erased convBits 2 1
#print axioms slotD21_eq
stageJ slotD22 := contribution .den words ExtJ.erased convBits 2 2
#print axioms slotD22_eq

stageJ literalD2 := (ExtL.multiplicity (2,0):ℤ)*slotD20 + ((ExtL.multiplicity (2,1):ℤ)*slotD21 + ((ExtL.multiplicity (2,2):ℤ)*slotD22 + (0 + (0 + (0 + (0 + (0 + (0 + (0)))))))))
theorem lineD2_eq : oneRow .den words ExtJ.erased convBits 2 = literalD2 :=
  (collapse_nine (fun t => if t ≤ (2 : Slot) then (ExtL.multiplicity (2,t):ℤ) *
      contribution .den words ExtJ.erased convBits 2 t else 0)
    (dslot_le 2 0 (by decide) slotD20_eq)
    (dslot_le 2 1 (by decide) slotD21_eq)
    (dslot_le 2 2 (by decide) slotD22_eq)
    (dslot_gt 2 3 (by decide))
    (dslot_gt 2 4 (by decide))
    (dslot_gt 2 5 (by decide))
    (dslot_gt 2 6 (by decide))
    (dslot_gt 2 7 (by decide))
    (dslot_gt 2 8 (by decide))).trans literalD2_eq
#print axioms literalD2_eq
#print axioms lineD2_eq

stageJ slotD30 := contribution .den words ExtJ.erased convBits 3 0
#print axioms slotD30_eq
stageJ slotD31 := contribution .den words ExtJ.erased convBits 3 1
#print axioms slotD31_eq
stageJ slotD32 := contribution .den words ExtJ.erased convBits 3 2
#print axioms slotD32_eq
stageJ slotD33 := contribution .den words ExtJ.erased convBits 3 3
#print axioms slotD33_eq

stageJ literalD3 := (ExtL.multiplicity (3,0):ℤ)*slotD30 + ((ExtL.multiplicity (3,1):ℤ)*slotD31 + ((ExtL.multiplicity (3,2):ℤ)*slotD32 + ((ExtL.multiplicity (3,3):ℤ)*slotD33 + (0 + (0 + (0 + (0 + (0 + (0)))))))))
theorem lineD3_eq : oneRow .den words ExtJ.erased convBits 3 = literalD3 :=
  (collapse_nine (fun t => if t ≤ (3 : Slot) then (ExtL.multiplicity (3,t):ℤ) *
      contribution .den words ExtJ.erased convBits 3 t else 0)
    (dslot_le 3 0 (by decide) slotD30_eq)
    (dslot_le 3 1 (by decide) slotD31_eq)
    (dslot_le 3 2 (by decide) slotD32_eq)
    (dslot_le 3 3 (by decide) slotD33_eq)
    (dslot_gt 3 4 (by decide))
    (dslot_gt 3 5 (by decide))
    (dslot_gt 3 6 (by decide))
    (dslot_gt 3 7 (by decide))
    (dslot_gt 3 8 (by decide))).trans literalD3_eq
#print axioms literalD3_eq
#print axioms lineD3_eq

stageJ slotD40 := contribution .den words ExtJ.erased convBits 4 0
#print axioms slotD40_eq
stageJ slotD41 := contribution .den words ExtJ.erased convBits 4 1
#print axioms slotD41_eq
stageJ slotD42 := contribution .den words ExtJ.erased convBits 4 2
#print axioms slotD42_eq
stageJ slotD43 := contribution .den words ExtJ.erased convBits 4 3
#print axioms slotD43_eq
stageJ slotD44 := contribution .den words ExtJ.erased convBits 4 4
#print axioms slotD44_eq

stageJ literalD4 := (ExtL.multiplicity (4,0):ℤ)*slotD40 + ((ExtL.multiplicity (4,1):ℤ)*slotD41 + ((ExtL.multiplicity (4,2):ℤ)*slotD42 + ((ExtL.multiplicity (4,3):ℤ)*slotD43 + ((ExtL.multiplicity (4,4):ℤ)*slotD44 + (0 + (0 + (0 + (0 + (0)))))))))
theorem lineD4_eq : oneRow .den words ExtJ.erased convBits 4 = literalD4 :=
  (collapse_nine (fun t => if t ≤ (4 : Slot) then (ExtL.multiplicity (4,t):ℤ) *
      contribution .den words ExtJ.erased convBits 4 t else 0)
    (dslot_le 4 0 (by decide) slotD40_eq)
    (dslot_le 4 1 (by decide) slotD41_eq)
    (dslot_le 4 2 (by decide) slotD42_eq)
    (dslot_le 4 3 (by decide) slotD43_eq)
    (dslot_le 4 4 (by decide) slotD44_eq)
    (dslot_gt 4 5 (by decide))
    (dslot_gt 4 6 (by decide))
    (dslot_gt 4 7 (by decide))
    (dslot_gt 4 8 (by decide))).trans literalD4_eq
#print axioms literalD4_eq
#print axioms lineD4_eq

stageJ slotD50 := contribution .den words ExtJ.erased convBits 5 0
#print axioms slotD50_eq
stageJ slotD51 := contribution .den words ExtJ.erased convBits 5 1
#print axioms slotD51_eq
stageJ slotD52 := contribution .den words ExtJ.erased convBits 5 2
#print axioms slotD52_eq
stageJ slotD53 := contribution .den words ExtJ.erased convBits 5 3
#print axioms slotD53_eq
stageJ slotD54 := contribution .den words ExtJ.erased convBits 5 4
#print axioms slotD54_eq
stageJ slotD55 := contribution .den words ExtJ.erased convBits 5 5
#print axioms slotD55_eq

stageJ literalD5 := (ExtL.multiplicity (5,0):ℤ)*slotD50 + ((ExtL.multiplicity (5,1):ℤ)*slotD51 + ((ExtL.multiplicity (5,2):ℤ)*slotD52 + ((ExtL.multiplicity (5,3):ℤ)*slotD53 + ((ExtL.multiplicity (5,4):ℤ)*slotD54 + ((ExtL.multiplicity (5,5):ℤ)*slotD55 + (0 + (0 + (0 + (0)))))))))
theorem lineD5_eq : oneRow .den words ExtJ.erased convBits 5 = literalD5 :=
  (collapse_nine (fun t => if t ≤ (5 : Slot) then (ExtL.multiplicity (5,t):ℤ) *
      contribution .den words ExtJ.erased convBits 5 t else 0)
    (dslot_le 5 0 (by decide) slotD50_eq)
    (dslot_le 5 1 (by decide) slotD51_eq)
    (dslot_le 5 2 (by decide) slotD52_eq)
    (dslot_le 5 3 (by decide) slotD53_eq)
    (dslot_le 5 4 (by decide) slotD54_eq)
    (dslot_le 5 5 (by decide) slotD55_eq)
    (dslot_gt 5 6 (by decide))
    (dslot_gt 5 7 (by decide))
    (dslot_gt 5 8 (by decide))).trans literalD5_eq
#print axioms literalD5_eq
#print axioms lineD5_eq



end PrimeGap37.ExtI
end

import Target168ExtJRowsI1
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ narrowI1 := (itemI10 + (itemI11 + (itemI12 + (itemI13 + (itemI14 + (itemI15 + (itemI16 + (itemI17 + (itemI18 + (0)))))))))) % narrowMod row1
theorem heldCompactI1 : orderedPack row1 .I held1 (bitPrice row1 51 wTabVec tagI1) = narrowI1 :=
  (nine_combine row1 .I held1 (bitPrice row1 51 wTabVec tagI1)
    itemI10_eq
    itemI11_eq
    itemI12_eq
    itemI13_eq
    itemI14_eq
    itemI15_eq
    itemI16_eq
    itemI17_eq
    itemI18_eq).trans narrowI1_eq
#print axioms narrowI1_eq
#print axioms heldCompactI1

theorem compactI1 : orderedPack row1 .I (fastAxes row1 cells1) (bitPrice row1 51 wTabVec tagI1) = narrowI1 :=
  (congrArg (fun a => orderedPack row1 .I a (bitPrice row1 51 wTabVec tagI1)) held1_ok).trans heldCompactI1
#print axioms compactI1

end
end PrimeGap37.ExtJ

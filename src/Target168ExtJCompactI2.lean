import Target168ExtJRowsI2
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ narrowI2 := (itemI20 + (itemI21 + (itemI22 + (itemI23 + (itemI24 + (itemI25 + (itemI26 + (itemI27 + (itemI28 + (0)))))))))) % narrowMod row2
theorem heldCompactI2 : orderedPack row2 .I held2 (bitPrice row2 51 wTabVec tagI2) = narrowI2 :=
  (nine_combine row2 .I held2 (bitPrice row2 51 wTabVec tagI2)
    itemI20_eq
    itemI21_eq
    itemI22_eq
    itemI23_eq
    itemI24_eq
    itemI25_eq
    itemI26_eq
    itemI27_eq
    itemI28_eq).trans narrowI2_eq
#print axioms narrowI2_eq
#print axioms heldCompactI2

theorem compactI2 : orderedPack row2 .I (fastAxes row2 cells2) (bitPrice row2 51 wTabVec tagI2) = narrowI2 :=
  (congrArg (fun a => orderedPack row2 .I a (bitPrice row2 51 wTabVec tagI2)) held2_ok).trans heldCompactI2
#print axioms compactI2

end
end PrimeGap37.ExtJ

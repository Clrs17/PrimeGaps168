import Target168ExtJRowsI3
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ narrowI3 := (itemI30 + (itemI31 + (itemI32 + (itemI33 + (itemI34 + (itemI35 + (itemI36 + (itemI37 + (itemI38 + (0)))))))))) % narrowMod row3
theorem heldCompactI3 : orderedPack row3 .I held3 (bitPrice row3 51 wTabVec tagI3) = narrowI3 :=
  (nine_combine row3 .I held3 (bitPrice row3 51 wTabVec tagI3)
    itemI30_eq
    itemI31_eq
    itemI32_eq
    itemI33_eq
    itemI34_eq
    itemI35_eq
    itemI36_eq
    itemI37_eq
    itemI38_eq).trans narrowI3_eq
#print axioms narrowI3_eq
#print axioms heldCompactI3

theorem compactI3 : orderedPack row3 .I (fastAxes row3 cells3) (bitPrice row3 51 wTabVec tagI3) = narrowI3 :=
  (congrArg (fun a => orderedPack row3 .I a (bitPrice row3 51 wTabVec tagI3)) held3_ok).trans heldCompactI3
#print axioms compactI3

end
end PrimeGap37.ExtJ

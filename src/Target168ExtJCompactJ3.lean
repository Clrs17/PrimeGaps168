import Target168ExtJRowsJ3
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ narrowJ3 := (itemJ30 + (itemJ31 + (itemJ32 + (itemJ33 + (itemJ34 + (itemJ35 + (itemJ36 + (itemJ37 + (itemJ38 + (0)))))))))) % narrowMod row3
theorem heldCompactJ3 : orderedPack row3 .J held3 (bitPrice row3 216 eTabVec tagI3) = narrowJ3 :=
  (nine_combine row3 .J held3 (bitPrice row3 216 eTabVec tagI3)
    itemJ30_eq
    itemJ31_eq
    itemJ32_eq
    itemJ33_eq
    itemJ34_eq
    itemJ35_eq
    itemJ36_eq
    itemJ37_eq
    itemJ38_eq).trans narrowJ3_eq
#print axioms narrowJ3_eq
#print axioms heldCompactJ3

theorem compactJ3 : orderedPack row3 .J (fastAxes row3 cells3) (bitPrice row3 216 eTabVec tagI3) = narrowJ3 :=
  (congrArg (fun a => orderedPack row3 .J a (bitPrice row3 216 eTabVec tagI3)) held3_ok).trans heldCompactJ3
#print axioms compactJ3

end
end PrimeGap37.ExtJ

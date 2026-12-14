import Target168ExtJRowsJ1
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ narrowJ1 := (itemJ10 + (itemJ11 + (itemJ12 + (itemJ13 + (itemJ14 + (itemJ15 + (itemJ16 + (itemJ17 + (itemJ18 + (0)))))))))) % narrowMod row1
theorem heldCompactJ1 : orderedPack row1 .J held1 (bitPrice row1 216 eTabVec tagI1) = narrowJ1 :=
  (nine_combine row1 .J held1 (bitPrice row1 216 eTabVec tagI1)
    itemJ10_eq
    itemJ11_eq
    itemJ12_eq
    itemJ13_eq
    itemJ14_eq
    itemJ15_eq
    itemJ16_eq
    itemJ17_eq
    itemJ18_eq).trans narrowJ1_eq
#print axioms narrowJ1_eq
#print axioms heldCompactJ1

theorem compactJ1 : orderedPack row1 .J (fastAxes row1 cells1) (bitPrice row1 216 eTabVec tagI1) = narrowJ1 :=
  (congrArg (fun a => orderedPack row1 .J a (bitPrice row1 216 eTabVec tagI1)) held1_ok).trans heldCompactJ1
#print axioms compactJ1

end
end PrimeGap37.ExtJ

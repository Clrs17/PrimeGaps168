import Target168ExtJRowsJ2
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ narrowJ2 := (itemJ20 + (itemJ21 + (itemJ22 + (itemJ23 + (itemJ24 + (itemJ25 + (itemJ26 + (itemJ27 + (itemJ28 + (0)))))))))) % narrowMod row2
theorem heldCompactJ2 : orderedPack row2 .J held2 (bitPrice row2 216 eTabVec tagI2) = narrowJ2 :=
  (nine_combine row2 .J held2 (bitPrice row2 216 eTabVec tagI2)
    itemJ20_eq
    itemJ21_eq
    itemJ22_eq
    itemJ23_eq
    itemJ24_eq
    itemJ25_eq
    itemJ26_eq
    itemJ27_eq
    itemJ28_eq).trans narrowJ2_eq
#print axioms narrowJ2_eq
#print axioms heldCompactJ2

theorem compactJ2 : orderedPack row2 .J (fastAxes row2 cells2) (bitPrice row2 216 eTabVec tagI2) = narrowJ2 :=
  (congrArg (fun a => orderedPack row2 .J a (bitPrice row2 216 eTabVec tagI2)) held2_ok).trans heldCompactJ2
#print axioms compactJ2

end
end PrimeGap37.ExtJ

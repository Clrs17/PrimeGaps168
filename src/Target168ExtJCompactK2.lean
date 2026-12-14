import Target168ExtJRowsK2
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ narrowK2 := (itemK20 + (itemK21 + (itemK22 + (itemK23 + (itemK24 + (itemK25 + (itemK26 + (itemK27 + (itemK28 + (0)))))))))) % narrowMod row2
theorem heldCompactK2 : orderedPack row2 .K held2 (bitPrice row2 216 eTabVec tagK2) = narrowK2 :=
  (nine_combine row2 .K held2 (bitPrice row2 216 eTabVec tagK2)
    itemK20_eq
    itemK21_eq
    itemK22_eq
    itemK23_eq
    itemK24_eq
    itemK25_eq
    itemK26_eq
    itemK27_eq
    itemK28_eq).trans narrowK2_eq
#print axioms narrowK2_eq
#print axioms heldCompactK2

theorem compactK2 : orderedPack row2 .K (fastAxes row2 cells2) (bitPrice row2 216 eTabVec tagK2) = narrowK2 :=
  (congrArg (fun a => orderedPack row2 .K a (bitPrice row2 216 eTabVec tagK2)) held2_ok).trans heldCompactK2
#print axioms compactK2

end
end PrimeGap37.ExtJ

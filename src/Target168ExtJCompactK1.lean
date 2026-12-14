import Target168ExtJRowsK1
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ narrowK1 := (itemK10 + (itemK11 + (itemK12 + (itemK13 + (itemK14 + (itemK15 + (itemK16 + (itemK17 + (itemK18 + (0)))))))))) % narrowMod row1
theorem heldCompactK1 : orderedPack row1 .K held1 (bitPrice row1 216 eTabVec tagK1) = narrowK1 :=
  (nine_combine row1 .K held1 (bitPrice row1 216 eTabVec tagK1)
    itemK10_eq
    itemK11_eq
    itemK12_eq
    itemK13_eq
    itemK14_eq
    itemK15_eq
    itemK16_eq
    itemK17_eq
    itemK18_eq).trans narrowK1_eq
#print axioms narrowK1_eq
#print axioms heldCompactK1

theorem compactK1 : orderedPack row1 .K (fastAxes row1 cells1) (bitPrice row1 216 eTabVec tagK1) = narrowK1 :=
  (congrArg (fun a => orderedPack row1 .K a (bitPrice row1 216 eTabVec tagK1)) held1_ok).trans heldCompactK1
#print axioms compactK1

end
end PrimeGap37.ExtJ

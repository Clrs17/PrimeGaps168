import Target168ExtJRowsK0
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ narrowK0 := (itemK00 + (itemK01 + (itemK02 + (itemK03 + (itemK04 + (itemK05 + (itemK06 + (itemK07 + (itemK08 + (0)))))))))) % narrowMod row0
theorem heldCompactK0 : orderedPack row0 .K held0 (bitPrice row0 216 eTabVec tagK0) = narrowK0 :=
  (nine_combine row0 .K held0 (bitPrice row0 216 eTabVec tagK0)
    itemK00_eq
    itemK01_eq
    itemK02_eq
    itemK03_eq
    itemK04_eq
    itemK05_eq
    itemK06_eq
    itemK07_eq
    itemK08_eq).trans narrowK0_eq
#print axioms narrowK0_eq
#print axioms heldCompactK0

theorem compactK0 : orderedPack row0 .K (fastAxes row0 cells0) (bitPrice row0 216 eTabVec tagK0) = narrowK0 :=
  (congrArg (fun a => orderedPack row0 .K a (bitPrice row0 216 eTabVec tagK0)) held0_ok).trans heldCompactK0
#print axioms compactK0

end
end PrimeGap37.ExtJ

import Target168ExtJRowsJ0
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ narrowJ0 := (itemJ00 + (itemJ01 + (itemJ02 + (itemJ03 + (itemJ04 + (itemJ05 + (itemJ06 + (itemJ07 + (itemJ08 + (0)))))))))) % narrowMod row0
theorem heldCompactJ0 : orderedPack row0 .J held0 (bitPrice row0 216 eTabVec tagI0) = narrowJ0 :=
  (nine_combine row0 .J held0 (bitPrice row0 216 eTabVec tagI0)
    itemJ00_eq
    itemJ01_eq
    itemJ02_eq
    itemJ03_eq
    itemJ04_eq
    itemJ05_eq
    itemJ06_eq
    itemJ07_eq
    itemJ08_eq).trans narrowJ0_eq
#print axioms narrowJ0_eq
#print axioms heldCompactJ0

theorem compactJ0 : orderedPack row0 .J (fastAxes row0 cells0) (bitPrice row0 216 eTabVec tagI0) = narrowJ0 :=
  (congrArg (fun a => orderedPack row0 .J a (bitPrice row0 216 eTabVec tagI0)) held0_ok).trans heldCompactJ0
#print axioms compactJ0

end
end PrimeGap37.ExtJ

import Target168ExtJBind
import Target168ExtJRowI00
import Target168ExtJRowI01
import Target168ExtJRowI02
import Target168ExtJRowI03
import Target168ExtJRowI04
import Target168ExtJRowI05
import Target168ExtJRowI06
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ narrowI0 := (itemI00 + (itemI01 + (itemI02 + (itemI03 + (itemI04 + (itemI05 + (itemI06 + (itemI07 + (itemI08 + (0)))))))))) % narrowMod row0
theorem compactI0 : orderedPack row0 .I (fastAxes row0 cells0) (bitPrice row0 51 wTabVec tagI0) = narrowI0 :=
  (nine_combine row0 .I (fastAxes row0 cells0) (bitPrice row0 51 wTabVec tagI0)
    itemI00_eq
    itemI01_eq
    itemI02_eq
    itemI03_eq
    itemI04_eq
    (sameRows axes_first price_first itemI05_eq)
    (sameRows axes_first price_first itemI06_eq)
    (sameRows axes_first price_first itemI07_eq)
    (sameRows axes_old price_old itemI08_eq)).trans narrowI0_eq
#print axioms narrowI0_eq
#print axioms compactI0

end
end PrimeGap37.ExtJ

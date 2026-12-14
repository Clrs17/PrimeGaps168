import Target168ExtJCompactI2
import Target168ExtJPower2
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ backI2 := spreadAt row2 narrowI2
#print axioms backI2_eq

end
end PrimeGap37.ExtJ

import Target168ExtJCompactK1
import Target168ExtJPower1
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ backK1 := spreadAt row1 narrowK1
#print axioms backK1_eq

end
end PrimeGap37.ExtJ

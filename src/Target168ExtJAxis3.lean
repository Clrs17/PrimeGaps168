import Target168ExtJC3
import Target168ExtJAxis0
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ axis3 := axesWith row3 cells3 0 0
theorem axis3_ok : intA row3 0 0 = axis3 :=
  (congrArg (fun f : PackedPairs => f 0 0) (axesWith_eq row3 cells3_ok)).trans axis3_eq
stageJ tagI3 := intPrice row3 .I
#print axioms axis3_eq
#print axioms axis3_ok
#print axioms tagI3_eq

end
end PrimeGap37.ExtJ

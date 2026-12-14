import Target168ExtJC2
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

stageJ axis2 := axesWith row2 cells2 0 0
theorem axis2_ok : intA row2 0 0 = axis2 :=
  (congrArg (fun f : PackedPairs => f 0 0) (axesWith_eq row2 cells2_ok)).trans axis2_eq
stageJ tagI2 := intPrice row2 .I
#print axioms axis2_eq
#print axioms axis2_ok
#print axioms tagI2_eq

end
end PrimeGap37.ExtJ

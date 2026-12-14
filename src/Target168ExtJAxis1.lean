import Target168ExtJC1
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

stageJ axis1 := axesWith row1 cells1 0 0
theorem axis1_ok : intA row1 0 0 = axis1 :=
  (congrArg (fun f : PackedPairs => f 0 0) (axesWith_eq row1 cells1_ok)).trans axis1_eq
stageJ tagI1 := intPrice row1 .I
#print axioms axis1_eq
#print axioms axis1_ok
#print axioms tagI1_eq

end
end PrimeGap37.ExtJ

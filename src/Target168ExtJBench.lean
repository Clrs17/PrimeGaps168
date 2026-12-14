import Target168ExtJBits
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

def aa0 := bitAxes row0 cells0
def xxI0 := bitPrice row0 51 (priceColumn .I) tagI0
stageJ itemI07 := rowValue row0 .I aa0 xxI0 7
#print axioms itemI07_eq

end
end PrimeGap37.ExtJ

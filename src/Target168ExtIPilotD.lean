import Target168ExtIJoin
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtI
open RoughCost RoughPack Helmert.SmallGram
set_option Elab.async false
set_option maxHeartbeats 500000000
set_option maxRecDepth 700000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 350

stageJ slotD00 := contribution .den words ExtJ.erased convBits 0 0
#print axioms slotD00_eq

end PrimeGap37.ExtI
end

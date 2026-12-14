import Target168ExtJBind
import Target168ExtJC0
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ tagK0 := insertedTag row0 cells0
theorem tagK0_ok : intPrice row0 .K = tagK0 :=
  (insertedTag_ok row0 cells0_ok).trans tagK0_eq
#print axioms tagK0_eq
#print axioms tagK0_ok

end
end PrimeGap37.ExtJ

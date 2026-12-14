import Target168ExtJBind
import Target168ExtJC1
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ tagK1 := insertedTag row1 cells1
theorem tagK1_ok : intPrice row1 .K = tagK1 :=
  (insertedTag_ok row1 cells1_ok).trans tagK1_eq
#print axioms tagK1_eq
#print axioms tagK1_ok

end
end PrimeGap37.ExtJ

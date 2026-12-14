import Target168ExtJBind
import Target168ExtJC2
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ tagK2 := insertedTag row2 cells2
theorem tagK2_ok : intPrice row2 .K = tagK2 :=
  (insertedTag_ok row2 cells2_ok).trans tagK2_eq
#print axioms tagK2_eq
#print axioms tagK2_ok

end
end PrimeGap37.ExtJ

import Target168ExtJPrefix3
import Target168ExtJBind
import Target168ExtJC3
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

theorem tagK3_ok : intPrice row3 .K = tagK3 :=
  (insertedTag_ok row3 cells3_ok).trans tagK3_eq
#print axioms tagK3_ok

end
end PrimeGap37.ExtJ

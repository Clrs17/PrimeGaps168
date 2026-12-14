import Target168ExtJMarks3
import Target168ExtJCascade
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ cells3 := mkC row3 mark3
theorem cells3_ok : intC row3 = cells3 :=
  (mkC_ok row3 mark3_eq).trans cells3_eq
#print axioms cells3_eq
#print axioms cells3_ok

end
end PrimeGap37.ExtJ

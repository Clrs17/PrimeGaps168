import Target168ExtJMarks2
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

stageJ cells2 := mkC row2 mark2
theorem cells2_ok : intC row2 = cells2 :=
  (mkC_ok row2 mark2_eq).trans cells2_eq
#print axioms cells2_eq
#print axioms cells2_ok

end
end PrimeGap37.ExtJ

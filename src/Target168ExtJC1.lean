import Target168ExtJMarks1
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

stageJ cells1 := mkC row1 mark1
theorem cells1_ok : intC row1 = cells1 :=
  (mkC_ok row1 mark1_eq).trans cells1_eq
#print axioms cells1_eq
#print axioms cells1_ok

end
end PrimeGap37.ExtJ

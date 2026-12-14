import Target168ExtJMarks0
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

stageJ cells0 := mkC row0 mark0
theorem cells0_ok : intC row0 = cells0 :=
  (mkC_ok row0 mark0_eq).trans cells0_eq
#print axioms cells0_eq
#print axioms cells0_ok

end
end PrimeGap37.ExtJ

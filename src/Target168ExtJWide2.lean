import Target168ExtJAxis2
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ wide2 := Spread.stepWord 1056 7104 (lengthN row2) 17 axis2
theorem wide2_ok : Spread.stepWord 1056 7104 (lengthN row2) 17 (intA row2 0 0) = wide2 :=
  (congrArg (Spread.stepWord 1056 7104 (lengthN row2) 17) axis2_ok).trans wide2_eq
#print axioms wide2_eq
#print axioms wide2_ok

end
end PrimeGap37.ExtJ

import Target168ExtJAxis3
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ wide3 := Spread.stepWord 1056 7104 (lengthN row3) 17 axis3
theorem wide3_ok : Spread.stepWord 1056 7104 (lengthN row3) 17 (intA row3 0 0) = wide3 :=
  (congrArg (Spread.stepWord 1056 7104 (lengthN row3) 17) axis3_ok).trans wide3_eq
#print axioms wide3_eq
#print axioms wide3_ok

end
end PrimeGap37.ExtJ

import Target168ExtJAxis1
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ wide1 := Spread.stepWord 1056 7104 (lengthN row1) 17 axis1
theorem wide1_ok : Spread.stepWord 1056 7104 (lengthN row1) 17 (intA row1 0 0) = wide1 :=
  (congrArg (Spread.stepWord 1056 7104 (lengthN row1) 17) axis1_ok).trans wide1_eq
#print axioms wide1_eq
#print axioms wide1_ok

end
end PrimeGap37.ExtJ

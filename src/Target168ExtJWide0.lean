import Target168ExtJAxis0
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ wide0 := Spread.stepWord 1056 7104 (lengthN row0) 17 axis0
theorem wide0_ok : Spread.stepWord 1056 7104 (lengthN row0) 17 (intA row0 0 0) = wide0 :=
  (congrArg (Spread.stepWord 1056 7104 (lengthN row0) 17) axis0_ok).trans wide0_eq
#print axioms wide0_eq
#print axioms wide0_ok

end
end PrimeGap37.ExtJ

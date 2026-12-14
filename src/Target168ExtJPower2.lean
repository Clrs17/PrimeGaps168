import Target168ExtJWide2
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ power2 := powBlock (splitBase row2) wide2
stageJ higher2 := mulLo (splitBase row2) power2 wide2
theorem power2_I : capPow row2 .I wide2 = higher2 :=
  (congrArg (fun z => mulLo (splitBase row2) z wide2) power2_eq).trans higher2_eq
theorem power2_J : capPow row2 .J wide2 = power2 := power2_eq
theorem power2_K : capPow row2 .K wide2 = power2 := power2_eq
#print axioms power2_eq
#print axioms higher2_eq
#print axioms power2_I
#print axioms power2_J
#print axioms power2_K

end
end PrimeGap37.ExtJ

import Target168ExtJWide0
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ power0 := powBlock (splitBase row0) wide0
stageJ higher0 := mulLo (splitBase row0) power0 wide0
theorem power0_I : capPow row0 .I wide0 = higher0 :=
  (congrArg (fun z => mulLo (splitBase row0) z wide0) power0_eq).trans higher0_eq
theorem power0_J : capPow row0 .J wide0 = power0 := power0_eq
theorem power0_K : capPow row0 .K wide0 = power0 := power0_eq
#print axioms power0_eq
#print axioms higher0_eq
#print axioms power0_I
#print axioms power0_J
#print axioms power0_K

end
end PrimeGap37.ExtJ

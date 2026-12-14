import Target168ExtJWide3
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ power3 := powBlock (splitBase row3) wide3
stageJ higher3 := mulLo (splitBase row3) power3 wide3
theorem power3_I : capPow row3 .I wide3 = higher3 :=
  (congrArg (fun z => mulLo (splitBase row3) z wide3) power3_eq).trans higher3_eq
theorem power3_J : capPow row3 .J wide3 = power3 := power3_eq
theorem power3_K : capPow row3 .K wide3 = power3 := power3_eq
#print axioms power3_eq
#print axioms higher3_eq
#print axioms power3_I
#print axioms power3_J
#print axioms power3_K

end
end PrimeGap37.ExtJ

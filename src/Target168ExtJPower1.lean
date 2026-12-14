import Target168ExtJWide1
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ power1 := powBlock (splitBase row1) wide1
stageJ higher1 := mulLo (splitBase row1) power1 wide1
theorem power1_I : capPow row1 .I wide1 = higher1 :=
  (congrArg (fun z => mulLo (splitBase row1) z wide1) power1_eq).trans higher1_eq
theorem power1_J : capPow row1 .J wide1 = power1 := power1_eq
theorem power1_K : capPow row1 .K wide1 = power1 := power1_eq
#print axioms power1_eq
#print axioms higher1_eq
#print axioms power1_I
#print axioms power1_J
#print axioms power1_K

end
end PrimeGap37.ExtJ

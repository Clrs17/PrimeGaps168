import Target168ExtJBackK3
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

theorem centerK3 : lastDigit row3 power3 backK3 = committed row3 .K := by decide +kernel

theorem valueK3 : rawK row3 = readoutK row3 :=
  at_K row3 (exact_wide row3 .K (fast_matrix row3 cells3_ok)
    (e_price row3 .K (by decide) tagK3_ok)
    (fast_matrix00 row3 cells3_ok axis3_ok) wide3_eq power3_K compactK3 backK3_eq) centerK3

#print axioms centerK3
#print axioms valueK3

end
end PrimeGap37.ExtJ

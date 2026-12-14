import Target168ExtJBackK2
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

theorem centerK2 : lastDigit row2 power2 backK2 = committed row2 .K := by decide +kernel

theorem valueK2 : rawK row2 = readoutK row2 :=
  at_K row2 (exact_wide row2 .K (fast_matrix row2 cells2_ok)
    (e_price row2 .K (by decide) tagK2_ok)
    (fast_matrix00 row2 cells2_ok axis2_ok) wide2_eq power2_K compactK2 backK2_eq) centerK2

#print axioms centerK2
#print axioms valueK2

end
end PrimeGap37.ExtJ

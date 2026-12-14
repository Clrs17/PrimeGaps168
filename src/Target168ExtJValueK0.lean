import Target168ExtJBackK0
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

theorem centerK0 : lastDigit row0 power0 backK0 = committed row0 .K := by decide +kernel

theorem valueK0 : rawK row0 = readoutK row0 :=
  at_K row0 (exact_wide row0 .K (fast_matrix row0 cells0_ok)
    (e_price row0 .K (by decide) tagK0_ok)
    (fast_matrix00 row0 cells0_ok axis0_ok) wide0_eq power0_K compactK0 backK0_eq) centerK0

#print axioms centerK0
#print axioms valueK0

end
end PrimeGap37.ExtJ

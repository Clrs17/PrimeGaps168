import Target168ExtJBackK1
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

theorem centerK1 : lastDigit row1 power1 backK1 = committed row1 .K := by decide +kernel

theorem valueK1 : rawK row1 = readoutK row1 :=
  at_K row1 (exact_wide row1 .K (fast_matrix row1 cells1_ok)
    (e_price row1 .K (by decide) tagK1_ok)
    (fast_matrix00 row1 cells1_ok axis1_ok) wide1_eq power1_K compactK1 backK1_eq) centerK1

#print axioms centerK1
#print axioms valueK1

end
end PrimeGap37.ExtJ

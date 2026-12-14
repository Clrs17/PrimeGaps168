import Target168ExtJBackJ2
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

theorem centerJ2 : lastDigit row2 power2 backJ2 = committed row2 .J := by decide +kernel

theorem valueJ2 : rawJ row2 = readoutJ row2 :=
  at_J row2 (exact_wide row2 .J (fast_matrix row2 cells2_ok)
    (e_price row2 .J (by decide) (show intPrice row2 .J = tagI2 from tagI2_eq))
    (fast_matrix00 row2 cells2_ok axis2_ok) wide2_eq power2_J compactJ2 backJ2_eq) centerJ2

#print axioms centerJ2
#print axioms valueJ2

end
end PrimeGap37.ExtJ

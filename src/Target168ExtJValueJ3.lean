import Target168ExtJBackJ3
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

theorem centerJ3 : lastDigit row3 power3 backJ3 = committed row3 .J := by decide +kernel

theorem valueJ3 : rawJ row3 = readoutJ row3 :=
  at_J row3 (exact_wide row3 .J (fast_matrix row3 cells3_ok)
    (e_price row3 .J (by decide) (show intPrice row3 .J = tagI3 from tagI3_eq))
    (fast_matrix00 row3 cells3_ok axis3_ok) wide3_eq power3_J compactJ3 backJ3_eq) centerJ3

#print axioms centerJ3
#print axioms valueJ3

end
end PrimeGap37.ExtJ

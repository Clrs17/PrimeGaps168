import Target168ExtJBackJ1
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

theorem centerJ1 : lastDigit row1 power1 backJ1 = committed row1 .J := by decide +kernel

theorem valueJ1 : rawJ row1 = readoutJ row1 :=
  at_J row1 (exact_wide row1 .J (fast_matrix row1 cells1_ok)
    (e_price row1 .J (by decide) (show intPrice row1 .J = tagI1 from tagI1_eq))
    (fast_matrix00 row1 cells1_ok axis1_ok) wide1_eq power1_J compactJ1 backJ1_eq) centerJ1

#print axioms centerJ1
#print axioms valueJ1

end
end PrimeGap37.ExtJ

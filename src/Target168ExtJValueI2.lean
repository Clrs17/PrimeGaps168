import Target168ExtJBackI2
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

theorem centerI2 : lastDigit row2 higher2 backI2 = committed row2 .I := by decide +kernel

theorem valueI2 : rawI row2 = readoutI row2 :=
  at_I row2 (exact_wide row2 .I (fast_matrix row2 cells2_ok)
    (i_price row2 tagI2_eq)
    (fast_matrix00 row2 cells2_ok axis2_ok) wide2_eq power2_I compactI2 backI2_eq) centerI2

#print axioms centerI2
#print axioms valueI2

end
end PrimeGap37.ExtJ

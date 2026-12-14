import Target168ExtJBackI3
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

theorem centerI3 : lastDigit row3 higher3 backI3 = committed row3 .I := by decide +kernel

theorem valueI3 : rawI row3 = readoutI row3 :=
  at_I row3 (exact_wide row3 .I (fast_matrix row3 cells3_ok)
    (i_price row3 tagI3_eq)
    (fast_matrix00 row3 cells3_ok axis3_ok) wide3_eq power3_I compactI3 backI3_eq) centerI3

#print axioms centerI3
#print axioms valueI3

end
end PrimeGap37.ExtJ

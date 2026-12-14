import Target168ExtJBackI1
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

theorem centerI1 : lastDigit row1 higher1 backI1 = committed row1 .I := by decide +kernel

theorem valueI1 : rawI row1 = readoutI row1 :=
  at_I row1 (exact_wide row1 .I (fast_matrix row1 cells1_ok)
    (i_price row1 tagI1_eq)
    (fast_matrix00 row1 cells1_ok axis1_ok) wide1_eq power1_I compactI1 backI1_eq) centerI1

#print axioms centerI1
#print axioms valueI1

end
end PrimeGap37.ExtJ

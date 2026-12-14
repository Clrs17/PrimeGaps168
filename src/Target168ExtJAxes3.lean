import Target168ExtJTable3
import Target168ExtJColumns30
import Target168ExtJColumns31
import Target168ExtJSave
import Target168ExtJAxis3
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

theorem held3_ok : fastAxes row3 cells3 = held3 :=
  held_nine (fastAxes row3 cells3) left3_0 left3_1 left3_2 left3_3 left3_4 left3_5 left3_6 left3_7 left3_8
#print axioms held3_ok

end
end PrimeGap37.ExtJ

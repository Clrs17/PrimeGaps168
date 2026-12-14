import Target168ExtJSave
import Target168ExtJC3
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

axisJ cv3_01 88704 0 1 cells3 := fastAxes row3 cells3 0 1
#print axioms cv3_01_eq

axisJ cv3_03 88704 0 3 cells3 := fastAxes row3 cells3 0 3
#print axioms cv3_03_eq

axisJ cv3_05 88704 0 5 cells3 := fastAxes row3 cells3 0 5
#print axioms cv3_05_eq

axisJ cv3_07 88704 0 7 cells3 := fastAxes row3 cells3 0 7
#print axioms cv3_07_eq

axisJ cv3_11 88704 1 1 cells3 := fastAxes row3 cells3 1 1
#print axioms cv3_11_eq

axisJ cv3_13 88704 1 3 cells3 := fastAxes row3 cells3 1 3
#print axioms cv3_13_eq

axisJ cv3_15 88704 1 5 cells3 := fastAxes row3 cells3 1 5
#print axioms cv3_15_eq

axisJ cv3_17 88704 1 7 cells3 := fastAxes row3 cells3 1 7
#print axioms cv3_17_eq

axisJ cv3_22 88704 2 2 cells3 := fastAxes row3 cells3 2 2
#print axioms cv3_22_eq

axisJ cv3_24 88704 2 4 cells3 := fastAxes row3 cells3 2 4
#print axioms cv3_24_eq

axisJ cv3_26 88704 2 6 cells3 := fastAxes row3 cells3 2 6
#print axioms cv3_26_eq

axisJ cv3_28 88704 2 8 cells3 := fastAxes row3 cells3 2 8
#print axioms cv3_28_eq

axisJ cv3_34 88704 3 4 cells3 := fastAxes row3 cells3 3 4
#print axioms cv3_34_eq

axisJ cv3_36 88704 3 6 cells3 := fastAxes row3 cells3 3 6
#print axioms cv3_36_eq

axisJ cv3_38 88704 3 8 cells3 := fastAxes row3 cells3 3 8
#print axioms cv3_38_eq

axisJ cv3_45 88704 4 5 cells3 := fastAxes row3 cells3 4 5
#print axioms cv3_45_eq

axisJ cv3_47 88704 4 7 cells3 := fastAxes row3 cells3 4 7
#print axioms cv3_47_eq

axisJ cv3_55 88704 5 5 cells3 := fastAxes row3 cells3 5 5
#print axioms cv3_55_eq

axisJ cv3_57 88704 5 7 cells3 := fastAxes row3 cells3 5 7
#print axioms cv3_57_eq

axisJ cv3_66 88704 6 6 cells3 := fastAxes row3 cells3 6 6
#print axioms cv3_66_eq

axisJ cv3_68 88704 6 8 cells3 := fastAxes row3 cells3 6 8
#print axioms cv3_68_eq

axisJ cv3_78 88704 7 8 cells3 := fastAxes row3 cells3 7 8
#print axioms cv3_78_eq

end
end PrimeGap37.ExtJ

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

theorem left3_0 : fastAxes row3 cells3 0 = ![axis3, cv3_01, cv3_02, cv3_03, cv3_04, cv3_05, cv3_06, cv3_07, cv3_08] :=
  held_nine (fastAxes row3 cells3 0)
    (fast_matrix00 row3 cells3_ok axis3_ok)
    cv3_01_eq
    cv3_02_eq
    cv3_03_eq
    cv3_04_eq
    cv3_05_eq
    cv3_06_eq
    cv3_07_eq
    cv3_08_eq
#print axioms left3_0

theorem left3_1 : fastAxes row3 cells3 1 = ![cv3_01, cv3_11, cv3_12, cv3_13, cv3_14, cv3_15, cv3_16, cv3_17, cv3_18] :=
  held_nine (fastAxes row3 cells3 1)
    ((flipAxis row3 cells3 1 0).trans cv3_01_eq)
    cv3_11_eq
    cv3_12_eq
    cv3_13_eq
    cv3_14_eq
    cv3_15_eq
    cv3_16_eq
    cv3_17_eq
    cv3_18_eq
#print axioms left3_1

theorem left3_2 : fastAxes row3 cells3 2 = ![cv3_02, cv3_12, cv3_22, cv3_23, cv3_24, cv3_25, cv3_26, cv3_27, cv3_28] :=
  held_nine (fastAxes row3 cells3 2)
    ((flipAxis row3 cells3 2 0).trans cv3_02_eq)
    ((flipAxis row3 cells3 2 1).trans cv3_12_eq)
    cv3_22_eq
    cv3_23_eq
    cv3_24_eq
    cv3_25_eq
    cv3_26_eq
    cv3_27_eq
    cv3_28_eq
#print axioms left3_2

theorem left3_3 : fastAxes row3 cells3 3 = ![cv3_03, cv3_13, cv3_23, cv3_33, cv3_34, cv3_35, cv3_36, cv3_37, cv3_38] :=
  held_nine (fastAxes row3 cells3 3)
    ((flipAxis row3 cells3 3 0).trans cv3_03_eq)
    ((flipAxis row3 cells3 3 1).trans cv3_13_eq)
    ((flipAxis row3 cells3 3 2).trans cv3_23_eq)
    cv3_33_eq
    cv3_34_eq
    cv3_35_eq
    cv3_36_eq
    cv3_37_eq
    cv3_38_eq
#print axioms left3_3

theorem left3_4 : fastAxes row3 cells3 4 = ![cv3_04, cv3_14, cv3_24, cv3_34, cv3_44, cv3_45, cv3_46, cv3_47, cv3_48] :=
  held_nine (fastAxes row3 cells3 4)
    ((flipAxis row3 cells3 4 0).trans cv3_04_eq)
    ((flipAxis row3 cells3 4 1).trans cv3_14_eq)
    ((flipAxis row3 cells3 4 2).trans cv3_24_eq)
    ((flipAxis row3 cells3 4 3).trans cv3_34_eq)
    cv3_44_eq
    cv3_45_eq
    cv3_46_eq
    cv3_47_eq
    cv3_48_eq
#print axioms left3_4

theorem left3_5 : fastAxes row3 cells3 5 = ![cv3_05, cv3_15, cv3_25, cv3_35, cv3_45, cv3_55, cv3_56, cv3_57, cv3_58] :=
  held_nine (fastAxes row3 cells3 5)
    ((flipAxis row3 cells3 5 0).trans cv3_05_eq)
    ((flipAxis row3 cells3 5 1).trans cv3_15_eq)
    ((flipAxis row3 cells3 5 2).trans cv3_25_eq)
    ((flipAxis row3 cells3 5 3).trans cv3_35_eq)
    ((flipAxis row3 cells3 5 4).trans cv3_45_eq)
    cv3_55_eq
    cv3_56_eq
    cv3_57_eq
    cv3_58_eq
#print axioms left3_5

theorem left3_6 : fastAxes row3 cells3 6 = ![cv3_06, cv3_16, cv3_26, cv3_36, cv3_46, cv3_56, cv3_66, cv3_67, cv3_68] :=
  held_nine (fastAxes row3 cells3 6)
    ((flipAxis row3 cells3 6 0).trans cv3_06_eq)
    ((flipAxis row3 cells3 6 1).trans cv3_16_eq)
    ((flipAxis row3 cells3 6 2).trans cv3_26_eq)
    ((flipAxis row3 cells3 6 3).trans cv3_36_eq)
    ((flipAxis row3 cells3 6 4).trans cv3_46_eq)
    ((flipAxis row3 cells3 6 5).trans cv3_56_eq)
    cv3_66_eq
    cv3_67_eq
    cv3_68_eq
#print axioms left3_6

theorem left3_7 : fastAxes row3 cells3 7 = ![cv3_07, cv3_17, cv3_27, cv3_37, cv3_47, cv3_57, cv3_67, cv3_77, cv3_78] :=
  held_nine (fastAxes row3 cells3 7)
    ((flipAxis row3 cells3 7 0).trans cv3_07_eq)
    ((flipAxis row3 cells3 7 1).trans cv3_17_eq)
    ((flipAxis row3 cells3 7 2).trans cv3_27_eq)
    ((flipAxis row3 cells3 7 3).trans cv3_37_eq)
    ((flipAxis row3 cells3 7 4).trans cv3_47_eq)
    ((flipAxis row3 cells3 7 5).trans cv3_57_eq)
    ((flipAxis row3 cells3 7 6).trans cv3_67_eq)
    cv3_77_eq
    cv3_78_eq
#print axioms left3_7

theorem left3_8 : fastAxes row3 cells3 8 = ![cv3_08, cv3_18, cv3_28, cv3_38, cv3_48, cv3_58, cv3_68, cv3_78, cv3_88] :=
  held_nine (fastAxes row3 cells3 8)
    ((flipAxis row3 cells3 8 0).trans cv3_08_eq)
    ((flipAxis row3 cells3 8 1).trans cv3_18_eq)
    ((flipAxis row3 cells3 8 2).trans cv3_28_eq)
    ((flipAxis row3 cells3 8 3).trans cv3_38_eq)
    ((flipAxis row3 cells3 8 4).trans cv3_48_eq)
    ((flipAxis row3 cells3 8 5).trans cv3_58_eq)
    ((flipAxis row3 cells3 8 6).trans cv3_68_eq)
    ((flipAxis row3 cells3 8 7).trans cv3_78_eq)
    cv3_88_eq
#print axioms left3_8

noncomputable def held3 : PackedPairs := ![
  ![axis3, cv3_01, cv3_02, cv3_03, cv3_04, cv3_05, cv3_06, cv3_07, cv3_08],
  ![cv3_01, cv3_11, cv3_12, cv3_13, cv3_14, cv3_15, cv3_16, cv3_17, cv3_18],
  ![cv3_02, cv3_12, cv3_22, cv3_23, cv3_24, cv3_25, cv3_26, cv3_27, cv3_28],
  ![cv3_03, cv3_13, cv3_23, cv3_33, cv3_34, cv3_35, cv3_36, cv3_37, cv3_38],
  ![cv3_04, cv3_14, cv3_24, cv3_34, cv3_44, cv3_45, cv3_46, cv3_47, cv3_48],
  ![cv3_05, cv3_15, cv3_25, cv3_35, cv3_45, cv3_55, cv3_56, cv3_57, cv3_58],
  ![cv3_06, cv3_16, cv3_26, cv3_36, cv3_46, cv3_56, cv3_66, cv3_67, cv3_68],
  ![cv3_07, cv3_17, cv3_27, cv3_37, cv3_47, cv3_57, cv3_67, cv3_77, cv3_78],
  ![cv3_08, cv3_18, cv3_28, cv3_38, cv3_48, cv3_58, cv3_68, cv3_78, cv3_88]]
end
end PrimeGap37.ExtJ

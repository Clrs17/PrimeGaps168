import Target168ExtJSave
import Target168ExtJAxis0
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

axisJ cv0_01 51744 0 1 cells0 := fastAxes row0 cells0 0 1
#print axioms cv0_01_eq

axisJ cv0_02 51744 0 2 cells0 := fastAxes row0 cells0 0 2
#print axioms cv0_02_eq

axisJ cv0_03 51744 0 3 cells0 := fastAxes row0 cells0 0 3
#print axioms cv0_03_eq

axisJ cv0_04 51744 0 4 cells0 := fastAxes row0 cells0 0 4
#print axioms cv0_04_eq

axisJ cv0_05 51744 0 5 cells0 := fastAxes row0 cells0 0 5
#print axioms cv0_05_eq

axisJ cv0_06 51744 0 6 cells0 := fastAxes row0 cells0 0 6
#print axioms cv0_06_eq

axisJ cv0_07 51744 0 7 cells0 := fastAxes row0 cells0 0 7
#print axioms cv0_07_eq

axisJ cv0_08 51744 0 8 cells0 := fastAxes row0 cells0 0 8
#print axioms cv0_08_eq

axisJ cv0_11 51744 1 1 cells0 := fastAxes row0 cells0 1 1
#print axioms cv0_11_eq

axisJ cv0_12 51744 1 2 cells0 := fastAxes row0 cells0 1 2
#print axioms cv0_12_eq

axisJ cv0_13 51744 1 3 cells0 := fastAxes row0 cells0 1 3
#print axioms cv0_13_eq

axisJ cv0_14 51744 1 4 cells0 := fastAxes row0 cells0 1 4
#print axioms cv0_14_eq

axisJ cv0_15 51744 1 5 cells0 := fastAxes row0 cells0 1 5
#print axioms cv0_15_eq

axisJ cv0_16 51744 1 6 cells0 := fastAxes row0 cells0 1 6
#print axioms cv0_16_eq

axisJ cv0_17 51744 1 7 cells0 := fastAxes row0 cells0 1 7
#print axioms cv0_17_eq

axisJ cv0_18 51744 1 8 cells0 := fastAxes row0 cells0 1 8
#print axioms cv0_18_eq

axisJ cv0_22 51744 2 2 cells0 := fastAxes row0 cells0 2 2
#print axioms cv0_22_eq

axisJ cv0_23 51744 2 3 cells0 := fastAxes row0 cells0 2 3
#print axioms cv0_23_eq

axisJ cv0_24 51744 2 4 cells0 := fastAxes row0 cells0 2 4
#print axioms cv0_24_eq

axisJ cv0_25 51744 2 5 cells0 := fastAxes row0 cells0 2 5
#print axioms cv0_25_eq

axisJ cv0_26 51744 2 6 cells0 := fastAxes row0 cells0 2 6
#print axioms cv0_26_eq

axisJ cv0_27 51744 2 7 cells0 := fastAxes row0 cells0 2 7
#print axioms cv0_27_eq

axisJ cv0_28 51744 2 8 cells0 := fastAxes row0 cells0 2 8
#print axioms cv0_28_eq

axisJ cv0_33 51744 3 3 cells0 := fastAxes row0 cells0 3 3
#print axioms cv0_33_eq

axisJ cv0_34 51744 3 4 cells0 := fastAxes row0 cells0 3 4
#print axioms cv0_34_eq

axisJ cv0_35 51744 3 5 cells0 := fastAxes row0 cells0 3 5
#print axioms cv0_35_eq

axisJ cv0_36 51744 3 6 cells0 := fastAxes row0 cells0 3 6
#print axioms cv0_36_eq

axisJ cv0_37 51744 3 7 cells0 := fastAxes row0 cells0 3 7
#print axioms cv0_37_eq

axisJ cv0_38 51744 3 8 cells0 := fastAxes row0 cells0 3 8
#print axioms cv0_38_eq

axisJ cv0_44 51744 4 4 cells0 := fastAxes row0 cells0 4 4
#print axioms cv0_44_eq

axisJ cv0_45 51744 4 5 cells0 := fastAxes row0 cells0 4 5
#print axioms cv0_45_eq

axisJ cv0_46 51744 4 6 cells0 := fastAxes row0 cells0 4 6
#print axioms cv0_46_eq

axisJ cv0_47 51744 4 7 cells0 := fastAxes row0 cells0 4 7
#print axioms cv0_47_eq

axisJ cv0_48 51744 4 8 cells0 := fastAxes row0 cells0 4 8
#print axioms cv0_48_eq

axisJ cv0_55 51744 5 5 cells0 := fastAxes row0 cells0 5 5
#print axioms cv0_55_eq

axisJ cv0_56 51744 5 6 cells0 := fastAxes row0 cells0 5 6
#print axioms cv0_56_eq

axisJ cv0_57 51744 5 7 cells0 := fastAxes row0 cells0 5 7
#print axioms cv0_57_eq

axisJ cv0_58 51744 5 8 cells0 := fastAxes row0 cells0 5 8
#print axioms cv0_58_eq

axisJ cv0_66 51744 6 6 cells0 := fastAxes row0 cells0 6 6
#print axioms cv0_66_eq

axisJ cv0_67 51744 6 7 cells0 := fastAxes row0 cells0 6 7
#print axioms cv0_67_eq

axisJ cv0_68 51744 6 8 cells0 := fastAxes row0 cells0 6 8
#print axioms cv0_68_eq

axisJ cv0_77 51744 7 7 cells0 := fastAxes row0 cells0 7 7
#print axioms cv0_77_eq

axisJ cv0_78 51744 7 8 cells0 := fastAxes row0 cells0 7 8
#print axioms cv0_78_eq

axisJ cv0_88 51744 8 8 cells0 := fastAxes row0 cells0 8 8
#print axioms cv0_88_eq

theorem left0_0 : fastAxes row0 cells0 0 = ![axis0, cv0_01, cv0_02, cv0_03, cv0_04, cv0_05, cv0_06, cv0_07, cv0_08] :=
  held_nine (fastAxes row0 cells0 0)
    (fast_matrix00 row0 cells0_ok axis0_ok)
    cv0_01_eq
    cv0_02_eq
    cv0_03_eq
    cv0_04_eq
    cv0_05_eq
    cv0_06_eq
    cv0_07_eq
    cv0_08_eq
#print axioms left0_0

theorem left0_1 : fastAxes row0 cells0 1 = ![cv0_01, cv0_11, cv0_12, cv0_13, cv0_14, cv0_15, cv0_16, cv0_17, cv0_18] :=
  held_nine (fastAxes row0 cells0 1)
    ((flipAxis row0 cells0 1 0).trans cv0_01_eq)
    cv0_11_eq
    cv0_12_eq
    cv0_13_eq
    cv0_14_eq
    cv0_15_eq
    cv0_16_eq
    cv0_17_eq
    cv0_18_eq
#print axioms left0_1

theorem left0_2 : fastAxes row0 cells0 2 = ![cv0_02, cv0_12, cv0_22, cv0_23, cv0_24, cv0_25, cv0_26, cv0_27, cv0_28] :=
  held_nine (fastAxes row0 cells0 2)
    ((flipAxis row0 cells0 2 0).trans cv0_02_eq)
    ((flipAxis row0 cells0 2 1).trans cv0_12_eq)
    cv0_22_eq
    cv0_23_eq
    cv0_24_eq
    cv0_25_eq
    cv0_26_eq
    cv0_27_eq
    cv0_28_eq
#print axioms left0_2

theorem left0_3 : fastAxes row0 cells0 3 = ![cv0_03, cv0_13, cv0_23, cv0_33, cv0_34, cv0_35, cv0_36, cv0_37, cv0_38] :=
  held_nine (fastAxes row0 cells0 3)
    ((flipAxis row0 cells0 3 0).trans cv0_03_eq)
    ((flipAxis row0 cells0 3 1).trans cv0_13_eq)
    ((flipAxis row0 cells0 3 2).trans cv0_23_eq)
    cv0_33_eq
    cv0_34_eq
    cv0_35_eq
    cv0_36_eq
    cv0_37_eq
    cv0_38_eq
#print axioms left0_3

theorem left0_4 : fastAxes row0 cells0 4 = ![cv0_04, cv0_14, cv0_24, cv0_34, cv0_44, cv0_45, cv0_46, cv0_47, cv0_48] :=
  held_nine (fastAxes row0 cells0 4)
    ((flipAxis row0 cells0 4 0).trans cv0_04_eq)
    ((flipAxis row0 cells0 4 1).trans cv0_14_eq)
    ((flipAxis row0 cells0 4 2).trans cv0_24_eq)
    ((flipAxis row0 cells0 4 3).trans cv0_34_eq)
    cv0_44_eq
    cv0_45_eq
    cv0_46_eq
    cv0_47_eq
    cv0_48_eq
#print axioms left0_4

theorem left0_5 : fastAxes row0 cells0 5 = ![cv0_05, cv0_15, cv0_25, cv0_35, cv0_45, cv0_55, cv0_56, cv0_57, cv0_58] :=
  held_nine (fastAxes row0 cells0 5)
    ((flipAxis row0 cells0 5 0).trans cv0_05_eq)
    ((flipAxis row0 cells0 5 1).trans cv0_15_eq)
    ((flipAxis row0 cells0 5 2).trans cv0_25_eq)
    ((flipAxis row0 cells0 5 3).trans cv0_35_eq)
    ((flipAxis row0 cells0 5 4).trans cv0_45_eq)
    cv0_55_eq
    cv0_56_eq
    cv0_57_eq
    cv0_58_eq
#print axioms left0_5

theorem left0_6 : fastAxes row0 cells0 6 = ![cv0_06, cv0_16, cv0_26, cv0_36, cv0_46, cv0_56, cv0_66, cv0_67, cv0_68] :=
  held_nine (fastAxes row0 cells0 6)
    ((flipAxis row0 cells0 6 0).trans cv0_06_eq)
    ((flipAxis row0 cells0 6 1).trans cv0_16_eq)
    ((flipAxis row0 cells0 6 2).trans cv0_26_eq)
    ((flipAxis row0 cells0 6 3).trans cv0_36_eq)
    ((flipAxis row0 cells0 6 4).trans cv0_46_eq)
    ((flipAxis row0 cells0 6 5).trans cv0_56_eq)
    cv0_66_eq
    cv0_67_eq
    cv0_68_eq
#print axioms left0_6

theorem left0_7 : fastAxes row0 cells0 7 = ![cv0_07, cv0_17, cv0_27, cv0_37, cv0_47, cv0_57, cv0_67, cv0_77, cv0_78] :=
  held_nine (fastAxes row0 cells0 7)
    ((flipAxis row0 cells0 7 0).trans cv0_07_eq)
    ((flipAxis row0 cells0 7 1).trans cv0_17_eq)
    ((flipAxis row0 cells0 7 2).trans cv0_27_eq)
    ((flipAxis row0 cells0 7 3).trans cv0_37_eq)
    ((flipAxis row0 cells0 7 4).trans cv0_47_eq)
    ((flipAxis row0 cells0 7 5).trans cv0_57_eq)
    ((flipAxis row0 cells0 7 6).trans cv0_67_eq)
    cv0_77_eq
    cv0_78_eq
#print axioms left0_7

theorem left0_8 : fastAxes row0 cells0 8 = ![cv0_08, cv0_18, cv0_28, cv0_38, cv0_48, cv0_58, cv0_68, cv0_78, cv0_88] :=
  held_nine (fastAxes row0 cells0 8)
    ((flipAxis row0 cells0 8 0).trans cv0_08_eq)
    ((flipAxis row0 cells0 8 1).trans cv0_18_eq)
    ((flipAxis row0 cells0 8 2).trans cv0_28_eq)
    ((flipAxis row0 cells0 8 3).trans cv0_38_eq)
    ((flipAxis row0 cells0 8 4).trans cv0_48_eq)
    ((flipAxis row0 cells0 8 5).trans cv0_58_eq)
    ((flipAxis row0 cells0 8 6).trans cv0_68_eq)
    ((flipAxis row0 cells0 8 7).trans cv0_78_eq)
    cv0_88_eq
#print axioms left0_8

noncomputable def held0 : PackedPairs := ![
  ![axis0, cv0_01, cv0_02, cv0_03, cv0_04, cv0_05, cv0_06, cv0_07, cv0_08],
  ![cv0_01, cv0_11, cv0_12, cv0_13, cv0_14, cv0_15, cv0_16, cv0_17, cv0_18],
  ![cv0_02, cv0_12, cv0_22, cv0_23, cv0_24, cv0_25, cv0_26, cv0_27, cv0_28],
  ![cv0_03, cv0_13, cv0_23, cv0_33, cv0_34, cv0_35, cv0_36, cv0_37, cv0_38],
  ![cv0_04, cv0_14, cv0_24, cv0_34, cv0_44, cv0_45, cv0_46, cv0_47, cv0_48],
  ![cv0_05, cv0_15, cv0_25, cv0_35, cv0_45, cv0_55, cv0_56, cv0_57, cv0_58],
  ![cv0_06, cv0_16, cv0_26, cv0_36, cv0_46, cv0_56, cv0_66, cv0_67, cv0_68],
  ![cv0_07, cv0_17, cv0_27, cv0_37, cv0_47, cv0_57, cv0_67, cv0_77, cv0_78],
  ![cv0_08, cv0_18, cv0_28, cv0_38, cv0_48, cv0_58, cv0_68, cv0_78, cv0_88]]
theorem held0_ok : fastAxes row0 cells0 = held0 :=
  held_nine (fastAxes row0 cells0) left0_0 left0_1 left0_2 left0_3 left0_4 left0_5 left0_6 left0_7 left0_8
#print axioms held0_ok

end
end PrimeGap37.ExtJ

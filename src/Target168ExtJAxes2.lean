import Target168ExtJSave
import Target168ExtJAxis2
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

axisJ cv2_01 71808 0 1 cells2 := fastAxes row2 cells2 0 1
#print axioms cv2_01_eq

axisJ cv2_02 71808 0 2 cells2 := fastAxes row2 cells2 0 2
#print axioms cv2_02_eq

axisJ cv2_03 71808 0 3 cells2 := fastAxes row2 cells2 0 3
#print axioms cv2_03_eq

axisJ cv2_04 71808 0 4 cells2 := fastAxes row2 cells2 0 4
#print axioms cv2_04_eq

axisJ cv2_05 71808 0 5 cells2 := fastAxes row2 cells2 0 5
#print axioms cv2_05_eq

axisJ cv2_06 71808 0 6 cells2 := fastAxes row2 cells2 0 6
#print axioms cv2_06_eq

axisJ cv2_07 71808 0 7 cells2 := fastAxes row2 cells2 0 7
#print axioms cv2_07_eq

axisJ cv2_08 71808 0 8 cells2 := fastAxes row2 cells2 0 8
#print axioms cv2_08_eq

axisJ cv2_11 71808 1 1 cells2 := fastAxes row2 cells2 1 1
#print axioms cv2_11_eq

axisJ cv2_12 71808 1 2 cells2 := fastAxes row2 cells2 1 2
#print axioms cv2_12_eq

axisJ cv2_13 71808 1 3 cells2 := fastAxes row2 cells2 1 3
#print axioms cv2_13_eq

axisJ cv2_14 71808 1 4 cells2 := fastAxes row2 cells2 1 4
#print axioms cv2_14_eq

axisJ cv2_15 71808 1 5 cells2 := fastAxes row2 cells2 1 5
#print axioms cv2_15_eq

axisJ cv2_16 71808 1 6 cells2 := fastAxes row2 cells2 1 6
#print axioms cv2_16_eq

axisJ cv2_17 71808 1 7 cells2 := fastAxes row2 cells2 1 7
#print axioms cv2_17_eq

axisJ cv2_18 71808 1 8 cells2 := fastAxes row2 cells2 1 8
#print axioms cv2_18_eq

axisJ cv2_22 71808 2 2 cells2 := fastAxes row2 cells2 2 2
#print axioms cv2_22_eq

axisJ cv2_23 71808 2 3 cells2 := fastAxes row2 cells2 2 3
#print axioms cv2_23_eq

axisJ cv2_24 71808 2 4 cells2 := fastAxes row2 cells2 2 4
#print axioms cv2_24_eq

axisJ cv2_25 71808 2 5 cells2 := fastAxes row2 cells2 2 5
#print axioms cv2_25_eq

axisJ cv2_26 71808 2 6 cells2 := fastAxes row2 cells2 2 6
#print axioms cv2_26_eq

axisJ cv2_27 71808 2 7 cells2 := fastAxes row2 cells2 2 7
#print axioms cv2_27_eq

axisJ cv2_28 71808 2 8 cells2 := fastAxes row2 cells2 2 8
#print axioms cv2_28_eq

axisJ cv2_33 71808 3 3 cells2 := fastAxes row2 cells2 3 3
#print axioms cv2_33_eq

axisJ cv2_34 71808 3 4 cells2 := fastAxes row2 cells2 3 4
#print axioms cv2_34_eq

axisJ cv2_35 71808 3 5 cells2 := fastAxes row2 cells2 3 5
#print axioms cv2_35_eq

axisJ cv2_36 71808 3 6 cells2 := fastAxes row2 cells2 3 6
#print axioms cv2_36_eq

axisJ cv2_37 71808 3 7 cells2 := fastAxes row2 cells2 3 7
#print axioms cv2_37_eq

axisJ cv2_38 71808 3 8 cells2 := fastAxes row2 cells2 3 8
#print axioms cv2_38_eq

axisJ cv2_44 71808 4 4 cells2 := fastAxes row2 cells2 4 4
#print axioms cv2_44_eq

axisJ cv2_45 71808 4 5 cells2 := fastAxes row2 cells2 4 5
#print axioms cv2_45_eq

axisJ cv2_46 71808 4 6 cells2 := fastAxes row2 cells2 4 6
#print axioms cv2_46_eq

axisJ cv2_47 71808 4 7 cells2 := fastAxes row2 cells2 4 7
#print axioms cv2_47_eq

axisJ cv2_48 71808 4 8 cells2 := fastAxes row2 cells2 4 8
#print axioms cv2_48_eq

axisJ cv2_55 71808 5 5 cells2 := fastAxes row2 cells2 5 5
#print axioms cv2_55_eq

axisJ cv2_56 71808 5 6 cells2 := fastAxes row2 cells2 5 6
#print axioms cv2_56_eq

axisJ cv2_57 71808 5 7 cells2 := fastAxes row2 cells2 5 7
#print axioms cv2_57_eq

axisJ cv2_58 71808 5 8 cells2 := fastAxes row2 cells2 5 8
#print axioms cv2_58_eq

axisJ cv2_66 71808 6 6 cells2 := fastAxes row2 cells2 6 6
#print axioms cv2_66_eq

axisJ cv2_67 71808 6 7 cells2 := fastAxes row2 cells2 6 7
#print axioms cv2_67_eq

axisJ cv2_68 71808 6 8 cells2 := fastAxes row2 cells2 6 8
#print axioms cv2_68_eq

axisJ cv2_77 71808 7 7 cells2 := fastAxes row2 cells2 7 7
#print axioms cv2_77_eq

axisJ cv2_78 71808 7 8 cells2 := fastAxes row2 cells2 7 8
#print axioms cv2_78_eq

axisJ cv2_88 71808 8 8 cells2 := fastAxes row2 cells2 8 8
#print axioms cv2_88_eq

theorem left2_0 : fastAxes row2 cells2 0 = ![axis2, cv2_01, cv2_02, cv2_03, cv2_04, cv2_05, cv2_06, cv2_07, cv2_08] :=
  held_nine (fastAxes row2 cells2 0)
    (fast_matrix00 row2 cells2_ok axis2_ok)
    cv2_01_eq
    cv2_02_eq
    cv2_03_eq
    cv2_04_eq
    cv2_05_eq
    cv2_06_eq
    cv2_07_eq
    cv2_08_eq
#print axioms left2_0

theorem left2_1 : fastAxes row2 cells2 1 = ![cv2_01, cv2_11, cv2_12, cv2_13, cv2_14, cv2_15, cv2_16, cv2_17, cv2_18] :=
  held_nine (fastAxes row2 cells2 1)
    ((flipAxis row2 cells2 1 0).trans cv2_01_eq)
    cv2_11_eq
    cv2_12_eq
    cv2_13_eq
    cv2_14_eq
    cv2_15_eq
    cv2_16_eq
    cv2_17_eq
    cv2_18_eq
#print axioms left2_1

theorem left2_2 : fastAxes row2 cells2 2 = ![cv2_02, cv2_12, cv2_22, cv2_23, cv2_24, cv2_25, cv2_26, cv2_27, cv2_28] :=
  held_nine (fastAxes row2 cells2 2)
    ((flipAxis row2 cells2 2 0).trans cv2_02_eq)
    ((flipAxis row2 cells2 2 1).trans cv2_12_eq)
    cv2_22_eq
    cv2_23_eq
    cv2_24_eq
    cv2_25_eq
    cv2_26_eq
    cv2_27_eq
    cv2_28_eq
#print axioms left2_2

theorem left2_3 : fastAxes row2 cells2 3 = ![cv2_03, cv2_13, cv2_23, cv2_33, cv2_34, cv2_35, cv2_36, cv2_37, cv2_38] :=
  held_nine (fastAxes row2 cells2 3)
    ((flipAxis row2 cells2 3 0).trans cv2_03_eq)
    ((flipAxis row2 cells2 3 1).trans cv2_13_eq)
    ((flipAxis row2 cells2 3 2).trans cv2_23_eq)
    cv2_33_eq
    cv2_34_eq
    cv2_35_eq
    cv2_36_eq
    cv2_37_eq
    cv2_38_eq
#print axioms left2_3

theorem left2_4 : fastAxes row2 cells2 4 = ![cv2_04, cv2_14, cv2_24, cv2_34, cv2_44, cv2_45, cv2_46, cv2_47, cv2_48] :=
  held_nine (fastAxes row2 cells2 4)
    ((flipAxis row2 cells2 4 0).trans cv2_04_eq)
    ((flipAxis row2 cells2 4 1).trans cv2_14_eq)
    ((flipAxis row2 cells2 4 2).trans cv2_24_eq)
    ((flipAxis row2 cells2 4 3).trans cv2_34_eq)
    cv2_44_eq
    cv2_45_eq
    cv2_46_eq
    cv2_47_eq
    cv2_48_eq
#print axioms left2_4

theorem left2_5 : fastAxes row2 cells2 5 = ![cv2_05, cv2_15, cv2_25, cv2_35, cv2_45, cv2_55, cv2_56, cv2_57, cv2_58] :=
  held_nine (fastAxes row2 cells2 5)
    ((flipAxis row2 cells2 5 0).trans cv2_05_eq)
    ((flipAxis row2 cells2 5 1).trans cv2_15_eq)
    ((flipAxis row2 cells2 5 2).trans cv2_25_eq)
    ((flipAxis row2 cells2 5 3).trans cv2_35_eq)
    ((flipAxis row2 cells2 5 4).trans cv2_45_eq)
    cv2_55_eq
    cv2_56_eq
    cv2_57_eq
    cv2_58_eq
#print axioms left2_5

theorem left2_6 : fastAxes row2 cells2 6 = ![cv2_06, cv2_16, cv2_26, cv2_36, cv2_46, cv2_56, cv2_66, cv2_67, cv2_68] :=
  held_nine (fastAxes row2 cells2 6)
    ((flipAxis row2 cells2 6 0).trans cv2_06_eq)
    ((flipAxis row2 cells2 6 1).trans cv2_16_eq)
    ((flipAxis row2 cells2 6 2).trans cv2_26_eq)
    ((flipAxis row2 cells2 6 3).trans cv2_36_eq)
    ((flipAxis row2 cells2 6 4).trans cv2_46_eq)
    ((flipAxis row2 cells2 6 5).trans cv2_56_eq)
    cv2_66_eq
    cv2_67_eq
    cv2_68_eq
#print axioms left2_6

theorem left2_7 : fastAxes row2 cells2 7 = ![cv2_07, cv2_17, cv2_27, cv2_37, cv2_47, cv2_57, cv2_67, cv2_77, cv2_78] :=
  held_nine (fastAxes row2 cells2 7)
    ((flipAxis row2 cells2 7 0).trans cv2_07_eq)
    ((flipAxis row2 cells2 7 1).trans cv2_17_eq)
    ((flipAxis row2 cells2 7 2).trans cv2_27_eq)
    ((flipAxis row2 cells2 7 3).trans cv2_37_eq)
    ((flipAxis row2 cells2 7 4).trans cv2_47_eq)
    ((flipAxis row2 cells2 7 5).trans cv2_57_eq)
    ((flipAxis row2 cells2 7 6).trans cv2_67_eq)
    cv2_77_eq
    cv2_78_eq
#print axioms left2_7

theorem left2_8 : fastAxes row2 cells2 8 = ![cv2_08, cv2_18, cv2_28, cv2_38, cv2_48, cv2_58, cv2_68, cv2_78, cv2_88] :=
  held_nine (fastAxes row2 cells2 8)
    ((flipAxis row2 cells2 8 0).trans cv2_08_eq)
    ((flipAxis row2 cells2 8 1).trans cv2_18_eq)
    ((flipAxis row2 cells2 8 2).trans cv2_28_eq)
    ((flipAxis row2 cells2 8 3).trans cv2_38_eq)
    ((flipAxis row2 cells2 8 4).trans cv2_48_eq)
    ((flipAxis row2 cells2 8 5).trans cv2_58_eq)
    ((flipAxis row2 cells2 8 6).trans cv2_68_eq)
    ((flipAxis row2 cells2 8 7).trans cv2_78_eq)
    cv2_88_eq
#print axioms left2_8

noncomputable def held2 : PackedPairs := ![
  ![axis2, cv2_01, cv2_02, cv2_03, cv2_04, cv2_05, cv2_06, cv2_07, cv2_08],
  ![cv2_01, cv2_11, cv2_12, cv2_13, cv2_14, cv2_15, cv2_16, cv2_17, cv2_18],
  ![cv2_02, cv2_12, cv2_22, cv2_23, cv2_24, cv2_25, cv2_26, cv2_27, cv2_28],
  ![cv2_03, cv2_13, cv2_23, cv2_33, cv2_34, cv2_35, cv2_36, cv2_37, cv2_38],
  ![cv2_04, cv2_14, cv2_24, cv2_34, cv2_44, cv2_45, cv2_46, cv2_47, cv2_48],
  ![cv2_05, cv2_15, cv2_25, cv2_35, cv2_45, cv2_55, cv2_56, cv2_57, cv2_58],
  ![cv2_06, cv2_16, cv2_26, cv2_36, cv2_46, cv2_56, cv2_66, cv2_67, cv2_68],
  ![cv2_07, cv2_17, cv2_27, cv2_37, cv2_47, cv2_57, cv2_67, cv2_77, cv2_78],
  ![cv2_08, cv2_18, cv2_28, cv2_38, cv2_48, cv2_58, cv2_68, cv2_78, cv2_88]]
theorem held2_ok : fastAxes row2 cells2 = held2 :=
  held_nine (fastAxes row2 cells2) left2_0 left2_1 left2_2 left2_3 left2_4 left2_5 left2_6 left2_7 left2_8
#print axioms held2_ok

end
end PrimeGap37.ExtJ

import Target168ExtJSave
import Target168ExtJAxis1
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

axisJ cv1_01 62304 0 1 cells1 := fastAxes row1 cells1 0 1
#print axioms cv1_01_eq

axisJ cv1_02 62304 0 2 cells1 := fastAxes row1 cells1 0 2
#print axioms cv1_02_eq

axisJ cv1_03 62304 0 3 cells1 := fastAxes row1 cells1 0 3
#print axioms cv1_03_eq

axisJ cv1_04 62304 0 4 cells1 := fastAxes row1 cells1 0 4
#print axioms cv1_04_eq

axisJ cv1_05 62304 0 5 cells1 := fastAxes row1 cells1 0 5
#print axioms cv1_05_eq

axisJ cv1_06 62304 0 6 cells1 := fastAxes row1 cells1 0 6
#print axioms cv1_06_eq

axisJ cv1_07 62304 0 7 cells1 := fastAxes row1 cells1 0 7
#print axioms cv1_07_eq

axisJ cv1_08 62304 0 8 cells1 := fastAxes row1 cells1 0 8
#print axioms cv1_08_eq

axisJ cv1_11 62304 1 1 cells1 := fastAxes row1 cells1 1 1
#print axioms cv1_11_eq

axisJ cv1_12 62304 1 2 cells1 := fastAxes row1 cells1 1 2
#print axioms cv1_12_eq

axisJ cv1_13 62304 1 3 cells1 := fastAxes row1 cells1 1 3
#print axioms cv1_13_eq

axisJ cv1_14 62304 1 4 cells1 := fastAxes row1 cells1 1 4
#print axioms cv1_14_eq

axisJ cv1_15 62304 1 5 cells1 := fastAxes row1 cells1 1 5
#print axioms cv1_15_eq

axisJ cv1_16 62304 1 6 cells1 := fastAxes row1 cells1 1 6
#print axioms cv1_16_eq

axisJ cv1_17 62304 1 7 cells1 := fastAxes row1 cells1 1 7
#print axioms cv1_17_eq

axisJ cv1_18 62304 1 8 cells1 := fastAxes row1 cells1 1 8
#print axioms cv1_18_eq

axisJ cv1_22 62304 2 2 cells1 := fastAxes row1 cells1 2 2
#print axioms cv1_22_eq

axisJ cv1_23 62304 2 3 cells1 := fastAxes row1 cells1 2 3
#print axioms cv1_23_eq

axisJ cv1_24 62304 2 4 cells1 := fastAxes row1 cells1 2 4
#print axioms cv1_24_eq

axisJ cv1_25 62304 2 5 cells1 := fastAxes row1 cells1 2 5
#print axioms cv1_25_eq

axisJ cv1_26 62304 2 6 cells1 := fastAxes row1 cells1 2 6
#print axioms cv1_26_eq

axisJ cv1_27 62304 2 7 cells1 := fastAxes row1 cells1 2 7
#print axioms cv1_27_eq

axisJ cv1_28 62304 2 8 cells1 := fastAxes row1 cells1 2 8
#print axioms cv1_28_eq

axisJ cv1_33 62304 3 3 cells1 := fastAxes row1 cells1 3 3
#print axioms cv1_33_eq

axisJ cv1_34 62304 3 4 cells1 := fastAxes row1 cells1 3 4
#print axioms cv1_34_eq

axisJ cv1_35 62304 3 5 cells1 := fastAxes row1 cells1 3 5
#print axioms cv1_35_eq

axisJ cv1_36 62304 3 6 cells1 := fastAxes row1 cells1 3 6
#print axioms cv1_36_eq

axisJ cv1_37 62304 3 7 cells1 := fastAxes row1 cells1 3 7
#print axioms cv1_37_eq

axisJ cv1_38 62304 3 8 cells1 := fastAxes row1 cells1 3 8
#print axioms cv1_38_eq

axisJ cv1_44 62304 4 4 cells1 := fastAxes row1 cells1 4 4
#print axioms cv1_44_eq

axisJ cv1_45 62304 4 5 cells1 := fastAxes row1 cells1 4 5
#print axioms cv1_45_eq

axisJ cv1_46 62304 4 6 cells1 := fastAxes row1 cells1 4 6
#print axioms cv1_46_eq

axisJ cv1_47 62304 4 7 cells1 := fastAxes row1 cells1 4 7
#print axioms cv1_47_eq

axisJ cv1_48 62304 4 8 cells1 := fastAxes row1 cells1 4 8
#print axioms cv1_48_eq

axisJ cv1_55 62304 5 5 cells1 := fastAxes row1 cells1 5 5
#print axioms cv1_55_eq

axisJ cv1_56 62304 5 6 cells1 := fastAxes row1 cells1 5 6
#print axioms cv1_56_eq

axisJ cv1_57 62304 5 7 cells1 := fastAxes row1 cells1 5 7
#print axioms cv1_57_eq

axisJ cv1_58 62304 5 8 cells1 := fastAxes row1 cells1 5 8
#print axioms cv1_58_eq

axisJ cv1_66 62304 6 6 cells1 := fastAxes row1 cells1 6 6
#print axioms cv1_66_eq

axisJ cv1_67 62304 6 7 cells1 := fastAxes row1 cells1 6 7
#print axioms cv1_67_eq

axisJ cv1_68 62304 6 8 cells1 := fastAxes row1 cells1 6 8
#print axioms cv1_68_eq

axisJ cv1_77 62304 7 7 cells1 := fastAxes row1 cells1 7 7
#print axioms cv1_77_eq

axisJ cv1_78 62304 7 8 cells1 := fastAxes row1 cells1 7 8
#print axioms cv1_78_eq

axisJ cv1_88 62304 8 8 cells1 := fastAxes row1 cells1 8 8
#print axioms cv1_88_eq

theorem left1_0 : fastAxes row1 cells1 0 = ![axis1, cv1_01, cv1_02, cv1_03, cv1_04, cv1_05, cv1_06, cv1_07, cv1_08] :=
  held_nine (fastAxes row1 cells1 0)
    (fast_matrix00 row1 cells1_ok axis1_ok)
    cv1_01_eq
    cv1_02_eq
    cv1_03_eq
    cv1_04_eq
    cv1_05_eq
    cv1_06_eq
    cv1_07_eq
    cv1_08_eq
#print axioms left1_0

theorem left1_1 : fastAxes row1 cells1 1 = ![cv1_01, cv1_11, cv1_12, cv1_13, cv1_14, cv1_15, cv1_16, cv1_17, cv1_18] :=
  held_nine (fastAxes row1 cells1 1)
    ((flipAxis row1 cells1 1 0).trans cv1_01_eq)
    cv1_11_eq
    cv1_12_eq
    cv1_13_eq
    cv1_14_eq
    cv1_15_eq
    cv1_16_eq
    cv1_17_eq
    cv1_18_eq
#print axioms left1_1

theorem left1_2 : fastAxes row1 cells1 2 = ![cv1_02, cv1_12, cv1_22, cv1_23, cv1_24, cv1_25, cv1_26, cv1_27, cv1_28] :=
  held_nine (fastAxes row1 cells1 2)
    ((flipAxis row1 cells1 2 0).trans cv1_02_eq)
    ((flipAxis row1 cells1 2 1).trans cv1_12_eq)
    cv1_22_eq
    cv1_23_eq
    cv1_24_eq
    cv1_25_eq
    cv1_26_eq
    cv1_27_eq
    cv1_28_eq
#print axioms left1_2

theorem left1_3 : fastAxes row1 cells1 3 = ![cv1_03, cv1_13, cv1_23, cv1_33, cv1_34, cv1_35, cv1_36, cv1_37, cv1_38] :=
  held_nine (fastAxes row1 cells1 3)
    ((flipAxis row1 cells1 3 0).trans cv1_03_eq)
    ((flipAxis row1 cells1 3 1).trans cv1_13_eq)
    ((flipAxis row1 cells1 3 2).trans cv1_23_eq)
    cv1_33_eq
    cv1_34_eq
    cv1_35_eq
    cv1_36_eq
    cv1_37_eq
    cv1_38_eq
#print axioms left1_3

theorem left1_4 : fastAxes row1 cells1 4 = ![cv1_04, cv1_14, cv1_24, cv1_34, cv1_44, cv1_45, cv1_46, cv1_47, cv1_48] :=
  held_nine (fastAxes row1 cells1 4)
    ((flipAxis row1 cells1 4 0).trans cv1_04_eq)
    ((flipAxis row1 cells1 4 1).trans cv1_14_eq)
    ((flipAxis row1 cells1 4 2).trans cv1_24_eq)
    ((flipAxis row1 cells1 4 3).trans cv1_34_eq)
    cv1_44_eq
    cv1_45_eq
    cv1_46_eq
    cv1_47_eq
    cv1_48_eq
#print axioms left1_4

theorem left1_5 : fastAxes row1 cells1 5 = ![cv1_05, cv1_15, cv1_25, cv1_35, cv1_45, cv1_55, cv1_56, cv1_57, cv1_58] :=
  held_nine (fastAxes row1 cells1 5)
    ((flipAxis row1 cells1 5 0).trans cv1_05_eq)
    ((flipAxis row1 cells1 5 1).trans cv1_15_eq)
    ((flipAxis row1 cells1 5 2).trans cv1_25_eq)
    ((flipAxis row1 cells1 5 3).trans cv1_35_eq)
    ((flipAxis row1 cells1 5 4).trans cv1_45_eq)
    cv1_55_eq
    cv1_56_eq
    cv1_57_eq
    cv1_58_eq
#print axioms left1_5

theorem left1_6 : fastAxes row1 cells1 6 = ![cv1_06, cv1_16, cv1_26, cv1_36, cv1_46, cv1_56, cv1_66, cv1_67, cv1_68] :=
  held_nine (fastAxes row1 cells1 6)
    ((flipAxis row1 cells1 6 0).trans cv1_06_eq)
    ((flipAxis row1 cells1 6 1).trans cv1_16_eq)
    ((flipAxis row1 cells1 6 2).trans cv1_26_eq)
    ((flipAxis row1 cells1 6 3).trans cv1_36_eq)
    ((flipAxis row1 cells1 6 4).trans cv1_46_eq)
    ((flipAxis row1 cells1 6 5).trans cv1_56_eq)
    cv1_66_eq
    cv1_67_eq
    cv1_68_eq
#print axioms left1_6

theorem left1_7 : fastAxes row1 cells1 7 = ![cv1_07, cv1_17, cv1_27, cv1_37, cv1_47, cv1_57, cv1_67, cv1_77, cv1_78] :=
  held_nine (fastAxes row1 cells1 7)
    ((flipAxis row1 cells1 7 0).trans cv1_07_eq)
    ((flipAxis row1 cells1 7 1).trans cv1_17_eq)
    ((flipAxis row1 cells1 7 2).trans cv1_27_eq)
    ((flipAxis row1 cells1 7 3).trans cv1_37_eq)
    ((flipAxis row1 cells1 7 4).trans cv1_47_eq)
    ((flipAxis row1 cells1 7 5).trans cv1_57_eq)
    ((flipAxis row1 cells1 7 6).trans cv1_67_eq)
    cv1_77_eq
    cv1_78_eq
#print axioms left1_7

theorem left1_8 : fastAxes row1 cells1 8 = ![cv1_08, cv1_18, cv1_28, cv1_38, cv1_48, cv1_58, cv1_68, cv1_78, cv1_88] :=
  held_nine (fastAxes row1 cells1 8)
    ((flipAxis row1 cells1 8 0).trans cv1_08_eq)
    ((flipAxis row1 cells1 8 1).trans cv1_18_eq)
    ((flipAxis row1 cells1 8 2).trans cv1_28_eq)
    ((flipAxis row1 cells1 8 3).trans cv1_38_eq)
    ((flipAxis row1 cells1 8 4).trans cv1_48_eq)
    ((flipAxis row1 cells1 8 5).trans cv1_58_eq)
    ((flipAxis row1 cells1 8 6).trans cv1_68_eq)
    ((flipAxis row1 cells1 8 7).trans cv1_78_eq)
    cv1_88_eq
#print axioms left1_8

noncomputable def held1 : PackedPairs := ![
  ![axis1, cv1_01, cv1_02, cv1_03, cv1_04, cv1_05, cv1_06, cv1_07, cv1_08],
  ![cv1_01, cv1_11, cv1_12, cv1_13, cv1_14, cv1_15, cv1_16, cv1_17, cv1_18],
  ![cv1_02, cv1_12, cv1_22, cv1_23, cv1_24, cv1_25, cv1_26, cv1_27, cv1_28],
  ![cv1_03, cv1_13, cv1_23, cv1_33, cv1_34, cv1_35, cv1_36, cv1_37, cv1_38],
  ![cv1_04, cv1_14, cv1_24, cv1_34, cv1_44, cv1_45, cv1_46, cv1_47, cv1_48],
  ![cv1_05, cv1_15, cv1_25, cv1_35, cv1_45, cv1_55, cv1_56, cv1_57, cv1_58],
  ![cv1_06, cv1_16, cv1_26, cv1_36, cv1_46, cv1_56, cv1_66, cv1_67, cv1_68],
  ![cv1_07, cv1_17, cv1_27, cv1_37, cv1_47, cv1_57, cv1_67, cv1_77, cv1_78],
  ![cv1_08, cv1_18, cv1_28, cv1_38, cv1_48, cv1_58, cv1_68, cv1_78, cv1_88]]
theorem held1_ok : fastAxes row1 cells1 = held1 :=
  held_nine (fastAxes row1 cells1) left1_0 left1_1 left1_2 left1_3 left1_4 left1_5 left1_6 left1_7 left1_8
#print axioms held1_ok

end
end PrimeGap37.ExtJ

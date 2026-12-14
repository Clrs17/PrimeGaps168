import Target168ExtJFinish
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ pTab0 := profileColumn 0
#print axioms pTab0_eq
stageJ pTab1 := profileColumn 1
#print axioms pTab1_eq
stageJ pTab2 := profileColumn 2
#print axioms pTab2_eq
stageJ pTab3 := profileColumn 3
#print axioms pTab3_eq
stageJ pTab4 := profileColumn 4
#print axioms pTab4_eq
stageJ pTab5 := profileColumn 5
#print axioms pTab5_eq
stageJ pTab6 := profileColumn 6
#print axioms pTab6_eq
stageJ pTab7 := profileColumn 7
#print axioms pTab7_eq
stageJ pTab8 := profileColumn 8
#print axioms pTab8_eq

noncomputable def pTabVec : Slot → ℤ := ![pTab0, pTab1, pTab2, pTab3, pTab4, pTab5, pTab6, pTab7, pTab8]

theorem pTabVec_ok : pTabVec = profileColumn := by
  funext i
  fin_cases i
  · exact pTab0_eq.symm
  · exact pTab1_eq.symm
  · exact pTab2_eq.symm
  · exact pTab3_eq.symm
  · exact pTab4_eq.symm
  · exact pTab5_eq.symm
  · exact pTab6_eq.symm
  · exact pTab7_eq.symm
  · exact pTab8_eq.symm
#print axioms pTabVec_ok

stageJ wTab0 := priceColumn .I 0
#print axioms wTab0_eq
stageJ wTab1 := priceColumn .I 1
#print axioms wTab1_eq
stageJ wTab2 := priceColumn .I 2
#print axioms wTab2_eq
stageJ wTab3 := priceColumn .I 3
#print axioms wTab3_eq
stageJ wTab4 := priceColumn .I 4
#print axioms wTab4_eq
stageJ wTab5 := priceColumn .I 5
#print axioms wTab5_eq
stageJ wTab6 := priceColumn .I 6
#print axioms wTab6_eq
stageJ wTab7 := priceColumn .I 7
#print axioms wTab7_eq
stageJ wTab8 := priceColumn .I 8
#print axioms wTab8_eq

noncomputable def wTabVec : Slot → ℤ := ![wTab0, wTab1, wTab2, wTab3, wTab4, wTab5, wTab6, wTab7, wTab8]

theorem wTabVec_ok : wTabVec = priceColumn .I := by
  funext i
  fin_cases i
  · exact wTab0_eq.symm
  · exact wTab1_eq.symm
  · exact wTab2_eq.symm
  · exact wTab3_eq.symm
  · exact wTab4_eq.symm
  · exact wTab5_eq.symm
  · exact wTab6_eq.symm
  · exact wTab7_eq.symm
  · exact wTab8_eq.symm
#print axioms wTabVec_ok


end
end PrimeGap37.ExtJ

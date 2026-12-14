import Target168ExtJBind
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ eTab0 := erased 0
#print axioms eTab0_eq
stageJ eTab1 := erased 1
#print axioms eTab1_eq
stageJ eTab2 := erased 2
#print axioms eTab2_eq
stageJ eTab3 := erased 3
#print axioms eTab3_eq
stageJ eTab4 := erased 4
#print axioms eTab4_eq
stageJ eTab5 := erased 5
#print axioms eTab5_eq
stageJ eTab6 := erased 6
#print axioms eTab6_eq
stageJ eTab7 := erased 7
#print axioms eTab7_eq
stageJ eTab8 := erased 8
#print axioms eTab8_eq

noncomputable def eTabVec : Slot → ℤ := ![eTab0, eTab1, eTab2, eTab3, eTab4, eTab5, eTab6, eTab7, eTab8]

theorem eTabVec_ok : eTabVec = erased := by
  funext i
  fin_cases i
  · exact eTab0_eq.symm
  · exact eTab1_eq.symm
  · exact eTab2_eq.symm
  · exact eTab3_eq.symm
  · exact eTab4_eq.symm
  · exact eTab5_eq.symm
  · exact eTab6_eq.symm
  · exact eTab7_eq.symm
  · exact eTab8_eq.symm
#print axioms eTabVec_ok

theorem e_price (p : Row) (r : ReceiptLine) (hr : r ≠ .I) {v : ℤ}
    (hv : intPrice p r = v) : inputPrice p r (bitPrice p 216 eTabVec v) := by
  rw [eTabVec_ok]
  exact bit_tag p r hv (erased_ok r hr) (by cases r with
    | I => exact (hr rfl).elim
    | J => rfl
    | K => rfl)
#print axioms e_price

end
end PrimeGap37.ExtJ

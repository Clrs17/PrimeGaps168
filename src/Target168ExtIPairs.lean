import Target168ExtIPrice
/-! §9. Apply fastPiece_eq to the actual slot inside the original symmetric sum.
The diagonal has multiplicity one, each strict off-diagonal has two. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtI
open RoughCost RoughPack Helmert.SmallGram
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
set_option exponentiation.threshold 100000
set_option pp.maxSteps 350

theorem slot_le (l t : Slot) (h : t ≤ l) {v : ℤ}
    (hv : fastPiece words ExtJ.eTabVec conv l t = v) :
    (if t ≤ l then (ExtL.multiplicity (l,t):ℤ) *
      contribution .num words ExtJ.eTabVec conv l t else 0) =
    (ExtL.multiplicity (l,t):ℤ) * v := by
  rw [ite_eq_left h, fastPiece_eq conv_ok (fun i => congrFun ExtJ.eTabVec_ok.symm i), hv]

theorem slot_gt (l t : Slot) (h : l < t) :
    (if t ≤ l then (ExtL.multiplicity (l,t):ℤ) *
      contribution .num words ExtJ.eTabVec conv l t else 0) = 0 :=
  ite_eq_right h.not_ge

#print axioms slot_le
#print axioms slot_gt

end PrimeGap37.ExtI
end

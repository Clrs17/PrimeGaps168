import Target168ExtJEngine
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

/-! §14.6. Hold the exact charge word fixed for every order. -/
def fromMark (u : ℤ) : ℕ → ℤ
  | 0 => 1
  | k+1 => fromMark u k * u % powerMod

def oneOrder (p : Row) (u : ℤ) (k : ℕ) :=
  Helmert.DigitSplit.rebuild (fun _ : Unit => powerBase) (cellBase p) 1422 11
    (fun i f => regraded p k i (f ())) (fun _ => fromMark u k)

def sumOrders (p : Row) (u : ℤ) :=
  padded 1 (ordCount p) 5 (oneOrder p u)

def mkC (p : Row) (u : ℤ) :=
  runWord (cellBase p) 1422 (sumOrders p u)

theorem fromMark_ok (p : Row) (k : ℕ) : fastRoll p k = fromMark (intMarks p) k := by
  induction k with
  | zero => rfl
  | succ i ih => rw [fastRoll,fromMark,ih]

theorem mkC_ok (p : Row) {u : ℤ} (h : intMarks p = u) :
    intC p = mkC p u := by
  have e : intOrder p = oneOrder p u := by
    funext k
    unfold intOrder oneOrder
    rw [fromMark_ok,h]
  unfold intC mkC sumOrders
  rw [e]

def nine (f : Slot → ℤ) := ((List.finRange 9).map f).sum

def rowValue (p : Row) (r : ReceiptLine) (a x : PackedPairs) (l : Slot) :=
  nine (halfPair (slotProduct r a x) l) % narrowMod p

theorem byRows (p : Row) (r : ReceiptLine) (a x : PackedPairs) :
    orderedPack p r a x = nine (rowValue p r a x) % narrowMod p := by
  have h : ∀ f : Slot → ℤ, nine f = ∑ i, f i := fun f => by
    rw [nine,Fin.sum_univ_def]
  unfold orderedPack
  rw [h]
  apply Int.ModEq.symm
  apply Int.ModEq.sum
  intro l _
  rw [rowValue,h]
  exact Int.mod_modEq _ _

#print axioms fromMark_ok
#print axioms mkC_ok
#print axioms byRows

end
end PrimeGap37.ExtJ

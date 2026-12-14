import Target168ExtABounds
import Target168ExtJInputs

/-! target168_helmcert_smalltail.md §§14.6–8 and target168_rough_integer.md §8.
Re-use the integer charge theorem and exact order recurrence, the real marker
bounds and the frozen A tables. The first pair of input obligations is now
an actual closed proof on the original Row family. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail
open RoughPack
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1400
set_option pp.maxSteps 500

noncomputable def profileAt (l : Slot) (j : ℕ) :=
  RoughCost.readPacked 42 ExtA.profileCode (1422*l.val+j)
noncomputable def weightAt (l : Slot) (j : ℕ) :=
  RoughCost.readPacked 50 ExtA.weightCode (9*j+l.val)
noncomputable def profileColumn (l : Slot) :=
  integerColumn profileRadix (profileAt l)
noncomputable def priceColumn (r : ReceiptLine) (l : Slot) :=
  match r with
  | .I => integerColumn (weightRadix .I) (fun i => weightAt l (1421-i))
  | _ => trueBack r l

attribute [local irreducible] RoughWitness.profile RoughWitness.weight
  ExtA.profileCode ExtA.weightCode Cword markWord qWord eraseWord

theorem profileColumn_ok (l : Slot) :
    puts profileRadix (RoughWitness.profile l) (profileColumn l) := by
  have h : profileColumn l = trueAxes l := by
    unfold profileColumn trueAxes integerColumn
    rw [padded_eq _ _ (by decide : 1422 ≤ 2^11),
      padded_eq _ _ (by decide : 1422 ≤ 2^11)]
    refine sum_congr rfl fun i hi => ?_
    rw [ExtA.read_profiles l (Nat.le_of_lt_succ (mem_range.mp hi))]
    rfl
  rw [h]
  exact trueAxes_pack l

theorem priceColumn_ok (r : ReceiptLine) (l : Slot) :
    puts (weightRadix r) (firstEra r l) (priceColumn r l) := by
  have h : priceColumn r l = trueBack r l := by
    cases r with
    | I =>
      unfold priceColumn trueBack integerColumn
      rw [padded_eq _ _ (by decide : 1422 ≤ 2^11),
        padded_eq _ _ (by decide : 1422 ≤ 2^11)]
      refine sum_congr rfl fun i _ => ?_
      rw [firstEra, weights, ExtA.read_weights l (Nat.sub_le 1421 i)]
      rfl
    | J => rfl
    | K => rfl
  rw [h]
  exact trueBack_pack r l

noncomputable def intMarks (p : Row) : ℤ :=
  padded powerBase 1422 11 (fun i => (LogInteger.charge p i : ℤ))

theorem intMarks_eq (p : Row) : intMarks p = marksRaw p := by
  unfold intMarks marksRaw
  rw [padded_eq _ _ (by decide : 1422 ≤ 2^11),
    padded_eq _ _ (by decide : 1422 ≤ 2^11)]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [rawAt, dite_eq_left h]
  exact congrArg (fun n : ℕ => (n:ℤ) * (powerBase:ℤ)^i)
    (LogInteger.charge_eq p ⟨i,h⟩)

noncomputable def fastRoll (p : Row) : ℕ → ℤ
  | 0 => 1
  | k+1 => fastRoll p k * intMarks p % powerMod

theorem fastRoll_eq (p : Row) (k : ℕ) : fastRoll p k = roll p k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fastRoll,roll,ih,intMarks_eq]

noncomputable def intOrder (p : Row) (k : ℕ) :=
  Helmert.DigitSplit.rebuild (fun _ : Unit => powerBase) (cellBase p) 1422 11
    (fun i f => regraded p k i (f ())) (fun _ => fastRoll p k)

theorem intOrder_eq (p : Row) (k : ℕ) : intOrder p k = packedOrder p k := by
  unfold intOrder packedOrder
  rw [fastRoll_eq]

noncomputable def intC (p : Row) :=
  runWord (cellBase p) 1422 (padded 1 (ordCount p) 5 (intOrder p))

theorem intC_eq (p : Row) : intC p = Cword p := by
  unfold intC Cword totalOrders
  rw [show intOrder p = packedOrder p from funext (intOrder_eq p)]

noncomputable def intPrice (p : Row) : ReceiptLine → ℤ
  | .I | .J => ordinaryTag p * geomWord (cellBase p) 1422
  | .K => Helmert.DigitSplit.rebuild (fun _ : Unit => cellBase p) (cellBase p) 1422 11
      (fun i z => (LogInteger.actualQ (1421-i):ℤ) * turnLine p (z ()))
      (fun _ => runWord (cellBase p) 1422 (intC p))

theorem intPrice_eq (p : Row) (r : ReceiptLine) : intPrice p r = priceData p r := by
  cases r with
  | I => rfl
  | J => rfl
  | K =>
    rw [intPrice,priceData,intC_eq,Jword]
    rw [show LogInteger.actualQ = qWord from funext LogInteger.actual_price]
    rfl

noncomputable def intA (p : Row) : PackedPairs := fun l t =>
  columns p profileRadix (profileColumn l) (profileColumn t) (intC p)

noncomputable def intX (p : Row) (r : ReceiptLine) : PackedPairs := fun l t =>
  columns p (weightRadix r) (priceColumn r l) (priceColumn r t) (intPrice p r)

theorem matrix_ok (p : Row) : inputMatrix p (intA p) := by
  have ha : intA p = fromProfiles p profileColumn := by
    funext l t
    unfold intA fromProfiles
    rw [intC_eq]
  rw [ha]
  exact axes_read ExtA.originalBounds p profileColumn_ok

theorem price_ok (p : Row) (r : ReceiptLine) : inputPrice p r (intX p r) := by
  have hx : intX p r = fromWeights p r (priceColumn r) := by
    funext l t
    unfold intX fromWeights
    rw [intPrice_eq]
  rw [hx]
  exact weight_read ExtA.originalBounds p r (priceColumn_ok r)

#print axioms profileColumn_ok
#print axioms priceColumn_ok
#print axioms intMarks_eq
#print axioms fastRoll_eq
#print axioms intOrder_eq
#print axioms intC_eq
#print axioms intPrice_eq
#print axioms matrix_ok
#print axioms price_ok
end PrimeGap37.ExtJ
end

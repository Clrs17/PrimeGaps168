import Target168ExtJCascade
/-! §§13.5, 13.8, 14.8. The erased signed weights in J and K. Contract
each pair of the original slots by a single polynomial multiplication.
No pointwise readout premise, truncation of the erasure, or price change. -/
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

set_option maxRecDepth 2200
set_option maxHeartbeats 2600000

def eraseBase : ℕ := 2^216
def eraseMod : ℤ := (eraseBase:ℤ)^1422

def front (l : Slot) (j : ℕ) : ℤ := (RoughMass.word j:ℤ) * profileAt l j
def back (l : Slot) (j : ℕ) : ℤ := weightAt l (1421-j)

def mix (l t : Slot) (i : ℕ) :=
  ∑ j ∈ range (i+1), front l j * back t (i-j)
def mixCode (l t : Slot) := integerColumn eraseBase (front l) *
  integerColumn eraseBase (back t)
def erased (l : Slot) := (36 * mixCode 0 l +
  if l = 0 then nine (fun t => mixCode t t) else 0) % eraseMod

attribute [local irreducible] RoughWitness.profile RoughWitness.weight RoughMass.word
  ExtA.profileCode ExtA.weightCode

theorem mixed_coeff (l t : Slot) {i : ℕ} (hi : i < 1422) :
    (direct 1422 (front l) * direct 1422 (back t)).coeff i = mix l t i := by
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mix]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [direct_coeff _ (by omega : j ≤ 1422),direct_coeff _ (by omega : i-j ≤ 1422)]

theorem mixed_code (l t : Slot) :
    mixCode l t ≡ dataWord eraseBase 1422 (mix l t) [ZMOD eraseMod] := by
  have h (f : ℕ → ℤ) : integerColumn eraseBase f = dataWord eraseBase 1422 f := by
    rw [integerColumn, padded_eq _ _ (by decide : 1422 ≤ 2^11),dataWord]
  rw [mixCode,h,h]
  have hx := (direct_eval (n:=1422) (b:=eraseBase) (front l)).symm.mul
    (direct_eval (n:=1422) (b:=eraseBase) (back t)).symm
  rw [← Polynomial.eval_mul] at hx
  have hh := low_sum (n:=1422) (b:=eraseBase)
    (direct 1422 (front l) * direct 1422 (back t)) (mix l t)
    (fun i hi => mixed_coeff l t (i:=i) hi)
  exact hx.trans hh

theorem mixed_entry (l t : Slot) {i j : ℕ} (hi : i < 1422) (hj : j ≤ i) :
    front l j * back t (i-j) = (RoughMass.word j : ℤ) *
      (RoughWitness.profile l j * RoughWitness.weight t (1421-i+j)) := by
  unfold front back profileAt weightAt
  rw [show 1421-(i-j) = 1421-i+j by omega,←ExtA.read_profiles l (by omega : j ≤ 1421),
    ←ExtA.read_weights t (by omega : 1421-i+j ≤ 1421),mul_assoc]

theorem erased_entry (l : Slot) {i : ℕ} (hi : i < 1422) :
    36 * mix 0 l i + (if l = 0 then ∑ t, mix t t i else 0) = eraseWord l (1421-i) := by
  rw [eraseWord, show 1421-(1421-i) = i by omega]
  unfold mix
  split <;> rename_i hl
  · rw [sum_comm, mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [eraseLocal,ite_eq_left hl,eraseTail,mixed_entry 0 l hi hj',mul_add]
    congr 1
    · ring
    · rw [mul_sum]
      exact sum_congr rfl fun t _ => mixed_entry t t hi hj'
  · rw [add_zero,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [eraseLocal,ite_eq_right hl,add_zero,mixed_entry 0 l hi (Nat.le_of_lt_succ (mem_range.mp hj))]
    ring

theorem erased_word (l : Slot) :
    erased l ≡ dataWord eraseBase 1422 (fun i => eraseWord l (1421-i)) [ZMOD eraseMod] := by
  let code := fun l t => dataWord eraseBase 1422 (mix l t)
  have haux :
      (if l = 0 then nine (fun t => mixCode t t) else 0) ≡
      (if l = 0 then ∑ t, code t t else 0) [ZMOD eraseMod] := by
    split
    · rw [nine, ← Fin.sum_univ_def]
      exact Int.ModEq.sum fun t _ => mixed_code t t
    · rfl
  unfold erased
  refine (Int.mod_modEq _ _).trans ((((mixed_code 0 l).mul_left 36).add haux).trans ?_)
  refine (show ∀ {v w : ℤ}, v = w → v ≡ w [ZMOD eraseMod] from fun {v w} h => congrArg (fun z => z % eraseMod) h) ?_
  unfold code dataWord
  rw [mul_sum]
  split <;> rename_i hl
  · rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    dsimp only
    rw [←sum_mul,←mul_assoc,←add_mul,←erased_entry l (mem_range.mp hi),ite_eq_left hl]
  · rw [add_zero]
    refine sum_congr rfl fun i hi => ?_
    dsimp only
    rw [←mul_assoc,←erased_entry l (mem_range.mp hi),ite_eq_right hl,add_zero]

theorem erased_ok (r : ReceiptLine) (hr : r ≠ .I) (l : Slot) :
    puts (weightRadix r) (firstEra r l) (erased l) := by
  cases r with
  | I => exact (hr rfl).elim
  | J => exact erased_word l
  | K => exact erased_word l

#print axioms mixed_coeff
#print axioms mixed_code
#print axioms mixed_entry
#print axioms erased_entry
#print axioms erased_word
#print axioms erased_ok

end
end PrimeGap37.ExtJ

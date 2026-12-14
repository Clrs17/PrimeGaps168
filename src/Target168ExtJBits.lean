import Target168ExtJAxis0

/-! §14.8. Exact version of the same three-lane digit split. The arguments are
passed separately so each tag subtree is independent of both weight slots.
Binary shifts only replace division and multiplication by powers of two. -/
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

open Helmert.DigitSplit
set_option maxHeartbeats 1700000
set_option maxRecDepth 3000

def lowBits (k : ℕ) (v : ℤ) := v - ((v >>> k) <<< k)
theorem lowBits_eq (k : ℕ) (v : ℤ) : lowBits k v = v % (2:ℤ)^k := by
  rw [lowBits,Int.shiftLeft_eq,Int.shiftRight_eq_div_pow,Int.emod_def,mul_comm,Nat.cast_pow,Nat.cast_ofNat]

def bitTree (b c : ℕ) : ℕ → ℕ → ℤ → ℤ → ℤ → ℤ
  | 0, n, x, y, z =>
    if n = 0 then 0 else (x-half (2^b)) * (y-half (2^b)) * (z-half (2^c))
  | d+1, n, x, y, z =>
    let m := n/2
    let e := b*m
    let f := c*m
    bitTree b c d m (lowBits e x) (lowBits e y) (lowBits f z) +
      ((bitTree b c d (n-m) (x >>> e) (y >>> e) (z >>> f)) <<< f)

theorem bitTree_eq (b c d n k : ℕ) (z : Lane → ℤ) :
    bitTree b c d n (z .left) (z .right) (z .tags) =
    tree (three (2^b) (2^b) (2^c)) (2^c)
      (fun _ f => f .left * f .right * f .tags) d k n z := by
  induction d generalizing n k z with
  | zero => rfl
  | succ d ih =>
    rw [bitTree,tree]
    rw [← ih,← ih]
    simp only [three, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, Int.shiftLeft_eq,
      Int.shiftRight_eq_div_pow, lowBits_eq]
    rw [mul_comm (bitTree _ _ _ _ _ _ _)]

def bitCols (b c : ℕ) (x y z : ℤ) :=
  bitTree b c 11 1422 (prepare (2^b) 1422 x) (prepare (2^b) 1422 y)
    (prepare (2^c) 1422 z)

def cellBits (p : Row) := 1056 * base p

theorem cellBits_eq (p : Row) : 2^cellBits p = cellBase p := by
  rw [cellBits,pow_mul,cellBase,smallBase]

theorem bitCols_eq (p : Row) (b : ℕ) (x y z : ℤ) :
    bitCols b (cellBits p) x y z = columns p (2^b) x y z := by
  unfold columns rebuild
  rw [← cellBits_eq,← bitTree_eq]
  rfl

def bitAxes (p : Row) (c : ℤ) : PackedPairs := fun l t =>
  bitCols 43 (cellBits p) (profileColumn l) (profileColumn t) c

def bitPrice (p : Row) (b : ℕ) (w : Slot → ℤ) (v : ℤ) : PackedPairs := fun l t =>
  bitCols b (cellBits p) (w l) (w t) v

theorem bitAxes_ok (p : Row) (c : ℤ) : bitAxes p c = axesWith p c := by
  funext l t
  exact bitCols_eq p 43 _ _ _

theorem bitPrice_ok (p : Row) (r : ReceiptLine) (w : Slot → ℤ) (v : ℤ)
    (b : ℕ) (h : 2^b = weightRadix r) : bitPrice p b w v = pricedWith p r w v := by
  funext l t
  unfold bitPrice pricedWith
  rw [bitCols_eq,h]

#print axioms lowBits_eq
#print axioms bitTree_eq
#print axioms cellBits_eq
#print axioms bitCols_eq
#print axioms bitAxes_ok
#print axioms bitPrice_ok

end
end PrimeGap37.ExtJ

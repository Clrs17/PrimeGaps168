import Target168RoughPack

/-! target168_rough_integer.md §5. Balanced blocks for the finite
    coefficient words, and reduction after each square in a truncated
    power. No high coefficient is ever fed back into a lower one. -/
open Finset
namespace PrimeGap37.RoughPack
variable {b n : ℕ} {P : Polynomial ℤ} {z : ℤ}

def block (b : ℕ) (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, o => f o
  | d+1, o => block b f d o + (b:ℤ)^(2^d) * block b f d (o+2^d)

def padded (b n d : ℕ) (f : ℕ → ℤ) :=
  block b (fun i => if i < n then f i else 0) d 0

def sqmod (m z : ℤ) : ℕ → ℤ
  | 0 => z % m
  | d+1 => (sqmod m z d)^2 % m
def pow34 (m z : ℤ) := (sqmod m z 5 * sqmod m z 1) % m

theorem block_eq (b : ℕ) (f : ℕ → ℤ) (d o : ℕ) :
    block b f d o = ∑ i ∈ range (2^d), f (o+i) * (b:ℤ)^i := by
  induction d generalizing o with
  | zero => simp [block]
  | succ d ih =>
    rw [block,pow_succ,Nat.mul_two,sum_range_add,ih,ih,mul_sum]
    refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
    rw [Nat.add_assoc,pow_add,mul_left_comm]

theorem padded_eq (b : ℕ) (f : ℕ → ℤ) {d : ℕ} (hn : n ≤ 2^d) :
    padded b n d f = ∑ i ∈ range n, f i * (b:ℤ)^i := by
  rw [padded,block_eq]
  simp only [zero_add,ite_mul,zero_mul,←sum_filter]
  have he : (range (2^d)).filter (fun i => i < n) = range n := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [he]

theorem padded_eval (P : Polynomial ℤ) (b : ℕ) (f : ℕ → ℤ) {d : ℕ}
    (hn : n ≤ 2^d) (hf : ∀ i < n, f i = P.coeff i) :
    padded b n d f ≡ P.eval (b:ℤ) [ZMOD (b:ℤ)^n] := by
  rw [padded_eq _ _ hn]
  refine Int.ModEq.trans ?_ (prefix_eq P b n).symm
  have he : (∑ i ∈ range n, f i * (b:ℤ)^i) =
      ∑ i ∈ range n, P.coeff i * (b:ℤ)^i :=
    sum_congr rfl fun i hi => by rw [hf i (mem_range.mp hi)]
  rw [he]

theorem sqmod_correct (m z : ℤ) (d : ℕ) :
    sqmod m z d ≡ z^(2^d) [ZMOD m] := by
  induction d with
  | zero =>
    rw [sqmod,pow_zero,pow_one]
    exact Int.mod_modEq _ _
  | succ d ih =>
    rw [sqmod,pow_succ 2 d,pow_mul]
    exact (Int.mod_modEq _ _).trans (ih.pow 2)

theorem pow34_correct (m z : ℤ) :
    pow34 m z ≡ z^34 [ZMOD m] := by
  have h := (sqmod_correct m z 5).mul (sqmod_correct m z 1)
  rw [←pow_add] at h
  exact (Int.mod_modEq _ _).trans h

#print axioms block_eq
#print axioms padded_eq
#print axioms padded_eval
#print axioms sqmod_correct
#print axioms pow34_correct
end PrimeGap37.RoughPack

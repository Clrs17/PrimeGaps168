import Target168RoughDecimal

/-! Package A, block algebra for the frozen decimal tables.
    Source: research/dhl37/target168_rough_integer.md §8 (the original decimal
    string equals the concatenation of the 16 character cells, each cell being
    `a_i + 10^15 - 2^(q-1)`) and target168_rough_physical.md §3 (the profile
    table is slot major, the weight table is index major).
    Nothing here is specific to a table: it is the decomposition of
    `RoughCost.charsR` into consecutive blocks, used by the two read modules. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtA
open Helmert.SmallGram
open RoughCost (charsR rawCell group)

theorem shiftRight_add (z m n : ℕ) : z >>> (m + n) = (z >>> m) >>> n := by
  simp only [Nat.shiftRight_eq_div_pow, pow_add, Nat.div_div_eq_div_mul]

theorem rawCell_shift (q z a i : ℕ) :
    rawCell q z (a + i) = rawCell q (z >>> (q*a)) i := by
  simp only [rawCell]
  have h : q * (a + i) = q * a + q * i := by ring
  rw [h, shiftRight_add]

theorem charsR_add (q z a b : ℕ) :
    charsR q (a + b) z = charsR q a z ++ charsR q b (z >>> (q*a)) := by
  unfold charsR
  rw [List.range_add, List.flatMap_append, List.flatMap_map]
  congr 1
  refine congrArg (fun f => (List.range b).flatMap f) ?_
  funext i
  exact congrArg group (rawCell_shift q z a i)

theorem charsR_split (q z n m : ℕ) :
    charsR q (m*n) z = (List.range m).flatMap (fun k => charsR q n (z >>> (q*n*k))) := by
  induction m with
  | zero =>
    simp [charsR]
  | succ m ih =>
    rw [Nat.succ_mul, charsR_add, ih, List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1
    have h : q * n * m = q * (m * n) := by ring
    rw [h]

theorem flatMap_range_add (f : ℕ → List Char) (a b : ℕ) :
    (List.range (a+b)).flatMap f =
      (List.range a).flatMap f ++ (List.range b).flatMap (fun k => f (a + k)) := by
  rw [List.range_add, List.flatMap_append, List.flatMap_map]

#check @Slot
#check @List.flatMap_congr
#check @List.map_congr_left

#print axioms shiftRight_add
#print axioms rawCell_shift
#print axioms charsR_add
#print axioms charsR_split
#print axioms flatMap_range_add
end PrimeGap37.ExtA
end

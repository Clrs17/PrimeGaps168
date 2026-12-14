import Target168RoughRates

/-! target168_rough_integer.md §2. Kernel-readable coefficients of
    (z + ... + z^40)^36. The radix is larger than the number of throws. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughCost
open Helmert.SmallTail
open Helmert.SmallGram
open RoughMass (upper delta delta_pos mass_le upper_le_one)
open RoughDice (uniform finiteBase)
variable {k j : ℕ}

open RoughDice (Face Throws total offered)
open RoughPrice (physical)

def radix : ℕ := 2^192
def roll := ∑ a : Face, radix^(a.val+1)
def count (s : ℕ) := ((univ : Finset (Throws 36)).filter (fun d => total d = s)).card
def digit (s : ℕ) := (roll^36 / radix^s) % radix
def paired (i : ℕ) := digit (2*i+1) + digit (2*i+2)

theorem radix_pos : 0 < radix := by decide
theorem count_lt (s : ℕ) : count s < radix := by
  refine (card_filter_le _ _).trans_lt ?_
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  decide

set_option maxRecDepth 8000 in
theorem count_zero : count 0 = 0 := by
  rw [count,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro d hd
  rw [mem_filter] at hd
  have ht := hd.2
  have h : 0 < total d := by
    rw [total,Fin.sum_univ_succ]
    exact Nat.add_pos_left (Nat.succ_pos _) _
  exact h.ne' ht

theorem grouped {S : Type} [Semiring S] (f : ℕ → S) :
    (∑ d : Throws 36, f (total d)) =
      ∑ s ∈ range 1441, (count s:S) * f s := by
  have hs (s : ℕ) :
      (count s:S) * f s = ∑ d : Throws 36, if total d = s then f s else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,count]
  simp_rw [hs]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  have hm : total d ∈ range 1441 := mem_range.mpr (Nat.lt_succ_of_le (RoughDice.total_le d))
  rw [sum_ite_eq,ite_eq_left hm]

theorem polynomial (n : ℕ) : (∑ d : Throws n, radix ^ total d) = roll^n := by
  induction n with
  | zero =>
    rw [pow_zero,Fintype.sum_unique]
    simp [total]
  | succ n ih =>
    have h := (Fin.consEquiv (fun _ : Fin (n+1) => Face)).sum_comp
      (fun d => radix ^ total d)
    rw [Fintype.sum_prod_type] at h
    rw [←h,pow_succ',←ih,roll,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    change radix^total (Fin.cons a d) = _
    rw [RoughDice.total_cons,pow_add]

theorem expansion : roll^36 = ∑ s ∈ range 1441, count s * radix^s := by
  rw [←polynomial,grouped (fun i => radix^i)]
  simp only [Nat.cast_id]

theorem read_digit (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i < radix) {s : ℕ} (hs : s < n) :
    ((∑ i ∈ range n, f i * radix^i) / radix^s) % radix = f s := by
  induction n generalizing f s with
  | zero => omega
  | succ n ih =>
    have he : (∑ i ∈ range (n+1), f i * radix^i) =
        f 0 + radix * ∑ i ∈ range n, f (i+1) * radix^i := by
      rw [sum_range_succ',pow_zero,mul_one,add_comm,mul_sum]
      refine congrArg (f 0 + ·) (sum_congr rfl fun i _ => ?_)
      rw [pow_succ',mul_left_comm]
    rw [he]
    cases s with
    | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf 0)]
    | succ s =>
      rw [pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ radix_pos,
        Nat.div_eq_of_lt (hf 0),zero_add]
      exact ih (fun i => f (i+1)) (fun i => hf (i+1)) (Nat.lt_of_succ_lt_succ hs)

theorem verified_digit {s : ℕ} (hs : s < 1441) : digit s = count s := by
  rw [digit,expansion]
  exact read_digit _ _ count_lt hs

#print axioms radix_pos
#print axioms count_lt
#print axioms count_zero
#print axioms grouped
#print axioms polynomial
#print axioms expansion
#print axioms read_digit
#print axioms verified_digit
end PrimeGap37.RoughCost
end

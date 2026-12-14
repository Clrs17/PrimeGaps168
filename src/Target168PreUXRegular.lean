import Target168PreUXTail

/-! Literal largest-prime intervals in the frozen residual factor.
The two disjoint branches are separated before an auxiliary mask is chosen. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open PreU (primeInterval HasWindows)
variable {x R b c n : ℕ} {Z N : ℝ} {i : ℕ × Bool}

def strips (x R b c : ℕ) (Z : ℝ) :=
  ((Icc 1 (2*x)) ×ˢ (univ : Finset Bool)).filter fun i => (strip x R b c Z i).Nonempty

def lo (s : Finset ℕ) := if h : s.Nonempty then s.min' h else 0
def hi (s : Finset ℕ) := if h : s.Nonempty then s.max' h else 0

theorem ends (h : i ∈ strips x R b c Z) :
    lo (strip x R b c Z i) ∈ strip x R b c Z i ∧
    hi (strip x R b c Z i) ∈ strip x R b c Z i ∧
    Icc (lo (strip x R b c Z i)) (hi (strip x R b c Z i)) = strip x R b c Z i := by
  have hn := (mem_filter.mp h).2
  rw [lo,hi,dite_eq_left hn,dite_eq_left hn]
  have hl := min'_mem _ hn
  have hu := max'_mem _ hn
  refine ⟨hl,hu,Subset.antisymm (fun p hp => strip_between hl hu (mem_Icc.mp hp).1
    (mem_Icc.mp hp).2) (fun p hp => mem_Icc.mpr ⟨min'_le _ _ hp,le_max' _ _ hp⟩)⟩

theorem regular_value (x R b c n : ℕ) (Z : ℝ) :
    regular x R b c Z n =
      if n ∈ slab R x c ∧ permit Z R b n ∧ large x n then 1 else 0 := by
  rw [regular,Finsupp.filter_apply,residue,side_val,axis,frozenAfter]
  unfold permit
  split_ifs <;> simp_all

theorem regular_sum (x R b c : ℕ) (Z : ℝ) :
    regular x R b c Z =
      ∑ i ∈ strips x R b c Z, primeInterval i.1
        (lo (strip x R b c Z i)) (hi (strip x R b c Z i)) 1 := by
  have hr :
      (∑ i ∈ strips x R b c Z, primeInterval i.1
        (lo (strip x R b c Z i)) (hi (strip x R b c Z i)) 1) =
      ∑ i ∈ strips x R b c Z, ∑ p ∈ strip x R b c Z i,
        Finsupp.single (i.1*p) (if p.Prime then (1:ℂ) else 0) := by
    refine sum_congr rfl fun i hi' => ?_
    rw [primeInterval,(ends hi').2.2]
  rw [hr]
  ext n
  simp only [regular_value,Finsupp.finsetSum_apply,Finsupp.single_apply]
  split
  next h =>
    obtain ⟨i,hi',p,hp,hp',he⟩ := strip_exists h.1 h.2.1 h.2.2
    have hi0 : i ∈ strips x R b c Z :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hi',mem_univ _⟩,p,hp⟩
    rw [sum_eq_single_of_mem i hi0]
    · rw [sum_eq_single_of_mem p hp]
      · simp [he,hp']
      intro q hq hq'
      split
      next hu =>
        split
        next hq1 => exact (hq' (strip_unique hq hq1 hp hp' (hu.trans he.symm)).2).elim
        rfl
      rfl
    intro j _ hj
    refine sum_eq_zero fun q hq => ?_
    split
    next hu =>
      split
      next hq1 => exact (hj (strip_unique hq hq1 hp hp' (hu.trans he.symm)).1).elim
      rfl
    rfl
  next h =>
    symm
    refine sum_eq_zero fun j _ => sum_eq_zero fun q hq => ?_
    split
    next hu =>
      split
      next hq1 =>
        have hh := strip_good hq hq1
        exact (h (hu ▸ And.intro hh.1 (And.intro hh.2.1 hh.2.2.1))).elim
      rfl
    rfl

theorem strip_fee (hx : 1 ≤ Real.log x) :
    ∑ i ∈ strips x R b c Z, ‖(1:ℂ)‖ / (i.1:ℝ) ≤ 6 * (Real.log x)^(1:ℝ) := by
  have h : ∑ d ∈ Icc 1 (2*x), (1:ℝ) / d ≤ 1 + Real.log (2*(x:ℝ)) := by
    simpa using sum_card_divisors_pow_div_le_log_pow 0 (2*x)
  have hx0 : (x:ℝ) ≠ 0 := by intro hh; rw [hh,Real.log_zero] at hx; linarith
  rw [Real.log_mul (by norm_num) hx0] at h
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (show strips x R b c Z ⊆ (Icc 1 (2*x)) ×ˢ (univ : Finset Bool) from
      filter_subset _ _) (fun _ _ _ => by positivity)) ?_
  rw [sum_product,Real.rpow_one]
  simp only [norm_one,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,
    ←mul_sum]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem regular_windows (hx : 1 ≤ Real.log x) (h : ∀ n ∈ slab R x c, (n:ℝ) ≤ 4*N) :
    HasWindows (ℕ × Bool) x N 4 1 6 (regular x R b c Z) := by
  let L (i : ℕ × Bool) := lo (strip x R b c Z i)
  let U (i : ℕ × Bool) := hi (strip x R b c Z i)
  have hd (i : ℕ × Bool) (hi' : i ∈ strips x R b c Z) : 0 < i.1 :=
    (mem_Icc.mp (mem_product.mp (mem_filter.mp hi').1).1).1
  refine ⟨strips x R b c Z,Prod.fst,fun _ => 1,L,U,U,hd,?_,?_,fun _ _ => le_rfl,
    strip_fee hx,regular_sum x R b c Z⟩
  · intro i hi'
    exact (mem_filter.mp (ends hi').2.1).2.1.le
  intro i hi'
  rw [le_div_iff₀ (by exact_mod_cast hd i hi' : (0:ℝ) < i.1),mul_comm]
  simpa only [Nat.cast_mul] using h _ (mem_filter.mp (ends hi').2.1).2.2.2.1

#print axioms regular_sum
#print axioms strip_fee
#print axioms regular_windows
end PrimeGap37.PreUX

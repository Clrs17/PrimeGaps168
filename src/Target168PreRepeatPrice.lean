import Target168PreRepeatCount
import Target168PrePowerSave
/-! Actual modulus image with the seventh divisor power. No cost
per separated box is charged for the repeated-prime terms. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 1600000

theorem all_counts (x : ℕ) (Q : Finset ℕ) (hx : 1 ≤ (x:ℝ))
    (hq : ∀ q ∈ Q, 0 < q ∧ (q:ℝ) ≤ (x:ℝ)^(0.539:ℝ)) :
    (∑ q ∈ Q, weight q * hitPrice x q) ≤
      13*(x:ℝ)^(0.939:ℝ)*logCap x^(2^8+1:ℕ) := by
  have hp := zero_lt_one.trans_le hx
  have hl : 1 ≤ logCap x := le_add_of_nonneg_right (Real.log_nonneg hx)
  have hl0 := zero_lt_one.trans_le hl
  have hh : Q ⊆ Icc 1 x := by
    intro q h
    refine mem_Icc.mpr ⟨(hq q h).1,Nat.cast_le (α:=ℝ) |>.mp ?_⟩
    exact (hq q h).2.trans ((Real.rpow_le_rpow_of_exponent_le hx
      (by norm_num : (0.539:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have h : ∀ q, weight q * hitPrice x q =
      9*(x:ℝ)^(0.911:ℝ)*logCap x*(tau q^8/q) + 4*(x:ℝ)^(0.4:ℝ)*tau q^8 := by
    intro q
    unfold weight hitPrice tau
    ring
  simp only [h,sum_add_distrib,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (weighted_tau x Q hh 8)
    (by positivity : 0 ≤ 9*(x:ℝ)^(0.911:ℝ)*logCap x))
    (mul_le_mul_of_nonneg_left (short_weight x Q hx hq 8)
      (by positivity : 0 ≤ 4*(x:ℝ)^(0.4:ℝ)))).trans ?_
  have h1 := Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (0.911:ℝ) ≤ 0.939)
  have h2 : (x:ℝ)^(0.4:ℝ)*(x:ℝ)^(0.539:ℝ) = (x:ℝ)^(0.939:ℝ) := by
    rw [← Real.rpow_add hp]; norm_num
  have h3 := mul_le_mul_of_nonneg_right h1
    (show 0 ≤ logCap x*logCap x^(2^8:ℕ) by positivity)
  have h4 := le_mul_of_one_le_left
    (show 0 ≤ (x:ℝ)^(0.939:ℝ)*logCap x^(2^8:ℕ) by positivity) hl
  rw [pow_succ]
  linear_combination 9*h3 + 4*h4 + 4*logCap x^(2^8:ℕ)*h2

theorem weight_both {x q a : ℕ} (hx : 1 ≤ (x:ℝ)) (hq : Squarefree q)
    (ha : a.Coprime q) (S : Finset ℕ) (hu : S ⊆ Icc 1 (3*x))
    (f : ℕ → ℝ) (hs : ∀ n ∈ S, f n ≠ 0 → hasSquare x n)
    {D : ℝ} (hd : 0 ≤ D) (hf : ∀ n ∈ S, |f n| ≤ D) :
    absoluteError S f q a ≤ 2*D*hitPrice x q := by
  let R := S.filter (fun n => f n ≠ 0)
  have h (b : ℕ) (hb : b.Coprime q) : residueSum S (fun n => |f n|) q b ≤ D*hitPrice x q := by
    have h1 := repeat_count hx hq hb R ((filter_subset _ _).trans hu)
      (fun n h => hs n (mem_filter.mp h).1 (mem_filter.mp h).2)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hd)
    unfold residueSum
    rw [mul_sum,← sum_subset (show R.filter (fun n => Nat.ModEq q n b) ⊆
      S.filter (fun n => Nat.ModEq q n b) from filter_subset_filter _ (filter_subset _ _))
      (f:=fun n => |f n|) ?_]
    · refine sum_le_sum fun n hn => ?_
      rw [mul_one]
      exact hf n (mem_filter.mp (mem_filter.mp hn).1).1
    · intro n hn h'
      obtain ⟨hn,he⟩ := mem_filter.mp hn
      have h0 : f n = 0 := by
        by_contra h0
        exact h' (mem_filter.mpr ⟨mem_filter.mpr ⟨hn,h0⟩,he⟩)
      rw [h0,abs_zero]
  exact (add_le_add (h a ha) (unit_bound (Nat.pos_of_ne_zero hq.ne_zero) S _ h)).trans_eq
    (by ring)
#print axioms all_counts
#print axioms weight_both

end PrimeGap37.PreX
end


import Target168PreHitSegment
/-! last_solution §1. Keep the whole non-crossed anchor in one
factor. For the SW test only, pull its selected divisor into the
cofactor of the interval. The old and new slab constraints are both
retained on the unmarked quotient. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreHit
open PreUX PreThree ExtU
open PeriodFront.Outer (shortSW)
variable {x R A j b d k t q r a : ℕ} {V : Finset ℕ} {h l J : ℝ}
set_option maxHeartbeats 2000000

variable {N : ℝ}

theorem unit_window (L U : ℕ) (hL : 1 ≤ L) (hq : 0 < q) (hr : 0 < r) (ha : a.Coprime q) :
    ‖fullDiscrepancy ((∑ n ∈ Icc L U, Finsupp.single n (1:ℂ)).filter
      (fun n => Nat.Coprime n r)) q a‖ ≤ 12 * (r.divisors.card:ℝ) := by
  have hb : ∀ u ∈ Set.Icc (0:ℝ) 2,
      ‖(fun _ : ℝ => (1:ℂ)) u‖ ≤ (1:ℝ) ∧ ‖deriv (fun _ : ℝ => (1:ℂ)) u‖ ≤ (1:ℝ) :=
    fun _ _ => by simp
  have h := squarefree_or_integer_interval_discrepancy_le 2 ((U:ℝ)+1) 1 (by norm_num)
    (by positivity) zero_le_one L U (by linarith [Nat.cast_nonneg (α:=ℝ) U])
    (fun _ => 1) contDiff_const hb false q r a hq hr ha
  norm_num [max_eq_right hL] at h ⊢
  exact h

theorem segment_bound (g : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hg : |g (d/k)| ≤ C) (hc : Set.OrdConnected (V : Set ℕ))
    (hd : d ∈ Icc 1 (2*x)) (hq : 0 < q) (hr : 0 < r) (ha : a.Coprime q) :
    ‖fullDiscrepancy ((segment x R b V d k g).filter
      (fun n => Nat.Coprime n r)) q a‖ ≤ C * (12*((q*r).divisors.card:ℝ)) := by
  let _ : NeZero q := ⟨hq.ne'⟩
  by_cases h : (portion (rest x V k) x R b d).Nonempty
  · obtain ⟨hl,_,he⟩ := portion_ends (connected_rest hc)
      (show d ∈ portions (rest x V k) x R b from mem_filter.mpr ⟨hd,h⟩)
    have hp := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hl).1).1).1
    unfold segment
    rw [transport ha r d _ _ (fun _ => 1)]
    split
    next hu =>
      have h₁ := unit_window _ (hi (portion (rest x V k) x R b d)) hp hq hr (inverse_unit ha (Nat.coprime_mul_iff_right.mp hu).1)
      rw [he] at h₁
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
      refine mul_le_mul ?_ (h₁.trans ?_) (norm_nonneg _) hC
      · have hm : |mob k| ≤ 1 := by
          unfold mob
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=k))
        exact (mul_le_of_le_one_right (abs_nonneg _) hm).trans hg
      exact mul_le_mul_of_nonneg_left (tau_mono (Nat.mul_pos hq hr) (dvd_mul_left r q)) (by positivity)
    rw [norm_zero]
    positivity
  rw [segment,filter_finset_sum,fullDiscrepancy_finset_sum,not_nonempty_iff_eq_empty.mp h,
    sum_empty,norm_zero]
  positivity

#print axioms unit_window
#print axioms segment_bound
end PrimeGap37.PreHit
end

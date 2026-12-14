import Target168PreSpan
/-! Backfill audit §4.5 (25), first enumeration. All p up to x^.3
are counted before the weighted summation over the true moduli. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 1600000

theorem small_count {x q a : ℕ} (hx : 1 ≤ (x:ℝ)) (hq : 0 < q) (ha : a.Coprime q)
    (S : Finset ℕ) (hu : ∀ n ∈ S, (n:ℝ) ≤ 3*x)
    (hs : ∀ n ∈ S, ∃ p : ℕ, (x:ℝ)^(0.089:ℝ) < p ∧ (p:ℝ) ≤ (x:ℝ)^(0.3:ℝ) ∧ p*p ∣ n) :
    residueSum S (fun _ => (1:ℝ)) q a ≤
      3*(x:ℝ)^(0.911:ℝ)*logCap x/q + (x:ℝ)^(0.3:ℝ) := by
  have hx0 := zero_lt_one.trans_le hx
  let D := (Icc 1 ⌊(x:ℝ)^(0.3:ℝ)⌋₊).filter fun p : ℕ => (x:ℝ)^(0.089:ℝ) < p
  have hD : D ⊆ Icc 1 x := (filter_subset _ _).trans (Icc_subset_Icc_right (Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (0.3:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))))
  have hcard : (D.card:ℝ) ≤ (x:ℝ)^(0.3:ℝ) := by
    refine (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans ?_
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  have h1 (n : ℕ) (h : n ∈ S) : (1:ℝ) ≤ ∑ p ∈ D, mark (p*p) n := by
    obtain ⟨p,hl,hh,hd⟩ := hs n h
    have hp : p ∈ D := mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.cast_pos (α:=ℝ) |>.mp
      ((Real.rpow_pos_of_pos hx0 _).trans hl),Nat.le_floor hh⟩,hl⟩
    simpa only [mark,hd,ite_true] using single_le_sum
      (f:=fun p => mark (p*p) n) (fun p _ => by unfold mark; split <;> norm_num) hp
  have hh : (∑ p ∈ D, 1/(p:ℝ)) ≤ logCap x := by
    refine (sum_le_sum_of_subset_of_nonneg hD (fun _ _ _ => by positivity)).trans ?_
    simpa [logCap] using PrimeGap186.sum_card_divisors_pow_div_le_log_pow 0 x
  rw [residueSum]
  refine (sum_le_sum (fun n hn => h1 n (mem_filter.mp hn).1)).trans ?_
  rw [sum_comm]
  refine le_trans (b:=∑ p ∈ D, ((3*(x:ℝ)^(0.911:ℝ)/q)*(1/p)+1)) ?_ ?_
  · refine sum_le_sum fun p h => ?_
    have hp : 0 < p := (mem_Icc.mp (hD h)).1
    have h2 := (mem_filter.mp h).2
    refine (true_mark hq (Nat.mul_pos hp hp) ha S (by positivity) hu).trans ?_
    rw [Nat.cast_mul]
    apply add_le_add_left
    have h3 : (x:ℝ) ≤ (x:ℝ)^(0.911:ℝ)*p := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2.le
        (by positivity : (0:ℝ) ≤ (x:ℝ)^(0.911:ℝ)))
      rw [← Real.rpow_add hx0]; norm_num
    field_simp
    linarith
  · rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
    refine add_le_add ?_ hcard
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)
#print axioms small_count

end PrimeGap37.PreX
end

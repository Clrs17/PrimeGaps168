import Target168PrePairPrice
/-! Last solution §5, original n window. Translate by the minimum
in the actual residue class, so no coprimality is needed for the bound. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 1600000

theorem span_count (T : Finset ℕ) {q b : ℕ} (hq : 0 < q)
    {Y : ℝ} (hy : 0 ≤ Y)
    (ht : ∀ n ∈ T, ∀ m ∈ T, (n:ℝ)-m ≤ Y)
    (hr : ∀ n ∈ T, Nat.ModEq q n b) : (T.card:ℝ) ≤ Y/q+1 := by
  by_cases hn : T.Nonempty
  · let m := T.min' hn
    have hm : m ∈ T := min'_mem T hn
    have hc : T.card ≤ (range (⌊Y/q⌋₊ + 1)).card := by
      apply card_le_card_of_injOn (fun n => (n-m)/q)
      · intro n hh
        have hm' : m ≤ n := min'_le T n hh
        have h : ((n-m:ℕ):ℝ) ≤ Y := by rw [Nat.cast_sub hm']; exact ht n hh m hm
        simpa using mark_range hq (d:=1) (by decide) h
      · intro n hn' k hk he
        have h1 : m ≤ n := min'_le T n hn'
        have h2 : m ≤ k := min'_le T k hk
        have hd (j : ℕ) (hj : j ∈ T) : q ∣ j-m :=
          (Nat.modEq_iff_dvd' (show m ≤ j from min'_le T j hj)).mp
            ((hr m hm).trans (hr j hj).symm)
        have hh := congrArg (q*·) he
        rw [Nat.mul_div_cancel' (hd n hn'),Nat.mul_div_cancel' (hd k hk)] at hh
        omega
    rw [card_range] at hc
    refine (Nat.cast_le.mpr hc).trans ?_
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    positivity

theorem span_joint (T Q : Finset ℕ) (a x : ℕ) {Y : ℝ} (hy : 0 ≤ Y)
    (hq : Q ⊆ Icc 1 x) (hcap : ∀ q ∈ Q, (q:ℝ) ≤ Y)
    (ht : ∀ n ∈ T, ∀ m ∈ T, (n:ℝ)-m ≤ Y) :
    (∑ p ∈ Q ×ˢ T, joint a p) ≤ 4*Y*logCap x^(2^7:ℕ) := by
  have h1 : (∑ q ∈ Q, weight q/q) ≤ logCap x^(2^7:ℕ) :=
    (sum_le_sum_of_subset_of_nonneg hq (fun q _ _ => by unfold weight; positivity)).trans
      (PrimeGap186.sum_card_divisors_pow_div_le_log_pow 7 x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4*Y))
  rw [sum_product,mul_sum]
  refine sum_le_sum fun q h => ?_
  have hp : 0 < q := (mem_Icc.mp (hq h)).1
  have h2 (b : ℕ) : residueSum T (fun _ => (1:ℝ)) q b ≤ 2*Y/q := by
    rw [residueSum,sum_const,nsmul_eq_mul,mul_one]
    refine (span_count _ (b:=b) hp hy (fun n hn m hm =>
      ht n (mem_filter.mp hn).1 m (mem_filter.mp hm).1) (fun _ hh => (mem_filter.mp hh).2)).trans ?_
    rw [div_add_one (a:=Y) (by positivity : (q:ℝ) ≠ 0)]
    exact div_le_div_of_nonneg_right (by linarith [hcap q h]) (by positivity)
  have h3 := unit_of_all hp T (fun _ => (1:ℝ)) (fun _ => zero_le_one) h2
  have h4 := joint_one a q T (fun _ => (1:ℝ))
  simp only [mul_one] at h4
  rw [h4]
  refine (mul_le_mul_of_nonneg_left (add_le_add (h2 a) h3)
    (by unfold weight; positivity : 0 ≤ weight q)).trans_eq ?_
  ring

#print axioms span_count
#print axioms span_joint

end PrimeGap37.PreX
end

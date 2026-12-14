import Mathlib

/-! Partial summation for the z sum in target168_switch_divisor.md §7
and the cumulative directed bounds in target168_switch_account.md §4. -/
open Finset
noncomputable section
namespace PrimeGap37.SwitchAbel

theorem prefix_abel (n : ℕ) (w u v : ℕ → ℝ)
    (hp : ∀ i < n, 0 ≤ w i) (hm : ∀ i, i+1 < n → w (i+1) ≤ w i)
    (hc : ∀ k ≤ n, (∑ i ∈ range k, u i) ≤ ∑ i ∈ range k, v i) :
    (∑ i ∈ range n, w i * u i) ≤ ∑ i ∈ range n, w i * v i := by
  by_cases hn : n = 0
  · simp [hn]
  have hu := sum_range_by_parts w u n
  have hv := sum_range_by_parts w v n
  simp only [smul_eq_mul] at hu hv
  rw [hu,hv]
  refine sub_le_sub (mul_le_mul_of_nonneg_left (hc n le_rfl) (hp _ (by omega))) ?_
  refine sum_le_sum fun i hi => ?_
  have hi' : i+1 < n := by have := mem_range.mp hi; omega
  exact mul_le_mul_of_nonpos_left (hc (i+1) hi'.le) (sub_nonpos.mpr (hm i hi'))

theorem suffix_abel (n : ℕ) (w u v : ℕ → ℝ)
    (hp : ∀ i < n, 0 ≤ w i) (hm : ∀ i, i+1 < n → w i ≤ w (i+1))
    (hc : ∀ k ≤ n, (∑ i ∈ Ico k n, u i) ≤ ∑ i ∈ Ico k n, v i) :
    (∑ i ∈ range n, w i * u i) ≤ ∑ i ∈ range n, w i * v i := by
  cases n with
  | zero => simp
  | succ n =>
    rw [←sum_range_reflect (fun i => w i * u i),←sum_range_reflect (fun i => w i * v i)]
    simp only [Nat.succ_sub_one]
    refine prefix_abel (n+1) (fun i => w (n-i)) (fun i => u (n-i)) (fun i => v (n-i))
      (fun i _ => hp _ (by omega)) ?_ ?_
    · intro i hi
      have hh := hm (n-(i+1)) (by omega)
      rwa [show n-(i+1)+1 = n-i by omega] at hh
    · intro k hk
      rw [← Nat.Ico_zero_eq_range,sum_Ico_reflect u 0 hk,sum_Ico_reflect v 0 hk]
      simpa only [tsub_zero] using hc (n+1-k) (by omega)

theorem gcd_prefix (M k : ℕ) (hp : 0 < M) :
    (∑ i ∈ range k, Real.sqrt (M.gcd (i+1))) ≤
      ∑ _i ∈ range k, (M.divisors.card:ℝ) := by
  let f (i b : ℕ) : ℝ := if b ∣ i+1 then b else 0
  have hs (i : ℕ) : Real.sqrt (M.gcd (i+1)) ≤ ∑ b ∈ M.divisors, f i b := by
    let d := M.gcd (i+1)
    have hd : d ∈ M.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hp.ne'⟩
    have h1 : (1:ℝ) ≤ d := by exact_mod_cast Nat.gcd_pos_of_pos_left (i+1) hp
    have h2 : Real.sqrt d ≤ (d:ℝ) :=
      (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith⟩
    refine h2.trans ?_
    have e : (d:ℝ) = f i d := (ite_eq_left (Nat.gcd_dvd_right M (i+1))).symm
    rw [e]
    exact single_le_sum (f:=f i) (fun b _ => by unfold f; split <;> positivity) hd
  refine (sum_le_sum (fun i _ => hs i)).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ _b ∈ M.divisors, (k:ℝ) := by
      refine sum_le_sum fun b _ => ?_
      let W (i : ℕ) : ℝ := if i ≠ 0 ∧ b ∣ i then b else 0
      have he : ∑ i ∈ range k, f i b = ∑ i ∈ range k.succ, W i := by
        rw [sum_range_succ']
        simp [f,W]
      rw [he]
      unfold W
      rw [←sum_filter,sum_const,Nat.card_multiples',nsmul_eq_mul]
      exact_mod_cast Nat.div_mul_le_self k b
    _ = _ := by simp [mul_comm]

theorem weighted_gcd (M Z : ℕ) (hp : 0 < M) (c : ℝ) (hc : 0 ≤ c) :
    (∑ i ∈ range Z, (1+c/↑(i+1)) * Real.sqrt (M.gcd (i+1))) ≤
      (M.divisors.card:ℝ) * (Z+c*(1+Real.log Z)) := by
  let w (i : ℕ) : ℝ := 1+c/↑(i+1)
  have hw (i : ℕ) : 0 ≤ w i := by unfold w; positivity
  have ht (i : ℕ) : w (i+1) ≤ w i := by
    unfold w
    refine add_le_add le_rfl (div_le_div_of_nonneg_left hc (by positivity) ?_)
    exact_mod_cast (Nat.le_succ (i+1))
  refine (prefix_abel Z w (fun i => Real.sqrt (M.gcd (i+1)))
    (fun _ => (M.divisors.card:ℝ)) (fun i _ => hw i) (fun i _ => ht i)
    (fun k _ => gcd_prefix M k hp)).trans ?_
  rw [← sum_mul,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold w
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,div_eq_mul_inv,← mul_sum]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hc)
  simpa only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log Z

#print axioms prefix_abel
#print axioms suffix_abel
#print axioms gcd_prefix
#print axioms weighted_gcd
end PrimeGap37.SwitchAbel

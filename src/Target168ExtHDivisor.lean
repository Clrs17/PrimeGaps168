import Mathlib
/-! Copied from the project vendor of PrimeGaps186. Source and inclusive line ranges below.
Kept inside ExtH to permit importing the existing prefix without a module collision. -/
open Finset
noncomputable section
namespace PrimeGap37.ExtH.Vendor
/- external/prime-gaps-lean/vendor/primegaps186/PrimeGaps186.lean L5004-L5013 -/
theorem div_totient_le_card_divisors (q : ℕ) :
    (q : ℝ) / (q.totient : ℝ) ≤ ((Nat.divisors q).card : ℝ) := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp
  have hφ := Nat.totient_pos.mpr hq
  apply (div_le_iff₀ (Nat.cast_pos.mpr hφ)).mpr
  have h := Finset.sum_le_sum fun d (hd : d ∈ q.divisors) ↦
    Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
  rw [Nat.sum_totient, Finset.sum_const, nsmul_eq_mul] at h
  exact_mod_cast h

/- external/prime-gaps-lean/vendor/primegaps186/PrimeGaps186.lean L36451-L36494 -/
theorem exists_primeFactors_power_bound {a ε : ℝ}
    (ha : 1 ≤ a) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 →
      a ^ n.primeFactors.card ≤ C * (n : ℝ) ^ ε := by
  classical
  obtain ⟨B, hB⟩ := exists_nat_gt (a ^ ε⁻¹)
  have ha0 : 0 ≤ a := le_trans zero_le_one ha
  have hlarge : ∀ p : ℕ, B ≤ p → a ≤ (p : ℝ) ^ ε := by
    intro p hp
    apply (Real.rpow_inv_le_iff_of_pos ha0 (Nat.cast_nonneg p) hε).mp
    exact hB.le.trans (by exact_mod_cast hp)
  refine ⟨a ^ B, pow_pos (lt_of_lt_of_le zero_lt_one ha) _, ?_⟩
  intro n hn
  let small := n.primeFactors.filter (fun p => p < B)
  let large := n.primeFactors.filter (fun p => ¬p < B)
  have hsmall : small.card ≤ B := by
    calc
      small.card ≤ (Finset.range B).card := by
        apply Finset.card_le_card
        intro p hp
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      _ = B := Finset.card_range B
  have hcard : small.card + large.card = n.primeFactors.card :=
    Finset.card_filter_add_card_filter_not (s := n.primeFactors) (fun p => p < B)
  have hlargeBound : a ^ large.card ≤ (∏ p ∈ large, (p : ℝ)) ^ ε := by
    rw [← Real.finsetProd_rpow large (fun p : ℕ => (p : ℝ))
      (fun p _ => Nat.cast_nonneg p) ε, ← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => ha0)
    intro p hp
    exact hlarge p (Nat.le_of_not_gt (Finset.mem_filter.mp hp).2)
  have hproduct : (∏ p ∈ large, (p : ℝ)) ≤ (n : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      ((Finset.prod_dvd_prod_of_subset large n.primeFactors (fun p : ℕ => p)
        (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n))
  calc
    a ^ n.primeFactors.card = a ^ small.card * a ^ large.card := by
      rw [← hcard, pow_add]
    _ ≤ a ^ B * (n : ℝ) ^ ε := by
      apply mul_le_mul (pow_le_pow_right₀ ha hsmall)
        (hlargeBound.trans (Real.rpow_le_rpow
          (Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)) hproduct hε.le))
      · exact pow_nonneg ha0 _
      · exact pow_nonneg ha0 _

/- external/prime-gaps-lean/vendor/primegaps186/PrimeGaps186.lean L72874-L72879 -/
theorem natCast_add_one_le_geometric {b : ℝ} (hb : 1 < b) (k : ℕ) :
    (k : ℝ) + 1 ≤ (1 + (b - 1)⁻¹) * b ^ k := by
  calc
    (k : ℝ) + 1 ≤ b ^ k / (b - 1) + b ^ k :=
      add_le_add (Nat.cast_le_pow_div_sub hb k) (one_le_pow₀ hb.le)
    _ = _ := by ring

/- external/prime-gaps-lean/vendor/primegaps186/PrimeGaps186.lean L72881-L72934 -/
theorem exists_card_divisors_bound {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 →
      (n.divisors.card : ℝ) ≤ C * Real.rpow (n : ℝ) epsilon := by
  classical
  let eta : ℝ := epsilon / 2
  have heta : 0 < eta := by dsimp [eta]; positivity
  let b : ℝ := Real.rpow 2 eta
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) heta
  let c : ℝ := 1 + (b - 1)⁻¹
  have hc : 1 ≤ c := by
    dsimp [c]
    exact le_add_of_nonneg_right (inv_nonneg.mpr (sub_nonneg.mpr hb.le))
  obtain ⟨C, hC, hCbound⟩ :=
    exists_primeFactors_power_bound hc heta
  refine ⟨C, hC, ?_⟩
  intro n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hprime (p : ℕ) (hp : p ∈ n.primeFactors) (k : ℕ) :
      (k : ℝ) + 1 ≤ c * Real.rpow ((p : ℝ) ^ k) eta := by
    have hp2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hb_le : b ≤ Real.rpow (p : ℝ) eta :=
      Real.rpow_le_rpow (by norm_num) hp2 heta.le
    calc
      (k : ℝ) + 1 ≤ c * b ^ k := natCast_add_one_le_geometric hb k
      _ ≤ c * (Real.rpow (p : ℝ) eta) ^ k := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb_le k)
          (zero_le_one.trans hc)
      _ = _ := by
        simp only [Real.rpow_eq_pow]
        rw [Real.rpow_pow_comm (Nat.cast_nonneg p)]
  have hprod : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  calc
    (n.divisors.card : ℝ) =
        ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      exact_mod_cast Nat.card_divisors hn
    _ ≤ ∏ p ∈ n.primeFactors,
        c * Real.rpow ((p : ℝ) ^ n.factorization p) eta := by
      apply Finset.prod_le_prod₀ (fun p _ => by positivity)
      intro p hp
      exact hprime p hp _
    _ = c ^ n.primeFactors.card * Real.rpow (n : ℝ) eta := by
      simp only [Real.rpow_eq_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_const,
        Real.finsetProd_rpow _ _ (fun p _ => pow_nonneg (Nat.cast_nonneg p) _), hprod]
    _ ≤ (C * Real.rpow (n : ℝ) eta) * Real.rpow (n : ℝ) eta :=
      mul_le_mul_of_nonneg_right (hCbound n hn) (Real.rpow_nonneg hn0.le _)
    _ = C * Real.rpow (n : ℝ) epsilon := by
      simp only [Real.rpow_eq_pow]
      rw [mul_assoc, ← Real.rpow_add hn0]
      congr 2
      dsimp [eta]
      ring

#print axioms div_totient_le_card_divisors
#print axioms exists_primeFactors_power_bound
#print axioms natCast_add_one_le_geometric
#print axioms exists_card_divisors_bound
end PrimeGap37.ExtH.Vendor
end

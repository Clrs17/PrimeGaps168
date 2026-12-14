import Mathlib

/-! Reuse the literal elementary prime-gap implication in
    formal/ComplementDHL37Route20261206.lean:25–42,96–116,163–208.
    As in the 186 partial build, avoid importing the full 186 proof.
    PrimeGaps186.lean:1130–1134 is copied verbatim within this namespace.
    Only the namespace qualification in the two statements changes. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace PrimeGap37.RoughRoute

noncomputable def primeGapLiminf : EReal :=
  Filter.liminf
    (fun n : ℕ =>
      (Nat.nth Nat.Prime (n + 1) : EReal) - (Nat.nth Nat.Prime n : EReal))
    Filter.atTop

/-- Positive weighted detection at arbitrarily large scales. -/
def PositivePrimeDetection (H : Finset ℕ) : Prop :=
  ∀ N : ℕ, ∃ S : Finset ℕ, ∃ w : ℕ → ℝ,
    (∀ n, 0 ≤ w n) ∧ (∀ n ∈ S, N < n) ∧
    0 < ∑ n ∈ S, (((H.filter (fun h => (n + h).Prime)).card : ℝ) - 1) * w n

/-- The public weighted-detection argument, kept here to avoid importing any
terminal analytic theorem. -/
theorem weighted_prime_detection {H : Finset ℕ} (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ n ∈ S, 0 ≤ w n)
    (hpos : 0 < ∑ n ∈ S,
      (((H.filter (fun h => (n + h).Prime)).card : ℝ) - 1) * w n) :
    ∃ n ∈ S, 2 ≤ (H.filter (fun h => (n + h).Prime)).card := by
  obtain ⟨n, hn, hterm⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ))
    (by simpa only [Finset.sum_const_zero] using hpos)
  refine ⟨n, hn, Nat.succ_le_of_lt ?_⟩
  exact_mod_cast (sub_pos.mp (pos_of_mul_pos_left hterm (hw n hn)))

theorem infinite_nat_prime_translates_of_positive_detection (H : Finset ℕ)
    (hdet : PositivePrimeDetection H) :
    Set.Infinite {n : ℕ | 2 ≤ (H.filter (fun h => (n + h).Prime)).card} := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨S, w, hw, hSN, hpos⟩ := hdet N
  obtain ⟨n, hnS, htwo⟩ := weighted_prime_detection S w
    (fun n _ => hw n) hpos
  exact ⟨n, htwo, hSN n hnS⟩

/-- An explicit admissible 37-tuple of diameter 168. -/
def tuple37_168 : Finset ℕ :=
  {0, 6, 10, 12, 16, 22, 28, 30, 36, 40, 48, 52, 58, 66, 70, 72, 78, 82, 90,
    96, 100, 106, 112, 118, 120, 126, 132, 136, 138, 142, 148, 150, 156, 160,
    162, 166, 168}

theorem tuple37_168_card : tuple37_168.card = 37 := by decide

theorem tuple37_168_endpoints : 0 ∈ tuple37_168 ∧ 168 ∈ tuple37_168 ∧
    ∀ h ∈ tuple37_168, h ≤ 168 := by decide

theorem infinite_nat_tuple37_168_of_positive_detection
    (hdet : PositivePrimeDetection tuple37_168) :
    Set.Infinite {n : ℕ |
      2 ≤ (tuple37_168.filter (fun h => (n + h).Prime)).card} :=
  infinite_nat_prime_translates_of_positive_detection tuple37_168 hdet

theorem prime_pair_of_tuple37_168_translates (n : ℕ)
    (hcount : 2 ≤ (tuple37_168.filter (fun h => (n + h).Prime)).card) :
    ∃ p q : ℕ, n ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q - p ≤ 168 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
    (show 1 < _ from Nat.lt_of_succ_le hcount)
  obtain ⟨ha, hpa⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb, hpb⟩ := Finset.mem_filter.mp hb
  have ha_bound := tuple37_168_endpoints.2.2 a ha
  have hb_bound := tuple37_168_endpoints.2.2 b hb
  rcases lt_or_gt_of_ne hab with hab | hba
  · exact ⟨n + a, n + b, by omega, by omega, hpa, hpb, by omega⟩
  · exact ⟨n + b, n + a, by omega, by omega, hpb, hpa, by omega⟩

theorem primeGapLiminf_le_168_of_infinite_tuple37_168_translates
    (hinf : Set.Infinite {n : ℕ |
      2 ≤ (tuple37_168.filter (fun h => (n + h).Prime)).card}) :
    primeGapLiminf ≤ (168 : EReal) := by
  apply Filter.liminf_le_of_frequently_le'
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hn, hNn⟩ := hinf.exists_gt (Nat.nth Nat.Prime N)
  obtain ⟨p, q, hnp, hpq, hp, hq, hgap⟩ := prime_pair_of_tuple37_168_translates n hn
  have hqbound : q ≤ p + 168 := by omega
  have hnext : Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) ≤ q := by
    rw [← Nat.nth_count hq]
    exact Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.count_strict_mono hp hpq)
  refine ⟨Nat.count Nat.Prime p, ?_, ?_⟩
  · apply (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mp
    rw [Nat.nth_count hp]
    exact hNn.le.trans hnp
  · rw [Nat.nth_count hp]
    apply EReal.sub_le_of_le_add'
    exact_mod_cast hnext.trans hqbound

/-- Positive detection on the explicit tuple would imply H1 at most 168. -/
theorem H1_le_168_of_positive_detection
    (hdet : PositivePrimeDetection tuple37_168) :
    primeGapLiminf ≤ (168 : EReal) :=
  primeGapLiminf_le_168_of_infinite_tuple37_168_translates
    (infinite_nat_tuple37_168_of_positive_detection hdet)

#print axioms weighted_prime_detection
#print axioms infinite_nat_prime_translates_of_positive_detection
#print axioms tuple37_168_card
#print axioms tuple37_168_endpoints
#print axioms infinite_nat_tuple37_168_of_positive_detection
#print axioms prime_pair_of_tuple37_168_translates
#print axioms primeGapLiminf_le_168_of_infinite_tuple37_168_translates
#print axioms H1_le_168_of_positive_detection
end PrimeGap37.RoughRoute
end

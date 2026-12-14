import Target168PreUXSmall

/-! Constants for the original coefficients before any arithmetic
splitting. They depend on the fixed test only. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open GateAuditCenter (Test sum_fixed)
open RoughInner (mass)
open ExtP (weight)
variable {x p d j k : ℕ} {D : Finset ℕ} {T : Test}

theorem tiny_weight (T : Test) : ∃ C : ℝ, 0 < C ∧
    ∀ (x : ℕ) (D : Finset ℕ), tiny x D → |weight T x D| ≤ C := by
  obtain ⟨C,hc,h⟩ := kernel_tiny
  cases T with
  | single k => exact rem_bound k
  | inner j k =>
    obtain ⟨B,hb,hj⟩ := rem_bound j
    obtain ⟨E,he,hk⟩ := rem_bound k
    refine ⟨B*E*C,by positivity,fun x D ht => ?_⟩
    rw [weight,abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (hj _ _ ht) (hk _ _ ht) (abs_nonneg _) hb.le)
      (h _ _ ht).1 (abs_nonneg _) (by positivity)
  | last j =>
    obtain ⟨B,hb,hj⟩ := rem_bound j
    refine ⟨B*C,by positivity,fun x D ht => ?_⟩
    rw [weight,abs_mul]
    exact mul_le_mul (hj _ _ ht) (h _ _ ht).2 (abs_nonneg _) hb.le

theorem tiny_eligible (hp : p ∈ D) (h : eligible x D p) : tiny x D := by
  constructor
  · intro q hq
    by_cases he : q=p
    · subst q; linarith [h.2.1]
    exact (h.1 q (mem_erase.mpr ⟨he,hq⟩)).1
  have he : mass x D = RoughInner.wt x p + mass x (D.erase p) :=
    (add_sum_erase _ _ hp).symm
  linarith [h.2.2]

theorem p_bound (T : Test) : ∃ C : ℝ, 0 < C ∧
    ∀ (x d : ℕ), |pHead T x d| ≤ C := by
  obtain ⟨C,hc,h⟩ := tiny_weight T
  refine ⟨C+11*(C+C),by positivity,fun x d => ?_⟩
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [pOne]
    split
    next hh => exact h _ _ ⟨fun _ hp => (hh.2.1 _ hp).1,by linarith [hh.2.2]⟩
    rw [abs_zero]; exact hc.le
  rw [pTwo]
  split
  · by_cases ht : tiny x d.primeFactors
    · refine (sum_fixed _ 11 ht.card (add_nonneg hc.le hc.le) ?_).trans_eq (by norm_num)
      intro p hp
      split
      · exact (abs_sub _ _).trans (add_le_add (h _ _ ht) (h _ _ (ht.sub (erase_subset _ _))))
      rw [abs_zero]; positivity
    rw [sum_eq_zero (fun p hp => ite_eq_right (fun he => ht (tiny_eligible hp he))),abs_zero]
    positivity
  rw [abs_zero]
  positivity

theorem q_bound (hk : k < 18) : ∃ C : ℝ, 0 < C ∧
    ∀ (x d : ℕ), |qInv k x d| ≤ C := by
  obtain ⟨C,hc,h⟩ := inv_bound k
  refine ⟨C,hc,fun x d => ?_⟩
  rw [qInv]
  split
  next hh =>
    have hs : mass x d.primeFactors < RoughLabel.a k := hh.2.2
    exact h _ _ ⟨fun _ hp => (RoughLabel.lambda_large hk).trans_le (hh.2.1 _ hp),
      by linarith [(ExtQ.a_bounds hk).2]⟩
  rw [abs_zero]; exact hc.le

theorem head_bound (hl : ExtY.Legal T j k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x d : ℕ), |head T x d| ≤ C := by
  cases T with
  | inner | last => exact p_bound _
  | single t =>
    cases t with
    | zero => exact p_bound _
    | succ _ => exact q_bound hl.2.2.2.1

theorem actual_head (hl : ExtY.Legal T j k) :
    ∀ᶠ x : ℕ in atTop, ∀ d : ℕ, 0 < d →
      |head T x d| ≤ PreX.divisorWeight 1 (Real.log x) d := by
  obtain ⟨C,hc,h⟩ := head_bound hl
  filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop C)] with x hx
  intro d hd
  have h1 : (1:ℝ) ≤ d.divisors.card := by
    exact_mod_cast (show 1 ≤ d.divisors.card from
      card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hd.ne'⟩⟩)
  rw [PreX.divisorWeight,pow_one,pow_one]
  exact (h x d).trans (hx.trans (le_mul_of_one_le_left (hc.le.trans hx) h1))

#print axioms tiny_weight
#print axioms head_bound
#print axioms actual_head
end PrimeGap37.PreUX

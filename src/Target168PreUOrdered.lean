import Target168PreUObjects

/-!
# Package U, task 1: the separated integer-coefficient Siegel–Walfisz object

Sources: `research/dhl37/target168_periodfront_sw.md` §§1–4,
`research/dhl37/target168_periodfront_b1.md` §4,
`research/dhl37/target168_rough_inverse.md` §5,
Song–Yue `external/prime-gaps-176-source/10_preli.tex` Lemma 3.36 (line 1261).

This module keeps the original objects of the separated short-side coefficient of one
box: the original interval of the largest-prime slot, the Möbius sign that is fixed once
that largest prime is deleted, the fixed forbidden quotient `p ∤ d`, the order (the slot
interval itself), the fixed cofactor `d` (the product of the other labelled factors) and
the auxiliary coprime mask `1_{(·,r)=1}`.  No square of a small prime is deleted on the
original moduli.

Nothing here asserts the analytic input of Lemma 3.36; the finite identities and the
closure properties are unconditional.
-/
noncomputable section
open Finset Filter PrimeGap186
open scoped Classical
namespace PrimeGap37.ExtU
open PrimeGap37.PeriodFront.Outer

/-! ## Support bookkeeping -/

lemma sum_support_subset {f : ℕ →₀ ℂ} {T : Finset ℕ} (h : f.support ⊆ T) (g : ℕ → ℂ) :
    ∑ n ∈ f.support, g n * f n = ∑ n ∈ T, g n * f n := by
  refine Finset.sum_subset h fun n _ hn => ?_
  rw [Finsupp.notMem_support_iff.mp hn, mul_zero]

lemma support_add_subset (f g : ℕ →₀ ℂ) : (f + g).support ⊆ f.support ∪ g.support := by
  intro n hn
  rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hn
  by_contra h
  rw [Finset.mem_union, not_or] at h
  rw [Finsupp.notMem_support_iff.mp h.1, Finsupp.notMem_support_iff.mp h.2] at hn
  simp at hn

lemma support_smul_subset (c : ℂ) (f : ℕ →₀ ℂ) : (c • f).support ⊆ f.support := by
  intro n hn
  rw [Finsupp.mem_support_iff, Finsupp.smul_apply] at hn
  by_contra h
  rw [Finsupp.notMem_support_iff.mp h] at hn
  simp at hn

lemma support_filter_subset (f : ℕ →₀ ℂ) (p : ℕ → Prop) [DecidablePred p] :
    (f.filter p).support ⊆ f.support := by
  intro n hn
  rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hn
  by_contra h
  rw [Finsupp.notMem_support_iff.mp h] at hn
  simp at hn

lemma mass_add (f g : ℕ →₀ ℂ) (φ : ℕ → ℂ) :
    ∑ n ∈ (f + g).support, φ n * (f + g) n =
      (∑ n ∈ f.support, φ n * f n) + (∑ n ∈ g.support, φ n * g n) := by
  rw [sum_support_subset (support_add_subset f g) φ]
  rw [sum_support_subset Finset.subset_union_left φ]
  rw [sum_support_subset Finset.subset_union_right φ]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finsupp.add_apply, mul_add]

lemma mass_smul (c : ℂ) (f : ℕ →₀ ℂ) (φ : ℕ → ℂ) :
    ∑ n ∈ (c • f).support, φ n * (c • f) n = c * ∑ n ∈ f.support, φ n * f n := by
  rw [sum_support_subset (support_smul_subset c f) φ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, mul_left_comm]

/-! ## The two masses of `PrimeGap186` are the masses of the original sequences -/

lemma progressionMass_eq_mass (f : ℕ →₀ ℂ) (q a : ℕ) :
    progressionMass f q a = ∑ n ∈ f.support, (if n % q = a % q then (1 : ℂ) else 0) * f n := by
  unfold progressionMass
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> simp

lemma reducedMass_eq_mass (f : ℕ →₀ ℂ) (q : ℕ) :
    reducedMass f q = ∑ n ∈ f.support, (if n.Coprime q then (1 : ℂ) else 0) * f n := by
  unfold reducedMass
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> simp

lemma progressionMass_add (f g : ℕ →₀ ℂ) (q a : ℕ) :
    progressionMass (f + g) q a = progressionMass f q a + progressionMass g q a := by
  rw [progressionMass_eq_mass, progressionMass_eq_mass, progressionMass_eq_mass, mass_add]

lemma reducedMass_add (f g : ℕ →₀ ℂ) (q : ℕ) :
    reducedMass (f + g) q = reducedMass f q + reducedMass g q := by
  rw [reducedMass_eq_mass, reducedMass_eq_mass, reducedMass_eq_mass, mass_add]

lemma progressionMass_smul (c : ℂ) (f : ℕ →₀ ℂ) (q a : ℕ) :
    progressionMass (c • f) q a = c * progressionMass f q a := by
  rw [progressionMass_eq_mass, progressionMass_eq_mass, mass_smul]

lemma reducedMass_smul (c : ℂ) (f : ℕ →₀ ℂ) (q : ℕ) :
    reducedMass (c • f) q = c * reducedMass f q := by
  rw [reducedMass_eq_mass, reducedMass_eq_mass, mass_smul]

lemma fullDiscrepancy_add (f g : ℕ →₀ ℂ) (q a : ℕ) :
    fullDiscrepancy (f + g) q a = fullDiscrepancy f q a + fullDiscrepancy g q a := by
  unfold fullDiscrepancy
  rw [progressionMass_add, reducedMass_add, add_div]
  ring

lemma fullDiscrepancy_smul (c : ℂ) (f : ℕ →₀ ℂ) (q a : ℕ) :
    fullDiscrepancy (c • f) q a = c * fullDiscrepancy f q a := by
  unfold fullDiscrepancy
  rw [progressionMass_smul, reducedMass_smul]
  ring

lemma fullDiscrepancy_zero (q a : ℕ) : fullDiscrepancy (0 : ℕ →₀ ℂ) q a = 0 := by
  simp [fullDiscrepancy, progressionMass, reducedMass]

lemma filter_add (f g : ℕ →₀ ℂ) (p : ℕ → Prop) [DecidablePred p] :
    (f + g).filter p = f.filter p + g.filter p := by
  ext n
  simp [Finsupp.filter_apply]

lemma filter_smul (c : ℂ) (f : ℕ →₀ ℂ) (p : ℕ → Prop) [DecidablePred p] :
    (c • f).filter p = c • f.filter p := by
  ext n
  simp [Finsupp.filter_apply]

lemma filter_finset_sum {ι : Type*} (P : Finset ι) (β : ι → ℕ →₀ ℂ)
    (p : ℕ → Prop) [DecidablePred p] :
    (∑ j ∈ P, β j).filter p = ∑ j ∈ P, (β j).filter p := by
  induction P using Finset.induction_on with
  | empty => ext n; simp [Finsupp.filter_apply]
  | @insert j P hj ih => rw [Finset.sum_insert hj, filter_add, ih, Finset.sum_insert hj]

lemma fullDiscrepancy_finset_sum {ι : Type*} (P : Finset ι) (β : ι → ℕ →₀ ℂ) (q a : ℕ) :
    fullDiscrepancy (∑ j ∈ P, β j) q a = ∑ j ∈ P, fullDiscrepancy (β j) q a := by
  induction P using Finset.induction_on with
  | empty => simp [fullDiscrepancy_zero]
  | @insert j P hj ih =>
    rw [Finset.sum_insert hj, fullDiscrepancy_add, ih, Finset.sum_insert hj]

/-! ## Closure of the coprime Siegel–Walfisz property on the separated coefficients -/

/-- `sw.md` §4: inside one box of the piecewise-affine weight `k(z)` the coefficient is
    the fixed label coefficient times one bounded constant. -/
theorem shortSW_smul {x N A K : ℝ} {s : ℕ} {β : ℕ →₀ ℂ} {c : ℂ}
    (h : shortSW x N A K s β) (hc : ‖c‖ ≤ 1) : shortSW x N A K s (c • β) := by
  intro q r a hq hr ha
  have hq' := h q r a hq hr ha
  calc ‖fullDiscrepancy ((c • β).filter fun n => n.Coprime r) q a‖
      = ‖c‖ * ‖fullDiscrepancy (β.filter fun n => n.Coprime r) q a‖ := by
          rw [filter_smul, fullDiscrepancy_smul, norm_mul]
    _ ≤ ‖fullDiscrepancy (β.filter fun n => n.Coprime r) q a‖ := by
          have h1 : ‖c‖ * ‖fullDiscrepancy (β.filter fun n => n.Coprime r) q a‖ ≤
              1 * ‖fullDiscrepancy (β.filter fun n => n.Coprime r) q a‖ :=
            mul_le_mul_of_nonneg_right hc (norm_nonneg _)
          simpa using h1
    _ ≤ K * ((q * r).divisors.card : ℝ) ^ s * N / (Real.log x) ^ A := hq'

/-- `rough_inverse.md` §5 and `b1.md` §4: the ordered labels of one box have a fixed
    complexity, so the separated coefficient is a fixed-length sum of label slots. -/
theorem shortSW_finset_sum {ι : Type*} (P : Finset ι) (β : ι → ℕ →₀ ℂ)
    {x N A K M : ℝ} {s : ℕ} (h : ∀ j ∈ P, shortSW x N A K s (β j))
    (hK : 0 ≤ K) (hN : 0 ≤ N) (hx : 1 ≤ x) (hcard : (P.card : ℝ) ≤ M) :
    shortSW x N A (M * K) s (∑ j ∈ P, β j) := by
  intro q r a hq hr ha
  rw [filter_finset_sum, fullDiscrepancy_finset_sum]
  have hsum : ‖∑ j ∈ P, fullDiscrepancy ((β j).filter fun n => n.Coprime r) q a‖ ≤
      ∑ j ∈ P, ‖fullDiscrepancy ((β j).filter fun n => n.Coprime r) q a‖ := norm_sum_le _ _
  have hstep : ∑ j ∈ P, ‖fullDiscrepancy ((β j).filter fun n => n.Coprime r) q a‖ ≤
      ∑ _j ∈ P, K * ((q * r).divisors.card : ℝ) ^ s * N / (Real.log x) ^ A :=
    Finset.sum_le_sum fun j hj => h j hj q r a hq hr ha
  have hconst : ∑ _j ∈ P, K * ((q * r).divisors.card : ℝ) ^ s * N / (Real.log x) ^ A =
      (P.card : ℝ) * (K * ((q * r).divisors.card : ℝ) ^ s * N / (Real.log x) ^ A) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  calc ‖∑ j ∈ P, fullDiscrepancy ((β j).filter fun n => n.Coprime r) q a‖
      ≤ ∑ j ∈ P, ‖fullDiscrepancy ((β j).filter fun n => n.Coprime r) q a‖ := hsum
    _ ≤ ∑ _j ∈ P, K * ((q * r).divisors.card : ℝ) ^ s * N / (Real.log x) ^ A := hstep
    _ = (P.card : ℝ) * (K * ((q * r).divisors.card : ℝ) ^ s * N / (Real.log x) ^ A) := hconst
    _ ≤ M * (K * ((q * r).divisors.card : ℝ) ^ s * N / (Real.log x) ^ A) := by
          refine mul_le_mul_of_nonneg_right hcard ?_
          exact div_nonneg (mul_nonneg (mul_nonneg hK (by positivity)) hN)
            (Real.rpow_nonneg (Real.log_nonneg hx) A)
    _ = M * K * ((q * r).divisors.card : ℝ) ^ s * N / (Real.log x) ^ A := by ring

/-! ## The separated slot of the largest prime -/

/-- One separated ordered label slot of an actual box.  `d` is the fixed product of the
    other labelled factors (the fixed cofactor), `[lo,hi]` is the original interval of
    the largest-prime slot, `sign` is the Möbius sign that is fixed after the largest
    prime is deleted, and the fixed forbidden quotient is `p ∤ d`. -/
structure Slot where
  d : ℕ
  d_pos : 0 < d
  lo : ℕ
  hi : ℕ
  sign : ℂ
  sign_norm : ‖sign‖ = 1

/-- The actual primes of the slot: the original interval, the order encoded by that
    interval, and the fixed forbidden quotient. -/
def Slot.primes (S : Slot) : Finset ℕ :=
  (Finset.Icc S.lo S.hi).filter fun p => p.Prime ∧ ¬ p ∣ S.d

/-- The support of the separated coefficient of this slot. -/
def Slot.support (S : Slot) : Finset ℕ := S.primes.image (fun p => S.d * p)

/-- The separated integer coefficient of this slot. -/
def Slot.coeff (S : Slot) : ℕ →₀ ℂ :=
  Finsupp.onFinset S.support (fun n => if n ∈ S.support then S.sign else 0)
    (fun n hn => by by_contra h; exact hn (ite_eq_right h))

lemma Slot.coeff_apply (S : Slot) (n : ℕ) :
    S.coeff n = if n ∈ S.support then S.sign else 0 := Finsupp.onFinset_apply

lemma Slot.support_subset (S : Slot) : S.coeff.support ⊆ S.support :=
  Finsupp.support_onFinset_subset

lemma Slot.injOn (S : Slot) : Set.InjOn (S.d * ·) S.primes := by
  intro p _ q _ h
  exact Nat.eq_of_mul_eq_mul_left S.d_pos h

lemma Slot.sum_image (S : Slot) (f : ℕ →₀ ℂ) (hf : f.support ⊆ S.support) (φ : ℕ → ℂ) :
    ∑ n ∈ f.support, φ n * f n = ∑ p ∈ S.primes, φ (S.d * p) * f (S.d * p) := by
  rw [sum_support_subset hf φ]
  exact Finset.sum_image S.injOn

/-- The mass of the slot coefficient on an arbitrary predicate, read on the actual
    primes of the slot. -/
lemma Slot.mass (S : Slot) (P : ℕ → Prop) [DecidablePred P] :
    ∑ n ∈ S.coeff.support, (if P n then (1 : ℂ) else 0) * S.coeff n =
      S.sign * ∑ p ∈ S.primes, if P (S.d * p) then (1 : ℂ) else 0 := by
  rw [S.sum_image S.coeff S.support_subset _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hmem : S.d * p ∈ S.support := Finset.mem_image_of_mem _ hp
  rw [Slot.coeff_apply, ite_eq_left hmem]
  split_ifs <;> ring

/-- The same mass with the auxiliary coprime mask `1_{(·,r)=1}` of the original proof. -/
lemma Slot.mass_filter (S : Slot) (r : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ n ∈ (S.coeff.filter fun n => n.Coprime r).support,
        (if P n then (1 : ℂ) else 0) * (S.coeff.filter fun n => n.Coprime r) n =
      S.sign * ∑ p ∈ S.primes,
        if (S.d * p).Coprime r ∧ P (S.d * p) then (1 : ℂ) else 0 := by
  have hf : (S.coeff.filter fun n => n.Coprime r).support ⊆ S.support :=
    (support_filter_subset S.coeff _).trans S.support_subset
  rw [S.sum_image _ hf _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hmem : S.d * p ∈ S.support := Finset.mem_image_of_mem _ hp
  rw [Finsupp.filter_apply, Slot.coeff_apply, ite_eq_left hmem]
  by_cases h1 : (S.d * p).Coprime r <;> by_cases h2 : P (S.d * p) <;> simp [h1, h2]

/-- **The finite identity of the max-prime deletion.**  The discrepancy of the separated
    slot coefficient, with the auxiliary coprime mask, is the signed difference of the
    two prime counts of the actual slot interval. -/
theorem Slot.masked_discrepancy (S : Slot) (q r a : ℕ) :
    fullDiscrepancy (S.coeff.filter fun n => n.Coprime r) q a =
      S.sign *
        ((∑ p ∈ S.primes, if (S.d * p).Coprime r ∧ (S.d * p) % q = a % q then (1 : ℂ) else 0) -
          (∑ p ∈ S.primes, if (S.d * p).Coprime r ∧ (S.d * p).Coprime q then (1 : ℂ) else 0) /
            (q.totient : ℂ)) := by
  unfold fullDiscrepancy
  rw [progressionMass_eq_mass, reducedMass_eq_mass]
  rw [S.mass_filter r (fun n => n % q = a % q), S.mass_filter r (fun n => n.Coprime q)]
  rw [mul_sub, mul_div]

#print axioms sum_support_subset
#print axioms mass_add
#print axioms mass_smul
#print axioms fullDiscrepancy_add
#print axioms fullDiscrepancy_smul
#print axioms fullDiscrepancy_finset_sum
#print axioms filter_finset_sum
#print axioms shortSW_smul
#print axioms shortSW_finset_sum
#print axioms Slot.mass
#print axioms Slot.mass_filter
#print axioms Slot.masked_discrepancy
end PrimeGap37.ExtU

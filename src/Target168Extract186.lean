/-
Lean version: 4.35.0 (leanprover/lean4:v4.35.0).
Mathlib revision: 56a005855ea17e0b0958f73ec801ae140b0a1679.

Upstream credits

This file includes adapted declarations and local proof fragments from the projects below.
Their credits and Apache 2.0 notices apply to portions derived from those projects. They do not
assert authorship or a license for independently developed material or for this entire file.
Some reuse is limited to subarguments within otherwise independent proofs.

Modified: namespaces and imports consolidated; declarations renamed and reorganized; helpers
inlined; statements, definitions and proofs refactored for this development and its Mathlib API.
The adaptations are not asserted to be verbatim copies of the upstream files.

Attribution: FormalPantheon (frenzymath) contributors.
Adapted areas include the Stepanov and Weil finite-field arguments, Dirichlet L-functions,
large-sieve and Bombieri-Vinogradov estimates, and selected Maynard/Selberg arithmetic,
congruence-counting and tail arguments. These credits include local fragments of the
root-multiplicity, fiber-count, Euler-product, discrepancy and Selberg-moment proofs; they do
not assert that every declaration in these areas is derived from upstream.
Pinned source tree:
https://github.com/frenzymath/FormalPantheon/tree/ffbb65c21afc8a36ace67720f1b0df1c63d26bd1
Released upstream under the Apache License, Version 2.0:
https://github.com/frenzymath/FormalPantheon/blob/ffbb65c21afc8a36ace67720f1b0df1c63d26bd1/LICENSE

Attribution: PrimeNumberTheoremAnd (PNT+) contributors.
Authors of adapted upstream proof ranges include ajirving, giuseppe.sorge and teorth.
Adapted portions of the Mertens development run from `mangoldtLogError` through
`prime_correction_summable`; intervening arguments may be new or substantially rewritten.
Pinned source tree:
https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/47fa48680663df41146704d02a5b092d792bd5b9
Released upstream under the Apache License, Version 2.0:
https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/47fa48680663df41146704d02a5b092d792bd5b9/LICENSE

Copyright (c) 2026 Axiom Math. All rights reserved.
Authors: Axiom Math
Adapted portions of PrimeGapsLib occur in `PrimeGap186.finMulAntidiag_filter_coordinate`,
`PrimeGap186.zeta_pow_eq_card_finMulAntidiag`, `PrimeGap186.one_le_zeta_pow` and
`PrimeGap186.product_lcm_fiber_card_le`. The adaptations rename and move the declarations,
expand divisor-function notation, refactor finite-product arguments, and generalize the
product-fiber estimate to independent divisor supports.
Pinned source tree:
https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477
Released under Apache 2.0 license as described in the upstream LICENSE:
https://github.com/AxiomMath/PrimeGapsLib/blob/1faa7b14e82ddebc2772dfb9153922f01b106477/LICENSE
-/

import PrimeGaps186

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric


set_option maxHeartbeats 2000000
noncomputable section
namespace PrimeGap186
theorem sum_range_eq_sum_zmod (q : ℕ) [NeZero q] (f : ZMod q → ℝ) :
    (∑ n ∈ Finset.range q, f (n : ZMod q)) = ∑ n : ZMod q, f n := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    rw [← Fin.sum_univ_eq_sum_range]
    change (∑ n : ZMod (q + 1), f (n.val : ZMod (q + 1))) = _
    simp only [ZMod.natCast_zmod_val]

theorem prime_product_average (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (f : ∀ p : P, ZMod (p : ℕ) → ℝ) :
    let q : ℕ := ∏ p ∈ P, p
    (1 / (q : ℝ)) * ∑ n ∈ Finset.range q, ∏ p : P, f p (n : ZMod (p : ℕ)) =
      ∏ p : P, (1 / ((p : ℕ) : ℝ)) *
        ∑ n ∈ Finset.range (p : ℕ), f p (n : ZMod (p : ℕ)) := by
  classical
  dsimp only
  let q : ℕ := ∏ p : P, (p : ℕ)
  have hq_eq : q = ∏ p ∈ P, p := by
    dsimp only [q]
    exact Finset.prod_coe_sort P (fun p : ℕ => p)
  rw [← hq_eq]
  have hp_pos (p : P) : 0 < (p : ℕ) := (hP p p.property).pos
  have hq : 0 < q := by
    dsimp only [q]
    exact Finset.prod_pos (fun p _ => hp_pos p)
  let : NeZero q := ⟨ne_of_gt hq⟩
  let : ∀ p : P, NeZero (p : ℕ) := fun p => ⟨ne_of_gt (hp_pos p)⟩
  have hc : Pairwise (fun p r : P => Nat.Coprime (p : ℕ) (r : ℕ)) := by
    intro p r hpr
    apply (Nat.coprime_primes (hP p p.property) (hP r r.property)).mpr
    exact fun h => hpr (Subtype.ext h)
  let E : ZMod q ≃+* (∀ p : P, ZMod (p : ℕ)) :=
    ZMod.prodEquivPi (fun p : P => (p : ℕ)) hc
  have hE (n : ℕ) (p : P) : E (n : ZMod q) p = (n : ZMod (p : ℕ)) := by
    dsimp only [E]
    rw [ZMod.prodEquivPi_apply]
    exact map_natCast _ n
  have hsum : (∑ n ∈ Finset.range q, ∏ p : P, f p (n : ZMod (p : ℕ))) =
      ∏ p : P, ∑ n : ZMod (p : ℕ), f p n := by
    calc
      _ = ∑ n ∈ Finset.range q, ∏ p : P, f p (E (n : ZMod q) p) := by
        simp only [hE]
      _ = ∑ n : ZMod q, ∏ p : P, f p (E n p) :=
        sum_range_eq_sum_zmod q (fun n : ZMod q => ∏ p : P, f p (E n p))
      _ = ∑ n : ∀ p : P, ZMod (p : ℕ), ∏ p : P, f p (n p) :=
        E.toEquiv.sum_comp (fun n : ∀ p : P, ZMod (p : ℕ) => ∏ p : P, f p (n p))
      _ = ∏ p : P, ∑ n : ZMod (p : ℕ), f p n := (Fintype.prod_sum f).symm
  rw [hsum]
  simp_rw [sum_range_eq_sum_zmod]
  rw [Finset.prod_mul_distrib]
  congr 1
  simp only [q, one_div, Finset.prod_inv_distrib, Nat.cast_prod]

theorem auxiliary_affine_bijective (q W : ℕ)
    (hcop : Nat.Coprime q W) (b : ℕ) :
    Function.Bijective (fun t : ZMod q => (b : ZMod q) + (W : ZMod q) * t) :=
  ((ZMod.unitOfCoprime W hcop.symm).mulLeft.trans
    (Equiv.addLeft (b : ZMod q))).bijective

theorem auxiliary_affine_period_average (q W : ℕ) (hq : 0 < q)
    (hcop : Nat.Coprime q W) (V : ℕ → ℝ) (hV : Function.Periodic V q) (b : ℕ) :
    (1 / (q : ℝ)) * ∑ n ∈ Finset.range q, (V (b + W * n)) ^ 2 =
      (1 / (q : ℝ)) * ∑ n ∈ Finset.range q, (V n) ^ 2 := by
  classical
  let : NeZero q := ⟨ne_of_gt hq⟩
  have hs := (auxiliary_affine_bijective q W hcop b).sum_comp
    (fun t : ZMod q => (V t.val) ^ 2)
  rw [← sum_range_eq_sum_zmod q, ← sum_range_eq_sum_zmod q] at hs
  apply congrArg (fun s : ℝ => (1 / (q : ℝ)) * s)
  simpa only [← Nat.cast_add, ← Nat.cast_mul, ZMod.val_natCast,
    hV.map_mod_nat] using hs

open ArithmeticFunction hiding log

theorem auxiliary_abs_prod_sub_prod_le {ι : Type*} (S : Finset ι)
    (k d : ι → ℝ) (hd : ∀ p ∈ S, 0 ≤ d p) :
    |(∏ p ∈ S, k p) - ∏ p ∈ S, d p| ≤
      (∏ p ∈ S, (d p + |k p - d p|)) - ∏ p ∈ S, d p := by
  classical
  revert hd
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
      intro hd
      have hda : 0 ≤ d a := hd a (Finset.mem_insert_self a S)
      have hdS : ∀ p ∈ S, 0 ≤ d p :=
        fun p hp => hd p (Finset.mem_insert_of_mem hp)
      have hk : |∏ p ∈ S, k p| ≤ ∏ p ∈ S, (d p + |k p - d p|) := by
        rw [Finset.abs_prod]
        refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
        intro p hp
        calc
          |k p| = |k p - d p + d p| := by rw [sub_add_cancel]
          _ ≤ |k p - d p| + |d p| := abs_add_le _ _
          _ = d p + |k p - d p| := by rw [abs_of_nonneg (hdS p hp), add_comm]
      simp only [Finset.prod_insert ha]
      calc
        |k a * (∏ p ∈ S, k p) - d a * ∏ p ∈ S, d p| =
            |(k a - d a) * (∏ p ∈ S, k p) +
              d a * ((∏ p ∈ S, k p) - ∏ p ∈ S, d p)| := by
          congr 1
          ring
        _ ≤ |(k a - d a) * (∏ p ∈ S, k p)| +
            |d a * ((∏ p ∈ S, k p) - ∏ p ∈ S, d p)| := abs_add_le _ _
        _ = |k a - d a| * |∏ p ∈ S, k p| +
            d a * |(∏ p ∈ S, k p) - ∏ p ∈ S, d p| := by
          simp only [abs_mul, abs_of_nonneg hda]
        _ ≤ |k a - d a| * (∏ p ∈ S, (d p + |k p - d p|)) +
            d a * ((∏ p ∈ S, (d p + |k p - d p|)) - ∏ p ∈ S, d p) :=
          add_le_add (mul_le_mul_of_nonneg_left hk (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (ih hdS) hda)
        _ = (d a + |k a - d a|) * (∏ p ∈ S, (d p + |k p - d p|)) -
            d a * ∏ p ∈ S, d p := by ring

theorem auxiliary_tensor_perturbation {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α]
    (K D : ι → α → α → ℝ) (e : ι → ℝ)
    (hD : ∀ p s t, 0 ≤ D p s t) (he : ∀ p, 0 ≤ e p)
    (hd : ∀ p, 1 ≤ ∑ s : α, ∑ t : α, D p s t)
    (hδ : ∀ p, (∑ s : α, ∑ t : α, |K p s t - D p s t|) ≤ e p) :
    (∑ σ : ι → α, ∑ τ : ι → α,
      |(∏ p, K p (σ p) (τ p)) - ∏ p, D p (σ p) (τ p)|) ≤
      (∏ p, ∑ s : α, ∑ t : α, D p s t) * (Real.exp (∑ p, e p) - 1) := by
  classical
  let d : ι → ℝ := fun p => ∑ s : α, ∑ t : α, D p s t
  let δ : ι → ℝ := fun p => ∑ s : α, ∑ t : α, |K p s t - D p s t|
  have hd₀ (p : ι) : 0 ≤ d p := zero_le_one.trans (hd p)
  have hδ₀ (p : ι) : 0 ≤ δ p :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsum (F : ι → α → α → ℝ) :
      (∑ σ : ι → α, ∑ τ : ι → α, ∏ p, F p (σ p) (τ p)) =
        ∏ p, ∑ s : α, ∑ t : α, F p s t := by
    simpa only [← Fintype.prod_sum] using
      (Fintype.prod_sum (fun p s => ∑ t : α, F p s t)).symm
  have hde (p : ι) : d p + δ p ≤ d p * (1 + e p) := by
    calc
      d p + δ p ≤ d p + e p := add_le_add le_rfl (hδ p)
      _ ≤ d p + d p * e p := by
        apply add_le_add le_rfl
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hd p) (he p)
      _ = d p * (1 + e p) := by ring
  calc
    _ ≤ ∑ σ : ι → α, ∑ τ : ι → α,
        ((∏ p, (D p (σ p) (τ p) + |K p (σ p) (τ p) - D p (σ p) (τ p)|)) -
          ∏ p, D p (σ p) (τ p)) := by
      refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => ?_
      exact auxiliary_abs_prod_sub_prod_le Finset.univ
        (fun p => K p (σ p) (τ p)) (fun p => D p (σ p) (τ p))
        (fun p _ => hD p (σ p) (τ p))
    _ = (∏ p, (d p + δ p)) - ∏ p, d p := by
      simp_rw [Finset.sum_sub_distrib]
      rw [hsum (fun p s t => D p s t + |K p s t - D p s t|), hsum D]
      congr 1
      refine Finset.prod_congr rfl fun p _ => ?_
      simp only [d, δ, Finset.sum_add_distrib]
    _ ≤ (∏ p, d p * (1 + e p)) - ∏ p, d p :=
      sub_le_sub_right
        (Finset.prod_le_prod₀ (fun p _ => add_nonneg (hd₀ p) (hδ₀ p))
          (fun p _ => hde p)) _
    _ = (∏ p, d p) * ((∏ p, (1 + e p)) - 1) := by
      rw [Finset.prod_mul_distrib]
      ring
    _ ≤ (∏ p, d p) * (Real.exp (∑ p, e p) - 1) :=
      mul_le_mul_of_nonneg_left
        (sub_le_sub_right (Real.prod_one_add_le_exp_sum Finset.univ he) 1)
        (Finset.prod_nonneg fun p _ => hd₀ p)


end PrimeGap186
namespace PrimeGap186

section
open Set
open scoped ContDiff

theorem measure_frontier_superlevel_eq_zero {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    (μ : Measure E) (f : E → ℝ) (t : ℝ)
    (hf : ∀ᵐ z ∂μ, ContinuousAt f z) (ht : μ {z | f z = t} = 0) :
    μ (frontier {z | t ≤ f z}) = 0 := by
  have he : ∀ᵐ z ∂μ, f z ≠ t := by
    apply ae_iff.mpr
    simpa only [ne_eq, not_not, Set.ofPred_mem_eq] using ht
  have hn : ∀ᵐ z ∂μ, z ∉ frontier {z | t ≤ f z} := by
    filter_upwards [hf, he] with z hz hz'
    rcases lt_or_gt_of_ne hz' with h | h
    · have hi : z ∈ interior ({z | t ≤ f z}ᶜ) := mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (hz (isOpen_Iio.mem_nhds h)) (by
          intro v hv hh; exact (not_le_of_gt (show f v < t from hv)) hh))
      have := (mem_interior_iff_notMem_frontier (interior_subset hi)).mp hi
      simpa only [frontier_compl] using this
    · have hi : z ∈ interior {z | t ≤ f z} := mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (hz (isOpen_Ioi.mem_nhds h)) (by
          intro v hv; exact le_of_lt (show t < f v from hv)))
      exact (mem_interior_iff_notMem_frontier (interior_subset hi)).mp hi
  simpa only [not_not, Set.ofPred_mem_eq] using (ae_iff.mp hn)

/--
Weak convergence of probability measures gives convergence of integrals against a bounded
measurable function that is continuous almost everywhere for the limiting measure.
-/
theorem tendsto_integral_of_weak_convergence {E ι : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    {l : Filter ι} [l.IsCountablyGenerated]
    {μ : ι → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (hw : Tendsto μ l (𝓝 ν)) (f : E → ℝ) (hf : Measurable f)
    (hb : Bornology.IsBounded (Set.range f))
    (hc : ∀ᵐ z ∂(ν : Measure E), ContinuousAt f z) :
    Tendsto (fun x => ∫ z, f z ∂(μ x : Measure E)) l (𝓝 (∫ z, f z ∂(ν : Measure E))) := by
  classical
  obtain ⟨C, _hC, hCb⟩ := hb.exists_pos_norm_le
  have hfB (z) : ‖f z‖ ≤ C := hCb _ ⟨z, rfl⟩
  let u := fun z => f z + C
  have um : Measurable u := hf.add_const _
  have u0 z : 0 ≤ u z := by
    have := hfB z; rw [Real.norm_eq_abs] at this
    dsimp [u]
    linarith [neg_le_of_abs_le this]
  have uM z : u z ≤ 2*C := by
    have := hfB z; rw [Real.norm_eq_abs] at this
    dsimp [u]; linarith [le_of_abs_le this]
  have fi (η : Measure E) [IsFiniteMeasure η] : Integrable f η :=
    Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hfB)
  have ui (η : Measure E) [IsFiniteMeasure η] : Integrable u η :=
    (fi η).add (integrable_const C)
  have uc : ∀ᵐ z ∂(ν : Measure E), ContinuousAt u z := hc.mono
    (fun _ h => h.add continuousAt_const)
  have lev : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (2*C)),
      (ν : Measure E) (frontier {z | t ≤ u z}) = 0 := by
    have exc := (Measure.countable_meas_level_set_pos (μ := (ν : Measure E)) um).ae_notMem
      (volume : Measure ℝ)
    filter_upwards [ae_restrict_of_ae exc] with t h
    exact measure_frontier_superlevel_eq_zero _ u t uc (not_lt.mp h |>.antisymm (bot_le))
  have meas (η : Measure E) [IsFiniteMeasure η] : Measurable
      (fun t : ℝ => η.real {z | t ≤ u z}) :=
    Antitone.measurable (fun _ _ h => ENNReal.toReal_mono
      (measure_ne_top _ _) (measure_mono (fun _ hv => le_trans h hv)))
  have hl : Tendsto (fun x => ∫ t in Ioc (0 : ℝ) (2*C),
      (μ x : Measure E).real {z | t ≤ u z}) l
      (𝓝 (∫ t in Ioc (0 : ℝ) (2*C), (ν : Measure E).real {z | t ≤ u z})) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
    · exact Eventually.of_forall (fun x => (meas _).aestronglyMeasurable)
    · refine Eventually.of_forall (fun x => .of_forall (fun t => ?_))
      have h0 : 0 ≤ (μ x : Measure E).real {z | t ≤ u z} := by positivity
      rw [Real.norm_of_nonneg h0]
      have hx : (μ x : Measure E) Set.univ = 1 := measure_univ
      simpa only [measureReal_def, hx, ENNReal.toReal_one] using
        ENNReal.toReal_mono (by simp : (μ x : Measure E) Set.univ ≠ ⊤)
          (measure_mono (subset_univ {z | t ≤ u z}) :
            (μ x : Measure E) {z | t ≤ u z} ≤ (μ x : Measure E) Set.univ)
    · exact integrable_const 1
    · filter_upwards [lev] with t ht
      exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
        (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw ht)
  have hlU : Tendsto (fun x => ∫ z, u z ∂(μ x : Measure E)) l
      (𝓝 (∫ z, u z ∂(ν : Measure E))) := by
    simpa only [(ui _).integral_eq_integral_Ioc_meas_le
        (Filter.Eventually.of_forall u0) (Filter.Eventually.of_forall uM)] using hl
  simpa only [u, integral_add (fi _) (integrable_const C), integral_const,
    probReal_univ, one_smul, add_sub_cancel_right] using hlU.sub_const C

theorem measure_pi_nnreal_smul {E : Type*} [MeasurableSpace E] (n : ℕ)
    (P : Measure E) [IsFiniteMeasure P] (b : ℝ≥0) :
    Measure.pi (fun _ : Fin n => b • P) =
      ((b : ℝ≥0∞) ^ n) • Measure.pi (fun _ : Fin n => P) := by
  apply Measure.pi_eq
  intro t ht
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [Measure.coe_nnreal_smul_apply, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem tendsto_integral_pi_smul {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [TopologicalSpace.PseudoMetrizableSpace E]
    (n : ℕ) (P : ℝ → ProbabilityMeasure E) (P₀ : ProbabilityMeasure E)
    (b : ℝ → ℝ≥0) (b₀ : ℝ≥0) (hb₀ : b₀ ≠ 0)
    (hP : Tendsto P atTop (𝓝 P₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (f : (Fin n → E) → ℝ) (hf : Measurable f)
    (hfB : Bornology.IsBounded (Set.range f))
    (hfC : ∀ᵐ z ∂Measure.pi (fun _ : Fin n => b₀ • (P₀ : Measure E)), ContinuousAt f z) :
    Tendsto
      (fun x => ∫ z, f z ∂Measure.pi (fun _ : Fin n => b x • (P x : Measure E))) atTop
      (𝓝 (∫ z, f z ∂Measure.pi (fun _ : Fin n => b₀ • (P₀ : Measure E)))) := by
  have hw : Tendsto (fun x => ProbabilityMeasure.pi (fun _ : Fin n => P x)) atTop
      (𝓝 (ProbabilityMeasure.pi (fun _ : Fin n => P₀))) :=
    (ProbabilityMeasure.continuous_pi.tendsto _).comp (tendsto_pi_nhds.2 (fun _ => hP))
  have hc : ∀ᵐ z ∂Measure.pi (fun _ : Fin n => (P₀ : Measure E)), ContinuousAt f z := by
    rw [measure_pi_nnreal_smul] at hfC
    exact (Measure.ae_ennreal_smul_measure_iff
      (pow_ne_zero _ (by exact_mod_cast hb₀))).mp hfC
  have hw' := tendsto_integral_of_weak_convergence hw f hf hfB hc
  have hs := (((NNReal.continuous_coe.tendsto b₀).comp hb).pow n).mul hw'
  simpa only [measure_pi_nnreal_smul, integral_smul_measure, ENNReal.toReal_pow,
    ENNReal.coe_toReal, smul_eq_mul, Function.comp_def, ProbabilityMeasure.toMeasure_pi] using hs

open Classical in
theorem measure_pi_sum_dirac_eq {E α : Type*} [MeasurableSpace E] (n : ℕ)
    (Q : Finset α) (w : α → ℝ≥0) (u : α → E) :
    Measure.pi (fun _ : Fin n => (∑ s ∈ Q, w s • Measure.dirac (u s))) =
      ∑ r ∈ Fintype.piFinset (fun _ : Fin n => Q),
        (∏ j, w (r j)) • Measure.dirac (fun j => u (r j)) := by
  apply Measure.pi_eq
  intro t ht
  have htp : MeasurableSet (Set.univ.pi t) := MeasurableSet.univ_pi ht
  simp only [Measure.finsetSum_apply, Measure.coe_nnreal_smul_apply,
    Measure.dirac_apply' _ htp, Measure.dirac_apply' _ (ht _)]
  simp_rw [show (Set.univ : Set (Fin n)) = (Finset.univ : Finset (Fin n)) from (by ext; simp),
    Set.indicator_pi_one_apply]
  simp_rw [ENNReal.ofNNReal_finsetProd]
  have hp (z : Fin n → α) := Finset.prod_mul_distrib
    (s := (Finset.univ : Finset (Fin n)))
    (f := fun i : Fin n => (w (z i) : ℝ≥0∞)) (g := fun i => (t i).indicator 1 (u (z i)))
  simp_rw [← hp]
  exact Eq.symm (Finset.prod_univ_sum _
    (fun j : Fin n => fun z : α => (w z : ℝ≥0∞) * (t j).indicator 1 (u z)))

open Classical in
theorem integral_mix_pi {E α : Type*} [MeasurableSpace E]
    (n : ℕ) (Q : Finset α) (w : α → ℝ≥0) (u : α → E) (f : (Fin n → E) → ℝ)
    (hf : StronglyMeasurable f) :
    (∫ z, f z ∂Measure.pi (fun _ : Fin n => ∑ s ∈ Q, w s • Measure.dirac (u s))) =
    ∑ r ∈ Fintype.piFinset (fun _ : Fin n => Q),
      (∏ j, (w (r j) : ℝ)) * f (fun j => u (r j)) := by
  rw [measure_pi_sum_dirac_eq n Q, integral_finsetSum_measure]
  · simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, NNReal.coe_prod,
      integral_dirac' _ _ hf]
  · intro r _
    exact (integrable_dirac' hf (by finiteness)).smul_measure_nnreal

theorem harmonicConfigurationMass_map_fragmentBandMasses_eq_sum_dirac {m : ℕ}
    (a : Fin (m + 2) → ℝ) (W : ℕ) (R κ : ℝ) :
    ((harmonicConfigurationMass W R κ).map
      (fragmentBandMasses a) : Measure (Fin (m + 1) → ℝ)) =
      ∑ s ∈ (∏ p ∈ fragmentPrimes W R κ, p).divisors,
        ((Nat.totient s : ℝ)⁻¹).toNNReal •
          Measure.dirac (fragmentBandMasses a
            (primeLogConfiguration R s)) := by
  apply Measure.ext
  intro t ht
  rw [FiniteMeasure.toMeasure_map, Measure.map_apply
    (measurable_fragmentBandMasses a) ht]
  let atom (s : ℕ) : FiniteMeasure (FiniteMeasure ℝ) :=
    ⟨Measure.dirac (primeLogConfiguration R s), inferInstance⟩
  have ha (s : ℕ) :
      (((((s.totient : ℝ)⁻¹).toNNReal • atom s) : FiniteMeasure (FiniteMeasure ℝ)) :
        Measure (FiniteMeasure ℝ)) =
          ((s.totient : ℝ)⁻¹).toNNReal •
            Measure.dirac (primeLogConfiguration R s) := by
    rw [FiniteMeasure.toMeasure_smul]
    rfl
  change ((↑(∑ s ∈ (∏ p ∈ fragmentPrimes W R κ, p).divisors,
      ((s.totient : ℝ)⁻¹).toNNReal • atom s) : Measure (FiniteMeasure ℝ))
        (fragmentBandMasses a ⁻¹' t)) = _
  rw [FiniteMeasure.toMeasure_sum]
  simp_rw [Measure.finsetSum_apply, ha, Measure.coe_nnreal_smul_apply,
    Measure.dirac_apply' _ ((measurable_fragmentBandMasses a) ht),
    Measure.dirac_apply' _ ht]
  rfl

theorem fragmentNormalization_pos (H : Finset ℕ) (x R : ℝ) (hR : 1 < R) :
    0 < fragmentNormalization (presievingModulus H x) R := by
  have hw : 0 < presievingModulus H x := presieving_pos H x
  exact mul_pos (div_pos (by exact_mod_cast Nat.totient_pos.mpr hw)
    (by exact_mod_cast hw)) (Real.log_pos hR)

theorem tendsto_harmonic_pi_sum {m : ℕ}
    (H : Finset ℕ) (ρ κ : ℝ) (a : Fin (m + 2) → ℝ)
    (hρ : 0 < ρ) (hκ : 0 < κ) (ha : StrictMono a) (ha0 : a 0 = 0)
    (ha1 : a (Fin.last (m + 1)) = κ) (n : ℕ)
    (K : (Fin n → Fin (m + 1) → ℝ) → ℝ)
    (hK : Measurable K) (hKb : Bornology.IsBounded (Set.range K))
    (hKc : ∀ᵐ Y ∂Measure.pi (fun _ : Fin n =>
      ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * κ) •
        Measure.map (fragmentBandMasses a) (fragmentLaw κ)),
      ContinuousAt K Y) :
    let R : ℝ → ℝ := fun x => x ^ ρ
    let W := presievingModulus H
    let B : ℝ → ℝ := fun x => fragmentNormalization (W x) (R x)
    let q : ℝ → Finset ℕ := fun x =>
      (∏ p ∈ fragmentPrimes (W x) (R x) κ, p).divisors
    let u : ℝ → ℕ → Fin (m + 1) → ℝ := fun x s => fragmentBandMasses a
      (primeLogConfiguration (R x) s)
    Filter.Tendsto (fun x : ℝ => (B x ^ n)⁻¹ *
      ∑ r ∈ Fintype.piFinset (fun _ : Fin n => q x), (∏ j, (Nat.totient (r j) : ℝ)⁻¹) *
          K (fun j => u x (r j))) Filter.atTop
      (𝓝 (∫ Y, K Y ∂Measure.pi (fun _ : Fin n =>
        ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * κ) •
          Measure.map (fragmentBandMasses a) (fragmentLaw κ)))) := by
  classical
  intro R W B q u
  let P : ProbabilityMeasure (FiniteMeasure ℝ) :=
    ⟨fragmentLaw κ, fragmentLaw_isProbabilityMeasure κ⟩
  let L := P.toFiniteMeasure.map (fragmentBandMasses a)
  let P₀ := L.normalize
  let V : ℝ → FiniteMeasure (Fin (m + 1) → ℝ) := fun x =>
    (harmonicConfigurationMass (W x) (R x) κ).map (fragmentBandMasses a)
  let b : ℝ → ℝ≥0 := fun x =>
    (harmonicFragmentMass (W x) (R x) κ / B x).toNNReal
  let b₀ : ℝ≥0 := (Real.exp Real.eulerMascheroniConstant * κ).toNNReal
  have hL : P₀.toFiniteMeasure = L := by
    dsimp [P₀, L]
    rw [FiniteMeasure.normalize_map _ P.toFiniteMeasure_nonzero
      (measurable_fragmentBandMasses a),
      ProbabilityMeasure.toFiniteMeasure_normalize_eq_self]
    apply FiniteMeasure.toMeasure_injective
    rfl
  have hν : ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * κ) •
          Measure.map (fragmentBandMasses a) (fragmentLaw κ) =
        b₀ • (P₀ : Measure (Fin (m + 1) → ℝ)) := by
    have hP₀ : (P₀ : Measure (Fin (m + 1) → ℝ)) = (L : Measure (Fin (m + 1) → ℝ)) :=
      congrArg (fun z : FiniteMeasure (Fin (m + 1) → ℝ) => (z : Measure (Fin (m + 1) → ℝ))) hL
    rw [hP₀]
    change (ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * κ)) •
      (Measure.map (fragmentBandMasses a) (P : Measure _)) =
      (b₀ : ℝ≥0∞) • (Measure.map (fragmentBandMasses a) (P : Measure _))
    have hb : (b₀ : ℝ≥0∞) = ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * κ) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (mul_pos (Real.exp_pos _) hκ).le]
      congr 1
      apply Subtype.ext
      simp [b₀, Real.toNNReal_of_nonneg (mul_pos (Real.exp_pos _) hκ).le]
    rw [← hb]
  have hw := harmonic_fragment_band_vector_tendsto
    H ρ κ a hρ hκ ha ha0 ha1
  have hp : Tendsto (fun x => (V x).normalize) atTop (𝓝 P₀) := hw.fst_nhds
  have hb : Tendsto b atTop (𝓝 b₀) := tendsto_real_toNNReal
    (harmonic_fragment_normalizer_tendsto H ρ κ hρ hκ)
  have hb0 : b₀ ≠ 0 := by
    apply ne_of_gt
    exact Real.toNNReal_pos.mpr (mul_pos (Real.exp_pos _) hκ)
  rw [hν] at hKc ⊢
  have ht := tendsto_integral_pi_smul n (fun x => (V x).normalize) P₀ b b₀ hb0 hp hb K hK hKb hKc
  apply ht.congr'
  filter_upwards [(tendsto_rpow_atTop hρ).eventually_gt_atTop 1] with x hx
  have hB : 0 < B x := fragmentNormalization_pos H x (R x) hx
  have hVm : (V x).mass.toReal = harmonicFragmentMass (W x) (R x) κ := by
    dsimp [V]
    rw [FiniteMeasure.mass_map_of_aemeasurable _
        (measurable_fragmentBandMasses a).aemeasurable,
      harmonicConfigurationMass_mass]
  have heq : (b x) • ( (V x).normalize : Measure (Fin (m + 1) → ℝ)) =
      ((B x)⁻¹).toNNReal • (V x : Measure (Fin (m + 1) → ℝ)) := by
    have ht' := FiniteMeasure.inv_toNNReal_smul_eq_mass_div_smul_normalize (V x) (B x)
    apply Eq.symm
    have ht'' := congrArg (fun z : FiniteMeasure (Fin (m + 1) → ℝ) =>
      (z : Measure (Fin (m + 1) → ℝ))) ht'
    simpa only [FiniteMeasure.toMeasure_smul,
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, hVm, b]
      using ht''
  calc
    _ = (∫ z, K z ∂Measure.pi (fun _ : Fin n =>
      ((B x)⁻¹).toNNReal • (∑ s ∈ q x,
        ((Nat.totient s : ℝ)⁻¹).toNNReal • Measure.dirac (u x s)))) := by
      congr 2
      apply funext
      intro j
      rw [heq]
      rw [harmonicConfigurationMass_map_fragmentBandMasses_eq_sum_dirac]
    _ = _ := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [integral_mix_pi n _ _ _ K hK.stronglyMeasurable]
      simp only [NNReal.coe_mul, Real.coe_toNNReal _ (inv_nonneg.mpr hB.le),
        Real.coe_toNNReal _ (inv_nonneg.mpr (Nat.cast_nonneg _)), Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow, ← Finset.mul_sum,
        mul_assoc]

open Classical in
theorem exists_shared_prime_of_not_squarefree_prod {ι : Type*} [Fintype ι]
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (r : ι → ℕ)
    (hr : ∀ j, r j ∈ (∏ p ∈ S, p).divisors) (h : ¬ Squarefree (∏ j, r j)) :
    ∃ j k, j ≠ k ∧ ∃ p ∈ S, p ∣ r j ∧ p ∣ r k := by
  by_contra! hn
  apply h
  have hq : Squarefree (∏ p ∈ S, p) := squarefree_prime_prod S hS
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro j _ k _ hjk
    apply Nat.coprime_iff_isRelPrime.mp
    apply Nat.coprime_of_dvd
    intro p hp hj hk
    have hpd : p ∣ ∏ q ∈ S, q := dvd_trans hj (Nat.mem_divisors.mp (hr j)).1
    have hpS : p ∈ S := by
      rw [← Nat.primeFactors_prod hS]
      exact Nat.mem_primeFactors.mpr ⟨hp, hpd, hq.ne_zero⟩
    exact hn j k hjk p hpS hj hk
  · intro j _
    exact hq.squarefree_of_dvd (Nat.mem_divisors.mp (hr j)).1

theorem reciprocal_totient_product_sum_shared_prime_eq_div_sq {ι : Type*} [Fintype ι]
    [DecidableEq ι]
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (j k : ι) (hjk : j ≠ k)
    (p : ℕ) (hpS : p ∈ S) :
    let Q := (∏ p ∈ S, p).divisors
    let M : ℝ := ∑ s ∈ Q, (Nat.totient s : ℝ)⁻¹
    (∑ r ∈ Fintype.piFinset (fun _ : ι => Q),
      (∏ l, (Nat.totient (r l) : ℝ)⁻¹) *
        (if p ∣ r j ∧ p ∣ r k then 1 else 0)) = M ^ (Fintype.card ι) / (p : ℝ) ^ 2 := by
  classical
  intro Q M
  let A := ({j, k} : Finset ι)
  let u := fun l s => if l ∈ A then
      (Nat.totient s : ℝ)⁻¹ * (if p ∣ s then (1 : ℝ) else 0) else (Nat.totient s : ℝ)⁻¹
  have hu (l : ι) (s : ℕ) : u l s =
      (Nat.totient s : ℝ)⁻¹ * (if l ∈ A → p ∣ s then 1 else 0) := by
    by_cases hl : l ∈ A <;> simp [u, hl]
  have hv (r : ι → ℕ) : (∏ l, u l (r l)) = (∏ l, (Nat.totient (r l) : ℝ)⁻¹) *
      (if p ∣ r j ∧ p ∣ r k then 1 else 0) := by
    simp only [hu, Finset.prod_mul_distrib, Fintype.prod_boole]
    simp [A, or_imp, forall_and]
  simp_rw [← hv]
  rw [Finset.sum_prod_piFinset]
  have hs (l : ι) : (∑ d ∈ Q, u l d) = M * (if l ∈ A then (p : ℝ)⁻¹ else 1) := by
    by_cases hl : l ∈ A
    · simp only [u, hl, ↓reduceIte, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter, marked_reciprocal_totient_sum S hS hpS]
      simp only [M, Q, div_eq_mul_inv]
    · simp [u, hl, M]
  simp_rw [hs, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [Finset.prod_ite_mem_eq]
  simp [A, hjk, pow_two, div_eq_mul_inv, mul_inv_rev]

theorem bad_configuration_indicator_le_shared_prime_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ℕ) (ok : (ι → ℕ) → Prop) [DecidablePred ok]
    (hwit : ∀ r, (∀ j, r j ∈ (∏ p ∈ S, p).divisors) → ¬ ok r →
      ∃ j k, j ≠ k ∧ ∃ p ∈ S, p ∣ r j ∧ p ∣ r k)
    (r : ι → ℕ) (hr : r ∈ Fintype.piFinset (fun _ : ι => (∏ p ∈ S, p).divisors)) :
    (if ok r then (0 : ℝ) else 1) ≤
      ∑ j, ∑ k ∈ Finset.univ.filter (fun k : ι => j ≠ k),
        ∑ p ∈ S, (if p ∣ r j ∧ p ∣ r k then (1 : ℝ) else 0) := by
  classical
  have non (j k) (p) : 0 ≤ (if p ∣ r j ∧ p ∣ r k then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  by_cases hh : ok r
  · simp only [ite_eq_left hh]
    exact Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ =>
      Finset.sum_nonneg (fun p _ => non j k p)))
  · rw [ite_eq_right hh]
    obtain ⟨j,k,hne,p,hpS,hj,hk⟩ := hwit r (Fintype.mem_piFinset.mp hr) hh
    calc
      (1 : ℝ) = (if p ∣ r j ∧ p ∣ r k then (1 : ℝ) else 0) := (ite_eq_left ⟨hj,hk⟩).symm
      _ ≤ ∑ p ∈ S, if p ∣ r j ∧ p ∣ r k then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun z : ℕ => if z ∣ r j ∧ z ∣ r k then (1 : ℝ) else 0)
          (fun _ _ => non j k _) hpS
      _ ≤ ∑ k ∈ Finset.univ.filter (fun k : ι => j ≠ k),
          ∑ p ∈ S, if p ∣ r j ∧ p ∣ r k then (1 : ℝ) else 0 := Finset.single_le_sum
            (f := fun b => ∑ p ∈ S, if p ∣ r j ∧ p ∣ r b then (1 : ℝ) else 0)
            (by intro b _; exact Finset.sum_nonneg (fun p _ => non j b p))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
      _ ≤ ∑ j, ∑ k ∈ Finset.univ.filter (fun k : ι => j ≠ k),
          ∑ p ∈ S, if p ∣ r j ∧ p ∣ r k then (1 : ℝ) else 0 := Finset.single_le_sum
            (f := fun b => ∑ k ∈ Finset.univ.filter (fun k : ι => b ≠ k),
              ∑ p ∈ S, if p ∣ r b ∧ p ∣ r k then (1 : ℝ) else 0)
            (by intro b _; exact Finset.sum_nonneg (fun k _ => Finset.sum_nonneg
                (fun p _ => non b k p))) (Finset.mem_univ j)

theorem sum_shared_prime_weights_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    let Q := (∏ p ∈ S, p).divisors
    let T := Fintype.piFinset (fun _ : ι => Q)
    let M := (∑ s ∈ Q, (Nat.totient s : ℝ)⁻¹)
    (∑ r ∈ T, (∏ l, (Nat.totient (r l) : ℝ)⁻¹) *
      (∑ j, ∑ k ∈ Finset.univ.filter (fun k : ι => j ≠ k), ∑ p ∈ S,
        (if p ∣ r j ∧ p ∣ r k then (1 : ℝ) else 0))) ≤
      (Fintype.card ι : ℝ) ^ 2 * M ^ (Fintype.card ι) * (∑ p ∈ S, 1 / (p : ℝ) ^ 2) := by
  classical
  intro Q T M
  have h0 : 0 ≤ M := Finset.sum_nonneg fun s _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  calc
    _ = ∑ j, ∑ k ∈ Finset.univ.filter (fun k : ι => j ≠ k), ∑ p ∈ S,
        ∑ r ∈ T, (∏ l, (Nat.totient (r l) : ℝ)⁻¹) *
          (if p ∣ r j ∧ p ∣ r k then (1 : ℝ) else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      funext j
      rw [Finset.sum_comm]
      congr 1
      funext k
      rw [Finset.sum_comm]
    _ = ∑ j, ∑ k ∈ Finset.univ.filter (fun k : ι => j ≠ k), ∑ p ∈ S,
        M ^ (Fintype.card ι) / (p : ℝ) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro p hp
      exact reciprocal_totient_product_sum_shared_prime_eq_div_sq S hS j k
        (Finset.mem_filter.mp hk).2 p hp
    _ ≤ ∑ j : ι, ∑ _k : ι, ∑ p ∈ S, M ^ (Fintype.card ι) / (p : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun k : ι => j ≠ k) Finset.univ)
        (by intro k _ _; exact Finset.sum_nonneg (fun p _ =>
          div_nonneg (pow_nonneg h0 _) (sq_nonneg _)))
    _ = _ := by simp [div_eq_mul_inv, ← Finset.mul_sum, pow_two]; ring

theorem harmonic_restriction_error_le_shared_prime_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (ok : (ι → ℕ) → Prop) [DecidablePred ok]
    (hwit : ∀ r, (∀ j, r j ∈ (∏ p ∈ S, p).divisors) → ¬ ok r →
      ∃ j k, j ≠ k ∧ ∃ p ∈ S, p ∣ r j ∧ p ∣ r k)
    (f : (ι → ℕ) → ℝ) (C : ℝ) (hf : ∀ r, ‖f r‖ ≤ C) :
    let Q := (∏ p ∈ S, p).divisors
    let T := Fintype.piFinset (fun _ : ι => Q)
    let M := (∑ s ∈ Q, (Nat.totient s : ℝ)⁻¹)
    ‖(∑ r ∈ T, (∏ j, (Nat.totient (r j) : ℝ)⁻¹) * (if ok r then f r else 0)) -
      (∑ r ∈ T, (∏ j, (Nat.totient (r j) : ℝ)⁻¹) * f r)‖ ≤
      C * (Fintype.card ι : ℝ) ^ 2 * M ^ (Fintype.card ι) * ∑ p ∈ S, 1 / (p : ℝ) ^ 2 := by
  classical
  intro Q T M
  have C0 : 0 ≤ C := (norm_nonneg (f (fun _ => 1))).trans (hf _)
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ r ∈ T, ‖(∏ j, (Nat.totient (r j) : ℝ)⁻¹) * (if ok r then f r else 0) -
          (∏ j, (Nat.totient (r j) : ℝ)⁻¹) * f r‖ := norm_sum_le _ _
    _ ≤ C * (∑ r ∈ T, (∏ l, (Nat.totient (r l) : ℝ)⁻¹) *
        (∑ j, ∑ k ∈ Finset.univ.filter (fun k : ι => j ≠ k),
          ∑ p ∈ S, (if p ∣ r j ∧ p ∣ r k then (1 : ℝ) else 0))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro r hr
      have hp : 0 ≤ ∏ j, (Nat.totient (r j) : ℝ)⁻¹ := Finset.prod_nonneg
        (fun j _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      by_cases hgood : ok r
      · simp only [ite_eq_left hgood, sub_self, norm_zero]
        apply mul_nonneg C0
        apply mul_nonneg hp
        apply Finset.sum_nonneg; intro j hj
        apply Finset.sum_nonneg; intro k hk
        exact Finset.sum_nonneg (fun p _ => by split_ifs <;> norm_num)
      · simp only [ite_eq_right hgood, mul_zero, zero_sub, norm_neg, norm_mul]
        rw [Real.norm_eq_abs, abs_of_nonneg hp]
        calc
          _ ≤ (∏ j, (Nat.totient (r j) : ℝ)⁻¹) * C := by gcongr; exact hf r
          _ = C * (∏ j, (Nat.totient (r j) : ℝ)⁻¹) * 1 := by ring
          _ ≤ _ := by
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
              (by simpa only [ite_eq_right hgood] using
                bad_configuration_indicator_le_shared_prime_count S ok hwit r hr)
                (mul_nonneg C0 hp)
    _ ≤ _ := by
      have hz := mul_le_mul_of_nonneg_left (sum_shared_prime_weights_le (ι := ι) S hS) C0
      simpa only [T, Q, M, mul_assoc] using hz

theorem fragmentPrimes_sum_inv_sq_le_presieved_prime_tail (H : Finset ℕ) (x R κ : ℝ) :
    (∑ p ∈ fragmentPrimes (presievingModulus H x)
        R κ, 1 / (p : ℝ) ^ 2) ≤
      ∑' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ presievingModulus H x
        then 1 / (p : ℝ) ^ 2 else 0 := by
  classical
  let g : ℕ → ℝ := fun p => if Nat.Prime p ∧
      ¬ p ∣ presievingModulus H x then 1/(p : ℝ) ^ 2 else 0
  have hsum : Summable (fun p : ℕ => 1 / (p : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hg : Summable g := Summable.of_nonneg_of_le
    (fun _ => by dsimp [g]; split_ifs <;> positivity)
    (fun p => by dsimp [g]; split_ifs <;> simp)
    hsum
  calc
    _ = ∑ p ∈ fragmentPrimes (presievingModulus H x)
        R κ, g p := by
      apply Finset.sum_congr rfl
      intro p hp
      have h := Finset.mem_filter.mp hp
      simp [g, Nat.prime_of_mem_primesLE h.1, h.2]
    _ ≤ _ := hg.sum_le_tsum _ fun p _ => by dsimp [g]; split_ifs <;> positivity

open Classical in
theorem normalized_harmonic_restriction_error_le {n : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (ok : (Fin n → ℕ) → Prop) [DecidablePred ok]
    (hok : ∀ r, (∀ j, r j ∈ (∏ p ∈ S, p).divisors) → ¬ ok r →
      ∃ j k, j ≠ k ∧ ∃ p ∈ S, p ∣ r j ∧ p ∣ r k)
    (K : (Fin n → ℕ) → ℝ) (C : ℝ) (hK : ∀ r, ‖K r‖ ≤ C)
    (B : ℝ) (hB : 0 < B) :
    ‖(B ^ n)⁻¹ * (∑ r ∈ Fintype.piFinset (fun _ : Fin n => (∏ p ∈ S, p).divisors),
      (∏ j, (Nat.totient (r j) : ℝ)⁻¹) * (if ok r then K r else 0)) -
     (B ^ n)⁻¹ * (∑ r ∈ Fintype.piFinset (fun _ : Fin n => (∏ p ∈ S, p).divisors),
      (∏ j, (Nat.totient (r j) : ℝ)⁻¹) * K r)‖ ≤
      (B ^ n)⁻¹ * (C * (Fintype.card (Fin n) : ℝ) ^ 2 *
        ((∑ d ∈ (∏ p ∈ S, p).divisors, (d.totient : ℝ)⁻¹)) ^ n *
        ∑ p ∈ S, 1/(p : ℝ) ^ 2) := by
  rw [← mul_sub, norm_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hB.le _))]
  classical
  exact mul_le_mul_of_nonneg_left (by simpa only [Fintype.card_fin] using
    (harmonic_restriction_error_le_shared_prime_tail (ι := Fin n) S hS ok hok K C hK))
    (inv_nonneg.mpr (pow_nonneg hB.le _))

/--
The harmonic product-sum limit is unchanged by a restriction whose excluded configurations must
share a prime factor between distinct coordinates.
-/
theorem tendsto_restricted_harmonic_pi_sum {m n : ℕ}
    (Hs : Finset ℕ) (ρ κ : ℝ) (a : Fin (m + 2) → ℝ)
    (hρ : 0 < ρ) (hκ : 0 < κ) (ha : StrictMono a) (ha0 : a 0 = 0)
    (ha1 : a (Fin.last (m + 1)) = κ)
    (ok : (Fin n → ℕ) → Prop) [DecidablePred ok]
    (hok : ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) →
      ∀ r, (∀ j, r j ∈ (∏ p ∈ S, p).divisors) → ¬ ok r →
        ∃ j k, j ≠ k ∧ ∃ p ∈ S, p ∣ r j ∧ p ∣ r k)
    (K : (Fin n → Fin (m + 1) → ℝ) → ℝ)
    (hK : Measurable K) (hKb : Bornology.IsBounded (Set.range K))
    (hKc : ∀ᵐ Y ∂Measure.pi (fun _ : Fin n =>
      ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * κ) •
        Measure.map (fragmentBandMasses a) (fragmentLaw κ)),
      ContinuousAt K Y) :
    let R : ℝ → ℝ := fun x => x ^ ρ
    let W := presievingModulus Hs
    let B : ℝ → ℝ := fun x => fragmentNormalization (W x) (R x)
    let q : ℝ → Finset ℕ := fun x =>
      (∏ p ∈ fragmentPrimes (W x) (R x) κ, p).divisors
    let u : ℝ → ℕ → Fin (m + 1) → ℝ := fun x s => fragmentBandMasses a
      (primeLogConfiguration (R x) s)
    Filter.Tendsto (fun x : ℝ => (B x ^ n)⁻¹ *
      ∑ r ∈ Fintype.piFinset (fun _ : Fin n => q x), (∏ j, (Nat.totient (r j) : ℝ)⁻¹) *
        (if ok r then K (fun j => u x (r j)) else 0)) Filter.atTop
      (𝓝 (∫ Y, K Y ∂Measure.pi (fun _ : Fin n =>
        ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * κ) •
          Measure.map (fragmentBandMasses a) (fragmentLaw κ)))) := by
  classical
  intro R W B q u
  obtain ⟨C, Cpos, hC⟩ := hKb.exists_pos_norm_le
  let good := fun x : ℝ => (B x ^ n)⁻¹ *
    ∑ r ∈ Fintype.piFinset (fun _ : Fin n => q x), (∏ j, (Nat.totient (r j) : ℝ)⁻¹) *
      (if ok r then K (fun j => u x (r j)) else 0)
  let full := fun x : ℝ => (B x ^ n)⁻¹ *
    ∑ r ∈ Fintype.piFinset (fun _ : Fin n => q x), (∏ j, (Nat.totient (r j) : ℝ)⁻¹) *
       K (fun j => u x (r j))
  have hfull : Tendsto full atTop
      (𝓝 (∫ Y, K Y ∂Measure.pi (fun _ : Fin n =>
        ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * κ) •
          Measure.map (fragmentBandMasses a) (fragmentLaw κ)))) :=
    tendsto_harmonic_pi_sum Hs ρ κ a hρ hκ ha ha0 ha1 n K hK hKb hKc
  let M := fun x => harmonicFragmentMass (W x) (R x) κ
  let tail := fun x => ∑' p : ℕ,
      if Nat.Prime p ∧ ¬ p ∣ W x then 1/(p : ℝ) ^ 2 else 0
  let err := fun x => C * (Fintype.card (Fin n) : ℝ) ^ 2 * (M x / B x) ^ n * tail x
  have ht : Tendsto err atTop (𝓝 0) := by
    have h := ((harmonic_fragment_normalizer_tendsto
      Hs ρ κ hρ hκ).pow n).const_mul (C * (Fintype.card (Fin n) : ℝ) ^ 2)
    simpa only [err, M, W, R, B, mul_zero] using
      h.mul (presieved_prime_square_tail_tendsto Hs)
  have hd : ∀ᶠ x : ℝ in atTop, ‖good x - full x‖ ≤ err x := by
    filter_upwards [(tendsto_rpow_atTop hρ).eventually_gt_atTop 1] with x hx
    have hB := fragmentNormalization_pos Hs x (R x) hx
    let S := fragmentPrimes (W x) (R x) κ
    have hS : ∀ p ∈ S, Nat.Prime p := fun p hp =>
      Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
    have hpnt := normalized_harmonic_restriction_error_le S hS ok (hok S hS)
      (fun r => K fun j => u x (r j)) C (fun r => hC _ ⟨_, rfl⟩) (B x) hB
    change ‖good x - full x‖ ≤ _
    have ht' : (∑ p ∈ S, 1/(p : ℝ) ^ 2) ≤ tail x :=
    fragmentPrimes_sum_inv_sq_le_presieved_prime_tail Hs x (R x) κ
    have MM : 0 ≤ M x := Finset.sum_nonneg (fun s _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    calc
      _ ≤ (B x ^ n)⁻¹ * (C * (Fintype.card (Fin n) : ℝ) ^ 2 * M x ^ n *
              ∑ p ∈ S, 1/(p : ℝ) ^ 2) := hpnt
      _ ≤ (B x ^ n)⁻¹ * (C * (Fintype.card (Fin n) : ℝ) ^ 2 * M x ^ n * tail x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht'
          (mul_nonneg (mul_nonneg Cpos.le (sq_nonneg _)) (pow_nonneg MM n)))
          (inv_nonneg.mpr (pow_nonneg hB.le n))
      _ = err x := by simp only [err, div_pow]; ring
  have hz : Tendsto (fun x => good x - full x) atTop (𝓝 0) := squeeze_zero_norm' hd ht
  simpa [good, sub_add_cancel] using hz.add hfull

theorem sum_pi_snoc {n : ℕ} (Q : Finset ℕ) (f : (Fin (n + 1) → ℕ) → ℝ) :
    (∑ u ∈ Fintype.piFinset (fun _ : Fin (n + 1) => Q), f u) =
      ∑ r ∈ Fintype.piFinset (fun _ : Fin n => Q), ∑ s ∈ Q, f (Fin.snoc r s) := by
  classical
  have hf : Fintype.piFinset (fun _ : Fin (n + 1) => Q) =
      { r ∈ Fintype.piFinset (fun _ : Fin (n + 1) => Q) | True } := by simp
  rw [hf, Finset.filter_piFinset_eq_map_snocEquiv
    (fun _ : Fin (n + 1) => Q) (fun _ => True)]
  simp only [Finset.filter_true, Finset.sum_map, Finset.sum_product]
  rw [Finset.sum_comm]
  change (∑ x ∈ Fintype.piFinset (fun _ : Fin n => Q), ∑ s ∈ Q, f (Fin.snoc x s)) = _
  rfl

theorem squarefree_prod_of_squarefree_mul_prod {n : ℕ} (r : Fin n → ℕ) (s : ℕ) :
    Squarefree (s * ∏ j, r j) → Squarefree (∏ j, r j) := fun h =>
  h.squarefree_of_dvd (dvd_mul_left _ _)

open Classical in
theorem harmonic_sum_snoc_insertNth {n : ℕ} {E : Type*} (Q : Finset ℕ) (i : Fin (n + 1))
    (u : ℕ → E) (G : (Fin n → E) → ℝ) (F : (Fin (n + 1) → E) → ℝ) :
    (∑ t ∈ Fintype.piFinset (fun _ : Fin (n + 1) => Q),
      (∏ j, (Nat.totient (t j) : ℝ)⁻¹) *
        (if Squarefree (∏ j, t j) then G (fun j => u (t j.castSucc)) *
            F (fun l => u (i.insertNth (α := fun _ => ℕ) (t (Fin.last n))
              (Fin.init t) l)) else 0)) =
    ∑ r ∈ Fintype.piFinset (fun _ : Fin n => Q),
      (∏ j, (Nat.totient (r j) : ℝ)⁻¹) *
        (if Squarefree (∏ j, r j) then G (fun j => u (r j)) else 0) *
          ∑ a ∈ Q, (a.totient : ℝ)⁻¹ *
            (if Squarefree (a * ∏ j, r j) then
              F (fun l => u (i.insertNth (α := fun _ => ℕ) a r l)) else 0) := by
  rw [sum_pi_snoc Q]
  simp only [Fin.prod_snoc, Fin.init_snoc, Fin.snoc_castSucc, Fin.snoc_last]
  apply Finset.sum_congr rfl
  intro r _
  have hprod (b : ℕ) : (∏ j, (Nat.totient (Fin.snoc (α := fun _ => ℕ) r b j) : ℝ)⁻¹) =
      (∏ j, (Nat.totient (r j) : ℝ)⁻¹) * (Nat.totient b : ℝ)⁻¹ := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [hprod]
  by_cases h : Squarefree (b * ∏ j, r j)
  · have hr : Squarefree (∏ j, r j) := squarefree_prod_of_squarefree_mul_prod r b h
    simp only [hr, h, mul_comm (∏ j : Fin n, r j) b, ite_true]
    ring
  · have h' : ¬ Squarefree ((∏ j, r j) * b) := by simpa [mul_comm] using h
    by_cases hr : Squarefree (∏ j, r j) <;> simp [h, h', hr]

open Classical in
theorem harmonic_sum_snoc_snoc_insertNth {n : ℕ} {E : Type*} (Q : Finset ℕ) (i : Fin (n + 1))
    (u : ℕ → E) (F F' : (Fin (n + 1) → E) → ℝ) :
    (∑ v ∈ Fintype.piFinset (fun _ : Fin (n + 1 + 1) => Q),
      (∏ j, (Nat.totient (v j) : ℝ)⁻¹) *
        (if Squarefree (∏ j : Fin (n + 1), v j.castSucc) ∧
              Squarefree ((∏ j : Fin n, v j.castSucc.castSucc) * v (Fin.last (n + 1))) then
           F (fun l => u (i.insertNth (α := fun _ => ℕ) (v (Fin.last n).castSucc)
              (Fin.init (Fin.init v)) l)) *
           F' (fun l => u (i.insertNth (α := fun _ => ℕ) (v (Fin.last (n + 1)))
               (Fin.init (Fin.init v)) l)) else 0)) =
    ∑ r ∈ Fintype.piFinset (fun _ : Fin n => Q), (∏ j, (Nat.totient (r j) : ℝ)⁻¹) *
      (∑ a ∈ Q, (a.totient : ℝ)⁻¹ *
          (if Squarefree (a * ∏ j, r j) then
              F (fun l => u (i.insertNth (α := fun _ => ℕ) a r l)) else 0)) *
      (∑ b ∈ Q, (b.totient : ℝ)⁻¹ *
          (if Squarefree (b * ∏ j, r j) then
            F' (fun l => u (i.insertNth (α := fun _ => ℕ) b r l)) else 0)) := by
  rw [sum_pi_snoc Q]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.init_snoc]
  rw [sum_pi_snoc Q]
  simp only [Fin.prod_snoc, Fin.snoc_castSucc, Fin.snoc_last, Fin.init_snoc]
  apply Finset.sum_congr rfl
  intro r _
  have hprod (a b : ℕ) : (∏ j, (Nat.totient (Fin.snoc (α := fun _ => ℕ)
        (Fin.snoc (α := fun _ => ℕ) r a) b j) : ℝ)⁻¹) =
      ((∏ j, (Nat.totient (r j) : ℝ)⁻¹) * (a.totient : ℝ)⁻¹) * (b.totient : ℝ)⁻¹ := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  simp_rw [hprod]
  rw [mul_assoc, Finset.mul_sum]
  conv_rhs =>
    rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  by_cases h : Squarefree (b * ∏ j, r j) <;> by_cases h' : Squarefree (c * ∏ j, r j) <;>
    simp only [h, h', mul_comm (∏ j : Fin n, r j), ite_true, ite_false,
      and_true, and_false] <;> ring
theorem measurePreserving_insertNth {E : Type*} [MeasurableSpace E] {n : ℕ}
    (μ : Measure E) [SigmaFinite μ] (i : Fin (n + 1)) :
    MeasurePreserving (fun p : (Fin n → E) × E => i.insertNth p.2 p.1)
      ((Measure.pi (fun _ : Fin n => μ)).prod μ) (Measure.pi (fun _ : Fin (n + 1) => μ)) := by
  convert ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i).symm).comp
    (Measure.measurePreserving_swap (μ := Measure.pi (fun _ : Fin n => μ)) (ν := μ)) using 1
  ext p j
  rfl

theorem measurePreserving_init_last {E : Type*} [MeasurableSpace E] {n : ℕ}
    (μ : Measure E) [SigmaFinite μ] :
    MeasurePreserving (fun v : Fin (n + 1) → E => (Fin.init v, v (Fin.last n)))
      (Measure.pi (fun _ : Fin (n + 1) => μ)) ((Measure.pi (fun _ : Fin n => μ)).prod μ) := by
  convert (Measure.measurePreserving_swap (μ := μ) (ν := Measure.pi (fun _ : Fin n => μ))).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) (Fin.last n)) using 1
  ext v
  · simp [MeasurableEquiv.piFinSuccAbove,
      Fin.insertNthEquiv, Fin.init]
  · rfl

theorem exists_shared_prime_of_not_squarefree_overlapping_products {n : ℕ}
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (v : Fin (n + 1 + 1) → ℕ) (hv : ∀ j : Fin (n + 1 + 1), v j ∈ (∏ p ∈ S, p).divisors)
    (hbad : ¬ (Squarefree (∏ j : Fin (n + 1), v j.castSucc) ∧
          Squarefree ((∏ j : Fin n, v j.castSucc.castSucc) * v (Fin.last (n + 1))))) :
      ∃ j k, j ≠ k ∧ ∃ p ∈ S, p ∣ v j ∧ p ∣ v k := by
  classical
  rcases not_and_or.mp hbad with h | h
  · obtain ⟨j, k, hne, p, hp, hj, hk⟩ :=
      exists_shared_prime_of_not_squarefree_prod S hS
        (fun j : Fin (n + 1) => v j.castSucc) (fun j => hv _) h
    exact ⟨j.castSucc, k.castSucc, Fin.castSucc_inj.ne.mpr hne, p, hp, hj, hk⟩
  · let e : Fin (n + 1) → Fin (n + 1 + 1) := (Fin.castSucc (Fin.last n)).succAbove
    have heq (j : Fin (n + 1)) : v (e j) = Fin.snoc (α := fun _ => ℕ)
        (fun b : Fin n => v b.castSucc.castSucc) (v (Fin.last (n + 1))) j := by
      cases j using Fin.lastCases with
      | last =>
        change v ((Fin.last n).castSucc.succAbove (Fin.last n)) = _
        rw [Fin.succAbove_castSucc_self, Fin.snoc_last]
        rfl
      | cast j =>
        simp only [Fin.snoc_castSucc]
        change v ((Fin.last n).castSucc.succAbove j.castSucc) = v j.castSucc.castSucc
        rw [Fin.succAbove_castSucc_of_lt (Fin.last n) j.castSucc (Fin.castSucc_lt_last j)]
    obtain ⟨j, k, hjk, p, hp, hj, hk⟩ := exists_shared_prime_of_not_squarefree_prod S hS
      (Fin.snoc (α := fun _ => ℕ) (fun b : Fin n => v b.castSucc.castSucc) (v (Fin.last (n + 1))))
      (fun j => by rw [← heq]; exact hv _)
      (by simpa only [Fin.prod_snoc] using h)
    exact ⟨e j, e k, Fin.succAbove_right_injective.ne hjk, p, hp,
      by rwa [← heq] at hj, by rwa [← heq] at hk⟩

theorem integrable_of_measurable_of_bounded_range {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] (f : E → ℝ) (hf : Measurable f)
    (hb : Bornology.IsBounded (Set.range f)) : Integrable f μ := by
  obtain ⟨C, _, hC⟩ := hb.exists_pos_norm_le
  exact Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall
    (fun t => hC _ ⟨t, rfl⟩))

theorem isBounded_range_mul_comp {D A A' : Type*} {f : A → ℝ} {g : A' → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) (hg : Bornology.IsBounded (Set.range g))
    (u : D → A) (v : D → A') :
    Bornology.IsBounded (Set.range (fun x => f (u x) * g (v x))) := by
  apply (isBounded_mul hf hg).subset
  rintro _ ⟨x, rfl⟩
  exact ⟨_, ⟨u x, rfl⟩, _, ⟨v x, rfl⟩, rfl⟩

theorem integral_product_of_sums_with_marginals {Y E : Type*} [MeasurableSpace Y]
    [MeasurableSpace E]
    (η : Measure Y) (ν : Measure E) [SFinite η] [SFinite ν]
    (g g' : Y → ℝ) (f f' : Y × E → ℝ)
    (ig : Integrable (fun y => g y * g' y) η)
    (ih : Integrable (fun p : Y × E => g p.1 * f' p) (η.prod ν))
    (ih' : Integrable (fun p : Y × E => f p * g' p.1) (η.prod ν))
    (ihh : Integrable (fun p : (Y × E) × E => f p.1 * f' (p.1.1,p.2))
      ((η.prod ν).prod ν)) :
    (∫ y, (g y + ∫ t, f (y,t) ∂ν) * (g' y + ∫ t, f' (y,t) ∂ν) ∂η) =
      (∫ y, g y * g' y ∂η) +
        (∫ p : Y × E, g p.1 * f' p ∂η.prod ν) +
        (∫ p : Y × E, f p * g' p.1 ∂η.prod ν) +
        ∫ p : (Y × E) × E, f p.1 * f' (p.1.1,p.2) ∂(η.prod ν).prod ν := by
  have eqgp : (∫ p : Y × E, g p.1 * f' p ∂η.prod ν) =
      (∫ r, g r * (∫ t, f' (r, t) ∂ν) ∂η) := by
    rw [integral_prod _ ih]
    simp only [integral_const_mul]
  have eqpg : (∫ p : Y × E, f p * g' p.1 ∂η.prod ν) =
      (∫ r, (∫ t, f (r, t) ∂ν) * g' r ∂η) := by
    rw [integral_prod _ ih']
    simp only [integral_mul_const]
  have aux (p : Y × E) : (∫ t, f p * f' (p.1,t) ∂ν) = f p * (∫ t, f' (p.1,t) ∂ν) :=
    integral_const_mul _ _
  have ep : Integrable (fun p : Y × E => f p * (∫ t, f' (p.1,t) ∂ν)) (η.prod ν) := by
    convert ihh.integral_prod_left using 1
    exact (funext aux).symm
  have eqpp : (∫ p : (Y × E) × E, f p.1 * f' (p.1.1,p.2) ∂(η.prod ν).prod ν) =
      ∫ r, (∫ s, f (r, s) ∂ν) * (∫ t, f' (r, t) ∂ν) ∂η := by
    rw [integral_prod _ ihh, integral_congr_ae (.of_forall aux), integral_prod _ ep]
    simp only [integral_mul_const]
  have ieqgp := ih.integral_prod_left
  have ieqpg := ih'.integral_prod_left
  simp only [integral_const_mul] at ieqgp
  simp only [integral_mul_const] at ieqpg
  have ieqpp := ep.integral_prod_left
  simp only [integral_mul_const] at ieqpp
  rw [eqgp, eqpg, eqpp]
  calc
    _ = (∫ y, (g y * g' y + g y * (∫ t, f' (y, t) ∂ν)) +
        ((∫ t, f (y, t) ∂ν) * g' y + (∫ s, f (y, s) ∂ν) * (∫ t, f' (y, t) ∂ν)) ∂η) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by ring)
    _ = _ := by
      simpa only [Pi.add_apply, integral_add ig ieqgp, integral_add ieqpg ieqpp,
        add_assoc] using integral_add (ig.add ieqgp) (ieqpg.add ieqpp)

theorem insertNth_comp {α β : Type*} {n : ℕ} (i : Fin (n + 1))
    (U : α → β) (x : α) (f : Fin n → α) :
    i.insertNth (α := fun _ => β) (U x) (fun j => U (f j)) =
      (fun j => U (i.insertNth (α := fun _ => α) x f j)) := by
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · rw [Fin.insertNth_apply_same]
  · ext j
    simp [Fin.removeNth]
theorem measurable_bounded_ae_continuous_insertNth_product {m n : ℕ}
    (ν : Measure (Fin (m + 1) → ℝ)) [IsFiniteMeasure ν] (i : Fin (n + 1))
    (F F' : (Fin (n + 1) → Fin (m + 1) → ℝ) → ℝ)
    (hF : Measurable F) (hF' : Measurable F')
    (hbF : Bornology.IsBounded (Set.range F)) (hbF' : Bornology.IsBounded (Set.range F'))
    (cF : ∀ᵐ X ∂Measure.pi (fun _ : Fin (n + 1) => ν), ContinuousAt F X)
    (cF' : ∀ᵐ X ∂Measure.pi (fun _ : Fin (n + 1) => ν), ContinuousAt F' X) :
    let g := fun v => F (i.insertNth (v (Fin.last n).castSucc) (Fin.init (Fin.init v))) *
              F' (i.insertNth (v (Fin.last (n + 1))) (Fin.init (Fin.init v)))
    Measurable g ∧ Bornology.IsBounded (Set.range g) ∧
      ∀ᵐ v ∂Measure.pi (fun _ : Fin (n + 1 + 1) => ν), ContinuousAt g v := by
  intro g
  let E := Fin (m + 1) → ℝ
  let Y := Fin n → E
  let η := Measure.pi (fun _ : Fin (n + 1) => ν)
  let η0 := Measure.pi (fun _ : Fin n => ν)
  let J : Y × E → (Fin (n + 1) → E) := fun p => i.insertNth p.2 p.1
  have jmeas : Measurable J := by dsimp [J]; fun_prop
  have jc : Continuous J := by dsimp [J]; fun_prop
  have jp : MeasurePreserving J ((Measure.pi (fun _ : Fin n => ν)).prod ν) η :=
    measurePreserving_insertNth ν i
  let d2 : (Fin (n + 1 + 1) → E) → (Y × E) × E := fun x =>
     ((Fin.init (Fin.init x), x (Fin.last n).castSucc), x (Fin.last (n + 1)))
  have d2m : Measurable d2 := by dsimp [d2]; fun_prop
  have d2c : Continuous d2 := by dsimp [d2]; fun_prop
  have d2p : MeasurePreserving d2 (Measure.pi (fun _ : Fin (n + 1 + 1) => ν))
      ((η0.prod ν).prod ν) := by
    convert ((measurePreserving_init_last (n := n) ν).prod (MeasurePreserving.id ν)).comp
      (measurePreserving_init_last (n := (n + 1)) ν) using 1
    rfl
  let sk : (Y × E) × E → Y × E := fun q => (q.1.1, q.2)
  have skC : Continuous sk := by dsimp [sk]; fun_prop
  have skM : Measurable sk := by dsimp [sk]; fun_prop
  have skp : MeasureTheory.QuasiMeasurePreserving sk ((η0.prod ν).prod ν) (η0.prod ν) := by
    convert (MeasureTheory.QuasiMeasurePreserving.prodMap
        (Measure.quasiMeasurePreserving_fst (μ := η0) (ν := ν))
        (MeasureTheory.QuasiMeasurePreserving.id ν)) using 1
    rfl
  let pp : (Y × E) × E → ℝ := fun q => F (J q.1) * F' (J (sk q))
  have ppm : Measurable pp := (hF.comp (jmeas.comp measurable_fst)).mul
    (hF'.comp (jmeas.comp skM))
  have ppb := isBounded_range_mul_comp hbF hbF' (J ∘ Prod.fst) (J ∘ sk)
  have mc : ∀ᵐ p ∂η0.prod ν, ContinuousAt (F ∘ J) p := by
    filter_upwards [jp.quasiMeasurePreserving.tendsto_ae cF] with p hp
    exact hp.comp jc.continuousAt
  have mc' : ∀ᵐ p ∂η0.prod ν, ContinuousAt (F' ∘ J) p := by
    filter_upwards [jp.quasiMeasurePreserving.tendsto_ae cF'] with p hp
    exact hp.comp jc.continuousAt
  have cpP : ∀ᵐ r ∂((η0.prod ν).prod ν), ContinuousAt pp r := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := η0.prod ν) (ν := ν)).tendsto_ae mc,
      skp.tendsto_ae mc'] with p hp hq
    exact (hp.comp continuous_fst.continuousAt).mul (hq.comp skC.continuousAt)
  have hppD : ∀ᵐ r ∂Measure.pi (fun _ : Fin (n + 1 + 1) => ν), ContinuousAt (pp ∘ d2) r := by
    filter_upwards [d2p.quasiMeasurePreserving.tendsto_ae cpP] with t ht
    exact ht.comp d2c.continuousAt
  have bcom : Bornology.IsBounded (Set.range (pp ∘ d2)) :=
    ppb.subset (Set.range_comp_subset_range d2 pp)
  change Measurable (pp ∘ d2) ∧ Bornology.IsBounded (Set.range (pp ∘ d2)) ∧
    ∀ᵐ r ∂Measure.pi (fun _ : Fin (n + 1 + 1) => ν), ContinuousAt (pp ∘ d2) r
  exact ⟨ppm.comp d2m, bcom, hppD⟩

theorem sum_insertNth_product_map_eq {E : Type*} {n : ℕ} (i : Fin (n + 1))
    (F F' : (Fin (n + 1) → E) → ℝ)
    (V : ℕ → E) (Q : Finset ℕ) :
    (∑ r ∈ Fintype.piFinset (fun _ : Fin (n + 1 + 1) => Q), (∏ j, (Nat.totient (r j) : ℝ)⁻¹) *
      (if Squarefree (∏ j : Fin (n + 1), r j.castSucc) ∧
          Squarefree ((∏ j : Fin n, r j.castSucc.castSucc) * r (Fin.last (n + 1))) then
        (F (fun l => V (i.insertNth (α := fun _ => ℕ) (r (Fin.last n).castSucc)
                (Fin.init (Fin.init r)) l)) *
            F' (fun l => V (i.insertNth (α := fun _ => ℕ) (r (Fin.last (n + 1)))
                (Fin.init (Fin.init r)) l))) else 0)) =
    (∑ r ∈ Fintype.piFinset (fun _ : Fin (n + 1 + 1) => Q), (∏ j, (Nat.totient (r j) : ℝ)⁻¹) *
      (if Squarefree (∏ j : Fin (n + 1), r j.castSucc) ∧
          Squarefree ((∏ j : Fin n, r j.castSucc.castSucc) * r (Fin.last (n + 1))) then
        (F (i.insertNth (V (r (Fin.last n).castSucc)) (Fin.init (Fin.init (fun j => V (r j))))) *
            F' (i.insertNth (V (r (Fin.last (n + 1)))) (Fin.init (Fin.init (fun j => V (r j))))))
        else 0)) := by
  simp only [Fin.init_def, insertNth_comp]

theorem tendsto_double_marginal_harmonic_sum {m n : ℕ} (Hs : Finset ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (i : Fin (n + 1)) (κ : ℝ) (hκ : 0 < κ) (a : Fin (m + 2) → ℝ) (ha : StrictMono a)
    (ha0 : a 0 = 0) (haLast : a (Fin.last (m + 1)) = κ)
    (F F' : (Fin (n + 1) → Fin (m + 1) → ℝ) → ℝ) (hF : Measurable F) (hF' : Measurable F')
    (hbF : Bornology.IsBounded (Set.range F)) (hbF' : Bornology.IsBounded (Set.range F')) :
    let ν : Measure (Fin (m + 1) → ℝ) := ENNReal.ofReal
        (Real.exp Real.eulerMascheroniConstant * κ) •
          Measure.map (fragmentBandMasses a) (fragmentLaw κ)
    (∀ᵐ X ∂Measure.pi (fun _ : Fin (n + 1) => ν), ContinuousAt F X) →
    (∀ᵐ X ∂Measure.pi (fun _ : Fin (n + 1) => ν), ContinuousAt F' X) →
    let W := presievingModulus Hs
    let R := fun x : ℝ => x ^ ρ
    let B := fun x : ℝ => fragmentNormalization (W x) (R x)
    let Q := fun x : ℝ => (∏ p ∈ fragmentPrimes (W x) (R x) κ, p).divisors
    let U := fun x : ℝ => fun s : ℕ =>
      fragmentBandMasses a (primeLogConfiguration (R x) s)
    Tendsto (fun x : ℝ => ((B x) ^ (n + 1 + 1))⁻¹ *
      (∑ v ∈ Fintype.piFinset (fun _ : Fin (n + 1 + 1) => Q x),
        (∏ j, (Nat.totient (v j) : ℝ)⁻¹) *
          (if Squarefree (∏ j : Fin (n + 1), v j.castSucc) ∧
              Squarefree ((∏ j : Fin n, v j.castSucc.castSucc) * v (Fin.last (n + 1))) then
            F (fun l => U x (i.insertNth (α := fun _ => ℕ) (v (Fin.last n).castSucc)
                (Fin.init (Fin.init v)) l)) *
            F' (fun l => U x (i.insertNth (α := fun _ => ℕ) (v (Fin.last (n + 1)))
              (Fin.init (Fin.init v)) l)) else 0))) atTop
        (𝓝 (∫ v, F (i.insertNth (v (Fin.last n).castSucc) (Fin.init (Fin.init v))) *
             F' (i.insertNth (v (Fin.last (n + 1))) (Fin.init (Fin.init v)))
          ∂Measure.pi (fun _ : Fin (n + 1 + 1) => ν))) := by
  intro ν cF cF' W R B Q U
  let : IsProbabilityMeasure (fragmentLaw κ) :=
    fragmentLaw_isProbabilityMeasure κ
  let : IsFiniteMeasure ν := by
    dsimp [ν]
    exact (Measure.map (fragmentBandMasses a)
      (fragmentLaw κ)).smul_finite (by simp)
  let g := fun v : Fin (n + 1 + 1) → Fin (m + 1) → ℝ =>
    F (i.insertNth (v (Fin.last n).castSucc) (Fin.init (Fin.init v))) *
             F' (i.insertNth (v (Fin.last (n + 1))) (Fin.init (Fin.init v)))
  obtain ⟨pm, pb, pcont⟩ := measurable_bounded_ae_continuous_insertNth_product ν i F F' hF hF'
    hbF hbF' cF cF'
  have h := tendsto_restricted_harmonic_pi_sum (n := n + 1 + 1) Hs ρ κ a hρ hκ ha ha0 haLast
    (fun v : Fin (n + 1 + 1) → ℕ => Squarefree (∏ j : Fin (n + 1), v j.castSucc) ∧
      Squarefree ((∏ j : Fin n, v j.castSucc.castSucc) * v (Fin.last (n + 1))))
    exists_shared_prime_of_not_squarefree_overlapping_products
    g pm pb pcont
  refine h.congr' ?_
  exact Filter.Eventually.of_forall (fun x => by
    change (((B x) ^ (n + 1 + 1))⁻¹ * _) = (((B x) ^ (n + 1 + 1))⁻¹ * _)
    congr 1
    exact (sum_insertNth_product_map_eq i F F' (U x) (Q x)).symm)


end
end PrimeGap186
end
#print axioms PrimeGap186.sum_range_eq_sum_zmod
#print axioms PrimeGap186.prime_product_average
#print axioms PrimeGap186.auxiliary_affine_bijective
#print axioms PrimeGap186.auxiliary_affine_period_average
#print axioms PrimeGap186.auxiliary_abs_prod_sub_prod_le
#print axioms PrimeGap186.auxiliary_tensor_perturbation
#print axioms PrimeGap186.measure_frontier_superlevel_eq_zero
#print axioms PrimeGap186.tendsto_integral_of_weak_convergence
#print axioms PrimeGap186.measure_pi_nnreal_smul
#print axioms PrimeGap186.tendsto_integral_pi_smul
#print axioms PrimeGap186.measure_pi_sum_dirac_eq
#print axioms PrimeGap186.integral_mix_pi
#print axioms PrimeGap186.harmonicConfigurationMass_map_fragmentBandMasses_eq_sum_dirac
#print axioms PrimeGap186.fragmentNormalization_pos
#print axioms PrimeGap186.tendsto_harmonic_pi_sum
#print axioms PrimeGap186.exists_shared_prime_of_not_squarefree_prod
#print axioms PrimeGap186.reciprocal_totient_product_sum_shared_prime_eq_div_sq
#print axioms PrimeGap186.bad_configuration_indicator_le_shared_prime_count
#print axioms PrimeGap186.sum_shared_prime_weights_le
#print axioms PrimeGap186.harmonic_restriction_error_le_shared_prime_tail
#print axioms PrimeGap186.fragmentPrimes_sum_inv_sq_le_presieved_prime_tail
#print axioms PrimeGap186.normalized_harmonic_restriction_error_le
#print axioms PrimeGap186.tendsto_restricted_harmonic_pi_sum
#print axioms PrimeGap186.sum_pi_snoc
#print axioms PrimeGap186.squarefree_prod_of_squarefree_mul_prod
#print axioms PrimeGap186.harmonic_sum_snoc_insertNth
#print axioms PrimeGap186.harmonic_sum_snoc_snoc_insertNth
#print axioms PrimeGap186.measurePreserving_insertNth
#print axioms PrimeGap186.measurePreserving_init_last
#print axioms PrimeGap186.exists_shared_prime_of_not_squarefree_overlapping_products
#print axioms PrimeGap186.integrable_of_measurable_of_bounded_range
#print axioms PrimeGap186.isBounded_range_mul_comp
#print axioms PrimeGap186.integral_product_of_sums_with_marginals
#print axioms PrimeGap186.insertNth_comp
#print axioms PrimeGap186.measurable_bounded_ae_continuous_insertNth_product
#print axioms PrimeGap186.sum_insertNth_product_map_eq
#print axioms PrimeGap186.tendsto_double_marginal_harmonic_sum

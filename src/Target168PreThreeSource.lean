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

import Mathlib
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

/-! ## Endpoint adapters -/

namespace PrimeGap186

section
open scoped ContDiff
set_option maxHeartbeats 8000000
-- PrimeGaps186.lean, exact projection 83546-83616, 101555-101879, 167118-167199.
theorem sourceShortSmoothPartition_kernel :
    let χ : ℝ → ℝ := fun t => Real.smoothTransition (t + 1) - Real.smoothTransition t
    ContDiff ℝ ∞ χ ∧
      Function.support χ = Set.Ioo (-1) 1 ∧
      (∀ t : ℝ, 0 ≤ χ t ∧ χ t ≤ 1) ∧
      (∀ (K : ℕ) (t : ℝ), 0 ≤ t → t ≤ (K : ℝ) →
        ∑ j ∈ Finset.range (K + 1), χ (t - (j : ℝ)) = 1) ∧
      ∃ Cχ : ℕ → ℝ, (∀ r : ℕ, 0 < Cχ r) ∧
        ∀ (r : ℕ) (t : ℝ), ‖iteratedDeriv r χ t‖ ≤ Cχ r := by
  classical
  let χ : ℝ → ℝ := fun t => Real.smoothTransition (t + 1) - Real.smoothTransition t
  have hχsmooth : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
      Real.smoothTransition.contDiff
  have hz (t : ℝ) (ht : t ≤ -1 ∨ 1 ≤ t) : χ t = 0 := by
    rcases ht with ht | ht
    · simp only [χ, Real.smoothTransition.zero_of_nonpos (show t + 1 ≤ 0 by linarith),
        Real.smoothTransition.zero_of_nonpos (show t ≤ 0 by linarith), sub_self]
    · simp only [χ, Real.smoothTransition.one_of_one_le (show 1 ≤ t + 1 by linarith),
        Real.smoothTransition.one_of_one_le ht, sub_self]
  have hχsupport : Function.support χ = Set.Ioo (-1) 1 := by
    ext t
    change χ t ≠ 0 ↔ -1 < t ∧ t < 1
    constructor
    · intro ht
      exact ⟨lt_of_not_ge (fun h => ht (hz t (Or.inl h))),
        lt_of_not_ge (fun h => ht (hz t (Or.inr h)))⟩
    · rintro ⟨hlo, hhi⟩
      apply ne_of_gt
      dsimp only [χ]
      rcases le_or_gt t 0 with ht | ht
      · rw [Real.smoothTransition.zero_of_nonpos ht, sub_zero]
        exact Real.smoothTransition.pos_of_pos (by linarith)
      · rw [Real.smoothTransition.one_of_one_le (show 1 ≤ t + 1 by linarith)]
        exact sub_pos.mpr (Real.smoothTransition.lt_one_of_lt_one hhi)
  have hχrange (t : ℝ) : 0 ≤ χ t ∧ χ t ≤ 1 := by
    constructor
    · exact sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))
    · dsimp only [χ]
      linarith [Real.smoothTransition.le_one (t + 1), Real.smoothTransition.nonneg t]
  have hχsum (K : ℕ) (t : ℝ) (ht : 0 ≤ t) (hK : t ≤ (K : ℝ)) :
      ∑ j ∈ Finset.range (K + 1), χ (t - (j : ℝ)) = 1 := by
    have htel : (∑ j ∈ Finset.range (K + 1), χ (t - (j : ℝ))) =
        Real.smoothTransition (t + 1) - Real.smoothTransition (t - (K : ℝ)) := by
      calc
        _ = ∑ j ∈ Finset.range (K + 1),
            (Real.smoothTransition (t + 1 - (j : ℝ)) -
              Real.smoothTransition (t + 1 - ((j + 1 : ℕ) : ℝ))) := by
          apply Finset.sum_congr rfl
          intro j hj
          dsimp only [χ]
          congr 2 <;> push_cast <;> ring
        _ = _ := by
          rw [Finset.sum_range_sub']
          simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
          congr 2
          ring
    rw [htel, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  have hcompact : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (by rw [hχsupport]; exact Set.Ioo_subset_Icc_self)
  have hb (r : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, ‖iteratedDeriv r χ t‖ ≤ B := by
    have hc : HasCompactSupport (iteratedDeriv r χ) := by
      rw [iteratedDeriv_eq_equiv_comp]
      exact (hcompact.iteratedFDeriv r).comp_left (map_zero _)
    simpa using (hc.isCompact_range
      (hχsmooth.continuous_iteratedDeriv r (by simp))).isBounded.exists_pos_norm_le
  choose Cχ hCχ hbound using hb
  exact ⟨hχsmooth, hχsupport, hχrange, hχsum, Cχ, hCχ, hbound⟩
open scoped ContDiff
open Classical in
theorem heathBrown_geometric_profiles_uniform :
    ∃ C : ℕ → ℝ, (∀ r : ℕ, 0 < C r) ∧
      ∀ Θ : ℝ, 1 < Θ → Θ ≤ 2 →
        let η : ℝ → ℝ := fun u =>
          if 0 < u then
            Real.smoothTransition (Real.log u / Real.log Θ + 1) -
              Real.smoothTransition (Real.log u / Real.log Θ)
          else 0
        ContDiff ℝ ∞ η ∧
          Function.support η = Set.Ioo Θ⁻¹ Θ ∧
          (∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1) ∧
          (∀ (N t : ℝ) (logWeight : Bool), 1 ≤ N → 0 ≤ t → t ≤ 10 →
            let φ : ℝ → ℝ := fun u =>
              η u * Real.rpow (N * u) (-t) *
                (if logWeight then Real.log (N * u) else 1)
            ContDiff ℝ ∞ φ ∧
              Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 2 ∧
              ∀ (r : ℕ) (u : ℝ),
                ‖iteratedDeriv r φ u‖ ≤
                  C r * (1 + Real.log N) / (Θ - 1) ^ r) ∧
          ∀ R : ℝ, 1 ≤ R →
            let M : ℕ := ⌈Real.log R / Real.log Θ⌉₊
            ((M + 1 : ℕ) : ℝ) ≤ 2 * Real.log R / (Θ - 1) + 2 ∧
              (∀ y : ℝ, 1 ≤ y →
                0 ≤ (∑ m ∈ Finset.range (M + 1), η (y / Θ ^ m)) ∧
                  (∑ m ∈ Finset.range (M + 1), η (y / Θ ^ m)) ≤ 1) ∧
              ∀ y : ℝ, 1 ≤ y → y ≤ R →
                ∑ m ∈ Finset.range (M + 1), η (y / Θ ^ m) = 1 := by
  let χ : ℝ → ℝ := fun z => Real.smoothTransition (z + 1) - Real.smoothTransition z
  obtain ⟨hχ, hχsupport, hχrange, hχpartition, _⟩ :=
    sourceShortSmoothPartition_kernel
  change ContDiff ℝ ∞ χ at hχ
  change Function.support χ = Set.Ioo (-1) 1 at hχsupport
  change ∀ z : ℝ, 0 ≤ χ z ∧ χ z ≤ 1 at hχrange
  let P := (ℝ × ℝ) × (ℝ × ℝ)
  let O : Set P := {p | 0 < p.2.2}
  let K : Set P := (Set.Icc (0 : ℝ) 10 ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ
    (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 / 2 : ℝ) 2)
  let J : ℝ → ℝ × ℝ := fun u => (Real.log u, u)
  let F : Bool → P → ℝ := fun b p =>
    χ p.2.1 * p.2.2 ^ (-p.1.1) *
      (if b then p.1.2 + (1 - p.1.2) * Real.log p.2.2 else 1 - p.1.2)
  have hO : IsOpen O := isOpen_lt continuous_const continuous_snd.snd
  have hOu : UniqueDiffOn ℝ O := hO.uniqueDiffOn
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_Icc.prod isCompact_Icc)
  have hKO : K ⊆ O := fun _ hp => one_half_pos.trans_le hp.2.2.1
  have hF (b : Bool) : ContDiffOn ℝ ∞ (F b) O := by
    have hid : ContDiffOn ℝ ∞ (fun p : P => p) O := contDiffOn_id
    have hz : ContDiffOn ℝ ∞ (fun p : P => p.2.1) O := hid.snd.fst
    have hu : ContDiffOn ℝ ∞ (fun p : P => p.2.2) O := hid.snd.snd
    have ht : ContDiffOn ℝ ∞ (fun p : P => p.1.1) O := hid.fst.fst
    have ha : ContDiffOn ℝ ∞ (fun p : P => p.1.2) O := hid.fst.snd
    have hu0 : ∀ p ∈ O, p.2.2 ≠ 0 := fun p hp => ne_of_gt hp
    have hpow := hu.rpow ht.neg hu0
    have hlog := hu.log hu0
    cases b
    · exact ((hχ.comp_contDiffOn hz).mul hpow).mul (contDiffOn_const.sub ha)
    · exact ((hχ.comp_contDiffOn hz).mul hpow).mul
        (ha.add ((contDiffOn_const.sub ha).mul hlog))
  have hJ : ContDiffOn ℝ ∞ J (Set.Ioi 0) :=
    (contDiffOn_id.log (fun u hu => ne_of_gt hu)).prodMk contDiffOn_id
  have hIu : UniqueDiffOn ℝ (Set.Ioi (0 : ℝ)) := isOpen_Ioi.uniqueDiffOn
  have hAexists (b : Bool) (r : ℕ) : ∃ a : ℝ, 0 < a ∧
      ∀ p ∈ K, ‖iteratedFDerivWithin ℝ r (F b) O p‖ ≤ a := by
    have hc := ((hF b).continuousOn_iteratedFDerivWithin (m := r) (by simp) hOu).mono hKO
    obtain ⟨a, ha, hbound⟩ := (hK.image_of_continuousOn hc).isBounded.exists_pos_norm_le
    exact ⟨a, ha, fun p hp => hbound _ (Set.mem_image_of_mem _ hp)⟩
  have hBexists (r : ℕ) : ∃ b : ℝ, 0 < b ∧
      ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2,
        ‖iteratedFDerivWithin ℝ r J (Set.Ioi 0) u‖ ≤ b := by
    have hsub : Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ioi 0 :=
      fun _ hu => one_half_pos.trans_le hu.1
    have hc := (hJ.continuousOn_iteratedFDerivWithin (m := r) (by simp) hIu).mono hsub
    obtain ⟨b, hb, hbound⟩ := (isCompact_Icc.image_of_continuousOn hc).isBounded.exists_pos_norm_le
    exact ⟨b, hb, fun u hu => hbound _ (Set.mem_image_of_mem _ hu)⟩
  choose A hApos hAbound using hAexists
  choose B hBpos hBbound using hBexists
  let A₀ : ℕ → ℝ := fun r => 1 + ∑ i ∈ Finset.range (r + 1), (A false i + A true i)
  let B₀ : ℕ → ℝ := fun r => 1 + ∑ i ∈ Finset.range (r + 1), B i
  have hA₀ (r : ℕ) : 1 ≤ A₀ r :=
    le_add_of_nonneg_right (Finset.sum_nonneg
      (fun i _ => add_nonneg (hApos false i).le (hApos true i).le))
  have hB₀ (r : ℕ) : 1 ≤ B₀ r :=
    le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => (hBpos i).le))
  have hAprefix (b : Bool) (i r : ℕ) (hir : i ≤ r) : A b i ≤ A₀ r := by
    have hs : A false i + A true i ≤
        ∑ j ∈ Finset.range (r + 1), (A false j + A true j) :=
      Finset.single_le_sum (fun j _ => add_nonneg (hApos false j).le (hApos true j).le)
        (Finset.mem_range_succ_iff.mpr hir)
    have hi : A b i ≤ A false i + A true i := by
      cases b
      · exact le_add_of_nonneg_right (hApos true i).le
      · exact le_add_of_nonneg_left (hApos false i).le
    exact hi.trans (hs.trans (le_add_of_nonneg_left zero_le_one))
  have hBprefix (i r : ℕ) (hir : i ≤ r) : B i ≤ B₀ r := by
    have hs := Finset.single_le_sum (fun j (_ : j ∈ Finset.range (r + 1)) => (hBpos j).le)
      (Finset.mem_range_succ_iff.mpr hir)
    exact hs.trans (le_add_of_nonneg_left zero_le_one)
  let C : ℕ → ℝ := fun r => (r.factorial : ℝ) * A₀ r * (2 * B₀ r) ^ r
  have hC (r : ℕ) : 0 < C r := by
    have ha : 0 < A₀ r := zero_lt_one.trans_le (hA₀ r)
    have hb : 0 < B₀ r := zero_lt_one.trans_le (hB₀ r)
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro Θ hΘ hΘ₂ η
  have hΘpos : 0 < Θ := zero_lt_one.trans hΘ
  have hlogΘ : 0 < Real.log Θ := Real.log_pos hΘ
  have hδ : 0 < Θ - 1 := sub_pos.mpr hΘ
  have hinvΘ : 0 < Θ⁻¹ := inv_pos.mpr hΘpos
  have hinvhalf : (1 / 2 : ℝ) ≤ Θ⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hΘpos hΘ₂
  have hloglower : (Θ - 1) / 2 ≤ Real.log Θ := by
    nlinarith [Real.self_sub_one_le_mul_log hΘpos.le,
      mul_nonneg (sub_nonneg.mpr hΘ₂) hlogΘ.le]
  have hloginv : (Real.log Θ)⁻¹ ≤ 2 / (Θ - 1) :=
    inv_le_of_inv_le₀ (by positivity) (by simpa only [inv_div] using hloglower)
  have hηpositive (u : ℝ) (hu : 0 < u) : η u = χ (Real.log u / Real.log Θ) :=
    ite_eq_left hu
  have hηsupport : Function.support η = Set.Ioo Θ⁻¹ Θ := by
    ext u
    by_cases hu : 0 < u
    · change η u ≠ 0 ↔ Θ⁻¹ < u ∧ u < Θ
      rw [hηpositive u hu]
      change Real.log u / Real.log Θ ∈ Function.support χ ↔ _
      rw [hχsupport]
      change (-1 < Real.logb Θ u ∧ Real.logb Θ u < 1) ↔ _
      rw [Real.lt_logb_iff_rpow_lt hΘ hu, Real.logb_lt_iff_lt_rpow hΘ hu,
        Real.rpow_neg_one, Real.rpow_one]
    · have hlo : ¬Θ⁻¹ < u := by linarith
      simp only [Function.mem_support, η, ite_eq_right hu, ne_eq, not_true_eq_false,
        Set.mem_Ioo, hlo, false_and]
  have hηrange (u : ℝ) : 0 ≤ η u ∧ η u ≤ 1 := by
    by_cases hu : 0 < u
    · rw [hηpositive u hu]
      exact hχrange _
    · simp only [η, ite_eq_right hu, le_refl, zero_le_one, and_self]
  have hηclosed : Function.support η ⊆ Set.Icc Θ⁻¹ Θ :=
    hηsupport.subset.trans Set.Ioo_subset_Icc_self
  have hclosedbox : Set.Icc Θ⁻¹ Θ ⊆ Set.Icc (1 / 2 : ℝ) 2 :=
    Set.Icc_subset_Icc hinvhalf hΘ₂
  have hzeroLocal (f : ℝ → ℝ) (hf : Function.support f ⊆ Set.Icc Θ⁻¹ Θ)
      (u : ℝ) (hu : u ∉ Set.Icc Θ⁻¹ Θ) : f =ᶠ[nhds u] fun _ => 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hu] with v hv
    exact Function.notMem_support.mp (fun hvf => hv (hf hvf))
  have hηsmooth : ContDiff ℝ ∞ η := by
    apply contDiff_iff_contDiffAt.mpr
    intro u
    by_cases hu : 0 < u
    · have heq : η =ᶠ[nhds u] fun v => χ (Real.log v / Real.log Θ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
        exact hηpositive v hv
      exact (hχ.contDiffAt.comp u
        ((contDiffAt_id.log hu.ne').div_const (Real.log Θ))).congr_of_eventuallyEq heq
    · have ho : u ∉ Set.Icc Θ⁻¹ Θ := fun h => hu (hinvΘ.trans_le h.1)
      exact contDiffAt_const.congr_of_eventuallyEq (hzeroLocal η hηclosed u ho)
  refine ⟨hηsmooth, hηsupport, hηrange, ?_, ?_⟩
  · intro N t b hN ht ht₁₀ φ
    have hNp : 0 < N := zero_lt_one.trans_le hN
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
    have hlog1 : 0 < 1 + Real.log N := by linarith
    let a : ℝ := Real.log N / (1 + Real.log N)
    have ha0 : 0 ≤ a := div_nonneg hlogN hlog1.le
    have ha1 : a ≤ 1 := (div_le_iff₀ hlog1).mpr (by linarith)
    let k : ℝ := N ^ (-t) * (1 + Real.log N)
    have hk0 : 0 ≤ k := mul_nonneg (Real.rpow_nonneg hNp.le _) hlog1.le
    have hk : k ≤ 1 + Real.log N :=
      mul_le_of_le_one_left hlog1.le
        (Real.rpow_le_one_of_one_le_of_nonpos hN (neg_nonpos.mpr ht))
    let inner : ℝ → P := fun u => ((t, a), (Real.log u / Real.log Θ, u))
    have hinner : ContDiffOn ℝ ∞ inner (Set.Ioi 0) :=
      contDiffOn_const.prodMk
        (((contDiffOn_id.log (fun u hu => ne_of_gt hu)).div_const (Real.log Θ)).prodMk
          contDiffOn_id)
    have hinnerO : Set.MapsTo inner (Set.Ioi 0) O := fun _ hu => hu
    have hφclosed : Function.support φ ⊆ Set.Icc Θ⁻¹ Θ :=
      (Function.support_mul_subset_left _ _).trans
        ((Function.support_mul_subset_left _ _).trans hηclosed)
    have hφsmooth : ContDiff ℝ ∞ φ := by
      apply contDiff_iff_contDiffAt.mpr
      intro u
      by_cases hu : 0 < u
      · have hNu : N * u ≠ 0 := (mul_pos hNp hu).ne'
        have hmul : ContDiffAt ℝ ∞ (fun v : ℝ => N * v) u :=
          contDiffAt_const.mul contDiffAt_id
        have hf := hηsmooth.contDiffAt.mul (hmul.rpow_const_of_ne (p := -t) hNu)
        cases b
        · exact hf.mul contDiffAt_const
        · exact hf.mul (hmul.log hNu)
      · have ho : u ∉ Set.Icc Θ⁻¹ Θ := fun h => hu (hinvΘ.trans_le h.1)
        exact contDiffAt_const.congr_of_eventuallyEq (hzeroLocal φ hφclosed u ho)
    have hformula : Set.EqOn φ (fun u => k * F b (inner u)) (Set.Ioi 0) := by
      intro u hu
      dsimp only [φ]
      rw [hηpositive u hu, Real.rpow_eq_pow, Real.mul_rpow hNp.le hu.le]
      dsimp only [k, F, inner, a]
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        field_simp [hlog1.ne']
        ring
      · simp only [ite_true]
        rw [Real.log_mul hNp.ne' hu.ne']
        field_simp [hlog1.ne']
        ring
    refine ⟨hφsmooth, hφclosed.trans hclosedbox, ?_⟩
    intro r u
    by_cases huK : u ∈ Set.Icc Θ⁻¹ Θ
    · have hu : 0 < u := hinvΘ.trans_le huK.1
      have hubox := hclosedbox huK
      have hinnerK : inner u ∈ K := by
        refine ⟨⟨⟨ht, ht₁₀⟩, ⟨ha0, ha1⟩⟩, ⟨?_, hubox⟩⟩
        change -1 ≤ Real.logb Θ u ∧ Real.logb Θ u ≤ 1
        rw [Real.le_logb_iff_rpow_le hΘ hu, Real.logb_le_iff_le_rpow hΘ hu,
          Real.rpow_neg_one, Real.rpow_one]
        exact huK
      let L : (ℝ × ℝ) →L[ℝ] P :=
        (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).prod
          (((Real.log Θ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            (ContinuousLinearMap.snd ℝ ℝ ℝ))
      have hLnorm : ‖L‖ ≤ 2 / (Θ - 1) := by
        dsimp only [L, P]
        simp only [ContinuousLinearMap.opNorm_prod, Prod.norm_def, norm_zero,
          norm_smul, ContinuousLinearMap.norm_fst, ContinuousLinearMap.norm_snd,
          norm_inv, Real.norm_eq_abs, abs_of_pos hlogΘ, mul_one, max_le_iff]
        exact ⟨by positivity, hloginv, (le_div_iff₀ hδ).mpr (by linarith)⟩
      have hinnerEq : inner = fun v => ((t, a), (0, 0)) + L (J v) := by
        funext v
        change ((t, a), (Real.log v / Real.log Θ, v)) =
          ((t + 0, a + 0), (0 + (Real.log Θ)⁻¹ * Real.log v, 0 + v))
        simp only [add_zero, zero_add]
        exact congrArg (fun z : ℝ => ((t, a), (z, v))) (div_eq_inv_mul _ _)
      let D : ℝ := 2 * B₀ r / (Θ - 1)
      have hD : 1 ≤ D := by
        apply (le_div_iff₀ hδ).mpr
        linarith [hB₀ r]
      have hInnerDerivative (i : ℕ) (hi : 1 ≤ i) (hir : i ≤ r) :
          ‖iteratedFDerivWithin ℝ i inner (Set.Ioi 0) u‖ ≤ D ^ i := by
        have hLin := L.norm_iteratedFDerivWithin_comp_left
          (hJ u hu) hIu hu (show (i : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
        have hBbound' : ‖iteratedFDerivWithin ℝ i J (Set.Ioi 0) u‖ ≤ B₀ r :=
          (hBbound i u hubox).trans (hBprefix i r hir)
        calc
          _ ≤ ‖L‖ * ‖iteratedFDerivWithin ℝ i J (Set.Ioi 0) u‖ := by
            simpa only [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
              hinnerEq, iteratedDerivWithin_const_add hi,
              Function.comp_def]
              using hLin
          _ ≤ (2 / (Θ - 1)) * B₀ r :=
            mul_le_mul hLnorm hBbound' (norm_nonneg _) (by positivity)
          _ = D := by dsimp only [D]; ring
          _ ≤ D ^ i := Bound.le_self_pow_of_pos hD hi
      have hcomp := norm_iteratedFDerivWithin_comp_le (hF b) hinner
        (show (r : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp) hOu hIu hinnerO hu
        (fun i hir => (hAbound b i (inner u) hinnerK).trans (hAprefix b i r hir))
        hInnerDerivative
      have hderiv : iteratedDeriv r φ u =
          k * iteratedDerivWithin r (F b ∘ inner) (Set.Ioi 0) u := by
        rw [← iteratedDerivWithin_eq_iteratedDeriv hIu
          (hφsmooth.of_le (show (r : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).contDiffAt hu]
        rw [iteratedDerivWithin_congr hformula hu, iteratedDerivWithin_const_mul_field]
        rfl
      rw [hderiv, norm_mul, Real.norm_eq_abs, abs_of_nonneg hk0]
      calc
        _ ≤ (1 + Real.log N) * ((r.factorial : ℝ) * A₀ r * D ^ r) := by
          apply mul_le_mul hk _ (norm_nonneg _) hlog1.le
          simpa only [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin] using hcomp
        _ = C r * (1 + Real.log N) / (Θ - 1) ^ r := by
          dsimp only [C, D]
          rw [div_pow]
          ring
    · rw [(hzeroLocal φ hφclosed u huK).iteratedDeriv_eq r]
      rw [iteratedDeriv_fun_const_zero, norm_zero]
      exact div_nonneg (mul_nonneg (hC r).le hlog1.le) (pow_nonneg hδ.le _)
  · intro R hR M
    have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
    have hratioR : 0 ≤ Real.log R / Real.log Θ := Real.logb_nonneg hΘ hR
    have hMceil : (M : ℝ) < Real.log R / Real.log Θ + 1 :=
      Nat.ceil_lt_add_one hratioR
    have hcount : ((M + 1 : ℕ) : ℝ) ≤ 2 * Real.log R / (Θ - 1) + 2 := by
      have hratio : Real.log R / Real.log Θ ≤ 2 * Real.log R / (Θ - 1) := by
        calc
          _ = Real.log R * (Real.log Θ)⁻¹ := div_eq_mul_inv _ _
          _ ≤ Real.log R * (2 / (Θ - 1)) := mul_le_mul_of_nonneg_left hloginv hlogR
          _ = _ := by ring
      push_cast
      linarith
    have hgrid (y : ℝ) (hy : 0 < y) (m : ℕ) :
        η (y / Θ ^ m) = χ (Real.log y / Real.log Θ - (m : ℝ)) := by
      rw [hηpositive _ (div_pos hy (pow_pos hΘpos _)),
        Real.log_div hy.ne' (pow_pos hΘpos _).ne', Real.log_pow]
      congr 1
      field_simp [hlogΘ.ne']
    have hsum (y : ℝ) (hy : 1 ≤ y) :
        (∑ m ∈ Finset.range (M + 1), η (y / Θ ^ m)) =
          ∑ m ∈ Finset.range (M + 1), χ (Real.log y / Real.log Θ - (m : ℝ)) :=
      Finset.sum_congr rfl (fun m _ => hgrid y (zero_lt_one.trans_le hy) m)
    refine ⟨hcount, ?_, ?_⟩
    · intro y hy
      refine ⟨Finset.sum_nonneg (fun m _ => (hηrange _).1), ?_⟩
      let s : ℝ := Real.log y / Real.log Θ
      have hs : 0 ≤ s := Real.logb_nonneg hΘ hy
      let J : ℕ := max M ⌈s⌉₊
      have hJs : s ≤ (J : ℝ) := (Nat.le_ceil s).trans (by exact_mod_cast le_max_right M ⌈s⌉₊)
      rw [hsum y hy]
      calc
        _ ≤ ∑ m ∈ Finset.range (J + 1), χ (s - (m : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.succ_le_succ (le_max_left M ⌈s⌉₊)))
            (fun m _ _ => (hχrange _).1)
        _ = 1 := hχpartition J s hs hJs
    · intro y hy hyR
      have hy0 : 0 < y := zero_lt_one.trans_le hy
      have hs : 0 ≤ Real.log y / Real.log Θ :=
        Real.logb_nonneg hΘ hy
      have hupper : Real.log y / Real.log Θ ≤ (M : ℝ) := by
        calc
          _ ≤ Real.log R / Real.log Θ :=
            Real.logb_le_logb_of_le hΘ hy0 hyR
          _ ≤ (M : ℝ) := Nat.le_ceil _
      rw [hsum y hy]
      exact hχpartition M (Real.log y / Real.log Θ) hs hupper

open Classical in
theorem sifted_short_geometric_profiles :
    ∃ B : ℕ → ℝ, (∀ r : ℕ, 0 < B r) ∧
      ∀ Θ : ℝ, 1 < Θ → Θ ≤ 2 →
        let η : ℝ → ℝ := fun u =>
          if 0 < u then
            Real.smoothTransition (Real.log u / Real.log Θ + 1) -
              Real.smoothTransition (Real.log u / Real.log Θ)
          else 0
        ContDiff ℝ ∞ (fun u => (η u : ℂ)) ∧
          Function.support (fun u => (η u : ℂ)) = Set.Ioo Θ⁻¹ Θ ∧
          (∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1) ∧
          ∀ (r : ℕ) (u : ℝ),
            ‖iteratedDeriv r (fun u => (η u : ℂ)) u‖ ≤ B r / (Θ - 1) ^ r := by
  obtain ⟨B, hB, hmain⟩ :=
    heathBrown_geometric_profiles_uniform
  refine ⟨B, hB, ?_⟩
  intro Θ hΘ hΘ₂ η
  obtain ⟨hη, hsupp, hrange, hderiv, _⟩ := hmain Θ hΘ hΘ₂
  change ContDiff ℝ ∞ η at hη
  change Function.support η = Set.Ioo Θ⁻¹ Θ at hsupp
  change ∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1 at hrange
  have hc : ContDiff ℝ ∞ (fun u => (η u : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hη
  refine ⟨hc, ?_, hrange, ?_⟩
  · rw [← hsupp]
    ext u
    exact Complex.ofReal_ne_zero
  · intro r u
    have hd := (hderiv 1 0 false le_rfl le_rfl (by norm_num)).2.2 r u
    simp only [neg_zero, Real.rpow_eq_pow, Real.rpow_zero, mul_one, Bool.false_eq_true, ite_false,
      Real.log_one, add_zero] at hd
    have hn := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (x := u)
      hη.contDiffAt (show (r : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
    have hn' : ‖iteratedDeriv r (fun u => (η u : ℂ)) u‖ =
        ‖iteratedDeriv r η u‖ := by
      simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        Function.comp_def, Complex.ofRealLI_apply] using hn
    rw [hn']
    exact hd

open Classical in
theorem sifted_short_geometric_profile_bounds (D : ℝ) (hD : 1 ≤ D) :
    ∃ B : ℕ → ℝ, (∀ r : ℕ, 0 < B r) ∧
      ∀ x : ℝ, Real.exp 1 ≤ x →
        let Θ := 1 + (Real.log x) ^ (-D)
        let η : ℝ → ℝ := fun u =>
          if 0 < u then
            Real.smoothTransition (Real.log u / Real.log Θ + 1) -
              Real.smoothTransition (Real.log u / Real.log Θ)
          else 0
        1 < Θ ∧ Θ ≤ 2 ∧ ContDiff ℝ ∞ (fun u => (η u : ℂ)) ∧
          Function.support (fun u => (η u : ℂ)) = Set.Ioo Θ⁻¹ Θ ∧
          (∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1) ∧
          ∀ (r : ℕ) (u : ℝ),
            ‖iteratedDeriv r (fun u => (η u : ℂ)) u‖ ≤
              B r * (Real.log x) ^ (D * (r : ℝ)) := by
  obtain ⟨B, hB, hmain⟩ := sifted_short_geometric_profiles
  refine ⟨B, hB, ?_⟩
  intro x hx Θ η
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hlog : 0 < Real.log x := zero_lt_one.trans_le hlog1
  have hΘ : 1 < Θ := by
    dsimp only [Θ]
    exact lt_add_of_pos_right _ (Real.rpow_pos_of_pos hlog _)
  have hΘ₂ : Θ ≤ 2 := by
    have hp := Real.rpow_le_one_of_one_le_of_nonpos hlog1
      (show -D ≤ 0 by linarith)
    dsimp only [Θ]
    linarith
  obtain ⟨hc, hs, hr, hd⟩ := hmain Θ hΘ hΘ₂
  refine ⟨hΘ, hΘ₂, hc, hs, hr, ?_⟩
  intro r u
  calc
    _ ≤ B r / (Θ - 1) ^ r := hd r u
    _ = B r * (Real.log x) ^ (D * (r : ℝ)) := by
      rw [show Θ - 1 = (Real.log x) ^ (-D) by dsimp only [Θ]; ring]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog.le,
        show -D * (r : ℝ) = -(D * (r : ℝ)) by ring,
        Real.rpow_neg hlog.le, div_inv_eq_mul]

#print axioms sourceShortSmoothPartition_kernel
#print axioms heathBrown_geometric_profiles_uniform
#print axioms sifted_short_geometric_profiles
#print axioms sifted_short_geometric_profile_bounds
end
end PrimeGap186

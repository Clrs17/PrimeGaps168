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
import PrimeGaps186
import Target168PreUBase
section
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

/-! ## Endpoint adapters -/

namespace PrimeGap186

-- PrimeGaps186.lean, lines 116–125
-- Reused from physical (vendor 116..125)










-- PrimeGaps186.lean, lines 36451–36494
-- Reused from physical (vendor 36451..36494)












































-- PrimeGaps186.lean, lines 63836–63844
/--
The complete sum of the standard additive character at `c / (u * v) + a * u + b * v` over pairs
of units modulo the prime `p`. No normalization factor is included.
-/
noncomputable def reciprocalProductCompleteSum (p : ℕ) [Fact p.Prime]
    (a b c : ZMod p) : ℂ :=
  ∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ,
    ZMod.stdAddChar
      (c / ((u : ZMod p) * (v : ZMod p)) + a * (u : ZMod p) + b * (v : ZMod p))

-- PrimeGaps186.lean, lines 63860–64067
theorem sum_units_eq_sum_ite (p : ℕ) [Fact p.Prime] (f : ZMod p → ℂ) :
    (∑ u : (ZMod p)ˣ, f (u : ZMod p)) =
      ∑ x : ZMod p, if x ≠ 0 then f x else 0 := by
  classical
  calc
    (∑ u : (ZMod p)ˣ, f (u : ZMod p)) =
        ∑ x : {x : ZMod p // x ≠ 0}, f x :=
      Fintype.sum_equiv unitsEquivNeZero _ _ (fun _ => rfl)
    _ = ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0), f x :=
      (Finset.sum_subtype _ (by simp) f).symm
    _ = ∑ x : ZMod p, if x ≠ 0 then f x else 0 := by
      rw [Finset.sum_filter]

theorem sum_units_eq_sum_sub_zero (p : ℕ) [Fact p.Prime]
    (f : ZMod p → ℂ) :
    (∑ u : (ZMod p)ˣ, f (u : ZMod p)) = (∑ x : ZMod p, f x) - f 0 := by
  classical
  rw [sum_units_eq_sum_ite, ← Finset.sum_filter, Finset.filter_ne']
  exact Finset.sum_erase_eq_sub (Finset.mem_univ (0 : ZMod p))

theorem stdAddChar_sum (p : ℕ) [Fact p.Prime] (t : ZMod p) :
    (∑ x : ZMod p, ZMod.stdAddChar (t * x)) = if t = 0 then (p : ℂ) else 0 := by
  simpa [mul_comm] using
    (AddChar.sum_mulShift (ψ := ZMod.stdAddChar) t (ZMod.isPrimitive_stdAddChar p))

theorem stdAddChar_sum_units (p : ℕ) [Fact p.Prime] (t : ZMod p) :
    (∑ u : (ZMod p)ˣ, ZMod.stdAddChar (t * (u : ZMod p))) =
      if t = 0 then (p : ℂ) - 1 else -1 := by
  classical
  rw [sum_units_eq_sum_sub_zero p (fun x : ZMod p => ZMod.stdAddChar (t * x))]
  simp only [mul_zero, map_zero_eq_one]
  rw [stdAddChar_sum]
  by_cases ht : t = 0 <;> simp [ht]

theorem stdAddChar_sum_units_div (p : ℕ) [Fact p.Prime] (t : ZMod p) :
    (∑ u : (ZMod p)ˣ, ZMod.stdAddChar (t / (u : ZMod p))) =
      if t = 0 then (p : ℂ) - 1 else -1 := by
  classical
  rw [← stdAddChar_sum_units p t]
  refine Fintype.sum_equiv (Equiv.inv ((ZMod p)ˣ))
    (fun u : (ZMod p)ˣ => ZMod.stdAddChar (t / (u : ZMod p)))
    (fun u : (ZMod p)ˣ => ZMod.stdAddChar (t * (u : ZMod p))) ?_
  intro u
  change ZMod.stdAddChar (t / (u : ZMod p)) =
    ZMod.stdAddChar (t * ((u⁻¹ : (ZMod p)ˣ) : ZMod p))
  rw [Units.val_inv_eq_inv_val, div_eq_mul_inv]

theorem normalizedKloosterman3_eq_doubleUnitSum
    (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    normalizedKloosterman3 p c =
      (p : ℂ)⁻¹ * reciprocalProductCompleteSum p 1 1 c := by
  classical
  have hinner (u v : ZMod p) :
      (∑ w : ZMod p,
        if u * v * w = c then ZMod.stdAddChar (u + v + w) else 0) =
        if u ≠ 0 ∧ v ≠ 0 then ZMod.stdAddChar (u + v + c / (u * v)) else 0 := by
    by_cases huv : u * v = 0
    · have hmask : ¬(u ≠ 0 ∧ v ≠ 0) := by
        rintro ⟨hu, hv⟩
        exact mul_ne_zero hu hv huv
      rw [ite_eq_right hmask]
      by_cases hc : c = 0
      · subst c
        simp only [huv, zero_mul, ite_true]
        have hs : (∑ w : ZMod p, ZMod.stdAddChar w) = 0 := by
          simpa using stdAddChar_sum p 1
        calc
          (∑ w : ZMod p, ZMod.stdAddChar (u + v + w)) =
              ZMod.stdAddChar (u + v) * ∑ w : ZMod p, ZMod.stdAddChar w := by
            simp_rw [map_add_eq_mul]
            rw [Finset.mul_sum]
          _ = 0 := by rw [hs, mul_zero]
      · simp [huv, Ne.symm hc]
    · have hu : u ≠ 0 := left_ne_zero_of_mul huv
      have hv : v ≠ 0 := right_ne_zero_of_mul huv
      have hcond (w : ZMod p) : u * v * w = c ↔ w = c / (u * v) := by
        constructor
        · intro hw
          exact (eq_div_iff huv).mpr (by simpa [mul_comm] using hw)
        · intro hw
          simpa [mul_comm] using (eq_div_iff huv).mp hw
      simp [hcond, hu, hv]
  unfold normalizedKloosterman3 reciprocalProductCompleteSum
  congr 1
  calc
    (∑ u : ZMod p, ∑ v : ZMod p, ∑ w : ZMod p,
        if u * v * w = c then ZMod.stdAddChar (u + v + w) else 0) =
        ∑ u : ZMod p, ∑ v : ZMod p,
          if u ≠ 0 ∧ v ≠ 0 then ZMod.stdAddChar (u + v + c / (u * v)) else 0 := by
      simp_rw [hinner]
    _ = ∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ,
          ZMod.stdAddChar
            (c / ((u : ZMod p) * (v : ZMod p)) + 1 * (u : ZMod p) +
              1 * (v : ZMod p)) := by
      rw [sum_units_eq_sum_ite p (fun u : ZMod p =>
        ∑ v : (ZMod p)ˣ,
          ZMod.stdAddChar (c / (u * (v : ZMod p)) + 1 * u + 1 * (v : ZMod p)))]
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : u = 0
      · simp [hu]
      · rw [ite_eq_left hu, sum_units_eq_sum_ite p (fun v : ZMod p =>
          ZMod.stdAddChar (c / (u * v) + 1 * u + 1 * v))]
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv : v = 0
        · simp [hv]
        · rw [ite_eq_left ⟨hu, hv⟩, ite_eq_left hv]
          simp only [one_mul]
          congr 1
          ring

theorem normalizedKloosterman3_zero
    (p : ℕ) [Fact p.Prime] :
    normalizedKloosterman3 p 0 = (p : ℂ)⁻¹ := by
  classical
  rw [normalizedKloosterman3_eq_doubleUnitSum, reciprocalProductCompleteSum]
  simp only [zero_div, zero_add, one_mul]
  simp_rw [map_add_eq_mul]
  have h : (∑ u : (ZMod p)ˣ, ZMod.stdAddChar (u : ZMod p)) = -1 := by
    simpa using stdAddChar_sum_units p 1
  rw [← Finset.sum_mul_sum, h]
  ring

open Classical in
theorem reciprocalProductCompleteSum_classification
    (p : ℕ) [Fact p.Prime] (a b c : ZMod p) :
    reciprocalProductCompleteSum p a b c =
      if c = 0 then
        (if a = 0 then (p : ℂ) - 1 else -1) *
          (if b = 0 then (p : ℂ) - 1 else -1)
      else if a = 0 then
        if b = 0 then 1 - (p : ℂ) else 1
      else if b = 0 then 1
      else (p : ℂ) * normalizedKloosterman3 p (c * a * b) := by
  by_cases hc : c = 0
  · subst c
    simp only [ite_true, reciprocalProductCompleteSum, zero_div, zero_add]
    simp_rw [map_add_eq_mul]
    rw [← Finset.sum_mul_sum, stdAddChar_sum_units, stdAddChar_sum_units]
  · rw [ite_eq_right hc]
    have hleft (b : ZMod p) : reciprocalProductCompleteSum p 0 b c =
        -(if b = 0 then (p : ℂ) - 1 else -1) := by
      unfold reciprocalProductCompleteSum
      rw [Finset.sum_comm]
      have hinner (v : (ZMod p)ˣ) :
          (∑ u : (ZMod p)ˣ,
            ZMod.stdAddChar
              (c / ((u : ZMod p) * (v : ZMod p)) +
                0 * (u : ZMod p) + b * (v : ZMod p))) =
            -ZMod.stdAddChar (b * (v : ZMod p)) := by
        have hcv : c / (v : ZMod p) ≠ 0 := div_ne_zero hc v.ne_zero
        calc
          (∑ u : (ZMod p)ˣ,
              ZMod.stdAddChar
                (c / ((u : ZMod p) * (v : ZMod p)) +
                  0 * (u : ZMod p) + b * (v : ZMod p))) =
              (∑ u : (ZMod p)ˣ, ZMod.stdAddChar ((c / (v : ZMod p)) /
                (u : ZMod p))) * ZMod.stdAddChar (b * (v : ZMod p)) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro u _
            rw [← map_add_eq_mul]
            congr 1
            field_simp [u.ne_zero, v.ne_zero]
            ring
          _ = -ZMod.stdAddChar (b * (v : ZMod p)) := by
            rw [stdAddChar_sum_units_div, ite_eq_right hcv]
            ring
      simp_rw [hinner]
      rw [Finset.sum_neg_distrib, stdAddChar_sum_units]
    have hsym : reciprocalProductCompleteSum p a b c =
        reciprocalProductCompleteSum p b a c := by
      unfold reciprocalProductCompleteSum
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro u _
      congr 1
      simp only [mul_comm (u : ZMod p) (v : ZMod p)]
      ring
    by_cases ha : a = 0
    · subst a
      rw [ite_eq_left rfl, hleft]
      by_cases hb : b = 0 <;> simp [hb]
    · rw [ite_eq_right ha]
      by_cases hb : b = 0
      · subst b
        rw [ite_eq_left rfl, hsym, hleft]
        simp [ha]
      · rw [ite_eq_right hb]
        have hp0 : (p : ℂ) ≠ 0 := by
          exact_mod_cast (Fact.out : p.Prime).ne_zero
        calc
          reciprocalProductCompleteSum p a b c =
              reciprocalProductCompleteSum p 1 1 (c * a * b) := by
            unfold reciprocalProductCompleteSum
            refine Fintype.sum_equiv (Equiv.mulLeft (Units.mk0 a ha)) _ _ ?_
            intro u
            refine Fintype.sum_equiv (Equiv.mulLeft (Units.mk0 b hb)) _ _ ?_
            intro v
            simp only [Equiv.coe_mulLeft, Units.val_mul, Units.val_mk0, one_mul]
            congr 1
            field_simp [ha, hb, u.ne_zero, v.ne_zero]
          _ = (p : ℂ) * normalizedKloosterman3 p (c * a * b) := by
            rw [normalizedKloosterman3_eq_doubleUnitSum]
            rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul]

-- PrimeGaps186.lean, lines 64564–64588
theorem stdAddChar_coprime_crt
    (m n : ℕ) [NeZero m] [NeZero n] (hmn : m.Coprime n)
    (z : ZMod (m * n)) :
    ZMod.stdAddChar z =
      ZMod.stdAddChar ((n : ZMod m)⁻¹ * (ZMod.chineseRemainder hmn z).1) *
        ZMod.stdAddChar ((m : ZMod n)⁻¹ * (ZMod.chineseRemainder hmn z).2) := by
  have hbez : (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n = 1 := by
    simpa [hmn] using (Nat.gcd_eq_gcd_ab m n).symm
  have hinvm : (n : ZMod m)⁻¹ = (Nat.gcdB m n : ZMod m) := by
    apply ZMod.inv_eq_of_mul_eq_one
    simpa using congrArg (fun j : ℤ => (j : ZMod m)) hbez
  have hinvn : (m : ZMod n)⁻¹ = (Nat.gcdA m n : ZMod n) := by
    apply ZMod.inv_eq_of_mul_eq_one
    simpa using congrArg (fun j : ℤ => (j : ZMod n)) hbez
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective z
  rw [hinvm, hinvn]
  simp only [map_intCast, Prod.fst_intCast, Prod.snd_intCast,
    ← Int.cast_mul, ZMod.stdAddChar_coe]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  have hbezC : (m : ℂ) * (Nat.gcdA m n : ℂ) +
      (n : ℂ) * (Nat.gcdB m n : ℂ) = 1 := by exact_mod_cast hbez
  field_simp [NeZero.ne (m : ℂ), NeZero.ne (n : ℂ)]
  linear_combination -(j : ℂ) * hbezC

-- PrimeGaps186.lean, lines 65070–65074
theorem phaseCRT_map_inv {m n : ℕ} (f : ZMod m →+* ZMod n)
    {z : ZMod m} (hz : IsUnit z) : f z⁻¹ = (f z)⁻¹ := by
  symm
  apply ZMod.inv_eq_of_mul_eq_one
  rw [← map_mul, ZMod.mul_inv_of_unit z hz, map_one]

-- PrimeGaps186.lean, lines 67964–68209
section
open scoped FourierTransform RealInnerProductSpace

-- Reused from Target168PreUBase (vendor 67967..68055)

























































































theorem compactProfile_scaled_bounds
    (T Lw N t₀ : ℝ)
    (hT : 0 ≤ T) (hLw : 0 ≤ Lw) (hN : 0 < N)
    (ψ : ℝ → ℂ) (hψ : ContDiff ℝ 2 ψ)
    (hsupport : Function.support ψ ⊆ Set.Icc (-T) T)
    (hbound : ∀ t : ℝ,
      ‖ψ t‖ ≤ Lw ∧ ‖deriv ψ t‖ ≤ Lw ∧ ‖deriv (deriv ψ) t‖ ≤ Lw) :
    let w : ℝ → ℂ := fun x => ψ ((x - t₀) / N)
    MeasureTheory.Integrable w ∧ Differentiable ℝ w ∧
    MeasureTheory.Integrable (deriv w) ∧ Differentiable ℝ (deriv w) ∧
    MeasureTheory.Integrable (deriv (deriv w)) ∧
    (∫ x : ℝ, ‖w x‖) ≤ 2 * T * Lw * N ∧
    (∫ x : ℝ, ‖deriv (deriv w) x‖) ≤ 2 * T * Lw / N := by
  intro w
  let s : ℝ → ℝ := fun x => (x - t₀) / N
  have hsC : ContDiff ℝ 2 s := (contDiff_id.sub contDiff_const).div_const N
  have hwC : ContDiff ℝ 2 w := hψ.comp hsC
  have hwC' : ContDiff ℝ 1 (deriv w) := hwC.deriv'
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hsderiv (x : ℝ) : HasDerivAt s (1 / N) x :=
    ((hasDerivAt_id x).sub_const t₀).div_const N
  have hwderiv_fun : deriv w = fun x => (1 / N : ℝ) • deriv ψ (s x) := by
    funext x
    exact ((hψd (s x)).hasDerivAt.scomp x (hsderiv x)).deriv
  have hwderiv₂ (x : ℝ) : deriv (deriv w) x =
      (1 / N : ℝ) • ((1 / N : ℝ) • deriv (deriv ψ) (s x)) := by
    rw [hwderiv_fun]
    exact (((hψ.differentiable_deriv_two (s x)).hasDerivAt.scomp x
      (hsderiv x)).const_smul (1 / N : ℝ)).deriv
  have hsuppw : Function.support w ⊆ Set.Icc (t₀ - T * N) (t₀ + T * N) := by
    intro x hx
    have hh := hsupport (show (x - t₀) / N ∈ Function.support ψ from hx)
    constructor
    · have := (le_div_iff₀ hN).mp hh.1
      linarith
    · have := (div_le_iff₀ hN).mp hh.2
      linarith
  have htsw : tsupport w ⊆ Set.Icc (t₀ - T * N) (t₀ + T * N) :=
    closure_minimal hsuppw isClosed_Icc
  have hwcompact : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsuppw
  have hsuppw₂ : Function.support (deriv (deriv w)) ⊆
      Set.Icc (t₀ - T * N) (t₀ + T * N) :=
    (support_deriv_subset (f := deriv w)).trans
      ((tsupport_deriv_subset (f := w)).trans htsw)
  have hwi : Integrable w := hwC.continuous.integrable_of_hasCompactSupport hwcompact
  have hwi' : Integrable (deriv w) :=
    hwC'.continuous.integrable_of_hasCompactSupport hwcompact.deriv
  have hwi'' : Integrable (deriv (deriv w)) :=
    hwC'.continuous_deriv_one.integrable_of_hasCompactSupport hwcompact.deriv.deriv
  have hwbound (x : ℝ) : ‖w x‖ ≤ Lw := (hbound _).1
  have hwbound₂ (x : ℝ) : ‖deriv (deriv w) x‖ ≤ Lw / N ^ 2 := by
    simp only [hwderiv₂, norm_smul, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr hN)]
    calc
      _ ≤ (1 / N) * ((1 / N) * Lw) := by
        apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr hN.le)
        simpa only [mul_comm] using
          mul_le_mul (hbound (s x)).2.2 (le_refl (1 / N))
            (one_div_nonneg.mpr hN.le) hLw
      _ = Lw / N ^ 2 := by ring
  have hab : t₀ - T * N ≤ t₀ + T * N := by
    nlinarith [mul_nonneg hT hN.le]
  have hmass (f : ℝ → ℂ) (hf : Integrable f) (C : ℝ)
      (hs : Function.support f ⊆ Set.Icc (t₀ - T * N) (t₀ + T * N))
      (hC : ∀ x : ℝ, ‖f x‖ ≤ C) :
      (∫ x : ℝ, ‖f x‖) ≤ (2 * T * N) * C := by
    have hz : ∀ x : ℝ, x ∉ Set.Icc (t₀ - T * N) (t₀ + T * N) → ‖f x‖ = 0 := by
      intro x hx
      rw [Function.support_subset_iff'.mp hs x hx, norm_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    calc
      _ ≤ ∫ _x : ℝ in Set.Icc (t₀ - T * N) (t₀ + T * N), C :=
        setIntegral_mono_on hf.norm.integrableOn continuous_const.integrableOn_Icc
          measurableSet_Icc (fun x hx => hC x)
      _ = (2 * T * N) * C := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul]
        ring
  refine ⟨hwi, hwC.differentiable (by norm_num), hwi', hwC.differentiable_deriv_two,
    hwi'', ?_, ?_⟩
  · simpa only [mul_assoc, mul_left_comm, mul_comm] using
      hmass w hwi Lw hsuppw hwbound
  · calc
      _ ≤ (2 * T * N) * (Lw / N ^ 2) :=
        hmass (deriv (deriv w)) hwi'' (Lw / N ^ 2) hsuppw₂ hwbound₂
      _ = 2 * T * Lw / N := by
        field_simp

theorem compactProfile_fourier_decay_bound
    (T Lw N t₀ : ℝ)
    (hT : 0 ≤ T) (hLw : 0 ≤ Lw) (hN : 0 < N)
    (ψ : ℝ → ℂ) (hψ : ContDiff ℝ 2 ψ)
    (hsupport : Function.support ψ ⊆ Set.Icc (-T) T)
    (hbound : ∀ t : ℝ,
      ‖ψ t‖ ≤ Lw ∧ ‖deriv ψ t‖ ≤ Lw ∧ ‖deriv (deriv ψ) t‖ ≤ Lw) :
    let w : ℝ → ℂ := fun x => ψ ((x - t₀) / N)
    ∀ ξ : ℝ, ‖𝓕 w ξ‖ ≤ (8 * T) * Lw * N / (1 + N * |ξ|) ^ 2 := by
  intro w ξ
  obtain ⟨hw, hdw, hw₁, hdw₁, hw₂, hmass, hmass₂⟩ :=
    compactProfile_scaled_bounds T Lw N t₀ hT hLw hN ψ hψ hsupport hbound
  let F : ℝ := ‖𝓕 w ξ‖
  let y : ℝ := N * |ξ|
  let M : ℝ := 2 * T * Lw * N
  have hF : 0 ≤ F := norm_nonneg _
  have hy : 0 ≤ y := mul_nonneg hN.le (abs_nonneg _)
  have hnorm (f : ℝ → ℂ) : ‖𝓕 f ξ‖ ≤ ∫ x : ℝ, ‖f x‖ :=
    VectorFourier.norm_fourierIntegral_le_integral_norm
      Real.fourierChar volume (innerₗ ℝ) f ξ
  have hlow : F ≤ M := (hnorm w).trans hmass
  have hhigh : (2 * Real.pi * |ξ|) ^ 2 * F ≤ 2 * T * Lw / N := by
    have hD₁ := congrFun (Real.fourier_deriv hw hdw hw₁) ξ
    have hD₂ := congrFun (Real.fourier_deriv hw₁ hdw₁ hw₂) ξ
    have hDD : 𝓕 (deriv (deriv w)) ξ =
        (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ 2 • 𝓕 w ξ := by
      rw [hD₂, hD₁, smul_smul, pow_two]
    have hc : ‖2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)‖ =
        2 * Real.pi * |ξ| := by
      simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    calc
      _ = ‖(2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ 2 • 𝓕 w ξ‖ := by
        rw [norm_smul, norm_pow, hc]
      _ = ‖𝓕 (deriv (deriv w)) ξ‖ := congrArg norm hDD.symm
      _ ≤ ∫ x : ℝ, ‖deriv (deriv w) x‖ := hnorm _
      _ ≤ _ := hmass₂
  have hpi : 1 ≤ (2 * Real.pi) ^ 2 :=
    one_le_pow₀ (by linarith [Real.one_le_pi_div_two])
  have hweighted : y ^ 2 * F ≤ M := by
    have hh := mul_le_mul_of_nonneg_left hhigh (sq_nonneg N)
    have he : N ^ 2 * (2 * T * Lw / N) = M := by
      dsimp only [M]
      field_simp [hN.ne']
    have he' : N ^ 2 * ((2 * Real.pi * |ξ|) ^ 2 * F) =
        (2 * Real.pi) ^ 2 * (y ^ 2 * F) := by
      dsimp only [y]
      ring
    rw [he, he'] at hh
    exact (le_mul_of_one_le_left (mul_nonneg (sq_nonneg y) hF) hpi).trans hh
  have hquad : (1 + y) ^ 2 ≤ 2 * (1 + y ^ 2) := by
    simpa only [one_pow] using (add_sq_le (a := (1 : ℝ)) (b := y))
  have hfinal : (1 + y) ^ 2 * F ≤ 4 * M := by
    calc
      _ ≤ (2 * (1 + y ^ 2)) * F := mul_le_mul_of_nonneg_right hquad hF
      _ = 2 * F + 2 * (y ^ 2 * F) := by ring
      _ ≤ 2 * M + 2 * M := add_le_add
        (mul_le_mul_of_nonneg_left hlow (by norm_num))
        (mul_le_mul_of_nonneg_left hweighted (by norm_num))
      _ = _ := by ring
  change F ≤ (8 * T) * Lw * N / (1 + y) ^ 2
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < (1 + y) ^ 2)).2
  calc
    _ = (1 + y) ^ 2 * F := mul_comm _ _
    _ ≤ 4 * M := hfinal
    _ = _ := by dsimp only [M]; ring
end

-- PrimeGaps186.lean, lines 72874–72934
-- Reused from Target168PreUBase (vendor 72874..72934)




























































end PrimeGap186
end
#print axioms PrimeGap186.compactProfile_fourier_decay_bound
#print axioms PrimeGap186.exists_card_divisors_bound
#print axioms PrimeGap186.exists_primeFactors_power_bound
#print axioms PrimeGap186.normalizedKloosterman3
#print axioms PrimeGap186.normalizedKloosterman3_eq_doubleUnitSum
#print axioms PrimeGap186.normalizedKloosterman3_zero
#print axioms PrimeGap186.phaseCRT_map_inv
#print axioms PrimeGap186.reciprocalProductCompleteSum
#print axioms PrimeGap186.reciprocalProductCompleteSum_classification
#print axioms PrimeGap186.reciprocalSquare_integer_lattice_bounds
#print axioms PrimeGap186.stdAddChar_coprime_crt
#print axioms PrimeGap186.stdAddChar_sum
#print axioms PrimeGap186.stdAddChar_sum_units
#print axioms PrimeGap186.stdAddChar_sum_units_div
#print axioms PrimeGap186.sum_units_eq_sum_ite

-- IncidenceZeroMode.lean

/-!
# The actual prime-field zero mode of the incidence matrix

This file concerns the incidence matrix in Lemma 2.1 of the frozen
`incidence_and_many_primes.tex`. The reciprocal kernel is zero at its pole.
The zero mode is defined as its actual Gram matrix. No cancellation estimate,
Deligne bound, prime-distribution assertion, or desired Gram identity is assumed.
-/

noncomputable section

namespace PrimeGap182Audit

open Matrix
open scoped BigOperators ComplexOrder

variable {p : ℕ} [Fact p.Prime]

/-- The actual exponential `exp(2π i x/p)`. -/
abbrev incidenceCharacter (x : ZMod p) : ℂ := ZMod.stdAddChar x

/-- The reciprocal exponential with its pole removed. -/
def incidenceReciprocal (A x : ZMod p) : ℂ :=
  if x = 0 then 0 else incidenceCharacter (A / x)

/-- Actual incidence rows indexed by all pairs `(e,γ)`, including the zero rows. -/
def primeIncidenceMatrix (A : ZMod p) :
    Matrix (ZMod p × ZMod p) (ZMod p) ℂ :=
  fun z b => incidenceReciprocal A (z.1 * (z.2 + z.1 * b))

/-- The complete zero frequency, with no normalization. -/
def primeIncidenceZeroMode (A : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  (primeIncidenceMatrix A)ᴴ * primeIncidenceMatrix A

/-- The reciprocal-square matrix appearing in the exact zero-mode identity. -/
def reciprocalSquareMatrix (A : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  fun b b' => ∑ u : ZMod p,
    if u = 0 then 0 else incidenceCharacter (-A * (b' - b) / u ^ 2)

private theorem sum_omit_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℂ) (a : ι) :
    (∑ x, if x = a then 0 else f x) = (∑ x, f x) - f a := by
  calc
    _ = ∑ x, (f x - if x = a then f a else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : x = a <;> simp [h]
    _ = _ := by simp [Finset.sum_sub_distrib]

private theorem incidenceCharacter_star (x : ZMod p) :
    star (incidenceCharacter x) = incidenceCharacter (-x) := by
  have hp : 0 < ringChar (ZMod p) := by
    simpa only [ringChar.eq (ZMod p) p] using (Fact.out : p.Prime).pos
  exact AddChar.starComp_apply hp x

private theorem incidenceCharacter_sum_mul (c : ZMod p) (hc : c ≠ 0) :
    (∑ x : ZMod p, incidenceCharacter (x * c)) = 0 := by
  simpa [hc] using AddChar.sum_mulShift c (ZMod.isPrimitive_stdAddChar p)

private theorem incidenceCharacter_sum_div (c : ZMod p) (hc : c ≠ 0) :
    (∑ x : ZMod p, incidenceCharacter (c / x)) = 0 := by
  let e : ZMod p ≃ ZMod p :=
    { toFun := Inv.inv
      invFun := Inv.inv
      left_inv := inv_inv
      right_inv := inv_inv }
  calc
    _ = ∑ x : ZMod p, incidenceCharacter (x * c) := by
      simpa [e, div_eq_mul_inv, mul_comm] using
        e.sum_comp (fun x => incidenceCharacter (x * c))
    _ = 0 := incidenceCharacter_sum_mul c hc

private theorem incidenceCharacter_sum_div_nonzero (c : ZMod p) (hc : c ≠ 0) :
    (∑ x : ZMod p, if x = 0 then 0 else incidenceCharacter (c / x)) = -1 := by
  rw [sum_omit_one, incidenceCharacter_sum_div c hc]
  simp

private theorem incidenceCharacter_sum_one_nonzero :
    (∑ x : ZMod p, if x = 0 then (0 : ℂ) else 1) = (p : ℂ) - 1 := by
  rw [sum_omit_one]
  simp

private theorem reciprocalSquareMatrix_diagonal (A b : ZMod p) :
    reciprocalSquareMatrix A b b = (p : ℂ) - 1 := by
  simpa [reciprocalSquareMatrix] using incidenceCharacter_sum_one_nonzero (p := p)

/-- The exact invertible change of variables used for two distinct columns. -/
def incidencePairEquiv (b b' : ZMod p) (hbb : b ≠ b') :
    (ZMod p × ZMod p) ≃ (ZMod p × ZMod p) where
  toFun z := (z.2 + z.1 * b, z.2 + z.1 * b')
  invFun z := ((z.2 - z.1) / (b' - b), (b' * z.1 - b * z.2) / (b' - b))
  left_inv := by
    rintro ⟨e, g⟩
    have hd : b' - b ≠ 0 := sub_ne_zero.mpr hbb.symm
    apply Prod.ext <;> dsimp <;> field_simp <;> ring
  right_inv := by
    rintro ⟨u, v⟩
    have hd : b' - b ≠ 0 := sub_ne_zero.mpr hbb.symm
    apply Prod.ext <;> dsimp <;> field_simp <;> ring

private def offDiagonalKernel (c : ZMod p) (z : ZMod p × ZMod p) : ℂ :=
  if z.1 = 0 ∨ z.2 = 0 ∨ z.1 = z.2 then 0
  else incidenceCharacter (c / (z.1 * z.2))

private theorem incidence_offDiagonal_summand (A b b' : ZMod p) (hbb : b ≠ b')
    (z : ZMod p × ZMod p) :
    star (primeIncidenceMatrix A z b) * primeIncidenceMatrix A z b' =
      offDiagonalKernel (-A * (b' - b)) (incidencePairEquiv b b' hbb z) := by
  rcases z with ⟨e, g⟩
  have hd : b' - b ≠ 0 := sub_ne_zero.mpr hbb.symm
  by_cases he : e = 0
  · simp [primeIncidenceMatrix, incidenceReciprocal, incidencePairEquiv,
      offDiagonalKernel, he]
  by_cases hu : g + e * b = 0
  · simp [primeIncidenceMatrix, incidenceReciprocal, incidencePairEquiv,
      offDiagonalKernel, hu]
  by_cases hv : g + e * b' = 0
  · simp [primeIncidenceMatrix, incidenceReciprocal, incidencePairEquiv,
      offDiagonalKernel, hv]
  have huv : g + e * b ≠ g + e * b' := by
    intro h
    apply hbb
    exact (mul_left_cancel₀ he) (add_left_cancel h)
  simp only [primeIncidenceMatrix, incidenceReciprocal,
    ite_eq_right (mul_ne_zero he hu), ite_eq_right (mul_ne_zero he hv),
    incidencePairEquiv, Equiv.coe_fn_mk, offDiagonalKernel, hu, hv, huv,
    false_or, ↓reduceIte, incidenceCharacter_star]
  rw [← AddChar.map_add_eq_mul]
  congr 1
  field_simp
  ring

private theorem offDiagonalKernel_sum_row (c u : ZMod p) (hc : c ≠ 0) :
    (∑ v : ZMod p, offDiagonalKernel c (u, v)) =
      if u = 0 then 0 else (-1 - incidenceCharacter (c / u ^ 2)) := by
  by_cases hu : u = 0
  · simp [offDiagonalKernel, hu]
  have hrow : (∑ v : ZMod p, offDiagonalKernel c (u, v)) =
      (∑ v : ZMod p, if v = 0 then 0 else incidenceCharacter (c / (u * v))) -
        incidenceCharacter (c / u ^ 2) := by
    calc
      _ = ∑ v : ZMod p, if v = u then 0 else
          (if v = 0 then 0 else incidenceCharacter (c / (u * v))) := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv : v = 0 <;> by_cases huv : v = u <;>
          simp_all [offDiagonalKernel, eq_comm]
      _ = _ := by rw [sum_omit_one]; simp only [ite_eq_right hu, pow_two]
  rw [hrow, ite_eq_right hu]
  have hsum : (∑ v : ZMod p, if v = 0 then 0
      else incidenceCharacter (c / (u * v))) = -1 := by
    have hcu : c / u ≠ 0 := div_ne_zero hc hu
    simpa [div_div] using incidenceCharacter_sum_div_nonzero (c / u) hcu
  rw [hsum]

private theorem offDiagonalKernel_sum (c : ZMod p) (hc : c ≠ 0) :
    (∑ z : ZMod p × ZMod p, offDiagonalKernel c z) =
      -((p : ℂ) - 1) -
        ∑ u : ZMod p, if u = 0 then 0 else incidenceCharacter (c / u ^ 2) := by
  rw [Fintype.sum_prod_type]
  simp_rw [offDiagonalKernel_sum_row c _ hc]
  calc
    _ = ∑ u : ZMod p, (-(if u = 0 then (0 : ℂ) else 1) -
        (if u = 0 then 0 else incidenceCharacter (c / u ^ 2))) := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : u = 0 <;> simp [hu]
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        incidenceCharacter_sum_one_nonzero]

theorem primeIncidenceZeroMode_offDiagonal (A b b' : ZMod p)
    (hA : A ≠ 0) (hbb : b ≠ b') :
    primeIncidenceZeroMode A b b' = -((p : ℂ) - 1) - reciprocalSquareMatrix A b b' := by
  have hc : -A * (b' - b) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hA) (sub_ne_zero.mpr hbb.symm)
  change (∑ z, star (primeIncidenceMatrix A z b) * primeIncidenceMatrix A z b') = _
  calc
    _ = ∑ z, offDiagonalKernel (-A * (b' - b)) z :=
      Fintype.sum_equiv (incidencePairEquiv b b' hbb) _ _
        (incidence_offDiagonal_summand A b b' hbb)
    _ = _ := offDiagonalKernel_sum _ hc

private theorem incidenceReciprocal_star_mul_self (A x : ZMod p) :
    star (incidenceReciprocal A x) * incidenceReciprocal A x =
      if x = 0 then 0 else 1 := by
  by_cases hx : x = 0
  · simp [incidenceReciprocal, hx]
  simp only [incidenceReciprocal, ite_eq_right hx, incidenceCharacter_star]
  rw [← AddChar.map_add_eq_mul]
  simp

theorem primeIncidenceZeroMode_diagonal (A b : ZMod p) :
    primeIncidenceZeroMode A b b = ((p : ℂ) - 1) ^ 2 := by
  change (∑ z, star (primeIncidenceMatrix A z b) * primeIncidenceMatrix A z b) = _
  rw [Fintype.sum_prod_type]
  simp only [primeIncidenceMatrix, incidenceReciprocal_star_mul_self]
  have hinner (e : ZMod p) :
      (∑ g : ZMod p, if e * (g + e * b) = 0 then (0 : ℂ) else 1) =
        if e = 0 then 0 else ((p : ℂ) - 1) := by
    by_cases he : e = 0
    · simp [he]
    simp only [mul_eq_zero, he, false_or]
    calc
      _ = ∑ g : ZMod p, if g = 0 then (0 : ℂ) else 1 :=
        Equiv.sum_comp (Equiv.addRight (e * b))
          (fun g => if g = 0 then (0 : ℂ) else 1)
      _ = _ := incidenceCharacter_sum_one_nonzero
  simp_rw [hinner]
  rw [sum_omit_one]
  simp
  ring

/-- The exact matrix identity at manuscript lines 146--151, also valid at `p=2`. -/
theorem primeIncidenceZeroMode_identity (A : ZMod p) (hA : A ≠ 0) :
    primeIncidenceZeroMode A =
      ((p : ℂ) ^ 2 - 1) • (1 : Matrix (ZMod p) (ZMod p) ℂ) -
        ((p : ℂ) - 1) • (Matrix.of fun _ _ => 1) - reciprocalSquareMatrix A := by
  ext b b'
  by_cases hbb : b = b'
  · subst b'
    simp only [primeIncidenceZeroMode_diagonal, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.of_apply, reciprocalSquareMatrix_diagonal]
    ring
  · simp only [primeIncidenceZeroMode_offDiagonal A b b' hA hbb,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hbb,
      smul_eq_mul, mul_zero, Matrix.of_apply, mul_one, zero_sub]

/-- Actual reciprocal-square feature rows whose Gram matrix is `S₀`. -/
def reciprocalSquareFeatures (A : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  fun u b => if u = 0 then 0 else incidenceCharacter (-A * b / u ^ 2)

theorem reciprocalSquareMatrix_eq_gram (A : ZMod p) :
    reciprocalSquareMatrix A =
      (reciprocalSquareFeatures A)ᴴ * reciprocalSquareFeatures A := by
  ext b b'
  simp only [reciprocalSquareMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : u = 0
  · simp [reciprocalSquareFeatures, hu]
  simp only [reciprocalSquareFeatures, ite_eq_right hu, incidenceCharacter_star]
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem reciprocalSquareMatrix_posSemidef (A : ZMod p) :
    (reciprocalSquareMatrix A).PosSemidef := by
  rw [reciprocalSquareMatrix_eq_gram]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem primeIncidenceZeroMode_posSemidef (A : ZMod p) :
    (primeIncidenceZeroMode A).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

/-- The sharp, constant-one prime-field mean bound, expressed in Loewner order. -/
theorem primeIncidenceZeroMode_le (A : ZMod p) (hA : A ≠ 0) :
    (((p : ℂ) ^ 2) • (1 : Matrix (ZMod p) (ZMod p) ℂ) -
      primeIncidenceZeroMode A).PosSemidef := by
  have hJ : (Matrix.of fun _ _ : ZMod p => (1 : ℂ)).PosSemidef := by
    simpa [Matrix.vecMulVec] using
      Matrix.posSemidef_vecMulVec_star_self (fun _ : ZMod p => (1 : ℂ))
  have hp : (0 : ℂ) ≤ (p : ℂ) - 1 := by
    rw [Complex.nonneg_iff]
    constructor
    · simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re]
      exact sub_nonneg.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    · simp
  have hsum := (Matrix.PosSemidef.one (n := ZMod p) (R := ℂ)).add
    ((hJ.smul hp).add (reciprocalSquareMatrix_posSemidef A))
  convert hsum using 1
  rw [primeIncidenceZeroMode_identity A hA]
  ext b b'
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

#print axioms primeIncidenceZeroMode_offDiagonal
#print axioms primeIncidenceZeroMode_diagonal
#print axioms primeIncidenceZeroMode_identity
#print axioms reciprocalSquareMatrix_eq_gram
#print axioms reciprocalSquareMatrix_posSemidef
#print axioms primeIncidenceZeroMode_posSemidef
#print axioms primeIncidenceZeroMode_le

end PrimeGap182Audit

end

-- IncidenceCompletion.lean

/-!
# Exact finite completion of a weighted incidence Gram form

The Fourier transform is joint in the two row coordinates. The zero mode is
kept separate, so its coefficient is the full row-weight mass. The matrix norm
is the Euclidean operator norm, not the entrywise maximum norm.

The final estimate has explicit hypotheses on the actual nonzero finite
matrices. It is not an asymptotic Type II estimate and assumes no such estimate.
The sharp prime zero-mode input is the previously proved and attributed
`IncidenceZeroMode` module.
-/

noncomputable section

namespace PrimeGap182Audit

open Matrix WithLp
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

variable {q : ℕ} [NeZero q]

/-- The actual two-coordinate additive character, with positive sign. -/
def incidenceJointChar (ξ z : ZMod q × ZMod q) : ℂ :=
  ZMod.stdAddChar (ξ.1 * z.1 + ξ.2 * z.2)

/-- The unnormalized joint finite Fourier transform, with negative sign. -/
def incidenceJointDFT (f : ZMod q × ZMod q → ℂ) (ξ : ZMod q × ZMod q) : ℂ :=
  ∑ z, f z * incidenceJointChar ξ (-z)

private theorem incidence_char_sum (a : ZMod q) :
    (∑ t : ZMod q, ZMod.stdAddChar (t * a)) = if a = 0 then (q : ℂ) else 0 := by
  simpa using AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar q)

theorem incidenceJointChar_sum (z : ZMod q × ZMod q) :
    (∑ ξ, incidenceJointChar ξ z) = if z = 0 then (q : ℂ) ^ 2 else 0 := by
  simp only [incidenceJointChar, Fintype.sum_prod_type,
    AddChar.map_add_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [incidence_char_sum, incidence_char_sum]
  by_cases h₁ : z.1 = 0 <;> by_cases h₂ : z.2 = 0 <;>
    simp [h₁, h₂, Prod.ext_iff, pow_two]

theorem incidenceJointChar_sub (ξ y z : ZMod q × ZMod q) :
    incidenceJointChar ξ (-y) * incidenceJointChar ξ z =
      incidenceJointChar ξ (z - y) := by
  rw [incidenceJointChar, incidenceJointChar, ← AddChar.map_add_eq_mul]
  congr 1
  dsimp [incidenceJointChar]
  ring

theorem incidenceJointDFT_zero (f : ZMod q × ZMod q → ℂ) :
    incidenceJointDFT f 0 = ∑ z, f z := by
  simp [incidenceJointDFT, incidenceJointChar]

theorem incidenceJointDFT_inversion (f : ZMod q × ZMod q → ℂ)
    (z : ZMod q × ZMod q) :
    ((q : ℂ) ^ 2)⁻¹ * ∑ ξ, incidenceJointDFT f ξ * incidenceJointChar ξ z = f z := by
  have hsum : (∑ ξ, incidenceJointDFT f ξ * incidenceJointChar ξ z) =
      (q : ℂ) ^ 2 * f z := by
    simp only [incidenceJointDFT, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, incidenceJointChar_sub, ← Finset.mul_sum,
      incidenceJointChar_sum, sub_eq_zero]
    simp [mul_comm]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (NeZero.ne _)), one_mul]

/-- Joint finite Fourier completion; the weight need not factor in its coordinates. -/
theorem incidenceJointDFT_completion (f g : ZMod q × ZMod q → ℂ) :
    (∑ z, f z * g z) = ((q : ℂ) ^ 2)⁻¹ *
      ∑ ξ, incidenceJointDFT f ξ * ∑ z, incidenceJointChar ξ z * g z := by
  calc
    _ = ∑ z, (((q : ℂ) ^ 2)⁻¹ *
        ∑ ξ, incidenceJointDFT f ξ * incidenceJointChar ξ z) * g z := by
      simp only [incidenceJointDFT_inversion]
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]

/-- The actual matrix `Rᴴ diag(w) R`, permitting complex Fourier weights. -/
def incidenceWeightedGram (R : Matrix ρ ι ℂ) (w : ρ → ℂ) : Matrix ι ι ℂ :=
  Rᴴ * (diagonal w * R)

/-- The actual unnormalized Gram mode `Rᴴ diag(ψ_ξ) R`. -/
def incidenceMode (R : Matrix (ZMod q × ZMod q) ι ℂ)
    (ξ : ZMod q × ZMod q) : Matrix ι ι ℂ :=
  incidenceWeightedGram R (incidenceJointChar ξ)

/-- The squared Euclidean norm written without a norm-instance ambiguity. -/
def incidenceVectorEnergy (c : ι → ℂ) : ℝ := ∑ b, ‖c b‖ ^ 2

/-- The weighted squared norm of the actual response `R *ᵥ c`. -/
def incidenceRowEnergy (R : Matrix ρ ι ℂ) (W : ρ → ℝ) (c : ι → ℂ) : ℝ :=
  ∑ z, W z * ‖(R *ᵥ c) z‖ ^ 2

omit [DecidableEq ι] in
theorem incidenceWeightedGram_quadratic (R : Matrix ρ ι ℂ)
    (w : ρ → ℂ) (c : ι → ℂ) :
    star c ⬝ᵥ (incidenceWeightedGram R w *ᵥ c) =
      ∑ z, w z * (‖(R *ᵥ c) z‖ ^ 2 : ℝ) := by
  rw [incidenceWeightedGram, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_conjTranspose, star_star, ← mulVec_mulVec]
  simp only [dotProduct, Pi.star_apply, mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro z _
  rw [← mul_assoc, mul_comm (star _), mul_assoc]
  simp only [← starRingEnd_apply, RCLike.conj_mul, Complex.ofReal_pow]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem incidenceWeightedGram_apply (R : Matrix ρ ι ℂ)
    (w : ρ → ℂ) (b b' : ι) :
    incidenceWeightedGram R w b b' = ∑ z, w z * star (R z b) * R z b' := by
  rw [incidenceWeightedGram, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_mul]
  apply Finset.sum_congr rfl
  intro z _
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem incidenceMode_zero (R : Matrix (ZMod q × ZMod q) ι ℂ) :
    incidenceMode R 0 = Rᴴ * R := by
  have hchar : incidenceJointChar (0 : ZMod q × ZMod q) = fun _ => (1 : ℂ) := by
    funext z
    simp [incidenceJointChar]
  simp [incidenceMode, incidenceWeightedGram, hchar, diagonal_one]

omit [Fintype ι] [DecidableEq ι] in
theorem incidenceWeightedGram_completion (R : Matrix (ZMod q × ZMod q) ι ℂ)
    (w : ZMod q × ZMod q → ℂ) :
    incidenceWeightedGram R w =
      ((q : ℂ) ^ 2)⁻¹ • ∑ ξ, incidenceJointDFT w ξ • incidenceMode R ξ := by
  ext b b'
  simp only [incidenceMode, incidenceWeightedGram_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul]
  simpa only [mul_assoc] using
    incidenceJointDFT_completion w (fun z => star (R z b) * R z b')

theorem incidence_quadratic_norm_le (D : Matrix ι ι ℂ) (c : ι → ℂ) :
    ‖star c ⬝ᵥ (D *ᵥ c)‖ ≤ ‖D‖ * incidenceVectorEnergy c := by
  let x : EuclideanSpace ℂ ι := toLp 2 c
  have hi : inner ℂ x (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) D x) =
      star c ⬝ᵥ (D *ᵥ c) := by
    simp [x, PiLp.inner_apply, RCLike.inner_apply, dotProduct, mul_comm]
  rw [← hi]
  calc
    _ ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) D x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖D‖ * ‖x‖) := by
      exact mul_le_mul_of_nonneg_left
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) D |>.le_opNorm x) (norm_nonneg _)
    _ = ‖D‖ * incidenceVectorEnergy c := by
      rw [mul_left_comm, ← pow_two, PiLp.norm_sq_eq_of_L2]
      rfl

omit [DecidableEq ι] in
theorem incidenceVectorEnergy_nonneg (c : ι → ℂ) : 0 ≤ incidenceVectorEnergy c :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq ι] in
theorem incidenceVectorEnergy_cast (c : ι → ℂ) :
    star c ⬝ᵥ c = (incidenceVectorEnergy c : ℂ) := by
  simp [dotProduct, incidenceVectorEnergy, ← starRingEnd_apply, RCLike.conj_mul]

omit [DecidableEq ι] in
theorem incidenceRowEnergy_completion (R : Matrix (ZMod q × ZMod q) ι ℂ)
    (W : ZMod q × ZMod q → ℝ) (c : ι → ℂ) :
    (incidenceRowEnergy R W c : ℂ) = ((q : ℂ) ^ 2)⁻¹ *
      ∑ ξ, incidenceJointDFT (fun z => (W z : ℂ)) ξ *
        (star c ⬝ᵥ (incidenceMode R ξ *ᵥ c)) := by
  simpa only [incidenceRowEnergy, Complex.ofReal_sum, Complex.ofReal_mul,
    incidenceMode, incidenceWeightedGram_quadratic] using
    incidenceJointDFT_completion (fun z => (W z : ℂ))
      (fun z => (‖(R *ᵥ c) z‖ ^ 2 : ℝ))

omit [DecidableEq ι] in
theorem incidenceMode_zero_quadratic (R : Matrix (ZMod q × ZMod q) ι ℂ)
    (c : ι → ℂ) :
    star c ⬝ᵥ (incidenceMode R 0 *ᵥ c) = (incidenceVectorEnergy (R *ᵥ c) : ℂ) := by
  rw [incidenceMode_zero, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_conjTranspose, star_star, incidenceVectorEnergy_cast]

omit [DecidableEq ι] in
/-- Exact separation of the full zero-frequency mass from the other modes. -/
theorem incidenceRowEnergy_completion_re (R : Matrix (ZMod q × ZMod q) ι ℂ)
    (W : ZMod q × ZMod q → ℝ) (c : ι → ℂ) :
    incidenceRowEnergy R W c = ((q : ℝ) ^ 2)⁻¹ *
      ((∑ z, W z) * incidenceVectorEnergy (R *ᵥ c) +
        ∑ ξ ∈ Finset.univ.erase 0,
          (incidenceJointDFT (fun z => (W z : ℂ)) ξ *
            (star c ⬝ᵥ (incidenceMode R ξ *ᵥ c))).re) := by
  have h := incidenceRowEnergy_completion R W c
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0),
    incidenceJointDFT_zero, incidenceMode_zero_quadratic] at h
  have hq : ((q : ℂ) ^ 2)⁻¹ = (((q : ℝ) ^ 2)⁻¹ : ℝ) := by
    simp only [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [hq, ← Complex.ofReal_sum] at h
  have hre := congrArg Complex.re h
  simpa only [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.add_re,
    Complex.re_sum, add_comm] using hre

/-- Completion with the exact zero-mode energy and only explicit local operator bounds. -/
theorem incidenceRowEnergy_le_modes (R : Matrix (ZMod q × ZMod q) ι ℂ)
    (W : ZMod q × ZMod q → ℝ) (c : ι → ℂ)
    (B : ZMod q × ZMod q → ℝ)
    (hB : ∀ ξ, ξ ≠ 0 → ‖incidenceMode R ξ‖ ≤ B ξ) :
    incidenceRowEnergy R W c ≤ ((q : ℝ) ^ 2)⁻¹ *
      ((∑ z, W z) * incidenceVectorEnergy (R *ᵥ c) +
        (∑ ξ ∈ Finset.univ.erase 0,
          ‖incidenceJointDFT (fun z => (W z : ℂ)) ξ‖ * B ξ) * incidenceVectorEnergy c) := by
  rw [incidenceRowEnergy_completion_re]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg _))
  apply add_le_add le_rfl
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro ξ hξ
  have hQ : ‖star c ⬝ᵥ (incidenceMode R ξ *ᵥ c)‖ ≤ B ξ * incidenceVectorEnergy c :=
    (incidence_quadratic_norm_le _ c).trans
      (mul_le_mul_of_nonneg_right (hB ξ (Finset.mem_erase.mp hξ).1)
        (incidenceVectorEnergy_nonneg c))
  exact (Complex.re_le_norm _).trans (by
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hQ (norm_nonneg _))

omit [DecidableEq ρ] in
/-- A Loewner Gram bound controls the actual unweighted response energy. -/
theorem incidenceVectorEnergy_image_le (R : Matrix ρ ι ℂ) (C : ℝ)
    (hR : ((C : ℂ) • (1 : Matrix ι ι ℂ) - Rᴴ * R).PosSemidef)
    (c : ι → ℂ) :
    incidenceVectorEnergy (R *ᵥ c) ≤ C * incidenceVectorEnergy c := by
  have h := hR.dotProduct_mulVec_nonneg c
  have hgram : star c ⬝ᵥ ((Rᴴ * R) *ᵥ c) =
      (incidenceVectorEnergy (R *ᵥ c) : ℂ) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose,
      star_star, incidenceVectorEnergy_cast]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hgram,
    incidenceVectorEnergy_cast] at h
  have hre := (Complex.nonneg_iff.mp h).1
  simpa only [Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re,
    sub_nonneg] using hre

variable {p : ℕ} [Fact p.Prime]

/-- The actual prime-field mode, with the same reciprocal/pole convention as the manuscript. -/
def primeIncidenceMode (A : ZMod p) (ξ : ZMod p × ZMod p) :
    Matrix (ZMod p) (ZMod p) ℂ :=
  incidenceMode (primeIncidenceMatrix A) ξ

theorem primeIncidenceMode_zero (A : ZMod p) :
    primeIncidenceMode A 0 = primeIncidenceZeroMode A :=
  incidenceMode_zero _

theorem primeIncidenceVectorEnergy_le (A : ZMod p) (hA : A ≠ 0)
    (c : ZMod p → ℂ) :
    incidenceVectorEnergy (primeIncidenceMatrix A *ᵥ c) ≤
      (p : ℝ) ^ 2 * incidenceVectorEnergy c := by
  apply incidenceVectorEnergy_image_le
  simpa only [Complex.ofReal_pow, Complex.ofReal_natCast, primeIncidenceZeroMode] using
    primeIncidenceZeroMode_le A hA

/-- Sharp mean plus completed nonzero modes. The only cancellation hypotheses
are bounds on the actual nonzero finite matrices, in the Euclidean operator norm. -/
theorem primeIncidenceRowEnergy_le (A : ZMod p) (hA : A ≠ 0)
    (W : ZMod p × ZMod p → ℝ) (hW : ∀ z, 0 ≤ W z)
    (c : ZMod p → ℂ) (B : ZMod p × ZMod p → ℝ)
    (hB : ∀ ξ, ξ ≠ 0 → ‖primeIncidenceMode A ξ‖ ≤ B ξ) :
    incidenceRowEnergy (primeIncidenceMatrix A) W c ≤
      ((∑ z, W z) + ((p : ℝ) ^ 2)⁻¹ *
        ∑ ξ ∈ Finset.univ.erase 0,
          ‖incidenceJointDFT (fun z => (W z : ℂ)) ξ‖ * B ξ) *
        incidenceVectorEnergy c := by
  have hmean := primeIncidenceVectorEnergy_le A hA c
  have hmass : 0 ≤ ∑ z, W z := Finset.sum_nonneg fun z _ => hW z
  calc
    _ ≤ ((p : ℝ) ^ 2)⁻¹ *
        ((∑ z, W z) * incidenceVectorEnergy (primeIncidenceMatrix A *ᵥ c) +
          (∑ ξ ∈ Finset.univ.erase 0,
            ‖incidenceJointDFT (fun z => (W z : ℂ)) ξ‖ * B ξ) * incidenceVectorEnergy c) :=
      incidenceRowEnergy_le_modes _ W c B hB
    _ ≤ ((p : ℝ) ^ 2)⁻¹ *
        ((∑ z, W z) * ((p : ℝ) ^ 2 * incidenceVectorEnergy c) +
          (∑ ξ ∈ Finset.univ.erase 0,
            ‖incidenceJointDFT (fun z => (W z : ℂ)) ξ‖ * B ξ) * incidenceVectorEnergy c) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hmean hmass) le_rfl)
        (inv_nonneg.mpr (sq_nonneg _))
    _ = _ := by
      have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      field_simp

#print axioms incidenceJointDFT_inversion
#print axioms incidenceJointDFT_completion
#print axioms incidenceWeightedGram_completion
#print axioms incidence_quadratic_norm_le
#print axioms incidenceRowEnergy_completion_re
#print axioms incidenceRowEnergy_le_modes
#print axioms incidenceVectorEnergy_image_le
#print axioms primeIncidenceRowEnergy_le

end PrimeGap182Audit

end

-- IncidenceCirculant.lean

/-!
# Euclidean norm of an actual finite circulant

The unnormalized character matrix is proved to have Gram matrix `p I`.
Consequently the norm bound below follows from the actual finite Fourier
eigenvalues; no diagonalization or contraction assertion is supplied as a
hypothesis. The only imported 186 ingredients used here are exact finite
character identities.
-/

noncomputable section

namespace PrimeGap182Audit

open Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

variable {p : ℕ} [Fact p.Prime]

def incidenceFourierMatrix : Matrix (ZMod p) (ZMod p) ℂ :=
  fun x s => ZMod.stdAddChar (s * x)

private theorem incidence_char_star (t : ZMod p) :
    star (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  have hp : 0 < ringChar (ZMod p) := by
    simpa only [ringChar.eq (ZMod p) p] using (Fact.out : p.Prime).pos
  exact AddChar.starComp_apply hp t

theorem incidenceFourierMatrix_star_mul :
    (incidenceFourierMatrix (p := p))ᴴ * incidenceFourierMatrix =
      (p : ℂ) • (1 : Matrix (ZMod p) (ZMod p) ℂ) := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, incidenceFourierMatrix,
    incidence_char_star, ← AddChar.map_add_eq_mul]
  have heq (x : ZMod p) : -(s * x) + t * x = (t - s) * x := by ring
  simp_rw [heq]
  rw [PrimeGap186.stdAddChar_sum]
  by_cases h : s = t <;> simp [h, sub_eq_zero, eq_comm]

theorem incidenceFourierMatrix_mul_star :
    incidenceFourierMatrix * (incidenceFourierMatrix (p := p))ᴴ =
      (p : ℂ) • (1 : Matrix (ZMod p) (ZMod p) ℂ) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, incidenceFourierMatrix,
    incidence_char_star, ← AddChar.map_add_eq_mul]
  have heq (s : ZMod p) : s * x + -(s * y) = (x - y) * s := by ring
  simp_rw [heq]
  rw [PrimeGap186.stdAddChar_sum]
  by_cases h : x = y <;> simp [h, sub_eq_zero]

theorem incidenceFourierMatrix_norm_sq :
    ‖incidenceFourierMatrix (p := p)‖ ^ 2 = (p : ℝ) := by
  rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self,
    incidenceFourierMatrix_star_mul, norm_smul, norm_one, mul_one, Complex.norm_natCast]

/-- Actual Fourier diagonalization, with the negative-sign DFT convention. -/
theorem incidenceCirculant_mul_fourier (v : ZMod p → ℂ) :
    Matrix.circulant v * incidenceFourierMatrix =
      incidenceFourierMatrix * diagonal (ZMod.dft v) := by
  ext x s
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [Matrix.circulant_apply, incidenceFourierMatrix, ZMod.dft_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subLeft x) _ _ ?_
  intro y
  simp only [Equiv.subLeft_apply]
  rw [← mul_assoc, ← AddChar.map_add_eq_mul,
    show s * x + -((x - y) * s) = s * y by ring]
  exact mul_comm _ _

theorem incidenceCirculant_factorization (v : ZMod p → ℂ) :
    Matrix.circulant v = (p : ℂ)⁻¹ •
      (incidenceFourierMatrix * diagonal (ZMod.dft v) *
        (incidenceFourierMatrix (p := p))ᴴ) := by
  rw [← incidenceCirculant_mul_fourier, Matrix.mul_assoc,
    incidenceFourierMatrix_mul_star, Matrix.mul_smul, Matrix.mul_one,
    smul_smul, inv_mul_cancel₀ (NeZero.ne _), one_smul]

/-- The Euclidean operator norm is controlled by the actual Fourier eigenvalues. -/
theorem incidenceCirculant_norm_le (v : ZMod p → ℂ) (L : ℝ) (hL : 0 ≤ L)
    (hv : ∀ s, ‖ZMod.dft v s‖ ≤ L) :
    ‖Matrix.circulant v‖ ≤ L := by
  have hdiag : ‖(diagonal (ZMod.dft v) : Matrix (ZMod p) (ZMod p) ℂ)‖ ≤ L := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hL).mpr hv
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  calc
    _ = (p : ℝ)⁻¹ *
        ‖incidenceFourierMatrix * diagonal (ZMod.dft v) *
          (incidenceFourierMatrix (p := p))ᴴ‖ := by
      rw [incidenceCirculant_factorization, norm_smul, norm_inv, Complex.norm_natCast]
    _ ≤ (p : ℝ)⁻¹ *
        ((‖incidenceFourierMatrix (p := p)‖ * L) * ‖incidenceFourierMatrix (p := p)‖) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp.le)
      calc
        _ ≤ ‖incidenceFourierMatrix * diagonal (ZMod.dft v)‖ *
            ‖(incidenceFourierMatrix (p := p))ᴴ‖ := norm_mul_le _ _
        _ ≤ (‖incidenceFourierMatrix (p := p)‖ * L) *
            ‖incidenceFourierMatrix (p := p)‖ := by
          rw [Matrix.l2_opNorm_conjTranspose]
          exact mul_le_mul_of_nonneg_right
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hdiag (norm_nonneg _)))
            (norm_nonneg _)
    _ = L := by
      calc
        _ = (p : ℝ)⁻¹ * (‖incidenceFourierMatrix (p := p)‖ ^ 2 * L) := by ring
        _ = L := by rw [incidenceFourierMatrix_norm_sq, ← mul_assoc,
          inv_mul_cancel₀ hp.ne', one_mul]

#print axioms incidenceFourierMatrix_star_mul
#print axioms incidenceFourierMatrix_mul_star
#print axioms incidenceFourierMatrix_norm_sq
#print axioms incidenceCirculant_mul_fourier
#print axioms incidenceCirculant_factorization
#print axioms incidenceCirculant_norm_le

end PrimeGap182Audit

end

-- IncidenceRankFour.lean

/-!
# The reciprocal rank-three circulant from an explicit rank-four scalar bound

`incidenceKloosterman4Raw` is the actual three-unit parametrization of the
unnormalized rank-four Kloosterman sum. The fourth variable is `c/(u*v*w)`.
`IncidenceRankFourBound` is an explicit local finite-sum hypothesis, not an
axiom. Every Fourier identity and the resulting Euclidean matrix norm bound
is proved from that scalar premise and the existing exact rank-three formula.
-/

noncomputable section

namespace PrimeGap182Audit

open Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

variable {p : ℕ} [Fact p.Prime]

/-- The unnormalized rank-four sum in its three-unit parametrization. -/
def incidenceKloosterman4Raw (c : ZMod p) : ℂ :=
  ∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ, ∑ w : (ZMod p)ˣ,
    ZMod.stdAddChar ((u : ZMod p) + (v : ZMod p) + (w : ZMod p) +
      c / ((u : ZMod p) * (v : ZMod p) * (w : ZMod p)))

/-- The exact external scalar input: Deligne's rank-four bound at nonzero arguments. -/
def IncidenceRankFourBound (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ c : ZMod p, c ≠ 0 →
    ‖incidenceKloosterman4Raw c‖ ≤ 4 * (p : ℝ) * Real.sqrt (p : ℝ)

/-- The actual kernel of manuscript `L_a`, with the diagonal removed. -/
def incidenceReciprocalKl3Kernel (a d : ZMod p) : ℂ :=
  if d = 0 then 0 else PrimeGap186.normalizedKloosterman3 p (a / d)

/-- At the arguments used by Deligne, the unit parametrization equals the
actual four-variable product-constraint sum. -/
theorem incidenceKloosterman4Raw_eq_hypersurface (c : ZMod p) (hc : c ≠ 0) :
    incidenceKloosterman4Raw c =
      ∑ u : ZMod p, ∑ v : ZMod p, ∑ w : ZMod p, ∑ t : ZMod p,
        if u * v * w * t = c then ZMod.stdAddChar (u + v + w + t) else 0 := by
  have hinner (u v w : ZMod p) :
      (∑ t : ZMod p,
        if u * v * w * t = c then ZMod.stdAddChar (u + v + w + t) else 0) =
        if u * v * w = 0 then 0 else
          ZMod.stdAddChar (u + v + w + c / (u * v * w)) := by
    by_cases hprod : u * v * w = 0
    · simp [hprod, Ne.symm hc]
    · have hcond (t : ZMod p) : u * v * w * t = c ↔ t = c / (u * v * w) := by
        constructor
        · intro ht
          exact (eq_div_iff hprod).mpr (by simpa [mul_comm] using ht)
        · intro ht
          simpa [mul_comm] using (eq_div_iff hprod).mp ht
      simp [hcond, hprod]
  simp_rw [hinner]
  unfold incidenceKloosterman4Raw
  rw [PrimeGap186.sum_units_eq_sum_ite p (fun u : ZMod p =>
    ∑ v : (ZMod p)ˣ, ∑ w : (ZMod p)ˣ,
      ZMod.stdAddChar (u + (v : ZMod p) + (w : ZMod p) +
        c / (u * (v : ZMod p) * (w : ZMod p))))]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : u = 0
  · simp [hu]
  rw [ite_eq_left hu, PrimeGap186.sum_units_eq_sum_ite p (fun v : ZMod p =>
    ∑ w : (ZMod p)ˣ, ZMod.stdAddChar (u + v + (w : ZMod p) +
      c / (u * v * (w : ZMod p))))]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v = 0
  · simp [hv]
  rw [ite_eq_left hv, PrimeGap186.sum_units_eq_sum_ite p (fun w : ZMod p =>
    ZMod.stdAddChar (u + v + w + c / (u * v * w)))]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : w = 0 <;> simp [hu, hv, hw]

theorem incidenceKloosterman4Raw_zero : incidenceKloosterman4Raw (0 : ZMod p) = -1 := by
  have hs : (∑ u : (ZMod p)ˣ, ZMod.stdAddChar (u : ZMod p)) = -1 := by
    simpa using PrimeGap186.stdAddChar_sum_units p 1
  simp only [incidenceKloosterman4Raw, zero_div, add_zero, AddChar.map_add_eq_mul]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, hs]
  norm_num

theorem incidenceReciprocalKl3_dft_units (a s : ZMod p) :
    ZMod.dft (incidenceReciprocalKl3Kernel a) s =
      ∑ d : (ZMod p)ˣ, PrimeGap186.normalizedKloosterman3 p (a / (d : ZMod p)) *
        ZMod.stdAddChar (-s * (d : ZMod p)) := by
  rw [PrimeGap186.sum_units_eq_sum_ite p (fun d : ZMod p =>
    PrimeGap186.normalizedKloosterman3 p (a / d) * ZMod.stdAddChar (-s * d)),
    ZMod.dft_apply]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d = 0
  · simp [incidenceReciprocalKl3Kernel, hd]
  · simp [incidenceReciprocalKl3Kernel, hd, smul_eq_mul, mul_comm]

private theorem incidenceReciprocalKl3_unit_term (a s : ZMod p) (d : (ZMod p)ˣ) :
    PrimeGap186.normalizedKloosterman3 p (a / (d : ZMod p)) *
        ZMod.stdAddChar (-s * (d : ZMod p)) =
      (p : ℂ)⁻¹ * ∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ,
        ZMod.stdAddChar ((u : ZMod p) + (v : ZMod p) +
          a / ((d : ZMod p) * (u : ZMod p) * (v : ZMod p)) - s * (d : ZMod p)) := by
  rw [PrimeGap186.normalizedKloosterman3_eq_doubleUnitSum,
    PrimeGap186.reciprocalProductCompleteSum, mul_assoc]
  congr 1
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp only [one_mul, div_div]
  ring

/-- The reciprocal argument adds a fourth variable. This is not the baseline's
linear-argument rank-three Fourier identity. -/
theorem incidenceReciprocalKl3_dft_nonzero (a s : ZMod p) (hs : s ≠ 0) :
    ZMod.dft (incidenceReciprocalKl3Kernel a) s =
      (p : ℂ)⁻¹ * incidenceKloosterman4Raw (-a * s) := by
  rw [incidenceReciprocalKl3_dft_units]
  simp_rw [incidenceReciprocalKl3_unit_term, ← Finset.mul_sum]
  congr 1
  unfold incidenceKloosterman4Raw
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  let k : (ZMod p)ˣ := Units.mk0 (-s) (neg_ne_zero.mpr hs)
  refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ ?_
  intro d
  simp only [Equiv.coe_mulLeft, Units.val_mul, k, Units.val_mk0]
  congr 1
  field_simp
  ring

theorem incidenceReciprocalKl3_dft_zero (a : ZMod p) (ha : a ≠ 0) :
    ZMod.dft (incidenceReciprocalKl3Kernel a) 0 = -(p : ℂ)⁻¹ := by
  rw [incidenceReciprocalKl3_dft_units]
  simp_rw [incidenceReciprocalKl3_unit_term, ← Finset.mul_sum]
  simp only [zero_mul, sub_zero]
  have hinner (u v : (ZMod p)ˣ) :
      (∑ d : (ZMod p)ˣ, ZMod.stdAddChar ((u : ZMod p) + (v : ZMod p) +
        a / ((d : ZMod p) * (u : ZMod p) * (v : ZMod p)))) =
        -ZMod.stdAddChar ((u : ZMod p) + (v : ZMod p)) := by
    have hid (d : (ZMod p)ˣ) :
        a / ((d : ZMod p) * (u : ZMod p) * (v : ZMod p)) =
          (a / ((u : ZMod p) * (v : ZMod p))) / (d : ZMod p) := by
      simp only [div_div, mul_comm, mul_left_comm]
    simp_rw [hid, AddChar.map_add_eq_mul, ← Finset.mul_sum]
    rw [PrimeGap186.stdAddChar_sum_units_div]
    have hc : a / ((u : ZMod p) * (v : ZMod p)) ≠ 0 :=
      div_ne_zero ha (mul_ne_zero u.ne_zero v.ne_zero)
    simp [hc]
  have hsum : (∑ d : (ZMod p)ˣ, ∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ,
      ZMod.stdAddChar ((u : ZMod p) + (v : ZMod p) +
        a / ((d : ZMod p) * (u : ZMod p) * (v : ZMod p)))) = -1 := by
    have hswap : (∑ d : (ZMod p)ˣ, ∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ,
        ZMod.stdAddChar ((u : ZMod p) + (v : ZMod p) +
          a / ((d : ZMod p) * (u : ZMod p) * (v : ZMod p)))) =
        ∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ, ∑ d : (ZMod p)ˣ,
          ZMod.stdAddChar ((u : ZMod p) + (v : ZMod p) +
            a / ((d : ZMod p) * (u : ZMod p) * (v : ZMod p))) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
    rw [hswap]
    simp_rw [hinner, Finset.sum_neg_distrib, AddChar.map_add_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    have hs : (∑ u : (ZMod p)ˣ, ZMod.stdAddChar (u : ZMod p)) = -1 := by
      simpa using PrimeGap186.stdAddChar_sum_units p 1
    rw [hs]
    norm_num
  rw [hsum]
  ring

/-- The actual reciprocal rank-three circulant has the required operator norm
assuming only the stated scalar rank-four finite-sum bound. -/
theorem incidenceReciprocalKl3Circulant_norm_le (a : ZMod p) (ha : a ≠ 0)
    (hK4 : IncidenceRankFourBound p) :
    ‖Matrix.circulant (incidenceReciprocalKl3Kernel a)‖ ≤ 4 * Real.sqrt (p : ℝ) := by
  apply incidenceCirculant_norm_le _ _ (by positivity)
  intro s
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  by_cases hs : s = 0
  · subst s
    rw [incidenceReciprocalKl3_dft_zero a ha, norm_neg, norm_inv, Complex.norm_natCast]
    have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have hi : (p : ℝ)⁻¹ ≤ 1 := by simpa only [one_div] using (div_le_one hp).mpr hp1
    have hsq : 1 ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr hp1
    linarith
  · rw [incidenceReciprocalKl3_dft_nonzero a s hs, norm_mul, norm_inv, Complex.norm_natCast]
    calc
      _ ≤ (p : ℝ)⁻¹ * (4 * (p : ℝ) * Real.sqrt (p : ℝ)) :=
        mul_le_mul_of_nonneg_left (hK4 _ (mul_ne_zero (neg_ne_zero.mpr ha) hs))
          (inv_nonneg.mpr hp.le)
      _ = 4 * Real.sqrt (p : ℝ) := by field_simp

#print axioms incidenceKloosterman4Raw_eq_hypersurface
#print axioms incidenceKloosterman4Raw_zero
#print axioms incidenceReciprocalKl3_dft_nonzero
#print axioms incidenceReciprocalKl3_dft_zero
#print axioms incidenceReciprocalKl3Circulant_norm_le

end PrimeGap182Audit

end

-- IncidencePrimeIdentities.lean

/-!
# Exact entries of the actual twisted prime incidence Gram matrices

The complete sums, pole masks, change of variables, and diagonal cases are
proved here. No Deligne bound or matrix-mode bound is needed for these identities.
-/

noncomputable section

namespace PrimeGap182Audit

open Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

variable {p : ℕ} [Fact p.Prime]

def incidenceSquareMode (A ν : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  fun b b' => ∑ u : (ZMod p)ˣ,
    ZMod.stdAddChar (-A * (b' - b) / (u : ZMod p) ^ 2 + ν * (u : ZMod p))

private theorem incidence_mode_char_star (t : ZMod p) :
    star (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  have hp : 0 < ringChar (ZMod p) := by
    simpa only [ringChar.eq (ZMod p) p] using (Fact.out : p.Prime).pos
  exact AddChar.starComp_apply hp t

private theorem incidence_sum_omit_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℂ) (a : ι) :
    (∑ x, if x = a then 0 else f x) = (∑ x, f x) - f a := by
  calc
    _ = ∑ x, (f x - if x = a then f a else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x = a <;> simp [hx]
    _ = _ := by simp [Finset.sum_sub_distrib]

private theorem incidence_offDiagonal_unit_sum (f : ZMod p → ZMod p → ℂ) :
    (∑ u : ZMod p, ∑ v : ZMod p,
      if u = 0 ∨ v = 0 ∨ u = v then 0 else f u v) =
      (∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ, f u v) -
        ∑ u : (ZMod p)ˣ, f u u := by
  have hbridge : (∑ u : ZMod p, ∑ v : ZMod p,
      if u = 0 ∨ v = 0 ∨ u = v then 0 else f u v) =
      ∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ,
        if (u : ZMod p) = (v : ZMod p) then 0 else f u v := by
    rw [PrimeGap186.sum_units_eq_sum_ite p (fun u : ZMod p =>
      ∑ v : (ZMod p)ˣ, if u = (v : ZMod p) then 0 else f u v)]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : u = 0
    · simp [hu]
    rw [ite_eq_left hu, PrimeGap186.sum_units_eq_sum_ite p (fun v : ZMod p =>
      if u = v then 0 else f u v)]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v = 0 <;> simp [hu, hv]
  rw [hbridge]
  have hinner (u : (ZMod p)ˣ) :
      (∑ v : (ZMod p)ˣ, if (u : ZMod p) = (v : ZMod p) then 0 else f u v) =
        (∑ v : (ZMod p)ˣ, f u v) - f u u := by
    simpa only [Units.val_inj, eq_comm] using
      incidence_sum_omit_one (fun v : (ZMod p)ˣ => f (u : ZMod p) (v : ZMod p)) u
  simp_rw [hinner]
  rw [Finset.sum_sub_distrib]

private def incidencePairPhase (A h ν b b' u v : ZMod p) : ℂ :=
  ZMod.stdAddChar ((-A * (b' - b)) / (u * v) +
    ((ν * b' - h) / (b' - b)) * u + ((h - ν * b) / (b' - b)) * v)

private def incidencePairKernel (A h ν b b' : ZMod p) (z : ZMod p × ZMod p) : ℂ :=
  if z.1 = 0 ∨ z.2 = 0 ∨ z.1 = z.2 then 0
  else incidencePairPhase A h ν b b' z.1 z.2

private theorem incidence_mode_pair_summand (A h ν b b' : ZMod p) (hbb : b ≠ b')
    (z : ZMod p × ZMod p) :
    incidenceJointChar (h, ν) z * star (primeIncidenceMatrix A z b) *
        primeIncidenceMatrix A z b' =
      incidencePairKernel A h ν b b' (incidencePairEquiv b b' hbb z) := by
  rcases z with ⟨e, γ⟩
  have hd : b' - b ≠ 0 := sub_ne_zero.mpr hbb.symm
  by_cases he : e = 0
  · simp [primeIncidenceMatrix, incidenceReciprocal, incidencePairEquiv,
      incidencePairKernel, he]
  by_cases hu : γ + e * b = 0
  · simp [primeIncidenceMatrix, incidenceReciprocal, incidencePairEquiv,
      incidencePairKernel, hu]
  by_cases hv : γ + e * b' = 0
  · simp [primeIncidenceMatrix, incidenceReciprocal, incidencePairEquiv,
      incidencePairKernel, hv]
  have huv : γ + e * b ≠ γ + e * b' := by
    intro h'
    exact hbb ((mul_left_cancel₀ he) (add_left_cancel h'))
  simp only [primeIncidenceMatrix, incidenceReciprocal,
    ite_eq_right (mul_ne_zero he hu), ite_eq_right (mul_ne_zero he hv),
    incidencePairEquiv, Equiv.coe_fn_mk, incidencePairKernel, hu, hv, huv,
    false_or, ↓reduceIte, incidence_mode_char_star, incidenceJointChar,
    incidencePairPhase]
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  field_simp
  ring

theorem primeIncidenceMode_offDiagonal_raw (A h ν b b' : ZMod p) (hbb : b ≠ b') :
    primeIncidenceMode A (h, ν) b b' =
      PrimeGap186.reciprocalProductCompleteSum p
        ((ν * b' - h) / (b' - b)) ((h - ν * b) / (b' - b)) (-A * (b' - b)) -
      incidenceSquareMode A ν b b' := by
  rw [primeIncidenceMode, incidenceMode, incidenceWeightedGram_apply]
  calc
    _ = ∑ z, incidencePairKernel A h ν b b' z :=
      Fintype.sum_equiv (incidencePairEquiv b b' hbb) _ _
        (incidence_mode_pair_summand A h ν b b' hbb)
    _ = (∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ, incidencePairPhase A h ν b b' u v) -
        ∑ u : (ZMod p)ˣ, incidencePairPhase A h ν b b' u u := by
      rw [Fintype.sum_prod_type]
      exact incidence_offDiagonal_unit_sum _
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro u _
      have hd : b' - b ≠ 0 := sub_ne_zero.mpr hbb.symm
      dsimp [incidencePairPhase, incidenceSquareMode]
      congr 1
      field_simp
      ring

private theorem incidence_complete_classification (a b c : ZMod p) (hc : c ≠ 0) :
    PrimeGap186.reciprocalProductCompleteSum p a b c =
      (p : ℂ) * PrimeGap186.normalizedKloosterman3 p (c * a * b) -
        if a = 0 ∧ b = 0 then (p : ℂ) else 0 := by
  rw [PrimeGap186.reciprocalProductCompleteSum_classification]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [hc, ha, hb, PrimeGap186.normalizedKloosterman3_zero]

/-- The exact off-diagonal identity, including all zero additive coefficients. -/
theorem primeIncidenceMode_offDiagonal (A h ν b b' : ZMod p)
    (hA : A ≠ 0) (hbb : b ≠ b') :
    primeIncidenceMode A (h, ν) b b' =
      (p : ℂ) * PrimeGap186.normalizedKloosterman3 p
        (A * (h - ν * b) * (h - ν * b') / (b' - b)) -
      incidenceSquareMode A ν b b' -
        if h = 0 ∧ ν = 0 then (p : ℂ) else 0 := by
  have hd : b' - b ≠ 0 := sub_ne_zero.mpr hbb.symm
  rw [primeIncidenceMode_offDiagonal_raw A h ν b b' hbb,
    incidence_complete_classification _ _ _ (mul_ne_zero (neg_ne_zero.mpr hA) hd)]
  have harg : (-A * (b' - b)) * ((ν * b' - h) / (b' - b)) *
      ((h - ν * b) / (b' - b)) =
      A * (h - ν * b) * (h - ν * b') / (b' - b) := by
    field_simp
    ring
  have hz : ((ν * b' - h) / (b' - b) = 0 ∧
      (h - ν * b) / (b' - b) = 0) ↔ h = 0 ∧ ν = 0 := by
    simp only [div_eq_zero_iff, hd, or_false]
    constructor
    · rintro ⟨h₁, h₂⟩
      have hνd : ν * (b' - b) = 0 := by linear_combination h₁ + h₂
      have hν : ν = 0 := (mul_eq_zero.mp hνd).resolve_right hd
      simpa [hν] using And.intro h₂ hν
    · rintro ⟨rfl, rfl⟩
      simp
  simp only [harg, hz]
  ring

private theorem incidence_reciprocal_star_self (A x : ZMod p) :
    star (incidenceReciprocal A x) * incidenceReciprocal A x =
      if x = 0 then 0 else 1 := by
  by_cases hx : x = 0
  · simp [incidenceReciprocal, hx]
  simp only [incidenceReciprocal, ite_eq_right hx, incidence_mode_char_star]
  rw [← AddChar.map_add_eq_mul]
  simp

/-- Factored diagonal formula; it includes both zero and nonzero frequency cases. -/
theorem primeIncidenceMode_diagonal (A h ν b : ZMod p) :
    primeIncidenceMode A (h, ν) b b =
      (if h - ν * b = 0 then (p : ℂ) - 1 else -1) *
        (if ν = 0 then (p : ℂ) - 1 else -1) := by
  rw [primeIncidenceMode, incidenceMode, incidenceWeightedGram_apply]
  simp only [primeIncidenceMatrix, mul_assoc, incidence_reciprocal_star_self,
    Fintype.sum_prod_type, incidenceJointChar]
  have hrow (e : ZMod p) :
      (∑ γ : ZMod p, ZMod.stdAddChar (h * e + ν * γ) *
        (if e * (γ + e * b) = 0 then 0 else 1)) =
        if e = 0 then 0 else
          ZMod.stdAddChar ((h - ν * b) * e) *
            ∑ u : (ZMod p)ˣ, ZMod.stdAddChar (ν * (u : ZMod p)) := by
    by_cases he : e = 0
    · simp [he]
    rw [ite_eq_right he, PrimeGap186.sum_units_eq_sum_ite p
      (fun u : ZMod p => ZMod.stdAddChar (ν * u)), Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight (e * b)) _ _ ?_
    intro γ
    change ZMod.stdAddChar (h * e + ν * γ) *
      (if e * (γ + e * b) = 0 then 0 else 1) =
      ZMod.stdAddChar ((h - ν * b) * e) *
        (if γ + e * b ≠ 0 then ZMod.stdAddChar (ν * (γ + e * b)) else 0)
    by_cases hu : γ + e * b = 0
    · simp [hu]
    rw [ite_eq_right (mul_ne_zero he hu), ite_eq_left hu, mul_one]
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hrow]
  have hunit : (∑ e : ZMod p, if e = 0 then 0 else
      ZMod.stdAddChar ((h - ν * b) * e) *
        ∑ u : (ZMod p)ˣ, ZMod.stdAddChar (ν * (u : ZMod p))) =
      ∑ e : (ZMod p)ˣ, ZMod.stdAddChar ((h - ν * b) * (e : ZMod p)) *
        ∑ u : (ZMod p)ˣ, ZMod.stdAddChar (ν * (u : ZMod p)) := by
    rw [PrimeGap186.sum_units_eq_sum_ite p (fun e : ZMod p =>
      ZMod.stdAddChar ((h - ν * b) * e) *
        ∑ u : (ZMod p)ˣ, ZMod.stdAddChar (ν * (u : ZMod p)))]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : e = 0 <;> simp [he]
  rw [hunit]
  rw [← Finset.sum_mul, PrimeGap186.stdAddChar_sum_units,
    PrimeGap186.stdAddChar_sum_units]

theorem incidenceSquareMode_diagonal (A ν b : ZMod p) :
    incidenceSquareMode A ν b b = if ν = 0 then (p : ℂ) - 1 else -1 := by
  simp only [incidenceSquareMode, sub_self, mul_zero, zero_div, zero_add]
  exact PrimeGap186.stdAddChar_sum_units p ν

#print axioms primeIncidenceMode_offDiagonal_raw
#print axioms primeIncidenceMode_offDiagonal
#print axioms primeIncidenceMode_diagonal
#print axioms incidenceSquareMode_diagonal

end PrimeGap182Audit

end

-- IncidenceSquareModes.lean

/-!
# The reciprocal-square correction modes

The Fourier eigenvalues are actual sums over fibers of `u ↦ A/u²`.
The fibers have cardinality at most two, by the field identity for equal
squares. This proves the `2p` Euclidean norm bound without any cancellation
axiom, including characteristic two.
-/

noncomputable section

namespace PrimeGap182Audit

open Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

variable {p : ℕ} [Fact p.Prime]

def incidenceSquareKernel (A ν d : ZMod p) : ℂ :=
  ∑ u : (ZMod p)ˣ, ZMod.stdAddChar (A * d / (u : ZMod p) ^ 2 + ν * (u : ZMod p))

theorem incidenceSquareMode_eq_circulant (A ν : ZMod p) :
    incidenceSquareMode A ν = Matrix.circulant (incidenceSquareKernel A ν) := by
  ext b b'
  simp only [incidenceSquareMode, Matrix.circulant_apply, incidenceSquareKernel]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  ring

theorem incidenceSquareKernel_dft (A ν s : ZMod p) :
    ZMod.dft (incidenceSquareKernel A ν) s =
      (p : ℂ) * ∑ u : (ZMod p)ˣ,
        if A / (u : ZMod p) ^ 2 = s then ZMod.stdAddChar (ν * (u : ZMod p)) else 0 := by
  rw [ZMod.dft_apply]
  simp only [incidenceSquareKernel, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  have hphase (d : ZMod p) :
      ZMod.stdAddChar (-(d * s)) *
        ZMod.stdAddChar (A * d / (u : ZMod p) ^ 2 + ν * (u : ZMod p)) =
      ZMod.stdAddChar (ν * (u : ZMod p)) *
        ZMod.stdAddChar ((A / (u : ZMod p) ^ 2 - s) * d) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [div_eq_mul_inv]
    ring
  simp_rw [hphase, ← Finset.mul_sum, PrimeGap186.stdAddChar_sum]
  by_cases h : A / (u : ZMod p) ^ 2 = s <;> simp [h, sub_eq_zero, mul_comm]

theorem incidenceSquareMode_fiber_card_le (A : ZMod p) (hA : A ≠ 0) (s : ZMod p) :
    (Finset.univ.filter (fun u : (ZMod p)ˣ => A / (u : ZMod p) ^ 2 = s)).card ≤ 2 := by
  let F := Finset.univ.filter (fun u : (ZMod p)ˣ => A / (u : ZMod p) ^ 2 = s)
  change F.card ≤ 2
  by_cases hF : F.Nonempty
  · obtain ⟨u, hu⟩ := hF
    have hsub : F ⊆ {u, -u} := by
      intro v hv
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      have hratio : A * ((v : ZMod p) ^ 2)⁻¹ = A * ((u : ZMod p) ^ 2)⁻¹ := by
        simpa only [div_eq_mul_inv] using hv'.trans hu'.symm
      have hsq : (v : ZMod p) ^ 2 = (u : ZMod p) ^ 2 :=
        inv_injective (mul_left_cancel₀ hA hratio)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq
      · have hvu : v = u := Units.ext heq
        simp [hvu]
      · have hvu : v = -u := by
          apply Units.ext
          simpa only [Units.val_neg] using heq
        simp [hvu]
    exact (Finset.card_le_card hsub).trans (by
      simpa only [Finset.card_singleton] using Finset.card_insert_le u {-u})
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF]
    norm_num

theorem incidenceSquareKernel_dft_norm_le (A ν s : ZMod p) (hA : A ≠ 0) :
    ‖ZMod.dft (incidenceSquareKernel A ν) s‖ ≤ 2 * (p : ℝ) := by
  rw [incidenceSquareKernel_dft, norm_mul, Complex.norm_natCast]
  let F := Finset.univ.filter (fun u : (ZMod p)ˣ => A / (u : ZMod p) ^ 2 = s)
  have hsum :
      ‖∑ u : (ZMod p)ˣ,
        if A / (u : ZMod p) ^ 2 = s then ZMod.stdAddChar (ν * (u : ZMod p)) else 0‖ ≤
      (F.card : ℝ) := by
    rw [← Finset.sum_filter]
    calc
      _ ≤ ∑ u ∈ F, ‖ZMod.stdAddChar (ν * (u : ZMod p))‖ := norm_sum_le _ _
      _ = (F.card : ℝ) := by simp only [AddChar.norm_apply, Finset.sum_const,
        nsmul_eq_mul, mul_one]
  have hcard : (F.card : ℝ) ≤ 2 := by
    exact_mod_cast incidenceSquareMode_fiber_card_le A hA s
  simpa only [mul_comm (p : ℝ) 2] using
    mul_le_mul_of_nonneg_left (hsum.trans hcard) (Nat.cast_nonneg p)

theorem incidenceSquareMode_norm_le (A ν : ZMod p) (hA : A ≠ 0) :
    ‖incidenceSquareMode A ν‖ ≤ 2 * (p : ℝ) := by
  rw [incidenceSquareMode_eq_circulant]
  exact incidenceCirculant_norm_le _ _ (by positivity)
    (fun s => incidenceSquareKernel_dft_norm_le A ν s hA)

#print axioms incidenceSquareKernel_dft
#print axioms incidenceSquareMode_fiber_card_le
#print axioms incidenceSquareKernel_dft_norm_le
#print axioms incidenceSquareMode_norm_le

end PrimeGap182Audit

end

-- TypeIIIMatrixNorm.lean

/-!+# The fourth-moment operator step for the Type III matrix

All matrices here are actual finite rectangular complex matrices. Matrix
norms use the Euclidean operator norm, explicitly selected by the scope
below. The fourth moment retains the complex four-cycle before any bounds
are applied. No estimate for individual entries or Fourier modes is assumed.
-/

noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator
open Matrix ComplexConjugate WithLp

namespace PrimeGap182.TypeIII

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

def frobeniusSquare (A : Matrix m n ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2

omit [DecidableEq m] [DecidableEq n] in
theorem frobeniusSquare_nonneg (A : Matrix m n ℂ) : 0 ≤ frobeniusSquare A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq n] in
theorem row_cauchy (f g : n → ℂ) :
    ‖∑ j, f j * g j‖ ^ 2 ≤ (∑ j, ‖f j‖ ^ 2) * ∑ j, ‖g j‖ ^ 2 := by
  have h : ‖∑ j, f j * g j‖ ≤ ∑ j, ‖f j‖ * ‖g j‖ := by
    simpa only [norm_mul] using norm_sum_le Finset.univ (fun j => f j * g j)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖f j‖) (fun j => ‖g j‖))

omit [DecidableEq m] [DecidableEq n] in
theorem mulVec_norm_sq_le (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    ‖(toLp 2 (A *ᵥ x) : EuclideanSpace ℂ m)‖ ^ 2 ≤ frobeniusSquare A * ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ i, (∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖x j‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => row_cauchy (A i) x
    _ = _ := by simp only [frobeniusSquare, Finset.sum_mul]

omit [DecidableEq m] in
theorem operator_norm_le_frobenius (A : Matrix m n ℂ) :
    ‖A‖ ≤ Real.sqrt (frobeniusSquare A) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  change ‖(toLp 2 (A *ᵥ x) : EuclideanSpace ℂ m)‖ ^ 2 ≤ _
  rw [mul_pow, Real.sq_sqrt (frobeniusSquare_nonneg A)]
  exact mulVec_norm_sq_le A x

def fourthMoment (A : Matrix m n ℂ) : ℝ :=
  ∑ i, ∑ i', ‖∑ j, A i j * star (A i' j)‖ ^ 2

omit [DecidableEq m] [DecidableEq n] in
theorem fourthMoment_nonneg (A : Matrix m n ℂ) : 0 ≤ fourthMoment A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq m] [DecidableEq n] in
theorem fourthMoment_eq_frobeniusSquare (A : Matrix m n ℂ) :
    fourthMoment A = frobeniusSquare (A * Aᴴ) := by
  rfl

/-- The coefficient-norm estimate used before frequency completion. -/
theorem operator_norm_fourth_le_fourthMoment (A : Matrix m n ℂ) :
    ‖A‖ ^ 4 ≤ fourthMoment A := by
  have hnorm : ‖A * Aᴴ‖ = ‖A‖ * ‖A‖ := by
    simpa only [conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] using
      Matrix.l2_opNorm_conjTranspose_mul_self Aᴴ
  have h := operator_norm_le_frobenius (A * Aᴴ)
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [Real.sq_sqrt (frobeniusSquare_nonneg _), ← fourthMoment_eq_frobeniusSquare,
    hnorm] at hs
  nlinarith only [hs]

omit [DecidableEq m] [DecidableEq n] in
/-- An exact identity in ℂ, including every off-diagonal four-cycle. -/
theorem fourthMoment_four_cycle (A : Matrix m n ℂ) :
    (fourthMoment A : ℂ) =
      ∑ i, ∑ i', ∑ j, ∑ j',
        A i j * star (A i' j) * A i' j' * star (A i j') := by
  have hnorm (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [← Complex.normSq_eq_norm_sq]
    exact (Complex.mul_conj z).symm
  simp only [fourthMoment, Complex.ofReal_sum]
  simp_rw [hnorm, star_sum, star_mul, star_star,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro i' _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro j' _
  ring

section Masks

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def classProjection (v : n → κ) (c : κ) (x : EuclideanSpace ℂ n) :
    EuclideanSpace ℂ n := toLp 2 (fun j => if v j = c then x j else 0)

def blockMask (u : m → κ) (v : n → κ) (A : Matrix m n ℂ) : Matrix m n ℂ :=
  fun i j => if u i = v j then A i j else 0

omit [DecidableEq m] [DecidableEq n] in
theorem classProjection_norm_partition (v : n → κ) (x : EuclideanSpace ℂ n) :
    (∑ c, ‖classProjection v c x‖ ^ 2) = ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, classProjection]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ c : κ, ‖(if v j = c then x j else (0 : ℂ))‖ ^ 2) = ‖x j‖ ^ 2
  rw [Finset.sum_eq_single (v j)]
  · simp
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

omit [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype κ] in
theorem blockMask_mulVec_apply (u : m → κ) (v : n → κ)
    (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) (i : m) :
    (blockMask u v A *ᵥ x) i = (A *ᵥ classProjection v (u i) x) i := by
  simp only [Matrix.mulVec, dotProduct, blockMask, classProjection]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : u i = v j
  · simp [h]
  · simp [h, Ne.symm h]

omit [DecidableEq m] in
theorem blockMask_mulVec_norm_sq (u : m → κ) (v : n → κ)
    (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    ‖(toLp 2 (blockMask u v A *ᵥ x) : EuclideanSpace ℂ m)‖ ^ 2 ≤
      ‖A‖ ^ 2 * ‖x‖ ^ 2 := by
  have hpoint (i : m) :
      ‖(blockMask u v A *ᵥ x) i‖ ^ 2 ≤
        ∑ c, ‖(A *ᵥ classProjection v c x) i‖ ^ 2 := by
    rw [blockMask_mulVec_apply]
    exact Finset.single_le_sum
      (f := fun c => ‖(A *ᵥ classProjection v c x) i‖ ^ 2)
      (fun c _ => sq_nonneg _) (Finset.mem_univ (u i))
  calc
    _ = ∑ i, ‖(blockMask u v A *ᵥ x) i‖ ^ 2 := EuclideanSpace.norm_sq_eq _
    _ ≤ ∑ i, ∑ c, ‖(A *ᵥ classProjection v c x) i‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => hpoint i
    _ = ∑ c, ‖(toLp 2 (A *ᵥ classProjection v c x) : EuclideanSpace ℂ m)‖ ^ 2 := by
      rw [Finset.sum_comm]
      simp only [EuclideanSpace.norm_sq_eq]
    _ ≤ ∑ c, ‖A‖ ^ 2 * ‖classProjection v c x‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro c _
      have h := Matrix.l2_opNorm_mulVec A (classProjection v c x)
      have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
      simpa only [mul_pow, EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv] using hs
    _ = ‖A‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [← Finset.mul_sum, classProjection_norm_partition]

omit [DecidableEq m] in
/-- Matching row and column classes is a contractive Schur mask for the
Euclidean operator norm, including noninjective class maps. -/
theorem blockMask_operator_norm_le (u : m → κ) (v : n → κ)
    (A : Matrix m n ℂ) : ‖blockMask u v A‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mp
  change ‖(toLp 2 (blockMask u v A *ᵥ x) : EuclideanSpace ℂ m)‖ ^ 2 ≤ _
  rw [mul_pow]
  exact blockMask_mulVec_norm_sq u v A x

end Masks

#print axioms operator_norm_le_frobenius
#print axioms operator_norm_fourth_le_fourthMoment
#print axioms fourthMoment_four_cycle
#print axioms classProjection_norm_partition
#print axioms blockMask_operator_norm_le

end PrimeGap182.TypeIII

end

-- IncidenceCompression.lean

/-!
# Explicit finite compressions and pole correction bounds

These are actual diagonal masks and permutation matrices. Their contraction
bounds are derived from Mathlib's Euclidean matrix norm. The coarse pole bound
uses the independently proved finite Frobenius/Cauchy estimate.
-/

noncomputable section

namespace PrimeGap182Audit

open Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem incidence_norm_mul3_le (A B C : Matrix ι ι ℂ) :
    ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

theorem incidence_matrix_norm_le_card (M : Matrix ι ι ℂ)
    (hM : ∀ i j, ‖M i j‖ ≤ 1) : ‖M‖ ≤ (Fintype.card ι : ℝ) := by
  have hF : PrimeGap182.TypeIII.frobeniusSquare M ≤ (Fintype.card ι : ℝ) ^ 2 := by
    unfold PrimeGap182.TypeIII.frobeniusSquare
    calc
      _ ≤ ∑ _i : ι, ∑ _j : ι, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        simpa using pow_le_pow_left₀ (norm_nonneg _) (hM i j) 2
      _ = _ := by simp [pow_two]
  exact (PrimeGap182.TypeIII.operator_norm_le_frobenius M).trans
    ((Real.sqrt_le_sqrt hF).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _)))

theorem incidence_permuted_norm_le (M : Matrix ι ι ℂ) (σ : Equiv.Perm ι) :
    ‖M.submatrix σ σ‖ ≤ ‖M‖ := by
  have heq : σ.permMatrix ℂ * M * (σ⁻¹).permMatrix ℂ = M.submatrix σ σ := by
    change σ.toPEquiv.toMatrix * M * σ.symm.toPEquiv.toMatrix = _
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    rfl
  rw [← heq]
  calc
    _ ≤ ‖σ.permMatrix ℂ‖ * ‖M‖ * ‖(σ⁻¹).permMatrix ℂ‖ := incidence_norm_mul3_le _ _ _
    _ ≤ 1 * ‖M‖ * 1 := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (Matrix.permMatrix_l2_opNorm_le (𝕜 := ℂ) σ) (norm_nonneg _))
        (Matrix.permMatrix_l2_opNorm_le (𝕜 := ℂ) (σ⁻¹)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

def incidenceDeleteIndex (a : ι) : Matrix ι ι ℂ :=
  diagonal (fun i => if i = a then 0 else 1)

def incidencePointProjection (a : ι) : Matrix ι ι ℂ :=
  diagonal (fun i => if i = a then 1 else 0)

def incidencePoleMatrix (a : ι) : Matrix ι ι ℂ :=
  fun i j => if (i = a ∧ j ≠ a) ∨ (j = a ∧ i ≠ a) then 1 else 0

theorem incidenceDeleteIndex_norm_le (a : ι) : ‖incidenceDeleteIndex a‖ ≤ 1 := by
  rw [incidenceDeleteIndex, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  by_cases h : i = a <;> simp [h]

theorem incidencePointProjection_norm_le (a : ι) : ‖incidencePointProjection a‖ ≤ 1 := by
  rw [incidencePointProjection, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  by_cases h : i = a <;> simp [h]

theorem incidencePoleMatrix_norm_le (a : ι) :
    ‖incidencePoleMatrix a‖ ≤ (Fintype.card ι : ℝ) := by
  apply incidence_matrix_norm_le_card
  intro i j
  dsimp [incidencePoleMatrix]
  split_ifs <;> norm_num

theorem incidenceDeleteIndex_mul_apply (a : ι) (M : Matrix ι ι ℂ) (i j : ι) :
    (incidenceDeleteIndex a * M * incidenceDeleteIndex a) i j =
      if i = a ∨ j = a then 0 else M i j := by
  by_cases hi : i = a <;> by_cases hj : j = a <;>
    simp [incidenceDeleteIndex, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj]

theorem incidence_compressed_norm_le (a : ι) (M : Matrix ι ι ℂ) :
    ‖incidenceDeleteIndex a * M * incidenceDeleteIndex a‖ ≤ ‖M‖ := by
  calc
    _ ≤ ‖incidenceDeleteIndex a‖ * ‖M‖ * ‖incidenceDeleteIndex a‖ := incidence_norm_mul3_le _ _ _
    _ ≤ 1 * ‖M‖ * 1 := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (incidenceDeleteIndex_norm_le a) (norm_nonneg _))
        (incidenceDeleteIndex_norm_le a) (norm_nonneg _) (by positivity)
    _ = _ := by ring

#print axioms incidence_matrix_norm_le_card
#print axioms incidence_permuted_norm_le
#print axioms incidence_compressed_norm_le
#print axioms incidencePoleMatrix_norm_le

end PrimeGap182Audit

end

-- IncidencePrimeModes.lean

/-!
# Nonzero prime incidence modes from the scalar rank-four input

The projective substitution is an actual permutation of the finite field,
using inverse zero equals zero. Deleting its pole realizes the principal
matrix as a compression of the reciprocal rank-three circulant. Pole and
diagonal corrections are actual matrices with proved norm bounds.

The final numerical constant is a uniform `8`; sharp correction constants
are unnecessary for the squarefree subpower-loss application.
-/

noncomputable section

namespace PrimeGap182Audit

open Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

variable {p : ℕ} [Fact p.Prime]

/-- `b ↦ (ν(h-νb))⁻¹`, an actual permutation when `ν ≠ 0`. -/
def incidenceProjectiveEquiv (h ν : ZMod p) (hν : ν ≠ 0) : Equiv.Perm (ZMod p) :=
  (Equiv.mulLeft₀ ν hν).trans
    ((Equiv.subLeft h).trans ((Equiv.mulLeft₀ ν hν).trans (Equiv.inv (ZMod p))))

theorem incidenceProjectiveEquiv_apply (h ν : ZMod p) (hν : ν ≠ 0) (b : ZMod p) :
    incidenceProjectiveEquiv h ν hν b = (ν * (h - ν * b))⁻¹ := rfl

theorem incidenceProjective_pole_iff (h ν b : ZMod p) (hν : ν ≠ 0) :
    h - ν * b = 0 ↔ b = h / ν := by
  constructor
  · intro hb
    exact (eq_div_iff hν).mpr (by simpa [mul_comm] using (sub_eq_zero.mp hb).symm)
  · intro hb
    subst b
    field_simp
    ring

theorem incidenceProjective_argument (A h ν b b' : ZMod p) (hν : ν ≠ 0)
    (hbb : b ≠ b') (hb : b ≠ h / ν) (hb' : b' ≠ h / ν) :
    -A / (incidenceProjectiveEquiv h ν hν b - incidenceProjectiveEquiv h ν hν b') =
      A * (h - ν * b) * (h - ν * b') / (b' - b) := by
  have hd : b' - b ≠ 0 := sub_ne_zero.mpr hbb.symm
  have hf : h - ν * b ≠ 0 := fun h0 => hb ((incidenceProjective_pole_iff h ν b hν).mp h0)
  have hf' : h - ν * b' ≠ 0 := fun h0 => hb' ((incidenceProjective_pole_iff h ν b' hν).mp h0)
  have hdiff : incidenceProjectiveEquiv h ν hν b - incidenceProjectiveEquiv h ν hν b' ≠ 0 :=
    sub_ne_zero.mpr (fun heq => hbb ((incidenceProjectiveEquiv h ν hν).injective heq))
  apply (div_eq_iff hdiff).mpr
  simp only [incidenceProjectiveEquiv_apply]
  field_simp
  ring

/-- The principal matrix is defined by an actual diagonal compression and permutation. -/
def incidenceProjectivePrincipal (A h ν : ZMod p) (hν : ν ≠ 0) :
    Matrix (ZMod p) (ZMod p) ℂ :=
  incidenceDeleteIndex (h / ν) *
    (((p : ℂ) • Matrix.circulant (incidenceReciprocalKl3Kernel (-A))).submatrix
      (incidenceProjectiveEquiv h ν hν) (incidenceProjectiveEquiv h ν hν)) *
    incidenceDeleteIndex (h / ν)

theorem incidenceProjectivePrincipal_apply (A h ν : ZMod p) (hν : ν ≠ 0)
    (b b' : ZMod p) :
    incidenceProjectivePrincipal A h ν hν b b' =
      if b = h / ν ∨ b' = h / ν then 0 else
        (p : ℂ) * incidenceReciprocalKl3Kernel (-A)
          (incidenceProjectiveEquiv h ν hν b - incidenceProjectiveEquiv h ν hν b') := by
  rw [incidenceProjectivePrincipal, incidenceDeleteIndex_mul_apply]
  rfl

theorem incidenceProjectivePrincipal_norm_le (A h ν : ZMod p) (hν : ν ≠ 0)
    (hA : A ≠ 0) (hK4 : IncidenceRankFourBound p) :
    ‖incidenceProjectivePrincipal A h ν hν‖ ≤ 4 * (p : ℝ) * Real.sqrt (p : ℝ) := by
  unfold incidenceProjectivePrincipal
  calc
    _ ≤ ‖(p : ℂ) • Matrix.circulant (incidenceReciprocalKl3Kernel (-A))‖ :=
      (incidence_compressed_norm_le _ _).trans (incidence_permuted_norm_le _ _)
    _ = (p : ℝ) * ‖Matrix.circulant (incidenceReciprocalKl3Kernel (-A))‖ := by
      rw [norm_smul, Complex.norm_natCast]
    _ ≤ (p : ℝ) * (4 * Real.sqrt (p : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (incidenceReciprocalKl3Circulant_norm_le (-A) (neg_ne_zero.mpr hA) hK4)
        (Nat.cast_nonneg p)
    _ = _ := by ring

/-- Exact matrix decomposition at a nonzero second frequency. -/
theorem primeIncidenceMode_projective_decomposition (A h ν : ZMod p)
    (hA : A ≠ 0) (hν : ν ≠ 0) :
    primeIncidenceMode A (h, ν) =
      incidenceProjectivePrincipal A h ν hν + incidencePoleMatrix (h / ν) -
        incidenceSquareMode A ν - (p : ℂ) • incidencePointProjection (h / ν) := by
  ext b b'
  by_cases hbb : b = b'
  · subst b'
    rw [primeIncidenceMode_diagonal]
    simp only [incidenceProjective_pole_iff h ν b hν]
    by_cases hb : b = h / ν <;>
      simp [incidenceProjectivePrincipal_apply,
        incidenceReciprocalKl3Kernel, incidencePoleMatrix, incidenceSquareMode_diagonal,
        incidencePointProjection, hν, hb]
  · rw [primeIncidenceMode_offDiagonal A h ν b b' hA hbb]
    have hpoint : incidencePointProjection (h / ν) b b' = 0 := by
      simp [incidencePointProjection, Matrix.diagonal_apply_ne _ hbb]
    simp only [hν, and_false, ↓reduceIte, sub_zero, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hpoint, mul_zero]
    by_cases hb : b = h / ν
    · have hb' : b' ≠ h / ν := fun heq => hbb (hb.trans heq.symm)
      have hf := (incidenceProjective_pole_iff h ν b hν).mpr hb
      rw [hf]
      simp [incidenceProjectivePrincipal_apply, incidencePoleMatrix, hb, hb',
        PrimeGap186.normalizedKloosterman3_zero]
    · by_cases hb' : b' = h / ν
      · have hf' := (incidenceProjective_pole_iff h ν b' hν).mpr hb'
        rw [hf']
        simp [incidenceProjectivePrincipal_apply, incidencePoleMatrix, hb, hb',
          PrimeGap186.normalizedKloosterman3_zero]
      · have hdiff : incidenceProjectiveEquiv h ν hν b - incidenceProjectiveEquiv h ν hν b' ≠ 0 :=
          sub_ne_zero.mpr (fun heq => hbb ((incidenceProjectiveEquiv h ν hν).injective heq))
        simp only [incidenceProjectivePrincipal_apply, hb, hb', ↓reduceIte,
          incidencePoleMatrix, false_and, or_false, add_zero, incidenceReciprocalKl3Kernel,
          ite_eq_right hdiff]
        rw [incidenceProjective_argument A h ν b b' hν hbb hb hb']

/-- At zero second frequency and nonzero first frequency, the principal matrix is circulant. -/
theorem primeIncidenceMode_circulant_decomposition (A h : ZMod p)
    (hA : A ≠ 0) (hh : h ≠ 0) :
    primeIncidenceMode A (h, 0) =
      (p : ℂ) • Matrix.circulant (incidenceReciprocalKl3Kernel (-A * h ^ 2)) -
        incidenceSquareMode A 0 := by
  ext b b'
  by_cases hbb : b = b'
  · subst b'
    simp [primeIncidenceMode_diagonal, incidenceSquareMode_diagonal,
      incidenceReciprocalKl3Kernel, hh]
  · have hd : b' - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hbb)
    have hd' : b - b' ≠ 0 := sub_ne_zero.mpr hbb
    have harg : -(A * h ^ 2) / (b - b') = A * h * h / (b' - b) := by
      field_simp
      ring
    rw [primeIncidenceMode_offDiagonal A h 0 b b' hA hbb]
    simp [Matrix.circulant_apply, incidenceReciprocalKl3Kernel, hd', harg, hh]

theorem primeIncidenceMode_norm_le_of_second_ne_zero (A h ν : ZMod p)
    (hA : A ≠ 0) (hν : ν ≠ 0) (hK4 : IncidenceRankFourBound p) :
    ‖primeIncidenceMode A (h, ν)‖ ≤
      4 * (p : ℝ) * Real.sqrt (p : ℝ) + 4 * (p : ℝ) := by
  have hQ := incidenceProjectivePrincipal_norm_le A h ν hν hA hK4
  have hE : ‖incidencePoleMatrix (h / ν)‖ ≤ (p : ℝ) := by
    simpa only [ZMod.card] using incidencePoleMatrix_norm_le (h / ν)
  have hS := incidenceSquareMode_norm_le A ν hA
  have hD : ‖(p : ℂ) • incidencePointProjection (h / ν)‖ ≤ (p : ℝ) := by
    rw [norm_smul, Complex.norm_natCast]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (incidencePointProjection_norm_le (h / ν)) (Nat.cast_nonneg p)
  rw [primeIncidenceMode_projective_decomposition A h ν hA hν]
  calc
    _ ≤ ‖incidenceProjectivePrincipal A h ν hν + incidencePoleMatrix (h / ν) -
          incidenceSquareMode A ν‖ + ‖(p : ℂ) • incidencePointProjection (h / ν)‖ := norm_sub_le _ _
    _ ≤ (‖incidenceProjectivePrincipal A h ν hν + incidencePoleMatrix (h / ν)‖ +
          ‖incidenceSquareMode A ν‖) + ‖(p : ℂ) • incidencePointProjection (h / ν)‖ :=
      add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ((‖incidenceProjectivePrincipal A h ν hν‖ + ‖incidencePoleMatrix (h / ν)‖) +
          ‖incidenceSquareMode A ν‖) + ‖(p : ℂ) • incidencePointProjection (h / ν)‖ :=
      add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ ≤ ((4 * (p : ℝ) * Real.sqrt (p : ℝ) + (p : ℝ)) + 2 * (p : ℝ)) + (p : ℝ) :=
      add_le_add (add_le_add (add_le_add hQ hE) hS) hD
    _ = _ := by ring

theorem primeIncidenceMode_norm_le_of_second_zero (A h : ZMod p)
    (hA : A ≠ 0) (hh : h ≠ 0) (hK4 : IncidenceRankFourBound p) :
    ‖primeIncidenceMode A (h, 0)‖ ≤
      4 * (p : ℝ) * Real.sqrt (p : ℝ) + 2 * (p : ℝ) := by
  rw [primeIncidenceMode_circulant_decomposition A h hA hh]
  have hL := incidenceReciprocalKl3Circulant_norm_le (-A * h ^ 2)
    (mul_ne_zero (neg_ne_zero.mpr hA) (pow_ne_zero 2 hh)) hK4
  have hC : ‖(p : ℂ) • Matrix.circulant (incidenceReciprocalKl3Kernel (-A * h ^ 2))‖ ≤
      4 * (p : ℝ) * Real.sqrt (p : ℝ) := by
    rw [norm_smul, Complex.norm_natCast]
    simpa only [mul_assoc, mul_left_comm (p : ℝ) 4] using
      mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg p)
  exact (norm_sub_le _ _).trans (add_le_add hC (incidenceSquareMode_norm_le A 0 hA))

/-- Uniform nonzero-mode bound for the actual incidence matrix. The only
external mathematical hypothesis is the explicit scalar rank-four sum bound. -/
theorem primeIncidenceMode_norm_le (A : ZMod p) (hA : A ≠ 0)
    (hK4 : IncidenceRankFourBound p) (ξ : ZMod p × ZMod p) (hξ : ξ ≠ 0) :
    ‖primeIncidenceMode A ξ‖ ≤ 8 * (p : ℝ) * Real.sqrt (p : ℝ) := by
  obtain ⟨h, ν⟩ := ξ
  have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
  have hsqrt : 1 ≤ Real.sqrt (p : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  by_cases hν : ν = 0
  · subst ν
    have hh : h ≠ 0 := by
      intro hh
      exact hξ (by simp [hh])
    exact (primeIncidenceMode_norm_le_of_second_zero A h hA hh hK4).trans (by nlinarith)
  · exact (primeIncidenceMode_norm_le_of_second_ne_zero A h ν hA hν hK4).trans (by nlinarith)

/-- Completion with the actual prime modes now discharged by a scalar input. -/
theorem primeIncidenceRowEnergy_le_of_rankFour (A : ZMod p) (hA : A ≠ 0)
    (hK4 : IncidenceRankFourBound p) (W : ZMod p × ZMod p → ℝ) (hW : ∀ z, 0 ≤ W z)
    (c : ZMod p → ℂ) :
    incidenceRowEnergy (primeIncidenceMatrix A) W c ≤
      ((∑ z, W z) + ((p : ℝ) ^ 2)⁻¹ *
        ∑ ξ ∈ Finset.univ.erase 0,
          ‖incidenceJointDFT (fun z => (W z : ℂ)) ξ‖ *
            (8 * (p : ℝ) * Real.sqrt (p : ℝ))) * incidenceVectorEnergy c :=
  primeIncidenceRowEnergy_le A hA W hW c _
    (fun ξ hξ => primeIncidenceMode_norm_le A hA hK4 ξ hξ)

#print axioms incidenceProjectiveEquiv
#print axioms incidenceProjective_argument
#print axioms incidenceProjectivePrincipal_norm_le
#print axioms primeIncidenceMode_projective_decomposition
#print axioms primeIncidenceMode_circulant_decomposition
#print axioms primeIncidenceMode_norm_le
#print axioms primeIncidenceRowEnergy_le_of_rankFour

end PrimeGap182Audit

end

-- IncidenceTensor.lean

/-!
# Euclidean norm bounds for actual tensor products and CRT reindexing

The tensor estimate follows from the contractivity of the two actual
star-algebra embeddings A ↦ A ⊗ I and B ↦ I ⊗ B. No tensor norm identity is
assumed. These finite matrix lemmas are independent of any arithmetic bound.
-/

noncomputable section

namespace PrimeGap182Audit

open Matrix
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- An actual index equivalence preserves the Euclidean square-matrix norm. -/
theorem incidence_submatrix_equiv_norm (M : Matrix n n ℂ) (e : m ≃ n) :
    ‖M.submatrix e e‖ = ‖M‖ := by
  let φ : Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix m m ℂ :=
    { Matrix.reindexAlgEquiv ℂ ℂ e.symm with
      map_smul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
  exact StarAlgEquiv.norm_map φ M

/-- The first tensor embedding, including a possibly empty second index. -/
def incidenceTensorLeft : Matrix m m ℂ →⋆ₙₐ[ℂ] Matrix (m × n) (m × n) ℂ where
  toFun A := A ⊗ₖ (1 : Matrix n n ℂ)
  map_zero' := Matrix.zero_kronecker _
  map_add' A B := Matrix.add_kronecker A B _
  map_mul' A B := by
    simpa only [one_mul] using
      Matrix.mul_kronecker_mul A B (1 : Matrix n n ℂ) (1 : Matrix n n ℂ)
  map_smul' c A := Matrix.smul_kronecker c A _
  map_star' A := by
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one]

/-- The second tensor embedding. -/
def incidenceTensorRight : Matrix n n ℂ →⋆ₙₐ[ℂ] Matrix (m × n) (m × n) ℂ where
  toFun B := (1 : Matrix m m ℂ) ⊗ₖ B
  map_zero' := Matrix.kronecker_zero _
  map_add' A B := Matrix.kronecker_add _ A B
  map_mul' A B := by
    simpa only [one_mul] using
      Matrix.mul_kronecker_mul (1 : Matrix m m ℂ) (1 : Matrix m m ℂ) A B
  map_smul' c A := Matrix.kronecker_smul c _ A
  map_star' A := by
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one]

theorem incidence_kronecker_norm_le (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  have hA : ‖A ⊗ₖ (1 : Matrix n n ℂ)‖ ≤ ‖A‖ :=
    NonUnitalStarAlgHom.norm_apply_le (incidenceTensorLeft (n := n)) A
  have hB : ‖(1 : Matrix m m ℂ) ⊗ₖ B‖ ≤ ‖B‖ :=
    NonUnitalStarAlgHom.norm_apply_le (incidenceTensorRight (m := m)) B
  have hmul : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ B) := by
    simpa only [mul_one, one_mul] using
      Matrix.mul_kronecker_mul A (1 : Matrix m m ℂ) (1 : Matrix n n ℂ) B
  rw [hmul]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hA hB (norm_nonneg _) (norm_nonneg _))

#print axioms incidence_submatrix_equiv_norm
#print axioms incidence_kronecker_norm_le

end PrimeGap182Audit

end

-- IncidenceCRT.lean

/-!
# The actual incidence kernel under the Chinese remainder theorem

Composite moduli use an actual unit mask on the full denominator. Thus the
zero rows and the q=1 convention are retained. Both amplitude and frequency
parameters receive the complement inverse required by the standard additive
character. Complete modes are proved to be reindexed Kronecker products.
-/

noncomputable section

namespace PrimeGap182Audit

open Matrix
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

/-- The genuine composite-modulus kernel; nonunit denominators give zero. -/
def incidenceMatrixMod {q : ℕ} [NeZero q] (A : ZMod q) :
    Matrix (ZMod q × ZMod q) (ZMod q) ℂ := by
  classical
  exact fun z b => if IsUnit (z.1 * (z.2 + z.1 * b)) then
    ZMod.stdAddChar (A * (z.1 * (z.2 + z.1 * b))⁻¹) else 0

def incidenceModeMod {q : ℕ} [NeZero q] (A : ZMod q) (ξ : ZMod q × ZMod q) :
    Matrix (ZMod q) (ZMod q) ℂ := incidenceMode (incidenceMatrixMod A) ξ

theorem incidenceMatrixMod_eq_prime {p : ℕ} [Fact p.Prime] (A : ZMod p) :
    incidenceMatrixMod A = primeIncidenceMatrix A := by
  ext z b
  simp only [incidenceMatrixMod, isUnit_iff_ne_zero, primeIncidenceMatrix,
    incidenceReciprocal, incidenceCharacter, div_eq_mul_inv]
  by_cases hd : z.1 * (z.2 + z.1 * b) = 0 <;> simp [hd]

theorem incidenceModeMod_eq_prime {p : ℕ} [Fact p.Prime]
    (A : ZMod p) (ξ : ZMod p × ZMod p) :
    incidenceModeMod A ξ = primeIncidenceMode A ξ := by
  rw [incidenceModeMod, incidenceMatrixMod_eq_prime]
  rfl

def incidenceCRTLeft {m n : ℕ} (hmn : m.Coprime n) :
    ZMod (m * n) →+* ZMod m :=
  (RingHom.fst (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder hmn).toRingHom

def incidenceCRTRight {m n : ℕ} (hmn : m.Coprime n) :
    ZMod (m * n) →+* ZMod n :=
  (RingHom.snd (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder hmn).toRingHom

def incidenceCRTScaledLeft {m n : ℕ} (hmn : m.Coprime n) (z : ZMod (m * n)) :
    ZMod m := (n : ZMod m)⁻¹ * incidenceCRTLeft hmn z

def incidenceCRTScaledRight {m n : ℕ} (hmn : m.Coprime n) (z : ZMod (m * n)) :
    ZMod n := (m : ZMod n)⁻¹ * incidenceCRTRight hmn z

def incidenceCRTRows {m n : ℕ} (hmn : m.Coprime n) :
    (ZMod (m * n) × ZMod (m * n)) ≃ ((ZMod m × ZMod m) × (ZMod n × ZMod n)) :=
  (((ZMod.chineseRemainder hmn).toEquiv).prodCongr
    (ZMod.chineseRemainder hmn).toEquiv).trans
      (Equiv.prodProdProdComm (ZMod m) (ZMod n) (ZMod m) (ZMod n))

@[simp] theorem incidenceCRTScaledLeft_zero {m n : ℕ} (hmn : m.Coprime n) :
    incidenceCRTScaledLeft hmn 0 = 0 := by simp [incidenceCRTScaledLeft]

@[simp] theorem incidenceCRTScaledRight_zero {m n : ℕ} (hmn : m.Coprime n) :
    incidenceCRTScaledRight hmn 0 = 0 := by simp [incidenceCRTScaledRight]

theorem incidenceCRTScaledLeft_mul_intCast {m n : ℕ} (hmn : m.Coprime n)
    (t : ZMod (m * n)) (a : ℤ) :
    incidenceCRTScaledLeft hmn (t * (a : ZMod (m * n))) =
      incidenceCRTScaledLeft hmn t * (a : ZMod m) := by
  simp [incidenceCRTScaledLeft, mul_assoc]

theorem incidenceCRTScaledRight_mul_intCast {m n : ℕ} (hmn : m.Coprime n)
    (t : ZMod (m * n)) (a : ℤ) :
    incidenceCRTScaledRight hmn (t * (a : ZMod (m * n))) =
      incidenceCRTScaledRight hmn t * (a : ZMod n) := by
  simp [incidenceCRTScaledRight, mul_assoc]

theorem incidenceCRT_isUnit_iff {m n : ℕ} (hmn : m.Coprime n) (z : ZMod (m * n)) :
    IsUnit z ↔ IsUnit (incidenceCRTLeft hmn z) ∧ IsUnit (incidenceCRTRight hmn z) := by
  change IsUnit z ↔ IsUnit ((ZMod.chineseRemainder hmn) z).1 ∧
    IsUnit ((ZMod.chineseRemainder hmn) z).2
  rw [← Prod.isUnit_iff]
  exact (MulEquiv.isUnit_map (ZMod.chineseRemainder hmn)).symm

theorem incidenceCRTScaledLeft_isUnit {m n : ℕ} (hmn : m.Coprime n)
    (A : ZMod (m * n)) (hA : IsUnit A) : IsUnit (incidenceCRTScaledLeft hmn A) := by
  have hi : IsUnit ((n : ZMod m)⁻¹) := by
    simpa only [← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime] using
      ((ZMod.unitOfCoprime n hmn.symm)⁻¹).isUnit
  exact hi.mul (hA.map (incidenceCRTLeft hmn))

theorem incidenceCRTScaledRight_isUnit {m n : ℕ} (hmn : m.Coprime n)
    (A : ZMod (m * n)) (hA : IsUnit A) : IsUnit (incidenceCRTScaledRight hmn A) := by
  have hi : IsUnit ((m : ZMod n)⁻¹) := by
    simpa only [← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime] using
      ((ZMod.unitOfCoprime m hmn)⁻¹).isUnit
  exact hi.mul (hA.map (incidenceCRTRight hmn))

/-- CRT for the full kernel, before summing and without deleting zero rows. -/
theorem incidenceMatrixMod_crt {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : m.Coprime n) (A : ZMod (m * n))
    (z : ZMod (m * n) × ZMod (m * n)) (b : ZMod (m * n)) :
    incidenceMatrixMod A z b =
      incidenceMatrixMod (incidenceCRTScaledLeft hmn A)
        (incidenceCRTLeft hmn z.1, incidenceCRTLeft hmn z.2)
        (incidenceCRTLeft hmn b) *
      incidenceMatrixMod (incidenceCRTScaledRight hmn A)
        (incidenceCRTRight hmn z.1, incidenceCRTRight hmn z.2)
        (incidenceCRTRight hmn b) := by
  let d := z.1 * (z.2 + z.1 * b)
  have hdL : incidenceCRTLeft hmn d =
      incidenceCRTLeft hmn z.1 *
        (incidenceCRTLeft hmn z.2 + incidenceCRTLeft hmn z.1 * incidenceCRTLeft hmn b) := by
    simp only [d, map_mul, map_add]
  have hdR : incidenceCRTRight hmn d =
      incidenceCRTRight hmn z.1 *
        (incidenceCRTRight hmn z.2 + incidenceCRTRight hmn z.1 * incidenceCRTRight hmn b) := by
    simp only [d, map_mul, map_add]
  change (if IsUnit d then ZMod.stdAddChar (A * d⁻¹) else 0) = _
  simp only [incidenceMatrixMod, ← hdL, ← hdR]
  by_cases hd : IsUnit d
  · have hL := (incidenceCRT_isUnit_iff hmn d).mp hd |>.1
    have hR := (incidenceCRT_isUnit_iff hmn d).mp hd |>.2
    simp only [ite_eq_left hd, ite_eq_left hL, ite_eq_left hR]
    have hc := PrimeGap186.stdAddChar_coprime_crt m n hmn (A * d⁻¹)
    change ZMod.stdAddChar (A * d⁻¹) =
      ZMod.stdAddChar ((n : ZMod m)⁻¹ * incidenceCRTLeft hmn (A * d⁻¹)) *
        ZMod.stdAddChar ((m : ZMod n)⁻¹ * incidenceCRTRight hmn (A * d⁻¹)) at hc
    simpa only [map_mul, PrimeGap186.phaseCRT_map_inv _ hd,
      incidenceCRTScaledLeft, incidenceCRTScaledRight, mul_assoc] using hc
  · rcases not_and_or.mp (mt (incidenceCRT_isUnit_iff hmn d).mpr hd) with hL | hR
    · simp only [ite_eq_right hd, ite_eq_right hL, zero_mul]
    · simp only [ite_eq_right hd, ite_eq_right hR, mul_zero]

theorem incidenceJointChar_crt {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : m.Coprime n) (ξ z : ZMod (m * n) × ZMod (m * n)) :
    incidenceJointChar ξ z =
      incidenceJointChar (incidenceCRTScaledLeft hmn ξ.1, incidenceCRTScaledLeft hmn ξ.2)
        (incidenceCRTLeft hmn z.1, incidenceCRTLeft hmn z.2) *
      incidenceJointChar (incidenceCRTScaledRight hmn ξ.1, incidenceCRTScaledRight hmn ξ.2)
        (incidenceCRTRight hmn z.1, incidenceCRTRight hmn z.2) := by
  have hc := PrimeGap186.stdAddChar_coprime_crt m n hmn (ξ.1 * z.1 + ξ.2 * z.2)
  change ZMod.stdAddChar (ξ.1 * z.1 + ξ.2 * z.2) =
    ZMod.stdAddChar ((n : ZMod m)⁻¹ * incidenceCRTLeft hmn (ξ.1 * z.1 + ξ.2 * z.2)) *
      ZMod.stdAddChar ((m : ZMod n)⁻¹ * incidenceCRTRight hmn (ξ.1 * z.1 + ξ.2 * z.2)) at hc
  simpa only [incidenceJointChar, incidenceCRTScaledLeft, incidenceCRTScaledRight,
    map_add, map_mul, mul_add, mul_assoc] using hc

/-- The complete twisted Gram matrix is an actual reindexed tensor product. -/
theorem incidenceModeMod_crt {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : m.Coprime n) (A : ZMod (m * n)) (ξ : ZMod (m * n) × ZMod (m * n)) :
    incidenceModeMod A ξ =
      (incidenceModeMod (incidenceCRTScaledLeft hmn A)
          (incidenceCRTScaledLeft hmn ξ.1, incidenceCRTScaledLeft hmn ξ.2) ⊗ₖ
        incidenceModeMod (incidenceCRTScaledRight hmn A)
          (incidenceCRTScaledRight hmn ξ.1, incidenceCRTScaledRight hmn ξ.2)).submatrix
            (ZMod.chineseRemainder hmn) (ZMod.chineseRemainder hmn) := by
  ext b b'
  let f (z : ZMod m × ZMod m) : ℂ :=
    incidenceJointChar (incidenceCRTScaledLeft hmn ξ.1, incidenceCRTScaledLeft hmn ξ.2) z *
      star (incidenceMatrixMod (incidenceCRTScaledLeft hmn A) z (incidenceCRTLeft hmn b)) *
        incidenceMatrixMod (incidenceCRTScaledLeft hmn A) z (incidenceCRTLeft hmn b')
  let g (z : ZMod n × ZMod n) : ℂ :=
    incidenceJointChar (incidenceCRTScaledRight hmn ξ.1, incidenceCRTScaledRight hmn ξ.2) z *
      star (incidenceMatrixMod (incidenceCRTScaledRight hmn A) z (incidenceCRTRight hmn b)) *
        incidenceMatrixMod (incidenceCRTScaledRight hmn A) z (incidenceCRTRight hmn b')
  change incidenceWeightedGram (incidenceMatrixMod A) (incidenceJointChar ξ) b b' = _
  rw [incidenceWeightedGram_apply]
  calc
    _ = ∑ z : (ZMod m × ZMod m) × (ZMod n × ZMod n), f z.1 * g z.2 := by
      refine Fintype.sum_equiv (incidenceCRTRows hmn) _ _ ?_
      intro z
      rw [incidenceJointChar_crt hmn, incidenceMatrixMod_crt hmn,
        incidenceMatrixMod_crt hmn]
      simp only [star_mul]
      change _ = f (incidenceCRTLeft hmn z.1, incidenceCRTLeft hmn z.2) *
        g (incidenceCRTRight hmn z.1, incidenceCRTRight hmn z.2)
      dsimp only [f, g]
      ring
    _ = (∑ z, f z) * ∑ z, g z := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ = _ := by
      simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, incidenceModeMod,
        incidenceMode, incidenceWeightedGram_apply, incidenceCRTLeft, incidenceCRTRight,
        RingHom.comp_apply, f, g]
      rfl

theorem incidenceModeMod_crt_norm_le {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : m.Coprime n) (A : ZMod (m * n)) (ξ : ZMod (m * n) × ZMod (m * n)) :
    ‖incidenceModeMod A ξ‖ ≤
      ‖incidenceModeMod (incidenceCRTScaledLeft hmn A)
        (incidenceCRTScaledLeft hmn ξ.1, incidenceCRTScaledLeft hmn ξ.2)‖ *
      ‖incidenceModeMod (incidenceCRTScaledRight hmn A)
        (incidenceCRTScaledRight hmn ξ.1, incidenceCRTScaledRight hmn ξ.2)‖ := by
  rw [incidenceModeMod_crt hmn]
  change ‖Matrix.submatrix _ (ZMod.chineseRemainder hmn).toEquiv
    (ZMod.chineseRemainder hmn).toEquiv‖ ≤ _
  rw [incidence_submatrix_equiv_norm]
  exact incidence_kronecker_norm_le _ _

#print axioms incidenceMatrixMod_eq_prime
#print axioms incidenceMatrixMod_crt
#print axioms incidenceJointChar_crt
#print axioms incidenceModeMod_crt
#print axioms incidenceModeMod_crt_norm_le

end PrimeGap182Audit

end

-- IncidenceZeroBound.lean

/-!
# Exact zero-mode bound for every squarefree modulus

The prime Gram estimate is transferred through actual CRT tensor products,
without a prime-counting loss. Modulus one retains its constant column.
-/

noncomputable section

namespace PrimeGap182Audit

open Matrix WithLp
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

theorem primeIncidenceMatrix_norm_le {p : ℕ} [Fact p.Prime]
    (A : ZMod p) (hA : A ≠ 0) : ‖primeIncidenceMatrix A‖ ≤ (p : ℝ) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg p) fun x => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg p) (norm_nonneg x))).mp
  change ‖(toLp 2 (primeIncidenceMatrix A *ᵥ x) :
    EuclideanSpace ℂ (ZMod p × ZMod p))‖ ^ 2 ≤ _
  simpa only [EuclideanSpace.norm_sq_eq, mul_pow, incidenceVectorEnergy] using
    primeIncidenceVectorEnergy_le A hA x

theorem primeIncidenceMode_zero_norm_le {p : ℕ} [Fact p.Prime]
    (A : ZMod p) (hA : A ≠ 0) : ‖primeIncidenceMode A 0‖ ≤ (p : ℝ) ^ 2 := by
  rw [primeIncidenceMode_zero, primeIncidenceZeroMode, Matrix.l2_opNorm_conjTranspose_mul_self]
  simpa only [sq] using mul_le_mul
    (primeIncidenceMatrix_norm_le A hA) (primeIncidenceMatrix_norm_le A hA)
    (norm_nonneg _) (Nat.cast_nonneg p)

theorem incidenceModeMod_one (A : ZMod 1) (ξ : ZMod 1 × ZMod 1) :
    incidenceModeMod A ξ = 1 := by
  have hR : incidenceMatrixMod A = fun _ _ => (1 : ℂ) := by
    ext z b
    have hu : IsUnit (z.1 * (z.2 + z.1 * b)) := by
      rw [Subsingleton.elim (z.1 * (z.2 + z.1 * b)) 1]
      exact isUnit_one
    simp only [incidenceMatrixMod, ite_eq_left hu]
    rw [Subsingleton.elim (A * (z.1 * (z.2 + z.1 * b))⁻¹) 0, AddChar.map_zero_eq_one]
  rw [Subsingleton.elim ξ 0, incidenceModeMod, incidenceMode_zero, hR]
  ext b b'
  have hbb : b = b' := Subsingleton.elim _ _
  subst b'
  rw [Matrix.one_apply_eq]
  change (∑ _ : ZMod 1 × ZMod 1, star (1 : ℂ) * 1) = 1
  simp

/-- No factor depending on the number of primes is charged to the zero mode. -/
theorem incidenceModeMod_zero_norm_le {q : ℕ} [NeZero q] (hq : Squarefree q)
    (A : ZMod q) (hA : IsUnit A) : ‖incidenceModeMod A 0‖ ≤ (q : ℝ) ^ 2 := by
  have hmain : ∀ q : ℕ, ∀ [NeZero q], Squarefree q →
      ∀ A : ZMod q, IsUnit A → ‖incidenceModeMod A 0‖ ≤ (q : ℝ) ^ 2 := by
    refine induction_on_primes ?_ ?_ ?_
    · intro _
      exact False.elim (NeZero.ne 0 rfl)
    · intro _ _ A _
      rw [incidenceModeMod_one]
      simp
    · intro p n hp ih _ hpn A hA
      have hn : Squarefree n := hpn.of_mul_right
      let : NeZero n := ⟨hn.ne_zero⟩
      let : Fact p.Prime := ⟨hp⟩
      have hcop : p.Coprime n := Nat.coprime_of_squarefree_mul hpn
      have hleft := incidenceCRTScaledLeft_isUnit hcop A hA
      have hright := incidenceCRTScaledRight_isUnit hcop A hA
      have hcrt := incidenceModeMod_crt_norm_le hcop A 0
      simp only [Prod.fst_zero, Prod.snd_zero, incidenceCRTScaledLeft_zero,
        incidenceCRTScaledRight_zero] at hcrt
      have hl : ‖incidenceModeMod (incidenceCRTScaledLeft hcop A) 0‖ ≤ (p : ℝ) ^ 2 := by
        rw [incidenceModeMod_eq_prime]
        exact primeIncidenceMode_zero_norm_le _ hleft.ne_zero
      calc
        _ ≤ ‖incidenceModeMod (incidenceCRTScaledLeft hcop A) 0‖ *
          ‖incidenceModeMod (incidenceCRTScaledRight hcop A) 0‖ := hcrt
        _ ≤ (p : ℝ) ^ 2 * (n : ℝ) ^ 2 :=
          mul_le_mul hl (ih hn _ hright) (norm_nonneg _) (sq_nonneg _)
        _ = _ := by push_cast; ring
  exact hmain q hq A hA

#print axioms primeIncidenceMatrix_norm_le
#print axioms primeIncidenceMode_zero_norm_le
#print axioms incidenceModeMod_one
#print axioms incidenceModeMod_zero_norm_le

end PrimeGap182Audit

end

-- IncidenceSquarefree.lean

/-!
# All squarefree incidence modes from the local rank-four scalar input

A single unit multiplier on both integer frequencies is retained through the
CRT induction. This makes vanishing at each prime exactly divisibility of
the original two integers, rather than a new arithmetic assumption.
-/

noncomputable section

namespace PrimeGap182Audit

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- The finite-field input at each prime, with no asymptotic assertion. -/
def AllIncidenceRankFourBounds : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], IncidenceRankFourBound p

def incidenceFrequencyFactor (p : ℕ) (h ν : ℤ) : ℝ :=
  if (p : ℤ) ∣ h ∧ (p : ℤ) ∣ ν then (p : ℝ) else 1

def incidencePrimeFactorBound (p : ℕ) (h ν : ℤ) : ℝ :=
  8 * (p : ℝ) * Real.sqrt (p : ℝ) * Real.sqrt (incidenceFrequencyFactor p h ν)

theorem incidenceFrequencyFactor_nonneg (p : ℕ) (h ν : ℤ) :
    0 ≤ incidenceFrequencyFactor p h ν := by
  unfold incidenceFrequencyFactor
  split_ifs <;> positivity

theorem incidencePrimeFactorBound_nonneg (p : ℕ) (h ν : ℤ) :
    0 ≤ incidencePrimeFactorBound p h ν := by
  unfold incidencePrimeFactorBound
  positivity

theorem incidenceModeMod_prime_scaled_norm_le {p : ℕ} [Fact p.Prime]
    (hK4 : IncidenceRankFourBound p) (A t : ZMod p) (hA : IsUnit A) (ht : IsUnit t)
    (h ν : ℤ) :
    ‖incidenceModeMod A (t * (h : ZMod p), t * (ν : ZMod p))‖ ≤
      incidencePrimeFactorBound p h ν := by
  rw [incidenceModeMod_eq_prime]
  by_cases hd : (p : ℤ) ∣ h ∧ (p : ℤ) ∣ ν
  · have hh : (h : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd h p).mpr hd.1
    have hν : (ν : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ν p).mpr hd.2
    simp only [hh, hν, mul_zero]
    calc
      _ ≤ (p : ℝ) ^ 2 := primeIncidenceMode_zero_norm_le A hA.ne_zero
      _ ≤ 8 * (p : ℝ) ^ 2 := by nlinarith [sq_nonneg (p : ℝ)]
      _ = incidencePrimeFactorBound p h ν := by
        simp only [incidencePrimeFactorBound, incidenceFrequencyFactor, ite_eq_left hd]
        rw [mul_assoc (8 * (p : ℝ)), Real.mul_self_sqrt (Nat.cast_nonneg p)]
        ring
  · have hξ : (t * (h : ZMod p), t * (ν : ZMod p)) ≠ 0 := by
      intro heq
      have hh : (h : ZMod p) = 0 :=
        (mul_eq_zero.mp (congrArg Prod.fst heq)).resolve_left ht.ne_zero
      have hν : (ν : ZMod p) = 0 :=
        (mul_eq_zero.mp (congrArg Prod.snd heq)).resolve_left ht.ne_zero
      exact hd ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd h p).mp hh,
        (ZMod.intCast_zmod_eq_zero_iff_dvd ν p).mp hν⟩
    simpa only [incidencePrimeFactorBound, incidenceFrequencyFactor,
      ite_eq_right hd, Real.sqrt_one, mul_one] using
      primeIncidenceMode_norm_le A hA.ne_zero hK4 _ hξ

/-- The exact product of prime bounds, proved on the actual composite modes. -/
theorem incidenceModeMod_squarefree_product_bound (hK4 : AllIncidenceRankFourBounds)
    {q : ℕ} [NeZero q] (hq : Squarefree q) (A t : ZMod q)
    (hA : IsUnit A) (ht : IsUnit t) (h ν : ℤ) :
    ‖incidenceModeMod A (t * (h : ZMod q), t * (ν : ZMod q))‖ ≤
      ∏ p ∈ q.primeFactors, incidencePrimeFactorBound p h ν := by
  have hmain : ∀ q : ℕ, ∀ [NeZero q], Squarefree q →
      ∀ A t : ZMod q, IsUnit A → IsUnit t → ∀ h ν : ℤ,
      ‖incidenceModeMod A (t * (h : ZMod q), t * (ν : ZMod q))‖ ≤
        ∏ p ∈ q.primeFactors, incidencePrimeFactorBound p h ν := by
    refine induction_on_primes ?_ ?_ ?_
    · intro _
      exact False.elim (NeZero.ne 0 rfl)
    · intro _ _ A _ _ _ _ _
      rw [incidenceModeMod_one]
      simp
    · intro p n hp ih _ hpn A t hA ht h ν
      have hn : Squarefree n := hpn.of_mul_right
      let : NeZero n := ⟨hn.ne_zero⟩
      let : Fact p.Prime := ⟨hp⟩
      have hcop : p.Coprime n := Nat.coprime_of_squarefree_mul hpn
      have hAL := incidenceCRTScaledLeft_isUnit hcop A hA
      have hAR := incidenceCRTScaledRight_isUnit hcop A hA
      have htL := incidenceCRTScaledLeft_isUnit hcop t ht
      have htR := incidenceCRTScaledRight_isUnit hcop t ht
      have hcrt := incidenceModeMod_crt_norm_le hcop A (t * (h : ZMod (p * n)), t * (ν : ZMod (p * n)))
      simp only [incidenceCRTScaledLeft_mul_intCast, incidenceCRTScaledRight_mul_intCast] at hcrt
      have hleft := incidenceModeMod_prime_scaled_norm_le (hK4 p)
        (incidenceCRTScaledLeft hcop A) (incidenceCRTScaledLeft hcop t) hAL htL h ν
      have hright := ih hn (incidenceCRTScaledRight hcop A)
        (incidenceCRTScaledRight hcop t) hAR htR h ν
      rw [hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors,
        hp.primeFactors, Finset.prod_singleton]
      exact hcrt.trans (mul_le_mul hleft hright (norm_nonneg _)
        (incidencePrimeFactorBound_nonneg p h ν))
  exact hmain q hq A t hA ht h ν

theorem incidenceFrequencyFactor_prod {q : ℕ} (hq : Squarefree q) (h ν : ℤ) :
    (∏ p ∈ q.primeFactors, incidenceFrequencyFactor p h ν) =
      (Nat.gcd q (Int.gcd h ν) : ℝ) := by
  let d := Nat.gcd q (Int.gcd h ν)
  have hd : d ∣ q := Nat.gcd_dvd_left q (Int.gcd h ν)
  have hdsq : Squarefree d := hq.squarefree_of_dvd hd
  have hfilter : q.primeFactors.filter (fun p : ℕ => (p : ℤ) ∣ h ∧ (p : ℤ) ∣ ν) =
      d.primeFactors := by
    rw [← Nat.primeFactors_filter_dvd_of_dvd hq.ne_zero hd]
    apply Finset.filter_congr
    intro p hp
    simp only [d, Int.gcd_def, Int.natCast_dvd, Nat.dvd_gcd_iff,
      Nat.dvd_of_mem_primeFactors hp, true_and]
  simp only [incidenceFrequencyFactor]
  rw [← Finset.prod_filter, hfilter, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hdsq]

theorem incidencePrimeFactorBound_prod {q : ℕ} (hq : Squarefree q) (h ν : ℤ) :
    (∏ p ∈ q.primeFactors, incidencePrimeFactorBound p h ν) =
      (8 : ℝ) ^ q.primeFactors.card * (q : ℝ) * Real.sqrt (q : ℝ) *
        Real.sqrt (Nat.gcd q (Int.gcd h ν) : ℝ) := by
  have hprod : (∏ p ∈ q.primeFactors, (p : ℝ)) = (q : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hq]
  simp only [incidencePrimeFactorBound, Finset.prod_mul_distrib, Finset.prod_const]
  rw [← Real.sqrt_prod _ (fun p _ => Nat.cast_nonneg p),
    ← Real.sqrt_prod _ (fun p _ => incidenceFrequencyFactor_nonneg p h ν),
    hprod, incidenceFrequencyFactor_prod hq]

/-- Explicit squarefree bound before replacing the prime-count factor by q^η. -/
theorem incidenceModeMod_squarefree_norm_le (hK4 : AllIncidenceRankFourBounds)
    {q : ℕ} [NeZero q] (hq : Squarefree q) (A : ZMod q) (hA : IsUnit A)
    (h ν : ℤ) :
    ‖incidenceModeMod A ((h : ZMod q), (ν : ZMod q))‖ ≤
      (8 : ℝ) ^ q.primeFactors.card * (q : ℝ) * Real.sqrt (q : ℝ) *
        Real.sqrt (Nat.gcd q (Int.gcd h ν) : ℝ) := by
  have hb := incidenceModeMod_squarefree_product_bound hK4 hq A 1 hA isUnit_one h ν
  simpa only [one_mul, incidencePrimeFactorBound_prod hq] using hb

#print axioms incidenceModeMod_prime_scaled_norm_le
#print axioms incidenceModeMod_squarefree_product_bound
#print axioms incidenceFrequencyFactor_prod
#print axioms incidencePrimeFactorBound_prod
#print axioms incidenceModeMod_squarefree_norm_le

end PrimeGap182Audit

end

-- IncidenceSquarefreeCompletion.lean

/-!
# Squarefree modes and sharp weighted completion

The uniform prime-count loss is derived from the existing elementary
subpower bound. The actual zero mode retains constant one in Loewner order
and in every nonnegative finite weighted energy estimate.
-/

noncomputable section

namespace PrimeGap182Audit

open Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]

theorem incidenceVectorEnergy_le_gram_norm (R : Matrix ρ ι ℂ) (C : ℝ)
    (hR : ‖Rᴴ * R‖ ≤ C) (c : ι → ℂ) :
    incidenceVectorEnergy (R *ᵥ c) ≤ C * incidenceVectorEnergy c := by
  have hgram : star c ⬝ᵥ ((Rᴴ * R) *ᵥ c) =
      (incidenceVectorEnergy (R *ᵥ c) : ℂ) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose,
      star_star, incidenceVectorEnergy_cast]
  have henergy : 0 ≤ incidenceVectorEnergy (R *ᵥ c) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ = ‖star c ⬝ᵥ ((Rᴴ * R) *ᵥ c)‖ := by
      rw [hgram, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg henergy]
    _ ≤ ‖Rᴴ * R‖ * incidenceVectorEnergy c := incidence_quadratic_norm_le _ _
    _ ≤ C * incidenceVectorEnergy c := mul_le_mul_of_nonneg_right hR
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem incidence_gram_le_of_norm (R : Matrix ρ ι ℂ) (C : ℝ)
    (hR : ‖Rᴴ * R‖ ≤ C) :
    ((C : ℂ) • (1 : Matrix ι ι ℂ) - Rᴴ * R).PosSemidef := by
  have hHerm : ((C : ℂ) • (1 : Matrix ι ι ℂ) - Rᴴ * R).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm
  intro c
  have hgram : star c ⬝ᵥ ((Rᴴ * R) *ᵥ c) =
      (incidenceVectorEnergy (R *ᵥ c) : ℂ) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose,
      star_star, incidenceVectorEnergy_cast]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hgram, incidenceVectorEnergy_cast]
  rw [Complex.nonneg_iff]
  constructor
  · simpa only [Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re,
      sub_nonneg] using incidenceVectorEnergy_le_gram_norm R C hR c
  · simp

theorem incidenceModeMod_zero_posSemidef {q : ℕ} [NeZero q] (A : ZMod q) :
    (incidenceModeMod A 0).PosSemidef := by
  rw [incidenceModeMod, incidenceMode_zero]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The exact squarefree zero-frequency Loewner upper bound. -/
theorem incidenceModeMod_zero_le {q : ℕ} [NeZero q] (hq : Squarefree q)
    (A : ZMod q) (hA : IsUnit A) :
    (((q : ℂ) ^ 2) • (1 : Matrix (ZMod q) (ZMod q) ℂ) -
      incidenceModeMod A 0).PosSemidef := by
  have hn := incidenceModeMod_zero_norm_le hq A hA
  rw [incidenceModeMod, incidenceMode_zero] at hn ⊢
  simpa only [Complex.ofReal_pow, Complex.ofReal_natCast] using
    incidence_gram_le_of_norm (incidenceMatrixMod A) ((q : ℝ) ^ 2) hn

/-- The frequency gcd on actual residue classes, including the zero frequency. -/
def incidenceFrequencyGCD {q : ℕ} (ξ : ZMod q × ZMod q) : ℕ :=
  Nat.gcd q (Nat.gcd ξ.1.val ξ.2.val)

set_option maxHeartbeats 600000 in
theorem incidenceModeMod_squarefree_norm_le_residue (hK4 : AllIncidenceRankFourBounds)
    {q : ℕ} [NeZero q] (hq : Squarefree q) (A : ZMod q) (hA : IsUnit A)
    (ξ : ZMod q × ZMod q) :
    ‖incidenceModeMod A ξ‖ ≤
      (8 : ℝ) ^ q.primeFactors.card * (q : ℝ) * Real.sqrt (q : ℝ) *
        Real.sqrt (incidenceFrequencyGCD ξ : ℝ) := by
  have hb := incidenceModeMod_squarefree_norm_le hK4 hq A hA
    (ξ.1.val : ℤ) (ξ.2.val : ℤ)
  have hfst : ((ξ.1.val : ℤ) : ZMod q) = ξ.1 := by
    rw [Int.cast_natCast]
    exact ZMod.natCast_zmod_val ξ.1
  have hsnd : ((ξ.2.val : ℤ) : ZMod q) = ξ.2 := by
    rw [Int.cast_natCast]
    exact ZMod.natCast_zmod_val ξ.2
  rw [hfst, hsnd] at hb
  simpa only [Int.gcd_def, Int.natAbs_natCast, incidenceFrequencyGCD, Prod.mk.eta] using hb

/-- The manuscript's uniform squarefree mode bound with its precise gcd factor. -/
theorem incidenceModeMod_uniform_norm_le (hK4 : AllIncidenceRankFourBounds)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], Squarefree q →
      ∀ A : ZMod q, IsUnit A → ∀ h ν : ℤ,
      ‖incidenceModeMod A ((h : ZMod q), (ν : ZMod q))‖ ≤
        C * (q : ℝ) ^ ((3 : ℝ) / 2 + η) * Real.sqrt (Nat.gcd q (Int.gcd h ν) : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := PrimeGap186.exists_primeFactors_power_bound
    (by norm_num : (1 : ℝ) ≤ 8) hη
  refine ⟨C, hC, ?_⟩
  intro q _ hq A hA h ν
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hbase : (q : ℝ) ^ η * (q : ℝ) * Real.sqrt (q : ℝ) =
      (q : ℝ) ^ ((3 : ℝ) / 2 + η) := by
    calc
      _ = (q : ℝ) ^ η * (q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = _ := by
        rw [← Real.rpow_add hq0, ← Real.rpow_add hq0]
        congr 1
        ring
  calc
    _ ≤ (8 : ℝ) ^ q.primeFactors.card * (q : ℝ) * Real.sqrt (q : ℝ) *
        Real.sqrt (Nat.gcd q (Int.gcd h ν) : ℝ) :=
      incidenceModeMod_squarefree_norm_le hK4 hq A hA h ν
    _ ≤ (C * (q : ℝ) ^ η) * (q : ℝ) * Real.sqrt (q : ℝ) *
        Real.sqrt (Nat.gcd q (Int.gcd h ν) : ℝ) := by
      gcongr
      exact hbound q (NeZero.ne q)
    _ = _ := by rw [mul_assoc C, mul_assoc C, hbase]

/-- Constant-one mean plus the actual nonzero Fourier modes, for every
nonnegative finite weight on the complete squarefree row set. -/
theorem incidenceRowEnergy_squarefree_le (hK4 : AllIncidenceRankFourBounds)
    {q : ℕ} [NeZero q] (hq : Squarefree q) (A : ZMod q) (hA : IsUnit A)
    (W : ZMod q × ZMod q → ℝ) (hW : ∀ z, 0 ≤ W z) (c : ZMod q → ℂ) :
    incidenceRowEnergy (incidenceMatrixMod A) W c ≤
      ((∑ z, W z) + ((q : ℝ) ^ 2)⁻¹ *
        ∑ ξ ∈ Finset.univ.erase 0,
          ‖incidenceJointDFT (fun z => (W z : ℂ)) ξ‖ *
            ((8 : ℝ) ^ q.primeFactors.card * (q : ℝ) * Real.sqrt (q : ℝ) *
              Real.sqrt (incidenceFrequencyGCD ξ : ℝ))) * incidenceVectorEnergy c := by
  let B (ξ : ZMod q × ZMod q) : ℝ :=
    (8 : ℝ) ^ q.primeFactors.card * (q : ℝ) * Real.sqrt (q : ℝ) *
      Real.sqrt (incidenceFrequencyGCD ξ : ℝ)
  have hmean : incidenceVectorEnergy (incidenceMatrixMod A *ᵥ c) ≤
      (q : ℝ) ^ 2 * incidenceVectorEnergy c := by
    apply incidenceVectorEnergy_le_gram_norm
    simpa only [incidenceModeMod, incidenceMode_zero] using
      incidenceModeMod_zero_norm_le hq A hA
  have hmass : 0 ≤ ∑ z, W z := Finset.sum_nonneg fun z _ => hW z
  have hB : ∀ ξ, ξ ≠ 0 → ‖incidenceMode (incidenceMatrixMod A) ξ‖ ≤ B ξ :=
    fun ξ _ => incidenceModeMod_squarefree_norm_le_residue hK4 hq A hA ξ
  calc
    _ ≤ ((q : ℝ) ^ 2)⁻¹ *
        ((∑ z, W z) * incidenceVectorEnergy (incidenceMatrixMod A *ᵥ c) +
          (∑ ξ ∈ Finset.univ.erase 0,
            ‖incidenceJointDFT (fun z => (W z : ℂ)) ξ‖ * B ξ) * incidenceVectorEnergy c) :=
      incidenceRowEnergy_le_modes _ W c B hB
    _ ≤ ((q : ℝ) ^ 2)⁻¹ *
        ((∑ z, W z) * ((q : ℝ) ^ 2 * incidenceVectorEnergy c) +
          (∑ ξ ∈ Finset.univ.erase 0,
            ‖incidenceJointDFT (fun z => (W z : ℂ)) ξ‖ * B ξ) * incidenceVectorEnergy c) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hmean hmass) le_rfl)
        (inv_nonneg.mpr (sq_nonneg _))
    _ = _ := by
      have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
      dsimp only [B]
      field_simp
      simp only [mul_assoc, mul_left_comm, mul_comm]

#print axioms incidence_gram_le_of_norm
#print axioms incidenceModeMod_zero_posSemidef
#print axioms incidenceModeMod_zero_le
#print axioms incidenceModeMod_squarefree_norm_le_residue
#print axioms incidenceModeMod_uniform_norm_le
#print axioms incidenceRowEnergy_squarefree_le

end PrimeGap182Audit

end

-- IncidenceShearLattice.lean

/-!
# A uniform sheared lattice bound

The reciprocal-square majorant is summed with arbitrary real translation,
then the zero pair is removed before the two-dimensional sum. In particular,
subunit scales do not introduce an erroneous constant term.
-/

noncomputable section

namespace PrimeGap182Audit

open scoped BigOperators

def incidenceDecay (a x : ℝ) : ℝ := (1 + a * |x|)⁻¹ ^ 2

theorem incidenceDecay_nonneg (a x : ℝ) : 0 ≤ incidenceDecay a x := sq_nonneg _

theorem incidenceDecay_antitone_abs (a : ℝ) (ha : 0 ≤ a) {x y : ℝ}
    (hxy : |x| ≤ |y|) : incidenceDecay a y ≤ incidenceDecay a x := by
  have hx : 0 < 1 + a * |x| := by positivity
  unfold incidenceDecay
  apply pow_le_pow_left₀ (by positivity)
  exact inv_anti₀ hx (by gcongr)

/-- Uniformity first on the unit interval; both endpoint cases are included. -/
theorem incidenceDecay_shift_unit_interval (a θ : ℝ) (ha : 0 < a)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Summable (fun j : ℤ => incidenceDecay a ((j : ℝ) + θ)) ∧
      (∑' j : ℤ, incidenceDecay a ((j : ℝ) + θ)) ≤ 2 + 4 / a := by
  have hc := PrimeGap186.reciprocalSquare_integer_lattice_bounds a ha
  have hs0 : Summable (fun j : ℤ => incidenceDecay a (j : ℝ)) := hc.1
  have hs1 : Summable (fun j : ℤ => incidenceDecay a ((j + 1 : ℤ) : ℝ)) :=
    hs0.comp_injective (fun _ _ h => add_right_cancel h)
  have hp (j : ℤ) :
      incidenceDecay a ((j : ℝ) + θ) ≤
        incidenceDecay a (j : ℝ) + incidenceDecay a ((j + 1 : ℤ) : ℝ) := by
    by_cases hj : 0 ≤ j
    · have hjR : (0 : ℝ) ≤ j := by exact_mod_cast hj
      have habs : |(j : ℝ)| ≤ |(j : ℝ) + θ| := by
        rw [abs_of_nonneg hjR, abs_of_nonneg (add_nonneg hjR hθ0)]
        linarith
      exact (incidenceDecay_antitone_abs a ha.le habs).trans
        (le_add_of_nonneg_right (incidenceDecay_nonneg _ _))
    · have hj1 : j + 1 ≤ 0 := by omega
      have hj1R : (j : ℝ) + 1 ≤ 0 := by exact_mod_cast hj1
      have habs : |((j + 1 : ℤ) : ℝ)| ≤ |(j : ℝ) + θ| := by
        rw [Int.cast_add, Int.cast_one, abs_of_nonpos hj1R,
          abs_of_nonpos (by linarith : (j : ℝ) + θ ≤ 0)]
        linarith
      exact (incidenceDecay_antitone_abs a ha.le habs).trans
        (le_add_of_nonneg_left (incidenceDecay_nonneg _ _))
  have hs := Summable.of_nonneg_of_le (fun j => incidenceDecay_nonneg _ _) hp (hs0.add hs1)
  refine ⟨hs, ?_⟩
  calc
    _ ≤ ∑' j : ℤ, (incidenceDecay a (j : ℝ) + incidenceDecay a ((j + 1 : ℤ) : ℝ)) :=
      Summable.tsum_le_tsum hp hs (hs0.add hs1)
    _ = (∑' j : ℤ, incidenceDecay a (j : ℝ)) +
        ∑' j : ℤ, incidenceDecay a ((j + 1 : ℤ) : ℝ) := hs0.tsum_add hs1
    _ = 2 * ∑' j : ℤ, incidenceDecay a (j : ℝ) := by
      have ht : (∑' j : ℤ, incidenceDecay a ((j + 1 : ℤ) : ℝ)) =
          ∑' j : ℤ, incidenceDecay a (j : ℝ) :=
        (Equiv.addRight (1 : ℤ)).tsum_eq (fun j : ℤ => incidenceDecay a (j : ℝ))
      rw [ht]
      ring
    _ ≤ 2 * (1 + 2 / a) := mul_le_mul_of_nonneg_left hc.2.1 (by norm_num)
    _ = _ := by ring

/-- Arbitrary real translations, with a constant independent of the translation. -/
theorem incidenceDecay_shift_bounds (a θ : ℝ) (ha : 0 < a) :
    Summable (fun j : ℤ => incidenceDecay a ((j : ℝ) + θ)) ∧
      (∑' j : ℤ, incidenceDecay a ((j : ℝ) + θ)) ≤ 2 + 4 / a := by
  let k : ℤ := ⌊θ⌋
  let r : ℝ := θ - k
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Int.floor_le θ)
  have hr1 : r ≤ 1 := by
    dsimp only [r, k]
    linarith [Int.lt_floor_add_one θ]
  have hs := incidenceDecay_shift_unit_interval a r ha hr0 hr1
  let e := Equiv.addRight k
  have heq (j : ℤ) : incidenceDecay a ((j : ℝ) + θ) =
      incidenceDecay a (((e j : ℤ) : ℝ) + r) := by
    change incidenceDecay a ((j : ℝ) + θ) =
      incidenceDecay a (((j + k : ℤ) : ℝ) + r)
    congr 1
    push_cast
    dsimp only [r]
    ring
  have hsum : Summable (fun j : ℤ => incidenceDecay a (((e j : ℤ) : ℝ) + r)) :=
    hs.1.comp_injective e.injective
  refine ⟨hsum.congr (fun j => (heq j).symm), ?_⟩
  simp_rw [heq]
  rw [e.tsum_eq (fun j : ℤ => incidenceDecay a ((j : ℝ) + r))]
  exact hs.2

/-- Excluding the zero integer costs only the scale, even when it is below one. -/
theorem incidenceDecay_nonzero_bounds (a : ℝ) (ha : 0 < a) :
    Summable (fun j : ℤ => if j = 0 then 0 else incidenceDecay a (j : ℝ)) ∧
      (∑' j : ℤ, if j = 0 then 0 else incidenceDecay a (j : ℝ)) ≤ 2 / a := by
  have hc := PrimeGap186.reciprocalSquare_integer_lattice_bounds a ha
  have hs : Summable (fun j : ℤ => if j = 0 then 0 else incidenceDecay a (j : ℝ)) :=
    Summable.of_nonneg_of_le
      (fun j => by split_ifs <;> first | exact le_rfl | exact incidenceDecay_nonneg _ _)
      (fun j => by split_ifs <;> first | exact incidenceDecay_nonneg _ _ | exact le_rfl) hc.1
  refine ⟨hs, ?_⟩
  have hb := hc.2.2 0
  simpa only [Nat.cast_zero, abs_pos, Int.cast_ne_zero, mul_zero, add_zero,
    mul_one, incidenceDecay, ite_not] using hb

/-- Both frequency coordinates are integers, and only the pair (0,0) is removed. -/
def incidenceShearedNonzeroDecay (a b τ : ℝ) (z : ℤ × ℤ) : ℝ :=
  if z = 0 then 0 else
    incidenceDecay a ((z.1 : ℝ) + τ * (z.2 : ℝ)) * incidenceDecay b (z.2 : ℝ)

theorem incidenceShearedNonzeroDecay_nonneg (a b τ : ℝ) (z : ℤ × ℤ) :
    0 ≤ incidenceShearedNonzeroDecay a b τ z := by
  unfold incidenceShearedNonzeroDecay
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (incidenceDecay_nonneg _ _) (incidenceDecay_nonneg _ _)

/-- The uniform two-dimensional sum, with no constant remaining after the
zero pair is excluded. This is valid for every real shear. -/
theorem incidenceShearedNonzeroDecay_bounds (a b τ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Summable (incidenceShearedNonzeroDecay a b τ) ∧
      (∑' z : ℤ × ℤ, incidenceShearedNonzeroDecay a b τ z) ≤
        8 / (a * b) + 4 / b + 2 / a := by
  let F (z : ℤ × ℤ) := incidenceShearedNonzeroDecay a b τ (z.2, z.1)
  let B (ν : ℤ) := (if ν = 0 then 2 / a else 0) +
    (2 + 4 / a) * (if ν = 0 then 0 else incidenceDecay b (ν : ℝ))
  have hzero := incidenceDecay_nonzero_bounds a ha
  have hvertical := incidenceDecay_nonzero_bounds b hb
  have hF0 (h : ℤ) : F (0, h) = if h = 0 then 0 else incidenceDecay a (h : ℝ) := by
    by_cases hh : h = 0 <;> simp [F, incidenceShearedNonzeroDecay, incidenceDecay, hh]
  have hFn (ν : ℤ) (hν : ν ≠ 0) (h : ℤ) :
      F (ν, h) = incidenceDecay a ((h : ℝ) + τ * (ν : ℝ)) * incidenceDecay b (ν : ℝ) := by
    simp [F, incidenceShearedNonzeroDecay, hν]
  have hrows (ν : ℤ) : Summable (fun h : ℤ => F (ν, h)) := by
    by_cases hν : ν = 0
    · subst ν
      simpa only [hF0] using hzero.1
    · simpa only [hFn ν hν] using
        (incidenceDecay_shift_bounds a (τ * (ν : ℝ)) ha).1.mul_right
          (incidenceDecay b (ν : ℝ))
  have hrows_le (ν : ℤ) : (∑' h : ℤ, F (ν, h)) ≤ B ν := by
    by_cases hν : ν = 0
    · subst ν
      simpa only [hF0, B, ite_true, mul_zero, add_zero] using hzero.2
    · simp only [hFn ν hν, B, ite_eq_right hν, zero_add, tsum_mul_right]
      exact mul_le_mul_of_nonneg_right
        (incidenceDecay_shift_bounds a (τ * (ν : ℝ)) ha).2 (incidenceDecay_nonneg _ _)
  have hsingle : Summable (fun ν : ℤ => if ν = 0 then 2 / a else 0) :=
    (hasSum_ite_eq (0 : ℤ) (2 / a)).summable
  have hB : Summable B := hsingle.add (hvertical.1.mul_left (2 + 4 / a))
  have hBsum : (∑' ν : ℤ, B ν) ≤ 8 / (a * b) + 4 / b + 2 / a := by
    calc
      _ = 2 / a + (2 + 4 / a) *
          ∑' ν : ℤ, (if ν = 0 then 0 else incidenceDecay b (ν : ℝ)) := by
        rw [hsingle.tsum_add (hvertical.1.mul_left (2 + 4 / a))]
        simp only [tsum_mul_left, tsum_ite_eq]
      _ ≤ 2 / a + (2 + 4 / a) * (2 / b) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hvertical.2 (by positivity))
      _ = _ := by ring
  have hsumrows : Summable (fun ν : ℤ => ∑' h : ℤ, F (ν, h)) :=
    Summable.of_nonneg_of_le
      (fun ν => tsum_nonneg (fun h => incidenceShearedNonzeroDecay_nonneg a b τ (h, ν)))
      hrows_le hB
  have hF : Summable F :=
    (summable_prod_of_nonneg (fun z => incidenceShearedNonzeroDecay_nonneg a b τ (z.2, z.1))).mpr
      ⟨hrows, hsumrows⟩
  have hFbound : (∑' z : ℤ × ℤ, F z) ≤ 8 / (a * b) + 4 / b + 2 / a := by
    rw [hF.tsum_prod]
    exact (hsumrows.tsum_le_tsum hrows_le hB).trans hBsum
  have hactual : Summable (incidenceShearedNonzeroDecay a b τ) :=
    (Equiv.prodComm ℤ ℤ).summable_iff.mp hF
  refine ⟨hactual, ?_⟩
  have heq : (∑' z : ℤ × ℤ, F z) =
      ∑' z : ℤ × ℤ, incidenceShearedNonzeroDecay a b τ z :=
    (Equiv.prodComm ℤ ℤ).tsum_eq (incidenceShearedNonzeroDecay a b τ)
  rwa [← heq]

/-- The scaled form used after restricting both frequencies to multiples of d. -/
theorem incidenceShearedNonzeroDecay_scaled_bound (T₁ T₂ d τ : ℝ)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hd : 0 < d) :
    (∑' z : ℤ × ℤ, incidenceShearedNonzeroDecay (d / T₁) (d / T₂) τ z) ≤
      8 * (T₁ * T₂ / d ^ 2 + (T₁ + T₂) / d) := by
  have hb := (incidenceShearedNonzeroDecay_bounds (d / T₁) (d / T₂) τ
    (div_pos hd hT₁) (div_pos hd hT₂)).2
  refine hb.trans ?_
  have hcalc : 8 / ((d / T₁) * (d / T₂)) + 4 / (d / T₂) + 2 / (d / T₁) =
      8 * (T₁ * T₂ / d ^ 2) + 4 * (T₂ / d) + 2 * (T₁ / d) := by
    field_simp
  rw [hcalc]
  have h1 : 0 ≤ T₁ / d := div_nonneg hT₁.le hd.le
  have h2 : 0 ≤ T₂ / d := div_nonneg hT₂.le hd.le
  rw [add_div]
  nlinarith

#print axioms incidenceShearedNonzeroDecay_bounds
#print axioms incidenceShearedNonzeroDecay_scaled_bound

#print axioms incidenceDecay_shift_bounds
#print axioms incidenceDecay_nonzero_bounds

end PrimeGap182Audit

end

-- IncidenceGcdLattice.lean

/-!
# The gcd-weighted sheared Fourier lattice

Every common divisor is retained. The divisor majorant, lattice reindexing,
summability and scale bound are proved, including zero coordinates and q=1.
-/

noncomputable section

namespace PrimeGap182Audit

open scoped BigOperators

def incidenceDivisibleDecay (d : ℕ) (a b τ : ℝ) (z : ℤ × ℤ) : ℝ :=
  if (d : ℤ) ∣ z.1 ∧ (d : ℤ) ∣ z.2 then incidenceShearedNonzeroDecay a b τ z else 0

def incidenceGcdDecay (q : ℕ) (a b τ : ℝ) (z : ℤ × ℤ) : ℝ :=
  incidenceShearedNonzeroDecay a b τ z * Real.sqrt (Nat.gcd q (Int.gcd z.1 z.2) : ℝ)

theorem incidenceDivisibleDecay_summable (d : ℕ) (a b τ : ℝ)
    (ha : 0 < a) (hb : 0 < b) : Summable (incidenceDivisibleDecay d a b τ) := by
  apply Summable.of_nonneg_of_le _ _ (incidenceShearedNonzeroDecay_bounds a b τ ha hb).1
  · intro z
    unfold incidenceDivisibleDecay
    split_ifs <;> first | exact le_rfl | exact incidenceShearedNonzeroDecay_nonneg _ _ _ _
  · intro z
    unfold incidenceDivisibleDecay
    split_ifs <;> first | exact le_rfl | exact incidenceShearedNonzeroDecay_nonneg _ _ _ _

/-- The subset of divisible pairs is actually parametrized by multiplying
both coordinates by d. -/
theorem incidenceDivisibleDecay_tsum (d : ℕ) (hd : 0 < d) (a b τ : ℝ) :
    (∑' z : ℤ × ℤ, incidenceDivisibleDecay d a b τ z) =
      ∑' z : ℤ × ℤ, incidenceShearedNonzeroDecay (a * d) (b * d) τ z := by
  let T (z : ℤ × ℤ) : ℤ × ℤ := ((d : ℤ) * z.1, (d : ℤ) * z.2)
  have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hi : Function.Injective T := by
    intro z w heq
    exact Prod.ext (mul_left_cancel₀ hdZ (congrArg Prod.fst heq))
      (mul_left_cancel₀ hdZ (congrArg Prod.snd heq))
  have hsupp : Function.support (incidenceDivisibleDecay d a b τ) ⊆ Set.range T := by
    intro z hz
    have hdiv : (d : ℤ) ∣ z.1 ∧ (d : ℤ) ∣ z.2 := by
      by_contra hn
      exact hz (by simp [incidenceDivisibleDecay, hn])
    obtain ⟨h, hh⟩ := hdiv.1
    obtain ⟨ν, hν⟩ := hdiv.2
    exact ⟨(h, ν), Prod.ext hh.symm hν.symm⟩
  have hterm (z : ℤ × ℤ) :
      incidenceDivisibleDecay d a b τ (T z) =
        incidenceShearedNonzeroDecay (a * d) (b * d) τ z := by
    have hT0 : T z = 0 ↔ z = 0 := by
      have hTzero : T 0 = 0 := by simp [T]
      constructor
      · intro heq
        exact hi (heq.trans hTzero.symm)
      · rintro rfl
        simp [T]
    simp only [incidenceDivisibleDecay, T, dvd_mul_right, and_self, ite_true]
    change incidenceShearedNonzeroDecay a b τ (T z) = _
    simp only [incidenceShearedNonzeroDecay, hT0]
    split_ifs
    · rfl
    · dsimp only [T]
      simp only [incidenceDecay, Int.cast_mul, Int.cast_natCast]
      have hlin : (d : ℝ) * (z.1 : ℝ) + τ * ((d : ℝ) * (z.2 : ℝ)) =
          (d : ℝ) * ((z.1 : ℝ) + τ * (z.2 : ℝ)) := by ring
      rw [hlin, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
      ring
  have heq := hi.tsum_eq hsupp
  simpa only [hterm] using heq.symm

theorem incidence_sqrt_gcd_le_divisor_sum (q : ℕ) (hq : 0 < q) (h ν : ℤ) :
    Real.sqrt (Nat.gcd q (Int.gcd h ν) : ℝ) ≤
      ∑ d ∈ q.divisors, if (d : ℤ) ∣ h ∧ (d : ℤ) ∣ ν then Real.sqrt (d : ℝ) else 0 := by
  let g := Nat.gcd q (Int.gcd h ν)
  have hgmem : g ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q _, hq.ne'⟩
  have hgg : (g : ℤ) ∣ (Int.gcd h ν : ℤ) := by
    exact_mod_cast Nat.gcd_dvd_right q (Int.gcd h ν)
  have hgh : (g : ℤ) ∣ h := hgg.trans (Int.gcd_dvd_left h ν)
  have hgν : (g : ℤ) ∣ ν := hgg.trans (Int.gcd_dvd_right h ν)
  have hh := Finset.single_le_sum
    (f := fun d : ℕ => if (d : ℤ) ∣ h ∧ (d : ℤ) ∣ ν then Real.sqrt (d : ℝ) else 0)
    (fun d _ => by split_ifs <;> positivity) hgmem
  have hgcond : (g : ℤ) ∣ h ∧ (g : ℤ) ∣ ν := ⟨hgh, hgν⟩
  rw [ite_eq_left hgcond] at hh
  exact hh

theorem incidenceDivisibleDecay_weighted_bound (d : ℕ) (hd : 0 < d)
    (a b τ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (d : ℝ) * (∑' z : ℤ × ℤ, incidenceDivisibleDecay d a b τ z) ≤
      8 / (a * b) + 4 / b + 2 / a := by
  rw [incidenceDivisibleDecay_tsum d hd]
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsq : Real.sqrt (d : ℝ) ≤ (d : ℝ) := Real.sqrt_le_self_iff.mpr (Or.inr hd1)
  have hi1 : Real.sqrt (d : ℝ) / d ≤ 1 := (div_le_one hdR).mpr hsq
  have hi2 : Real.sqrt (d : ℝ) / (d : ℝ) ^ 2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos hdR)).mpr (hsq.trans (by nlinarith))
  calc
    _ ≤ Real.sqrt (d : ℝ) *
        (8 / ((a * d) * (b * d)) + 4 / (b * d) + 2 / (a * d)) :=
      mul_le_mul_of_nonneg_left
        (incidenceShearedNonzeroDecay_bounds (a * d) (b * d) τ
          (mul_pos ha hdR) (mul_pos hb hdR)).2 (Real.sqrt_nonneg _)
    _ = (8 / (a * b)) * (Real.sqrt (d : ℝ) / (d : ℝ) ^ 2) +
        (4 / b) * (Real.sqrt (d : ℝ) / d) +
        (2 / a) * (Real.sqrt (d : ℝ) / d) := by ring
    _ ≤ (8 / (a * b)) * 1 + (4 / b) * 1 + (2 / a) * 1 := by gcongr
    _ = _ := by ring

/-- The full gcd-weighted lattice bound used by squarefree mode completion. -/
theorem incidenceGcdDecay_bounds (q : ℕ) (hq : 0 < q) (a b τ : ℝ)
    (ha : 0 < a) (hb : 0 < b) :
    Summable (incidenceGcdDecay q a b τ) ∧
      (∑' z : ℤ × ℤ, incidenceGcdDecay q a b τ z) ≤
        (q.divisors.card : ℝ) * (8 / (a * b) + 4 / b + 2 / a) := by
  let G (z : ℤ × ℤ) : ℝ :=
    ∑ d ∈ q.divisors, Real.sqrt (d : ℝ) * incidenceDivisibleDecay d a b τ z
  have hsumG : Summable G :=
    summable_sum (fun d _ => (incidenceDivisibleDecay_summable d a b τ ha hb).mul_left _)
  have hnonneg (z : ℤ × ℤ) : 0 ≤ incidenceGcdDecay q a b τ z :=
    mul_nonneg (incidenceShearedNonzeroDecay_nonneg _ _ _ _) (Real.sqrt_nonneg _)
  have hpoint (z : ℤ × ℤ) : incidenceGcdDecay q a b τ z ≤ G z := by
    have h := mul_le_mul_of_nonneg_left
      (incidence_sqrt_gcd_le_divisor_sum q hq z.1 z.2)
      (incidenceShearedNonzeroDecay_nonneg a b τ z)
    calc
      _ ≤ incidenceShearedNonzeroDecay a b τ z *
          ∑ d ∈ q.divisors, if (d : ℤ) ∣ z.1 ∧ (d : ℤ) ∣ z.2 then Real.sqrt (d : ℝ) else 0 := h
      _ = G z := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        unfold incidenceDivisibleDecay
        split_ifs <;> ring
  have hs := Summable.of_nonneg_of_le hnonneg hpoint hsumG
  refine ⟨hs, ?_⟩
  calc
    _ ≤ ∑' z : ℤ × ℤ, G z := hs.tsum_le_tsum hpoint hsumG
    _ = ∑ d ∈ q.divisors, Real.sqrt (d : ℝ) *
        ∑' z : ℤ × ℤ, incidenceDivisibleDecay d a b τ z := by
      rw [Summable.tsum_finsetSum (fun d _ =>
        (incidenceDivisibleDecay_summable d a b τ ha hb).mul_left _)]
      simp only [tsum_mul_left]
    _ ≤ ∑ _d ∈ q.divisors, (8 / (a * b) + 4 / b + 2 / a) := by
      apply Finset.sum_le_sum
      intro d hd
      exact incidenceDivisibleDecay_weighted_bound d (Nat.pos_of_mem_divisors hd) a b τ ha hb
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

#print axioms incidenceDivisibleDecay_tsum
#print axioms incidence_sqrt_gcd_le_divisor_sum
#print axioms incidenceDivisibleDecay_weighted_bound
#print axioms incidenceGcdDecay_bounds

end PrimeGap182Audit

end

-- IncidencePoisson.lean

/-!
# Modulated Poisson summation for actual Schwartz functions

All phases are actual real additive characters. Modulation is constructed
as a Schwartz-space map using the proved temperate growth of exp(i x).
The summability and Fourier-translation identities are derived, not assumed.
-/

noncomputable section

namespace PrimeGap182Audit

open MeasureTheory Filter Asymptotics
open scoped BigOperators FourierTransform SchwartzMap

def incidenceRealChar (t : ℝ) : ℂ := (Real.fourierChar t : ℂ)

@[simp] theorem incidenceRealChar_zero : incidenceRealChar 0 = 1 := by
  simp [incidenceRealChar]

@[simp] theorem incidenceRealChar_norm (t : ℝ) : ‖incidenceRealChar t‖ = 1 :=
  Circle.norm_coe _

theorem incidenceRealChar_add (s t : ℝ) :
    incidenceRealChar (s + t) = incidenceRealChar s * incidenceRealChar t := by
  simp [incidenceRealChar, AddChar.map_add_eq_mul]

theorem incidenceRealChar_fourier (n : ℤ) (x : ℝ) :
    fourier n (x : UnitAddCircle) = incidenceRealChar ((n : ℝ) * x) := by
  rw [fourier_coe_apply]
  simp only [incidenceRealChar, Real.fourierChar_apply, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_intCast, Complex.ofReal_one, div_one]
  congr 1
  ring

theorem incidenceRealChar_temperate (θ : ℝ) :
    (fun x : ℝ => incidenceRealChar (-θ * x)).HasTemperateGrowth := by
  change ((fun t : ℝ => Complex.exp (t * Complex.I)) ∘
    (fun x : ℝ => 2 * Real.pi * (-θ * x))).HasTemperateGrowth
  exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)

def incidenceModulatedSchwartz (θ : ℝ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => incidenceRealChar (-θ * x)) f

theorem incidenceModulatedSchwartz_apply (θ : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    incidenceModulatedSchwartz θ f x = incidenceRealChar (-θ * x) * f x := by
  simpa only [incidenceModulatedSchwartz, smul_eq_mul] using
    SchwartzMap.smulLeftCLM_apply_apply (incidenceRealChar_temperate θ) f x

theorem incidenceFourier_modulation (θ : ℝ) (f : 𝓢(ℝ, ℂ)) (y : ℝ) :
    𝓕 (incidenceModulatedSchwartz θ f) y = 𝓕 f (y + θ) := by
  change 𝓕 (fun x => incidenceModulatedSchwartz θ f x) y = 𝓕 (fun x => f x) (y + θ)
  rw [Real.fourier_real_eq, Real.fourier_real_eq]
  congr 1 with x
  simp only [Circle.smul_def, smul_eq_mul, incidenceModulatedSchwartz_apply]
  change incidenceRealChar (-(x * y)) * (incidenceRealChar (-θ * x) * f x) =
    incidenceRealChar (-(x * (y + θ))) * f x
  rw [← mul_assoc, ← incidenceRealChar_add]
  congr 2
  ring

/-- Absolute summability of every real translate of a Schwartz function on the integers. -/
theorem incidenceSchwartz_sample_norm_summable (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Summable (fun n : ℤ => ‖f (x + (n : ℝ))‖) := by
  let g : 𝓢(ℝ, ℂ) := f.compSubConstCLM ℂ (-x)
  have hs : Summable (fun n : ℤ => g (n : ℝ)) := by
    apply summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    simpa only [Function.comp_def, Real.norm_eq_abs] using
      (g.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite
  simpa only [g, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, add_comm] using hs.norm

theorem incidencePoisson_modulated_norm_summable (f : 𝓢(ℝ, ℂ)) (θ x : ℝ) :
    Summable (fun n : ℤ => ‖𝓕 f ((n : ℝ) + θ) * incidenceRealChar ((n : ℝ) * x)‖) := by
  simp only [norm_mul, incidenceRealChar_norm, mul_one]
  simpa only [add_comm] using incidenceSchwartz_sample_norm_summable (𝓕 f) θ

/-- The full modulated, translated Poisson identity, with its absolute
convergence proved from the actual Schwartz functions. -/
theorem incidencePoisson_modulated (f : 𝓢(ℝ, ℂ)) (θ x : ℝ) :
    HasSum (fun n : ℤ => 𝓕 f ((n : ℝ) + θ) * incidenceRealChar ((n : ℝ) * x))
      (∑' k : ℤ, incidenceRealChar (-θ * (x + (k : ℝ))) * f (x + (k : ℝ))) := by
  let g := incidenceModulatedSchwartz θ f
  have hp := SchwartzMap.tsum_eq_tsum_fourier g x
  change (∑' k : ℤ, g (x + (k : ℝ))) =
    ∑' n : ℤ, 𝓕 g (n : ℝ) * fourier n (x : UnitAddCircle) at hp
  simp only [g, incidenceModulatedSchwartz_apply, incidenceFourier_modulation,
    incidenceRealChar_fourier] at hp
  exact (incidencePoisson_modulated_norm_summable f θ x).of_norm.hasSum_iff.mpr hp.symm

/-- A translated sample with a modulation in the integer variable. -/
theorem incidencePoisson_translated (f : 𝓢(ℝ, ℂ)) (θ x : ℝ) :
    HasSum (fun n : ℤ => 𝓕 f ((n : ℝ) + θ) * incidenceRealChar (((n : ℝ) + θ) * x))
      (∑' k : ℤ, f (x + (k : ℝ)) * incidenceRealChar (-θ * (k : ℝ))) := by
  have hp := (incidencePoisson_modulated f θ x).mul_left (incidenceRealChar (θ * x))
  have ht (n : ℤ) :
      incidenceRealChar (θ * x) *
        (𝓕 f ((n : ℝ) + θ) * incidenceRealChar ((n : ℝ) * x)) =
        𝓕 f ((n : ℝ) + θ) * incidenceRealChar (((n : ℝ) + θ) * x) := by
    calc
      _ = 𝓕 f ((n : ℝ) + θ) *
          (incidenceRealChar (θ * x) * incidenceRealChar ((n : ℝ) * x)) := by ring
      _ = _ := by rw [← incidenceRealChar_add]; congr 2; ring
  have hv : incidenceRealChar (θ * x) *
      (∑' k : ℤ, incidenceRealChar (-θ * (x + (k : ℝ))) * f (x + (k : ℝ))) =
      ∑' k : ℤ, f (x + (k : ℝ)) * incidenceRealChar (-θ * (k : ℝ)) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [← mul_assoc, ← incidenceRealChar_add]
    rw [show θ * x + -θ * (x + (k : ℝ)) = -θ * (k : ℝ) by ring]
    ring
  rw [hv] at hp
  exact hp.congr_fun (fun n => (ht n).symm)

#print axioms incidencePoisson_translated

#print axioms incidenceFourier_modulation
#print axioms incidenceSchwartz_sample_norm_summable
#print axioms incidencePoisson_modulated

end PrimeGap182Audit

end

-- IncidenceSchwartzSummability.lean

/-!
# Absolute summability for sheared products of actual Schwartz functions

This module supplies both exchanges of sums needed by iterated Poisson
summation. The estimates are derived from actual Schwartz seminorm bounds.
-/

noncomputable section

namespace PrimeGap182Audit

open scoped BigOperators SchwartzMap FourierTransform

def incidenceShearedDecay (a b τ α β : ℝ) (z : ℤ × ℤ) : ℝ :=
  incidenceDecay a ((z.1 : ℝ) + α + τ * ((z.2 : ℝ) + β)) *
    incidenceDecay b ((z.2 : ℝ) + β)

theorem incidenceShearedDecay_summable (a b τ α β : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Summable (incidenceShearedDecay a b τ α β) := by
  let F (z : ℤ × ℤ) := incidenceShearedDecay a b τ α β (z.2, z.1)
  have hrows (ν : ℤ) : Summable (fun h : ℤ => F (ν, h)) := by
    have hs := (incidenceDecay_shift_bounds a (α + τ * ((ν : ℝ) + β)) ha).1
    simpa only [F, incidenceShearedDecay, add_assoc] using
      hs.mul_right (incidenceDecay b ((ν : ℝ) + β))
  have hpoint (ν : ℤ) : (∑' h : ℤ, F (ν, h)) ≤
      (2 + 4 / a) * incidenceDecay b ((ν : ℝ) + β) := by
    have hs := (incidenceDecay_shift_bounds a (α + τ * ((ν : ℝ) + β)) ha).2
    simpa only [F, incidenceShearedDecay, add_assoc, tsum_mul_right] using
      mul_le_mul_of_nonneg_right hs (incidenceDecay_nonneg _ _)
  have hsumrows : Summable (fun ν : ℤ => ∑' h : ℤ, F (ν, h)) :=
    Summable.of_nonneg_of_le
      (fun ν => tsum_nonneg (fun h => mul_nonneg (incidenceDecay_nonneg _ _)
        (incidenceDecay_nonneg _ _)))
      hpoint ((incidenceDecay_shift_bounds b β hb).1.mul_left (2 + 4 / a))
  have hF : Summable F := (summable_prod_of_nonneg
    (fun z => mul_nonneg (incidenceDecay_nonneg _ _) (incidenceDecay_nonneg _ _))).mpr
      ⟨hrows, hsumrows⟩
  exact (Equiv.prodComm ℤ ℤ).summable_iff.mp hF

/-- A genuine Schwartz function admits a reciprocal-square envelope. -/
theorem incidenceSchwartz_decay_bound (f : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖f x‖ ≤ C * incidenceDecay 1 x := by
  obtain ⟨C₀, hC₀, h₀⟩ := f.decay 0 0
  obtain ⟨C₂, hC₂, h₂⟩ := f.decay 2 0
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h₀
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h₂
  refine ⟨2 * (C₀ + C₂), by positivity, ?_⟩
  intro x
  have hquad : (1 + |x|) ^ 2 ≤ 2 * (1 + |x| ^ 2) := by nlinarith [sq_nonneg (|x| - 1)]
  have hw : (1 + |x|) ^ 2 * ‖f x‖ ≤ 2 * (C₀ + C₂) := by
    calc
      _ ≤ (2 * (1 + |x| ^ 2)) * ‖f x‖ :=
        mul_le_mul_of_nonneg_right hquad (norm_nonneg _)
      _ ≤ 2 * (C₀ + C₂) := by nlinarith [h₀ x, h₂ x]
  calc
    _ ≤ 2 * (C₀ + C₂) / (1 + |x|) ^ 2 :=
      (le_div_iff₀ (by positivity : 0 < (1 + |x|) ^ 2)).mpr (by simpa only [mul_comm] using hw)
    _ = _ := by simp only [incidenceDecay, one_mul, div_eq_mul_inv, inv_pow]

/-- Both the physical and Fourier sides of the sheared Poisson identity
are absolutely summable; translations and shear may be arbitrary reals. -/
theorem incidenceSchwartz_shearedProduct_norm_summable (f g : 𝓢(ℝ, ℂ)) (τ α β : ℝ) :
    Summable (fun z : ℤ × ℤ =>
      ‖f ((z.1 : ℝ) + α + τ * ((z.2 : ℝ) + β)) * g ((z.2 : ℝ) + β)‖) := by
  obtain ⟨C, hC, hf⟩ := incidenceSchwartz_decay_bound f
  obtain ⟨D, hD, hg⟩ := incidenceSchwartz_decay_bound g
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    ((incidenceShearedDecay_summable 1 1 τ α β zero_lt_one zero_lt_one).mul_left (C * D))
  intro z
  rw [norm_mul]
  calc
    _ ≤ (C * incidenceDecay 1 ((z.1 : ℝ) + α + τ * ((z.2 : ℝ) + β))) *
        (D * incidenceDecay 1 ((z.2 : ℝ) + β)) :=
      mul_le_mul (hf _) (hg _) (norm_nonneg _)
        (mul_nonneg hC.le (incidenceDecay_nonneg _ _))
    _ = _ := by
      unfold incidenceShearedDecay
      ring

/-- Modulating a sheared product by arbitrary real characters preserves
the absolute summability just proved. -/
theorem incidenceSchwartz_shearedProduct_phase_summable (f g : 𝓢(ℝ, ℂ))
    (τ α β : ℝ) (phase : ℤ × ℤ → ℝ) :
    Summable (fun z : ℤ × ℤ =>
      f ((z.1 : ℝ) + α + τ * ((z.2 : ℝ) + β)) * g ((z.2 : ℝ) + β) *
        incidenceRealChar (phase z)) := by
  apply Summable.of_norm
  simpa only [norm_mul, incidenceRealChar_norm, mul_one] using
    incidenceSchwartz_shearedProduct_norm_summable f g τ α β

#print axioms incidenceShearedDecay_summable
#print axioms incidenceSchwartz_decay_bound
#print axioms incidenceSchwartz_shearedProduct_norm_summable
#print axioms incidenceSchwartz_shearedProduct_phase_summable

end PrimeGap182Audit

end

-- IncidenceShearedPoisson.lean

/-!
# Actual two-dimensional Poisson summation under an arbitrary real shear

Both exchanges of sums are justified by Schwartz decay. The shear is a real
number, and no rationality or relation to the lattice is assumed.
-/

noncomputable section

namespace PrimeGap182Audit

open scoped BigOperators SchwartzMap FourierTransform

def incidenceShearedPhysical (u v : 𝓢(ℝ, ℂ)) (τ α β : ℝ) (z : ℤ × ℤ) : ℂ :=
  u (z.1 : ℝ) * v ((z.2 : ℝ) - τ * (z.1 : ℝ)) *
    incidenceRealChar (-α * (z.1 : ℝ) - β * (z.2 : ℝ))

def incidenceShearedFourier (u v : 𝓢(ℝ, ℂ)) (τ α β : ℝ) (z : ℤ × ℤ) : ℂ :=
  𝓕 u ((z.1 : ℝ) + α + τ * ((z.2 : ℝ) + β)) * 𝓕 v ((z.2 : ℝ) + β)

theorem incidenceShearedPhysical_summable (u v : 𝓢(ℝ, ℂ)) (τ α β : ℝ) :
    Summable (incidenceShearedPhysical u v τ α β) := by
  have hs := incidenceSchwartz_shearedProduct_phase_summable v u (-τ) 0 0
    (fun z => -α * (z.2 : ℝ) - β * (z.1 : ℝ))
  have hswap : Summable (fun z : ℤ × ℤ =>
      incidenceShearedPhysical u v τ α β (z.2, z.1)) := by
    apply hs.congr
    intro z
    simp only [add_zero, neg_mul, ← sub_eq_add_neg, incidenceShearedPhysical]
    ring
  exact (Equiv.prodComm ℤ ℤ).summable_iff.mp hswap

theorem incidenceShearedFourier_summable (u v : 𝓢(ℝ, ℂ)) (τ α β : ℝ) :
    Summable (incidenceShearedFourier u v τ α β) :=
  (incidenceSchwartz_shearedProduct_norm_summable (𝓕 u) (𝓕 v) τ α β).of_norm

private theorem incidencePoisson_vertical (v : 𝓢(ℝ, ℂ)) (τ β : ℝ) (e : ℤ) :
    (∑' γ : ℤ, v ((γ : ℝ) - τ * (e : ℝ)) * incidenceRealChar (-β * (γ : ℝ))) =
      ∑' ν : ℤ, 𝓕 v ((ν : ℝ) + β) *
        incidenceRealChar (-(τ * ((ν : ℝ) + β)) * (e : ℝ)) := by
  have hp := (incidencePoisson_translated v β (-τ * (e : ℝ))).tsum_eq.symm
  convert hp using 1 <;> apply tsum_congr <;> intro k
  · congr 2
    ring
  · congr 2
    ring

private theorem incidencePoisson_horizontal (u : 𝓢(ℝ, ℂ)) (θ : ℝ) :
    (∑' e : ℤ, u (e : ℝ) * incidenceRealChar (-θ * (e : ℝ))) =
      ∑' h : ℤ, 𝓕 u ((h : ℝ) + θ) := by
  have hp := (incidencePoisson_modulated u θ 0).tsum_eq.symm
  simpa only [add_zero, zero_add, mul_zero, incidenceRealChar_zero, mul_one,
    one_mul, mul_comm] using hp

set_option maxHeartbeats 800000 in
/-- The full lattice identity, including all zero and partially zero modes. -/
theorem incidencePoisson_sheared (u v : 𝓢(ℝ, ℂ)) (τ α β : ℝ) :
    (∑' z : ℤ × ℤ, incidenceShearedPhysical u v τ α β z) =
      ∑' z : ℤ × ℤ, incidenceShearedFourier u v τ α β z := by
  let mid (z : ℤ × ℤ) : ℂ := u (z.1 : ℝ) * 𝓕 v ((z.2 : ℝ) + β) *
    incidenceRealChar (-(α + τ * ((z.2 : ℝ) + β)) * (z.1 : ℝ))
  have hmid : Summable mid := by
    simpa only [mid, add_zero, zero_mul] using
      incidenceSchwartz_shearedProduct_phase_summable u (𝓕 v) 0 0 β
        (fun z => -(α + τ * ((z.2 : ℝ) + β)) * (z.1 : ℝ))
  have hvertical (e : ℤ) :
      (∑' γ : ℤ, incidenceShearedPhysical u v τ α β (e, γ)) =
        ∑' ν : ℤ, mid (e, ν) := by
    calc
      _ = (u (e : ℝ) * incidenceRealChar (-α * (e : ℝ))) *
          ∑' γ : ℤ, v ((γ : ℝ) - τ * (e : ℝ)) * incidenceRealChar (-β * (γ : ℝ)) := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro γ
        unfold incidenceShearedPhysical
        rw [show -α * (e : ℝ) - β * (γ : ℝ) =
          -α * (e : ℝ) + -β * (γ : ℝ) by ring, incidenceRealChar_add]
        ring
      _ = (u (e : ℝ) * incidenceRealChar (-α * (e : ℝ))) *
          ∑' ν : ℤ, 𝓕 v ((ν : ℝ) + β) *
            incidenceRealChar (-(τ * ((ν : ℝ) + β)) * (e : ℝ)) := by
        rw [incidencePoisson_vertical]
      _ = _ := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro ν
        dsimp [mid]
        calc
          _ = u (e : ℝ) * 𝓕 v ((ν : ℝ) + β) *
              (incidenceRealChar (-α * (e : ℝ)) *
                incidenceRealChar (-(τ * ((ν : ℝ) + β)) * (e : ℝ))) := by ring
          _ = _ := by rw [← incidenceRealChar_add]; congr 2; ring
  have hhorizontal (ν : ℤ) :
      (∑' e : ℤ, mid (e, ν)) =
        ∑' h : ℤ, incidenceShearedFourier u v τ α β (h, ν) := by
    calc
      _ = (∑' e : ℤ, u (e : ℝ) *
          incidenceRealChar (-(α + τ * ((ν : ℝ) + β)) * (e : ℝ))) *
            𝓕 v ((ν : ℝ) + β) := by
        rw [← tsum_mul_right]
        apply tsum_congr
        intro e
        dsimp [mid]
        ring
      _ = (∑' h : ℤ, 𝓕 u ((h : ℝ) + (α + τ * ((ν : ℝ) + β)))) *
          𝓕 v ((ν : ℝ) + β) := by rw [incidencePoisson_horizontal]
      _ = _ := by
        rw [← tsum_mul_right]
        apply tsum_congr
        intro h
        simp only [incidenceShearedFourier, add_assoc]
  calc
    _ = ∑' e : ℤ, ∑' γ : ℤ, incidenceShearedPhysical u v τ α β (e, γ) :=
      (incidenceShearedPhysical_summable u v τ α β).tsum_prod
    _ = ∑' e : ℤ, ∑' ν : ℤ, mid (e, ν) := tsum_congr hvertical
    _ = ∑' ν : ℤ, ∑' e : ℤ, mid (e, ν) := hmid.tsum_comm.symm
    _ = ∑' ν : ℤ, ∑' h : ℤ, incidenceShearedFourier u v τ α β (h, ν) :=
      tsum_congr hhorizontal
    _ = _ := (incidenceShearedFourier_summable u v τ α β).prod_symm.tsum_prod.symm.trans
      ((Equiv.prodComm ℤ ℤ).tsum_eq _)

#print axioms incidenceShearedPhysical_summable
#print axioms incidenceShearedFourier_summable
#print axioms incidencePoisson_sheared

end PrimeGap182Audit

end

-- IncidencePeriodicPoisson.lean

/-!
# Poisson completion against an actual periodic response

This is an identity for the integer-lattice sum of a smooth profile times an
arbitrary function on the residue pairs. It does not postulate a completed
window, a matrix estimate, or cancellation of any zero residue.
-/

noncomputable section

namespace PrimeGap182Audit

open scoped BigOperators SchwartzMap FourierTransform

variable {q : ℕ} [NeZero q]

def incidenceIntegerResidue (q : ℕ) (z : ℤ × ℤ) : ZMod q × ZMod q :=
  ((z.1 : ZMod q), (z.2 : ZMod q))

@[simp] theorem incidenceJointChar_norm (ξ z : ZMod q × ZMod q) :
    ‖incidenceJointChar ξ z‖ = 1 := by
  simp only [incidenceJointChar, ZMod.stdAddChar_apply, Circle.norm_coe]

/-- Absolute summability survives multiplication by any finite periodic response. -/
theorem incidencePeriodicMul_norm_summable (w : ℤ × ℤ → ℂ)
    (hw : Summable (fun z => ‖w z‖)) (f : ZMod q × ZMod q → ℂ) :
    Summable (fun z => ‖w z * f (incidenceIntegerResidue q z)‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun z => ?_) (hw.mul_right (∑ r, ‖f r‖))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun r _ => norm_nonneg (f r)) (Finset.mem_univ _))
    (norm_nonneg _)

/-- Fourier inversion with the signs arranged for the Gram modes. -/
theorem incidenceJoint_reverse_inversion (f : ZMod q × ZMod q → ℂ)
    (z : ZMod q × ZMod q) :
    ((q : ℂ) ^ 2)⁻¹ * ∑ ξ,
      (∑ r, incidenceJointChar ξ r * f r) * incidenceJointChar ξ (-z) = f z := by
  have hsum : (∑ ξ, (∑ r, incidenceJointChar ξ r * f r) * incidenceJointChar ξ (-z)) =
      (q : ℂ) ^ 2 * f z := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ r, f r * ∑ ξ, incidenceJointChar ξ (r - z) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ξ _
        rw [← incidenceJointChar_sub]
        ring
      _ = _ := by simp only [incidenceJointChar_sum, sub_eq_zero]; simp [mul_comm]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (NeZero.ne _)), one_mul]

set_option maxHeartbeats 600000 in
/-- Exact finite Fourier completion of an absolutely summable lattice weight. -/
theorem incidencePeriodic_completion (w : ℤ × ℤ → ℂ)
    (hw : Summable (fun z => ‖w z‖)) (f : ZMod q × ZMod q → ℂ) :
    (∑' z : ℤ × ℤ, w z * f (incidenceIntegerResidue q z)) =
      ((q : ℂ) ^ 2)⁻¹ * ∑ ξ,
        (∑ r, incidenceJointChar ξ r * f r) *
          ∑' z : ℤ × ℤ, w z * incidenceJointChar ξ (-incidenceIntegerResidue q z) := by
  have hs (ξ : ZMod q × ZMod q) :
      Summable (fun z : ℤ × ℤ => w z * incidenceJointChar ξ (-incidenceIntegerResidue q z)) := by
    apply Summable.of_norm
    simpa only [norm_mul, incidenceJointChar_norm, mul_one] using hw
  calc
    _ = ∑' z : ℤ × ℤ, w z * (((q : ℂ) ^ 2)⁻¹ *
        ∑ ξ, (∑ r, incidenceJointChar ξ r * f r) *
          incidenceJointChar ξ (-incidenceIntegerResidue q z)) := by
      simp only [incidenceJoint_reverse_inversion]
    _ = ((q : ℂ) ^ 2)⁻¹ * ∑' z : ℤ × ℤ,
        ∑ ξ, (∑ r, incidenceJointChar ξ r * f r) *
          (w z * incidenceJointChar ξ (-incidenceIntegerResidue q z)) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro z
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ξ _
      ring
    _ = _ := by
      rw [Summable.tsum_finsetSum (fun ξ _ => (hs ξ).mul_left _)]
      simp only [tsum_mul_left]

/-- The finite additive character is the actual real character on integer lifts. -/
theorem incidenceJointChar_integer (ξ : ZMod q × ZMod q) (z : ℤ × ℤ) :
    incidenceJointChar ξ (-incidenceIntegerResidue q z) =
      incidenceRealChar (-((ξ.1.val : ℝ) / q) * (z.1 : ℝ) -
        ((ξ.2.val : ℝ) / q) * (z.2 : ℝ)) := by
  have hz : ξ.1 * -(z.1 : ZMod q) + ξ.2 * -(z.2 : ZMod q) =
      ((-((ξ.1.val : ℤ) * z.1 + (ξ.2.val : ℤ) * z.2) : ℤ) : ZMod q) := by
    simp only [Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_zmod_val]
    ring
  change ZMod.stdAddChar (ξ.1 * -(z.1 : ZMod q) + ξ.2 * -(z.2 : ZMod q)) = _
  rw [hz, ZMod.stdAddChar_coe]
  simp only [incidenceRealChar, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 600000 in
/-- Poisson completion of an actual sheared Schwartz window against any periodic response. -/
theorem incidencePeriodic_poisson (u v : 𝓢(ℝ, ℂ)) (τ : ℝ)
    (f : ZMod q × ZMod q → ℂ) :
    (∑' z : ℤ × ℤ, u (z.1 : ℝ) * v ((z.2 : ℝ) - τ * (z.1 : ℝ)) *
      f (incidenceIntegerResidue q z)) =
      ((q : ℂ) ^ 2)⁻¹ * ∑ ξ : ZMod q × ZMod q,
        (∑ r, incidenceJointChar ξ r * f r) *
          ∑' z : ℤ × ℤ, incidenceShearedFourier u v τ
            ((ξ.1.val : ℝ) / q) ((ξ.2.val : ℝ) / q) z := by
  have hw : Summable (fun z : ℤ × ℤ =>
      ‖u (z.1 : ℝ) * v ((z.2 : ℝ) - τ * (z.1 : ℝ))‖) := by
    have hs := (incidenceShearedPhysical_summable u v τ 0 0).norm
    simpa only [incidenceShearedPhysical, neg_zero, zero_mul, sub_zero,
      incidenceRealChar_zero, mul_one] using hs
  rw [incidencePeriodic_completion _ hw f]
  congr 1
  apply Finset.sum_congr rfl
  intro ξ _
  congr 1
  simpa only [incidenceShearedPhysical, incidenceJointChar_integer] using
    incidencePoisson_sheared u v τ ((ξ.1.val : ℝ) / q) ((ξ.2.val : ℝ) / q)

#print axioms incidencePeriodicMul_norm_summable
#print axioms incidenceJoint_reverse_inversion
#print axioms incidencePeriodic_completion
#print axioms incidenceJointChar_integer
#print axioms incidencePeriodic_poisson

end PrimeGap182Audit

end

-- IncidencePeriodization.lean

/-!
# Actual periodization of integer-lattice weights

The complete residue weight is a convergent sum over every integer lift.
Its mass is exactly the unrestricted lattice mass. The incidence kernel's
unit mask stays in the matrix, not in this weight.
-/

noncomputable section

namespace PrimeGap182Audit

open Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

variable {q : ℕ} [NeZero q]

def incidencePeriodize {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (w : ℤ × ℤ → M) (r : ZMod q × ZMod q) : M :=
  ∑' z : (incidenceIntegerResidue q ⁻¹' {r}), w z.val

theorem incidencePeriodize_complex_sum (w : ℤ × ℤ → ℂ)
    (hw : Summable (fun z => ‖w z‖)) (f : ZMod q × ZMod q → ℂ) :
    (∑ r, incidencePeriodize w r * f r) =
      ∑' z : ℤ × ℤ, w z * f (incidenceIntegerResidue q z) := by
  have hs := (incidencePeriodicMul_norm_summable w hw f).of_norm
  have h := (hs.hasSum.tsum_fiberwise (incidenceIntegerResidue q)).tsum_eq
  calc
    _ = ∑ r : ZMod q × ZMod q,
        ∑' z : (incidenceIntegerResidue q ⁻¹' {r}),
          w z.val * f (incidenceIntegerResidue q z.val) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [incidencePeriodize, ← tsum_mul_right]
      apply tsum_congr
      intro z
      have hz := z.property
      change incidenceIntegerResidue q z.val = r at hz
      rw [hz]
    _ = _ := by simpa only [tsum_fintype] using h

omit [NeZero q] in
theorem incidencePeriodize_ofReal (w : ℤ × ℤ → ℝ) (r : ZMod q × ZMod q) :
    incidencePeriodize (fun z => (w z : ℂ)) r = (incidencePeriodize w r : ℝ) := by
  simp only [incidencePeriodize, Complex.ofReal_tsum]

theorem incidencePeriodize_real_sum (w : ℤ × ℤ → ℝ) (hw : Summable w)
    (f : ZMod q × ZMod q → ℝ) :
    (∑ r, incidencePeriodize w r * f r) =
      ∑' z : ℤ × ℤ, w z * f (incidenceIntegerResidue q z) := by
  have hwc : Summable (fun z => ‖(w z : ℂ)‖) := by
    simpa only [Complex.norm_real] using hw.norm
  have h := incidencePeriodize_complex_sum (fun z => (w z : ℂ)) hwc
    (fun r => (f r : ℂ))
  apply Complex.ofReal_injective
  simpa only [incidencePeriodize_ofReal, Complex.ofReal_sum, Complex.ofReal_tsum,
    Complex.ofReal_mul] using h

/-- Exact unrestricted mass, with no unit-row restriction. -/
theorem incidencePeriodize_mass (w : ℤ × ℤ → ℝ) (hw : Summable w) :
    (∑ r : ZMod q × ZMod q, incidencePeriodize w r) = ∑' z, w z := by
  simpa only [mul_one] using incidencePeriodize_real_sum w hw (fun _ => 1)

omit [NeZero q] in
theorem incidencePeriodize_nonneg (w : ℤ × ℤ → ℝ) (hw : ∀ z, 0 ≤ w z)
    (r : ZMod q × ZMod q) : 0 ≤ incidencePeriodize w r :=
  tsum_nonneg (fun z => hw z.val)

/-- The joint DFT of the periodization is the actual modulated lattice sum. -/
theorem incidencePeriodize_dft (w : ℤ × ℤ → ℂ)
    (hw : Summable (fun z => ‖w z‖)) (ξ : ZMod q × ZMod q) :
    incidenceJointDFT (incidencePeriodize w) ξ =
      ∑' z : ℤ × ℤ, w z * incidenceJointChar ξ (-incidenceIntegerResidue q z) := by
  exact incidencePeriodize_complex_sum w hw (fun r => incidenceJointChar ξ (-r))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem incidencePeriodize_energy (R : Matrix (ZMod q × ZMod q) ι ℂ)
    (w : ℤ × ℤ → ℝ) (hw : Summable w) (c : ι → ℂ) :
    incidenceRowEnergy R (incidencePeriodize w) c =
      ∑' z : ℤ × ℤ, w z * ‖(R *ᵥ c) (incidenceIntegerResidue q z)‖ ^ 2 :=
  incidencePeriodize_real_sum w hw (fun r => ‖(R *ᵥ c) r‖ ^ 2)

/-- The squarefree incidence estimate for every actual nonnegative summable
integer-lattice weight, with its full lattice mass retained at coefficient one. -/
theorem incidenceLatticeEnergy_squarefree_le (hK4 : AllIncidenceRankFourBounds)
    (hq : Squarefree q) (A : ZMod q) (hA : IsUnit A)
    (w : ℤ × ℤ → ℝ) (hw : Summable w) (hw0 : ∀ z, 0 ≤ w z)
    (c : ZMod q → ℂ) :
    (∑' z : ℤ × ℤ, w z *
      ‖(incidenceMatrixMod A *ᵥ c) (incidenceIntegerResidue q z)‖ ^ 2) ≤
      ((∑' z, w z) + ((q : ℝ) ^ 2)⁻¹ *
        ∑ ξ ∈ Finset.univ.erase 0,
          ‖∑' z : ℤ × ℤ, (w z : ℂ) *
            incidenceJointChar ξ (-incidenceIntegerResidue q z)‖ *
            ((8 : ℝ) ^ q.primeFactors.card * (q : ℝ) * Real.sqrt (q : ℝ) *
              Real.sqrt (incidenceFrequencyGCD ξ : ℝ))) * incidenceVectorEnergy c := by
  have h := incidenceRowEnergy_squarefree_le hK4 hq A hA (incidencePeriodize w)
    (incidencePeriodize_nonneg w hw0) c
  rw [incidencePeriodize_energy _ w hw c, incidencePeriodize_mass w hw] at h
  have hwc : Summable (fun z => ‖(w z : ℂ)‖) := by
    simpa only [Complex.norm_real] using hw.norm
  have hd (ξ : ZMod q × ZMod q) :
      incidenceJointDFT (fun r => ((incidencePeriodize w r : ℝ) : ℂ)) ξ =
        ∑' z : ℤ × ℤ, (w z : ℂ) * incidenceJointChar ξ (-incidenceIntegerResidue q z) := by
    have heq : incidencePeriodize (fun z => (w z : ℂ)) =
        (fun r : ZMod q × ZMod q => ((incidencePeriodize w r : ℝ) : ℂ)) := by
      funext r
      exact incidencePeriodize_ofReal w r
    rw [← heq]
    exact incidencePeriodize_dft (fun z => (w z : ℂ)) hwc ξ
  simpa only [hd] using h

#print axioms incidencePeriodize_complex_sum
#print axioms incidencePeriodize_real_sum
#print axioms incidencePeriodize_mass
#print axioms incidencePeriodize_dft
#print axioms incidencePeriodize_energy
#print axioms incidenceLatticeEnergy_squarefree_le

end PrimeGap182Audit

end

-- IncidenceAliases.lean

/-!
# Integer lifts of the two-dimensional finite Fourier grid

The equivalence here is built from integer division with remainder. It
identifies each residue and its aliases with exactly one integer pair;
the frequency gcd is preserved under this identification.
-/

noncomputable section

namespace PrimeGap182Audit

open scoped BigOperators

variable {q : ℕ} [NeZero q]

def incidenceIntegerQuotientEquiv (q : ℕ) [NeZero q] : ℤ ≃ ℤ × ZMod q :=
  (Int.divModEquiv q).trans (Equiv.prodCongr (Equiv.refl ℤ) (ZMod.finEquiv q).toEquiv)

theorem incidenceIntegerQuotientEquiv_symm (n : ℤ) (ξ : ZMod q) :
    (incidenceIntegerQuotientEquiv q).symm (n, ξ) = n * (q : ℤ) + (ξ.val : ℤ) := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q => rfl

def incidenceAliasEquiv (q : ℕ) [NeZero q] :
    (ℤ × ℤ) ≃ (ℤ × ℤ) × (ZMod q × ZMod q) :=
  (Equiv.prodCongr (incidenceIntegerQuotientEquiv q) (incidenceIntegerQuotientEquiv q)).trans
    (Equiv.prodProdProdComm ℤ (ZMod q) ℤ (ZMod q))

def incidenceAliasIndex (q : ℕ) (z : ℤ × ℤ) (ξ : ZMod q × ZMod q) : ℤ × ℤ :=
  (z.1 * (q : ℤ) + (ξ.1.val : ℤ), z.2 * (q : ℤ) + (ξ.2.val : ℤ))

theorem incidenceAliasEquiv_symm (z : ℤ × ℤ) (ξ : ZMod q × ZMod q) :
    (incidenceAliasEquiv q).symm (z, ξ) = incidenceAliasIndex q z ξ := by
  change ((incidenceIntegerQuotientEquiv q).symm (z.1, ξ.1),
    (incidenceIntegerQuotientEquiv q).symm (z.2, ξ.2)) = _
  rw [incidenceIntegerQuotientEquiv_symm, incidenceIntegerQuotientEquiv_symm]
  rfl

theorem incidenceAliasEquiv_symm_apply (p : (ℤ × ℤ) × (ZMod q × ZMod q)) :
    (incidenceAliasEquiv q).symm p = incidenceAliasIndex q p.1 p.2 :=
  incidenceAliasEquiv_symm p.1 p.2

theorem incidenceAliasIndex_residue (z : ℤ × ℤ) (ξ : ZMod q × ZMod q) :
    incidenceIntegerResidue q (incidenceAliasIndex q z ξ) = ξ := by
  ext <;> simp only [incidenceAliasIndex, incidenceIntegerResidue, Int.cast_add,
    Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, zero_add,
    ZMod.natCast_zmod_val]

theorem incidenceAliasIndex_first_div (z : ℤ × ℤ) (ξ : ZMod q × ZMod q) :
    ((incidenceAliasIndex q z ξ).1 : ℝ) / q = (z.1 : ℝ) + (ξ.1.val : ℝ) / q := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  simp only [incidenceAliasIndex, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    add_div, mul_div_cancel_right₀ _ hq]

theorem incidenceAliasIndex_second_div (z : ℤ × ℤ) (ξ : ZMod q × ZMod q) :
    ((incidenceAliasIndex q z ξ).2 : ℝ) / q = (z.2 : ℝ) + (ξ.2.val : ℝ) / q := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  simp only [incidenceAliasIndex, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    add_div, mul_div_cancel_right₀ _ hq]

private theorem incidence_gcd_residue_one (h : ℤ) :
    Nat.gcd q (h : ZMod q).val = Nat.gcd q h.natAbs := by
  have hg := Int.gcd_emod h (q : ℤ)
  rw [← ZMod.val_intCast] at hg
  simpa only [Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm] using hg

/-- The gcd in the finite-mode estimate is exactly the gcd of every integer lift. -/
theorem incidenceFrequencyGCD_integer (z : ℤ × ℤ) :
    incidenceFrequencyGCD (incidenceIntegerResidue q z) = Nat.gcd q (Int.gcd z.1 z.2) := by
  simp only [incidenceFrequencyGCD, incidenceIntegerResidue, Int.gcd_def]
  rw [← Nat.gcd_gcd_gcd_left, incidence_gcd_residue_one, incidence_gcd_residue_one,
    Nat.gcd_gcd_gcd_left]

theorem incidenceAliasIndex_gcd (z : ℤ × ℤ) (ξ : ZMod q × ZMod q) :
    Nat.gcd q (Int.gcd (incidenceAliasIndex q z ξ).1 (incidenceAliasIndex q z ξ).2) =
      incidenceFrequencyGCD ξ := by
  rw [← incidenceFrequencyGCD_integer, incidenceAliasIndex_residue]

theorem incidenceAliasIndex_ne_zero (z : ℤ × ℤ) (ξ : ZMod q × ZMod q) (hξ : ξ ≠ 0) :
    incidenceAliasIndex q z ξ ≠ 0 := by
  intro hz
  have h := incidenceAliasIndex_residue z ξ
  rw [hz] at h
  apply hξ
  exact h.symm.trans (by ext <;> simp [incidenceIntegerResidue])

set_option maxHeartbeats 600000 in
/-- Reindexing a summable integer-pair function by all residues and all aliases. -/
theorem incidenceAlias_tsum {M : Type*} [NormedAddCommGroup M] [CompleteSpace M]
    (F : ℤ × ℤ → M) (hF : Summable F) :
    (∑ ξ : ZMod q × ZMod q, ∑' z : ℤ × ℤ, F (incidenceAliasIndex q z ξ)) = ∑' z, F z := by
  have hp : Summable (fun p : (ℤ × ℤ) × (ZMod q × ZMod q) =>
      F (incidenceAliasIndex q p.1 p.2)) := by
    simpa only [Function.comp_def, incidenceAliasEquiv_symm_apply] using
      (incidenceAliasEquiv q).symm.summable_iff.mpr hF
  calc
    _ = ∑' z : ℤ × ℤ, ∑' ξ : ZMod q × ZMod q, F (incidenceAliasIndex q z ξ) := by
      simpa only [tsum_fintype] using
        hp.tsum_comm (f := fun z ξ => F (incidenceAliasIndex q z ξ))
    _ = ∑' p : (ℤ × ℤ) × (ZMod q × ZMod q), F (incidenceAliasIndex q p.1 p.2) :=
      hp.tsum_prod.symm
    _ = _ := by
      simpa only [incidenceAliasEquiv_symm_apply] using (incidenceAliasEquiv q).symm.tsum_eq F

#print axioms incidenceAliasEquiv_symm
#print axioms incidenceAliasIndex_residue
#print axioms incidenceFrequencyGCD_integer
#print axioms incidenceAliasIndex_gcd
#print axioms incidenceAliasIndex_ne_zero
#print axioms incidenceAlias_tsum

end PrimeGap182Audit

end

-- IncidenceAliasBound.lean

/-!
# The nonzero completed smooth-window bound

The Fourier envelopes are explicit pointwise hypotheses in this intermediate
lemma. No completed sum is assumed. Absolute convergence, the complete alias
reindexing, the omission of the integer zero pair, and the gcd sum are proved.
-/

noncomputable section

namespace PrimeGap182Audit

open scoped BigOperators FourierTransform SchwartzMap

variable {q : ℕ} [NeZero q]

theorem incidenceDecay_div (a x d : ℝ) (hd : 0 < d) :
    incidenceDecay a (x / d) = incidenceDecay (a / d) x := by
  simp only [incidenceDecay, abs_div, abs_of_pos hd]
  congr 3
  ring

theorem incidenceAlias_sheared_argument (τ : ℝ) (z : ℤ × ℤ)
    (ξ : ZMod q × ZMod q) :
    (((incidenceAliasIndex q z ξ).1 : ℝ) +
      τ * ((incidenceAliasIndex q z ξ).2 : ℝ)) / q =
      (z.1 : ℝ) + (ξ.1.val : ℝ) / q + τ * ((z.2 : ℝ) + (ξ.2.val : ℝ) / q) := by
  rw [add_div, mul_div_assoc, incidenceAliasIndex_first_div, incidenceAliasIndex_second_div]

theorem incidenceFourierGrid_gcd_bound (u v : 𝓢(ℝ, ℂ)) (τ C₁ C₂ E₁ E₂ : ℝ)
    (hC₁ : 0 ≤ C₁) (hu : ∀ t, ‖𝓕 u t‖ ≤ C₁ * incidenceDecay E₁ t)
    (hv : ∀ t, ‖𝓕 v t‖ ≤ C₂ * incidenceDecay E₂ t)
    (z : ℤ × ℤ) (hz : z ≠ 0) :
    ‖𝓕 u (((z.1 : ℝ) + τ * (z.2 : ℝ)) / q) * 𝓕 v ((z.2 : ℝ) / q)‖ *
        Real.sqrt (Nat.gcd q (Int.gcd z.1 z.2) : ℝ) ≤
      (C₁ * C₂) * incidenceGcdDecay q (E₁ / q) (E₂ / q) τ z := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  rw [norm_mul]
  calc
    _ ≤ ((C₁ * incidenceDecay E₁ (((z.1 : ℝ) + τ * (z.2 : ℝ)) / q)) *
        (C₂ * incidenceDecay E₂ ((z.2 : ℝ) / q))) *
          Real.sqrt (Nat.gcd q (Int.gcd z.1 z.2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact mul_le_mul (hu _) (hv _) (norm_nonneg _)
        (mul_nonneg hC₁ (incidenceDecay_nonneg _ _))
    _ = _ := by
      rw [incidenceDecay_div _ _ _ hq, incidenceDecay_div _ _ _ hq]
      simp only [incidenceGcdDecay, incidenceShearedNonzeroDecay, ite_eq_right hz]
      ring

set_option maxHeartbeats 800000 in
/-- The complete alias sum over every nonzero finite frequency. -/
theorem incidenceShearedAliases_gcd_bound (u v : 𝓢(ℝ, ℂ)) (τ C₁ C₂ E₁ E₂ : ℝ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂)
    (hu : ∀ t, ‖𝓕 u t‖ ≤ C₁ * incidenceDecay E₁ t)
    (hv : ∀ t, ‖𝓕 v t‖ ≤ C₂ * incidenceDecay E₂ t) :
    (∑ ξ ∈ (Finset.univ : Finset (ZMod q × ZMod q)).erase 0,
      ‖∑' z : ℤ × ℤ, incidenceShearedFourier u v τ
        ((ξ.1.val : ℝ) / q) ((ξ.2.val : ℝ) / q) z‖ *
        Real.sqrt (incidenceFrequencyGCD ξ : ℝ)) ≤
      (C₁ * C₂) * (q.divisors.card : ℝ) *
        (8 / ((E₁ / q) * (E₂ / q)) + 4 / (E₂ / q) + 2 / (E₁ / q)) := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  let G := incidenceGcdDecay q (E₁ / q) (E₂ / q) τ
  have hG := incidenceGcdDecay_bounds q (NeZero.pos q) (E₁ / q) (E₂ / q) τ
    (div_pos hE₁ hq) (div_pos hE₂ hq)
  have hG0 (z : ℤ × ℤ) : 0 ≤ G z :=
    mul_nonneg (incidenceShearedNonzeroDecay_nonneg _ _ _ _) (Real.sqrt_nonneg _)
  have hGa : Summable (fun p : (ℤ × ℤ) × (ZMod q × ZMod q) =>
      G (incidenceAliasIndex q p.1 p.2)) := by
    simpa only [Function.comp_def, incidenceAliasEquiv_symm_apply] using
      (incidenceAliasEquiv q).symm.summable_iff.mpr hG.1
  have hpoint (ξ : ZMod q × ZMod q) (hξ : ξ ≠ 0) (z : ℤ × ℤ) :
      ‖incidenceShearedFourier u v τ ((ξ.1.val : ℝ) / q) ((ξ.2.val : ℝ) / q) z‖ *
        Real.sqrt (incidenceFrequencyGCD ξ : ℝ) ≤ (C₁ * C₂) * G (incidenceAliasIndex q z ξ) := by
    have hb := incidenceFourierGrid_gcd_bound (q := q) u v τ C₁ C₂ E₁ E₂ hC₁ hu hv
      (incidenceAliasIndex q z ξ) (incidenceAliasIndex_ne_zero z ξ hξ)
    simpa only [incidenceAlias_sheared_argument, incidenceAliasIndex_second_div,
      incidenceAliasIndex_gcd, incidenceShearedFourier, G] using hb
  have hrow (ξ : ZMod q × ZMod q) (hξ : ξ ≠ 0) :
      ‖∑' z : ℤ × ℤ, incidenceShearedFourier u v τ
        ((ξ.1.val : ℝ) / q) ((ξ.2.val : ℝ) / q) z‖ *
        Real.sqrt (incidenceFrequencyGCD ξ : ℝ) ≤
      (C₁ * C₂) * ∑' z : ℤ × ℤ, G (incidenceAliasIndex q z ξ) := by
    have hf := (incidenceShearedFourier_summable u v τ
      ((ξ.1.val : ℝ) / q) ((ξ.2.val : ℝ) / q)).norm
    calc
      _ ≤ (∑' z : ℤ × ℤ, ‖incidenceShearedFourier u v τ
          ((ξ.1.val : ℝ) / q) ((ξ.2.val : ℝ) / q) z‖) *
            Real.sqrt (incidenceFrequencyGCD ξ : ℝ) :=
        mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hf) (Real.sqrt_nonneg _)
      _ = ∑' z : ℤ × ℤ, ‖incidenceShearedFourier u v τ
          ((ξ.1.val : ℝ) / q) ((ξ.2.val : ℝ) / q) z‖ *
            Real.sqrt (incidenceFrequencyGCD ξ : ℝ) := (tsum_mul_right).symm
      _ ≤ ∑' z : ℤ × ℤ, (C₁ * C₂) * G (incidenceAliasIndex q z ξ) :=
        (hf.mul_right _).tsum_le_tsum (hpoint ξ hξ)
          ((hGa.prod_symm.prod_factor ξ).mul_left _)
      _ = _ := tsum_mul_left
  calc
    _ ≤ ∑ ξ ∈ (Finset.univ : Finset (ZMod q × ZMod q)).erase 0,
        (C₁ * C₂) * ∑' z : ℤ × ℤ, G (incidenceAliasIndex q z ξ) := by
      apply Finset.sum_le_sum
      intro ξ hξ
      exact hrow ξ (Finset.mem_erase.mp hξ).1
    _ ≤ ∑ ξ : ZMod q × ZMod q, (C₁ * C₂) *
        ∑' z : ℤ × ℤ, G (incidenceAliasIndex q z ξ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      intro ξ _ _
      exact mul_nonneg (mul_nonneg hC₁ hC₂) (tsum_nonneg (fun z => hG0 _))
    _ = (C₁ * C₂) * ∑' z : ℤ × ℤ, G z := by
      rw [← Finset.mul_sum, incidenceAlias_tsum G hG.1]
    _ ≤ _ := by
      have hb := mul_le_mul_of_nonneg_left hG.2 (mul_nonneg hC₁ hC₂)
      simpa only [G, mul_assoc] using hb

#print axioms incidenceDecay_div
#print axioms incidenceAlias_sheared_argument
#print axioms incidenceFourierGrid_gcd_bound
#print axioms incidenceShearedAliases_gcd_bound

end PrimeGap182Audit

end

-- IncidenceSmoothWindow.lean

/-!
# A completed incidence bound for an actual sheared smooth weight

The intermediate Fourier-envelope assumptions refer to the transforms of
the specified Schwartz profiles. Every lattice sum and matrix in the
conclusion is actual, and the zero-mode coefficient is the unrestricted
lattice mass. The compact-profile specialization discharges the envelopes.
-/

noncomputable section

namespace PrimeGap182Audit

open Matrix
open scoped BigOperators FourierTransform SchwartzMap ComplexOrder Matrix.Norms.L2Operator

variable {q : ℕ} [NeZero q]

/-- A real lattice weight represented by a sheared product of Schwartz profiles is summable. -/
theorem incidenceSchwartzWeight_summable (u v : 𝓢(ℝ, ℂ)) (τ : ℝ)
    (w : ℤ × ℤ → ℝ)
    (hw : ∀ z, (w z : ℂ) = u (z.1 : ℝ) * v ((z.2 : ℝ) - τ * (z.1 : ℝ))) :
    Summable w := by
  apply Complex.summable_ofReal.mp
  have hs := incidenceShearedPhysical_summable u v τ 0 0
  apply hs.congr
  intro z
  simp only [incidenceShearedPhysical, neg_zero, zero_mul, sub_zero,
    incidenceRealChar_zero, mul_one]
  exact (hw z).symm

set_option maxHeartbeats 800000 in
/-- The actual incidence energy is controlled by its exact mass and the
proved gcd-weighted Fourier error. Only the local scalar rank-four bound
supplies finite-field cancellation. -/
theorem incidenceSchwartzWindow_energy_le (hK4 : AllIncidenceRankFourBounds)
    (hq : Squarefree q) (A : ZMod q) (hA : IsUnit A)
    (u v : 𝓢(ℝ, ℂ)) (τ C₁ C₂ E₁ E₂ : ℝ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂)
    (hu : ∀ t, ‖𝓕 u t‖ ≤ C₁ * incidenceDecay E₁ t)
    (hv : ∀ t, ‖𝓕 v t‖ ≤ C₂ * incidenceDecay E₂ t)
    (w : ℤ × ℤ → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (hw : ∀ z, (w z : ℂ) = u (z.1 : ℝ) * v ((z.2 : ℝ) - τ * (z.1 : ℝ)))
    (c : ZMod q → ℂ) :
    (∑' z : ℤ × ℤ, w z *
      ‖(incidenceMatrixMod A *ᵥ c) (incidenceIntegerResidue q z)‖ ^ 2) ≤
      ((∑' z, w z) + ((q : ℝ) ^ 2)⁻¹ *
        ((8 : ℝ) ^ q.primeFactors.card * (q : ℝ) * Real.sqrt (q : ℝ)) *
        (C₁ * C₂) * (q.divisors.card : ℝ) *
        (8 / ((E₁ / q) * (E₂ / q)) + 4 / (E₂ / q) + 2 / (E₁ / q))) *
          incidenceVectorEnergy c := by
  have hws := incidenceSchwartzWeight_summable u v τ w hw
  have hbase := incidenceLatticeEnergy_squarefree_le hK4 hq A hA w hws hw0 c
  have hd (ξ : ZMod q × ZMod q) :
      (∑' z : ℤ × ℤ, (w z : ℂ) * incidenceJointChar ξ (-incidenceIntegerResidue q z)) =
        ∑' z : ℤ × ℤ, incidenceShearedFourier u v τ
          ((ξ.1.val : ℝ) / q) ((ξ.2.val : ℝ) / q) z := by
    rw [← incidencePoisson_sheared]
    apply tsum_congr
    intro z
    simp only [hw, incidenceJointChar_integer, incidenceShearedPhysical]
  simp only [hd] at hbase
  let P : ℝ := (8 : ℝ) ^ q.primeFactors.card * (q : ℝ) * Real.sqrt (q : ℝ)
  let H (ξ : ZMod q × ZMod q) : ℝ :=
    ‖∑' z : ℤ × ℤ, incidenceShearedFourier u v τ
      ((ξ.1.val : ℝ) / q) ((ξ.2.val : ℝ) / q) z‖ *
        Real.sqrt (incidenceFrequencyGCD ξ : ℝ)
  have hfactor :
      (∑ ξ ∈ (Finset.univ : Finset (ZMod q × ZMod q)).erase 0,
        ‖∑' z : ℤ × ℤ, incidenceShearedFourier u v τ
          ((ξ.1.val : ℝ) / q) ((ξ.2.val : ℝ) / q) z‖ *
          (P * Real.sqrt (incidenceFrequencyGCD ξ : ℝ))) =
        P * ∑ ξ ∈ Finset.univ.erase 0, H ξ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ξ _
    dsimp [H]
    ring
  change _ ≤ ((∑' z, w z) + ((q : ℝ) ^ 2)⁻¹ *
    ∑ ξ ∈ Finset.univ.erase 0,
      ‖∑' z : ℤ × ℤ, incidenceShearedFourier u v τ
        ((ξ.1.val : ℝ) / q) ((ξ.2.val : ℝ) / q) z‖ *
          (P * Real.sqrt (incidenceFrequencyGCD ξ : ℝ))) * incidenceVectorEnergy c at hbase
  rw [hfactor] at hbase
  have hbound := incidenceShearedAliases_gcd_bound (q := q) u v τ C₁ C₂ E₁ E₂
    hC₁ hC₂ hE₁ hE₂ hu hv
  calc
    _ ≤ ((∑' z, w z) + ((q : ℝ) ^ 2)⁻¹ *
        (P * ∑ ξ ∈ Finset.univ.erase 0, H ξ)) * incidenceVectorEnergy c := hbase
    _ ≤ ((∑' z, w z) + ((q : ℝ) ^ 2)⁻¹ *
        (P * ((C₁ * C₂) * (q.divisors.card : ℝ) *
          (8 / ((E₁ / q) * (E₂ / q)) + 4 / (E₂ / q) + 2 / (E₁ / q))))) *
            incidenceVectorEnergy c := by
      apply mul_le_mul_of_nonneg_right _ (incidenceVectorEnergy_nonneg c)
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hbound (by dsimp [P]; positivity)
    _ = _ := by simp only [P, mul_assoc]

#print axioms incidenceSchwartzWeight_summable
#print axioms incidenceSchwartzWindow_energy_le

end PrimeGap182Audit

end

-- IncidenceCompactProfile.lean

/-!
# Actual scaled compact profiles and their Fourier bounds

The Fourier envelope used by smooth-window completion is discharged by the
baseline's proved twice-integration-by-parts estimate. No Fourier decay
assumption is introduced for these profiles.
-/

noncomputable section

namespace PrimeGap182Audit

open scoped BigOperators FourierTransform SchwartzMap

def incidenceScaleEquiv (N : ℝ) (hN : N ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 N hN)).symm

def incidenceScaledSchwartz (f : 𝓢(ℝ, ℂ)) (N t₀ : ℝ) (hN : N ≠ 0) : 𝓢(ℝ, ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (incidenceScaleEquiv N hN) f).compSubConstCLM ℂ t₀

theorem incidenceScaledSchwartz_apply (f : 𝓢(ℝ, ℂ)) (N t₀ : ℝ) (hN : N ≠ 0) (x : ℝ) :
    incidenceScaledSchwartz f N t₀ hN x = f ((x - t₀) / N) := by
  simp [incidenceScaledSchwartz, incidenceScaleEquiv, div_eq_mul_inv]

/-- The required scale-sensitive Fourier estimate for each actual compact profile. -/
theorem incidenceScaledSchwartz_fourier_bound (f : 𝓢(ℝ, ℂ)) (T L N t₀ : ℝ)
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hN : 0 < N)
    (hsupport : Function.support f ⊆ Set.Icc (-T) T)
    (hbound : ∀ x : ℝ,
      ‖f x‖ ≤ L ∧ ‖deriv f x‖ ≤ L ∧ ‖deriv (deriv f) x‖ ≤ L) :
    ∀ ξ : ℝ, ‖𝓕 (incidenceScaledSchwartz f N t₀ hN.ne') ξ‖ ≤
      (8 * T * L * N) * incidenceDecay N ξ := by
  intro ξ
  have hb := PrimeGap186.compactProfile_fourier_decay_bound T L N t₀ hT hL hN
    f (f.smooth 2) hsupport hbound ξ
  have heq : (incidenceScaledSchwartz f N t₀ hN.ne' : ℝ → ℂ) =
      (fun x => f ((x - t₀) / N)) := funext (incidenceScaledSchwartz_apply f N t₀ hN.ne')
  change ‖𝓕 (fun x => incidenceScaledSchwartz f N t₀ hN.ne' x) ξ‖ ≤ _
  rw [heq]
  simpa only [incidenceDecay, div_eq_mul_inv, inv_pow] using hb

/-- A genuine scaled Schwartz profile also has the needed spatial envelope. -/
theorem incidenceScaledSchwartz_spatial_bound (f : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N t₀ : ℝ, ∀ hN : 0 < N, ∀ x : ℝ,
      ‖incidenceScaledSchwartz f N t₀ hN.ne' x‖ ≤ C * incidenceDecay (1 / N) (x - t₀) := by
  obtain ⟨C, hC, hb⟩ := incidenceSchwartz_decay_bound f
  refine ⟨C, hC, ?_⟩
  intro N t₀ hN x
  rw [incidenceScaledSchwartz_apply]
  simpa only [incidenceDecay_div _ _ _ hN] using hb ((x - t₀) / N)

#print axioms incidenceScaledSchwartz_apply
#print axioms incidenceScaledSchwartz_fourier_bound
#print axioms incidenceScaledSchwartz_spatial_bound

end PrimeGap182Audit

end

-- IncidenceShearMass.lean

/-!
# Full lattice mass under an arbitrary real shear

This is the unrestricted mass bound, separate from the nonzero-mode bound.
Real centers and the shear enter only the centers of the one-dimensional
sums and do not affect the constants.
-/

noncomputable section

namespace PrimeGap182Audit

open scoped BigOperators

theorem incidenceShearedDecay_nonneg (a b τ α β : ℝ) (z : ℤ × ℤ) :
    0 ≤ incidenceShearedDecay a b τ α β z :=
  mul_nonneg (incidenceDecay_nonneg _ _) (incidenceDecay_nonneg _ _)

set_option maxHeartbeats 600000 in
theorem incidenceShearedDecay_mass_le (a b τ α β : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∑' z : ℤ × ℤ, incidenceShearedDecay a b τ α β z) ≤
      (2 + 4 / a) * (2 + 4 / b) := by
  let F := incidenceShearedDecay a b τ α β
  have hs := incidenceShearedDecay_summable a b τ α β ha hb
  have hrow (ν : ℤ) : (∑' h : ℤ, F (h, ν)) ≤
      (2 + 4 / a) * incidenceDecay b ((ν : ℝ) + β) := by
    have hm := (incidenceDecay_shift_bounds a (α + τ * ((ν : ℝ) + β)) ha).2
    simpa only [F, incidenceShearedDecay, add_assoc, tsum_mul_right] using
      mul_le_mul_of_nonneg_right hm (incidenceDecay_nonneg _ _)
  calc
    _ = ∑' ν : ℤ, ∑' h : ℤ, F (h, ν) :=
      hs.tsum_prod.trans (hs.tsum_comm (f := fun h ν => F (h, ν))).symm
    _ ≤ ∑' ν : ℤ, (2 + 4 / a) * incidenceDecay b ((ν : ℝ) + β) :=
      hs.prod_symm.prod.tsum_le_tsum hrow
        ((incidenceDecay_shift_bounds b β hb).1.mul_left (2 + 4 / a))
    _ = (2 + 4 / a) * ∑' ν : ℤ, incidenceDecay b ((ν : ℝ) + β) := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left (incidenceDecay_shift_bounds b β hb).2 (by positivity)

#print axioms incidenceShearedDecay_mass_le

end PrimeGap182Audit

end

-- IncidenceWindowMass.lean

/-!
# The unrestricted mass of actual nonnegative scaled product profiles
-/

noncomputable section

namespace PrimeGap182Audit

open scoped BigOperators SchwartzMap FourierTransform ComplexOrder

def incidenceScaledProductWeight (f g : 𝓢(ℝ, ℂ))
    (E₁ E₂ e₀ γ₀ τ : ℝ) (z : ℤ × ℤ) : ℝ :=
  (f (((z.1 : ℝ) - e₀) / E₁)).re *
    (g (((z.2 : ℝ) - τ * (z.1 : ℝ) - γ₀) / E₂)).re

theorem incidenceScaledProductWeight_nonneg (f g : 𝓢(ℝ, ℂ))
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (E₁ E₂ e₀ γ₀ τ : ℝ) (z : ℤ × ℤ) :
    0 ≤ incidenceScaledProductWeight f g E₁ E₂ e₀ γ₀ τ z :=
  mul_nonneg (Complex.nonneg_iff.mp (hf _)).1 (Complex.nonneg_iff.mp (hg _)).1

theorem incidenceScaledProductWeight_cast (f g : 𝓢(ℝ, ℂ))
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (E₁ E₂ e₀ γ₀ τ : ℝ) (hE₁ : E₁ ≠ 0) (hE₂ : E₂ ≠ 0) (z : ℤ × ℤ) :
    (incidenceScaledProductWeight f g E₁ E₂ e₀ γ₀ τ z : ℂ) =
      incidenceScaledSchwartz f E₁ e₀ hE₁ (z.1 : ℝ) *
        incidenceScaledSchwartz g E₂ γ₀ hE₂ ((z.2 : ℝ) - τ * (z.1 : ℝ)) := by
  simp only [incidenceScaledSchwartz_apply, incidenceScaledProductWeight]
  have hfi (x : ℝ) : (f x).im = 0 := (Complex.nonneg_iff.mp (hf x)).2.symm
  have hgi (x : ℝ) : (g x).im = 0 := (Complex.nonneg_iff.mp (hg x)).2.symm
  apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, hfi, hgi, mul_zero, zero_mul, sub_zero, add_zero]

theorem incidenceScaledProductWeight_summable (f g : 𝓢(ℝ, ℂ))
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (E₁ E₂ e₀ γ₀ τ : ℝ) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) :
    Summable (incidenceScaledProductWeight f g E₁ E₂ e₀ γ₀ τ) :=
  incidenceSchwartzWeight_summable (incidenceScaledSchwartz f E₁ e₀ hE₁.ne')
    (incidenceScaledSchwartz g E₂ γ₀ hE₂.ne') τ _
      (incidenceScaledProductWeight_cast f g hf hg E₁ E₂ e₀ γ₀ τ hE₁.ne' hE₂.ne')

set_option maxHeartbeats 800000 in
/-- Uniformity in both positive scales, both real centers, and the real shear. -/
theorem incidenceScaledProductWeight_mass_bound (f g : 𝓢(ℝ, ℂ))
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    ∃ C : ℝ, 0 < C ∧ ∀ E₁ E₂ e₀ γ₀ τ : ℝ, 0 < E₁ → 0 < E₂ →
      (∑' z : ℤ × ℤ, incidenceScaledProductWeight f g E₁ E₂ e₀ γ₀ τ z) ≤
        C * (2 + 4 * E₁) * (2 + 4 * E₂) := by
  obtain ⟨C, hC, hcf⟩ := incidenceScaledSchwartz_spatial_bound f
  obtain ⟨D, hD, hdg⟩ := incidenceScaledSchwartz_spatial_bound g
  refine ⟨C * D, mul_pos hC hD, ?_⟩
  intro E₁ E₂ e₀ γ₀ τ hE₁ hE₂
  let F (z : ℤ × ℤ) : ℝ :=
    incidenceShearedDecay (1 / E₂) (1 / E₁) (-τ) (-γ₀ - τ * e₀) (-e₀) (z.2, z.1)
  have hFz (z : ℤ × ℤ) : F z =
      incidenceDecay (1 / E₂) ((z.2 : ℝ) - τ * (z.1 : ℝ) - γ₀) *
        incidenceDecay (1 / E₁) ((z.1 : ℝ) - e₀) := by
    dsimp [F, incidenceShearedDecay]
    congr 1
    congr 1
    ring
  have hsG := incidenceShearedDecay_summable (1 / E₂) (1 / E₁)
    (-τ) (-γ₀ - τ * e₀) (-e₀) (one_div_pos.mpr hE₂) (one_div_pos.mpr hE₁)
  have hsF : Summable F := hsG.comp_injective (Equiv.prodComm ℤ ℤ).injective
  have hpoint (z : ℤ × ℤ) :
      incidenceScaledProductWeight f g E₁ E₂ e₀ γ₀ τ z ≤ (C * D) * F z := by
    have hw0 := incidenceScaledProductWeight_nonneg f g hf hg E₁ E₂ e₀ γ₀ τ z
    calc
      _ = ‖incidenceScaledSchwartz f E₁ e₀ hE₁.ne' (z.1 : ℝ) *
          incidenceScaledSchwartz g E₂ γ₀ hE₂.ne' ((z.2 : ℝ) - τ * (z.1 : ℝ))‖ := by
        rw [← incidenceScaledProductWeight_cast f g hf hg E₁ E₂ e₀ γ₀ τ hE₁.ne' hE₂.ne',
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]
      _ ≤ (C * incidenceDecay (1 / E₁) ((z.1 : ℝ) - e₀)) *
          (D * incidenceDecay (1 / E₂) ((z.2 : ℝ) - τ * (z.1 : ℝ) - γ₀)) := by
        rw [norm_mul]
        exact mul_le_mul (hcf E₁ e₀ hE₁ _) (hdg E₂ γ₀ hE₂ _) (norm_nonneg _)
          (mul_nonneg hC.le (incidenceDecay_nonneg _ _))
      _ = _ := by rw [hFz]; ring
  calc
    _ ≤ ∑' z : ℤ × ℤ, (C * D) * F z :=
      (incidenceScaledProductWeight_summable f g hf hg E₁ E₂ e₀ γ₀ τ hE₁ hE₂).tsum_le_tsum
        hpoint (hsF.mul_left (C * D))
    _ = (C * D) * ∑' z : ℤ × ℤ,
        incidenceShearedDecay (1 / E₂) (1 / E₁) (-τ) (-γ₀ - τ * e₀) (-e₀) z := by
      rw [tsum_mul_left]
      congr 1
      exact (Equiv.prodComm ℤ ℤ).tsum_eq
        (incidenceShearedDecay (1 / E₂) (1 / E₁) (-τ) (-γ₀ - τ * e₀) (-e₀))
    _ ≤ (C * D) * ((2 + 4 / (1 / E₂)) * (2 + 4 / (1 / E₁))) :=
      mul_le_mul_of_nonneg_left
        (incidenceShearedDecay_mass_le _ _ _ _ _ (one_div_pos.mpr hE₂) (one_div_pos.mpr hE₁))
        (mul_nonneg hC.le hD.le)
    _ = _ := by field_simp [hE₁.ne', hE₂.ne']

#print axioms incidenceScaledProductWeight_cast
#print axioms incidenceScaledProductWeight_summable
#print axioms incidenceScaledProductWeight_mass_bound

end PrimeGap182Audit

end

-- IncidenceWindowArithmetic.lean

/-!
# Uniform constants in the incidence smooth-window estimate

Only elementary subpower divisor estimates from the baseline are used here.
The scale bound is uniform also when either positive window width is below one.
-/

noncomputable section

namespace PrimeGap182Audit

open scoped BigOperators

def incidenceWindowScale (η : ℝ) (q : ℕ) (E₁ E₂ : ℝ) : ℝ :=
  E₁ * E₂ + (q : ℝ) ^ ((3 : ℝ) / 2 + η) +
    (q : ℝ) ^ ((1 : ℝ) / 2 + η) * (E₁ + E₂)

theorem incidence_prime_divisor_subpower (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, q ≠ 0 →
      (8 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ≤ C * (q : ℝ) ^ η := by
  obtain ⟨C, hC, hc⟩ := PrimeGap186.exists_primeFactors_power_bound
    (by norm_num : (1 : ℝ) ≤ 8) (show 0 < η / 2 by positivity)
  obtain ⟨D, hD, hd⟩ := PrimeGap186.exists_card_divisors_bound
    (show 0 < η / 2 by positivity)
  refine ⟨C * D, mul_pos hC hD, ?_⟩
  intro q hq
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq
  calc
    _ ≤ (C * (q : ℝ) ^ (η / 2)) * (D * (q : ℝ) ^ (η / 2)) :=
      mul_le_mul (hc q hq) (hd q hq) (Nat.cast_nonneg _) (by positivity)
    _ = (C * D) * (q : ℝ) ^ (η / 2 + η / 2) := by
      rw [Real.rpow_add hq0]
      ring
    _ = _ := by congr 2; ring

theorem incidence_rpow_half (q η : ℝ) (hq : 0 < q) :
    q ^ η * Real.sqrt q = q ^ ((1 : ℝ) / 2 + η) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq]
  congr 1
  ring

theorem incidence_rpow_three_half (q η : ℝ) (hq : 0 < q) :
    q ^ η * q * Real.sqrt q = q ^ ((3 : ℝ) / 2 + η) := by
  calc
    _ = q ^ η * q ^ (1 : ℝ) * q ^ ((1 : ℝ) / 2) := by
      rw [Real.rpow_one, Real.sqrt_eq_rpow]
    _ = _ := by
      rw [← Real.rpow_add hq, ← Real.rpow_add hq]
      congr 1
      ring

theorem incidenceWindowScale_nonneg (η : ℝ) (q : ℕ) (E₁ E₂ : ℝ)
    (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) : 0 ≤ incidenceWindowScale η q E₁ E₂ := by
  unfold incidenceWindowScale
  positivity

theorem incidenceWindowScale_mass (η : ℝ) (hη : 0 < η) (q : ℕ) (hq : q ≠ 0)
    (E₁ E₂ : ℝ) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) :
    (2 + 4 * E₁) * (2 + 4 * E₂) ≤ 16 * incidenceWindowScale η q E₁ E₂ := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
  have hbig : 1 ≤ (q : ℝ) ^ ((3 : ℝ) / 2 + η) :=
    Real.one_le_rpow hq1 (by positivity)
  have hsmall : 1 ≤ (q : ℝ) ^ ((1 : ℝ) / 2 + η) :=
    Real.one_le_rpow hq1 (by positivity)
  have hlinear := mul_le_mul_of_nonneg_right hsmall (add_nonneg hE₁ hE₂)
  unfold incidenceWindowScale
  nlinarith

set_option maxHeartbeats 600000 in
theorem incidenceWindowScale_error (η : ℝ) (q : ℕ) (hq : q ≠ 0)
    (C K₁ K₂ E₁ E₂ : ℝ) (hC : 0 ≤ C) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂)
    (hsub : (8 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) ≤ C * (q : ℝ) ^ η) :
    ((q : ℝ) ^ 2)⁻¹ * ((8 : ℝ) ^ q.primeFactors.card * (q : ℝ) * Real.sqrt (q : ℝ)) *
      ((K₁ * E₁) * (K₂ * E₂)) * (q.divisors.card : ℝ) *
      (8 / ((E₁ / q) * (E₂ / q)) + 4 / (E₂ / q) + 2 / (E₁ / q)) ≤
        (8 * K₁ * K₂ * C) * incidenceWindowScale η q E₁ E₂ := by
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq
  let B : ℝ := (8 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have heq : ((q : ℝ) ^ 2)⁻¹ *
      ((8 : ℝ) ^ q.primeFactors.card * (q : ℝ) * Real.sqrt (q : ℝ)) *
      ((K₁ * E₁) * (K₂ * E₂)) * (q.divisors.card : ℝ) *
      (8 / ((E₁ / q) * (E₂ / q)) + 4 / (E₂ / q) + 2 / (E₁ / q)) =
      (K₁ * K₂) * B * (8 * (q : ℝ) * Real.sqrt (q : ℝ) +
        4 * E₁ * Real.sqrt (q : ℝ) + 2 * E₂ * Real.sqrt (q : ℝ)) := by
    dsimp [B]
    field_simp [hq0.ne', hE₁.ne', hE₂.ne']
  rw [heq]
  calc
    _ ≤ (K₁ * K₂) * B * (8 * ((q : ℝ) * Real.sqrt (q : ℝ) +
        Real.sqrt (q : ℝ) * (E₁ + E₂))) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg hK₁ hK₂) hB)
      nlinarith [Real.sqrt_nonneg (q : ℝ)]
    _ = (8 * K₁ * K₂) * B * ((q : ℝ) * Real.sqrt (q : ℝ) +
        Real.sqrt (q : ℝ) * (E₁ + E₂)) := by ring
    _ ≤ (8 * K₁ * K₂) * (C * (q : ℝ) ^ η) * ((q : ℝ) * Real.sqrt (q : ℝ) +
        Real.sqrt (q : ℝ) * (E₁ + E₂)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hsub (by positivity)
    _ = (8 * K₁ * K₂ * C) * ((q : ℝ) ^ ((3 : ℝ) / 2 + η) +
        (q : ℝ) ^ ((1 : ℝ) / 2 + η) * (E₁ + E₂)) := by
      rw [← incidence_rpow_three_half _ _ hq0, ← incidence_rpow_half _ _ hq0]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold incidenceWindowScale
      linarith [mul_nonneg hE₁.le hE₂.le]

#print axioms incidence_prime_divisor_subpower
#print axioms incidenceWindowScale_mass
#print axioms incidenceWindowScale_error

end PrimeGap182Audit

end

-- IncidenceWindowUniform.lean

/-!
# Uniform smooth-window bound for actual nonnegative compact product profiles

This proves the window's matrix-energy estimate, for every squarefree modulus,
all positive scales, arbitrary real centers, and arbitrary real shear. The
only finite-field input is the explicitly stated scalar rank-four estimate.
-/

noncomputable section

namespace PrimeGap182Audit

open Matrix
open scoped BigOperators SchwartzMap FourierTransform ComplexOrder Matrix.Norms.L2Operator

set_option maxHeartbeats 1000000 in
theorem incidenceCompactProductWindow_bound (hK4 : AllIncidenceRankFourBounds)
    (f g : 𝓢(ℝ, ℂ)) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (T₁ T₂ L₁ L₂ : ℝ) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hsf : Function.support f ⊆ Set.Icc (-T₁) T₁)
    (hsg : Function.support g ⊆ Set.Icc (-T₂) T₂)
    (hbf : ∀ x : ℝ, ‖f x‖ ≤ L₁ ∧ ‖deriv f x‖ ≤ L₁ ∧ ‖deriv (deriv f) x‖ ≤ L₁)
    (hbg : ∀ x : ℝ, ‖g x‖ ≤ L₂ ∧ ‖deriv g x‖ ≤ L₂ ∧ ‖deriv (deriv g) x‖ ≤ L₂)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, ∀ [NeZero q], Squarefree q →
      ∀ A : ZMod q, IsUnit A → ∀ E₁ E₂ e₀ γ₀ τ : ℝ, 0 < E₁ → 0 < E₂ →
      ∀ c : ZMod q → ℂ,
        (∑' z : ℤ × ℤ, incidenceScaledProductWeight f g E₁ E₂ e₀ γ₀ τ z *
          ‖(incidenceMatrixMod A *ᵥ c) (incidenceIntegerResidue q z)‖ ^ 2) ≤
          C * incidenceWindowScale η q E₁ E₂ * incidenceVectorEnergy c := by
  obtain ⟨CM, hCM, hmass⟩ := incidenceScaledProductWeight_mass_bound f g hf hg
  obtain ⟨CS, hCS, hsub⟩ := incidence_prime_divisor_subpower η hη
  let K₁ : ℝ := 8 * T₁ * L₁
  let K₂ : ℝ := 8 * T₂ * L₂
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂]; positivity
  let CE : ℝ := 8 * K₁ * K₂ * CS
  have hCE : 0 ≤ CE := by dsimp [CE]; positivity
  refine ⟨16 * CM + CE, by positivity, ?_⟩
  intro q _ hq A hA E₁ E₂ e₀ γ₀ τ hE₁ hE₂ c
  let u := incidenceScaledSchwartz f E₁ e₀ hE₁.ne'
  let v := incidenceScaledSchwartz g E₂ γ₀ hE₂.ne'
  let w := incidenceScaledProductWeight f g E₁ E₂ e₀ γ₀ τ
  let err : ℝ := ((q : ℝ) ^ 2)⁻¹ *
    ((8 : ℝ) ^ q.primeFactors.card * (q : ℝ) * Real.sqrt (q : ℝ)) *
    ((K₁ * E₁) * (K₂ * E₂)) * (q.divisors.card : ℝ) *
    (8 / ((E₁ / q) * (E₂ / q)) + 4 / (E₂ / q) + 2 / (E₁ / q))
  have hu : ∀ t, ‖𝓕 u t‖ ≤ (K₁ * E₁) * incidenceDecay E₁ t :=
    incidenceScaledSchwartz_fourier_bound f T₁ L₁ E₁ e₀ hT₁ hL₁ hE₁ hsf hbf
  have hv : ∀ t, ‖𝓕 v t‖ ≤ (K₂ * E₂) * incidenceDecay E₂ t :=
    incidenceScaledSchwartz_fourier_bound g T₂ L₂ E₂ γ₀ hT₂ hL₂ hE₂ hsg hbg
  have hbase : (∑' z : ℤ × ℤ, w z *
      ‖(incidenceMatrixMod A *ᵥ c) (incidenceIntegerResidue q z)‖ ^ 2) ≤
      ((∑' z, w z) + err) * incidenceVectorEnergy c :=
    incidenceSchwartzWindow_energy_le hK4 hq A hA u v τ (K₁ * E₁) (K₂ * E₂) E₁ E₂
      (mul_nonneg hK₁ hE₁.le) (mul_nonneg hK₂ hE₂.le) hE₁ hE₂ hu hv w
      (incidenceScaledProductWeight_nonneg f g hf hg E₁ E₂ e₀ γ₀ τ)
      (incidenceScaledProductWeight_cast f g hf hg E₁ E₂ e₀ γ₀ τ hE₁.ne' hE₂.ne') c
  have he : err ≤ CE * incidenceWindowScale η q E₁ E₂ :=
    incidenceWindowScale_error η q (NeZero.ne q) CS K₁ K₂ E₁ E₂
      hCS.le hK₁ hK₂ hE₁ hE₂ (hsub q (NeZero.ne q))
  have hm : (∑' z : ℤ × ℤ, w z) ≤ 16 * CM * incidenceWindowScale η q E₁ E₂ := by
    calc
      _ ≤ CM * (2 + 4 * E₁) * (2 + 4 * E₂) := hmass E₁ E₂ e₀ γ₀ τ hE₁ hE₂
      _ = CM * ((2 + 4 * E₁) * (2 + 4 * E₂)) := by ring
      _ ≤ CM * (16 * incidenceWindowScale η q E₁ E₂) :=
        mul_le_mul_of_nonneg_left
          (incidenceWindowScale_mass η hη q (NeZero.ne q) E₁ E₂ hE₁.le hE₂.le) hCM.le
      _ = _ := by ring
  calc
    _ ≤ ((∑' z, w z) + err) * incidenceVectorEnergy c := hbase
    _ ≤ (16 * CM * incidenceWindowScale η q E₁ E₂ +
        CE * incidenceWindowScale η q E₁ E₂) * incidenceVectorEnergy c :=
      mul_le_mul_of_nonneg_right (add_le_add hm he) (incidenceVectorEnergy_nonneg c)
    _ = _ := by ring

#print axioms incidenceCompactProductWindow_bound

end PrimeGap182Audit

end

-- IncidenceWindowMajorant.lean

/-!
# A genuine nonnegative compact Schwartz majorant

The plateau and derivative bounds here are proved for an actual smooth bump.
They will majorize every bounded nonnegative lattice weight in a sheared box.
-/

noncomputable section

namespace PrimeGap182Audit

open scoped BigOperators SchwartzMap FourierTransform ComplexOrder ContDiff

theorem incidence_exists_plateau : ∃ f : 𝓢(ℝ, ℂ), ∃ L : ℝ,
    1 ≤ L ∧ (∀ x, 0 ≤ f x) ∧ (∀ x : ℝ, |x| ≤ 1 → f x = 1) ∧
    Function.support f ⊆ Set.Icc (-2 : ℝ) 2 ∧
    (∀ x : ℝ, ‖f x‖ ≤ L ∧ ‖deriv f x‖ ≤ L ∧ ‖deriv (deriv f) x‖ ≤ L) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let bc : ℝ → ℂ := fun x => (b x : ℂ)
  have hc : HasCompactSupport bc := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hs : ContDiff ℝ ∞ bc := Complex.ofRealCLM.contDiff.comp b.contDiff
  let f : 𝓢(ℝ, ℂ) := hc.toSchwartzMap hs
  have hf (x : ℝ) : f x = (b x : ℂ) := rfl
  have hd : ContDiff ℝ ∞ (deriv bc) := (contDiff_infty_iff_deriv.mp hs).2
  obtain ⟨B₁, hB₁⟩ := hc.deriv.exists_bound_of_continuous hd.continuous
  obtain ⟨B₂, hB₂⟩ := hc.deriv.deriv.exists_bound_of_continuous
    (hd.continuous_deriv (by simp))
  refine ⟨f, max 1 (max B₁ B₂), le_max_left _ _, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hf]
    exact Complex.nonneg_iff.mpr ⟨b.nonneg, rfl⟩
  · intro x hx
    have ho : b x = 1 := b.one_of_mem_closedBall (by
      simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hx)
    rw [hf, ho, Complex.ofReal_one]
  · intro x hx
    have hxb : b x ≠ 0 := by
      intro hz
      apply hx
      rw [hf, hz, Complex.ofReal_zero]
    have hxball : x ∈ Metric.ball (0 : ℝ) 2 := by
      exact (b.support_eq ▸ hxb)
    exact Set.Ioo_subset_Icc_self (by simpa only [Real.ball_zero_eq_Ioo] using hxball)
  · intro x
    refine ⟨?_, (hB₁ x).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hB₂ x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
    rw [hf, Complex.norm_real, Real.norm_of_nonneg b.nonneg]
    exact b.le_one.trans (le_max_left _ _)

#print axioms incidence_exists_plateau

end PrimeGap182Audit

end

-- IncidenceShearedBox.lean

/-!
# The actual incidence estimate for arbitrary bounded sheared-box weights

The weight need not factor or be smooth. Positivity permits majorization by
the actual compact product plateau, so this includes the smooth compact
weights in the manuscript without a supplied Fourier-envelope hypothesis.
-/

noncomputable section

namespace PrimeGap182Audit

open Matrix
open scoped BigOperators SchwartzMap FourierTransform ComplexOrder Matrix.Norms.L2Operator

variable {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]

theorem incidenceIntegerEnergy_summable (R : Matrix (ZMod q × ZMod q) ι ℂ)
    (w : ℤ × ℤ → ℝ) (hw : Summable w) (c : ι → ℂ) :
    Summable (fun z : ℤ × ℤ => w z * ‖(R *ᵥ c) (incidenceIntegerResidue q z)‖ ^ 2) := by
  let B : ℝ := ∑ r : ZMod q × ZMod q, ‖(R *ᵥ c) r‖ ^ 2
  apply (hw.norm.mul_right B).of_norm_bounded
  intro z
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact Finset.single_le_sum (fun r _ => sq_nonneg ‖(R *ᵥ c) r‖) (Finset.mem_univ _)

set_option maxHeartbeats 800000 in
/-- A sharp-scale incidence bound for every actual nonnegative bounded
weight supported in the displayed sheared box. -/
theorem incidenceShearedBox_bound (hK4 : AllIncidenceRankFourBounds)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, ∀ [NeZero q], Squarefree q →
      ∀ A : ZMod q, IsUnit A → ∀ E₁ E₂ e₀ γ₀ τ L : ℝ,
      0 < E₁ → 0 < E₂ → 0 ≤ L → ∀ w : ℤ × ℤ → ℝ,
      (∀ z, 0 ≤ w z) → (∀ z, w z ≤ L) →
      (∀ z, w z ≠ 0 → |(z.1 : ℝ) - e₀| ≤ E₁ ∧
        |(z.2 : ℝ) - τ * (z.1 : ℝ) - γ₀| ≤ E₂) →
      ∀ c : ZMod q → ℂ,
        (∑' z : ℤ × ℤ, w z *
          ‖(incidenceMatrixMod A *ᵥ c) (incidenceIntegerResidue q z)‖ ^ 2) ≤
          C * L * incidenceWindowScale η q E₁ E₂ * incidenceVectorEnergy c := by
  obtain ⟨f, Lf, hLf, hf, hfone, hfs, hfb⟩ := incidence_exists_plateau
  obtain ⟨C, hC, hwindow⟩ := incidenceCompactProductWindow_bound hK4 f f hf hf
    2 2 Lf Lf (by norm_num) (by norm_num) (le_trans zero_le_one hLf)
    (le_trans zero_le_one hLf) hfs hfs hfb hfb η hη
  refine ⟨C, hC, ?_⟩
  intro q _ hq A hA E₁ E₂ e₀ γ₀ τ L hE₁ hE₂ hL w hw0 hwL hws c
  let W := incidenceScaledProductWeight f f E₁ E₂ e₀ γ₀ τ
  have hW0 (z : ℤ × ℤ) : 0 ≤ W z :=
    incidenceScaledProductWeight_nonneg f f hf hf E₁ E₂ e₀ γ₀ τ z
  have hW := incidenceScaledProductWeight_summable f f hf hf E₁ E₂ e₀ γ₀ τ hE₁ hE₂
  have hdom (z : ℤ × ℤ) : w z ≤ L * W z := by
    by_cases hz : w z = 0
    · rw [hz]
      exact mul_nonneg hL (hW0 z)
    · have hr := hws z hz
      have hf₁ : f (((z.1 : ℝ) - e₀) / E₁) = 1 := hfone _ (by
        rw [abs_div, abs_of_pos hE₁]
        exact (div_le_one hE₁).mpr hr.1)
      have hf₂ : f (((z.2 : ℝ) - τ * (z.1 : ℝ) - γ₀) / E₂) = 1 := hfone _ (by
        rw [abs_div, abs_of_pos hE₂]
        exact (div_le_one hE₂).mpr hr.2)
      simpa only [W, incidenceScaledProductWeight, hf₁, hf₂, Complex.one_re, mul_one] using hwL z
  have hw : Summable w := Summable.of_nonneg_of_le hw0 hdom (hW.mul_left L)
  calc
    _ ≤ ∑' z : ℤ × ℤ, (L * W z) *
        ‖(incidenceMatrixMod A *ᵥ c) (incidenceIntegerResidue q z)‖ ^ 2 :=
      (incidenceIntegerEnergy_summable (incidenceMatrixMod A) w hw c).tsum_le_tsum
        (fun z => mul_le_mul_of_nonneg_right (hdom z) (sq_nonneg _))
        (incidenceIntegerEnergy_summable (incidenceMatrixMod A) (fun z => L * W z)
          (hW.mul_left L) c)
    _ = L * ∑' z : ℤ × ℤ, W z *
        ‖(incidenceMatrixMod A *ᵥ c) (incidenceIntegerResidue q z)‖ ^ 2 := by
      simp only [mul_assoc, tsum_mul_left]
    _ ≤ L * (C * incidenceWindowScale η q E₁ E₂ * incidenceVectorEnergy c) :=
      mul_le_mul_of_nonneg_left (hwindow q hq A hA E₁ E₂ e₀ γ₀ τ hE₁ hE₂ c) hL
    _ = _ := by ring

#print axioms incidenceIntegerEnergy_summable
#print axioms incidenceShearedBox_bound

end PrimeGap182Audit

end

#print axioms PrimeGap182Audit.incidenceShearedBox_bound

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
import Target168PreUBV
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

/-! ## Endpoint adapters -/

namespace PrimeGap186

-- PrimeGaps186.lean 45989 .. 46310
section
open Complex

theorem rpow_neg_half_le_modulus_rpow_neg
    {D L q : ℝ} (hD : 0 < D) (hL : 1 ≤ L)
    (hq : 1 ≤ q) (hqL : q ≤ L ^ D) :
    L ^ (-(1 / 2 : ℝ)) ≤ q ^ (-(2 * D)⁻¹) := by
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hexponent : D * (-(2 * D)⁻¹) = -(1 / 2 : ℝ) := by
    field_simp
  calc
    L ^ (-(1 / 2 : ℝ)) = (L ^ D) ^ (-(2 * D)⁻¹) := by
      rw [← Real.rpow_mul hLpos.le, hexponent]
    _ ≤ q ^ (-(2 * D)⁻¹) := by
      apply Real.rpow_le_rpow_of_nonpos hqpos hqL
      exact neg_nonpos.mpr (inv_nonneg.mpr (mul_nonneg (by norm_num) hD.le))

theorem exceptionalZeroPower_lt_exp_neg_sqrtLog
    {D c x q beta : ℝ} (hD : 0 < D) (hc : 0 < c)
    (hx : 0 < x) (hxlog : 1 ≤ Real.log x)
    (hq : 1 ≤ q) (hqlog : q ≤ Real.log x ^ D)
    (hbeta : beta < 1 - c * q ^ (-(2 * D)⁻¹)) :
    x ^ beta < x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  let L := Real.log x
  have hLpos : 0 < L := zero_lt_one.trans_le hxlog
  have hinvPower : L ^ (-(1 / 2 : ℝ)) ≤ q ^ (-(2 * D)⁻¹) :=
    rpow_neg_half_le_modulus_rpow_neg hD hxlog hq hqlog
  have hscaled : c * L ^ (-(1 / 2 : ℝ)) ≤ c * q ^ (-(2 * D)⁻¹) :=
    mul_le_mul_of_nonneg_left hinvPower hc.le
  have hgap : beta < 1 - c * L ^ (-(1 / 2 : ℝ)) := by
    linarith
  have hhalf : L * L ^ (-(1 / 2 : ℝ)) = Real.sqrt L := by
    rw [Real.sqrt_eq_rpow]
    nth_rw 1 [← Real.rpow_one L]
    rw [← Real.rpow_add hLpos]
    norm_num
  have hlogGap : L * beta < L - c * Real.sqrt L := by
    calc
      L * beta < L * (1 - c * L ^ (-(1 / 2 : ℝ))) :=
        mul_lt_mul_of_pos_left hgap hLpos
      _ = L - c * Real.sqrt L := by
        rw [mul_sub, mul_one, mul_left_comm L c, hhalf]
  rw [Real.rpow_def_of_pos hx, ← Real.exp_log hx, ← Real.exp_add]
  rw [Real.exp_lt_exp]
  simpa [L, sub_eq_add_neg] using hlogGap

theorem half_lt_re_of_near_one_scale
    {M q : ℕ} [NeZero q] {rho : ℂ} (hM : 2 ≤ M)
    (hnear : 1 - 1 / ((M : ℝ) ^ 2 *
      Real.log ((q : ℝ) * (|rho.im| + 2))) ≤ rho.re) :
    (1 / 2 : ℝ) < rho.re := by
  let L : ℝ := Real.log ((q : ℝ) * (|rho.im| + 2))
  have hlog : (1 / 2 : ℝ) < L := by
    have hhalf : (1 / 2 : ℝ) < Real.log 2 :=
      (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans
        Real.log_two_gt_d9
    exact hhalf.trans_le
      (Real.log_le_log zero_lt_two
        (by simpa [L] using two_le_level_height (q := q) rho.im))
  have hMcast : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hMsquare : (4 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have hMpos : (0 : ℝ) < M := zero_lt_two.trans_le hMcast
  have hden : (2 : ℝ) < (M : ℝ) ^ 2 * L := by
    calc
      (2 : ℝ) = 4 * (1 / 2 : ℝ) := by norm_num
      _ ≤ (M : ℝ) ^ 2 * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hMsquare (by norm_num)
      _ < (M : ℝ) ^ 2 * L :=
        mul_lt_mul_of_pos_left hlog (sq_pos_of_pos hMpos)
  have hinv : 1 / ((M : ℝ) ^ 2 * L) < (1 / 2 : ℝ) :=
    one_div_lt_one_div_of_lt (by norm_num) hden
  dsimp [L] at hinv
  linarith

theorem rpow_div_le_two_mul_rpow_of_half_le
    {x beta : ℝ} (hx : 0 ≤ x) (hbeta : (1 / 2 : ℝ) ≤ beta) :
    x ^ beta / beta ≤ 2 * x ^ beta := by
  calc
    x ^ beta / beta ≤ x ^ beta / (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hx beta) one_half_pos hbeta
    _ = 2 * x ^ beta := by ring

theorem exceptionalZeroRpow_div_lt_two_mul_exp_neg_sqrtLog
    {D c x q beta : ℝ} (hD : 0 < D) (hc : 0 < c)
    (hx : 0 < x) (hxlog : 1 ≤ Real.log x)
    (hq : 1 ≤ q) (hqlog : q ≤ Real.log x ^ D)
    (hbetaHalf : (1 / 2 : ℝ) ≤ beta)
    (hbetaGap : beta < 1 - c * q ^ (-(2 * D)⁻¹)) :
    x ^ beta / beta <
      2 * (x * Real.exp (-c * Real.sqrt (Real.log x))) :=
  (rpow_div_le_two_mul_rpow_of_half_le hx.le hbetaHalf).trans_lt
    (mul_lt_mul_of_pos_left
      (exceptionalZeroPower_lt_exp_neg_sqrtLog
        hD hc hx hxlog hq hqlog hbetaGap) zero_lt_two)

theorem norm_dirichletExplicitFormulaKernel_ofReal_eq_rpow_sub_one_div
    {x beta : ℝ} (hx : 1 ≤ x) (hbeta : 0 < beta) :
    ‖dirichletExplicitFormulaKernel x (beta : ℂ)‖ =
      (x ^ beta - 1) / beta := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hbetaNe : (beta : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hbeta.ne'
  have hquotientNonneg : 0 ≤ (x ^ beta - 1) / beta :=
    div_nonneg
      (sub_nonneg.mpr (Real.one_le_rpow hx hbeta.le)) hbeta.le
  rw [dirichletExplicitFormulaKernel_eq_cpow_sub_one_div hxpos hbetaNe,
    ← Complex.ofReal_cpow (zero_le_one.trans hx)]
  norm_cast
  exact abs_of_nonneg hquotientNonneg

theorem exists_norm_dirichletExceptionalZeroKernelSum_lt :
    ∀ D : ℝ, 0 < D →
      ∃ c : ℝ, 0 < c ∧
        ∀ M : ℕ, 2 ≤ M →
          ∀ (q : ℕ) [NeZero q]
            (chi : DirichletCharacter ℂ q) (x T : ℝ),
              0 < x → 1 ≤ Real.log x →
                (q : ℝ) ≤ Real.log x ^ D →
                  ‖dirichletExceptionalZeroKernelSum M chi x T‖ <
                    2 * (x * Real.exp
                      (-c * Real.sqrt (Real.log x))) := by
  intro D hD
  let epsilon : ℝ := (2 * D)⁻¹
  have hepsilon : 0 < epsilon := by
    dsimp [epsilon]
    positivity
  obtain ⟨c0, hc0, hzeroFree⟩ :=
    exists_siegelRealCharacterZeroFree epsilon hepsilon
  let c : ℝ := c0 / 2
  have hc : 0 < c := half_pos hc0
  refine ⟨c, hc, ?_⟩
  intro M hM q _ chi x T hx hxlog hqlog
  classical
  let S := dirichletExceptionalLFunctionZerosFinset M chi T
  have htargetPos :
      0 < 2 * (x * Real.exp (-c * Real.sqrt (Real.log x))) := by
    positivity
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [dirichletExceptionalZeroKernelSum]
    change ‖∑ rho ∈ S,
      (analyticOrderNatAt
        (DirichletCharacter.LFunction chi) rho : ℂ) *
          dirichletExplicitFormulaKernel x rho‖ < _
    rw [hS]
    simpa using htargetPos
  · obtain ⟨rho, hrhoS⟩ := hS
    have hcard : S.card ≤ 1 :=
      card_dirichletExceptionalLFunctionZerosFinset_le_one M chi T
    have hsingle : S = {rho} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hrhoS, fun z hz =>
          Finset.card_le_one.mp hcard z hz rho hrhoS⟩
    obtain ⟨hzeroData, _, hnear, _, _, _, psi, hpsi, hchi, hsquare, him,
      horder, _⟩ := mem_dirichletExceptionalLFunctionZerosFinset_iff.mp hrhoS
    subst psi
    have hrhoReal : rho = (rho.re : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using him
    have hzero : DirichletCharacter.LFunction chi (rho.re : ℂ) = 0 := by
      rw [← hrhoReal]
      exact hzeroData.1
    have hbetaGap : rho.re < 1 - c * (q : ℝ) ^ (-(2 * D)⁻¹) := by
      let weight : ℝ := (q : ℝ) ^ (-epsilon)
      have hqPos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
      have hweightPos : 0 < weight := Real.rpow_pos_of_pos hqPos _
      have hcLt : c < c0 := half_lt_self hc0
      change rho.re < 1 - c * weight
      by_contra hgap
      have hthreshold : 1 - c0 * weight < 1 - c * weight := by
        nlinarith
      have hinput : 1 - c0 * weight < rho.re :=
        hthreshold.trans_le (le_of_not_gt hgap)
      exact (hzeroFree q chi hpsi.1 hsquare rho.re
        (by simpa [weight] using hinput)) hzero
    have hhalf : (1 / 2 : ℝ) < rho.re :=
      half_lt_re_of_near_one_scale hM hnear
    have hbetaPos : 0 < rho.re :=
      one_half_pos.trans hhalf
    have hxone : 1 ≤ x :=
      (Real.log_nonneg_iff hx).mp (zero_le_one.trans hxlog)
    have hkernel :
        ‖dirichletExplicitFormulaKernel x rho‖ ≤ x ^ rho.re / rho.re := by
      rw [hrhoReal,
        norm_dirichletExplicitFormulaKernel_ofReal_eq_rpow_sub_one_div
          hxone hbetaPos]
      exact div_le_div_of_nonneg_right
        (sub_le_self _ (by norm_num)) hbetaPos.le
    have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (NeZero.pos q)
    have hquotient :=
      exceptionalZeroRpow_div_lt_two_mul_exp_neg_sqrtLog
        hD hc hx hxlog hq hqlog hhalf.le hbetaGap
    rw [dirichletExceptionalZeroKernelSum]
    change ‖∑ z ∈ S,
      (analyticOrderNatAt
        (DirichletCharacter.LFunction chi) z : ℂ) *
          dirichletExplicitFormulaKernel x z‖ < _
    rw [hsingle]
    simp only [Finset.sum_singleton, horder, Nat.cast_one, one_mul]
    exact hkernel.trans_lt hquotient

theorem exists_siegelWalfisz_norm_twistedChebyshevSum_le :
    ∀ D : ℝ, 0 < D →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∃ X0 : ℕ, 4 ≤ X0 ∧
          ∀ x : ℕ, X0 ≤ x →
            ∀ (q : ℕ) [NeZero q]
              (chi : DirichletCharacter ℂ q), chi ≠ 1 →
                (q : ℝ) ≤ Real.log (x : ℝ) ^ D →
                  ‖twistedChebyshevSum x q chi‖ ≤
                    C * ((x : ℝ) * Real.exp
                      (-c * Real.sqrt (Real.log (x : ℝ)))) := by
  intro D hD
  obtain ⟨K, _hK, hformula⟩ :=
    exists_nat_norm_twistedChebyshevSum_sub_dirichletExplicitFormulaMainZeroTerms_le
  obtain ⟨M, A, hM, _hA, _hcard, hnonexceptional⟩ :=
    exists_nat_exceptional_card_le_one_and_norm_nonexceptionalZeroKernelSum_le
  obtain ⟨cE, hcE, hexceptional⟩ :=
    exists_norm_dirichletExceptionalZeroKernelSum_lt D hD
  let cN : ℝ := 1 / (8 * (M : ℝ) ^ 2)
  let c : ℝ := min cE (min cN (1 / 2 : ℝ))
  let C : ℝ := (K : ℝ) + 96 * (A : ℝ) + 2
  have hcN : 0 < cN := by
    dsimp [cN]
    have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.zero_lt_of_lt hM
    positivity
  have hc : 0 < c := by
    dsimp [c]
    exact lt_min hcE (lt_min hcN (by norm_num))
  have hC : 0 < C := by
    dsimp [C]
    positivity
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp
    (eventually_siegelWalfiszHeight_conditions D hD M hM)
  have hX0four : 4 ≤ X0 := (hX0 X0 le_rfl).1
  refine ⟨C, c, hC, hc, X0, hX0four, ?_⟩
  intro x hxX q _ chi hchi hqlog
  obtain ⟨hx, hxlog, hheightTwo, hheightX, hlogHeight,
    habsorbFour, habsorbTwo⟩ := hX0 x hxX
  let T : ℝ := siegelWalfiszHeight x
  let u : ℝ := Real.sqrt (Real.log (x : ℝ))
  have hxReal : (4 : ℝ) ≤ x := by exact_mod_cast hx
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hqHeight : (q : ℝ) ≤ siegelWalfiszHeight x :=
    hqlog.trans hlogHeight
  have hformulaRaw := hformula q chi T hheightTwo x hx hheightX
  have hformulaHeight :
      ‖twistedChebyshevSum x q chi -
          dirichletExplicitFormulaMainZeroTerms chi (x : ℝ) T‖ ≤
        (K : ℝ) * ((x : ℝ) * Real.exp (-(1 / 2 : ℝ) * u)) := by
    exact hformulaRaw.trans
      (by
        simpa [T, u] using
          (mul_dirichletExplicitFormulaErrorScale_siegelWalfiszHeight_le
            (K : ℝ) (Nat.cast_nonneg K) hxlog hqHeight habsorbFour))
  have hnonexceptionalRaw :=
    hnonexceptional q chi (x : ℝ) T hxReal hheightTwo hheightX
  have hnonexceptionalHeight :
      ‖dirichletNonexceptionalZeroKernelSum M chi (x : ℝ) T‖ ≤
        96 * (A : ℝ) * ((x : ℝ) * Real.exp (-cN * u)) := by
    exact hnonexceptionalRaw.trans
      (by
        simpa [T, u, cN] using
          (dirichletNonexceptionalSiegelWalfiszEnvelope_le
            A M hM hxlog hqHeight habsorbTwo))
  have hexceptionalRaw :=
    hexceptional M hM q chi (x : ℝ) T hxpos hxlog hqlog
  have hcEbound : c ≤ cE := min_le_left _ _
  have hcNbound : c ≤ cN :=
    (min_le_right cE (min cN (1 / 2 : ℝ))).trans (min_le_left _ _)
  have hcHalf : c ≤ (1 / 2 : ℝ) :=
    (min_le_right cE (min cN (1 / 2 : ℝ))).trans (min_le_right _ _)
  have hformulaCommon :
      ‖twistedChebyshevSum x q chi -
          dirichletExplicitFormulaMainZeroTerms chi (x : ℝ) T‖ ≤
        (K : ℝ) * ((x : ℝ) * Real.exp (-c * u)) := by
    apply hformulaHeight.trans
    gcongr
  have hnonexceptionalCommon :
      ‖dirichletNonexceptionalZeroKernelSum M chi (x : ℝ) T‖ ≤
        96 * (A : ℝ) * ((x : ℝ) * Real.exp (-c * u)) := by
    apply hnonexceptionalHeight.trans
    gcongr
  have hexceptionalCommon :
      ‖dirichletExceptionalZeroKernelSum M chi (x : ℝ) T‖ ≤
        2 * ((x : ℝ) * Real.exp (-c * u)) := by
    apply (le_of_lt hexceptionalRaw).trans
    gcongr
  have hpartition :=
    dirichletNontrivialZeroKernelSum_eq_nonexceptional_add_exceptional
      M chi (x : ℝ) T
  have hmainZero :
      dirichletExplicitFormulaMainZeroTerms chi (x : ℝ) T =
        -(dirichletNonexceptionalZeroKernelSum M chi (x : ℝ) T +
          dirichletExceptionalZeroKernelSum M chi (x : ℝ) T) := by
    rw [dirichletExplicitFormulaMainZeroTerms, hpartition, ite_eq_right hchi, zero_sub]
  calc
    ‖twistedChebyshevSum x q chi‖ =
        ‖(twistedChebyshevSum x q chi -
            dirichletExplicitFormulaMainZeroTerms chi (x : ℝ) T) -
          (dirichletNonexceptionalZeroKernelSum M chi (x : ℝ) T +
            dirichletExceptionalZeroKernelSum M chi (x : ℝ) T)‖ := by
      rw [hmainZero, sub_neg_eq_add, add_sub_cancel_right]
    _ ≤ ‖twistedChebyshevSum x q chi -
            dirichletExplicitFormulaMainZeroTerms chi (x : ℝ) T‖ +
          ‖dirichletNonexceptionalZeroKernelSum M chi (x : ℝ) T +
            dirichletExceptionalZeroKernelSum M chi (x : ℝ) T‖ :=
      norm_sub_le _ _
    _ ≤ (K : ℝ) * ((x : ℝ) * Real.exp (-c * u)) +
          (96 * (A : ℝ) * ((x : ℝ) * Real.exp (-c * u)) +
            2 * ((x : ℝ) * Real.exp (-c * u))) := by
      apply add_le_add hformulaCommon
      exact (norm_add_le _ _).trans
        (add_le_add hnonexceptionalCommon hexceptionalCommon)
    _ = C * ((x : ℝ) * Real.exp
        (-c * Real.sqrt (Real.log (x : ℝ)))) := by
      dsimp [C, u]
      ring

end

-- PrimeGaps186.lean 50819 .. 50855
theorem eventually_exp_neg_sqrt_sqrt_log_mul_rpow_le_rpow
    (A B c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp (-c * Real.sqrt (Real.sqrt (Real.log x))) * (Real.log x) ^ B ≤
        (Real.log x) ^ (-A) := by
  have hscale : Filter.Tendsto (fun x : ℝ => Real.exp (Real.sqrt (Real.log x)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  have hdecay := hscale.eventually
    (eventually_exp_neg_sqrt_log_mul_rpow_le_rpow (2 * A) (2 * B) c hc)
  filter_upwards [hdecay, Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hL : 0 ≤ Real.log x := (Real.log_pos hx1).le
  have hpower (s : ℝ) : Real.sqrt (Real.log x) ^ (2 * s) = (Real.log x) ^ s := by
    simpa using (Real.rpow_div_two_eq_sqrt (2 * s) hL).symm
  simpa only [Real.log_exp, show -(2 * A) = 2 * (-A) by ring, hpower] using hx

theorem largest_prime_scale_logarithmic_comparison
    (x : ℝ) (hx : Real.exp 1 ≤ x) (X : ℕ)
    (hX : Real.exp (Real.sqrt (Real.log x)) ≤ (X : ℝ))
    (D c : ℝ) (hD : 0 < D) (hc : 0 < c) :
    (Real.log x) ^ D ≤ (Real.log (X : ℝ)) ^ (2 * D) ∧
      Real.exp (-c * Real.sqrt (Real.log (X : ℝ))) ≤
        Real.exp (-c * Real.sqrt (Real.sqrt (Real.log x))) := by
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hlogx : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hX0 : 0 < (X : ℝ) :=
    (Real.exp_pos (Real.sqrt (Real.log x))).trans_le hX
  have hlog : Real.sqrt (Real.log x) ≤ Real.log (X : ℝ) :=
    (Real.le_log_iff_exp_le hX0).mpr hX
  constructor
  · have hpower : Real.sqrt (Real.log x) ^ (2 * D) = (Real.log x) ^ D := by
      simpa using (Real.rpow_div_two_eq_sqrt (2 * D) (by linarith : 0 ≤ Real.log x)).symm
    rw [← hpower]
    exact Real.rpow_le_rpow (Real.sqrt_nonneg _) hlog (by positivity)
  · apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hlog) (neg_nonpos.mpr hc.le)


-- PrimeGaps186.lean 69151 .. 69491
theorem norm_masked_discrepancy_le
    (j X q a r₀ : ℕ) (hj : 2 ≤ j) (hX : 0 < X) (hq : 0 < q)
    (ha : Nat.Coprime a q) (V : ℝ) (hV : 0 ≤ V) (f : ℕ → ℂ)
    (hf : ∀ n ∈ Finset.Icc 1 X,
      ‖f n‖ ≤ (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ j) n : ℝ) * V) :
    ‖(∑ n ∈ Finset.Icc 1 X with Nat.ModEq q n a ∧ Nat.Coprime n r₀, f n) -
      (q.totient : ℂ)⁻¹ *
        (∑ n ∈ Finset.Icc 1 X with Nat.Coprime n q ∧ Nat.Coprime n r₀, f n)‖ ≤
      ((Nat.divisors q).card : ℝ) * V *
        (((j : ℝ) + 1) * ((X : ℝ) / (q : ℝ)) *
            (1 + Real.log (X : ℝ)) ^ (j - 1) +
          (j : ℝ) * (X : ℝ) ^ (1 - 1 / (j : ℝ)) *
            (1 + Real.log (X : ℝ)) ^ (j - 2)) := by
  classical
  let z (n : ℕ) : ℝ := (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ j) n : ℝ)
  let L := 1 + Real.log (X : ℝ)
  let M := (X : ℝ) / (q : ℝ) * L ^ (j - 1)
  let E := (X : ℝ) ^ (1 - 1 / (j : ℝ)) * L ^ (j - 2)
  let D : ℝ := ((Nat.divisors q).card : ℝ)
  have hL : 0 ≤ L := by
    dsimp [L]
    have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hD : 1 ≤ D := by
    dsimp [D]
    exact_mod_cast Finset.one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hq.ne'⟩
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hnorm (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 X) :
      ‖∑ n ∈ S, f n‖ ≤ V * ∑ n ∈ S, z n := by
    calc
      _ ≤ ∑ n ∈ S, ‖f n‖ := norm_sum_le S f
      _ ≤ ∑ n ∈ S, z n * V := Finset.sum_le_sum fun n hn => hf n (hS hn)
      _ = _ := by rw [← Finset.sum_mul, mul_comm]
  have hmean : (∑ n ∈ Finset.Icc 1 X, z n) ≤ (X : ℝ) * L ^ (j - 1) := by
    have hg := sum_zeta_pow_succ_le_mul_harmonic_pow (j - 1) X
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hg
    refine hg.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg X))
    exact pow_le_pow_left₀ (by unfold harmonic; positivity) (harmonic_le_one_add_log X) _
  have hres :
      ‖∑ n ∈ Finset.Icc 1 X with Nat.ModEq q n a ∧ Nat.Coprime n r₀, f n‖ ≤
        V * ((j : ℝ) * (M + E)) := by
    refine (hnorm _ (Finset.filter_subset _ _)).trans
      (mul_le_mul_of_nonneg_left ?_ hV)
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 X with Nat.ModEq q n a, z n := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1,
            (Finset.mem_filter.mp hn).2.1⟩
        · intro n _ _
          exact Nat.cast_nonneg _
      _ ≤ _ := sum_zeta_pow_modEq_le j X q a hj hX hq ha
  have hinv : (q.totient : ℝ)⁻¹ * (X : ℝ) ≤ D * ((X : ℝ) / (q : ℝ)) := by
    calc
      _ = ((q : ℝ) / (q.totient : ℝ)) * ((X : ℝ) / (q : ℝ)) := by
        have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_totient_le_card_divisors q) (by positivity)
  have hcenter :
      ‖(q.totient : ℂ)⁻¹ *
        (∑ n ∈ Finset.Icc 1 X with Nat.Coprime n q ∧ Nat.Coprime n r₀, f n)‖ ≤
        D * V * M := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc
      _ ≤ (q.totient : ℝ)⁻¹ * (V * ((X : ℝ) * L ^ (j - 1))) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt (inv_pos.mpr hφ))
        refine (hnorm _ (Finset.filter_subset _ _)).trans
          (mul_le_mul_of_nonneg_left ?_ hV)
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun n _ _ => Nat.cast_nonneg _)).trans hmean
      _ = ((q.totient : ℝ)⁻¹ * (X : ℝ)) * (V * L ^ (j - 1)) := by ring
      _ ≤ (D * ((X : ℝ) / (q : ℝ))) * (V * L ^ (j - 1)) :=
        mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = D * V * M := by dsimp [M]; ring
  calc
    _ ≤ ‖∑ n ∈ Finset.Icc 1 X with Nat.ModEq q n a ∧ Nat.Coprime n r₀, f n‖ +
        ‖(q.totient : ℂ)⁻¹ *
          (∑ n ∈ Finset.Icc 1 X with Nat.Coprime n q ∧ Nat.Coprime n r₀, f n)‖ :=
      norm_sub_le _ _
    _ ≤ V * ((j : ℝ) * (M + E)) + D * V * M := add_le_add hres hcenter
    _ ≤ D * (V * ((j : ℝ) * (M + E))) + D * V * M := by
      exact add_le_add (le_mul_of_one_le_left (by positivity) hD) le_rfl
    _ = _ := by dsimp [D, M, E, L]; ring

theorem eventually_large_modulus_masked_discrepancy_le
    (j : ℕ) (hj : 2 ≤ j) (R ε T C : ℝ)
    (hε : 0 < ε) (hT : 0 < T) :
    ∀ A : ℝ, 0 < A →
      ∃ B : ℝ, 0 < B ∧
        ∀ᶠ x : ℝ in Filter.atTop,
          ∀ N : ℝ, x ^ ε ≤ N → N ≤ x ^ C →
            ∀ q : ℕ, 0 < q → (Real.log x) ^ B < (q : ℝ) →
              ∀ a : ℕ, Nat.Coprime a q →
                ∀ r0 : ℕ, 0 < r0 →
                  ∀ f : ℕ → ℂ,
                    (∀ n ∈ Finset.Icc 1 ⌊T * N⌋₊,
                      ‖f n‖ ≤
                        (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ j) n : ℝ) *
                          (Real.log x) ^ R) →
                    ‖(∑ n ∈ Finset.Icc 1 ⌊T * N⌋₊ with
                          Nat.ModEq q n a ∧ Nat.Coprime n r0, f n) -
                      (q.totient : ℂ)⁻¹ *
                        (∑ n ∈ Finset.Icc 1 ⌊T * N⌋₊ with
                          Nat.Coprime n q ∧ Nat.Coprime n r0, f n)‖ ≤
                      ((Nat.divisors q).card : ℝ) * N * (Real.log x) ^ (-A) := by
  have hscale :
      ∀ A : ℝ, 0 < A →
        ∃ B : ℝ, 0 < B ∧
          ∀ᶠ x : ℝ in Filter.atTop,
            ∀ N : ℝ, x ^ ε ≤ N → N ≤ x ^ C →
              ∀ q : ℕ, 0 < q → (Real.log x) ^ B < (q : ℝ) →
                (Real.log x) ^ R *
                    (((j : ℝ) + 1) * ((⌊T * N⌋₊ : ℕ) : ℝ) / (q : ℝ) *
                        (1 + Real.log ((⌊T * N⌋₊ : ℕ) : ℝ)) ^ (j - 1) +
                      (j : ℝ) * ((⌊T * N⌋₊ : ℕ) : ℝ) ^ (1 - 1 / (j : ℝ)) *
                        (1 + Real.log ((⌊T * N⌋₊ : ℕ) : ℝ)) ^ (j - 2)) ≤
                  N * (Real.log x) ^ (-A) := by
    let η : ℝ := 1 - 1 / (j : ℝ)
    let δ : ℝ := ε / (j : ℝ)
    let D : ℝ := 2 + |Real.log T| + |C|
    let s₁ : ℝ := R + ((j - 1 : ℕ) : ℝ)
    let s₂ : ℝ := R + ((j - 2 : ℕ) : ℝ)
    let K₁ : ℝ := ((j : ℝ) + 1) * T * D ^ (j - 1)
    let K₂ : ℝ := (j : ℝ) * T ^ η * D ^ (j - 2)
    have hjr : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hJ : (0 : ℝ) < j := by linarith only [hjr]
    have hη : 0 ≤ η := by
      have h : 1 / (j : ℝ) ≤ 1 := (div_le_one hJ).mpr (by linarith only [hjr])
      exact sub_nonneg.mpr h
    have hδ : 0 < δ := div_pos hε hJ
    have hD : 0 < D := by dsimp [D]; positivity
    have hK₁ : 0 < K₁ := by dsimp [K₁]; positivity
    have hK₂ : 0 < K₂ := by dsimp [K₂]; positivity
    intro A _
    let B : ℝ := max 1 (A + R + (j : ℝ))
    refine ⟨B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    have hsmall := (isLittleO_log_rpow_rpow_atTop (A + s₂) hδ).bound
      (by positivity : 0 < 1 / (2 * K₂))
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
      Real.tendsto_log_atTop.eventually_ge_atTop (2 * K₁),
      (tendsto_rpow_atTop hε).eventually_ge_atTop (1 / T),
      Filter.eventually_gt_atTop (1 : ℝ), hsmall] with x hL1 hLK hxT hx1 hxsmall
    intro N hlow hhigh q hq hqB
    let L : ℝ := Real.log x
    let X : ℕ := ⌊T * N⌋₊
    let H : ℝ := 1 + Real.log (X : ℝ)
    have hx : 0 < x := zero_lt_one.trans hx1
    have hL : 0 < L := Real.log_pos hx1
    have hN : 0 < N := (Real.rpow_pos_of_pos hx ε).trans_le hlow
    have hTN : 0 < T * N := mul_pos hT hN
    have hTN1 : 1 ≤ T * N := by
      simpa only [mul_comm] using (div_le_iff₀ hT).mp (hxT.trans hlow)
    have hX : 0 < X := Nat.floor_pos.mpr hTN1
    have hXr : (0 : ℝ) < X := Nat.cast_pos.mpr hX
    have hXle : (X : ℝ) ≤ T * N := Nat.floor_le hTN.le
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hH : 0 ≤ H := by dsimp [H]; positivity
    have hlogN : Real.log N ≤ C * L := (Real.le_rpow_iff_log_le hN hx).mp hhigh
    have hlogX : H ≤ D * L := by
      have hXlog : Real.log (X : ℝ) ≤ Real.log T + Real.log N := by
        calc
          _ ≤ Real.log (T * N) := Real.log_le_log hXr hXle
          _ = _ := Real.log_mul hT.ne' hN.ne'
      have hTlog : Real.log T ≤ |Real.log T| * L :=
        (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hL1)
      have hClog : C * L ≤ |C| * L :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hL.le
      dsimp [H, D]
      nlinarith only [hXlog, hlogN, hTlog, hClog, hL1]
    have hlogpow (k : ℕ) : H ^ k ≤ D ^ k * L ^ (k : ℝ) := by
      calc
        _ ≤ (D * L) ^ k := pow_le_pow_left₀ hH hlogX k
        _ = D ^ k * L ^ k := mul_pow _ _ _
        _ = _ := by rw [Real.rpow_natCast]
    have hNpower : N ^ η ≤ N * x ^ (-δ) := by
      calc
        _ = N * N ^ (-(1 / (j : ℝ))) := by
          rw [show η = 1 + -(1 / (j : ℝ)) by dsimp [η]; ring,
            Real.rpow_add hN, Real.rpow_one]
        _ ≤ N * (x ^ ε) ^ (-(1 / (j : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx ε) hlow
              (neg_nonpos.mpr (one_div_nonneg.mpr hJ.le))) hN.le
        _ = N * x ^ (-δ) := by
          rw [← Real.rpow_mul hx.le]
          congr 2
          dsimp [δ]
          ring
    have hXpower : (X : ℝ) ^ η ≤ T ^ η * N * x ^ (-δ) := by
      calc
        _ ≤ (T * N) ^ η := Real.rpow_le_rpow hXr.le hXle hη
        _ = T ^ η * N ^ η := Real.mul_rpow hT.le hN.le
        _ ≤ T ^ η * (N * x ^ (-δ)) :=
          mul_le_mul_of_nonneg_left hNpower (Real.rpow_nonneg hT.le _)
        _ = _ := by ring
    have hfirst :
        ((j : ℝ) + 1) * (X : ℝ) / (q : ℝ) * H ^ (j - 1) ≤
          K₁ * N / (q : ℝ) * L ^ ((j - 1 : ℕ) : ℝ) := by
      calc
        _ ≤ (((j : ℝ) + 1) * (T * N) / (q : ℝ)) *
            (D ^ (j - 1) * L ^ ((j - 1 : ℕ) : ℝ)) :=
          mul_le_mul
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hXle (by positivity)) hqR.le)
            (hlogpow _) (by positivity) (by positivity)
        _ = _ := by dsimp [K₁]; ring
    have hsecond :
        (j : ℝ) * (X : ℝ) ^ η * H ^ (j - 2) ≤
          K₂ * N * x ^ (-δ) * L ^ ((j - 2 : ℕ) : ℝ) := by
      calc
        _ ≤ ((j : ℝ) * (T ^ η * N * x ^ (-δ))) *
            (D ^ (j - 2) * L ^ ((j - 2 : ℕ) : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hXpower hJ.le) (hlogpow _)
            (by positivity) (by positivity)
        _ = _ := by dsimp [K₂]; ring
    have hBexp : s₁ - B ≤ -A - 1 := by
      have hd : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
      have h := le_max_right (1 : ℝ) (A + R + (j : ℝ))
      dsimp [s₁, B]
      rw [hd]
      linarith only [h]
    have hfrac : K₁ / L ≤ (1 / 2 : ℝ) :=
      (div_le_iff₀ hL).mpr (by linarith only [hLK])
    have hhalf₁ : K₁ * L ^ s₁ / (q : ℝ) ≤ (1 / 2 : ℝ) * L ^ (-A) := by
      calc
        _ ≤ K₁ * L ^ s₁ / L ^ B :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hL _) hqB.le
        _ = K₁ * L ^ (s₁ - B) := by rw [Real.rpow_sub hL]; ring
        _ ≤ K₁ * L ^ (-A - 1) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hL1 hBexp) hK₁.le
        _ = (K₁ / L) * L ^ (-A) := by rw [Real.rpow_sub hL, Real.rpow_one]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hfrac (Real.rpow_nonneg hL.le _)
    have hsmallx : L ^ (A + s₂) ≤ (1 / (2 * K₂)) * x ^ δ := by
      have h := hxsmall
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le δ)] at h
      exact (le_abs_self _).trans h
    have hhalf₂ : K₂ * x ^ (-δ) * L ^ s₂ ≤ (1 / 2 : ℝ) * L ^ (-A) := by
      have hpow : x ^ (-δ) * x ^ δ = 1 := by
        rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
      calc
        _ = K₂ * x ^ (-δ) * L ^ (A + s₂) * L ^ (-A) := by
          have h := Real.rpow_add hL (A + s₂) (-A)
          rw [show A + s₂ + -A = s₂ by ring] at h
          rw [h]
          ring
        _ ≤ (K₂ * x ^ (-δ) * ((1 / (2 * K₂)) * x ^ δ)) * L ^ (-A) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsmallx (by positivity))
            (Real.rpow_nonneg hL.le _)
        _ = (1 / 2 : ℝ) * L ^ (-A) := by
          rw [show K₂ * x ^ (-δ) * ((1 / (2 * K₂)) * x ^ δ) =
              (1 / 2 : ℝ) * (x ^ (-δ) * x ^ δ) by field_simp,
            hpow, mul_one]
    change L ^ R *
      (((j : ℝ) + 1) * (X : ℝ) / (q : ℝ) * H ^ (j - 1) +
        (j : ℝ) * (X : ℝ) ^ η * H ^ (j - 2)) ≤ N * L ^ (-A)
    calc
      _ ≤ L ^ R *
          (K₁ * N / (q : ℝ) * L ^ ((j - 1 : ℕ) : ℝ) +
            K₂ * N * x ^ (-δ) * L ^ ((j - 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (Real.rpow_nonneg hL.le _)
      _ = N * (K₁ * L ^ s₁ / (q : ℝ) + K₂ * x ^ (-δ) * L ^ s₂) := by
        dsimp [s₁, s₂]
        rw [Real.rpow_add hL, Real.rpow_add hL]
        ring
      _ ≤ N * ((1 / 2 : ℝ) * L ^ (-A) + (1 / 2 : ℝ) * L ^ (-A)) :=
        mul_le_mul_of_nonneg_left (add_le_add hhalf₁ hhalf₂) hN.le
      _ = N * L ^ (-A) := by ring
  intro A hA
  obtain ⟨B, hB, hscale⟩ := hscale A hA
  refine ⟨B, hB, ?_⟩
  filter_upwards [hscale, (tendsto_rpow_atTop hε).eventually_ge_atTop (1 / T),
    Filter.eventually_gt_atTop (1 : ℝ)] with x hxscale hxT hx1
  intro N hlow hhigh q hq hqB a ha r0 _ f hf
  have hTN1 : 1 ≤ T * N := by
    simpa only [mul_comm] using (div_le_iff₀ hT).mp (hxT.trans hlow)
  have hX : 0 < ⌊T * N⌋₊ := Nat.floor_pos.mpr hTN1
  have hnorm := norm_masked_discrepancy_le j ⌊T * N⌋₊ q a r0 hj hX hq ha
    ((Real.log x) ^ R) (Real.rpow_nonneg (Real.log_pos hx1).le R) f hf
  refine hnorm.trans ?_
  simpa only [mul_assoc, mul_div_assoc] using
    mul_le_mul_of_nonneg_left (hxscale N hlow hhigh q hq hqB)
      (Nat.cast_nonneg (Nat.divisors q).card)

theorem eventually_large_modulus_finsupp_discrepancy_le
    (C₀ D ε c T C : ℝ) (hε : 0 < ε) (hc : 0 < c) (hT : 0 < T) :
    ∀ A : ℝ, 0 < A →
      ∃ B : ℝ, 0 < B ∧
        ∀ᶠ x : ℝ in Filter.atTop,
          ∀ N : ℝ, x ^ ε ≤ N → N ≤ x ^ C →
            ∀ q : ℕ, 0 < q → (Real.log x) ^ B < (q : ℝ) →
              ∀ a : ℕ, Nat.Coprime a q →
                ∀ r₀ : ℕ, 0 < r₀ →
                  ∀ f : ℕ →₀ ℂ,
                    (∀ n ∈ f.support,
                      c * N ≤ (n : ℝ) ∧ (n : ℝ) ≤ T * N) →
                    (∀ n ∈ f.support,
                      ‖f n‖ ≤ D * ((Nat.divisors n).card : ℝ) ^ C₀ *
                        (Real.log x) ^ C₀) →
                    ‖(∑ n ∈ f.support with
                          Nat.ModEq q n a ∧ Nat.Coprime n r₀, f n) -
                      (q.totient : ℂ)⁻¹ *
                        (∑ n ∈ f.support with
                          Nat.Coprime n q ∧ Nat.Coprime n r₀, f n)‖ ≤
                      ((Nat.divisors q).card : ℝ) * N * (Real.log x) ^ (-A) := by
  obtain ⟨j, hj, hmajor⟩ := eventually_real_divisor_majorant C₀ D
  intro A hA
  obtain ⟨B, hB, hlarge⟩ :=
    eventually_large_modulus_masked_discrepancy_le j hj (C₀ + 1) ε T C hε hT A hA
  refine ⟨B, hB, ?_⟩
  filter_upwards [hmajor, hlarge, Filter.eventually_gt_atTop (1 : ℝ)]
    with x hmajorx hlargex hx1
  intro N hlow hhigh q hq hqB a ha r₀ hr₀ f hs hf
  have hN1 : 1 ≤ N := (Real.one_le_rpow hx1.le hε.le).trans hlow
  have hN : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hsupport : f.support ⊆ Finset.Icc 1 ⌊T * N⌋₊ := by
    intro n hn
    exact Finset.mem_Icc.mpr
      ⟨Nat.cast_pos.mp ((mul_pos hc hN).trans_le (hs n hn).1),
        Nat.le_floor (hs n hn).2⟩
  have hbox (n : ℕ) (hn : n ∈ Finset.Icc 1 ⌊T * N⌋₊) :
      ‖f n‖ ≤ (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ j) n : ℝ) *
        (Real.log x) ^ (C₀ + 1) := by
    by_cases hmem : n ∈ f.support
    · exact (hf n hmem).trans (hmajorx n (Finset.mem_Icc.mp hn).1)
    · rw [Finsupp.notMem_support_iff.mp hmem, norm_zero]
      exact mul_nonneg (Nat.cast_nonneg _)
        (Real.rpow_nonneg (Real.log_pos hx1).le _)
  have hsum (P : ℕ → Prop) [DecidablePred P] :
      (∑ n ∈ f.support with P n, f n) =
        ∑ n ∈ Finset.Icc 1 ⌊T * N⌋₊ with P n, f n := by
    simpa only [Finsupp.sum, Finset.sum_filter] using
      f.sum_of_support_subset hsupport (fun n (z : ℂ) => if P n then z else 0)
        (by simp)
  rw [hsum (fun n => Nat.ModEq q n a ∧ Nat.Coprime n r₀),
    hsum (fun n => Nat.Coprime n q ∧ Nat.Coprime n r₀)]
  exact hlargex N hlow hhigh q hq hqB a ha r₀ hr₀ f hbox

-- PrimeGaps186.lean 97098 .. 97481
theorem exists_nonprincipal_vonMangoldt_prefix_bound
    (D : ℝ) (hD : 0 < D) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∃ X0 : ℕ, 4 ≤ X0 ∧
        ∀ X : ℕ, X0 ≤ X →
          ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
            (q : ℝ) ≤ Real.log (X : ℝ) ^ D →
              ∀ y : ℕ, y ≤ X →
                ‖∑ n ∈ Finset.Icc 1 y,
                    χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
                  C * ((X : ℝ) * Real.exp
                    (-c * Real.sqrt (Real.log (X : ℝ)))) := by
  obtain ⟨C0, c0, hC0, hc0, Xs, _, hpoint⟩ :=
    exists_siegelWalfisz_norm_twistedChebyshevSum_le (2 * D) (by positivity)
  let K : ℝ := Real.log 4 + 4
  let C : ℝ := C0 + K
  let c : ℝ := min (c0 / 2) 1
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hc : 0 < c := lt_min (by positivity) zero_lt_one
  have hcC0 : c ≤ c0 / 2 := min_le_left _ _
  have hcOne : c ≤ 1 := min_le_right _ _
  have hlogTop : Tendsto (fun X : ℕ ↦ Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨Xlog, hXlog⟩ := Filter.eventually_atTop.mp
    (hlogTop.eventually_ge_atTop 4)
  let X0 : ℕ := max 4 (max Xlog (Xs ^ 2))
  refine ⟨C, c, hC, hc, X0, by simp [X0], ?_⟩
  intro X hX q _ χ hχ hq y hy
  change ‖twistedChebyshevSum y q χ‖ ≤
    C * ((X : ℝ) * Real.exp (-c * Real.sqrt (Real.log (X : ℝ))))
  obtain ⟨hXFour, htail⟩ := max_le_iff.mp hX
  obtain ⟨hXlogX, hXsSqX⟩ := max_le_iff.mp htail
  let L : ℝ := Real.log (X : ℝ)
  have hLFour : 4 ≤ L := hXlog X hXlogX
  have hLnonneg : 0 ≤ L := by linarith
  have hXpos : (0 : ℝ) < X := by
    exact_mod_cast (show 0 < X by omega)
  by_cases hySmall : (y : ℝ) ≤ Real.sqrt (X : ℝ)
  · have hlinear : ‖twistedChebyshevSum y q χ‖ ≤ K * Real.sqrt (X : ℝ) := by
      calc
        ‖twistedChebyshevSum y q χ‖ ≤
            ∑ n ∈ Finset.Icc 1 y,
              ‖χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 y, ArithmeticFunction.vonMangoldt n := by
          apply Finset.sum_le_sum
          intro n _
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
            (χ.norm_le_one (n : ZMod q))
        _ = Chebyshev.psi (y : ℝ) := by
          rw [Chebyshev.psi]
          simp only [Nat.floor_natCast]
          rw [show Finset.Icc 1 y = Finset.Ioc 0 y by
            simpa using (Finset.Icc_succ_left_eq_Ioc (0 : ℕ) y)]
        _ ≤ K * (y : ℝ) := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg y)
        _ ≤ K * Real.sqrt (X : ℝ) := mul_le_mul_of_nonneg_left hySmall hK.le
    let u : ℝ := Real.sqrt L
    have huNonneg : 0 ≤ u := Real.sqrt_nonneg L
    have huSq : u ^ 2 = L := Real.sq_sqrt hLnonneg
    have hTwoLeU : (2 : ℝ) ≤ u := by
      apply (sq_le_sq₀ (by norm_num) huNonneg).mp
      nlinarith
    have huLHalf : u ≤ L / 2 := by
      nlinarith [mul_nonneg huNonneg (sub_nonneg.mpr hTwoLeU)]
    have hcu : c * u ≤ L / 2 :=
      (mul_le_of_le_one_left huNonneg hcOne).trans huLHalf
    have hsqrtEnvelope : Real.sqrt (X : ℝ) ≤
        (X : ℝ) * Real.exp (-c * Real.sqrt (Real.log (X : ℝ))) := by
      calc
        Real.sqrt (X : ℝ) = Real.exp (L / 2) := by
          rw [Real.exp_half]
          simp [L, Real.exp_log hXpos]
        _ ≤ Real.exp (L - c * u) := by
          apply Real.exp_monotone
          linarith
        _ = (X : ℝ) * Real.exp (-c * Real.sqrt (Real.log (X : ℝ))) := by
          rw [sub_eq_add_neg, ← neg_mul, Real.exp_add]
          dsimp [L, u]
          rw [Real.exp_log hXpos]
    have hKC : K ≤ C := by
      dsimp [C]
      linarith
    exact hlinear.trans (mul_le_mul hKC hsqrtEnvelope (Real.sqrt_nonneg _) hC.le)
  · have hyLarge : Real.sqrt (X : ℝ) < (y : ℝ) := lt_of_not_ge hySmall
    have hXsRoot : (Xs : ℝ) ≤ Real.sqrt (X : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast hXsSqX)
    let l : ℝ := Real.log (y : ℝ)
    have hlogHalf : L / 2 ≤ l := by
      calc
        L / 2 = Real.log (Real.sqrt (X : ℝ)) := by
          rw [Real.log_sqrt (Nat.cast_nonneg X)]
        _ ≤ Real.log (y : ℝ) :=
          Real.log_le_log (Real.sqrt_pos.mpr hXpos) hyLarge.le
        _ = l := rfl
    have hlTwo : (2 : ℝ) ≤ l := by linarith
    have hlNonneg : 0 ≤ l := by linarith
    have hLleLSq : L ≤ l ^ 2 := by
      nlinarith [mul_nonneg hlNonneg (sub_nonneg.mpr hlTwo)]
    have hpower : L ^ D ≤ l ^ (2 * D) := by
      calc
        L ^ D ≤ (l ^ 2) ^ D := Real.rpow_le_rpow hLnonneg hLleLSq hD.le
        _ = (l ^ (2 : ℝ)) ^ D := by rw [Real.rpow_two]
        _ = l ^ (2 * D) := (Real.rpow_mul hlNonneg 2 D).symm
    have hqLogY : (q : ℝ) ≤ Real.log (y : ℝ) ^ (2 * D) :=
      hq.trans hpower
    have hXsLtY : Xs < y := by exact_mod_cast hXsRoot.trans_lt hyLarge
    have hpointY := hpoint y hXsLtY.le q χ hχ hqLogY
    have hhalfSqrt : Real.sqrt L / 2 ≤ Real.sqrt l := by
      apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg l)).mp
      rw [div_pow, Real.sq_sqrt hLnonneg, Real.sq_sqrt hlNonneg]
      nlinarith
    have hdecayScale : c * Real.sqrt L ≤ c0 * Real.sqrt l := by
      calc
        c * Real.sqrt L ≤ (c0 / 2) * Real.sqrt L :=
          mul_le_mul_of_nonneg_right hcC0 (Real.sqrt_nonneg L)
        _ = c0 * (Real.sqrt L / 2) := by ring
        _ ≤ c0 * Real.sqrt l := mul_le_mul_of_nonneg_left hhalfSqrt hc0.le
    have hdecay : Real.exp (-c0 * Real.sqrt l) ≤ Real.exp (-c * Real.sqrt L) := by
      apply Real.exp_monotone
      linarith
    have hyCast : (y : ℝ) ≤ (X : ℝ) := by exact_mod_cast hy
    have hC0C : C0 ≤ C := by
      dsimp [C]
      linarith
    calc
      ‖twistedChebyshevSum y q χ‖ ≤
          C0 * ((y : ℝ) * Real.exp (-c0 * Real.sqrt (Real.log (y : ℝ)))) := hpointY
      _ ≤ C0 * ((X : ℝ) * Real.exp (-c * Real.sqrt (Real.log (X : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ hC0.le
        exact mul_le_mul hyCast hdecay (Real.exp_pos _).le (Nat.cast_nonneg X)
      _ ≤ C * ((X : ℝ) * Real.exp (-c * Real.sqrt (Real.log (X : ℝ)))) := by
        apply mul_le_mul_of_nonneg_right hC0C
        positivity

theorem exists_nonprincipal_prime_prefix_bound
    (D : ℝ) (hD : 0 < D) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∃ X0 : ℕ, 4 ≤ X0 ∧
        ∀ X : ℕ, X0 ≤ X →
          ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
            (q : ℝ) ≤ Real.log (X : ℝ) ^ D →
              ∀ y : ℕ, y ≤ X →
                ‖∑ p ∈ Finset.Icc 1 y with Nat.Prime p,
                    χ (p : ZMod q)‖ ≤
                  C * ((X : ℝ) * Real.exp
                    (-c * Real.sqrt (Real.log (X : ℝ)))) := by
  obtain ⟨C0, c0, hC0, hc0, Xs, hXs4, hprefix⟩ :=
    exists_nonprincipal_vonMangoldt_prefix_bound D hD
  let c : ℝ := min c0 1
  let C : ℝ := (C0 + 1) / Real.log 2
  have hc : 0 < c := lt_min hc0 zero_lt_one
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hlogTop : Tendsto (fun X : ℕ ↦ Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨Xlog, hXlog⟩ := Filter.eventually_atTop.mp
    (hlogTop.eventually_ge_atTop 64)
  let X0 : ℕ := max Xs Xlog
  refine ⟨C, c, hC, hc, X0, hXs4.trans (le_max_left _ _), ?_⟩
  intro X hX q _ χ hχ hq y hy
  have hXsX : Xs ≤ X := (le_max_left _ _).trans hX
  have hlog64 : 64 ≤ Real.log (X : ℝ) := hXlog X ((le_max_right _ _).trans hX)
  have hX4 : 4 ≤ X := hXs4.trans hXsX
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  let E : ℝ := (X : ℝ) * Real.exp (-c * Real.sqrt (Real.log (X : ℝ)))
  have hEnonneg : 0 ≤ E := by dsimp [E]; positivity
  have hdecay :
      C0 * ((X : ℝ) * Real.exp (-c0 * Real.sqrt (Real.log (X : ℝ)))) ≤ C0 * E := by
    dsimp [E]
    apply mul_le_mul_of_nonneg_left _ hC0.le
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg X)
    apply Real.exp_monotone
    simpa only [neg_mul] using neg_le_neg
      (mul_le_mul_of_nonneg_right (min_le_left c0 1)
        (Real.sqrt_nonneg (Real.log (X : ℝ))))
  have herror : 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ≤ E :=
    prime_power_error_le_envelope hXpos hlog64 (min_le_right _ _)
  by_cases hy2 : 2 ≤ y
  · have hbound (k : ℕ) (hk : k ∈ Finset.Icc 2 y) :
        ‖∑ p ∈ Finset.Icc 1 k with Nat.Prime p,
          χ (p : ZMod q) * (Real.log (p : ℝ) : ℂ)‖ ≤ (C0 + 1) * E := by
      obtain ⟨hk2, hky⟩ := Finset.mem_Icc.mp hk
      have hkX : k ≤ X := hky.trans hy
      let A : ℂ := ∑ n ∈ Finset.Icc 1 k,
        χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)
      let P : ℂ := ∑ p ∈ Finset.Icc 1 k with Nat.Prime p,
        χ (p : ZMod q) * (Real.log (p : ℝ) : ℂ)
      have hA : ‖A‖ ≤ C0 * E :=
        (hprefix X hXsX q χ hχ hq k hkX).trans hdecay
      have hmono : 2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) ≤
          2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (by exact_mod_cast hkX)) (by norm_num)
        · exact Real.log_le_log (by exact_mod_cast (show 0 < k by omega))
            (by exact_mod_cast hkX)
        · exact (Real.log_pos (by exact_mod_cast (show 1 < k by omega))).le
        · positivity
      calc
        _ ≤ ‖A‖ + ‖A - P‖ := norm_le_norm_add_norm_sub A P
        _ ≤ C0 * E + E := add_le_add hA
          ((norm_sum_vonMangoldt_sub_sum_prime_log_le k q χ).trans (hmono.trans herror))
        _ = (C0 + 1) * E := by ring
    calc
      _ ≤ ((C0 + 1) * E) / Real.log 2 :=
        norm_sum_prime_le_of_prime_log_prefix_bound (fun n => χ (n : ZMod q))
          y hy2 ((C0 + 1) * E) hbound
      _ = C * ((X : ℝ) * Real.exp (-c * Real.sqrt (Real.log (X : ℝ)))) := by
        dsimp [C, E]
        ring
  · have hempty : (Finset.Icc 1 y).filter Nat.Prime = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro p hp hprime
      have hpy := (Finset.mem_Icc.mp hp).2
      have := hprime.two_le
      omega
    rw [hempty, Finset.sum_empty, norm_zero]
    exact mul_nonneg hC.le hEnonneg

theorem exists_masked_prime_prefix_discrepancy_bound
    (D : ℝ) (hD : 0 < D) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∃ X0 : ℕ, 4 ≤ X0 ∧
        ∀ X : ℕ, X0 ≤ X →
          ∀ (q : ℕ) [NeZero q],
            (q : ℝ) ≤ Real.log (X : ℝ) ^ D →
              ∀ r0 : ℕ, 0 < r0 →
                ∀ a : (ZMod q)ˣ,
                  ∀ y : ℕ, y ≤ X →
                    ‖(((Finset.Icc 1 y).filter (fun p =>
                          Nat.Prime p ∧ Nat.Coprime p r0 ∧
                            (p : ZMod q) = (a : ZMod q))).card : ℂ) -
                      (q.totient : ℂ)⁻¹ *
                        (((Finset.Icc 1 y).filter (fun p =>
                          Nat.Prime p ∧ Nat.Coprime p r0 ∧
                            Nat.Coprime p q)).card : ℂ)‖ ≤
                      C * (r0.divisors.card : ℝ) *
                        ((X : ℝ) * Real.exp
                          (-c * Real.sqrt (Real.log (X : ℝ)))) := by
  classical
  obtain ⟨C0, c0, hC0, hc0, Xs, hXs4, hprefix⟩ :=
    exists_nonprincipal_prime_prefix_bound D hD
  let c : ℝ := min c0 1
  have hc : 0 < c := lt_min hc0 zero_lt_one
  have hlogTop : Tendsto (fun X : ℕ ↦ Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨Xlog, hXlog⟩ := Filter.eventually_atTop.mp
    (hlogTop.eventually_ge_atTop 1)
  let X0 : ℕ := max Xs Xlog
  refine ⟨C0 + 1, c, by positivity, hc, X0, hXs4.trans (le_max_left _ _), ?_⟩
  intro X hX q _ hq r0 hr0 a y hy
  have hXsX : Xs ≤ X := (le_max_left _ _).trans hX
  have hLone : 1 ≤ Real.log (X : ℝ) := hXlog X ((le_max_right _ _).trans hX)
  have hX4 : 4 ≤ X := hXs4.trans hXsX
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  let E : ℝ := (X : ℝ) * Real.exp (-c * Real.sqrt (Real.log (X : ℝ)))
  have hEone : 1 ≤ E := by
    have hsqrt : Real.sqrt (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) :=
      Real.sqrt_le_self_iff.mpr (Or.inr hLone)
    have hmul : c * Real.sqrt (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) :=
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) (min_le_right c0 1)).trans hsqrt
    calc
      1 ≤ Real.exp (Real.log (X : ℝ) + -c * Real.sqrt (Real.log (X : ℝ))) :=
        Real.one_le_exp_iff.mpr (by linarith)
      _ = E := by rw [Real.exp_add, Real.exp_log hXpos]
  have hEnonneg : 0 ≤ E := zero_le_one.trans hEone
  have hdecay :
      C0 * ((X : ℝ) * Real.exp (-c0 * Real.sqrt (Real.log (X : ℝ)))) ≤ C0 * E := by
    dsimp [E]
    apply mul_le_mul_of_nonneg_left _ hC0.le
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg X)
    apply Real.exp_monotone
    simpa only [neg_mul] using neg_le_neg
      (mul_le_mul_of_nonneg_right (min_le_left c0 1)
        (Real.sqrt_nonneg (Real.log (X : ℝ))))
  let S : Finset ℕ := (Finset.Icc 1 y).filter Nat.Prime
  let T : DirichletCharacter ℂ q → ℂ := fun χ =>
    ∑ p ∈ S with Nat.Coprime p r0, χ (p : ZMod q)
  let B : ℝ := C0 * E + (r0.primeFactors.card : ℝ)
  have hBnonneg : 0 ≤ B := by dsimp [B]; positivity
  have hdeleted : S.filter (fun p => ¬ Nat.Coprime p r0) ⊆ r0.primeFactors := by
    intro p hp
    obtain ⟨hpS, hcop⟩ := Finset.mem_filter.mp hp
    have hprime : Nat.Prime p := (Finset.mem_filter.mp hpS).2
    have hdiv : p ∣ r0 := hprime.dvd_iff_not_coprime.mpr hcop
    exact hprime.mem_primeFactors hdiv hr0.ne'
  have hT (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) : ‖T χ‖ ≤ B := by
    have hfull : ‖∑ p ∈ S, χ (p : ZMod q)‖ ≤ C0 * E :=
      (hprefix X hXsX q χ hχ hq y hy).trans hdecay
    have hdel : ‖∑ p ∈ S with ¬ Nat.Coprime p r0, χ (p : ZMod q)‖ ≤
        (r0.primeFactors.card : ℝ) := by
      calc
        _ ≤ ∑ p ∈ S with ¬ Nat.Coprime p r0, (1 : ℝ) :=
          norm_sum_le_of_le _ fun p _ => χ.norm_le_one _
        _ = ((S.filter (fun p => ¬ Nat.Coprime p r0)).card : ℝ) := by simp
        _ ≤ (r0.primeFactors.card : ℝ) := by exact_mod_cast Finset.card_le_card hdeleted
    have hsplit : T χ = (∑ p ∈ S, χ (p : ZMod q)) -
        ∑ p ∈ S with ¬ Nat.Coprime p r0, χ (p : ZMod q) :=
      eq_sub_of_add_eq (Finset.sum_filter_add_sum_filter_not S
        (fun p => Nat.Coprime p r0) (fun p => χ (p : ZMod q)))
    rw [hsplit]
    exact (norm_sub_le _ _).trans (add_le_add hfull hdel)
  have hωτ : (r0.primeFactors.card : ℝ) ≤ (r0.divisors.card : ℝ) := by
    rw [Nat.primeFactors_eq_to_filter_divisors_prime]
    exact_mod_cast Finset.card_filter_le r0.divisors Nat.Prime
  have hτone : (1 : ℝ) ≤ r0.divisors.card :=
    Nat.one_le_cast.mpr (Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hr0.ne'))
  have hBfinal : B ≤ (C0 + 1) * (r0.divisors.card : ℝ) * E := by
    calc
      B ≤ C0 * ((r0.divisors.card : ℝ) * E) + (r0.divisors.card : ℝ) * E :=
        add_le_add
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hEnonneg hτone) hC0.le)
          (hωτ.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hEone))
      _ = _ := by ring
  let f : ℕ →₀ ℂ := Finsupp.indicator S (fun _ _ => (1 : ℂ))
  have hsupport : f.support = S := by
    ext n
    simp [f, Finsupp.mem_support_iff, Finsupp.indicator_apply]
  have hf (n : ℕ) (hn : n ∈ S) : f n = 1 :=
    Finsupp.indicator_of_mem hn (fun _ _ => (1 : ℂ))
  have hcount (P : ℕ → Prop) [DecidablePred P] :
      (∑ n ∈ S, if P n then f n else 0) =
        (((Finset.Icc 1 y).filter (fun n => Nat.Prime n ∧ P n)).card : ℂ) := by
    calc
      _ = ∑ n ∈ S, if P n then (1 : ℂ) else 0 := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [hf n hn]
      _ = _ := by
        rw [Finset.sum_boole]
        simp only [S, Finset.filter_filter]
  have htwist (χ : DirichletCharacter ℂ q) :
      (∑ n ∈ S, if Nat.Coprime n r0 then f n * χ (n : ZMod q) else 0) = T χ := by
    dsimp only [T]
    conv_rhs => rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hf n hn, one_mul]
  have hid := masked_discrepancy_eq_nonprincipal_character_sum
    q r0 hr0 a f
  simp_rw [hsupport, hcount, htwist] at hid
  have hcharCard :
      ((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).card ≤ q.totient := by
    simpa only [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] using
      (Finset.card_erase_le (s := Finset.univ) (a := (1 : DirichletCharacter ℂ q)))
  have hφpos : (0 : ℝ) < q.totient :=
    Nat.cast_pos.mpr (NeZero.pos q.totient)
  have havg :
      ‖(q.totient : ℂ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
          χ ((a : ZMod q)⁻¹) * T χ‖ ≤ B := by
    calc
      _ = (q.totient : ℝ)⁻¹ *
          ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
            χ ((a : ZMod q)⁻¹) * T χ‖ := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
      _ ≤ (q.totient : ℝ)⁻¹ *
          ∑ _χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1, B := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hφpos.le)
        apply norm_sum_le_of_le
        intro χ hχ
        calc
          ‖χ ((a : ZMod q)⁻¹) * T χ‖ =
              ‖χ ((a : ZMod q)⁻¹)‖ * ‖T χ‖ := norm_mul _ _
          _ ≤ ‖T χ‖ := mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
          _ ≤ B := hT χ (Finset.mem_erase.mp hχ).1
      _ = (q.totient : ℝ)⁻¹ *
          (((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).card : ℝ) * B := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ (q.totient : ℝ)⁻¹ * (q.totient : ℝ) * B := by
        apply mul_le_mul_of_nonneg_right _ hBnonneg
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcharCard) (inv_nonneg.mpr hφpos.le)
      _ = B := by rw [inv_mul_cancel₀ hφpos.ne', one_mul]
  rw [hid]
  exact havg.trans hBfinal

-- PrimeGaps186.lean 115924 .. 115940
theorem fullDiscrepancy_eq_finsupp_sum (f : ℕ →₀ ℂ) (q a : ℕ) :
    fullDiscrepancy f q a =
      f.sum (fun n z =>
        (if n % q = a % q then z else 0) -
          (if Nat.Coprime n q then z else 0) / (q.totient : ℂ)) := by
  unfold fullDiscrepancy progressionMass reducedMass Finsupp.sum
  rw [Finset.sum_sub_distrib, Finset.sum_div]

open Classical in
theorem fullDiscrepancy_sample (S : Finset ℕ) (f : ℕ → ℂ) (q a : ℕ) :
    fullDiscrepancy (∑ n ∈ S, Finsupp.single n (f n)) q a =
      ∑ n ∈ S,
        ((if n % q = a % q then f n else 0) -
          (if Nat.Coprime n q then f n else 0) / (q.totient : ℂ)) := by
  rw [fullDiscrepancy_eq_finsupp_sum, ← Finsupp.indicator_eq_sum_single]
  exact Finsupp.sum_indicator_index _ (fun n _ => by simp)


-- PrimeGaps186.lean 120657 .. 121108
theorem fullDiscrepancy_masked_prime_sample_eq_count
    (S : Finset ℕ) (r0 q a : ℕ) :
    fullDiscrepancy
      (∑ n ∈ S, Finsupp.single n
        (if Nat.Prime n ∧ Nat.Coprime n r0 then (1 : ℂ) else 0)) q a =
      ((S.filter (fun n => Nat.Prime n ∧ Nat.Coprime n r0 ∧
        n % q = a % q)).card : ℂ) -
      ((S.filter (fun n => Nat.Prime n ∧ Nat.Coprime n r0 ∧
        Nat.Coprime n q)).card : ℂ) / (q.totient : ℂ) := by
  classical
  rw [fullDiscrepancy_sample, Finset.sum_sub_distrib, ← Finset.sum_div]
  simp only [← ite_and, and_comm, and_left_comm, and_assoc, Finset.sum_boole]

theorem exists_masked_prime_closed_interval_discrepancy_bound
    (D : ℝ) (hD : 0 < D) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∃ X0 : ℕ, 4 ≤ X0 ∧
        ∀ X : ℕ, X0 ≤ X →
          ∀ (q : ℕ) [NeZero q],
            (q : ℝ) ≤ Real.log (X : ℝ) ^ D →
              ∀ r0 : ℕ, 0 < r0 →
                ∀ a : ℕ, Nat.Coprime a q →
                  ∀ L U : ℕ, U ≤ X →
                    ‖fullDiscrepancy
                      (∑ n ∈ Finset.Icc L U, Finsupp.single n
                        (if Nat.Prime n ∧ Nat.Coprime n r0 then (1 : ℂ) else 0))
                      q a‖ ≤
                      2 * C * (r0.divisors.card : ℝ) *
                        ((X : ℝ) * Real.exp
                          (-c * Real.sqrt (Real.log (X : ℝ)))) := by
  classical
  obtain ⟨C, c, hC, hc, X0, hX0, hprefix⟩ :=
    exists_masked_prime_prefix_discrepancy_bound D hD
  refine ⟨C, c, hC, hc, X0, hX0, ?_⟩
  intro X hX q _ hq r0 hr0 a ha L U hUX
  let B : ℝ := C * (r0.divisors.card : ℝ) *
    ((X : ℝ) * Real.exp (-c * Real.sqrt (Real.log (X : ℝ))))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hnatPrefix (y : ℕ) (hy : y ≤ X) :
      ‖fullDiscrepancy
        (∑ n ∈ Finset.Icc 1 y, Finsupp.single n
          (if Nat.Prime n ∧ Nat.Coprime n r0 then (1 : ℂ) else 0))
        q a‖ ≤ B := by
    have h := hprefix X hX q hq r0 hr0 (ZMod.unitOfCoprime a ha) y hy
    rw [fullDiscrepancy_masked_prime_sample_eq_count]
    simpa only [B, ZMod.coe_unitOfCoprime, ZMod.natCast_eq_natCast_iff',
      div_eq_mul_inv, mul_comm] using h
  by_cases hLU : L ≤ U
  · have hinterval (f : ℕ → ℂ) (hf0 : f 0 = 0) :
        (∑ n ∈ Finset.Icc L U, f n) =
          (∑ n ∈ Finset.Icc 1 U, f n) -
            ∑ n ∈ Finset.Icc 1 (L - 1), f n := by
      have hpref (y : ℕ) :
          (∑ n ∈ Finset.Icc 1 y, f n) = ∑ n ∈ Finset.range (y + 1), f n := by
        rw [← Finset.Ico_add_one_right_eq_Icc,
          Finset.sum_Ico_eq_sub f (by omega), Finset.sum_range_one, hf0, sub_zero]
      have hwhole :
          (∑ n ∈ Finset.Icc L U, f n) =
            (∑ n ∈ Finset.range (U + 1), f n) - ∑ n ∈ Finset.range L, f n := by
        rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sub f (by omega)]
      rw [hwhole, hpref U, hpref (L - 1)]
      by_cases hL : L = 0
      · subst L
        simp [hf0]
      · rw [Nat.sub_add_cancel (by omega : 1 ≤ L)]
    let F : ℕ → ℂ := fun n =>
      (if n % q = a % q then
        (if Nat.Prime n ∧ Nat.Coprime n r0 then 1 else 0) else 0) -
      (if Nat.Coprime n q then
        (if Nat.Prime n ∧ Nat.Coprime n r0 then 1 else 0) else 0) /
        (q.totient : ℂ)
    have hF0 : F 0 = 0 := by simp [F, Nat.not_prime_zero]
    have hdecomp :
        fullDiscrepancy
          (∑ n ∈ Finset.Icc L U, Finsupp.single n
            (if Nat.Prime n ∧ Nat.Coprime n r0 then (1 : ℂ) else 0)) q a =
        fullDiscrepancy
          (∑ n ∈ Finset.Icc 1 U, Finsupp.single n
            (if Nat.Prime n ∧ Nat.Coprime n r0 then (1 : ℂ) else 0)) q a -
        fullDiscrepancy
          (∑ n ∈ Finset.Icc 1 (L - 1), Finsupp.single n
            (if Nat.Prime n ∧ Nat.Coprime n r0 then (1 : ℂ) else 0)) q a := by
      simp only [fullDiscrepancy_sample]
      exact hinterval F hF0
    rw [hdecomp]
    calc
      _ ≤ ‖fullDiscrepancy
          (∑ n ∈ Finset.Icc 1 U, Finsupp.single n
            (if Nat.Prime n ∧ Nat.Coprime n r0 then (1 : ℂ) else 0)) q a‖ +
        ‖fullDiscrepancy
          (∑ n ∈ Finset.Icc 1 (L - 1), Finsupp.single n
            (if Nat.Prime n ∧ Nat.Coprime n r0 then (1 : ℂ) else 0)) q a‖ :=
        norm_sub_le _ _
      _ ≤ B + B := add_le_add (hnatPrefix U hUX)
        (hnatPrefix (L - 1) ((Nat.sub_le L 1).trans (hLU.trans hUX)))
      _ = _ := by dsimp [B]; ring
  · have hUL : U < L := lt_of_not_ge hLU
    rw [fullDiscrepancy_sample,
      Finset.Icc_eq_empty_of_lt hUL, Finset.sum_empty, norm_zero]
    calc
      0 ≤ 2 * B := mul_nonneg (by norm_num) hB
      _ = _ := by dsimp [B]; ring

theorem exists_masked_prime_real_closed_interval_discrepancy_bound
    (D : ℝ) (hD : 0 < D) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∃ X0 : ℕ, 4 ≤ X0 ∧
        ∀ X : ℕ, X0 ≤ X →
          ∀ (q : ℕ) [NeZero q],
            (q : ℝ) ≤ Real.log (X : ℝ) ^ D →
              ∀ r0 : ℕ, 0 < r0 →
                ∀ a : ℕ, Nat.Coprime a q →
                  ∀ L U : ℝ, U ≤ (X : ℝ) →
                    ‖fullDiscrepancy
                      (∑ n ∈ Finset.Icc (Nat.ceil L) (Nat.floor U), Finsupp.single n
                        (if Nat.Prime n ∧ Nat.Coprime n r0 then (1 : ℂ) else 0))
                      q a‖ ≤
                      2 * C * (r0.divisors.card : ℝ) *
                        ((X : ℝ) * Real.exp
                          (-c * Real.sqrt (Real.log (X : ℝ)))) := by
  classical
  obtain ⟨C, c, hC, hc, X0, hX0, hinterval⟩ :=
    exists_masked_prime_closed_interval_discrepancy_bound D hD
  refine ⟨C, c, hC, hc, X0, hX0, ?_⟩
  intro X hX q _ hq r0 hr0 a ha L U hUX
  apply hinterval X hX q hq r0 hr0 a ha (Nat.ceil L) (Nat.floor U)
  simpa only [Nat.floor_natCast] using Nat.floor_mono hUX

open Classical in
theorem norm_fullDiscrepancy_weighted_prime_windows_le
    {ι : Type*} (I : Finset ι) (m : ι → ℕ) (w : ι → ℂ)
    (L U : ι → ℕ) (q r0 a : ℕ) (hq : 0 < q)
    (ha : Nat.Coprime a q) (V : ι → ℝ)
    (hV : ∀ i ∈ I, 0 ≤ V i)
    (hprime : ∀ i ∈ I, ∀ b : ℕ, Nat.Coprime b q →
      ‖fullDiscrepancy
        (∑ p ∈ Finset.Icc (L i) (U i), Finsupp.single p
          (if Nat.Prime p ∧ Nat.Coprime p r0 then (1 : ℂ) else 0))
        q b‖ ≤ V i) :
    ‖fullDiscrepancy
      (∑ i ∈ I, ∑ p ∈ Finset.Icc (L i) (U i),
        Finsupp.single (m i * p)
          (if Nat.Prime p ∧ Nat.Coprime (m i * p) r0 then w i else 0))
      q a‖ ≤ ∑ i ∈ I, ‖w i‖ * V i := by
  let : NeZero q := ⟨hq.ne'⟩
  let κ : ℕ → ℕ → ℂ := fun b n =>
    (if n % q = b % q then 1 else 0) -
      (if Nat.Coprime n q then 1 else 0) / (q.totient : ℂ)
  let D (b : ℕ) : (ℕ →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ (κ b)
  have hD (g : ℕ →₀ ℂ) (b : ℕ) : D b g = fullDiscrepancy g q b := by
    simp only [D, Finsupp.linearCombination_apply, fullDiscrepancy_eq_finsupp_sum,
      κ, smul_eq_mul, mul_sub, ← mul_div_assoc, mul_ite, mul_one, mul_zero]
  have hsingle (b n : ℕ) (z : ℂ) : D b (Finsupp.single n z) = z * κ b n := by
    simp only [D, Finsupp.linearCombination_single, smul_eq_mul]
  let b : ι → ℕ := fun i => ((m i : ZMod q)⁻¹ * (a : ZMod q)).val
  have hprimitive (i : ι) (hmq : Nat.Coprime (m i) q) : Nat.Coprime (b i) q := by
    simpa only [b, Units.val_mul, ← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime] using
      ZMod.val_coe_unit_coprime
        ((ZMod.unitOfCoprime (m i) hmq)⁻¹ * ZMod.unitOfCoprime a ha)
  have hresidue (i : ι) (p : ℕ) (hmq : Nat.Coprime (m i) q) :
      (m i * p) % q = a % q ↔ p % q = b i % q := by
    rw [← ZMod.natCast_eq_natCast_iff' (m i * p) a q,
      ← ZMod.natCast_eq_natCast_iff' p (b i) q, Nat.cast_mul]
    simpa only [b, ZMod.natCast_zmod_val,
      ← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime] using
      (Units.eq_inv_mul_iff_mul_eq (ZMod.unitOfCoprime (m i) hmq)
        (a := (p : ZMod q)) (c := (a : ZMod q))).symm
  have hkernel (i : ι) (p : ℕ) :
      (if Nat.Prime p ∧ Nat.Coprime (m i * p) r0 then w i else 0) *
          κ a (m i * p) =
        if Nat.Coprime (m i) (q * r0) then
          w i * ((if Nat.Prime p ∧ Nat.Coprime p r0 then (1 : ℂ) else 0) *
            κ (b i) p) else 0 := by
    by_cases hmq : Nat.Coprime (m i) q
    · by_cases hmr : Nat.Coprime (m i) r0
      · simp only [κ, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right,
          eq_true hmq, eq_true hmr, true_and, ite_true, hresidue i p hmq]
        split_ifs <;> ring
      · simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right,
          hmr, false_and, and_false, ite_false, zero_mul]
    · have hmod : ¬(m i * p) % q = a % q := fun h =>
        hmq (Nat.Coprime.coprime_mul_right
          ((show Nat.ModEq q (m i * p) a from h).gcd_eq.trans ha))
      simp only [κ, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right,
        hmq, false_and, ite_false, hmod, zero_div, sub_self, mul_zero]
  have htransport :
      fullDiscrepancy
        (∑ i ∈ I, ∑ p ∈ Finset.Icc (L i) (U i),
          Finsupp.single (m i * p)
            (if Nat.Prime p ∧ Nat.Coprime (m i * p) r0 then w i else 0)) q a =
        ∑ i ∈ I, if Nat.Coprime (m i) (q * r0) then
          w i * fullDiscrepancy
            (∑ p ∈ Finset.Icc (L i) (U i), Finsupp.single p
              (if Nat.Prime p ∧ Nat.Coprime p r0 then (1 : ℂ) else 0))
            q (b i) else 0 := by
    rw [← hD, map_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    rw [map_sum]
    simp only [hsingle, hkernel]
    by_cases hm : Nat.Coprime (m i) (q * r0)
    · simp only [eq_true hm, ite_true, ← Finset.mul_sum]
      rw [← hD, map_sum]
      simp only [hsingle]
    · simp [hm]
  rw [htransport]
  apply norm_sum_le_of_le
  intro i hi
  split_ifs with hm
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (hprime i hi (b i) (hprimitive i hm.coprime_mul_right_right)) (norm_nonneg _)
  · exact (norm_zero.trans_le (mul_nonneg (norm_nonneg _) (hV i hi)))

open Classical in
theorem exists_weighted_prime_windows_discrepancy_bound
    (D : ℝ) (hD : 0 < D) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ X0 : ℕ, 4 ≤ X0 ∧
      ∀ {ι : Type*} (I : Finset ι) (m : ι → ℕ) (w : ι → ℂ)
        (L U X : ι → ℕ),
        (∀ i ∈ I, X0 ≤ X i) →
        (∀ i ∈ I, U i ≤ X i) →
        ∀ (q : ℕ) [NeZero q],
          (∀ i ∈ I, (q : ℝ) ≤ Real.log (X i : ℝ) ^ D) →
        ∀ r0 : ℕ, 0 < r0 → ∀ a : ℕ, Nat.Coprime a q →
          ‖fullDiscrepancy
            (∑ i ∈ I, ∑ p ∈ Finset.Icc (L i) (U i),
              Finsupp.single (m i * p)
                (if Nat.Prime p ∧ Nat.Coprime (m i * p) r0 then w i else 0))
            q a‖ ≤
            2 * C * (r0.divisors.card : ℝ) *
              ∑ i ∈ I, ‖w i‖ * ((X i : ℝ) *
                Real.exp (-c * Real.sqrt (Real.log (X i : ℝ)))) := by
  obtain ⟨C, c, hC, hc, X0, hX0, hinterval⟩ :=
    exists_masked_prime_closed_interval_discrepancy_bound D hD
  refine ⟨C, c, hC, hc, X0, hX0, ?_⟩
  intro ι I m w L U X hX hLU q _ hq r0 hr0 a ha
  let V : ι → ℝ := fun i => 2 * C * (r0.divisors.card : ℝ) *
    ((X i : ℝ) * Real.exp (-c * Real.sqrt (Real.log (X i : ℝ))))
  calc
    _ ≤ ∑ i ∈ I, ‖w i‖ * V i := by
      apply norm_fullDiscrepancy_weighted_prime_windows_le
        I m w L U q r0 a (Nat.pos_of_ne_zero (NeZero.ne q)) ha V
      · intro i _hi
        dsimp only [V]
        positivity
      · intro i hi b hb
        exact hinterval (X i) (hX i hi) q (hq i hi) r0 hr0 b hb
          (L i) (U i) (hLU i hi)
    _ = _ := by
      simp only [V, Finset.mul_sum, mul_assoc, mul_left_comm]

open Classical in
theorem largest_prime_windows_fixedPower_siegelWalfisz
    (D B H T A : ℝ) (hD : 0 < D) (hH : 0 ≤ H) (hT : 0 ≤ T) :
    ∃ K X0 : ℝ, 0 < K ∧ Real.exp 1 ≤ X0 ∧
      ∀ x : ℝ, X0 ≤ x → ∀ N : ℝ, 0 ≤ N →
      ∀ {ι : Type*} (I : Finset ι) (m : ι → ℕ) (w : ι → ℂ)
        (L U X : ι → ℕ),
        (∀ i ∈ I, 0 < m i) →
        (∀ i ∈ I, Real.exp (Real.sqrt (Real.log x)) ≤ (X i : ℝ)) →
        (∀ i ∈ I, (X i : ℝ) ≤ T * N / (m i : ℝ)) →
        (∀ i ∈ I, U i ≤ X i) →
        (∑ i ∈ I, ‖w i‖ / (m i : ℝ)) ≤ H * (Real.log x) ^ B →
        ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log x) ^ D →
        ∀ r0 : ℕ, 0 < r0 → ∀ a : ℕ, Nat.Coprime a q →
          ‖fullDiscrepancy
            (∑ i ∈ I, ∑ p ∈ Finset.Icc (L i) (U i),
              Finsupp.single (m i * p)
                (if Nat.Prime p ∧ Nat.Coprime (m i * p) r0 then w i else 0))
            q a‖ ≤ K * (r0.divisors.card : ℝ) * N / (Real.log x) ^ A := by
  obtain ⟨C, c, hC, hc, Xp, _hXp, hprime⟩ :=
    exists_weighted_prime_windows_discrepancy_bound (2 * D) (by positivity)
  have hscale : Filter.Tendsto (fun x : ℝ => Real.exp (Real.sqrt (Real.log x)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  have hlarge : ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp 1 ≤ x ∧ (Xp : ℝ) ≤ Real.exp (Real.sqrt (Real.log x)) ∧
        Real.exp (-c * Real.sqrt (Real.sqrt (Real.log x))) * (Real.log x) ^ B ≤
          (Real.log x) ^ (-A) := by
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1),
      hscale.eventually (Filter.eventually_ge_atTop (Xp : ℝ)),
      eventually_exp_neg_sqrt_sqrt_log_mul_rpow_le_rpow A B c hc]
      with x hx hscaleX hdecay
    exact ⟨hx, hscaleX, hdecay⟩
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp hlarge
  let K : ℝ := 2 * C * T * H + 1
  refine ⟨K, max X0 (Real.exp 1), ?_, le_max_right _ _, ?_⟩
  · dsimp only [K]
    positivity
  intro x hx N hN ι I m w L U X hm hXL hXU hLU hw q _ hq r0 hr0 a ha
  obtain ⟨hxexp, hXp, hdecay⟩ := hX0 x ((le_max_left _ _).trans hx)
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hxexp
  have hlog : 0 < Real.log x := by
    have := (Real.le_log_iff_exp_le hx0).mpr hxexp
    linarith
  have hcomparison (i : ι) (hi : i ∈ I) :=
    largest_prime_scale_logarithmic_comparison
      x hxexp (X i) (hXL i hi) D c hD hc
  have hbound := hprime I m w L U X
    (fun i hi => Nat.cast_le.mp (hXp.trans (hXL i hi))) hLU q
    (fun i hi => hq.trans (hcomparison i hi).1) r0 hr0 a ha
  let E : ℝ := Real.exp (-c * Real.sqrt (Real.sqrt (Real.log x)))
  have hsum :
      (∑ i ∈ I, ‖w i‖ * ((X i : ℝ) *
        Real.exp (-c * Real.sqrt (Real.log (X i : ℝ)))) ) ≤
        T * H * N * (Real.log x) ^ (-A) := by
    calc
      _ ≤ ∑ i ∈ I, ‖w i‖ * ((T * N / (m i : ℝ)) * E) := by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact mul_le_mul (hXU i hi) (hcomparison i hi).2
          (Real.exp_pos _).le
          (div_nonneg (mul_nonneg hT hN) (Nat.cast_pos.mpr (hm i hi)).le)
      _ = T * N * E * ∑ i ∈ I, ‖w i‖ / (m i : ℝ) := by
        simp only [Finset.mul_sum, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      _ ≤ T * N * E * (H * (Real.log x) ^ B) :=
        mul_le_mul_of_nonneg_left hw (by dsimp only [E]; positivity)
      _ = T * H * N * (E * (Real.log x) ^ B) := by ring
      _ ≤ T * H * N * (Real.log x) ^ (-A) :=
        mul_le_mul_of_nonneg_left hdecay (by positivity)
  calc
    _ ≤ 2 * C * (r0.divisors.card : ℝ) *
        (T * H * N * (Real.log x) ^ (-A)) :=
      hbound.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = (2 * C * T * H) * (r0.divisors.card : ℝ) * N / (Real.log x) ^ A := by
      rw [Real.rpow_neg hlog.le]
      ring
    _ ≤ K * (r0.divisors.card : ℝ) * N / (Real.log x) ^ A := by
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hlog.le A)
      apply mul_le_mul_of_nonneg_right _ hN
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      dsimp only [K]
      linarith

open Classical in
theorem largest_prime_windows_all_moduli_siegelWalfisz
    (C₀ D₀ ε c T C B H A : ℝ)
    (hε : 0 < ε) (hc : 0 < c) (hT : 0 < T) (hH : 0 ≤ H) (hA : 0 < A) :
    ∃ K X0 : ℝ, 0 < K ∧ Real.exp 1 ≤ X0 ∧
      ∀ x : ℝ, X0 ≤ x → ∀ N : ℝ, x ^ ε ≤ N → N ≤ x ^ C →
      ∀ {ι : Type*} (I : Finset ι) (m : ι → ℕ) (w : ι → ℂ)
        (L U X : ι → ℕ),
        (∀ i ∈ I, 0 < m i) →
        (∀ i ∈ I, Real.exp (Real.sqrt (Real.log x)) ≤ (X i : ℝ)) →
        (∀ i ∈ I, (X i : ℝ) ≤ T * N / (m i : ℝ)) →
        (∀ i ∈ I, U i ≤ X i) →
        (∑ i ∈ I, ‖w i‖ / (m i : ℝ)) ≤ H * (Real.log x) ^ B →
        let F0 : ℕ →₀ ℂ :=
          ∑ i ∈ I, ∑ p ∈ Finset.Icc (L i) (U i),
            Finsupp.single (m i * p) (if Nat.Prime p then w i else 0)
        (∀ n ∈ F0.support, c * N ≤ (n : ℝ) ∧ (n : ℝ) ≤ T * N) →
        (∀ n ∈ F0.support,
          ‖F0 n‖ ≤ D₀ * (n.divisors.card : ℝ) ^ C₀ * (Real.log x) ^ C₀) →
        ∀ q : ℕ, 0 < q → ∀ r0 : ℕ, 0 < r0 →
        ∀ a : ℕ, Nat.Coprime a q →
          ‖fullDiscrepancy
            (∑ i ∈ I, ∑ p ∈ Finset.Icc (L i) (U i),
              Finsupp.single (m i * p)
                (if Nat.Prime p ∧ Nat.Coprime (m i * p) r0 then w i else 0))
            q a‖ ≤ K * ((q * r0).divisors.card : ℝ) * N / (Real.log x) ^ A := by
  obtain ⟨D, hD, hlarge⟩ :=
    eventually_large_modulus_finsupp_discrepancy_le
      C₀ D₀ ε c T C hε hc hT A hA
  obtain ⟨Ks, Xs, hKs, hXs, hsmall⟩ :=
    largest_prime_windows_fixedPower_siegelWalfisz D B H T A hD hH hT.le
  obtain ⟨Xl, hXl⟩ := Filter.eventually_atTop.mp hlarge
  refine ⟨max Ks 1, max Xs Xl,
    hKs.trans_le (le_max_left _ _), hXs.trans (le_max_left _ _), ?_⟩
  intro x hx N hNL hNU ι I m w L U X hm hXL hXU hLU hw F0 hs hf q hq r0 hr0 a ha
  have hxexp : Real.exp 1 ≤ x := hXs.trans ((le_max_left _ _).trans hx)
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hxexp
  have hlog : 0 ≤ Real.log x := by
    have := (Real.le_log_iff_exp_le hx0).mpr hxexp
    linarith
  have hN : 0 ≤ N := (Real.rpow_pos_of_pos hx0 ε).le.trans hNL
  have hden : 0 ≤ (Real.log x) ^ A := Real.rpow_nonneg hlog A
  have hqr0 : q * r0 ≠ 0 := Nat.mul_ne_zero hq.ne' hr0.ne'
  have hτq : (q.divisors.card : ℝ) ≤ ((q * r0).divisors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card
      (Nat.divisors_subset_of_dvd hqr0 (show q ∣ q * r0 from ⟨r0, rfl⟩))
  have hτr : (r0.divisors.card : ℝ) ≤ ((q * r0).divisors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card
      (Nat.divisors_subset_of_dvd hqr0
        (show r0 ∣ q * r0 from ⟨q, Nat.mul_comm q r0⟩))
  by_cases hqsmall : (q : ℝ) ≤ (Real.log x) ^ D
  · let : NeZero q := ⟨hq.ne'⟩
    have hbound := hsmall x ((le_max_left _ _).trans hx) N hN
      I m w L U X hm hXL hXU hLU hw q hqsmall r0 hr0 a ha
    calc
      _ ≤ Ks * (r0.divisors.card : ℝ) * N / (Real.log x) ^ A := hbound
      _ ≤ max Ks 1 * ((q * r0).divisors.card : ℝ) * N / (Real.log x) ^ A := by
        apply div_le_div_of_nonneg_right _ hden
        apply mul_le_mul_of_nonneg_right _ hN
        exact (mul_le_mul_of_nonneg_left hτr hKs.le).trans
          (mul_le_mul_of_nonneg_right (le_max_left Ks 1) (Nat.cast_nonneg _))
  · have hfilter : F0.filter (fun n : ℕ => Nat.Coprime n r0) =
        ∑ i ∈ I, ∑ p ∈ Finset.Icc (L i) (U i),
          Finsupp.single (m i * p)
            (if Nat.Prime p ∧ Nat.Coprime (m i * p) r0 then w i else 0) := by
      dsimp only [F0]
      rw [Finsupp.filter_sum]
      apply Finset.sum_congr rfl
      intro i _hi
      rw [Finsupp.filter_sum]
      apply Finset.sum_congr rfl
      intro p _hp
      by_cases hcop : Nat.Coprime (m i * p) r0
      · rw [Finsupp.filter_single_of_pos (fun n => Nat.Coprime n r0) hcop]
        simp only [eq_true hcop, and_true]
      · rw [Finsupp.filter_single_of_neg (fun n => Nat.Coprime n r0) hcop]
        simp [hcop]
    have hdiscrepancy (f : ℕ →₀ ℂ) :
        fullDiscrepancy (f.filter (fun n : ℕ => Nat.Coprime n r0)) q a =
          (∑ n ∈ f.support with Nat.ModEq q n a ∧ Nat.Coprime n r0, f n) -
            (q.totient : ℂ)⁻¹ *
              (∑ n ∈ f.support with Nat.Coprime n q ∧ Nat.Coprime n r0, f n) := by
      have hprogression :
          (∑ n ∈ f.support.filter (fun n : ℕ => Nat.Coprime n r0),
            if n % q = a % q then f n else 0) =
          ∑ n ∈ f.support with Nat.ModEq q n a ∧ Nat.Coprime n r0, f n := by
        simp only [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n _hn
        by_cases hnr : Nat.Coprime n r0 <;> by_cases hna : n % q = a % q <;>
          simp [hnr, hna, Nat.ModEq]
      have hreduced :
          (∑ n ∈ f.support.filter (fun n : ℕ => Nat.Coprime n r0),
            if Nat.Coprime n q then f n else 0) =
          ∑ n ∈ f.support with Nat.Coprime n q ∧ Nat.Coprime n r0, f n := by
        simp only [Finset.sum_filter, ← ite_and, and_comm]
      rw [Finsupp.filter_eq_sum, fullDiscrepancy_sample,
        Finset.sum_sub_distrib, ← Finset.sum_div, hprogression, hreduced]
      ring
    have hbound := hXl x ((le_max_right _ _).trans hx) N hNL hNU
      q hq (lt_of_not_ge hqsmall) a ha r0 hr0 F0 hs hf
    rw [← hdiscrepancy F0, hfilter] at hbound
    have hτK : (q.divisors.card : ℝ) ≤
        max Ks 1 * ((q * r0).divisors.card : ℝ) := by
      calc
        _ ≤ ((q * r0).divisors.card : ℝ) := hτq
        _ = 1 * ((q * r0).divisors.card : ℝ) := (one_mul _).symm
        _ ≤ max Ks 1 * ((q * r0).divisors.card : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right Ks 1) (Nat.cast_nonneg _)
    calc
      _ ≤ (q.divisors.card : ℝ) * N * (Real.log x) ^ (-A) := hbound
      _ = (q.divisors.card : ℝ) * N / (Real.log x) ^ A := by
        rw [Real.rpow_neg hlog]
        ring
      _ ≤ max Ks 1 * ((q * r0).divisors.card : ℝ) * N / (Real.log x) ^ A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hτK hN) hden
end PrimeGap186

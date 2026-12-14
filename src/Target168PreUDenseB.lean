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
import Target168PreUDenseA
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

/-! ## Endpoint adapters -/

namespace PrimeGap186

-- PrimeGaps186.lean 93361 .. 93723
section
open scoped ContDiff
open Classical in
theorem opening_majorant (c T : ℝ) (hc : 0 < c) (hcT : c ≤ T) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
      Function.support ψ ⊆ Set.Icc (c / 2) (2 * T) ∧
      (∀ t : ℝ, 0 ≤ ψ t) ∧
      (∀ t ∈ Set.Icc c T, 1 ≤ ψ t) ∧
      ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧
        ∀ t : ℝ, ‖iteratedDeriv j ψ t‖ ≤ Cj := by
  let f : ContDiffBump ((c + T) / 2 : ℝ) :=
    ⟨(2 * T - c) / 4, T / 2, by linarith, by linarith⟩
  have hsmooth : ContDiff ℝ ∞ (f : ℝ → ℝ) := f.contDiff
  refine ⟨f, hsmooth, ?_, fun _ => f.nonneg, ?_, ?_⟩
  · intro t ht
    rw [f.support_eq, Real.ball_eq_Ioo] at ht
    change (c + T) / 2 - T / 2 < t ∧ t < (c + T) / 2 + T / 2 at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro t ht
    have hft : f t = 1 := f.one_of_mem_closedBall (by
      rw [Real.closedBall_eq_Icc]
      change (c + T) / 2 - (2 * T - c) / 4 ≤ t ∧
        t ≤ (c + T) / 2 + (2 * T - c) / 4
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    exact le_of_eq hft.symm
  · intro j
    have hcompact : HasCompactSupport (iteratedDeriv j (f : ℝ → ℝ)) := by
      rw [iteratedDeriv_eq_equiv_comp]
      exact (f.hasCompactSupport.iteratedFDeriv j).comp_left (map_zero _)
    obtain ⟨Cj, hCj, hbound⟩ :=
      (hcompact.isCompact_range
        (hsmooth.continuous_iteratedDeriv j (by simp))).isBounded.exists_pos_norm_le
    exact ⟨Cj, hCj.le, fun t => hbound _ ⟨t, rfl⟩⟩

open Classical in
theorem opening_moment (d : ℕ) (E C T : ℝ) (hC : 0 ≤ C) (hT : 0 < T) :
    ∃ K F : ℝ, 0 < K ∧
      ∀ᶠ x : ℝ in Filter.atTop, ∀ (M : ℝ), 0 < M → M ≤ x ^ 2 →
        ∀ α : ℕ →₀ ℂ,
          (∀ n ∈ α.support, 0 < n ∧ (n : ℝ) ≤ T * M ∧
            ‖α n‖ ≤ C * (n.divisors.card : ℝ) ^ d * (Real.log x) ^ E) →
          (∑ n ∈ α.support, ‖α n‖ ^ 2) ≤ K * M * (Real.log x) ^ F := by
  let L : ℕ := 2 ^ (2 * d) - 1
  have hCpow : 0 ≤ C ^ 2 := pow_nonneg hC 2
  have hconstant : 0 ≤ C ^ 2 * T * (4 : ℝ) ^ L :=
    mul_nonneg (mul_nonneg hCpow hT.le) (pow_nonneg (by norm_num) L)
  refine ⟨C ^ 2 * T * (4 : ℝ) ^ L + 1, 2 * E + (L : ℝ),
    by linarith, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max (Real.exp 1) T)] with x hx
  have hxe : Real.exp 1 ≤ x := (le_max_left _ _).trans hx
  have hTx : T ≤ x := (le_max_right _ _).trans hx
  have hlogone : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxe
  have hlogpos : 0 < Real.log x := zero_lt_one.trans_le hlogone
  intro M hM hMupper α hα
  let Z : ℕ := ⌊T * M⌋₊
  have hZfloor : (Z : ℝ) ≤ T * M := Nat.floor_le (mul_pos hT hM).le
  have hsupport : α.support ⊆ Finset.Icc 1 Z := by
    intro n hn
    exact Finset.mem_Icc.mpr
      ⟨Nat.succ_le_of_lt (hα n hn).1, Nat.le_floor (hα n hn).2.1⟩
  have hZcube : (Z : ℝ) ≤ x ^ 3 := by
    calc
      (Z : ℝ) ≤ T * M := hZfloor
      _ ≤ T * x ^ 2 := mul_le_mul_of_nonneg_left hMupper hT.le
      _ ≤ x * x ^ 2 := mul_le_mul_of_nonneg_right hTx (sq_nonneg x)
      _ = x ^ 3 := by ring
  have hZlog : Real.log (Z : ℝ) ≤ 3 * Real.log x := by
    by_cases hZ : Z = 0
    · simp only [hZ, Nat.cast_zero, Real.log_zero]
      positivity
    · have hZpos : 0 < (Z : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hZ
      simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hZpos hZcube
  have hlogZnonneg : 0 ≤ 1 + Real.log (Z : ℝ) :=
    add_nonneg zero_le_one (Real.log_natCast_nonneg Z)
  have hlogZupper : 1 + Real.log (Z : ℝ) ≤ 4 * Real.log x := by
    linarith only [hZlog, hlogone]
  have hlogPower : ((Real.log x) ^ E) ^ (2 : ℕ) = (Real.log x) ^ (2 * E) := by
    simpa only [Nat.cast_ofNat, mul_comm] using
      (Real.rpow_mul_natCast hlogpos.le E 2).symm
  let A : ℝ := C ^ 2 * (Real.log x) ^ (2 * E)
  have hA : 0 ≤ A := mul_nonneg hCpow (Real.rpow_nonneg hlogpos.le _)
  have hpoint : ∀ n ∈ α.support,
      ‖α n‖ ^ 2 ≤ A * (n.divisors.card : ℝ) ^ (2 * d) := by
    intro n hn
    have hdivisorPower : ((n.divisors.card : ℝ) ^ d) ^ (2 : ℕ) =
        (n.divisors.card : ℝ) ^ (2 * d) := by
      rw [← pow_mul, Nat.mul_comm d 2]
    calc
      ‖α n‖ ^ 2 ≤
          (C * (n.divisors.card : ℝ) ^ d * (Real.log x) ^ E) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hα n hn).2.2 2
      _ = A * (n.divisors.card : ℝ) ^ (2 * d) := by
        rw [mul_pow, mul_pow, hdivisorPower, hlogPower]
        dsimp only [A]
        ring
  calc
    (∑ n ∈ α.support, ‖α n‖ ^ 2) ≤
        ∑ n ∈ α.support, A * (n.divisors.card : ℝ) ^ (2 * d) :=
      Finset.sum_le_sum hpoint
    _ = A * ∑ n ∈ α.support, (n.divisors.card : ℝ) ^ (2 * d) := by
      rw [Finset.mul_sum]
    _ ≤ A * ∑ n ∈ Finset.Icc 1 Z, (n.divisors.card : ℝ) ^ (2 * d) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsupport
          (fun n _ _ => pow_nonneg (Nat.cast_nonneg _) _)) hA
    _ ≤ A * ((Z : ℝ) * (1 + Real.log (Z : ℝ)) ^ L) :=
      mul_le_mul_of_nonneg_left
        (sum_card_divisors_pow_le_mul_log_pow (2 * d) Z) hA
    _ ≤ A * ((T * M) * (4 * Real.log x) ^ L) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hZfloor (pow_le_pow_left₀ hlogZnonneg hlogZupper L)
          (pow_nonneg hlogZnonneg L) (mul_pos hT hM).le) hA
    _ = (C ^ 2 * T * (4 : ℝ) ^ L) * M * (Real.log x) ^ (2 * E + (L : ℝ)) := by
      simp only [A, mul_pow, Real.rpow_add hlogpos, Real.rpow_natCast]
      ring
    _ ≤ (C ^ 2 * T * (4 : ℝ) ^ L + 1) * M *
        (Real.log x) ^ (2 * E + (L : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hlogpos.le _)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hM.le

open Classical in
theorem opening_padded_truncation
    (d : ℕ) (Eβ κ Bβ ε A : ℝ)
    (hκ : 0 ≤ κ) (hBβ : 0 ≤ Bβ) (hε : 0 < ε) (hA : 0 ≤ A) :
    let γ : ℝ := ((2 * d + 5 : ℕ) : ℝ) * κ
    let k : ℕ := Nat.ceil ((A + γ + 2) / ε)
    A + γ + 2 ≤ ε * (k : ℝ) ∧
    ∀ (c₀ T L Eψ : ℝ), 0 < c₀ → c₀ ≤ T → 0 ≤ L →
      ∀ᶠ x : ℝ in Filter.atTop,
        ∀ (S : Finset (ℕ × ℕ)) (β : ℕ →₀ ℂ)
          (c : ℕ × ℕ → ℂ) (N : ℕ) (M Q R : ℝ),
          0 < M → 0 < Q → 0 < R →
          β.support ⊆ Finset.Icc 1 N → (N : ℝ) ≤ x ^ κ →
          (∀ n ∈ β.support,
            ‖β n‖ ≤ Bβ * ((Nat.divisors n).card : ℝ) ^ d * (Real.log x) ^ Eβ) →
          (∀ p ∈ S, ‖c p‖ ≤ 1) →
          (∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 ∧
            Q ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * Q ∧
            R ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * R ∧
            (p.1 : ℝ) ≤ x ^ κ ∧ (p.2 : ℝ) ≤ x ^ κ) →
          ∀ (a b₁ b₂ : ℕ),
            (∀ p ∈ S, Nat.Coprime (a * b₁ * b₂) (p.1 * p.2)) →
          ∀ (ψ : ℝ → ℝ), ContDiff ℝ ∞ ψ →
            Function.support ψ ⊆ Set.Icc c₀ T →
            (∀ t : ℝ,
              ‖ψ t‖ ≤ L * (Real.log x) ^ Eψ ∧
              ‖iteratedDeriv (k + 2) ψ t‖ ≤ L * (Real.log x) ^ Eψ) →
            4 * x ^ ε < M →
            let sm : Finset ℕ := Finset.Icc 1 ⌊T * M⌋₊
            let w : ℕ → ℝ := fun n => ψ ((n : ℝ) / M)
            let P : ℕ → ℕ → ℕ → ℕ := fun r q₁ q₂ => r * Nat.lcm q₁ q₂
            let H : ℕ → ℕ → ℕ → ℝ := fun _ q₁ q₂ =>
              x ^ ε * R * Q ^ 2 / ((Nat.gcd q₁ q₂ : ℝ) * M)
            let B : ℕ → ℕ → ℕ → ℝ := fun r q₁ q₂ =>
              if H r q₁ q₂ < 1 then 1 / 2
              else ((2 ^ (Nat.log 2 ⌊H r q₁ q₂⌋₊ + 1) - 1 : ℕ) : ℝ)
            let J : ℕ → ℕ → ℕ → Finset ℤ := fun r q₁ q₂ =>
              (Finset.Icc (-⌊B r q₁ q₂⌋) ⌊B r q₁ q₂⌋).filter (fun h => h ≠ 0)
            let Vℤ : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun r q₁ q₂ n₁ n₂ =>
              if n₁ = n₂ then (mixedFiberMass sm w q₁ q₂ r a b₁ b₂ n₁ n₂ : ℂ)
              else mixedFiberFourierCoefficient sm w q₁ q₂ r a b₁ b₂ n₁ n₂ 0 +
                ∑ h ∈ J r q₁ q₂,
                  mixedFiberFourierCoefficient sm w q₁ q₂ r a b₁ b₂ n₁ n₂
                    ((h : ZMod (P r q₁ q₂)).val)
            ‖mixedCorrelation sm w S β c a b₁ b₂ -
                (∑ r ∈ S.image Prod.snd,
                  ∑ p₁ ∈ S.filter (fun p => p.2 = r),
                    ∑ p₂ ∈ S.filter (fun p => p.2 = r),
                      c p₁ * star (c p₂) *
                        ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                          β n₁ * star (β n₂) * Vℤ r p₁.1 p₂.1 n₁ n₂)‖ ≤
              x ^ (-A) := by
  intro γ k
  have hkpos : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hk : A + γ + 2 ≤ ε * (k : ℝ) := by
    simpa only [mul_comm] using
      (div_le_iff₀ hε).mp ((Nat.ceil_eq_iff (Nat.ne_of_gt hkpos)).mp rfl).2
  refine ⟨hk, ?_⟩
  intro c₀ T L Eψ hc₀ hcT hL
  have hT : 0 ≤ T := hc₀.le.trans hcT
  let K₀ : ℝ := (2 : ℝ) ^ (5 * k + 4) * T * L
  have hK₀ : 0 ≤ K₀ := by positivity
  have hsmall :=
    ((isLittleO_log_rpow_rpow_atTop Eψ zero_lt_one).const_mul_left K₀).eventuallyLE
  filter_upwards [mixedCorrelation_outer_coefficient_mass_eventually_le_rpow
    d Eβ κ Bβ 1 hκ hBβ zero_lt_one, hsmall,
    Filter.eventually_ge_atTop (Real.exp 1)] with x hmass hsmall hx
  intro S β c N M Q R hM hQ hR hβ hN henv hc hS a b₁ b₂ hprim ψ hψ
    hsupport hbound hshort sm w P H B J Vℤ
  have hx₀ : 0 < x := (Real.exp_pos 1).trans_le hx
  have hx₁ : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx
  have hlog : 0 ≤ (Real.log x) ^ Eψ := Real.rpow_nonneg (Real.log_nonneg hx₁) Eψ
  have hLx : 0 ≤ L * (Real.log x) ^ Eψ := mul_nonneg hL hlog
  have hconstant : K₀ * (Real.log x) ^ Eψ ≤ x := by
    simpa only [Real.rpow_one, Real.norm_of_nonneg (mul_nonneg hK₀ hlog),
      Real.norm_of_nonneg hx₀.le] using hsmall
  have houter := hmass S β c N hβ hN henv hc (fun p hp => by
    obtain ⟨hq, hr, _, _, _, _, _, hqx, hrx⟩ := hS p hp
    exact ⟨hq, hr, hqx, hrx⟩)
  let δ : ℝ := x ^ (1 - (k : ℝ) * ε)
  have hδ : 0 ≤ δ := Real.rpow_nonneg hx₀.le _
  let ψℂ : ℝ → ℂ := fun t => (ψ t : ℂ)
  have hψℂ : ContDiff ℝ ∞ ψℂ := Complex.ofRealCLM.contDiff.comp hψ
  have hsℂ : Function.support ψℂ ⊆ Set.Icc (-T) T :=
    ((Function.support_comp_subset (g := Complex.ofReal) Complex.ofReal_zero ψ).trans
      hsupport).trans (Set.Icc_subset_Icc_left ((neg_nonpos.mpr hT).trans hc₀.le))
  have hbℂ (t : ℝ) :
      ‖ψℂ t‖ ≤ L * (Real.log x) ^ Eψ ∧
        ‖iteratedDeriv (k + 2) ψℂ t‖ ≤ L * (Real.log x) ^ Eψ := by
    refine ⟨by simpa only [ψℂ, Complex.norm_real] using (hbound t).1, ?_⟩
    have he : ‖iteratedDeriv (k + 2) ψℂ t‖ = ‖iteratedDeriv (k + 2) ψ t‖ := by
      simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, ψℂ,
        Function.comp_def, Complex.ofRealLI_apply] using
        Complex.ofRealLI.norm_iteratedFDeriv_comp_left
          (x := t) (i := k + 2) hψ.contDiffAt (by simp)
    exact he.trans_le (hbound t).2
  have hlocal (r : ℕ)
      (p₁ : ℕ × ℕ) (hp₁ : p₁ ∈ S.filter (fun p => p.2 = r))
      (p₂ : ℕ × ℕ) (hp₂ : p₂ ∈ S.filter (fun p => p.2 = r)) :
      0 ≤ B r p₁.1 p₂.1 ∧
      (1 ≤ H r p₁.1 p₂.1 → 2 * B r p₁.1 p₂.1 < (P r p₁.1 p₂.1 : ℝ)) ∧
      (2 : ℝ) ^ (k + 4) * T * (L * (Real.log x) ^ Eψ) /
        (1 + (M / (P r p₁.1 p₂.1 : ℝ)) * B r p₁.1 p₂.1) ^ k ≤ δ := by
    obtain ⟨hp₁S, hp₁r⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hp₂S, _⟩ := Finset.mem_filter.mp hp₂
    obtain ⟨hq₁, hr₁, _, hlo₁, hhi₁, hrl, hru, _, _⟩ := hS p₁ hp₁S
    obtain ⟨hq₂, _, _, hlo₂, hhi₂, _, _, _, _⟩ := hS p₂ hp₂S
    have hr : 0 < r := by simpa only [hp₁r] using hr₁
    have hrange : R ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2 * R := by
      simpa only [hp₁r] using And.intro hrl hru
    have : NeZero p₁.1 := NeZero.of_pos hq₁
    have : NeZero p₂.1 := NeZero.of_pos hq₂
    have : NeZero r := NeZero.of_pos hr
    have hg : 0 < (Nat.gcd p₁.1 p₂.1 : ℝ) := by
      exact_mod_cast Nat.gcd_pos_of_pos_left p₂.1 hq₁
    have hP : 0 < (P r p₁.1 p₂.1 : ℝ) := by
      exact_mod_cast Nat.mul_pos hr (Nat.lcm_pos hq₁ hq₂)
    obtain ⟨_, hPlow, _, hcut, _, _⟩ := mixedPeriod_dyadic_common_cutoff
      p₁.1 p₂.1 r Q R x ε M hQ hR hx₁ hM ⟨hlo₁, hhi₁⟩ ⟨hlo₂, hhi₂⟩ hrange
    have hB : 0 ≤ B r p₁.1 p₂.1 ∧
        H r p₁.1 p₂.1 / 2 ≤ B r p₁.1 p₂.1 ∧
        (1 ≤ H r p₁.1 p₂.1 → B r p₁.1 p₂.1 < 2 * H r p₁.1 p₂.1) := by
      by_cases hh : H r p₁.1 p₂.1 < 1
      · simp only [B, ite_eq_left hh]
        exact ⟨by norm_num, by linarith only [hh], fun hh' => by linarith only [hh, hh']⟩
      · have hb := padded_dyadic_cutoff_bounds (H r p₁.1 p₂.1) (le_of_not_gt hh)
        refine ⟨?_, ?_, ?_⟩
        · simp only [B, ite_eq_right hh]
          exact Nat.cast_nonneg _
        · simpa only [B, ite_eq_right hh] using hb.2.2.2.1
        · intro _
          simpa only [B, ite_eq_right hh] using hb.2.2.2.2.1
    have hfour : 4 * H r p₁.1 p₂.1 < (P r p₁.1 p₂.1 : ℝ) := by
      have hD : 0 < R * Q ^ 2 / (Nat.gcd p₁.1 p₂.1 : ℝ) := by positivity
      calc
        4 * H r p₁.1 p₂.1 =
            (4 * x ^ ε / M) * (R * Q ^ 2 / (Nat.gcd p₁.1 p₂.1 : ℝ)) := by
          dsimp only [H]
          field_simp [hg.ne', hM.ne']
        _ < R * Q ^ 2 / (Nat.gcd p₁.1 p₂.1 : ℝ) := by
          simpa only [one_mul] using
            mul_lt_mul_of_pos_right ((div_lt_one hM).mpr hshort) hD
        _ ≤ (P r p₁.1 p₂.1 : ℝ) := hPlow
    have hcutB : x ^ ε / 16 ≤ (M / (P r p₁.1 p₂.1 : ℝ)) * B r p₁.1 p₂.1 := by
      have hh : (M / (P r p₁.1 p₂.1 : ℝ)) * H r p₁.1 p₂.1 / 2 ≤
          (M / (P r p₁.1 p₂.1 : ℝ)) * B r p₁.1 p₂.1 := by
        simpa only [mul_div_assoc] using
          mul_le_mul_of_nonneg_left hB.2.1 (div_pos hM hP).le
      linarith only [hcut, hh]
    refine ⟨hB.1, fun hh => by linarith only [hB.2.2 hh, hfour], ?_⟩
    have hbase : 0 < x ^ ε / 16 := by positivity
    have hden : (x ^ ε / 16) ^ k ≤
        (1 + (M / (P r p₁.1 p₂.1 : ℝ)) * B r p₁.1 p₂.1) ^ k :=
      pow_le_pow_left₀ hbase.le (by linarith only [hcutB]) k
    have hpower : (2 : ℝ) ^ (k + 4) * (16 : ℝ) ^ k =
        (2 : ℝ) ^ (5 * k + 4) := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul, ← pow_add]
      congr 1
      omega
    have hXpow : ((x ^ ε) ^ k)⁻¹ = x ^ (-((k : ℝ) * ε)) := by
      rw [Real.rpow_neg hx₀.le, mul_comm (k : ℝ) ε,
        Real.rpow_mul_natCast hx₀.le ε k]
    calc
      _ ≤ (2 : ℝ) ^ (k + 4) * T * (L * (Real.log x) ^ Eψ) / (x ^ ε / 16) ^ k :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hbase k) hden
      _ = ((2 : ℝ) ^ (k + 4) * (16 : ℝ) ^ k) * T *
          (L * (Real.log x) ^ Eψ) * ((x ^ ε) ^ k)⁻¹ := by
        rw [div_pow, div_div_eq_mul_div, div_eq_mul_inv]
        ring
      _ = (K₀ * (Real.log x) ^ Eψ) * x ^ (-((k : ℝ) * ε)) := by
        rw [hpower, hXpow]
        simp only [K₀, mul_assoc]
      _ ≤ x * x ^ (-((k : ℝ) * ε)) :=
        mul_le_mul_of_nonneg_right hconstant (Real.rpow_nonneg hx₀.le _)
      _ = δ := by
        simpa only [δ, sub_eq_add_neg, Real.rpow_one] using
          (Real.rpow_add hx₀ 1 (-((k : ℝ) * ε))).symm
  have hE := positiveCompactProfile_nat_boundary_error_zero c₀ T M hc₀ hcT hM ψ hsupport
  dsimp only at hE
  have htrunc := mixedCorrelation_centered_smooth_truncation k sm w S β c a b₁ b₂
    T (L * (Real.log x) ^ Eψ) M 0 B hT hLx hM ψℂ hψℂ hsℂ hbℂ
    (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1, (hS p hp).2.2.1⟩) hprim
    (fun r _ p₁ hp₁ p₂ hp₂ => (hlocal r p₁ hp₁ p₂ hp₂).1)
  dsimp only at htrunc
  simp only [ψℂ, sub_zero, zero_sub, zero_add, ← neg_mul, sm, w,
    hE, mul_zero, add_zero] at htrunc
  have hresult := htrunc.trans (show _ ≤ x ^ (-A) from by
    calc
      _ ≤ ∑ r ∈ S.image Prod.snd,
          ∑ p₁ ∈ S.filter (fun p => p.2 = r),
            ∑ p₂ ∈ S.filter (fun p => p.2 = r),
              ‖c p₁‖ * ‖c p₂‖ *
                ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                  ‖β n₁‖ * ‖β n₂‖ * δ := by
        gcongr with r hr p₁ hp₁ p₂ hp₂ n₁ hn₁ n₂ hn₂
        split_ifs
        · exact (hlocal r p₁ hp₁ p₂ hp₂).2.2
        · exact hδ
      _ = δ * (∑ r ∈ S.image Prod.snd,
          ∑ p₁ ∈ S.filter (fun p => p.2 = r),
            ∑ p₂ ∈ S.filter (fun p => p.2 = r),
              ‖c p₁‖ * ‖c p₂‖ *
                ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                  ‖β n₁‖ * ‖β n₂‖) := by
        simp only [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
      _ ≤ δ * x ^ (γ + 1) := mul_le_mul_of_nonneg_left houter hδ
      _ = x ^ (γ + 2 - (k : ℝ) * ε) := by
        dsimp only [δ]
        rw [← Real.rpow_add hx₀]
        congr 1
        ring
      _ ≤ x ^ (-A) := Real.rpow_le_rpow_of_exponent_le hx₁ (by nlinarith only [hk]))
  refine (le_of_eq ?_).trans hresult
  apply congrArg (fun z : ℂ => ‖mixedCorrelation sm w S β c a b₁ b₂ - z‖)
  refine Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun p₁ hp₁ =>
      Finset.sum_congr rfl fun p₂ hp₂ => ?_
  apply congrArg (fun z : ℂ => c p₁ * star (c p₂) * z)
  refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
  apply congrArg (fun z : ℂ => β n₁ * star (β n₂) * z)
  by_cases hn : n₁ = n₂
  · simp only [Vℤ, ite_eq_left hn]
    rfl
  · simp only [Vℤ, ite_eq_right hn]
    apply congrArg (fun z : ℂ =>
      mixedFiberFourierCoefficient sm w p₁.1 p₂.1 r a b₁ b₂ n₁ n₂ 0 + z)
    have hq₁ := (hS p₁ (Finset.mem_filter.mp hp₁).1).1
    have hq₂ := (hS p₂ (Finset.mem_filter.mp hp₂).1).1
    have hrpos : 0 < r := by
      simpa only [(Finset.mem_filter.mp hp₁).2] using
        (hS p₁ (Finset.mem_filter.mp hp₁).1).2.1
    have : NeZero (P r p₁.1 p₂.1) :=
      NeZero.of_pos (Nat.mul_pos hrpos (Nat.lcm_pos hq₁ hq₂))
    have he := centered_residue_sum_eq_signed (P r p₁.1 p₂.1)
      (B r p₁.1 p₂.1) (hlocal r p₁ hp₁ p₂ hp₂).1
      (fun h => mixedFiberFourierCoefficient sm w p₁.1 p₂.1 r a b₁ b₂ n₁ n₂ h)
    by_cases hh : H r p₁.1 p₂.1 < 1
    · have hJ : J r p₁.1 p₂.1 = ∅ := by
        norm_num [J, B, hh]
      have he' := he.1
      have hJ' := hJ
      dsimp only [J] at hJ'
      simpa only [hJ, hJ', Finset.filter_empty, Finset.sum_empty] using he'.symm
    · exact (he.2 ((hlocal r p₁ hp₁ p₂ hp₂).2.1 (le_of_not_gt hh))).symm
end

-- PrimeGaps186.lean 93799 .. 94023
section
open scoped ContDiff
open Classical in
theorem opening_selector_target_window (C x ε Q H κ : ℝ) (g : ℕ)
    (hC : 1 ≤ C) (hx : 1 ≤ x) (hε : 0 ≤ ε) (hQ : 0 < Q) (hH : 1 ≤ H)
    (hg : 0 < g) (hthreshold : C ^ 2 ≤ x ^ κ)
    (hlower : (g : ℝ) / C ^ 2 * x ^ κ ≤ x ^ (-5 * ε) * Q / H) :
    1 ≤ x ^ (-5 * ε) * Q / H ∧ x ^ (-5 * ε) * Q / H ≤ Q := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hgpos : 0 < (g : ℝ) := by exact_mod_cast hg
  have hHpos : 0 < H := zero_lt_one.trans_le hH
  constructor
  · calc
      (1 : ℝ) ≤ g := by exact_mod_cast Nat.succ_le_of_lt hg
      _ = (g : ℝ) / C ^ 2 * C ^ 2 := by rw [div_mul_cancel₀ _ (pow_ne_zero _ hCpos.ne')]
      _ ≤ (g : ℝ) / C ^ 2 * x ^ κ :=
        mul_le_mul_of_nonneg_left hthreshold (div_pos hgpos (pow_pos hCpos 2)).le
      _ ≤ x ^ (-5 * ε) * Q / H := hlower
  · apply (div_le_iff₀ hHpos).2
    calc
      x ^ (-5 * ε) * Q ≤ Q :=
        mul_le_of_le_one_left hQ.le
          (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith only [hε]))
      _ ≤ Q * H := le_mul_of_one_le_right hQ.le hH

open Classical in
theorem opening_dense_quotient_selector (Y : Set.Ici (1 : ℝ)) (Q X : ℝ)
    (hQ : 0 < Q) (hX : 1 ≤ X) (hXQ : X ≤ Q) (g q : ℕ)
    (hg : 0 < g) (hgq : g ∣ q) (hqlo : Q ≤ (q : ℝ))
    (hqhi : (q : ℝ) ≤ 2 * Q)
    (hdense : Nonempty (DenseDivisibilityWitness Y 1 q)) :
    ∃ u : ℕ, let v := (q / g) / u
      0 < u ∧ 0 < v ∧ u ∣ q / g ∧ g * u * v = q ∧
      X / ((g : ℝ) * (Y : ℝ)) ≤ (u : ℝ) ∧ (u : ℝ) ≤ X ∧
      Q / ((g : ℝ) * X) ≤ (v : ℝ) ∧
      (v : ℝ) ≤ 2 * Q * (Y : ℝ) / X := by
  have hgpos : 0 < (g : ℝ) := by exact_mod_cast hg
  have hgOne : (1 : ℝ) ≤ g := by exact_mod_cast Nat.succ_le_of_lt hg
  have hYpos : 0 < (Y : ℝ) := zero_lt_one.trans_le Y.property
  have hqpos : 0 < q := by exact_mod_cast hQ.trans_le hqlo
  have hnpos : 0 < q / g := Nat.div_pos (Nat.le_of_dvd hqpos hgq) hg
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  let Z : Set.Ici (1 : ℝ) := ⟨(g : ℝ) * (Y : ℝ),
    hgOne.trans (le_mul_of_one_le_right hgpos.le Y.property)⟩
  have hquot := single_dense_div (Z := Z)
    hdense hg hgq (le_refl ((g : ℝ) * (Y : ℝ)))
  obtain ⟨u, hu, hulo, huhi⟩ :
      ∃ u : ℕ, u ∣ q / g ∧ X / ((g : ℝ) * (Y : ℝ)) ≤ (u : ℝ) ∧
        (u : ℝ) ≤ X := by
    by_cases hXn : X ≤ (q / g : ℕ)
    · exact (single_dense_iff.mp hquot).2 X hX hXn
    · refine ⟨q / g, dvd_rfl, ?_, (lt_of_not_ge hXn).le⟩
      apply (div_le_iff₀ (mul_pos hgpos hYpos)).2
      calc
        X ≤ Q := hXQ
        _ ≤ (q : ℝ) := hqlo
        _ = (q / g : ℕ) * (g : ℝ) := by
          exact_mod_cast (Nat.div_mul_cancel hgq).symm
        _ ≤ ((q / g : ℕ) : ℝ) * ((g : ℝ) * (Y : ℝ)) := by
          simpa only [mul_assoc] using
            le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) hgpos.le) Y.property
  let v : ℕ := (q / g) / u
  have hupos : 0 < u := Nat.pos_of_dvd_of_pos hu hnpos
  have hvpos : 0 < v := Nat.div_pos (Nat.le_of_dvd hnpos hu) hupos
  have huv : u * v = q / g := by
    dsimp only [v]
    simpa only [Nat.mul_comm] using Nat.div_mul_cancel hu
  have hproduct : g * u * v = q := by
    rw [Nat.mul_assoc, huv, Nat.mul_comm]
    exact Nat.div_mul_cancel hgq
  have hreal : (g : ℝ) * (u : ℝ) * (v : ℝ) = (q : ℝ) := by
    exact_mod_cast hproduct
  have hvlo : Q / ((g : ℝ) * X) ≤ (v : ℝ) := by
    apply (div_le_iff₀ (mul_pos hgpos hXpos)).2
    calc
      Q ≤ (q : ℝ) := hqlo
      _ = (v : ℝ) * ((g : ℝ) * (u : ℝ)) := by rw [← hreal]; ring
      _ ≤ (v : ℝ) * ((g : ℝ) * X) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left huhi hgpos.le) (Nat.cast_nonneg v)
  have hvhi : (v : ℝ) ≤ 2 * Q * (Y : ℝ) / X := by
    apply (le_div_iff₀ hXpos).2
    calc
      (v : ℝ) * X ≤ (v : ℝ) * ((u : ℝ) * ((g : ℝ) * (Y : ℝ))) :=
        mul_le_mul_of_nonneg_left
          ((div_le_iff₀ (mul_pos hgpos hYpos)).1 hulo) (Nat.cast_nonneg v)
      _ = (q : ℝ) * (Y : ℝ) := by rw [← hreal]; ring
      _ ≤ (2 * Q) * (Y : ℝ) := mul_le_mul_of_nonneg_right hqhi hYpos.le
  exact ⟨u, hupos, hvpos, hu, hproduct, hulo, huhi, hvlo, hvhi⟩

open Classical in
theorem opening_coherent_dense_selector (Y : Set.Ici (1 : ℝ)) (Q : ℝ) (hQ : 0 < Q)
    (X : ℕ → ℝ) :
    ∃ u : ℕ → ℕ → ℕ, ∀ (g q : ℕ),
      0 < g → g ∣ q → Q ≤ (q : ℝ) → (q : ℝ) ≤ 2 * Q →
      Nonempty (DenseDivisibilityWitness Y 1 q) →
      1 ≤ X g → X g ≤ Q →
      let v := (q / g) / u g q
      0 < u g q ∧ 0 < v ∧ u g q ∣ q / g ∧ g * u g q * v = q ∧
      X g / ((g : ℝ) * (Y : ℝ)) ≤ (u g q : ℝ) ∧ (u g q : ℝ) ≤ X g ∧
      Q / ((g : ℝ) * X g) ≤ (v : ℝ) ∧
      (v : ℝ) ≤ 2 * Q * (Y : ℝ) / X g := by
  have hex (g q : ℕ) : ∃ u : ℕ,
      0 < g → g ∣ q → Q ≤ (q : ℝ) → (q : ℝ) ≤ 2 * Q →
      Nonempty (DenseDivisibilityWitness Y 1 q) →
      1 ≤ X g → X g ≤ Q →
      let v := (q / g) / u
      0 < u ∧ 0 < v ∧ u ∣ q / g ∧ g * u * v = q ∧
      X g / ((g : ℝ) * (Y : ℝ)) ≤ (u : ℝ) ∧ (u : ℝ) ≤ X g ∧
      Q / ((g : ℝ) * X g) ≤ (v : ℝ) ∧
      (v : ℝ) ≤ 2 * Q * (Y : ℝ) / X g := by
    by_cases h : 0 < g ∧ g ∣ q ∧ Q ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * Q ∧
        Nonempty (DenseDivisibilityWitness Y 1 q) ∧
        1 ≤ X g ∧ X g ≤ Q
    · obtain ⟨hg, hgq, hqlo, hqhi, hdense, hX, hXQ⟩ := h
      obtain ⟨u, hu⟩ := opening_dense_quotient_selector Y Q (X g) hQ hX hXQ g q
        hg hgq hqlo hqhi hdense
      exact ⟨u, fun _ _ _ _ _ _ _ => hu⟩
    · refine ⟨1, ?_⟩
      intro hg hgq hqlo hqhi hdense hX hXQ
      exact (h ⟨hg, hgq, hqlo, hqhi, hdense, hX, hXQ⟩).elim
  choose u hu using hex
  exact ⟨u, hu⟩

open Classical in
theorem opening_selected_dyadic_log_budget (x : ℝ) (hx : 1 ≤ x) (u : ℕ) (hu : 0 < u)
    (hux : (u : ℝ) ≤ x ^ 2) :
    Nat.log2 u ∈ Finset.range (⌊2 * Real.log x / Real.log 2⌋₊ + 1) ∧
    ((Finset.range (⌊2 * Real.log x / Real.log 2⌋₊ + 1)).card : ℝ) ≤
      2 * Real.log x / Real.log 2 + 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog : Real.log (u : ℝ) ≤ 2 * Real.log x := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by exact_mod_cast hu) hux
  have hindex : (Nat.log2 u : ℝ) ≤ 2 * Real.log x / Real.log 2 := by
    calc
      (Nat.log2 u : ℝ) ≤ Real.logb 2 (u : ℝ) := Real.log2_le_logb u
      _ ≤ 2 * Real.log x / Real.log 2 :=
        div_le_div_of_nonneg_right hlog hlog2.le
  refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hindex)), ?_⟩
  have harg : 0 ≤ 2 * Real.log x / Real.log 2 :=
    div_nonneg (mul_nonneg (by norm_num) hlogx) hlog2.le
  simpa only [Finset.card_range, Nat.cast_add, Nat.cast_one] using
    add_le_add_left (Nat.floor_le harg) 1

open Classical in
theorem opening_one_bin_geometry (x δ ε Q H U : ℝ) (g u v : ℕ)
    (hx : 1 ≤ x) (hQ : 0 < Q) (hH : 0 < H) (hU : 0 < U) (hg : 0 < g)
    (huLo : U ≤ (u : ℝ)) (huHi : (u : ℝ) ≤ 2 * U)
    (hqLo : Q ≤ (g : ℝ) * u * v) (hqHi : (g : ℝ) * u * v ≤ 2 * Q)
    (hSelectedLo : (x ^ (-5 * ε) * Q / H) / ((g : ℝ) * x ^ δ) ≤ (u : ℝ))
    (hSelectedHi : (u : ℝ) ≤ x ^ (-5 * ε) * Q / H) :
    let V : ℝ := Q / ((g : ℝ) * U)
    0 < U ∧ 0 < V ∧ U * V = Q / (g : ℝ) ∧
    U ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * U ∧
    V / 2 ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * V ∧
    x ^ (-δ - 5 * ε) * Q / ((g : ℝ) * H) ≤ 2 * U ∧
    U ≤ x ^ (-5 * ε) * Q / H ∧
    x ^ (5 * ε) * H / (g : ℝ) ≤ V ∧
    V ≤ 2 * x ^ (δ + 5 * ε) * H := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hgpos : 0 < (g : ℝ) := by exact_mod_cast hg
  have hgu : 0 < (g : ℝ) * U := mul_pos hgpos hU
  have hp (a : ℝ) : 0 < x ^ a := Real.rpow_pos_of_pos hxpos a
  let X : ℝ := x ^ (-5 * ε) * Q / H
  have hXpos : 0 < X := by dsimp only [X]; positivity
  have hUX : U ≤ X := huLo.trans hSelectedHi
  intro V
  have hVpos : 0 < V := div_pos hQ hgu
  have hProduct : ((g : ℝ) * U) * V = Q := by
    dsimp only [V]
    rw [mul_div_cancel₀ _ hgu.ne']
  have hUV : U * V = Q / (g : ℝ) := by
    apply (eq_div_iff hgpos.ne').2
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hProduct
  have hvLower : V / 2 ≤ (v : ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    refine le_of_mul_le_mul_left ?_ hgu
    calc
      ((g : ℝ) * U) * V = Q := hProduct
      _ ≤ (g : ℝ) * u * v := hqLo
      _ ≤ ((g : ℝ) * (2 * U)) * v :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left huHi hgpos.le) (Nat.cast_nonneg v)
      _ = ((g : ℝ) * U) * ((v : ℝ) * 2) := by ring
  have hvUpper : (v : ℝ) ≤ 2 * V := by
    refine le_of_mul_le_mul_left ?_ hgu
    calc
      ((g : ℝ) * U) * v ≤ (g : ℝ) * u * v :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left huLo hgpos.le) (Nat.cast_nonneg v)
      _ ≤ 2 * Q := hqHi
      _ = ((g : ℝ) * U) * (2 * V) := by rw [← hProduct]; ring
  have hUIdentity : X / ((g : ℝ) * x ^ δ) =
      x ^ (-δ - 5 * ε) * Q / ((g : ℝ) * H) := by
    dsimp only [X]
    rw [show -δ - 5 * ε = (-5 * ε) - δ by ring, Real.rpow_sub hxpos]
    field_simp [hgpos.ne', hH.ne', (hp δ).ne']
  have hVLowIdentity : Q / ((g : ℝ) * X) =
      x ^ (5 * ε) * H / (g : ℝ) := by
    dsimp only [X]
    rw [show -5 * ε = -(5 * ε) by ring, Real.rpow_neg hxpos.le]
    field_simp [hgpos.ne', hQ.ne', hH.ne', (hp (5 * ε)).ne']
  have hVHighIdentity : 2 * Q * x ^ δ / X = 2 * x ^ (δ + 5 * ε) * H := by
    dsimp only [X]
    rw [Real.rpow_add hxpos, show -5 * ε = -(5 * ε) by ring,
      Real.rpow_neg hxpos.le]
    field_simp [hQ.ne', hH.ne', (hp (5 * ε)).ne']
  have hSourceVLower : x ^ (5 * ε) * H / (g : ℝ) ≤ V := by
    rw [← hVLowIdentity]
    exact div_le_div_of_nonneg_left hQ.le hgu
      (mul_le_mul_of_nonneg_left hUX hgpos.le)
  have hSourceVUpper : V ≤ 2 * x ^ (δ + 5 * ε) * H := by
    rw [← hVHighIdentity]
    apply (le_div_iff₀ hXpos).2
    calc
      V * X ≤ V * ((u : ℝ) * ((g : ℝ) * x ^ δ)) :=
        mul_le_mul_of_nonneg_left
          ((div_le_iff₀ (mul_pos hgpos (hp δ))).1 hSelectedLo) hVpos.le
      _ ≤ V * ((2 * U) * ((g : ℝ) * x ^ δ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right huHi (mul_pos hgpos (hp δ)).le) hVpos.le
      _ = 2 * Q * x ^ δ := by rw [← hProduct]; ring
  exact ⟨hU, hVpos, hUV, huLo, huHi, hvLower, hvUpper,
    (by rw [← hUIdentity]; exact hSelectedLo.trans huHi), hUX,
    hSourceVLower, hSourceVUpper⟩
end

-- PrimeGaps186.lean 94261 .. 94277
section
open scoped ContDiff
open Classical in
theorem opening_harmonic_log (x : ℝ) (hx : Real.exp 1 ≤ x) (Q : ℕ)
    (hQ : (Q : ℝ) ≤ x ^ 2) :
    (harmonic Q : ℝ) ≤ 3 * Real.log x := by
  have hlog : 1 ≤ Real.log x := by
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) hx
  by_cases hQzero : Q = 0
  · subst Q
    simpa using (show (0 : ℝ) ≤ 3 * Real.log x by linarith only [hlog])
  · have hlogQ : Real.log (Q : ℝ) ≤ 2 * Real.log x := by
      calc
        _ ≤ Real.log (x ^ 2) :=
          Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hQzero)) hQ
        _ = _ := by rw [Real.log_pow]; norm_num
    exact (harmonic_le_one_add_log Q).trans (by linarith only [hlog, hlogQ])
end

-- PrimeGaps186.lean 94388 .. 95114
section
open scoped ContDiff
open Classical in
theorem opening_frequency_cutoff_power_bounds (x ε M R Q : ℝ) (g : ℕ)
    (hx : 2 ≤ x) (hε : ε ≤ 1) (hM : 1 ≤ M)
    (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hRupper : R ≤ x) (hQupper : Q ≤ x)
    (hg : 0 < g) :
    x ^ ε * R * Q ^ 2 / ((g : ℝ) * M) ≤ x ^ 4 ∧ 2 * Q ≤ x ^ 2 := by
  have hxone : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hx
  have hxnonneg : 0 ≤ x := zero_le_one.trans hxone
  have hden : 1 ≤ (g : ℝ) * M :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hg) hM
  have hpower : x ^ ε ≤ x := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hxone hε
  constructor
  · calc
      _ ≤ x ^ ε * R * Q ^ 2 := div_le_self (by positivity) hden
      _ ≤ x * x * x ^ 2 := mul_le_mul
        (mul_le_mul hpower hRupper hR hxnonneg)
        (pow_le_pow_left₀ hQ hQupper 2) (sq_nonneg Q) (mul_nonneg hxnonneg hxnonneg)
      _ = x ^ 4 := by ring
  · calc
      2 * Q ≤ 2 * x := mul_le_mul_of_nonneg_left hQupper (by norm_num)
      _ ≤ x * x := mul_le_mul_of_nonneg_right hx hxnonneg
      _ = x ^ 2 := (pow_two x).symm

open Classical in
theorem opening_padded_window (H : ℝ) :
    let k : ℕ := if H < 1 then 0 else Nat.log 2 ⌊H⌋₊ + 1
    let B : ℝ := if H < 1 then 1 / 2 else ((2 ^ (Nat.log 2 ⌊H⌋₊ + 1) - 1 : ℕ) : ℝ)
    (Finset.Icc (-⌊B⌋) ⌊B⌋).filter (fun h : ℤ => h ≠ 0) =
      (Finset.Ioo (-((2 : ℤ) ^ k)) ((2 : ℤ) ^ k)).erase 0 := by
  intro k B
  by_cases hH : H < 1
  · norm_num [k, B, hH, Int.Ioo_eq_finset_map]
  · have hp : 0 < (2 : ℕ) ^ (Nat.log 2 ⌊H⌋₊ + 1) := pow_pos (by decide) _
    have hb : ⌊B⌋ = (2 : ℤ) ^ k - 1 := by
      dsimp only [B, k]
      simp only [ite_eq_right hH]
      rw [Int.floor_natCast, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hp.ne'),
        Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [hb]
    ext z
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase, Finset.mem_Ioo]
    omega

open Classical in
theorem opening_padded_count (x H : ℝ) (hx : Real.exp 1 ≤ x) (hH : H ≤ x ^ (4 : ℝ)) :
    let k : ℕ := if H < 1 then 0 else Nat.log 2 ⌊H⌋₊ + 1
    (k : ℝ) ≤ (2 + 4 / Real.log 2) * Real.log x := by
  intro k
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hlog : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hh : H < 1
  · simp only [k, ite_eq_left hh, Nat.cast_zero]
    positivity
  · have hh1 : 1 ≤ H := le_of_not_gt hh
    have hcount := (padded_dyadic_cutoff_bounds H hh1).2.2.2.2.2.1
    have hlogs : Real.log H ≤ 4 * Real.log x := by
      simpa only [Real.log_rpow hx0] using
        Real.log_le_log (zero_lt_one.trans_le hh1) hH
    dsimp only [k]
    rw [ite_eq_right hh]
    calc
      ((Nat.log 2 ⌊H⌋₊ + 1 : ℕ) : ℝ) ≤ 1 + Real.log H / Real.log 2 := hcount
      _ ≤ 1 + (4 * Real.log x) / Real.log 2 :=
        add_le_add_right (div_le_div_of_nonneg_right hlogs htwo.le) 1
      _ ≤ 2 * Real.log x + (4 * Real.log x) / Real.log 2 := by linarith only [hlog]
      _ = (2 + 4 / Real.log 2) * Real.log x := by ring

open Classical in
theorem opening_summed_bands (x ε K D TN M N R : ℝ)
    (hx : Real.exp 1 ≤ x) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hTN : 0 ≤ TN) (hM : 0 ≤ M) (hN : 0 ≤ N) (hR : 0 < R)
    (G : Finset ℕ) (Q L : ℕ) (bins : ℕ → Finset ℕ) (k : ℕ → ℕ)
    (F : ℕ → ℤ → ℕ → ℕ → Bool → ℂ)
    (hG : ∀ g ∈ G, 0 < g ∧ g ≤ Q)
    (hQ : (Q : ℝ) ≤ x ^ 2) (hL : (L : ℝ) ≤ TN * N / R)
    (hbins : ∀ g ∈ G, ((bins g).card : ℝ) ≤ D * Real.log x)
    (hk : ∀ g ∈ G, (k g : ℝ) ≤ D * Real.log x)
    (hF : ∀ g ∈ G, ∀ ℓ ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ)).erase 0,
      ∀ i ∈ bins g, ∀ j ∈ Finset.range (k g), ∀ b : Bool,
        ‖F g ℓ i j b‖ ≤ K * M * N * (Int.gcd (g : ℤ) ℓ : ℝ) /
          (g : ℝ) * x ^ (-3 * ε / 2)) :
    (∑ g ∈ G, ∑ ℓ ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ)).erase 0,
      ∑ i ∈ bins g, ∑ j ∈ Finset.range (k g),
        (‖F g ℓ i j false‖ + ‖F g ℓ i j true‖)) ≤
      36 * K * D ^ 2 * TN * (M * N ^ 2 / R) *
        (Real.log x) ^ 4 * x ^ (-3 * ε / 2) := by
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hlog : 0 ≤ Real.log x :=
    (show (0 : ℝ) ≤ 1 by norm_num).trans ((Real.le_log_iff_exp_le hx0).mpr hx)
  let P : ℝ := K * M * N * x ^ (-3 * ε / 2)
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hpoint (g : ℕ) (hg : g ∈ G) (ℓ : ℤ)
      (hℓ : ℓ ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ)).erase 0) :
      (∑ i ∈ bins g, ∑ j ∈ Finset.range (k g),
        (‖F g ℓ i j false‖ + ‖F g ℓ i j true‖)) ≤
        2 * P * (D * Real.log x) ^ 2 *
          ((Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ)) := by
    have hg0 : (0 : ℝ) < g := Nat.cast_pos.mpr (hG g hg).1
    have hgcd : 0 ≤ (Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ) := by positivity
    have hcard : ((bins g).card : ℝ) * (k g : ℝ) ≤ (D * Real.log x) ^ 2 := by
      simpa only [pow_two] using mul_le_mul (hbins g hg) (hk g hg)
        (Nat.cast_nonneg _) (mul_nonneg hD hlog)
    calc
      _ ≤ ∑ _i ∈ bins g, ∑ _j ∈ Finset.range (k g),
          2 * P * ((Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ)) := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        have hfalse := hF g hg ℓ hℓ i hi j hj false
        have htrue := hF g hg ℓ hℓ i hi j hj true
        calc
          _ ≤ 2 * (K * M * N * (Int.gcd (g : ℤ) ℓ : ℝ) /
              (g : ℝ) * x ^ (-3 * ε / 2)) := by linarith
          _ = _ := by dsimp only [P]; ring
      _ = (((bins g).card : ℝ) * (k g : ℝ)) *
          (2 * P * ((Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ))) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      _ ≤ (D * Real.log x) ^ 2 *
          (2 * P * ((Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  have hsum := opening_gcd_average G Q L hG
  have hharm := opening_harmonic_log x hx Q hQ
  have hHarmonicNonneg : 0 ≤ (harmonic Q : ℝ) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    exact Finset.sum_nonneg fun _ _ => by positivity
  have hharmsq : (harmonic Q : ℝ) ^ 2 ≤ (3 * Real.log x) ^ 2 :=
    (sq_le_sq₀ hHarmonicNonneg (mul_nonneg (by norm_num) hlog)).mpr hharm
  calc
    _ ≤ ∑ g ∈ G, ∑ ℓ ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ)).erase 0,
        2 * P * (D * Real.log x) ^ 2 *
          ((Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ)) :=
      Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun ℓ hℓ => hpoint g hg ℓ hℓ
    _ = (2 * P * (D * Real.log x) ^ 2) *
        (∑ g ∈ G, ∑ ℓ ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ)).erase 0,
          (Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ)) := by
      simp only [Finset.mul_sum]
    _ ≤ (2 * P * (D * Real.log x) ^ 2) *
        (2 * (L : ℝ) * (harmonic Q : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (2 * P * (D * Real.log x) ^ 2) *
        (2 * (TN * N / R) * (3 * Real.log x) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hL (by norm_num)) hharmsq
        (sq_nonneg _) (by positivity)
    _ = _ := by dsimp only [P]; ring

open Classical in
theorem opening_off_diagonal_split
    (cM TM M : ℝ) (hcM : 0 < cM) (hcMT : cM ≤ TM) (hM : 0 < M)
    (ψM : ℝ → ℝ) (hsupport : Function.support ψM ⊆ Set.Icc cM TM)
    (S : Finset (ℕ × ℕ)) (β : ℕ →₀ ℂ) (c : ℕ × ℕ → ℂ)
    (a b₁ b₂ : ℕ) (k : ℕ → ℕ) (u : ℕ → ℕ → ℕ)
    (hS : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Squarefree (p.1 * p.2))
    (hprim : ∀ p ∈ S, Nat.Coprime (a * b₁ * b₂) (p.1 * p.2))
    (hu : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁.2 = p₂.2 →
      let g := Nat.gcd p₁.1 p₂.1
      0 < u g (p₁.1 / g) ∧ u g (p₁.1 / g) ∣ p₁.1 / g) :
    let sm : Finset ℕ := Finset.Icc 1 ⌊TM * M⌋₊
    let w : ℕ → ℝ := fun n => ψM ((n : ℝ) / M)
    let J : ℕ → Finset ℤ := fun g =>
      (Finset.Ioo (-((2 : ℤ) ^ k g)) ((2 : ℤ) ^ k g)).erase 0
    let Ω := (S ×ˢ S).filter (fun p => p.1.2 = p.2.2)
    let G := Ω.image (fun p => Nat.gcd p.1.1 p.2.1)
    let 𝒜 : ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun g =>
      (Ω.filter (fun p => Nat.gcd p.1.1 p.2.1 = g)).image (fun p =>
        (p.1.2, u g (p.1.1 / g), (p.1.1 / g) / u g (p.1.1 / g), p.2.1 / g))
    let γ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
    let L : ℕ → Finset ℤ := fun r =>
      ((γ.support ×ˢ γ.support).filter
        (fun p => p.1 ≠ p.2 ∧ Int.ModEq (r : ℤ) p.1 p.2)).image
          (fun p => (p.2 - p.1) / (r : ℤ))
    ∀ (Lall : Finset ℤ), (∀ r ∈ S.image Prod.snd, L r ⊆ Lall) →
      let bins : ℕ → Finset ℕ := fun g =>
        (𝒜 g).image (fun t => Nat.log 2 t.2.1)
      let block : ℕ → ℤ → ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun g ℓ i =>
        (𝒜 g).filter (fun t => ℓ ∈ L t.1 ∧ Nat.log 2 t.2.1 = i)
      let F : ℕ → ℤ → Finset (ℕ × ℕ × ℕ × ℕ) → Finset ℤ → ℂ :=
        fun g ℓ D J' =>
          ∑ t ∈ D,
            c (g * t.2.1 * t.2.2.1, t.1) * star (c (g * t.2.2.2, t.1)) *
              ((M : ℂ) / ((t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2 : ℕ) : ℂ)) *
                ∑ n ∈ γ.support.filter (fun n =>
                  Int.gcd n ((t.1 * g * t.2.1 * t.2.2.1 : ℕ) : ℤ) = 1 ∧
                  Int.gcd (n + ℓ * (t.1 : ℤ)) ((g * t.2.2.2 : ℕ) : ℤ) = 1),
                  γ n * star (γ (n + ℓ * (t.1 : ℤ))) *
                    (sourceCompatibility t.1 g b₁ b₂ ℓ n : ℂ) *
                      ∑ h ∈ J', sourcePhi ψM M
                        (t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2) h *
                          sourceTheta t.1 g t.2.1 t.2.2.1 t.2.2.2 a b₁ b₂ ℓ n h
      let Jpos : ℕ → Finset ℤ := fun j =>
        Finset.Ico ((2 : ℤ) ^ j) ((2 : ℤ) ^ (j + 1))
      let Jneg : ℕ → Finset ℤ := fun j =>
        Finset.Ioc (-((2 : ℤ) ^ (j + 1))) (-((2 : ℤ) ^ j))
      ‖∑ r ∈ S.image Prod.snd,
        ∑ p₁ ∈ S.filter (fun p => p.2 = r),
          ∑ p₂ ∈ S.filter (fun p => p.2 = r),
            c p₁ * star (c p₂) *
              ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                if n₁ = n₂ then 0 else
                  β n₁ * star (β n₂) *
                    ∑ h ∈ J (Nat.gcd p₁.1 p₂.1),
                      mixedFiberFourierCoefficient sm w p₁.1 p₂.1 r a b₁ b₂ n₁ n₂
                        ((h : ZMod (r * Nat.lcm p₁.1 p₂.1)).val)‖ ≤
        ∑ g ∈ G, ∑ ℓ ∈ Lall, ∑ i ∈ bins g, ∑ j ∈ Finset.range (k g),
          (‖F g ℓ (block g ℓ i) (Jpos j)‖ +
            ‖F g ℓ (block g ℓ i) (Jneg j)‖) := by
  intro sm w J Ω G 𝒜 γ L Lall hLall bins block F Jpos Jneg
  have hfactor := mixedFourier_offDiagonal_gcd_shift_factorization
    sm w S β c a b₁ b₂ J u hS hprim hu
  let K : ℕ → ℤ → (ℕ × ℕ × ℕ × ℕ) → ℂ := fun g ℓ t =>
    c (g * t.2.1 * t.2.2.1, t.1) * star (c (g * t.2.2.2, t.1)) *
      ∑ n ∈ γ.support.filter (fun n => n + ℓ * (t.1 : ℤ) ∈ γ.support),
        γ n * star (γ (n + ℓ * (t.1 : ℤ))) *
          ∑ h ∈ J g,
            mixedFiberFourierCoefficient sm w
              (g * t.2.1 * t.2.2.1) (g * t.2.2.2) t.1 a b₁ b₂
              n.toNat (n + ℓ * (t.1 : ℤ)).toNat
              ((h : ZMod (t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2)).val)
  have hreorder (g : ℕ) (hg : g ∈ G) :
      (∑ t ∈ 𝒜 g, ∑ ℓ ∈ L t.1, K g ℓ t) =
        ∑ ℓ ∈ Lall, ∑ i ∈ bins g, ∑ t ∈ block g ℓ i, K g ℓ t := by
    calc
      _ = ∑ t ∈ 𝒜 g, ∑ ℓ ∈ Lall,
          if ℓ ∈ L t.1 then K g ℓ t else 0 := by
        refine Finset.sum_congr rfl fun t ht => ?_
        obtain ⟨_, _, _, _, htS, _, _, _, _, _⟩ := (hfactor.1 g hg).2 t ht
        have hrS : t.1 ∈ S.image Prod.snd :=
          Finset.mem_image_of_mem Prod.snd htS
        have hsub := hLall t.1 hrS
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext ℓ
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨hsub h, h⟩, fun h => h.2⟩
      _ = ∑ ℓ ∈ Lall, ∑ t ∈ (𝒜 g).filter (fun t => ℓ ∈ L t.1), K g ℓ t := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_filter]
      _ = _ := by
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        have hfiber := Finset.sum_fiberwise_of_maps_to
          (s := (𝒜 g).filter (fun t => ℓ ∈ L t.1)) (t := bins g)
          (g := fun t => Nat.log 2 t.2.1)
          (fun t ht => Finset.mem_image_of_mem (fun t => Nat.log 2 t.2.1)
            (Finset.mem_filter.mp ht).1) (K g ℓ)
        simpa only [block, Finset.filter_filter] using hfiber.symm
  have hconvert (g : ℕ) (hg : g ∈ G) (ℓ : ℤ) (i : ℕ) :
      (∑ t ∈ block g ℓ i, K g ℓ t) = F g ℓ (block g ℓ i) (J g) := by
    have : NeZero g := NeZero.of_pos (hfactor.1 g hg).1
    have hblock : ∀ t ∈ block g ℓ i,
        0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
        Squarefree (t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2) ∧
        Nat.Coprime (t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2) (a * b₁ * b₂) := by
      intro t ht
      obtain ⟨hr, hu, hv, hq₂, _, _, _, _, hsq, hp⟩ :=
        (hfactor.1 g hg).2 t (Finset.mem_filter.mp ht).1
      exact ⟨hr, hu, hv, hq₂, hsq, hp⟩
    simpa only [K, F] using factoredMixedFourier_sourcePhiTheta
      cM TM M hcM hcMT hM ψM hsupport (block g ℓ i) β c g a b₁ b₂ ℓ (J g) hblock
  have hlinear (g : ℕ) (ℓ : ℤ) (D : Finset (ℕ × ℕ × ℕ × ℕ)) (J' : Finset ℤ) :
      F g ℓ D J' = ∑ h ∈ J', F g ℓ D {h} := by
    dsimp only [F]
    simp only [Finset.sum_singleton, Finset.mul_sum]
    exact (Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)).trans Finset.sum_comm
  have hshell (g : ℕ) (ℓ : ℤ) (D : Finset (ℕ × ℕ × ℕ × ℕ)) :
      F g ℓ D (J g) = ∑ j ∈ Finset.range (k g),
        (F g ℓ D (Jpos j) + F g ℓ D (Jneg j)) := by
    calc
      _ = ∑ h ∈ J g, F g ℓ D {h} := hlinear g ℓ D (J g)
      _ = ∑ j ∈ Finset.range (k g),
          ((∑ h ∈ Jpos j, F g ℓ D {h}) +
            ∑ h ∈ Jneg j, F g ℓ D {h}) :=
        sum_signed_dyadic_shells (k g) (fun h => F g ℓ D {h})
      _ = _ := Finset.sum_congr rfl fun j _ =>
        congrArg₂ (· + ·) (hlinear g ℓ D (Jpos j)).symm (hlinear g ℓ D (Jneg j)).symm
  rw [hfactor.2.2.2]
  apply norm_sum_le_of_le
  intro g hg
  have hgroup :
      (∑ t ∈ 𝒜 g,
        c (g * t.2.1 * t.2.2.1, t.1) * star (c (g * t.2.2.2, t.1)) *
          ∑ ℓ ∈ L t.1,
            ∑ n ∈ γ.support.filter (fun n => n + ℓ * (t.1 : ℤ) ∈ γ.support),
              γ n * star (γ (n + ℓ * (t.1 : ℤ))) *
                ∑ h ∈ J g,
                  mixedFiberFourierCoefficient sm w
                    (g * t.2.1 * t.2.2.1) (g * t.2.2.2) t.1 a b₁ b₂
                    n.toNat (n + ℓ * (t.1 : ℤ)).toNat
                    ((h : ZMod (t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2)).val)) =
        ∑ ℓ ∈ Lall, ∑ i ∈ bins g, F g ℓ (block g ℓ i) (J g) := by
    calc
      _ = ∑ t ∈ 𝒜 g, ∑ ℓ ∈ L t.1, K g ℓ t := by
        simp only [K, Finset.mul_sum]
      _ = ∑ ℓ ∈ Lall, ∑ i ∈ bins g, ∑ t ∈ block g ℓ i, K g ℓ t := hreorder g hg
      _ = _ := Finset.sum_congr rfl fun ℓ _ =>
        Finset.sum_congr rfl fun i _ => hconvert g hg ℓ i
  rw [hgroup]
  apply norm_sum_le_of_le
  intro ℓ _
  apply norm_sum_le_of_le
  intro i _
  rw [hshell]
  exact norm_sum_le_of_le _ (fun j _ => norm_add_le _ _)

open Classical in
theorem opening_truncated_identity
    (sm : Finset ℕ) (w : ℕ → ℝ) (S : Finset (ℕ × ℕ))
    (β : ℕ →₀ ℂ) (c : ℕ × ℕ → ℂ) (a b₁ b₂ : ℕ) (J : ℕ → Finset ℤ) :
    let V : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun r q₁ q₂ n₁ n₂ =>
      if n₁ = n₂ then (mixedFiberMass sm w q₁ q₂ r a b₁ b₂ n₁ n₂ : ℂ)
      else mixedFiberFourierCoefficient sm w q₁ q₂ r a b₁ b₂ n₁ n₂ 0 +
        ∑ h ∈ J (Nat.gcd q₁ q₂),
          mixedFiberFourierCoefficient sm w q₁ q₂ r a b₁ b₂ n₁ n₂
            ((h : ZMod (r * Nat.lcm q₁ q₂)).val)
    let D : ℂ := ∑ r ∈ S.image Prod.snd,
      ∑ p₁ ∈ S.filter (fun p => p.2 = r),
        ∑ p₂ ∈ S.filter (fun p => p.2 = r),
          c p₁ * star (c p₂) *
            ∑ n ∈ β.support, β n * star (β n) *
              (mixedFiberMass sm w p₁.1 p₂.1 r a b₁ b₂ n n : ℂ)
    let O : ℂ := ∑ r ∈ S.image Prod.snd,
      ∑ p₁ ∈ S.filter (fun p => p.2 = r),
        ∑ p₂ ∈ S.filter (fun p => p.2 = r),
          c p₁ * star (c p₂) *
            ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
              if n₁ = n₂ then 0 else
                β n₁ * star (β n₂) *
                  ∑ h ∈ J (Nat.gcd p₁.1 p₂.1),
                    mixedFiberFourierCoefficient sm w p₁.1 p₂.1 r a b₁ b₂ n₁ n₂
                      ((h : ZMod (r * Nat.lcm p₁.1 p₂.1)).val)
    (∑ r ∈ S.image Prod.snd,
      ∑ p₁ ∈ S.filter (fun p => p.2 = r),
        ∑ p₂ ∈ S.filter (fun p => p.2 = r),
          c p₁ * star (c p₂) *
            ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
              β n₁ * star (β n₂) * V r p₁.1 p₂.1 n₁ n₂) =
      D + offDiagonalZeroMode sm w S β c a b₁ b₂ + O := by
  intro V D O
  have hinner (r q₁ q₂ : ℕ) :
      (∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
        β n₁ * star (β n₂) * V r q₁ q₂ n₁ n₂) =
        (∑ n ∈ β.support, β n * star (β n) *
          (mixedFiberMass sm w q₁ q₂ r a b₁ b₂ n n : ℂ)) +
        (∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support.filter (fun n₂ => n₁ ≠ n₂),
          β n₁ * star (β n₂) *
            mixedFiberFourierCoefficient sm w q₁ q₂ r a b₁ b₂ n₁ n₂ 0) +
        (∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
          if n₁ = n₂ then 0 else β n₁ * star (β n₂) *
            ∑ h ∈ J (Nat.gcd q₁ q₂),
              mixedFiberFourierCoefficient sm w q₁ q₂ r a b₁ b₂ n₁ n₂
                ((h : ZMod (r * Nat.lcm q₁ q₂)).val)) := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
    have hdiag : β n₁ * star (β n₁) *
        (mixedFiberMass sm w q₁ q₂ r a b₁ b₂ n₁ n₁ : ℂ) =
        ∑ n₂ ∈ β.support, if n₁ = n₂ then β n₁ * star (β n₂) *
          (mixedFiberMass sm w q₁ q₂ r a b₁ b₂ n₁ n₂ : ℂ) else 0 := by
      simp [hn₁]
    rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    by_cases hn : n₁ = n₂
    · simp [V, hn]
    · simp [V, hn, mul_add]
  dsimp only [D, O, offDiagonalZeroMode]
  simp_rw [hinner]
  simp only [mul_add, Finset.sum_add_distrib]

open Classical in
theorem opening_four_energy
    (sm : Finset ℕ) (w : ℕ → ℝ) (S : Finset (ℕ × ℕ))
    (β : ℕ →₀ ℂ) (c : ℕ × ℕ → ℂ) (a b₁ b₂ : ℕ)
    (E : ℝ) (D O : ℕ → ℕ → ℂ)
    (hparts : ∀ b ∈ ({b₁, b₂} : Finset ℕ), ∀ b' ∈ ({b₁, b₂} : Finset ℕ),
      ‖mixedCorrelation sm w S β c a b b' -
          (D b b' + offDiagonalZeroMode sm w S β c a b b' + O b b')‖ ≤ E ∧
        ‖D b b'‖ ≤ E ∧ ‖O b b'‖ ≤ E)
    (hzero : ‖offDiagonalZeroMode sm w S β c a b₁ b₁ -
        offDiagonalZeroMode sm w S β c a b₁ b₂ -
        offDiagonalZeroMode sm w S β c a b₂ b₁ +
        offDiagonalZeroMode sm w S β c a b₂ b₂‖ ≤ E) :
    dispersionEnergy sm w S β c a b₁ b₂ ≤ 13 * E := by
  let C : ℕ → ℕ → ℂ := fun b b' => mixedCorrelation sm w S β c a b b'
  let Z : ℕ → ℕ → ℂ := fun b b' => offDiagonalZeroMode sm w S β c a b b'
  let T : ℕ → ℕ → ℂ := fun b b' => C b b' - (D b b' + Z b b' + O b b')
  let four : (ℕ → ℕ → ℂ) → ℂ := fun F =>
    F b₁ b₁ - F b₁ b₂ - F b₂ b₁ + F b₂ b₂
  have hfour (F : ℕ → ℕ → ℂ)
      (hF : ∀ b ∈ ({b₁, b₂} : Finset ℕ), ∀ b' ∈ ({b₁, b₂} : Finset ℕ),
        ‖F b b'‖ ≤ E) : ‖four F‖ ≤ 4 * E := by
    have h₁₁ := hF b₁ (by simp) b₁ (by simp)
    have h₁₂ := hF b₁ (by simp) b₂ (by simp)
    have h₂₁ := hF b₂ (by simp) b₁ (by simp)
    have h₂₂ := hF b₂ (by simp) b₂ (by simp)
    calc
      _ ≤ E + E + E + E :=
        norm_add_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le h₁₁ h₁₂) h₂₁) h₂₂
      _ = 4 * E := by ring
  have hT : ‖four T‖ ≤ 4 * E :=
    hfour T (fun b hb b' hb' => (hparts b hb b' hb').1)
  have hD : ‖four D‖ ≤ 4 * E :=
    hfour D (fun b hb b' hb' => (hparts b hb b' hb').2.1)
  have hO : ‖four O‖ ≤ 4 * E :=
    hfour O (fun b hb b' hb' => (hparts b hb b' hb').2.2)
  have heq : four C = four T + four D + four Z + four O := by
    dsimp only [four, T, C, Z]
    ring
  rw [dispersionEnergy_eq_four_mixedCorrelations]
  change (four C).re ≤ 13 * E
  calc
    (four C).re ≤ ‖four C‖ := Complex.re_le_norm _
    _ = ‖four T + four D + four Z + four O‖ := congrArg norm heq
    _ ≤ 4 * E + 4 * E + E + 4 * E :=
      norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le hT hD) hzero) hO
    _ = 13 * E := by ring

open Classical in
theorem opening_zero_mode (d : ℕ) (E C TN T L ε B : ℝ)
    (hC : 0 < C) (hTN : 0 < TN) (hT : 0 < T) (hL : 0 ≤ L) (hε : 0 < ε)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (hψsupport : Function.support ψ ⊆ Set.Icc (-T) T)
    (hψbounds : ∀ t : ℝ,
      |ψ t| ≤ L ∧ |deriv ψ t| ≤ L ∧ |deriv (deriv ψ) t| ≤ L) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (M N R Q : ℝ), 0 < M → 0 < N → 0 < R → 0 < Q →
        1 ≤ M → N ≤ x → Q ≤ x → R ≤ C * x ^ (-2 * ε) * N →
        ∀ (sm : Finset ℕ) (S : Finset (ℕ × ℕ))
          (β : ℕ →₀ ℂ) (c : ℕ × ℕ → ℂ) (a b₁ b₂ : ℕ),
          (∀ n ∈ β.support, 0 < n ∧ (n : ℝ) ≤ TN * N ∧
            ‖β n‖ ≤ C * (n.divisors.card : ℝ) ^ d * (Real.log x) ^ E) →
          (∀ p ∈ S, ‖c p‖ ≤ 1) →
          (∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 ∧
            R ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * R ∧ (p.1 : ℝ) ≤ 2 * Q) →
          (∀ p ∈ S, Nat.Coprime (a * b₁ * b₂) (p.1 * p.2)) →
          (∀ p ∈ S, ∀ t ∈ p.1.primeFactors,
            Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (t : ℝ)) →
          let w : ℕ → ℝ := fun n => ψ ((n : ℝ) / M)
          ‖offDiagonalZeroMode sm w S β c a b₁ b₁ -
              offDiagonalZeroMode sm w S β c a b₁ b₂ -
              offDiagonalZeroMode sm w S β c a b₂ b₁ +
              offDiagonalZeroMode sm w S β c a b₂ b₂‖ ≤
            M * N ^ 2 / R * (Real.log x) ^ (-B) := by
  have hmain := compactProfile_noncoprimeOffDiagonalZeroMode_four_sign_log_saving
    B E 0 2 ε (6 * C / TN) C T L (1 / TN ^ 2) d
    (by norm_num) hε (by positivity) hC.le hT.le hL (by positivity)
  filter_upwards [hmain, Filter.eventually_ge_atTop (max TN (2 : ℝ))] with x hx hxlarge
  have hTNx : TN ≤ x := (le_max_left _ _).trans hxlarge
  have hxtwo : 2 ≤ x := (le_max_right _ _).trans hxlarge
  have hxpos : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  intro M N R Q hM hN hR hQ hMone hNx hQx hRN
    sm S β c a b₁ b₂ hβ hc hS hprim hrough w
  by_cases hSempty : S = ∅
  · simp only [offDiagonalZeroMode, hSempty, Finset.image_empty, Finset.sum_empty,
      sub_self, zero_add, norm_zero]
    positivity
  by_cases hβempty : β.support = ∅
  · simp only [offDiagonalZeroMode, hβempty, Finset.sum_empty, mul_zero,
      Finset.sum_const_zero, sub_self, zero_add, norm_zero]
    positivity
  obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
  obtain ⟨n₀, hn₀⟩ := Finset.nonempty_iff_ne_empty.mpr hβempty
  obtain ⟨hp₀q, hp₀r, _, _, hp₀rhi, hp₀qhi⟩ := hS p₀ hp₀
  let NI : ℕ := ⌊TN * N⌋₊
  let RI : ℕ := ⌈R⌉₊
  let QI : ℕ := ⌊2 * Q⌋₊
  have hNI : 0 < NI :=
    (hβ n₀ hn₀).1.trans_le (Nat.le_floor (hβ n₀ hn₀).2.1)
  have hRI : 0 < RI := Nat.ceil_pos.mpr hR
  have hQI : 0 < QI := hp₀q.trans_le (Nat.le_floor hp₀qhi)
  have hNIreal : 0 < (NI : ℝ) := by exact_mod_cast hNI
  have hRIreal : 0 < (RI : ℝ) := by exact_mod_cast hRI
  have hNIfloor : (NI : ℝ) ≤ TN * N := Nat.floor_le (mul_pos hTN hN).le
  have hRIceil : R ≤ (RI : ℝ) := Nat.le_ceil R
  have hQIfloor : (QI : ℝ) ≤ 2 * Q := Nat.floor_le (by positivity)
  have hRhalf : (1 / 2 : ℝ) ≤ R := by
    have hprone : (1 : ℝ) ≤ (p₀.2 : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hp₀r
    linarith only [hprone, hp₀rhi]
  have hRIupper : (RI : ℝ) ≤ 3 * R := by
    have hceil : (RI : ℝ) < R + 1 := Nat.ceil_lt_add_one hR.le
    linarith only [hceil, hRhalf]
  have hNIhalf : TN * N / 2 ≤ (NI : ℝ) := by
    have hNIone : (1 : ℝ) ≤ (NI : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hNI
    have hfloor : TN * N < (NI : ℝ) + 1 := Nat.lt_floor_add_one (TN * N)
    linarith only [hNIone, hfloor]
  have hNIx : (NI : ℝ) ≤ x ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    calc
      (NI : ℝ) ≤ TN * N := hNIfloor
      _ ≤ TN * x := mul_le_mul_of_nonneg_left hNx hTN.le
      _ ≤ x * x := mul_le_mul_of_nonneg_right hTNx hxpos.le
      _ = x ^ 2 := by ring
  have hQIx : (QI : ℝ) ≤ x ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    calc
      (QI : ℝ) ≤ 2 * Q := hQIfloor
      _ ≤ 2 * x := mul_le_mul_of_nonneg_left hQx (by norm_num)
      _ ≤ x * x := mul_le_mul_of_nonneg_right hxtwo hxpos.le
      _ = x ^ 2 := by ring
  have hRIN : (RI : ℝ) ≤ (6 * C / TN) * x ^ (-2 * ε) * (NI : ℝ) := by
    calc
      (RI : ℝ) ≤ 3 * R := hRIupper
      _ ≤ 3 * (C * x ^ (-2 * ε) * N) :=
        mul_le_mul_of_nonneg_left hRN (by norm_num)
      _ = (6 * C / TN) * x ^ (-2 * ε) * (TN * N / 2) := by
        field_simp [hTN.ne']
        ring
      _ ≤ (6 * C / TN) * x ^ (-2 * ε) * (NI : ℝ) :=
        mul_le_mul_of_nonneg_left hNIhalf (by positivity)
  have hβsupport : β.support ⊆ Finset.Icc 1 NI := by
    intro n hn
    exact Finset.mem_Icc.mpr
      ⟨Nat.succ_le_of_lt (hβ n hn).1, Nat.le_floor (hβ n hn).2.1⟩
  have hSinteger : ∀ p ∈ S,
      1 ≤ p.1 ∧ p.1 ≤ QI ∧ RI ≤ p.2 ∧ p.2 ≤ 2 * RI ∧ Nat.Coprime p.1 p.2 := by
    intro p hp
    obtain ⟨hpq, _, hcop, hrlower, hrupper, hqupper⟩ := hS p hp
    refine ⟨Nat.succ_le_of_lt hpq, Nat.le_floor hqupper, Nat.ceil_le.mpr hrlower,
      ?_, hcop⟩
    have hupper : (p.2 : ℝ) ≤ 2 * (RI : ℝ) :=
      hrupper.trans (mul_le_mul_of_nonneg_left hRIceil (by norm_num))
    exact_mod_cast hupper
  have hroughInteger : ∀ p ∈ S, ∀ t : ℕ, Nat.Prime t → t ∣ p.1 →
      Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (t : ℝ) := by
    intro p hp t ht htdvd
    exact hrough p hp t (ht.mem_primeFactors htdvd (Nat.ne_of_gt (hS p hp).1))
  have hprofile : ∀ t : ℝ,
      |ψ t| ≤ L * (Real.log x) ^ (0 : ℝ) ∧
      |deriv ψ t| ≤ L * (Real.log x) ^ (0 : ℝ) ∧
      |deriv (deriv ψ) t| ≤ L * (Real.log x) ^ (0 : ℝ) := by
    intro t
    simpa only [Real.rpow_zero, mul_one] using hψbounds t
  have hsave := hx sm S β c M 0 ψ NI RI QI a b₁ b₂
    hMone hψ hψsupport hprofile hNI hRI hQI hβsupport
    (fun n hn => (hβ n hn).2.2) hc hSinteger hprim hroughInteger hNIx hQIx hRIN
  have hscale : (1 / TN ^ 2) * (M * (NI : ℝ) ^ 2 / (RI : ℝ)) ≤ M * N ^ 2 / R := by
    calc
      (1 / TN ^ 2) * (M * (NI : ℝ) ^ 2 / (RI : ℝ)) ≤
          (1 / TN ^ 2) * (M * (TN * N) ^ 2 / (RI : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hNIreal.le hNIfloor 2) hM.le) hRIreal.le)
          (by positivity)
      _ ≤ (1 / TN ^ 2) * (M * (TN * N) ^ 2 / R) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) hR hRIceil) (by positivity)
      _ = M * N ^ 2 / R := by
        field_simp [hTN.ne', hR.ne']
  rw [offDiagonalZeroMode_four_sign_eq_noncoprime sm w S β c a b₁ b₂
    (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1, (hS p hp).2.2.1⟩) hprim]
  calc
    _ ≤ (1 / TN ^ 2) * (M * (NI : ℝ) ^ 2 / (RI : ℝ)) * (Real.log x) ^ (-B) := by
      simpa only [w, sub_zero] using hsave
    _ ≤ M * N ^ 2 / R * (Real.log x) ^ (-B) :=
      mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hlogpos.le _)

open Classical in
theorem opening_final_cauchy (α β : ℕ →₀ ℂ) (S : Finset (ℕ × ℕ)) (sm : Finset ℕ)
    (w : ℕ → ℝ) (a b₁ b₂ : ℕ) (R E : ℝ) (hR : 0 < R) (hE : 0 ≤ E)
    (hS : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ (p.2 : ℝ) ≤ 2 * R)
    (hprim : ∀ p ∈ S, Nat.Coprime (a * b₁ * b₂) (p.1 * p.2))
    (hsm : α.support ⊆ sm) (hw₀ : ∀ m ∈ sm, 0 ≤ w m)
    (hw₁ : ∀ m ∈ α.support, 1 ≤ w m)
    (henergy : ∀ c : ℕ × ℕ → ℂ, (∀ p ∈ S, ‖c p‖ = 1) →
      dispersionEnergy sm w S β c a b₁ b₂ ≤ E) :
    (∑ p ∈ S, ‖deltaZero (finiteConvolution α β) p.1 p.2 a b₁ b₂‖) ^ 2 ≤
      2 * R * (∑ m ∈ α.support, ‖α m‖ ^ 2) * E := by
  let G : ℕ := ∏ p ∈ S, p.1 * p.2
  have hGdata : ∀ p ∈ S, p.1 * p.2 ∣ G := fun p hp =>
    Finset.dvd_prod_of_mem (fun p : ℕ × ℕ => p.1 * p.2) hp
  have hGcoprime : Nat.Coprime (a * b₁ * b₂) G :=
    Nat.coprime_prod_right_iff.mpr hprim
  have haG : Nat.Coprime a G := hGcoprime.coprime_mul_right.coprime_mul_right
  have hb₁G : Nat.Coprime b₁ G := hGcoprime.coprime_mul_right.coprime_mul_left
  have hb₂G : Nat.Coprime b₂ G := hGcoprime.coprime_mul_left
  obtain ⟨c, hc, _, hCauchy⟩ := exists_phases_deltaZero_mass_sq_le
    α β sm w hsm hw₀ hw₁ G S hGdata a b₁ b₂ haG hb₁G hb₂G
  have hrange : S.image Prod.snd ⊆ Finset.Icc 1 ⌊2 * R⌋₊ := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_Icc.mpr
      ⟨Nat.succ_le_of_lt (hS p hp).2.1, Nat.le_floor (hS p hp).2.2⟩
  have hcardNat : (S.image Prod.snd).card ≤ ⌊2 * R⌋₊ := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hrange
  have hcard : ((S.image Prod.snd).card : ℝ) ≤ 2 * R := by
    calc
      ((S.image Prod.snd).card : ℝ) ≤ (⌊2 * R⌋₊ : ℝ) := by exact_mod_cast hcardNat
      _ ≤ 2 * R := Nat.floor_le (by positivity)
  refine hCauchy.trans ((mul_le_mul_of_nonneg_left (henergy c hc) (by positivity)).trans ?_)
  gcongr

theorem opening_cauchy_logarithmic_absorption
    {x M N R K F A η u T : ℝ}
    (hM : 0 < M) (hN : 0 < N) (hR : 0 < R) (hK : 0 < K) (hη : 0 < η)
    (hlog1 : 1 ≤ Real.log x)
    (hlarge : Real.exp (max 1 (26 * K / η ^ 2)) ≤ x)
    (hu : 0 ≤ u) (hT : T ≤ K * M * (Real.log x) ^ F)
    (hCauchy : u ^ 2 ≤ 2 * R * T *
      (13 * ((M * N ^ 2 / R) * (Real.log x) ^ (-(2 * A + |F| + 2))))) :
    u ≤ η * (M * N) * (Real.log x) ^ (-A) := by
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hlarge
  have hlog0 : 0 < Real.log x := zero_lt_one.trans_le hlog1
  let D : ℝ := 2 * A + |F| + 2
  have hlogConstant : 26 * K ≤ η ^ 2 * (Real.log x) ^ 2 := by
    have hdiv : 26 * K / η ^ 2 ≤ Real.log x :=
      (le_max_right _ _).trans ((Real.le_log_iff_exp_le hx0).mpr hlarge)
    have hfirst : 26 * K ≤ η ^ 2 * Real.log x := by
      simpa only [mul_comm] using (div_le_iff₀ (pow_pos hη 2)).mp hdiv
    exact hfirst.trans (mul_le_mul_of_nonneg_left
      (by nlinarith only [hlog1] : Real.log x ≤ (Real.log x) ^ 2) (sq_nonneg η))
  have hFinalWeight : 26 * K * (Real.log x) ^ F * (Real.log x) ^ (-D) ≤
      η ^ 2 * (Real.log x) ^ (-2 * A) := by
    have hpower : (Real.log x) ^ F * (Real.log x) ^ (-D) ≤
        (Real.log x) ^ (-2 * A - 2) := by
      rw [← Real.rpow_add hlog0]
      apply Real.rpow_le_rpow_of_exponent_le hlog1
      dsimp only [D]
      linarith only [le_abs_self F]
    calc
      _ ≤ 26 * K * (Real.log x) ^ (-2 * A - 2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hpower (by positivity)
      _ = 26 * K * ((Real.log x) ^ (-2 * A) / (Real.log x) ^ 2) := by
        rw [Real.rpow_sub hlog0, Real.rpow_two]
      _ ≤ (η ^ 2 * (Real.log x) ^ 2) *
          ((Real.log x) ^ (-2 * A) / (Real.log x) ^ 2) :=
        mul_le_mul_of_nonneg_right hlogConstant (by positivity)
      _ = _ := by field_simp [hlog0.ne']
  apply (sq_le_sq₀ hu (by positivity)).mp
  calc
    _ ≤ 2 * R * T * (13 * ((M * N ^ 2 / R) * (Real.log x) ^ (-D))) := hCauchy
    _ ≤ 2 * R * (K * M * (Real.log x) ^ F) *
        (13 * ((M * N ^ 2 / R) * (Real.log x) ^ (-D))) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hT (by positivity)) (by positivity)
    _ = (M * N) ^ 2 * (26 * K * (Real.log x) ^ F * (Real.log x) ^ (-D)) := by
      field_simp [hR.ne']
      ring
    _ ≤ (M * N) ^ 2 * (η ^ 2 * (Real.log x) ^ (-2 * A)) :=
      mul_le_mul_of_nonneg_left hFinalWeight (sq_nonneg _)
    _ = (η * (M * N) * (Real.log x) ^ (-A)) ^ 2 := by
      have hpower : (Real.log x) ^ (-2 * A) =
          ((Real.log x) ^ (-A)) ^ (2 : ℕ) := by
        rw [← Real.rpow_mul_natCast hlog0.le]
        congr 1
        ring
      rw [hpower]
      ring

open Classical in
theorem sourceTheta_finite_weighted_cauchy
    {ι ν : Type*} (A : Finset ι) (s : Finset ν)
    (b : ν → ℂ) (f : ι → ν → ℂ) (χ : ν → ℝ)
    (hχ : ∀ n ∈ s, 0 ≤ χ n)
    (hmajor : ∀ n ∈ s, b n ≠ 0 → 1 ≤ χ n) :
    (∑ i ∈ A, ‖∑ n ∈ s, b n * f i n‖) ^ 2 ≤
      (∑ n ∈ s, ‖b n‖ ^ 2) *
        ∑ i ∈ A, ∑ j ∈ A,
          ‖∑ n ∈ s, (χ n : ℂ) * f i n * star (f j n)‖ := by
  choose z hz using fun i : ι =>
    Complex.exists_norm_eq_mul_self (∑ n ∈ s, b n * f i n)
  let F : ν → ℂ := fun n => ∑ i ∈ A, z i * f i n
  let L : ℝ := ∑ i ∈ A, ‖∑ n ∈ s, b n * f i n‖
  let E : ℝ := ∑ n ∈ s, χ n * ‖F n‖ ^ 2
  have hL : 0 ≤ L := by positivity
  have hlinear : (L : ℂ) = ∑ n ∈ s, b n * F n := by
    calc
      (L : ℂ) = ∑ i ∈ A, z i * ∑ n ∈ s, b n * f i n := by
        simp only [L, Complex.ofReal_sum]
        exact Finset.sum_congr rfl (fun i _ => (hz i).2)
      _ = _ := by
        simp only [F, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro n _
        exact Finset.sum_congr rfl (fun i _ => by ring)
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun n => ‖b n * F n‖)
    (f := fun n => ‖b n‖ ^ 2)
    (g := fun n => χ n * ‖F n‖ ^ 2)
    (fun _ _ => sq_nonneg _)
    (fun n hn => mul_nonneg (hχ n hn) (sq_nonneg _))
    (fun n hn => by
      by_cases hb : b n = 0
      · simp [hb]
      · simp only [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (sq_nonneg _) (hmajor n hn hb)) (sq_nonneg _))
  have hLE : L ^ 2 ≤ (∑ n ∈ s, ‖b n‖ ^ 2) * E := by
    calc
      L ^ 2 ≤ (∑ n ∈ s, ‖b n * F n‖) ^ 2 := by
        apply pow_le_pow_left₀ hL
        rw [← Complex.norm_of_nonneg hL, hlinear]
        exact norm_sum_le _ _
      _ ≤ _ := hcs
  have hgram : (E : ℂ) =
      ∑ i ∈ A, ∑ j ∈ A,
        z i * star (z j) *
          ∑ n ∈ s, (χ n : ℂ) * f i n * star (f j n) := by
    calc
      (E : ℂ) = ∑ n ∈ s, (χ n : ℂ) * (F n * star (F n)) := by
        simp only [E, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
          Complex.star_def, Complex.mul_conj']
      _ = ∑ n ∈ s, ∑ i ∈ A, ∑ j ∈ A,
          (z i * star (z j)) * ((χ n : ℂ) * f i n * star (f j n)) := by
        simp only [F, star_sum, star_mul]
        simp_rw [Finset.sum_mul_sum]
        simp only [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
      _ = _ := by
        rw [← Finset.sum_comm_cycle]
        simp only [Finset.mul_sum]
  have hE : E ≤ ∑ i ∈ A, ∑ j ∈ A,
      ‖∑ n ∈ s, (χ n : ℂ) * f i n * star (f j n)‖ := by
    have hE0 : 0 ≤ E := Finset.sum_nonneg fun n hn =>
      mul_nonneg (hχ n hn) (sq_nonneg _)
    rw [← Complex.norm_of_nonneg hE0, hgram]
    refine norm_sum_le_of_le _ (fun i _ => ?_)
    refine norm_sum_le_of_le _ (fun j _ => ?_)
    simp only [norm_mul, norm_star, (hz i).1, (hz j).1, one_mul, le_refl]
  exact hLE.trans (mul_le_mul_of_nonneg_left hE (by positivity))
end

-- PrimeGaps186.lean 95237 .. 96064
section
open scoped ContDiff
open Classical in
theorem sourceSignedProduct_pair_gcd_sum_le
    (r H K : ℕ) (hr : 0 < r)
    (J : Finset ℤ) (F : Finset (ℕ × ℕ))
    (hJ : ∀ h ∈ J, h ≠ 0 ∧ -(H : ℤ) ≤ h ∧ h ≤ (H : ℤ))
    (hF : ∀ t ∈ F, 0 < t.1 ∧ 0 < t.2 ∧ t.1 * t.2 ≤ K) :
    let D : ℕ := (Finset.Icc 1 (H * K)).sup (fun n => n.divisors.card ^ 2)
    (∑ h ∈ J, ∑ t ∈ F, ∑ k ∈ J, ∑ s ∈ F,
      (Int.gcd (h * (t.1 : ℤ) * (t.2 : ℤ) -
        k * (s.1 : ℤ) * (s.2 : ℤ)) (r : ℤ) : ℝ)) ≤
      3 * (J.card : ℝ) * (F.card : ℝ) * (D : ℝ) *
        (r.divisors.card : ℝ) * ((H : ℝ) * (K : ℝ) + (r : ℝ)) := by
  intro D
  let S : Finset (ℤ × (ℕ × ℕ)) := J ×ˢ F
  let f : (ℤ × (ℕ × ℕ)) → ℤ := fun p =>
    p.1 * (p.2.1 : ℤ) * (p.2.2 : ℤ)
  let I : Finset ℤ := Finset.Icc (-((H * K : ℕ) : ℤ)) ((H * K : ℕ) : ℤ)
  have hpoint (p : ℤ × (ℕ × ℕ)) (hp : p ∈ S) :
      f p ≠ 0 ∧ (f p).natAbs ≤ H * K := by
    obtain ⟨hpJ, hpF⟩ := Finset.mem_product.mp hp
    obtain ⟨hpne, hplo, hphi⟩ := hJ p.1 hpJ
    obtain ⟨hp₁, hp₂, hpK⟩ := hF p.2 hpF
    have habs : p.1.natAbs ≤ H := by omega
    refine ⟨mul_ne_zero (mul_ne_zero hpne (by exact_mod_cast hp₁.ne'))
      (by exact_mod_cast hp₂.ne'), ?_⟩
    simp only [f, Int.natAbs_mul, Int.natAbs_natCast]
    calc
      p.1.natAbs * p.2.1 * p.2.2 = p.1.natAbs * (p.2.1 * p.2.2) := by ring
      _ ≤ H * K := Nat.mul_le_mul habs hpK
  have hmaps (p : ℤ × (ℕ × ℕ)) (hp : p ∈ S) : f p ∈ I := by
    have hh := (hpoint p hp).2
    apply Finset.mem_Icc.mpr
    omega
  have hfiber (z : ℤ) : (S.filter (fun p => f p = z)).card ≤ D := by
    let A := S.filter (fun p => f p = z)
    change A.card ≤ D
    by_cases hA : A.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hA
      have hp₀S : p₀ ∈ S := (Finset.mem_filter.mp hp₀).1
      have hp₀z : f p₀ = z := (Finset.mem_filter.mp hp₀).2
      have hz : z ≠ 0 := hp₀z ▸ (hpoint p₀ hp₀S).1
      have hzn : z.natAbs ∈ Finset.Icc 1 (H * K) :=
        Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hz, hp₀z ▸ (hpoint p₀ hp₀S).2⟩
      have hinto (p : ℤ × (ℕ × ℕ)) (hp : p ∈ A) :
          p.2 ∈ z.natAbs.divisors ×ˢ z.natAbs.divisors := by
        have hpz : f p = z := (Finset.mem_filter.mp hp).2
        have heq : z.natAbs = p.1.natAbs * p.2.1 * p.2.2 := by
          rw [← hpz]
          simp only [f, Int.natAbs_mul, Int.natAbs_natCast]
        apply Finset.mem_product.mpr
        constructor
        · apply Nat.mem_divisors.mpr
          refine ⟨?_, Int.natAbs_ne_zero.mpr hz⟩
          rw [heq]
          exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        · apply Nat.mem_divisors.mpr
          refine ⟨?_, Int.natAbs_ne_zero.mpr hz⟩
          rw [heq]
          exact dvd_mul_left _ _
      have hinj : Set.InjOn (fun p : ℤ × (ℕ × ℕ) => p.2) (A : Set _) := by
        intro p hp q hq hpq
        apply Prod.ext ?_ hpq
        have hpz := (Finset.mem_filter.mp hp).2
        have hqz := (Finset.mem_filter.mp hq).2
        have hpF := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        have hp₁ : (p.2.1 : ℤ) ≠ 0 := by exact_mod_cast (hF p.2 hpF).1.ne'
        have hp₂ : (p.2.2 : ℤ) ≠ 0 := by exact_mod_cast (hF p.2 hpF).2.1.ne'
        have heq : p.1 * (p.2.1 : ℤ) * (p.2.2 : ℤ) =
            q.1 * (p.2.1 : ℤ) * (p.2.2 : ℤ) := by
          simpa only [f, hpq] using hpz.trans hqz.symm
        exact mul_right_cancel₀ hp₁ (mul_right_cancel₀ hp₂ heq)
      calc
        A.card ≤ (z.natAbs.divisors ×ˢ z.natAbs.divisors).card :=
          Finset.card_le_card_of_injOn (fun p : ℤ × (ℕ × ℕ) => p.2) hinto hinj
        _ = z.natAbs.divisors.card ^ 2 := by rw [Finset.card_product, pow_two]
        _ ≤ D := Finset.le_sup (f := fun n : ℕ => n.divisors.card ^ 2) hzn
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty]
      exact Nat.zero_le _
  have hgcd (u : ℤ) :
      (∑ z ∈ I, (Int.gcd (u - z) (r : ℤ) : ℝ)) ≤
        3 * (r.divisors.card : ℝ) * ((H : ℝ) * (K : ℝ) + (r : ℝ)) := by
    have hrZ : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
    have hG (z : ℤ) : (Int.gcd (-1 * z + u) (r : ℤ) : ℝ) ≤
        (H : ℝ) * (K : ℝ) + (r : ℝ) := by
      have hh : Int.gcd (-1 * z + u) (r : ℤ) ≤ r := by
        simpa only [Int.natAbs_natCast] using Int.gcd_le_natAbs_right (-1 * z + u) hrZ
      exact (Nat.cast_le.mpr hh).trans (le_add_of_nonneg_left (by positivity))
    have hfilter :
        ((Finset.Icc (Int.ceil (-((H : ℝ) * (K : ℝ))))
          (Int.floor ((H : ℝ) * (K : ℝ)))).filter
          (fun z => (Int.gcd (-1 * z + u) (r : ℤ) : ℝ) ≤
            (H : ℝ) * (K : ℝ) + (r : ℝ))) = I := by
      rw [Finset.filter_eq_self.mpr (fun z _ => hG z)]
      simp only [I, ← Nat.cast_mul, Int.ceil_neg, Int.floor_natCast]
    have hT : max 1 ((H : ℝ) * (K : ℝ)) ≤
        (H : ℝ) * (K : ℝ) + (r : ℝ) := by
      apply max_le
      · have hrone : (1 : ℝ) ≤ r := by exact_mod_cast hr
        nlinarith [show (0 : ℝ) ≤ (H : ℝ) * (K : ℝ) by positivity]
      · exact le_add_of_nonneg_right (Nat.cast_nonneg r)
    have hraw := terminal_truncated_gcd_sum_le_divisor_card r hr (-1) u
      ((H : ℝ) * (K : ℝ)) ((H : ℝ) * (K : ℝ) + (r : ℝ))
      (by positivity) hT
    rw [hfilter] at hraw
    simpa only [neg_one_mul, neg_add_eq_sub, Int.neg_gcd,
      Int.gcd_one_left, Nat.cast_one, mul_one] using hraw
  have hrow (p : ℤ × (ℕ × ℕ)) :
      (∑ q ∈ S, (Int.gcd (f p - f q) (r : ℤ) : ℝ)) ≤
        (D : ℝ) * (3 * (r.divisors.card : ℝ) *
          ((H : ℝ) * (K : ℝ) + (r : ℝ))) := by
    calc
      _ = ∑ z ∈ I, ∑ q ∈ S.filter (fun q => f q = z),
          (Int.gcd (f p - z) (r : ℤ) : ℝ) :=
        (Finset.sum_fiberwise_of_maps_to' hmaps
          (fun z : ℤ => (Int.gcd (f p - z) (r : ℤ) : ℝ))).symm
      _ ≤ ∑ z ∈ I, (D : ℝ) * (Int.gcd (f p - z) (r : ℤ) : ℝ) := by
        apply Finset.sum_le_sum
        intro z _
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hfiber z)) (Nat.cast_nonneg _)
      _ = (D : ℝ) * ∑ z ∈ I, (Int.gcd (f p - z) (r : ℤ) : ℝ) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hgcd (f p)) (Nat.cast_nonneg D)
  calc
    _ = ∑ p ∈ S, ∑ q ∈ S, (Int.gcd (f p - f q) (r : ℤ) : ℝ) := by
      simp only [S, Finset.sum_product, f]
    _ ≤ ∑ _p ∈ S, (D : ℝ) * (3 * (r.divisors.card : ℝ) *
          ((H : ℝ) * (K : ℝ) + (r : ℝ))) := Finset.sum_le_sum fun p _ => hrow p
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, S, Finset.card_product, Nat.cast_mul]
      ring

open Classical in
theorem sourceSignedProduct_pair_gcd_sum_uniform
    (κ ε : ℝ) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      ∀ r H K : ℕ, 0 < r → (r : ℝ) ≤ x ^ κ →
      (H : ℝ) * (K : ℝ) ≤ x ^ κ →
      ∀ (J : Finset ℤ) (F : Finset (ℕ × ℕ)),
      (∀ h ∈ J, h ≠ 0 ∧ -(H : ℤ) ≤ h ∧ h ≤ (H : ℤ)) →
      (∀ t ∈ F, 0 < t.1 ∧ 0 < t.2 ∧ t.1 * t.2 ≤ K) →
      (∑ h ∈ J, ∑ t ∈ F, ∑ k ∈ J, ∑ s ∈ F,
        (Int.gcd (h * (t.1 : ℤ) * (t.2 : ℤ) -
          k * (s.1 : ℤ) * (s.2 : ℤ)) (r : ℤ) : ℝ)) ≤
        x ^ ε * (J.card : ℝ) * (F.card : ℝ) *
          ((H : ℝ) * (K : ℝ) + (r : ℝ)) := by
  let ρ : ℝ := ε / (4 * κ)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hκρ : κ * ρ = ε / 4 := by dsimp [ρ]; field_simp [hκ.ne']
  obtain ⟨C, hC, hdivisor⟩ := exists_card_divisors_bound hρ
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by positivity : 0 < ε / 4)).eventually_ge_atTop (3 * C ^ 3))
  refine ⟨max 1 X, le_max_left _ _, ?_⟩
  intro x hx r H K hr hrx hHKx J F hJ hF
  have hxone : 1 ≤ x := (le_max_left _ _).trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hxC : 3 * C ^ 3 ≤ x ^ (ε / 4) := hX x ((le_max_right _ _).trans hx)
  let A : ℝ := C * x ^ (ε / 4)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hτ (n : ℕ) (hn : 0 < n) (hnx : (n : ℝ) ≤ x ^ κ) :
      (n.divisors.card : ℝ) ≤ A := by
    calc
      _ ≤ C * (n : ℝ) ^ ρ := hdivisor n hn.ne'
      _ ≤ C * (x ^ κ) ^ ρ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg n) hnx hρ.le) hC.le
      _ = A := by rw [← Real.rpow_mul hxpos.le, hκρ]
  let D : ℕ := (Finset.Icc 1 (H * K)).sup (fun n => n.divisors.card ^ 2)
  have hD : (D : ℝ) ≤ A ^ 2 := by
    change (((Finset.Icc 1 (H * K)).sup (fun n : ℕ => n.divisors.card ^ 2) : ℕ) : ℝ) ≤ A ^ 2
    by_cases hI : (Finset.Icc 1 (H * K)).Nonempty
    · obtain ⟨n, hn, heq⟩ := Finset.exists_mem_eq_sup
        (Finset.Icc 1 (H * K)) hI (fun n => n.divisors.card ^ 2)
      rw [heq, Nat.cast_pow]
      apply pow_le_pow_left₀ (Nat.cast_nonneg _) (hτ n (Finset.mem_Icc.mp hn).1 ?_) 2
      exact (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans
        (by simpa only [Nat.cast_mul] using hHKx)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI]
      rw [Finset.sup_empty]
      simpa only [Nat.bot_eq_zero, Nat.cast_zero] using sq_nonneg A
  have hτr : (r.divisors.card : ℝ) ≤ A := hτ r hr hrx
  have hcoefficient : 3 * (D : ℝ) * (r.divisors.card : ℝ) ≤ x ^ ε := by
    calc
      3 * (D : ℝ) * (r.divisors.card : ℝ) ≤ 3 * A ^ 2 * A := by
        gcongr
      _ = (3 * C ^ 3) * x ^ (3 * ε / 4) := by
        dsimp [A]
        rw [show (3 * ε / 4 : ℝ) = ε / 4 * (3 : ℕ) by norm_num; ring,
          Real.rpow_mul_natCast hxpos.le (ε / 4) 3]
        ring
      _ ≤ x ^ (ε / 4) * x ^ (3 * ε / 4) :=
        mul_le_mul_of_nonneg_right hxC (Real.rpow_nonneg hxpos.le _)
      _ = x ^ ε := by rw [← Real.rpow_add hxpos]; congr 1; ring
  have hfinite := sourceSignedProduct_pair_gcd_sum_le r H K hr J F hJ hF
  change _ ≤ 3 * (J.card : ℝ) * (F.card : ℝ) * (D : ℝ) *
    (r.divisors.card : ℝ) * ((H : ℝ) * (K : ℝ) + (r : ℝ)) at hfinite
  calc
    _ ≤ 3 * (J.card : ℝ) * (F.card : ℝ) * (D : ℝ) *
        (r.divisors.card : ℝ) * ((H : ℝ) * (K : ℝ) + (r : ℝ)) := hfinite
    _ = (3 * (D : ℝ) * (r.divisors.card : ℝ)) *
        ((J.card : ℝ) * (F.card : ℝ) * ((H : ℝ) * (K : ℝ) + (r : ℝ))) := by ring
    _ ≤ x ^ ε * ((J.card : ℝ) * (F.card : ℝ) *
        ((H : ℝ) * (K : ℝ) + (r : ℝ))) :=
      mul_le_mul_of_nonneg_right hcoefficient (by positivity)
    _ = _ := by ring

open Classical in
theorem sourceTheta_compatibility_pole_mask
    (r q₀ u v q₂ a b₁ b₂ : ℕ) (ℓ n h : ℤ) :
    (if Int.gcd n ((r * q₀ * u * v : ℕ) : ℤ) = 1 ∧
        Int.gcd (n + ℓ * (r : ℤ)) ((q₀ * q₂ : ℕ) : ℤ) = 1 then
      (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
        sourceTheta r q₀ u v q₂ a b₁ b₂ ℓ n h
    else 0) =
      (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
        sourceTheta r q₀ u v q₂ a b₁ b₂ ℓ n h := by
  by_cases hz : (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
      sourceTheta r q₀ u v q₂ a b₁ b₂ ℓ n h = 0
  · simp only [hz, ite_self]
  have hC : sourceCompatibility r q₀ b₁ b₂ ℓ n ≠ 0 := by
    intro hzero
    exact hz (by simp only [hzero, Complex.ofReal_zero, zero_mul])
  have hΘ : sourceTheta r q₀ u v q₂ a b₁ b₂ ℓ n h ≠ 0 :=
    right_ne_zero_of_mul hz
  have hp : r ≠ 0 ∧ q₀ * u * v ≠ 0 ∧ q₂ ≠ 0 := by
    by_contra hbad
    exact hΘ (by simp only [sourceTheta, dite_eq_right hbad])
  let : NeZero r := ⟨hp.1⟩
  let : NeZero (q₀ * u * v) := ⟨hp.2.1⟩
  let : NeZero q₂ := ⟨hp.2.2⟩
  have hphase (m : ℕ) [NeZero m] (c z : ZMod m)
      (hnonzero : reciprocalUnitPhase m c z ≠ 0) : IsUnit z := by
    by_contra hbad
    exact hnonzero (by simp only [reciprocalUnitPhase, ite_eq_right hbad])
  rw [sourceTheta, dite_eq_left hp] at hΘ
  dsimp only at hΘ
  have h₁ := hphase r ((a : ZMod r) * (h : ZMod r))
    ((n : ZMod r) * ((q₀ * u * v * q₂ : ℕ) : ZMod r))
    (left_ne_zero_of_mul (left_ne_zero_of_mul hΘ))
  have h₂ := hphase (q₀ * u * v)
    ((b₁ : ZMod (q₀ * u * v)) * (h : ZMod (q₀ * u * v)))
    ((n : ZMod (q₀ * u * v)) * ((r * q₂ : ℕ) : ZMod (q₀ * u * v)))
    (right_ne_zero_of_mul (left_ne_zero_of_mul hΘ))
  have h₃ := hphase q₂ ((b₂ : ZMod q₂) * (h : ZMod q₂))
    (((n + ℓ * (r : ℤ) : ℤ) : ZMod q₂) *
      ((r * q₀ * u * v : ℕ) : ZMod q₂)) (right_ne_zero_of_mul hΘ)
  have hn₁ : Int.gcd n (r : ℤ) = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one]
    exact ((ZMod.coe_int_isUnit_iff_isCoprime n r).mp (IsUnit.mul_iff.mp h₁).1).symm
  have hn₂ : Int.gcd n ((q₀ * u * v : ℕ) : ℤ) = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one]
    exact ((ZMod.coe_int_isUnit_iff_isCoprime n (q₀ * u * v)).mp (IsUnit.mul_iff.mp h₂).1).symm
  have hn₃ : Int.gcd (n + ℓ * (r : ℤ)) (q₂ : ℤ) = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one]
    exact ((ZMod.coe_int_isUnit_iff_isCoprime (n + ℓ * (r : ℤ)) q₂).mp
      (IsUnit.mul_iff.mp h₃).1).symm
  have hcompat : Int.gcd (n * (n + ℓ * (r : ℤ))) (q₀ : ℤ) = 1 := by
    by_contra hbad
    exact hC (by simp [sourceCompatibility, hbad])
  have hgood : Int.gcd n ((r * q₀ * u * v : ℕ) : ℤ) = 1 ∧
      Int.gcd (n + ℓ * (r : ℤ)) ((q₀ * q₂ : ℕ) : ℤ) = 1 := by
    simp only [← Int.isCoprime_iff_gcd_eq_one, Nat.cast_mul,
      IsCoprime.mul_right_iff] at hn₁ hn₂ hn₃ ⊢
    rw [← Int.isCoprime_iff_gcd_eq_one, IsCoprime.mul_left_iff] at hcompat
    exact ⟨⟨⟨⟨hn₁, hn₂.1.1⟩, hn₂.1.2⟩, hn₂.2⟩, hcompat.2, hn₃⟩
  rw [ite_eq_left hgood]

theorem sourceHighGamma_four_sum_affine
    {ι κ : Type*} (F : Finset ι) (J : Finset κ) (D B A : ℝ)
    (f : ι → ι → κ → κ → ℝ) :
    (∑ v ∈ F, ∑ w ∈ F, ∑ h ∈ J, ∑ k ∈ J, D * (B + A * f v w h k)) =
      D * ((J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * B +
        A * ∑ v ∈ F, ∑ w ∈ F, ∑ h ∈ J, ∑ k ∈ J, f v w h k) := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]
  ring

theorem sourceHighGamma_normalized_completion_envelope
    (H N R Q r q E : ℝ)
    (hH : 0 ≤ H) (hN : 0 < N) (hR : 0 < R) (hQ : 0 < Q)
    (hr : R ≤ r) (hq : 1 ≤ q)
    (h₁ : H ^ 2 * Q ^ 2 * Real.sqrt R / N ≤ E)
    (h₂ : H ^ 2 / R ≤ E) (h₃ : H / Q ^ 2 ≤ E) :
    (N / q) *
        ((5 * H) ^ 2 * (4 * Q ^ 2 / q ^ 2) ^ 2 *
            (6 * Real.sqrt R * Q ^ 2 / q ^ 2) +
          (N / q / r) * (5 * H) * (4 * Q ^ 2 / q ^ 2) *
            (8 * H * Q ^ 2 / q ^ 2 + 2 * R)) ≤
      2600 * (Q ^ 2 * N / q ^ 2) ^ 2 * E := by
  have hrpos : 0 < r := hR.trans_le hr
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hq₂ : 1 ≤ q ^ 2 := one_le_pow₀ hq
  have hq₃ : 1 ≤ q ^ 3 := one_le_pow₀ hq
  have hfirst : H ^ 2 * Q ^ 2 * Real.sqrt R / N / q ^ 3 ≤ E := by
    exact (div_le_self (by positivity) hq₃).trans h₁
  have hsecond : H ^ 2 / (q ^ 2 * r) ≤ E := by
    apply le_trans ?_ h₂
    apply div_le_div_of_nonneg_left (sq_nonneg _) hR
    exact hr.trans (le_mul_of_one_le_left hrpos.le hq₂)
  have hthird : H * R / (Q ^ 2 * r) ≤ E := by
    apply le_trans ?_ h₃
    apply (div_le_div_iff₀ (by positivity : 0 < Q ^ 2 * r) (sq_pos_of_pos hQ)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hr (mul_nonneg hH (sq_nonneg Q))]
  calc
    _ = (Q ^ 2 * N / q ^ 2) ^ 2 *
        (2400 * (H ^ 2 * Q ^ 2 * Real.sqrt R / N / q ^ 3) +
          160 * (H ^ 2 / (q ^ 2 * r)) + 40 * (H * R / (Q ^ 2 * r))) := by
      field_simp [hqpos.ne', hN.ne', hQ.ne', hrpos.ne']
      ring
    _ ≤ (Q ^ 2 * N / q ^ 2) ^ 2 * (2400 * E + 160 * E + 40 * E) := by
      gcongr
    _ = _ := by ring

open Classical in
theorem sourceHighGamma_near_geometry
    («ω» δ ε C x M N R Q H γ : ℝ) (r q₀ : ℕ)
    (F : Finset (ℕ × ℕ)) (J : Finset ℤ)
    (hC : 1 ≤ C) (hxone : 1 ≤ x) (hxlarge : 100 * C ≤ x ^ (1 / 100 : ℝ))
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 100)
    (hδsmall : δ + 4 * ε ≤ 1 / 12)
    (hRQexponent : 1 / 2 + 2 * «ω» + ε ≤ 7 / 12)
    (hM : 0 < M) (hN : 0 < N) (hR : 0 < R) (hQ : 0 < Q)
    (hMN : x / C ≤ M * N) (hNγ : N = x ^ γ)
    (hNR : N ≤ C * x ^ (δ + 4 * ε) * R)
    (hRN : R ≤ C * x ^ (-2 * ε) * N)
    (hRQ : R * Q ≤ C * x ^ (1 / 2 + 2 * «ω» + ε))
    (hγlower : 5 / 12 ≤ γ) (hγhi : γ ≤ 1 / 2)
    (hRr : R ≤ (r : ℝ)) (hrR : (r : ℝ) ≤ 2 * R)
    (hH : H = x ^ ε * R * Q ^ 2 / ((q₀ : ℝ) * M)) (hHone : 1 ≤ H)
    (hFnonempty : F.Nonempty)
    (hF : ∀ q ∈ F,
      Squarefree (r * q₀ * q.1 * q.2) ∧
      Q ≤ (q₀ * q.1 : ℕ) ∧ (q₀ * q.1 : ℕ) ≤ 2 * Q ∧
      Q ≤ (q₀ * q.2 : ℕ) ∧ (q₀ * q.2 : ℕ) ≤ 2 * Q)
    (hJ : ∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) :
    let P : (ℕ × ℕ) → (ℕ × ℕ) → ℕ := fun t s =>
      Nat.lcm (r * q₀ * t.1 * t.2) (r * q₀ * s.1 * s.2)
    let HN : ℕ := ⌊2 * H⌋₊
    let KN : ℕ := ⌊4 * Q ^ 2 / (q₀ : ℝ) ^ 2⌋₊
    0 < q₀ ∧ (q₀ : ℝ) ≤ N ∧ (r : ℝ) ≤ x ^ (10 : ℝ) ∧
      (∀ t ∈ F, ∀ s ∈ F,
        N ≤ (P t s : ℝ) ^ (3 : ℝ) ∧ (P t s : ℝ) ≤ x ^ (10 : ℝ) ∧
        Real.sqrt ((P t s / q₀ : ℕ) : ℝ) ≤
          6 * Real.sqrt R * Q ^ 2 / (q₀ : ℝ) ^ 2) ∧
      (J.card : ℝ) ≤ 5 * H ∧ (F.card : ℝ) ≤ 4 * Q ^ 2 / (q₀ : ℝ) ^ 2 ∧
      (HN : ℝ) * (KN : ℝ) ≤ 8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 ∧
      (HN : ℝ) * (KN : ℝ) ≤ x ^ (10 : ℝ) ∧
      (∀ h ∈ J, h ≠ 0 ∧ -(HN : ℤ) ≤ h ∧ h ≤ (HN : ℤ)) ∧
      (∀ t ∈ F, 0 < t.1 ∧ 0 < t.2 ∧ t.1 * t.2 ≤ KN) := by
  intro P HN KN
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  obtain ⟨q, hqF⟩ := hFnonempty
  have hrq : Squarefree (r * q₀) := (hF q hqF).1.of_mul_left.of_mul_left
  have hq₀ : 0 < q₀ := Nat.pos_of_ne_zero hrq.of_mul_right.ne_zero
  have hq₀R : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hq₀one : 1 ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hrpos : 0 < (r : ℝ) := hR.trans_le hRr
  have hrnat : 0 < r := by exact_mod_cast hrpos
  have hHpos : 0 < H := zero_lt_one.trans_le hHone
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hxone
  have hlogq : 0 ≤ Real.log (q₀ : ℝ) := Real.log_nonneg hq₀one
  have hconst (z : ℝ) (hz : 0 < z) (hzC : z ≤ 100 * C) :
      Real.log z ≤ (1 / 100 : ℝ) * Real.log x := by
    have hh := Real.log_le_log hz (hzC.trans hxlarge)
    simpa only [Real.log_rpow hxpos] using hh
  have hlogC : Real.log C ≤ (1 / 100 : ℝ) * Real.log x :=
    hconst C hCpos (by nlinarith only [hCpos])
  have hlog2 : Real.log 2 ≤ (1 / 100 : ℝ) * Real.log x :=
    hconst 2 (by norm_num) (by linarith only [hC])
  have hlog8 : Real.log 8 ≤ (1 / 100 : ℝ) * Real.log x :=
    hconst 8 (by norm_num) (by linarith only [hC])
  have hlog32 : Real.log 32 ≤ (1 / 100 : ℝ) * Real.log x :=
    hconst 32 (by norm_num) (by linarith only [hC])
  have hlogN : Real.log N = γ * Real.log x := by rw [hNγ, Real.log_rpow hxpos]
  have hlogNlo : (5 / 12 : ℝ) * Real.log x ≤ Real.log N := by
    rw [hlogN]
    exact mul_le_mul_of_nonneg_right hγlower hlogx
  have hlogNhi : Real.log N ≤ (1 / 2 : ℝ) * Real.log x := by
    rw [hlogN]
    exact mul_le_mul_of_nonneg_right hγhi hlogx
  have hlogMN : Real.log x - Real.log C ≤ Real.log M + Real.log N := by
    have hh := Real.log_le_log (by positivity : 0 < x / C) hMN
    simpa (disch := positivity) only [Real.log_div, Real.log_mul] using hh
  have hlogNR : Real.log N ≤
      Real.log C + (δ + 4 * ε) * Real.log x + Real.log R := by
    have hh := Real.log_le_log hN hNR
    simpa (disch := positivity) only [Real.log_mul, Real.log_rpow] using hh
  have hlogRN : Real.log R ≤
      Real.log C + (-2 * ε) * Real.log x + Real.log N := by
    have hh := Real.log_le_log hR hRN
    simpa (disch := positivity) only [Real.log_mul, Real.log_rpow] using hh
  have hlogRQ : Real.log R + Real.log Q ≤
      Real.log C + (1 / 2 + 2 * «ω» + ε) * Real.log x := by
    have hh := Real.log_le_log (mul_pos hR hQ) hRQ
    simpa (disch := positivity) only [Real.log_mul, Real.log_rpow] using hh
  have hlogRlo : (3 / 10 : ℝ) * Real.log x ≤ Real.log R := by
    nlinarith only [hlogNlo, hlogNR, hlogC,
      mul_le_mul_of_nonneg_right hδsmall hlogx, hlogx]
  have hlogRhi : Real.log R ≤ (51 / 100 : ℝ) * Real.log x := by
    nlinarith only [hlogRN, hlogC, hlogNhi, hε, hlogx]
  have hlogQ : Real.log Q ≤ (1 / 3 : ℝ) * Real.log x := by
    nlinarith only [hlogRQ, hlogRlo, hlogC,
      mul_le_mul_of_nonneg_right hRQexponent hlogx, hlogx]
  have hlogM : 0 ≤ Real.log M := by nlinarith only [hlogMN, hlogC, hlogNhi, hlogx]
  have hbound {z p : ℝ} (hz : 0 < z) (hh : Real.log z ≤ p * Real.log x) : z ≤ x ^ p := by
    apply (Real.log_le_log_iff hz (Real.rpow_pos_of_pos hxpos _)).mp
    simpa only [Real.log_rpow hxpos] using hh
  have hrx : (r : ℝ) ≤ x ^ (10 : ℝ) := by
    apply hbound hrpos
    have hh := Real.log_le_log hrpos hrR
    rw [Real.log_mul (by norm_num) hR.ne'] at hh
    nlinarith only [hh, hlog2, hlogRhi, hlogx]
  have hlogH : Real.log H = ε * Real.log x + Real.log R +
      2 * Real.log Q - Real.log (q₀ : ℝ) - Real.log M := by
    rw [hH]
    simp (disch := positivity) only [Real.log_div, Real.log_mul,
      Real.log_rpow, Real.log_pow]
    ring
  have hlogHhi : Real.log H ≤ 2 * Real.log x := by
    nlinarith only [hlogH, hlogRhi, hlogQ, hlogq, hlogM,
      mul_le_mul_of_nonneg_right hεsmall hlogx, hlogx]
  have hpositive (t : ℕ × ℕ) (ht : t ∈ F) : 0 < t.1 ∧ 0 < t.2 :=
    ⟨Nat.pos_of_ne_zero (hF t ht).1.of_mul_left.of_mul_right.ne_zero,
      Nat.pos_of_ne_zero (hF t ht).1.of_mul_right.ne_zero⟩
  have hcoordinate (t : ℕ × ℕ) (ht : t ∈ F) :
      (t.1 : ℝ) ≤ 2 * Q / (q₀ : ℝ) ∧ (t.2 : ℝ) ≤ 2 * Q / (q₀ : ℝ) := by
    constructor
    · apply (le_div_iff₀ hq₀R).mpr
      simpa only [Nat.cast_mul, mul_comm] using (hF t ht).2.2.1
    · apply (le_div_iff₀ hq₀R).mpr
      simpa only [Nat.cast_mul, mul_comm] using (hF t ht).2.2.2.2
  have hq₀Q : (q₀ : ℝ) ≤ 2 * Q := by
    have hq₁ : (1 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast (hpositive q hqF).1
    have hh := (hF q hqF).2.2.1
    simp only [Nat.cast_mul] at hh
    nlinarith only [hh, mul_le_mul_of_nonneg_left hq₁ hq₀R.le]
  have hq₀N : (q₀ : ℝ) ≤ N := by
    apply (Real.log_le_log_iff hq₀R hN).mp
    have hh := Real.log_le_log hq₀R hq₀Q
    rw [Real.log_mul (by norm_num) hQ.ne'] at hh
    nlinarith only [hh, hlog2, hlogQ, hlogNlo, hlogx]
  have hP (t : ℕ × ℕ) (ht : t ∈ F) (s : ℕ × ℕ) (hs : s ∈ F) :
      0 < P t s ∧ (r : ℝ) ≤ (P t s : ℝ) ∧
      (P t s : ℝ) ≤ 32 * R * Q ^ 4 / (q₀ : ℝ) ^ 3 := by
    obtain ⟨ht₁, ht₂⟩ := hpositive t ht
    obtain ⟨hs₁, hs₂⟩ := hpositive s hs
    have hp : 0 < P t s := Nat.pos_of_ne_zero
      (Nat.lcm_ne_zero (hF t ht).1.ne_zero (hF s hs).1.ne_zero)
    have hdr : r ∣ P t s :=
      (show r ∣ r * q₀ * t.1 * t.2 from ⟨q₀ * t.1 * t.2, by ring⟩).trans
        (Nat.dvd_lcm_left _ _)
    have hpdvd : P t s ∣ r * q₀ * t.1 * t.2 * s.1 * s.2 := by
      apply Nat.lcm_dvd
      · exact ⟨s.1 * s.2, by ring⟩
      · exact ⟨t.1 * t.2, by ring⟩
    refine ⟨hp, by exact_mod_cast Nat.le_of_dvd hp hdr, ?_⟩
    calc
      (P t s : ℝ) ≤ (r : ℝ) * (q₀ : ℝ) * (t.1 : ℝ) * (t.2 : ℝ) * (s.1 : ℝ) * (s.2 : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (by positivity : 0 < r * q₀ * t.1 * t.2 * s.1 * s.2) hpdvd
      _ ≤ (2 * R) * (q₀ : ℝ) * (2 * Q / (q₀ : ℝ)) * (2 * Q / (q₀ : ℝ)) *
          (2 * Q / (q₀ : ℝ)) * (2 * Q / (q₀ : ℝ)) := by
        gcongr
        · exact (hcoordinate t ht).1
        · exact (hcoordinate t ht).2
        · exact (hcoordinate s hs).1
        · exact (hcoordinate s hs).2
      _ = _ := by field_simp [hq₀R.ne']; ring
  have hPscale (t : ℕ × ℕ) (ht : t ∈ F) (s : ℕ × ℕ) (hs : s ∈ F) :
      N ≤ (P t s : ℝ) ^ (3 : ℝ) ∧ (P t s : ℝ) ≤ x ^ (10 : ℝ) := by
    have hp : 0 < (P t s : ℝ) := by exact_mod_cast (hP t ht s hs).1
    constructor
    · apply (Real.log_le_log_iff hN (Real.rpow_pos_of_pos hp _)).mp
      rw [Real.log_rpow hp]
      have hh := Real.log_le_log hR (hRr.trans (hP t ht s hs).2.1)
      nlinarith only [hh, hlogRlo, hlogNhi, hlogx]
    · apply hbound hp
      have hh := Real.log_le_log hp (hP t ht s hs).2.2
      simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow,
        Nat.cast_ofNat] at hh
      nlinarith only [hh, hlog32, hlogRhi, hlogQ, hlogq, hlogx]
  have hPsqrt (t : ℕ × ℕ) (ht : t ∈ F) (s : ℕ × ℕ) (hs : s ∈ F) :
      Real.sqrt ((P t s / q₀ : ℕ) : ℝ) ≤ 6 * Real.sqrt R * Q ^ 2 / (q₀ : ℝ) ^ 2 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    calc
      ((P t s / q₀ : ℕ) : ℝ) ≤ (P t s : ℝ) / (q₀ : ℝ) := Nat.cast_div_le
      _ ≤ (32 * R * Q ^ 4 / (q₀ : ℝ) ^ 3) / (q₀ : ℝ) :=
        div_le_div_of_nonneg_right (hP t ht s hs).2.2 hq₀R.le
      _ ≤ (6 * Real.sqrt R * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 := by
        calc
          _ = 32 * (R * Q ^ 4 / (q₀ : ℝ) ^ 4) := by field_simp [hq₀R.ne']
          _ ≤ 36 * (R * Q ^ 4 / (q₀ : ℝ) ^ 4) := by
            have hh : 0 ≤ R * Q ^ 4 / (q₀ : ℝ) ^ 4 := by positivity
            nlinarith only [hh]
          _ = _ := by
            rw [div_pow]
            simp only [mul_pow, Real.sq_sqrt hR.le]
            ring
  have hHN : (HN : ℝ) ≤ 2 * H := Nat.floor_le (by positivity)
  have hKN : (KN : ℝ) ≤ 4 * Q ^ 2 / (q₀ : ℝ) ^ 2 := Nat.floor_le (by positivity)
  have hJnat (h : ℤ) (hh : h ∈ J) : h ≠ 0 ∧ -(HN : ℤ) ≤ h ∧ h ≤ (HN : ℤ) := by
    have hcast : (h.natAbs : ℝ) = |(h : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hreal : (h.natAbs : ℝ) ≤ 2 * H := by rw [hcast]; exact (hJ h hh).2
    have habs : h.natAbs ≤ HN :=
      (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ 2 * H)).mpr
        hreal
    exact ⟨(hJ h hh).1, by omega, by omega⟩
  have hFnat (t : ℕ × ℕ) (ht : t ∈ F) : 0 < t.1 ∧ 0 < t.2 ∧ t.1 * t.2 ≤ KN := by
    refine ⟨(hpositive t ht).1, (hpositive t ht).2, ?_⟩
    apply (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ 4 * Q ^ 2 / (q₀ : ℝ) ^ 2)).mpr
    calc
      ((t.1 * t.2 : ℕ) : ℝ) = (t.1 : ℝ) * (t.2 : ℝ) := Nat.cast_mul _ _
      _ ≤ (2 * Q / (q₀ : ℝ)) * (2 * Q / (q₀ : ℝ)) :=
        mul_le_mul (hcoordinate t ht).1 (hcoordinate t ht).2 (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hHK : (HN : ℝ) * (KN : ℝ) ≤ 8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 := by
    calc
      _ ≤ (2 * H) * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) :=
        mul_le_mul hHN hKN (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hHKx : (HN : ℝ) * (KN : ℝ) ≤ x ^ (10 : ℝ) := by
    apply hHK.trans
    apply hbound (by positivity)
    simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow, Nat.cast_ofNat]
    nlinarith only [hlog8, hlogHhi, hlogQ, hlogq, hlogx]
  have hJcard : (J.card : ℝ) ≤ 5 * H := by
    have hsub : J ⊆ Finset.Icc (-(HN : ℤ)) (HN : ℤ) :=
      fun h hh => Finset.mem_Icc.mpr (hJnat h hh).2
    have hcard : ((Finset.Icc (-(HN : ℤ)) (HN : ℤ)).card : ℝ) = 2 * (HN : ℝ) + 1 := by
      have hh := Int.card_Icc_of_le (a := -(HN : ℤ)) (b := (HN : ℤ)) (by omega)
      have hh' : ((Finset.Icc (-(HN : ℤ)) (HN : ℤ)).card : ℝ) =
          (HN : ℝ) + 1 - (-(HN : ℝ)) := by exact_mod_cast hh
      linarith only [hh']
    calc
      (J.card : ℝ) ≤ ((Finset.Icc (-(HN : ℤ)) (HN : ℤ)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      _ = 2 * (HN : ℝ) + 1 := hcard
      _ ≤ 5 * H := by linarith only [hHN, hHone]
  have hFcard : (F.card : ℝ) ≤ 4 * Q ^ 2 / (q₀ : ℝ) ^ 2 := by
    let QN : ℕ := ⌊2 * Q / (q₀ : ℝ)⌋₊
    have hsub : F ⊆ (Finset.Icc 1 QN) ×ˢ (Finset.Icc 1 QN) := by
      intro t ht
      apply Finset.mem_product.mpr
      constructor
      · exact Finset.mem_Icc.mpr ⟨(hpositive t ht).1,
          (Nat.le_floor_iff (by positivity)).mpr (hcoordinate t ht).1⟩
      · exact Finset.mem_Icc.mpr ⟨(hpositive t ht).2,
          (Nat.le_floor_iff (by positivity)).mpr (hcoordinate t ht).2⟩
    have hcard : F.card ≤ QN ^ 2 := by
      simpa only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, pow_two] using
        Finset.card_le_card hsub
    calc
      (F.card : ℝ) ≤ (QN : ℝ) ^ 2 := by exact_mod_cast hcard
      _ ≤ (2 * Q / (q₀ : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 2
      _ = _ := by ring
  refine ⟨hq₀, hq₀N, hrx, ?_, hJcard, hFcard, hHK, hHKx, hJnat, hFnat⟩
  intro t ht s hs
  exact ⟨(hPscale t ht s hs).1, (hPscale t ht s hs).2, hPsqrt t ht s hs⟩

theorem sourceHighGamma_split_normalized_envelope
    (δ ε C x H N R Q V r q P Y E : ℝ)
    (hC : 1 ≤ C) (hx : 1 ≤ x) (hH : 0 < H) (hN : 0 < N)
    (hR : 0 < R) (hQ : 0 < Q) (hV : 0 < V) (hr : R ≤ r) (hq : 1 ≤ q)
    (hP : 0 < P) (hY : 0 < Y) (hYx : Y ≤ x ^ δ)
    (hPupper : P ≤ 2 * C ^ 4 * R * Q ^ 2 * V / q)
    (hVupper : V ≤ C * x ^ (δ + 5 * ε) * H)
    (h₁ : H ^ (13 / 6 : ℝ) * Q ^ (1 / 3 : ℝ) * R ^ (1 / 6 : ℝ) *
      x ^ (δ / 3 + 5 * ε / 6) / N ^ (1 / 2 : ℝ) ≤ E)
    (h₂ : H ^ 2 / R ≤ E) (h₃ : H / (V * q) ≤ E) :
    (N / q) *
        ((5 * H) ^ 2 * (C * V) ^ 2 *
            (Real.sqrt (N / q) * (P * Y) ^ (1 / 6 : ℝ)) +
          (N / q / r) * (5 * H) * (C * V) * (2 * C * H * V + r)) ≤
      65 * C ^ 3 * (N * V) ^ 2 * E := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hrpos : 0 < r := hR.trans_le hr
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogP := Real.log_le_log hP hPupper
  have hlogV := Real.log_le_log hV hVupper
  have hlogY := Real.log_le_log hY hYx
  simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow,
    Real.log_rpow, Nat.cast_ofNat] at hlogP hlogV hlogY
  have hdeep : (N / q) * (5 * H) ^ 2 * (C * V) ^ 2 *
      (Real.sqrt (N / q) * (P * Y) ^ (1 / 6 : ℝ)) ≤
        50 * C ^ 3 * (N * V) ^ 2 *
          (H ^ (13 / 6 : ℝ) * Q ^ (1 / 3 : ℝ) * R ^ (1 / 6 : ℝ) *
            x ^ (δ / 3 + 5 * ε / 6) / N ^ (1 / 2 : ℝ)) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    have hlog50 : Real.log 50 = Real.log 2 + 2 * Real.log 5 := by
      rw [show (50 : ℝ) = 2 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]
      norm_num
    simp (disch := positivity) only [Real.sqrt_eq_rpow, Real.log_div, Real.log_mul,
      Real.log_pow, Real.log_rpow, Nat.cast_ofNat, hlog50]
    nlinarith only [hlogP, hlogV, hlogY, hlogC, hlogq, hlog2]
  have hq₂ : 1 ≤ q ^ 2 := one_le_pow₀ hq
  have hsecond : H ^ 2 / (q ^ 2 * r) ≤ E := by
    apply le_trans ?_ h₂
    exact div_le_div_of_nonneg_left (sq_nonneg _) hR
      (hr.trans (le_mul_of_one_le_left hrpos.le hq₂))
  have hthird : H / (q ^ 2 * V) ≤ E := by
    apply le_trans ?_ h₃
    apply div_le_div_of_nonneg_left hH.le (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hq (mul_nonneg hqpos.le hV.le)]
  have hmean : (N / q) * (N / q / r) * (5 * H) * (C * V) *
      (2 * C * H * V + r) ≤ (N * V) ^ 2 * (10 * C ^ 2 * E + 5 * C * E) := by
    calc
      _ = (N * V) ^ 2 *
          (10 * C ^ 2 * (H ^ 2 / (q ^ 2 * r)) + 5 * C * (H / (q ^ 2 * V))) := by
        field_simp [hqpos.ne', hrpos.ne', hV.ne']
        ring
      _ ≤ _ := by gcongr
  have hE : 0 ≤ E := (div_nonneg (sq_nonneg H) hR.le).trans h₂
  have hC₂ : C ^ 2 ≤ C ^ 3 := by nlinarith only [mul_le_mul_of_nonneg_left hC (sq_nonneg C)]
  have hC₃ : C ≤ C ^ 3 := by
    have hh : C ≤ C ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left hC hCpos.le]
    exact hh.trans hC₂
  calc
    _ = (N / q) * (5 * H) ^ 2 * (C * V) ^ 2 *
        (Real.sqrt (N / q) * (P * Y) ^ (1 / 6 : ℝ)) +
          (N / q) * (N / q / r) * (5 * H) * (C * V) * (2 * C * H * V + r) := by ring
    _ ≤ 50 * C ^ 3 * (N * V) ^ 2 * E + (N * V) ^ 2 * (10 * C ^ 2 * E + 5 * C * E) :=
      add_le_add (hdeep.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))) hmean
    _ ≤ 50 * C ^ 3 * (N * V) ^ 2 * E + (N * V) ^ 2 * (10 * C ^ 3 * E + 5 * C ^ 3 * E) := by
      gcongr
    _ = _ := by ring

open Classical in
theorem sourceHighGamma_split_geometry
    («ω» δ ε C x M N R Q H V γ : ℝ) (r q₀ u q₂ : ℕ)
    (hω : 0 ≤ «ω») (hδ : 0 ≤ δ)
    (hC : 1 ≤ C) (hx : 1 ≤ x) (hxlarge : 100 * C ≤ x ^ (1 / 100 : ℝ))
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 100)
    (hδsmall : δ + 4 * ε ≤ 1 / 12) (hδ₅ : δ + 5 * ε ≤ 1 / 10)
    (hRQexponent : 1 / 2 + 2 * «ω» + ε ≤ 7 / 12)
    (hM : 0 < M) (hN : 0 < N) (hR : 0 < R) (hQ : 0 < Q) (hV : 0 < V)
    (hq₀ : 0 < q₀) (hu : 0 < u) (hq₂ : 0 < q₂)
    (hMN : x / C ≤ M * N) (hNγ : N = x ^ γ)
    (hNR : N ≤ C * x ^ (δ + 4 * ε) * R)
    (hRN : R ≤ C * x ^ (-2 * ε) * N)
    (hRQ : R * Q ≤ C * x ^ (1 / 2 + 2 * «ω» + ε))
    (hγlo : 1 / 4 + 14 * «ω» + 4 * δ + 100 * ε ≤ γ)
    (hγlower : 1 / 4 ≤ γ) (hγhi : γ ≤ 1 / 2)
    (hRr : R ≤ (r : ℝ)) (hrR : (r : ℝ) ≤ 2 * R)
    (hH : H = x ^ ε * R * Q ^ 2 / ((q₀ : ℝ) * M)) (hHone : 1 ≤ H)
    (huV : (u : ℝ) * V ≤ C * Q / (q₀ : ℝ))
    (hq₂Q : (q₀ : ℝ) * (q₂ : ℝ) ≤ C * Q)
    (hVupper : V ≤ C * x ^ (δ + 5 * ε) * H) :
    let HN : ℕ := ⌊2 * H⌋₊
    let KN : ℕ := ⌊C * V⌋₊
    let P₀ : ℝ := (r : ℝ) * (q₀ : ℝ) * (u : ℝ) * (KN : ℝ) ^ 2 * (q₂ : ℝ)
    (q₀ : ℝ) ≤ N ∧ N ≤ (r : ℝ) ^ (3 : ℝ) ∧ (r : ℝ) ≤ x ^ (10 : ℝ) ∧
      (HN : ℝ) * (KN : ℝ) ≤ x ^ (10 : ℝ) ∧ P₀ ≤ x ^ (10 : ℝ) ∧
      P₀ ≤ 2 * C ^ 4 * R * Q ^ 2 * V / (q₀ : ℝ) ∧
      (HN : ℝ) * (KN : ℝ) ≤ 2 * C * H * V := by
  intro HN KN P₀
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hqpos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hqone : 1 ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hrpos : 0 < (r : ℝ) := hR.trans_le hRr
  have hHpos : 0 < H := zero_lt_one.trans_le hHone
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogq : 0 ≤ Real.log (q₀ : ℝ) := Real.log_nonneg hqone
  have hlogH0 : 0 ≤ Real.log H := Real.log_nonneg hHone
  have hlogC : Real.log C ≤ (1 / 100 : ℝ) * Real.log x := by
    have hh := Real.log_le_log hCpos ((show C ≤ 100 * C by nlinarith only [hCpos]).trans hxlarge)
    simpa only [Real.log_rpow hxpos] using hh
  have hlog2 : Real.log 2 ≤ (1 / 100 : ℝ) * Real.log x := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      ((show (2 : ℝ) ≤ 100 * C by linarith only [hC]).trans hxlarge)
    simpa only [Real.log_rpow hxpos] using hh
  have hlogN : Real.log N = γ * Real.log x := by rw [hNγ, Real.log_rpow hxpos]
  have hlogNlo : (1 / 4 : ℝ) * Real.log x ≤ Real.log N := by
    rw [hlogN]; exact mul_le_mul_of_nonneg_right hγlower hlogx
  have hlogNhi : Real.log N ≤ (1 / 2 : ℝ) * Real.log x := by
    rw [hlogN]; exact mul_le_mul_of_nonneg_right hγhi hlogx
  have hlogMN : Real.log x - Real.log C ≤ Real.log M + Real.log N := by
    have hh := Real.log_le_log (by positivity : 0 < x / C) hMN
    simpa (disch := positivity) only [Real.log_div, Real.log_mul] using hh
  have hlogNR : Real.log N ≤ Real.log C + (δ + 4 * ε) * Real.log x + Real.log R := by
    have hh := Real.log_le_log hN hNR
    simpa (disch := positivity) only [Real.log_mul, Real.log_rpow] using hh
  have hlogRN : Real.log R ≤ Real.log C + (-2 * ε) * Real.log x + Real.log N := by
    have hh := Real.log_le_log hR hRN
    simpa (disch := positivity) only [Real.log_mul, Real.log_rpow] using hh
  have hlogRQ : Real.log R + Real.log Q ≤ Real.log C +
      (1 / 2 + 2 * «ω» + ε) * Real.log x := by
    have hh := Real.log_le_log (mul_pos hR hQ) hRQ
    simpa (disch := positivity) only [Real.log_mul, Real.log_rpow] using hh
  have hlogRlo : (3 / 20 : ℝ) * Real.log x ≤ Real.log R := by
    nlinarith only [hlogNlo, hlogNR, hlogC,
      mul_le_mul_of_nonneg_right hδsmall hlogx, hlogx]
  have hlogRhi : Real.log R ≤ (51 / 100 : ℝ) * Real.log x := by
    nlinarith only [hlogRN, hlogC, hlogNhi, hε, hlogx]
  have hlogQ : Real.log Q ≤ (1 / 2 : ℝ) * Real.log x := by
    nlinarith only [hlogRQ, hlogRlo, hlogC,
      mul_le_mul_of_nonneg_right hRQexponent hlogx, hlogx]
  have hlogM : 0 ≤ Real.log M := by nlinarith only [hlogMN, hlogC, hlogNhi, hlogx]
  have hlogH : Real.log H = ε * Real.log x + Real.log R +
      2 * Real.log Q - Real.log (q₀ : ℝ) - Real.log M := by
    rw [hH]
    simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_rpow, Real.log_pow]
    ring
  have hlogHhi : Real.log H ≤ 2 * Real.log x := by
    nlinarith only [hlogH, hlogRhi, hlogQ, hlogq, hlogM,
      mul_le_mul_of_nonneg_right hεsmall hlogx, hlogx]
  have hlogV : Real.log V ≤ 3 * Real.log x := by
    have hh := Real.log_le_log hV hVupper
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow] at hh
    nlinarith only [hh, hlogHhi, hlogC, mul_le_mul_of_nonneg_right hδ₅ hlogx, hlogx]
  have hbound {z p : ℝ} (hz : 0 < z) (hh : Real.log z ≤ p * Real.log x) : z ≤ x ^ p := by
    apply (Real.log_le_log_iff hz (Real.rpow_pos_of_pos hxpos _)).mp
    simpa only [Real.log_rpow hxpos] using hh
  have hqN : (q₀ : ℝ) ≤ N := by
    apply (Real.log_le_log_iff hqpos hN).mp
    have hgamma := mul_le_mul_of_nonneg_right hγlo hlogx
    nlinarith only [hlogH, hlogH0, hlogMN, hlogRQ, hlogNR, hlogC, hlogN, hgamma,
      mul_nonneg hω hlogx, mul_nonneg hδ hlogx, mul_nonneg hε.le hlogx, hlogx]
  have hNr : N ≤ (r : ℝ) ^ (3 : ℝ) := by
    apply (Real.log_le_log_iff hN (Real.rpow_pos_of_pos hrpos _)).mp
    rw [Real.log_rpow hrpos]
    have hh := Real.log_le_log hR hRr
    nlinarith only [hh, hlogNR, hlogNlo, hlogC,
      mul_le_mul_of_nonneg_right hδsmall hlogx, hlogx]
  have hrx : (r : ℝ) ≤ x ^ (10 : ℝ) := by
    apply hbound hrpos
    have hh := Real.log_le_log hrpos hrR
    rw [Real.log_mul (by norm_num) hR.ne'] at hh
    nlinarith only [hh, hlog2, hlogRhi, hlogx]
  have hHN : (HN : ℝ) ≤ 2 * H := Nat.floor_le (by positivity)
  have hKN : (KN : ℝ) ≤ C * V := Nat.floor_le (by positivity)
  have hHK : (HN : ℝ) * (KN : ℝ) ≤ 2 * C * H * V := by
    calc
      _ ≤ (2 * H) * (C * V) := mul_le_mul hHN hKN (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hHKx : (HN : ℝ) * (KN : ℝ) ≤ x ^ (10 : ℝ) := by
    apply hHK.trans
    apply hbound (by positivity)
    simp (disch := positivity) only [Real.log_mul]
    nlinarith only [hlog2, hlogC, hlogHhi, hlogV, hlogx]
  have hP : P₀ ≤ 2 * C ^ 4 * R * Q ^ 2 * V / (q₀ : ℝ) := by
    have hq₂bound : (q₂ : ℝ) ≤ C * Q / (q₀ : ℝ) := by
      apply (le_div_iff₀ hqpos).mpr
      simpa only [mul_comm] using hq₂Q
    calc
      P₀ ≤ (2 * R) * (q₀ : ℝ) * (u : ℝ) * (C * V) ^ 2 * (C * Q / (q₀ : ℝ)) := by
        dsimp only [P₀]
        gcongr
      _ = (2 * C ^ 3 * R * Q * V) * ((u : ℝ) * V) := by field_simp [hqpos.ne']
      _ ≤ (2 * C ^ 3 * R * Q * V) * (C * Q / (q₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left huV (by positivity)
      _ = _ := by ring
  have hPx : P₀ ≤ x ^ (10 : ℝ) := by
    apply hP.trans
    apply hbound (by positivity)
    simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow, Nat.cast_ofNat]
    nlinarith only [hlog2, hlogC, hlogRhi, hlogQ, hlogV, hlogq, hlogx]
  exact ⟨hqN, hNr, hrx, hHKx, hPx, hP, hHK⟩

theorem sourceHighGamma_split_energy_finish
    (C₀ C TN L x ε N V q U g m S E : ℝ)
    (hC₀ : 0 < C₀) (hC : 1 ≤ C) (hTN : 1 ≤ TN)
    (hx : 1 ≤ x) (hε : 0 < ε) (hN : 0 < N) (hV : 0 < V) (hq : 0 < q)
    (hU : 0 ≤ U) (hg : 0 ≤ g) (hS : 0 ≤ S) :
    let D : ℝ := x ^ (ε / 100)
    U ^ 2 ≤ C₀ * D ^ 4 * g ^ 2 * m * L ^ 2 * D * S →
    m ≤ (1 + TN) * N / q →
    S ≤ D * E →
    (N / q) * E ≤ 65 * C ^ 3 * (N * V) ^ 2 * (C ^ 12 * x ^ (-5 * ε)) →
    U ≤ Real.sqrt (65 * C₀ * (1 + TN) * L ^ 2 * C ^ 15 + 1) *
      g * N * V * x ^ (-2 * ε) := by
  intro D hbound hmass hbracket hnormalized
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hTNpos : 0 < TN := zero_lt_one.trans_le hTN
  have hDpos : 0 < D := Real.rpow_pos_of_pos hxpos _
  let K := Real.sqrt (65 * C₀ * (1 + TN) * L ^ 2 * C ^ 15 + 1)
  let Z := g * N * V
  have hK : 0 < K := by dsimp only [K]; positivity
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hfinalsq : U ^ 2 ≤
      (65 * C₀ * (1 + TN) * L ^ 2 * C ^ 15) * Z ^ 2 * D ^ 6 * x ^ (-5 * ε) := by
    apply hbound.trans
    calc
      _ ≤ C₀ * D ^ 4 * g ^ 2 * ((1 + TN) * N / q) * L ^ 2 * D * (D * E) := by
        have hpref : C₀ * D ^ 4 * g ^ 2 * m * L ^ 2 * D ≤
            C₀ * D ^ 4 * g ^ 2 * ((1 + TN) * N / q) * L ^ 2 * D :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmass (by positivity)) (sq_nonneg L)) hDpos.le
        exact mul_le_mul hpref hbracket hS (by positivity)
      _ = (C₀ * (1 + TN) * L ^ 2 * g ^ 2 * D ^ 6) * ((N / q) * E) := by ring
      _ ≤ (C₀ * (1 + TN) * L ^ 2 * g ^ 2 * D ^ 6) *
          (65 * C ^ 3 * (N * V) ^ 2 * (C ^ 12 * x ^ (-5 * ε))) :=
        mul_le_mul_of_nonneg_left hnormalized (by positivity)
      _ = _ := by dsimp only [Z]; ring
  have hpower : D ^ 6 * x ^ (-5 * ε) ≤ x ^ (-4 * ε) := by
    calc
      D ^ 6 * x ^ (-5 * ε) = x ^ (6 * (ε / 100) - 5 * ε) := by
        dsimp only [D]
        rw [← Real.rpow_mul_natCast hxpos.le, ← Real.rpow_add hxpos]
        congr 1
        ring
      _ ≤ x ^ (-4 * ε) := Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hε])
  have hKsq : K ^ 2 = 65 * C₀ * (1 + TN) * L ^ 2 * C ^ 15 + 1 := Real.sq_sqrt (by positivity)
  have hxpow : (x ^ (-2 * ε)) ^ 2 = x ^ (-4 * ε) := by
    rw [← Real.rpow_mul_natCast hxpos.le]
    congr 1
    ring
  have hsq : U ^ 2 ≤ (K * Z * x ^ (-2 * ε)) ^ 2 := by
    calc
      U ^ 2 ≤ (65 * C₀ * (1 + TN) * L ^ 2 * C ^ 15) * Z ^ 2 * (D ^ 6 * x ^ (-5 * ε)) := by
        simpa only [mul_assoc] using hfinalsq
      _ ≤ K ^ 2 * Z ^ 2 * x ^ (-4 * ε) := by
        gcongr
        rw [hKsq]
        linarith
      _ = _ := by
        simp only [mul_pow, hxpow]
  have hfinal := (sq_le_sq₀ hU (show 0 ≤ K * Z * x ^ (-2 * ε) by positivity)).mp hsq
  simpa only [K, Z, mul_assoc] using hfinal
end

-- PrimeGaps186.lean 96097 .. 96168
section
open scoped ContDiff
open Classical in
theorem sourceHighGamma_weighted_row_norm
    (r q₀ u v q₂ a b₁ b₂ : ℕ) (ℓ : ℤ)
    (M R Q : ℝ) (hM : 0 < M) (hR : 0 < R) (hQ : 0 < Q)
    (hr : 0 < r) (hq₀ : 0 < q₀) (hu : 0 < u) (hv : 0 < v) (hq₂ : 0 < q₂)
    (hRr : R ≤ (r : ℝ)) (hQ₁ : Q ≤ (q₀ * u * v : ℕ))
    (hQ₂ : Q ≤ (q₀ * q₂ : ℕ))
    (ν₁ ν₂ : ℂ) (hν₁ : ‖ν₁‖ ≤ 1) (hν₂ : ‖ν₂‖ ≤ 1)
    (S J : Finset ℤ) (β : ℤ → ℂ) (c : ℤ → ℂ) :
    let P : ℕ := r * q₀ * u * v * q₂
    ‖ν₁ * star ν₂ * ((M : ℂ) / (P : ℂ)) *
      ∑ n ∈ S.filter (fun n =>
        Int.gcd n ((r * q₀ * u * v : ℕ) : ℤ) = 1 ∧
        Int.gcd (n + ℓ * (r : ℤ)) ((q₀ * q₂ : ℕ) : ℤ) = 1),
        β n * star (β (n + ℓ * (r : ℤ))) *
          (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
            ∑ h ∈ J, c h * sourceTheta r q₀ u v q₂ a b₁ b₂ ℓ n h‖ ≤
      (M * (q₀ : ℝ) / (R * Q ^ 2)) *
        ‖∑ n ∈ S, β n * star (β (n + ℓ * (r : ℤ))) *
          (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
            ∑ h ∈ J, c h * sourceTheta r q₀ u v q₂ a b₁ b₂ ℓ n h‖ := by
  intro P
  have hsum :
      (∑ n ∈ S.filter (fun n =>
        Int.gcd n ((r * q₀ * u * v : ℕ) : ℤ) = 1 ∧
        Int.gcd (n + ℓ * (r : ℤ)) ((q₀ * q₂ : ℕ) : ℤ) = 1),
        β n * star (β (n + ℓ * (r : ℤ))) *
          (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
            ∑ h ∈ J, c h * sourceTheta r q₀ u v q₂ a b₁ b₂ ℓ n h) =
      ∑ n ∈ S, β n * star (β (n + ℓ * (r : ℤ))) *
        (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          ∑ h ∈ J, c h * sourceTheta r q₀ u v q₂ a b₁ b₂ ℓ n h := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : Int.gcd n ((r * q₀ * u * v : ℕ) : ℤ) = 1 ∧
        Int.gcd (n + ℓ * (r : ℤ)) ((q₀ * q₂ : ℕ) : ℤ) = 1
    · simp only [ite_eq_left hn]
    · have hz (h : ℤ) : (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          sourceTheta r q₀ u v q₂ a b₁ b₂ ℓ n h = 0 := by
        have hh := sourceTheta_compatibility_pole_mask r q₀ u v q₂ a b₁ b₂ ℓ n h
        simpa only [ite_eq_right hn] using hh.symm
      have heq : β n * star (β (n + ℓ * (r : ℤ))) *
          (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
            ∑ h ∈ J, c h * sourceTheta r q₀ u v q₂ a b₁ b₂ ℓ n h = 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_eq_zero
        intro h _
        calc
          _ = (β n * star (β (n + ℓ * (r : ℤ))) * c h) *
              ((sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
                sourceTheta r q₀ u v q₂ a b₁ b₂ ℓ n h) := by ring
          _ = 0 := by rw [hz h, mul_zero]
      simp only [ite_eq_right hn, heq]
  have hP : 0 < (P : ℝ) := by dsimp only [P]; positivity
  have hqq : Q ^ 2 ≤ ((q₀ * u * v : ℕ) : ℝ) * ((q₀ * q₂ : ℕ) : ℝ) := by
    simpa only [pow_two] using mul_le_mul hQ₁ hQ₂ hQ.le (hQ.le.trans hQ₁)
  have hden : R * Q ^ 2 ≤ (P : ℝ) * (q₀ : ℝ) := by
    simpa only [P, Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul hRr hqq (sq_nonneg _) (Nat.cast_nonneg _)
  have hscale : M / (P : ℝ) ≤ M * (q₀ : ℝ) / (R * Q ^ 2) := by
    apply (div_le_div_iff₀ hP (mul_pos hR (pow_pos hQ 2))).mpr
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left hden hM.le
  have hcoefficient : ‖ν₁ * star ν₂ * ((M : ℂ) / (P : ℂ))‖ ≤
      M * (q₀ : ℝ) / (R * Q ^ 2) := by
    apply le_trans ?_ hscale
    simp only [norm_mul, norm_star, norm_div, Complex.norm_of_nonneg hM.le, Complex.norm_natCast]
    exact mul_le_of_le_one_left (div_nonneg hM.le hP.le)
      ((mul_le_of_le_one_left (norm_nonneg _) hν₁).trans hν₂)
  rw [hsum, norm_mul]
  exact mul_le_mul_of_nonneg_right hcoefficient (norm_nonneg _)
end

-- PrimeGaps186.lean 96538 .. 96590
section
open scoped ContDiff
open Classical in
theorem opening_high_beta_subpower (d : ℕ) (E C T ε : ℝ)
    (hC : 0 ≤ C) (hT : 0 < T) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ n : ℕ, 0 < n → (n : ℝ) ≤ T * x →
      C * (n.divisors.card : ℝ) ^ d * (Real.log x) ^ E ≤ x ^ (ε / 100) := by
  let ρ : ℝ := ε / 200
  let σ : ℝ := ρ / ((d : ℝ) + 1)
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  obtain ⟨D, hD, hdivisor⟩ := exists_card_divisors_bound hσ
  let K : ℝ := C * D ^ d * T ^ ρ
  have hlog := ((isLittleO_log_rpow_rpow_atTop E hρ).const_mul_left K).eventuallyLE
  filter_upwards [hlog, Filter.eventually_ge_atTop (Real.exp 1)] with x hx hxexp
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxexp
  have hlogpos : 0 < Real.log x := zero_lt_one.trans_le
    ((Real.le_log_iff_exp_le hxpos).mpr hxexp)
  have hsmall : K * (Real.log x) ^ E ≤ x ^ ρ :=
    (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hxpos.le ρ)] using hx)
  intro n hn hnT
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hσd : σ * (d : ℝ) ≤ ρ := by
    have heq : σ * ((d : ℝ) + 1) = ρ := by
      dsimp only [σ]
      exact div_mul_cancel₀ _ (by positivity)
    nlinarith only [heq, hσ]
  have hpower : (n.divisors.card : ℝ) ^ d ≤ D ^ d * (n : ℝ) ^ ρ := by
    calc
      _ ≤ (D * (n : ℝ) ^ σ) ^ d :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hdivisor n hn.ne') d
      _ = D ^ d * (n : ℝ) ^ (σ * (d : ℝ)) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hn0]
      _ ≤ D ^ d * (n : ℝ) ^ ρ :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hn1 hσd) (pow_nonneg hD.le _)
  calc
    _ ≤ C * (D ^ d * (n : ℝ) ^ ρ) * (Real.log x) ^ E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpower hC)
        (Real.rpow_nonneg hlogpos.le _)
    _ ≤ C * (D ^ d * (T * x) ^ ρ) * (Real.log x) ^ E := by
      gcongr
    _ = (K * (Real.log x) ^ E) * x ^ ρ := by
      rw [Real.mul_rpow hT.le hxpos.le]
      dsimp only [K]
      ring
    _ ≤ x ^ ρ * x ^ ρ := mul_le_mul_of_nonneg_right hsmall
      (Real.rpow_nonneg hxpos.le _)
    _ = x ^ (ε / 100) := by
      rw [← Real.rpow_add hxpos]
      congr 1
      dsimp only [ρ]
      ring
end

-- PrimeGaps186.lean 115891 .. 115912
theorem denseDivisibility_mono_scale
    {r N : ℕ} {Y Z : Set.Ici (1 : ℝ)}
    (hYZ : (Y : ℝ) ≤ (Z : ℝ))
    (hN : Nonempty (DenseDivisibilityWitness Y r N)) :
    Nonempty (DenseDivisibilityWitness Z r N) := by
  induction r using Nat.strong_induction_on generalizing N Y Z with
  | h r ih =>
    cases r with
    | zero => exact ⟨.zero (denseDivisibility_pos hN)⟩
    | succ r =>
      have hYpos : 0 < (Y : ℝ) := zero_lt_one.trans_le Y.property
      have hNpos : 0 < N := denseDivisibility_pos hN
      apply denseDivisibility_succ_of_small_targets hNpos
      · intro s hsr
        exact ih s (by omega) hYZ (denseDivisibility_mono_order hN (by omega))
      · intro j k hjk X hX hXN
        have hXY : X ≤ (Y : ℝ) * N :=
          hXN.trans (le_mul_of_one_le_left (Nat.cast_nonneg N) Y.property)
        obtain ⟨u, v, huv, hu, hv, hlo, hhi⟩ :=
          (denseDivisibility_succ_iff.mp hN).2 j k hjk X hX hXY
        refine ⟨u, v, huv, ih j (by omega) hYZ hu, ih k (by omega) hYZ hv, ?_, hhi⟩
        exact (div_le_div_of_nonneg_left (zero_le_one.trans hX) hYpos hYZ).trans hlo

-- PrimeGaps186.lean 116089 .. 116479
section
open scoped ContDiff
theorem exists_rough_lower_order_factorization
    (j : ℕ) (hj : j = 1 ∨ j = 2) (Y Z : Set.Ici (1 : ℝ))
    (B n : ℕ) (T : ℝ) (hT : 1 ≤ T) (hTn : T ≤ (n : ℝ))
    (hn : Squarefree n) (hdense : Nonempty (DenseDivisibilityWitness Y j n))
    (hsmall : (smallPrimePart B n : ℝ) ≤ (Z : ℝ)) :
    ∃ q r : ℕ, n = q * r ∧ 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧
      T / (Y : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ T * (Z : ℝ) ∧
      (∀ p ∈ q.primeFactors, B < p) ∧
      Nonempty (DenseDivisibilityWitness (inflatedScale Y Z) (j - 1) q) ∧
      Nonempty (DenseDivisibilityWitness Y 1 (q * r)) := by
  classical
  have hjpos : 0 < j := by rcases hj with rfl | rfl <;> norm_num
  have hYpos : 0 < (Y : ℝ) := zero_lt_one.trans_le Y.property
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  have hTlarge : T ≤ (Y : ℝ) * (n : ℝ) :=
    hTn.trans (by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (Y : ℝ) from Y.property)
          (Nat.cast_nonneg n))
  have hsucc : Nonempty (DenseDivisibilityWitness Y ((j - 1) + 1) n) := by
    simpa only [Nat.sub_add_cancel hjpos] using hdense
  obtain ⟨q₀, r₀, hprod₀, hqdense₀, hrdense₀, hrlo, hrhi⟩ :=
    (denseDivisibility_succ_iff.mp hsucc).2 (j - 1) 0 (by omega) T hT hTlarge
  have hq₀pos : 0 < q₀ := denseDivisibility_pos hqdense₀
  have hr₀pos : 0 < r₀ := denseDivisibility_pos hrdense₀
  have hq₀dvd : q₀ ∣ n := ⟨r₀, hprod₀⟩
  have hq₀sf : Squarefree q₀ := hn.squarefree_of_dvd hq₀dvd
  let s := smallPrimePart B n
  let g := q₀.gcd s
  let q := q₀ / g
  let r := r₀ * g
  have hspos : 0 < s :=
    Finset.prod_pos fun p hp =>
      Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left s hq₀pos
  have hqpos : 0 < q := Nat.div_gcd_pos_of_pos_left s hq₀pos
  have hrpos : 0 < r := Nat.mul_pos hr₀pos hgpos
  have hqg : q * g = q₀ := Nat.div_mul_cancel (Nat.gcd_dvd_left q₀ s)
  have hprod : n = q * r := by
    calc
      n = q₀ * r₀ := hprod₀
      _ = (q * g) * r₀ := by rw [hqg]
      _ = q * r := by dsimp only [r]; ac_rfl
  have hsFactors : s.primeFactors = n.primeFactors.filter (fun p => p ≤ B) :=
    Nat.primeFactors_prod fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hqFactors : q.primeFactors = q₀.primeFactors \ s.primeFactors :=
    Nat.primeFactors_div_gcd hq₀sf hspos.ne'
  have hrough : ∀ p ∈ q.primeFactors, B < p := by
    intro p hp
    rw [hqFactors] at hp
    obtain ⟨hpq₀, hpnotS⟩ := Finset.mem_sdiff.mp hp
    have hpn : p ∈ n.primeFactors :=
      Nat.primeFactors_mono hq₀dvd hn.ne_zero hpq₀
    by_contra hnot
    exact hpnotS (by
      rw [hsFactors]
      exact Finset.mem_filter.mpr ⟨hpn, Nat.le_of_not_gt hnot⟩)
  have hgOne : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hgpos
  have hgSmall : (g : ℝ) ≤ (Z : ℝ) := by
    exact (show (g : ℝ) ≤ (s : ℝ) by exact_mod_cast Nat.gcd_le_right q₀ hspos).trans
      hsmall
  have hscale : (g : ℝ) * (Y : ℝ) ≤ (inflatedScale Y Z : ℝ) := by
    change (g : ℝ) * (Y : ℝ) ≤ (Y : ℝ) * (Z : ℝ)
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hgSmall hYpos.le
  have hqdense : Nonempty (DenseDivisibilityWitness (inflatedScale Y Z) (j - 1) q) := by
    rcases hj with rfl | rfl
    · exact ⟨.zero hqpos⟩
    · exact single_dense_div hqdense₀ hgpos (Nat.gcd_dvd_left q₀ s) hscale
  have hrLower : T / (Y : ℝ) ≤ (r : ℝ) := by
    calc
      T / (Y : ℝ) ≤ (r₀ : ℝ) := hrlo
      _ ≤ (r₀ : ℝ) * (g : ℝ) := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hgOne (Nat.cast_nonneg r₀)
      _ = (r : ℝ) := by simp only [r, Nat.cast_mul]
  have hrUpper : (r : ℝ) ≤ T * (Z : ℝ) := by
    calc
      (r : ℝ) = (r₀ : ℝ) * (g : ℝ) := by simp only [r, Nat.cast_mul]
      _ ≤ T * (g : ℝ) := mul_le_mul_of_nonneg_right hrhi (Nat.cast_nonneg g)
      _ ≤ T * (Z : ℝ) := mul_le_mul_of_nonneg_left hgSmall hTpos.le
  refine ⟨q, r, hprod, hqpos, hrpos,
    Nat.coprime_of_squarefree_mul (hprod ▸ hn), hrLower, hrUpper, hrough, hqdense, ?_⟩
  rw [← hprod]
  exact denseDivisibility_mono_order hdense hjpos

theorem select_rough_lower_order_factor_family
    (j : ℕ) (hj : j = 1 ∨ j = 2) (Y Z : Set.Ici (1 : ℝ))
    (B : ℕ) (T : ℝ) (hT : 1 ≤ T) (E : Finset ℕ)
    (hE : ∀ n ∈ E, Squarefree n ∧ T ≤ (n : ℝ) ∧
      Nonempty (DenseDivisibilityWitness Y j n) ∧
      (smallPrimePart B n : ℝ) ≤ (Z : ℝ)) :
    ∃ S : Finset (ℕ × ℕ),
      (∀ F : ℕ → ℝ, (∑ n ∈ E, F n) = ∑ p ∈ S, F (p.1 * p.2)) ∧
      Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) S ∧
      ∀ p ∈ S, p.1 * p.2 ∈ E ∧ 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 ∧
        T / (Y : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ T * (Z : ℝ) ∧
        (∀ t ∈ p.1.primeFactors, B < t) ∧
        Nonempty (DenseDivisibilityWitness (inflatedScale Y Z) (j - 1) p.1) ∧
        Nonempty (DenseDivisibilityWitness Y 1 (p.1 * p.2)) := by
  classical
  have hex : ∀ n : ℕ, ∃ q r : ℕ, n ∈ E → n = q * r ∧
      0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧
      T / (Y : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ T * (Z : ℝ) ∧
      (∀ p ∈ q.primeFactors, B < p) ∧
      Nonempty (DenseDivisibilityWitness (inflatedScale Y Z) (j - 1) q) ∧
      Nonempty (DenseDivisibilityWitness Y 1 (q * r)) := by
    intro n
    by_cases hn : n ∈ E
    · obtain ⟨hnSq, hTn, hdn, hsmall⟩ := hE n hn
      obtain ⟨q, r, hqr⟩ :=
        exists_rough_lower_order_factorization j hj Y Z B n T hT hTn hnSq hdn hsmall
      exact ⟨q, r, fun _ => hqr⟩
    · exact ⟨0, 0, fun h => (hn h).elim⟩
  choose q r hqr using hex
  let pick : ℕ → ℕ × ℕ := fun n => (q n, r n)
  have hinj : Set.InjOn pick E := by
    intro n hn m hm hnm
    exact (hqr n hn).1.trans
      ((congrArg (fun p : ℕ × ℕ => p.1 * p.2) hnm).trans (hqr m hm).1.symm)
  refine ⟨E.image pick, ?_, ?_, ?_⟩
  · intro F
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro n hn
    exact congrArg F (hqr n hn).1
  · intro p hp p' hp' heq
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp'
    exact congrArg pick ((hqr n hn).1.trans (heq.trans (hqr m hm).1.symm))
  · intro p hp
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
    refine ⟨?_, (hqr n hn).2⟩
    simpa only [pick, ← (hqr n hn).1] using hn

theorem lower_order_parameter_retreat
    (j : ℕ) («ω» δ σ : ℝ) (hω : 0 < «ω») (hδ : 0 < δ)
    (hI : (j = 1 ∧ 54 * «ω» + 15 * δ + 5 * σ < 1) ∨
      (j = 2 ∧ 56 * «ω» + 16 * δ + 4 * σ < 1))
    (hII : 68 * «ω» + 14 * δ < 1) :
    ∃ ω' δ' c ρ : ℝ,
      «ω» < ω' ∧ δ < δ' ∧ 0 < c ∧ 0 < ρ ∧
      100 * ρ < c ∧ δ + 100 * ρ < δ' ∧
      ((j = 1 ∧ 54 * ω' + 15 * δ' + 5 * σ + 10000 * ρ < 1) ∨
        (j = 2 ∧ 56 * ω' + 16 * δ' + 4 * σ + 10000 * ρ < 1)) ∧
      68 * ω' + 14 * δ' + 100 * c + 10000 * ρ < 1 ∧
      σ < 1 / 4 ∧
      0 < 1 / 2 - 2 * σ - 2 * ω' - δ' - 100 * ρ ∧
      0 < 1 - 2 * σ - 3 * δ' - 100 * ρ ∧
      ((68 * ω' + 14 * δ' - 1) / 4 + 5 * c / 2 + 25 * ρ / 2 < -10 * ρ) ∧
      ((20 * ω' + 6 * δ' - 1) / 2 + c + 11 * ρ < -10 * ρ) ∧
      ((16 * ω' + 6 * δ' + 2 * σ - 1) / 2 + 11 * ρ < -10 * ρ) ∧
      (j = 1 → (54 * ω' + 15 * δ' + 5 * σ - 1) / 6 + 9 * ρ < -10 * ρ) ∧
      (j = 2 → (56 * ω' + 16 * δ' + 4 * σ - 1) / 6 + 19 * ρ / 2 < -10 * ρ) := by
  let μ : ℝ := if j = 1 then 1 - 54 * «ω» - 15 * δ - 5 * σ
    else 1 - 56 * «ω» - 16 * δ - 4 * σ
  have hμ : 0 < μ := by
    rcases hI with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> norm_num [μ] <;> linarith
  let e : ℝ := min «ω» (min δ (min μ (1 - 68 * «ω» - 14 * δ))) / 1000000
  have he : 0 < e := by
    dsimp only [e]
    exact div_pos (lt_min hω (lt_min hδ (lt_min hμ (by linarith)))) (by norm_num)
  have heμ : 1000000 * e ≤ μ := by
    have h : min «ω» (min δ (min μ (1 - 68 * «ω» - 14 * δ))) ≤ μ :=
      (min_le_right «ω» _).trans
      ((min_le_right δ _).trans (min_le_left μ _))
    dsimp only [e]
    linarith
  have heII : 1000000 * e ≤ 1 - 68 * «ω» - 14 * δ := by
    have h : min «ω» (min δ (min μ (1 - 68 * «ω» - 14 * δ))) ≤
        1 - 68 * «ω» - 14 * δ := (min_le_right «ω» _).trans
      ((min_le_right δ _).trans (min_le_right μ _))
    dsimp only [e]
    linarith
  let ω' := «ω» + e
  let δ' := δ + e
  let c := e
  let ρ := e / 1000
  have hω' : 0 < ω' := add_pos hω he
  have hδ' : 0 < δ' := add_pos hδ he
  have hc : 0 < c := he
  have hρ : 0 < ρ := div_pos he (by norm_num)
  have hI' : (j = 1 ∧ 54 * ω' + 15 * δ' + 5 * σ + 10000 * ρ < 1) ∨
      (j = 2 ∧ 56 * ω' + 16 * δ' + 4 * σ + 10000 * ρ < 1) := by
    rcases hI with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · refine Or.inl ⟨rfl, ?_⟩
      norm_num [μ] at heμ
      dsimp only [ω', δ', ρ]
      linarith
    · refine Or.inr ⟨rfl, ?_⟩
      norm_num [μ] at heμ
      dsimp only [ω', δ', ρ]
      linarith
  have hII' : 68 * ω' + 14 * δ' + 100 * c + 10000 * ρ < 1 := by
    dsimp only [ω', δ', c, ρ]
    linarith
  have hσquarter : σ < 1 / 4 := by
    rcases hI' with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  have hlength : 0 < 1 / 2 - 2 * σ - 2 * ω' - δ' - 100 * ρ := by
    rcases hI' with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  have hcube : 0 < 1 - 2 * σ - 3 * δ' - 100 * ρ := by
    rcases hI' with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  have hsecondary : (16 * ω' + 6 * δ' + 2 * σ - 1) / 2 + 11 * ρ < -10 * ρ := by
    rcases hI' with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  refine ⟨ω', δ', c, ρ, by dsimp only [ω']; linarith,
    by dsimp only [δ']; linarith, hc, hρ,
    by dsimp only [ρ, c]; linarith,
    by dsimp only [ρ, δ']; linarith,
    hI', hII', hσquarter, hlength, hcube, by linarith, by linarith, hsecondary, ?_, ?_⟩
  · intro hj
    rcases hI' with ⟨_, h⟩ | ⟨hj', _⟩
    · linarith
    · omega
  · intro hj
    rcases hI' with ⟨hj', _⟩ | ⟨_, h⟩
    · omega
    · linarith

theorem lower_order_cost_exponents
    («ω» δ σ c ρ m γ r q : ℝ) (hρ : 0 ≤ ρ)
    (hMN : 1 - ρ ≤ m + γ) (hN : 1 / 2 - σ ≤ γ) (hNhi : γ ≤ 1 / 2)
    (hRlo : γ - δ - 6 * ρ ≤ r) (hRhi : r ≤ γ - 4 * ρ)
    (hRQ : r + q ≤ 1 / 2 + 2 * «ω» + ρ) :
    let h : ℝ := ρ + r + 2 * q - m
    (2 * h + q / 2 + r / 6 + δ / 6 - γ / 2 ≤
      (54 * «ω» + 15 * δ + 5 * σ - 1) / 6 + 100 * ρ) ∧
    (13 * h / 6 + q / 3 + r / 6 + δ / 3 + ρ / 3 - γ / 2 ≤
      (56 * «ω» + 16 * δ + 4 * σ - 1) / 6 + 100 * ρ) ∧
    (2 * h - r ≤ (16 * «ω» + 6 * δ + 2 * σ - 1) / 2 + 100 * ρ) ∧
    (h - 2 * q ≤ -2 * ρ) ∧
    (γ ≤ 1 / 2 - 2 * «ω» - c → h - q ≤ -c + 3 * ρ) ∧
    (1 / 2 - 2 * «ω» - c ≤ γ →
      (2 * h + 2 * q + r / 2 - γ ≤
        (68 * «ω» + 14 * δ - 1) / 4 + 5 * c / 2 + 100 * ρ) ∧
      (2 * h - r ≤ (20 * «ω» + 6 * δ - 1) / 2 + c + 100 * ρ)) := by
  dsimp only
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · intro hγ
    linarith
  · intro hγ
    exact ⟨by linarith, by linarith⟩

theorem lower_order_normalized_cost_bounds
    (x M N R Q H «ω» δ σ c ρ : ℝ)
    (hx : 1 < x) (hM : 0 < M) (hN : 0 < N) (hR : 0 < R) (hQ : 0 < Q)
    (hH : 0 ≤ H) (hρ : 0 ≤ ρ)
    (hMN : x ^ (1 - ρ) ≤ M * N)
    (hNlo : x ^ (1 / 2 - σ) ≤ N) (hNhi : N ≤ x ^ (1 / 2 : ℝ))
    (hRlo : x ^ (-δ - 6 * ρ) * N ≤ R)
    (hRhi : R ≤ x ^ (-4 * ρ) * N)
    (hRQ : R * Q ≤ x ^ (1 / 2 + 2 * «ω» + ρ))
    (hHscale : H ≤ x ^ ρ * R * Q ^ 2 / M) :
    H ^ 2 * Real.sqrt Q * R ^ (1 / 6 : ℝ) * x ^ (δ / 6) / Real.sqrt N ≤
        x ^ ((54 * «ω» + 15 * δ + 5 * σ - 1) / 6 + 100 * ρ) ∧
    H ^ (13 / 6 : ℝ) * Q ^ (1 / 3 : ℝ) * R ^ (1 / 6 : ℝ) *
        x ^ (δ / 3 + ρ / 3) / Real.sqrt N ≤
      x ^ ((56 * «ω» + 16 * δ + 4 * σ - 1) / 6 + 100 * ρ) ∧
    H ^ 2 / R ≤ x ^ ((16 * «ω» + 6 * δ + 2 * σ - 1) / 2 + 100 * ρ) ∧
    H / Q ^ 2 ≤ x ^ (-2 * ρ) ∧
    (N ≤ x ^ (1 / 2 - 2 * «ω» - c) → H / Q ≤ x ^ (-c + 3 * ρ)) ∧
    (x ^ (1 / 2 - 2 * «ω» - c) ≤ N →
      H ^ 2 * Q ^ 2 * Real.sqrt R / N ≤
          x ^ ((68 * «ω» + 14 * δ - 1) / 4 + 5 * c / 2 + 100 * ρ) ∧
        H ^ 2 / R ≤ x ^ ((20 * «ω» + 6 * δ - 1) / 2 + c + 100 * ρ)) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  let m := Real.logb x M
  let γ := Real.logb x N
  let r := Real.logb x R
  let q := Real.logb x Q
  let h : ℝ := ρ + r + 2 * q - m
  have hMeq : x ^ m = M := Real.rpow_logb hx0 hx.ne' hM
  have hNeq : x ^ γ = N := Real.rpow_logb hx0 hx.ne' hN
  have hReq : x ^ r = R := Real.rpow_logb hx0 hx.ne' hR
  have hQeq : x ^ q = Q := Real.rpow_logb hx0 hx.ne' hQ
  have hMNexp : 1 - ρ ≤ m + γ := by
    apply (Real.rpow_le_rpow_left_iff hx).mp
    simpa only [Real.rpow_add hx0, hMeq, hNeq] using hMN
  have hNexp : 1 / 2 - σ ≤ γ := by
    apply (Real.rpow_le_rpow_left_iff hx).mp
    simpa only [hNeq] using hNlo
  have hNexpHi : γ ≤ 1 / 2 := by
    apply (Real.rpow_le_rpow_left_iff hx).mp
    simpa only [hNeq] using hNhi
  have hRexpLo : γ - δ - 6 * ρ ≤ r := by
    apply (Real.rpow_le_rpow_left_iff hx).mp
    calc
      x ^ (γ - δ - 6 * ρ) = x ^ (-δ - 6 * ρ) * N := by
        rw [← hNeq, ← Real.rpow_add hx0]
        congr 1
        ring
      _ ≤ x ^ r := by simpa only [hReq] using hRlo
  have hRexpHi : r ≤ γ - 4 * ρ := by
    apply (Real.rpow_le_rpow_left_iff hx).mp
    calc
      x ^ r ≤ x ^ (-4 * ρ) * N := by simpa only [hReq] using hRhi
      _ = x ^ (γ - 4 * ρ) := by
        rw [← hNeq, ← Real.rpow_add hx0]
        congr 1
        ring
  have hRQexp : r + q ≤ 1 / 2 + 2 * «ω» + ρ := by
    apply (Real.rpow_le_rpow_left_iff hx).mp
    simpa only [Real.rpow_add hx0, hReq, hQeq] using hRQ
  obtain ⟨heI, heII, hesecond, hecollision, heIcollision, heTypeII⟩ :=
    lower_order_cost_exponents «ω» δ σ c ρ m γ r q hρ
      hMNexp hNexp hNexpHi hRexpLo hRexpHi hRQexp
  have hHpow : H ≤ x ^ h := by
    calc
      H ≤ x ^ ρ * R * Q ^ 2 / M := hHscale
      _ = x ^ h := by
        rw [← hMeq, ← hReq, ← hQeq, ← Real.rpow_mul_natCast hx0.le,
          ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_sub hx0]
        congr 1
        dsimp only [h]
        norm_num
        ring
  have hsquare : H ^ 2 ≤ (x ^ h) ^ 2 := pow_le_pow_left₀ hH hHpow 2
  have hmainI :
      H ^ 2 * Real.sqrt Q * R ^ (1 / 6 : ℝ) * x ^ (δ / 6) / Real.sqrt N ≤
        x ^ (2 * h + q / 2 + r / 6 + δ / 6 - γ / 2) := by
    calc
      _ ≤ (x ^ h) ^ 2 * Real.sqrt Q * R ^ (1 / 6 : ℝ) *
          x ^ (δ / 6) / Real.sqrt N := by gcongr
      _ = _ := by
        rw [← hQeq, ← hReq, ← hNeq]
        simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le,
          ← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0,
          ← Real.rpow_sub hx0]
        congr 1
        norm_num
        ring
  have hmainII :
      H ^ (13 / 6 : ℝ) * Q ^ (1 / 3 : ℝ) * R ^ (1 / 6 : ℝ) *
          x ^ (δ / 3 + ρ / 3) / Real.sqrt N ≤
        x ^ (13 * h / 6 + q / 3 + r / 6 + δ / 3 + ρ / 3 - γ / 2) := by
    calc
      _ ≤ (x ^ h) ^ (13 / 6 : ℝ) * Q ^ (1 / 3 : ℝ) * R ^ (1 / 6 : ℝ) *
          x ^ (δ / 3 + ρ / 3) / Real.sqrt N := by gcongr
      _ = _ := by
        rw [← hQeq, ← hReq, ← hNeq]
        simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le,
          ← Real.rpow_add hx0, ← Real.rpow_sub hx0]
        congr 1
        ring
  have hsecond : H ^ 2 / R ≤ x ^ (2 * h - r) := by
    calc
      H ^ 2 / R ≤ (x ^ h) ^ 2 / R := div_le_div_of_nonneg_right hsquare hR.le
      _ = x ^ (2 * h - r) := by
        rw [← hReq, ← Real.rpow_mul_natCast hx0.le, ← Real.rpow_sub hx0]
        congr 1
        norm_num
        ring
  have hcollision : H / Q ^ 2 ≤ x ^ (h - 2 * q) := by
    calc
      H / Q ^ 2 ≤ x ^ h / Q ^ 2 := div_le_div_of_nonneg_right hHpow (sq_nonneg Q)
      _ = x ^ (h - 2 * q) := by
        rw [← hQeq, ← Real.rpow_mul_natCast hx0.le, ← Real.rpow_sub hx0]
        congr 1
        norm_num
        ring
  refine ⟨hmainI.trans (Real.rpow_le_rpow_of_exponent_le hx.le heI),
    hmainII.trans (Real.rpow_le_rpow_of_exponent_le hx.le heII),
    hsecond.trans (Real.rpow_le_rpow_of_exponent_le hx.le hesecond),
    hcollision.trans (Real.rpow_le_rpow_of_exponent_le hx.le hecollision), ?_, ?_⟩
  · intro hNI
    have hγ : γ ≤ 1 / 2 - 2 * «ω» - c := by
      apply (Real.rpow_le_rpow_left_iff hx).mp
      simpa only [hNeq] using hNI
    calc
      H / Q ≤ x ^ h / Q := div_le_div_of_nonneg_right hHpow hQ.le
      _ = x ^ (h - q) := by
        rw [← hQeq]
        exact (Real.rpow_sub hx0 h q).symm
      _ ≤ x ^ (-c + 3 * ρ) := Real.rpow_le_rpow_of_exponent_le hx.le (heIcollision hγ)
  · intro hNII
    have hγ : 1 / 2 - 2 * «ω» - c ≤ γ := by
      apply (Real.rpow_le_rpow_left_iff hx).mp
      simpa only [hNeq] using hNII
    obtain ⟨hlead, hsecondary⟩ := heTypeII hγ
    refine ⟨?_, hsecond.trans (Real.rpow_le_rpow_of_exponent_le hx.le hsecondary)⟩
    calc
      H ^ 2 * Q ^ 2 * Real.sqrt R / N ≤ (x ^ h) ^ 2 * Q ^ 2 * Real.sqrt R / N := by
        gcongr
      _ = x ^ (2 * h + 2 * q + r / 2 - γ) := by
        rw [← hQeq, ← hReq, ← hNeq]
        simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le,
          ← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0,
          ← Real.rpow_sub hx0]
        congr 1
        norm_num
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx.le hlead
end

-- PrimeGaps186.lean 117035 .. 117076
section
open scoped ContDiff
theorem lower_order_correlation_length_gates
    (x N R Q «ω» δ σ ρ : ℝ) (hx : 1 < x)
    (hN : 0 < N) (hR : 0 < R) (hQ : 0 < Q)
    (htwo : 2 ≤ x ^ ρ) (hNlo : x ^ (1 / 2 - σ) ≤ N)
    (hRlo : x ^ (-δ - 6 * ρ) * N ≤ R)
    (hRQ : R * Q ≤ x ^ (1 / 2 + 2 * «ω» + ρ))
    (hlength : 0 ≤ 1 / 2 - 2 * σ - 2 * «ω» - δ - 8 * ρ)
    (hcube : 0 ≤ 1 - 2 * σ - 3 * δ - 18 * ρ) :
    2 * Q ≤ N ∧ N ≤ R ^ 3 := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  let γ := Real.logb x N
  let r := Real.logb x R
  let q := Real.logb x Q
  have hNeq : x ^ γ = N := Real.rpow_logb hx0 hx.ne' hN
  have hReq : x ^ r = R := Real.rpow_logb hx0 hx.ne' hR
  have hQeq : x ^ q = Q := Real.rpow_logb hx0 hx.ne' hQ
  have hγ : 1 / 2 - σ ≤ γ := by
    apply (Real.rpow_le_rpow_left_iff hx).mp
    simpa only [hNeq] using hNlo
  have hr : γ - δ - 6 * ρ ≤ r := by
    apply (Real.rpow_le_rpow_left_iff hx).mp
    calc
      x ^ (γ - δ - 6 * ρ) = x ^ (-δ - 6 * ρ) * N := by
        rw [← hNeq, ← Real.rpow_add hx0]
        congr 1
        ring
      _ ≤ x ^ r := by simpa only [hReq] using hRlo
  have hqr : r + q ≤ 1 / 2 + 2 * «ω» + ρ := by
    apply (Real.rpow_le_rpow_left_iff hx).mp
    simpa only [Real.rpow_add hx0, hReq, hQeq] using hRQ
  constructor
  · calc
      2 * Q ≤ x ^ ρ * Q := mul_le_mul_of_nonneg_right htwo hQ.le
      _ = x ^ (ρ + q) := by rw [← hQeq, Real.rpow_add hx0]
      _ ≤ x ^ γ := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
      _ = N := hNeq
  · calc
      N = x ^ γ := hNeq.symm
      _ ≤ x ^ (r * (3 : ℕ)) := Real.rpow_le_rpow_of_exponent_le hx.le (by
        norm_num only [Nat.cast_ofNat]
        linarith)
      _ = R ^ 3 := by rw [Real.rpow_mul_natCast hx0.le, hReq]
end

-- PrimeGaps186.lean 117672 .. 118355
section
open scoped ContDiff
theorem sourceLowerTypeIOne_normalized_envelope
    (δ x H N R Q r q P Y E : ℝ)
    (hx : 1 ≤ x) (hH : 0 < H) (hN : 0 < N) (hR : 0 < R) (hQ : 0 < Q)
    (hr : R ≤ r) (hq : 1 ≤ q) (hP : 0 < P) (hY : 0 < Y)
    (hYx : Y ≤ x ^ δ) (hPupper : P ≤ 16 * R * Q ^ 3 / q ^ 2)
    (h₁ : H ^ 2 * Real.sqrt Q * R ^ (1 / 6 : ℝ) *
      x ^ (δ / 6) / Real.sqrt N ≤ E)
    (h₂ : H ^ 2 / R ≤ E) (h₃ : H / Q ≤ E) :
    (N / q) *
        ((5 * H) ^ 2 * (2 * Q / q) ^ 2 *
            (Real.sqrt (N / q) * (P * Y) ^ (1 / 6 : ℝ)) +
          (N / q / r) * (5 * H) * (2 * Q / q) * (4 * H * Q / q + r)) ≤
      250 * (N * Q / q) ^ 2 * E := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hrpos : 0 < r := hR.trans_le hr
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have hlogP := Real.log_le_log hP hPupper
  have hlogY := Real.log_le_log hY hYx
  simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow,
    Real.log_rpow, Nat.cast_ofNat, hlog16] at hlogP hlogY
  have hdeep : (N / q) * (5 * H) ^ 2 * (2 * Q / q) ^ 2 *
      (Real.sqrt (N / q) * (P * Y) ^ (1 / 6 : ℝ)) ≤
        200 * (N * Q / q) ^ 2 *
          (H ^ 2 * Real.sqrt Q * R ^ (1 / 6 : ℝ) *
            x ^ (δ / 6) / Real.sqrt N) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    have hlog200 : Real.log 200 = 3 * Real.log 2 + 2 * Real.log 5 := by
      rw [show (200 : ℝ) = 2 ^ 3 * 5 ^ 2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      norm_num
    simp (disch := positivity) only [Real.sqrt_eq_rpow, Real.log_div, Real.log_mul,
      Real.log_pow, Real.log_rpow, Nat.cast_ofNat, hlog200]
    nlinarith only [hlogP, hlogY, hlogq, hlog2]
  have hq₂ : 1 ≤ q ^ 2 := one_le_pow₀ hq
  have hsecond : H ^ 2 / (q ^ 2 * r) ≤ E :=
    (div_le_div_of_nonneg_left (sq_nonneg H) hR
      (hr.trans (le_mul_of_one_le_left hrpos.le hq₂))).trans h₂
  have hthird : H / (q * Q) ≤ E :=
    (div_le_div_of_nonneg_left hH.le hQ
      (le_mul_of_one_le_left hQ.le hq)).trans h₃
  have hmean : (N / q) * (N / q / r) * (5 * H) * (2 * Q / q) *
      (4 * H * Q / q + r) ≤ (N * Q / q) ^ 2 * (40 * E + 10 * E) := by
    calc
      _ = (N * Q / q) ^ 2 *
          (40 * (H ^ 2 / (q ^ 2 * r)) + 10 * (H / (q * Q))) := by
        field_simp [hqpos.ne', hrpos.ne', hQ.ne']
        ring
      _ ≤ _ := by gcongr
  calc
    _ = (N / q) * (5 * H) ^ 2 * (2 * Q / q) ^ 2 *
        (Real.sqrt (N / q) * (P * Y) ^ (1 / 6 : ℝ)) +
          (N / q) * (N / q / r) * (5 * H) * (2 * Q / q) *
            (4 * H * Q / q + r) := by ring
    _ ≤ 200 * (N * Q / q) ^ 2 * E + (N * Q / q) ^ 2 * (40 * E + 10 * E) :=
      add_le_add (hdeep.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))) hmean
    _ = _ := by ring

open Classical in
theorem sourceLowerTypeIOne_geometry
    («ω» δ σ ρ x M N R Q H γ : ℝ) (r q₀ q₁ : ℕ)
    (hω : 0 < «ω») (hδ : 0 < δ) (hσ : 0 ≤ σ) (hρ : 0 < ρ)
    (hmargin : 54 * «ω» + 15 * δ + 5 * σ + 10000 * ρ < 1)
    (hx : 16 ≤ x) (hxρ : 2 ≤ x ^ ρ)
    (hM : 0 < M) (hN : 0 < N) (hR : 0 < R) (hQ : 0 < Q)
    (hq₀ : 0 < q₀) (hq₁ : 0 < q₁)
    (hMN : x ^ (1 - ρ) ≤ M * N) (hNγ : N = x ^ γ)
    (hNR : x ^ (-δ - 6 * ρ) * N ≤ R)
    (hRN : R ≤ x ^ (-4 * ρ) * N)
    (hRQ : R * Q ≤ x ^ (1 / 2 + 2 * «ω» + ρ))
    (hγlo : 1 / 2 - σ ≤ γ) (hγhi : γ ≤ 1 / 2)
    (hRr : R ≤ (r : ℝ)) (hrR : (r : ℝ) ≤ 2 * R)
    (hH : H = x ^ ρ * R * Q ^ 2 / ((q₀ : ℝ) * M)) (hHone : 1 ≤ H)
    (hq₁Q : (q₀ : ℝ) * (q₁ : ℝ) ≤ 2 * Q) :
    let HN : ℕ := ⌊2 * H⌋₊
    let KN : ℕ := ⌊2 * Q / (q₀ : ℝ)⌋₊
    let P₀ : ℝ := (r : ℝ) * (q₀ : ℝ) * (q₁ : ℝ) * (KN : ℝ) ^ 2
    (q₀ : ℝ) ≤ N ∧ N ≤ (r : ℝ) ^ (3 : ℝ) ∧ (r : ℝ) ≤ x ^ (10 : ℝ) ∧
      (HN : ℝ) * (KN : ℝ) ≤ x ^ (10 : ℝ) ∧ P₀ ≤ x ^ (10 : ℝ) ∧
      P₀ ≤ 16 * R * Q ^ 3 / (q₀ : ℝ) ^ 2 ∧
      (HN : ℝ) * (KN : ℝ) ≤ 4 * H * Q / (q₀ : ℝ) := by
  intro HN KN P₀
  have hxgt : 1 < x := by linarith only [hx]
  have hxpos : 0 < x := by linarith only [hx]
  have hqpos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hqone : 1 ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hq₁one : 1 ≤ (q₁ : ℝ) := by exact_mod_cast hq₁
  have hrpos : 0 < (r : ℝ) := hR.trans_le hRr
  have hHpos : 0 < H := zero_lt_one.trans_le hHone
  have hNlo : x ^ (1 / 2 - σ) ≤ N := by
    rw [hNγ]
    exact Real.rpow_le_rpow_of_exponent_le hxgt.le hγlo
  obtain ⟨hQN, hNRcube⟩ := lower_order_correlation_length_gates
    x N R Q «ω» δ σ ρ hxgt hN hR hQ hxρ hNlo hNR hRQ
      (by linarith only [hmargin, hω, hδ, hσ, hρ])
      (by linarith only [hmargin, hω, hδ, hσ, hρ])
  have hqQ : (q₀ : ℝ) ≤ 2 * Q :=
    (le_mul_of_one_le_right hqpos.le hq₁one).trans hq₁Q
  have hqN : (q₀ : ℝ) ≤ N := hqQ.trans hQN
  have hNr : N ≤ (r : ℝ) ^ (3 : ℝ) := by
    calc
      N ≤ (r : ℝ) ^ 3 := hNRcube.trans (pow_le_pow_left₀ hR.le hRr 3)
      _ = (r : ℝ) ^ (3 : ℝ) := (Real.rpow_natCast (r : ℝ) 3).symm
  have hNhi : N ≤ x ^ (1 / 2 : ℝ) := by
    rw [hNγ]
    exact Real.rpow_le_rpow_of_exponent_le hxgt.le hγhi
  have hRhi : R ≤ x ^ (1 / 2 : ℝ) := by
    apply hRN.trans
    have hp : x ^ (-4 * ρ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hxgt.le (by linarith)
    exact (mul_le_of_le_one_left hN.le hp).trans hNhi
  have hlogx : 0 < Real.log x := Real.log_pos hxgt
  have hlogR := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hxpos _) hN) hNR
  have hlogRQ := Real.log_le_log (mul_pos hR hQ) hRQ
  have hlogNlo := Real.log_le_log (Real.rpow_pos_of_pos hxpos _) hNlo
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow] at hlogR hlogRQ hlogNlo
  have hQx : Q ≤ x := by
    apply (Real.log_le_log_iff hQ hxpos).mp
    have he : σ + 2 * «ω» + δ + 7 * ρ ≤ 1 := by
      linarith only [hmargin, hω, hδ, hσ, hρ]
    nlinarith only [hlogR, hlogRQ, hlogNlo, he, hlogx]
  have hHx : H ≤ x ^ (3 : ℝ) := by
    apply (Real.log_le_log_iff hHpos (Real.rpow_pos_of_pos hxpos _)).mp
    have hlogH := congrArg Real.log hH
    have hlogMN := Real.log_le_log (Real.rpow_pos_of_pos hxpos _) hMN
    have hlogRhi := Real.log_le_log hR hRhi
    have hlogNhi := Real.log_le_log hN hNhi
    have hlogQ := Real.log_le_log hQ hQx
    have hlogq : 0 ≤ Real.log (q₀ : ℝ) := Real.log_nonneg hqone
    simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_pow,
      Real.log_rpow, Nat.cast_ofNat] at hlogH hlogMN hlogRhi hlogNhi ⊢
    have he : 2 * ρ + 2 ≤ 3 := by linarith only [hmargin, hω, hδ, hσ, hρ]
    nlinarith only [hlogH, hlogMN, hlogRhi, hlogNhi, hlogQ, hlogq, he, hlogx]
  have hHN : (HN : ℝ) ≤ 2 * H := Nat.floor_le (by positivity)
  have hKN : (KN : ℝ) ≤ 2 * Q / (q₀ : ℝ) := Nat.floor_le (by positivity)
  have hHK : (HN : ℝ) * (KN : ℝ) ≤ 4 * H * Q / (q₀ : ℝ) := by
    calc
      _ ≤ (2 * H) * (2 * Q / (q₀ : ℝ)) :=
        mul_le_mul hHN hKN (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hP : P₀ ≤ 16 * R * Q ^ 3 / (q₀ : ℝ) ^ 2 := by
    calc
      P₀ = (r : ℝ) * ((q₀ : ℝ) * (q₁ : ℝ)) * (KN : ℝ) ^ 2 := by
        dsimp only [P₀]
        ring
      _ ≤ (2 * R) * (2 * Q) * (2 * Q / (q₀ : ℝ)) ^ 2 := by gcongr
      _ = _ := by field_simp; ring
  have hrx : (r : ℝ) ≤ x ^ (10 : ℝ) := by
    calc
      _ ≤ 2 * R := hrR
      _ ≤ x * x ^ (1 / 2 : ℝ) := mul_le_mul (by linarith only [hx]) hRhi hR.le hxpos.le
      _ = x ^ (3 / 2 : ℝ) := by
        calc
          x * x ^ (1 / 2 : ℝ) = x ^ (1 : ℝ) * x ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
          _ = x ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hxpos _ _).symm
          _ = _ := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hxgt.le (by norm_num)
  have hHKx : (HN : ℝ) * (KN : ℝ) ≤ x ^ (10 : ℝ) := by
    calc
      _ ≤ 4 * H * Q / (q₀ : ℝ) := hHK
      _ ≤ 4 * H * Q := div_le_self (by positivity) hqone
      _ ≤ x * x ^ (3 : ℝ) * x := by gcongr; linarith only [hx]
      _ = x ^ (5 : ℝ) := by
        calc
          x * x ^ (3 : ℝ) * x = x ^ (1 : ℝ) * x ^ (3 : ℝ) * x ^ (1 : ℝ) := by
            rw [Real.rpow_one]
          _ = x ^ ((1 : ℝ) + 3 + 1) := by rw [Real.rpow_add hxpos, Real.rpow_add hxpos]
          _ = _ := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hxgt.le (by norm_num)
  have hPx : P₀ ≤ x ^ (10 : ℝ) := by
    calc
      _ ≤ 16 * R * Q ^ 3 / (q₀ : ℝ) ^ 2 := hP
      _ ≤ 16 * R * Q ^ 3 := div_le_self (by positivity) (one_le_pow₀ hqone)
      _ ≤ x * x ^ (1 / 2 : ℝ) * x ^ 3 := by gcongr
      _ = x ^ (9 / 2 : ℝ) := by
        calc
          x * x ^ (1 / 2 : ℝ) * x ^ 3 =
              x ^ (1 : ℝ) * x ^ (1 / 2 : ℝ) * x ^ (3 : ℝ) := by
            rw [Real.rpow_one, show x ^ (3 : ℝ) = x ^ 3 from Real.rpow_natCast x 3]
          _ = x ^ ((1 : ℝ) + 1 / 2 + 3) := by rw [Real.rpow_add hxpos, Real.rpow_add hxpos]
          _ = _ := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hxgt.le (by norm_num)
  exact ⟨hqN, hNr, hrx, hHKx, hPx, hP, hHK⟩

theorem sourceLowerTwo_scale_envelopes
    («ω» δ ε C x M N R Q H q γ V : ℝ)
    (hω : 0 < «ω») (hδ : 0 < δ) (hε : 0 < ε)
    (hC : 1 ≤ C) (hx : 1 ≤ x)
    (hM : 0 < M) (hN : 0 < N) (hR : 0 < R) (hQ : 0 < Q)
    (hq : 1 ≤ q) (hV : 0 < V)
    (hMN : x / C ≤ M * N) (hNγ : N = x ^ γ)
    (hNR : N ≤ C * x ^ (δ + 4 * ε) * R)
    (hRQ : R * Q ≤ C * x ^ (1 / 2 + 2 * «ω» + ε))
    (hH : H = x ^ ε * R * Q ^ 2 / (q * M))
    (hγlo : 1 / 4 + 14 * «ω» + 4 * δ + 100 * ε ≤ γ)
    (hVlo : x ^ (5 * ε) * H / q ≤ C * V) :
    H ^ (13 / 6 : ℝ) * Q ^ (1 / 3 : ℝ) * R ^ (1 / 6 : ℝ) *
        x ^ (δ / 3 + 5 * ε / 6) / N ^ (1 / 2 : ℝ) ≤ C ^ 12 * x ^ (-5 * ε) ∧
      H ^ 2 / R ≤ C ^ 12 * x ^ (-5 * ε) ∧
      H / (V * q) ≤ C ^ 12 * x ^ (-5 * ε) := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hHpos : 0 < H := by rw [hH]; positivity
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq
  have hlogMN : Real.log x - Real.log C ≤ Real.log M + Real.log N := by
    have hh := Real.log_le_log (by positivity : 0 < x / C) hMN
    simpa (disch := positivity) only [Real.log_div, Real.log_mul] using hh
  have hlogN : Real.log N = γ * Real.log x := by rw [hNγ, Real.log_rpow hxpos]
  have hlogNR : Real.log N ≤
      Real.log C + (δ + 4 * ε) * Real.log x + Real.log R := by
    have hh := Real.log_le_log hN hNR
    simpa (disch := positivity) only [Real.log_mul, Real.log_rpow] using hh
  have hlogRQ : Real.log R + Real.log Q ≤
      Real.log C + (1 / 2 + 2 * «ω» + ε) * Real.log x := by
    have hh := Real.log_le_log (mul_pos hR hQ) hRQ
    simpa (disch := positivity) only [Real.log_mul, Real.log_rpow] using hh
  have hlogH : Real.log H = ε * Real.log x + Real.log R +
      2 * Real.log Q - Real.log q - Real.log M := by
    rw [hH]
    simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_rpow, Real.log_pow]
    ring
  have hbound {z p : ℝ} (hz : 0 < z)
      (hzlog : Real.log z ≤ 12 * Real.log C + p * Real.log x) :
      z ≤ C ^ 12 * x ^ p := by
    apply (Real.log_le_log_iff hz (by positivity)).mp
    simpa (disch := positivity) only [Real.log_mul, Real.log_pow,
      Real.log_rpow, Nat.cast_ofNat] using hzlog
  have htwo : Real.log (H ^ 2 / R) ≤ 9 * Real.log C +
      (8 * «ω» + 3 * δ + 18 * ε - γ) * Real.log x := by
    simp (disch := positivity) only [Real.log_div, Real.log_pow, Nat.cast_ofNat]
    nlinarith only [hlogMN, hlogNR, hlogRQ, hlogH, hlogN, hlogq]
  have he₁ : 1 / 6 + 28 * «ω» / 3 + 8 * δ / 3 + 17 * ε -
      2 * γ / 3 ≤ -5 * ε := by linarith only [hγlo, hε]
  have he₂ : 8 * «ω» + 3 * δ + 18 * ε - γ ≤ -5 * ε := by
    linarith only [hγlo, hε, hω, hδ]
  have hlogV : 5 * ε * Real.log x + Real.log H - Real.log q ≤
      Real.log C + Real.log V := by
    have hh := Real.log_le_log (by positivity : 0 < x ^ (5 * ε) * H / q) hVlo
    simpa (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_rpow] using hh
  refine ⟨hbound (by positivity) ?_, hbound (by positivity) ?_,
    hbound (by positivity) ?_⟩
  · have hfirst :
        Real.log (H ^ (13 / 6 : ℝ) * Q ^ (1 / 3 : ℝ) * R ^ (1 / 6 : ℝ) *
          x ^ (δ / 3 + 5 * ε / 6) / N ^ (1 / 2 : ℝ)) ≤
        (55 / 6 : ℝ) * Real.log C +
          (1 / 6 + 28 * «ω» / 3 + 8 * δ / 3 + 17 * ε - 2 * γ / 3) * Real.log x := by
      simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_rpow]
      nlinarith only [hlogMN, hlogNR, hlogRQ, hlogH, hlogN, hlogq]
    nlinarith only [hfirst, mul_le_mul_of_nonneg_right he₁ hlogx, hlogC]
  · nlinarith only [htwo, mul_le_mul_of_nonneg_right he₂ hlogx, hlogC]
  · simp (disch := positivity) only [Real.log_div, Real.log_mul]
    nlinarith only [hlogV, hlogC]

open Classical in
theorem opening_lower_scale_resources (C «ω» δ ε c : ℝ)
    (hC : 1 ≤ C) (hω : 0 < «ω») (hδ : 0 < δ) (hε : 0 < ε)
    (hεhalf : ε < 1 / 2) (hc : 7 * ε < c) :
    ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp 1 ≤ x ∧ 2 ≤ x ∧ C ^ 2 ≤ x ^ (c - 7 * ε) ∧
      ∀ M N R Q γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q →
        x / C ≤ M * N → M * N ≤ C * x → N = x ^ γ →
        1 / 4 + 2 * «ω» + δ + 5 * ε ≤ γ →
        γ ≤ 1 / 2 →
        N ≤ C * x ^ (δ + 4 * ε) * R →
        R ≤ C * x ^ (-2 * ε) * N →
        R * Q ≤ C * x ^ (1 / 2 + 2 * «ω» + ε) →
        1 ≤ N ∧ N ≤ x ∧ 1 ≤ M ∧ M ≤ x ^ 2 ∧ R ≤ x ∧ Q ≤ x ∧
          4 * x ^ ε < M := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hmargin : 0 < c - 7 * ε := sub_pos.mpr hc
  have hCmargin : ∀ᶠ x : ℝ in Filter.atTop,
      C ^ 2 ≤ x ^ (c - 7 * ε) :=
    (tendsto_rpow_atTop hmargin).eventually_ge_atTop (C ^ 2)
  have hCquarter : ∀ᶠ x : ℝ in Filter.atTop, C ^ 2 ≤ x ^ (1 / 4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop
      (C ^ 2)
  have hCutoff := eventually_scale_dominates_cutoff_of_product_lower
    (1 / C) 1 (1 / 2) ε 4 (by positivity) (by norm_num) (by norm_num)
    (by linarith only [hεhalf])
  filter_upwards [Filter.eventually_ge_atTop (Real.exp 1),
    Filter.eventually_ge_atTop (2 : ℝ), hCmargin, hCquarter, hCutoff]
    with x hxe hx2 hCmarginAt hCquarterAt hCutoffAt
  refine ⟨hxe, hx2, hCmarginAt, ?_⟩
  intro M N R Q γ hM hN _hR hQ hMNlo hMNhi hNγ hγlo hγhi hNR hRupper hRQ
  have hxone : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hx2
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hγlower : 1 / 4 + 2 * «ω» + δ + 5 * ε ≤ γ := hγlo
  have hγnonneg : 0 ≤ γ := by linarith only [hγlower, hω, hδ, hε]
  have hγhalf : γ ≤ 1 / 2 := by linarith only [hγhi, hω, hδ, hε]
  have hNhalf : N ≤ x ^ (1 / 2 : ℝ) := by
    rw [hNγ]
    exact Real.rpow_le_rpow_of_exponent_le hxone hγhalf
  have hhalf : x ^ (1 / 2 : ℝ) ≤ x := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hxone (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hNone : 1 ≤ N := by
    rw [hNγ]
    exact Real.one_le_rpow hxone hγnonneg
  have hCpow : C ≤ C ^ 2 := by
    simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hC hCpos.le
  have hCquarterBound : C ≤ x ^ (1 / 4 : ℝ) := hCpow.trans hCquarterAt
  have hChalf : C ≤ x ^ (1 / 2 : ℝ) := hCquarterBound.trans
    (Real.rpow_le_rpow_of_exponent_le hxone (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2))
  have hCx : C ≤ x := hChalf.trans hhalf
  have hMcut : 4 * x ^ ε < M := hCutoffAt M N hN
    (by simpa only [one_mul] using hNhalf)
    (by simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using hMNlo)
  have hMone : 1 ≤ M := by
    have hxeone : 1 ≤ x ^ ε := Real.one_le_rpow hxone hε.le
    linarith only [hMcut, hxeone]
  have hMupper : M ≤ x ^ 2 := by
    calc
      M ≤ M * N := le_mul_of_one_le_right hM.le hNone
      _ ≤ C * x := hMNhi
      _ ≤ x * x := mul_le_mul_of_nonneg_right hCx hxpos.le
      _ = x ^ 2 := (pow_two x).symm
  have hRsmall : R ≤ x := by
    have hxnegative : x ^ (-2 * ε) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hxone (by linarith only [hε])
    calc
      R ≤ C * x ^ (-2 * ε) * N := hRupper
      _ ≤ C * 1 * N := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hxnegative hCpos.le) hN.le
      _ = C * N := by ring
      _ ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) :=
        mul_le_mul hChalf hNhalf hN.le (Real.rpow_nonneg hxpos.le _)
      _ = x := by rw [← Real.rpow_add hxpos]; norm_num
  have hQN : Q * N ≤ C ^ 2 * x ^ (1 / 2 + 2 * «ω» + δ + 5 * ε) := by
    calc
      Q * N ≤ Q * (C * x ^ (δ + 4 * ε) * R) :=
        mul_le_mul_of_nonneg_left hNR hQ.le
      _ = (C * x ^ (δ + 4 * ε)) * (R * Q) := by ring
      _ ≤ (C * x ^ (δ + 4 * ε)) * (C * x ^ (1 / 2 + 2 * «ω» + ε)) :=
        mul_le_mul_of_nonneg_left hRQ (by positivity)
      _ = C ^ 2 * (x ^ (δ + 4 * ε) * x ^ (1 / 2 + 2 * «ω» + ε)) := by ring
      _ = C ^ 2 * x ^ (1 / 2 + 2 * «ω» + δ + 5 * ε) := by
        rw [← Real.rpow_add hxpos,
          show δ + 4 * ε + (1 / 2 + 2 * «ω» + ε) =
            1 / 2 + 2 * «ω» + δ + 5 * ε by ring]
  have hQsmall : Q ≤ x := by
    have hpower : 1 / 2 + 2 * «ω» + δ + 5 * ε - γ ≤ 1 / 4 := by
      linarith only [hγlower, hω, hδ, hε]
    calc
      Q ≤ (C ^ 2 * x ^ (1 / 2 + 2 * «ω» + δ + 5 * ε)) / N :=
        (le_div_iff₀ hN).mpr hQN
      _ = C ^ 2 * x ^ (1 / 2 + 2 * «ω» + δ + 5 * ε - γ) := by
        rw [hNγ, mul_div_assoc, ← Real.rpow_sub hxpos]
      _ ≤ C ^ 2 * x ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hxone hpower) (sq_nonneg C)
      _ ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hCquarterAt (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
      _ ≤ x := hhalf
  exact ⟨hNone, hNhalf.trans hhalf, hMone, hMupper, hRsmall, hQsmall, hMcut⟩

open Classical in
theorem opening_lower_diagonal
    (d : ℕ) («ω» δ ε K T Bβ L Eβ Eψ A : ℝ)
    (hω : 0 < «ω») (hδ : 0 < δ) (hε : 0 < ε)
    (hK : 1 ≤ K) (hT : 0 < T) (hBβ : 0 ≤ Bβ) (hL : 0 ≤ L)
    (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (γ M Q R : ℝ) (N : ℕ),
        4 * «ω» + δ + 6 * ε ≤ γ →
        γ ≤ 1 / 2 →
        0 < M → 0 < Q → 0 < R →
        x / K ≤ M * x ^ γ → M * x ^ γ ≤ K * x →
        x ^ (-δ - 4 * ε) * x ^ γ / K ≤ R →
        R ≤ K * x ^ (-2 * ε) * x ^ γ →
        R * Q ≤ K * x ^ (1 / 2 + 2 * «ω» + ε) →
        (N : ℝ) ≤ K * x ^ γ →
        ∀ (S : Finset (ℕ × ℕ)) (β : ℕ →₀ ℂ) (c : ℕ × ℕ → ℂ),
          β.support ⊆ Finset.Icc 1 N →
          (∀ n ∈ β.support,
            ‖β n‖ ≤ Bβ * (n.divisors.card : ℝ) ^ d * (Real.log x) ^ Eβ) →
          (∀ p ∈ S, ‖c p‖ ≤ 1) →
          (∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 ∧
            Q ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * Q ∧
            R ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * R) →
          ∀ (a b₁ b₂ : ℕ) (ψ : ℝ → ℝ),
            (∀ t : ℝ, |ψ t| ≤ L * (Real.log x) ^ Eψ) →
            let sm : Finset ℕ := Finset.Icc 1 ⌊T * M⌋₊
            let w : ℕ → ℝ := fun n => ψ ((n : ℝ) / M)
            (∑ r ∈ S.image Prod.snd,
              ∑ p₁ ∈ S.filter (fun p => p.2 = r),
                ∑ p₂ ∈ S.filter (fun p => p.2 = r),
                  ‖c p₁ * star (c p₂) *
                    (∑ n ∈ β.support, β n * star (β n) *
                      (mixedFiberMass sm w p₁.1 p₂.1 r a b₁ b₂ n n : ℂ))‖) ≤
              M * (x ^ γ) ^ 2 / R * (Real.log x) ^ (-A) := by
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨C, hC, hfinite⟩ := mixedFiberMass_diagonal_family_subpower_majorant d ε hε
  let F : ℝ := T * K ^ 2
  let H : ℝ := 24 * F + 8 * K ^ 3
  let D : ℝ := C * Bβ ^ 2 * L * F ^ ε * H
  let E : ℝ := 2 * Eβ + Eψ + 4
  have hF : 0 < F := by dsimp [F]; positivity
  have hsmall : ∀ᶠ x : ℝ in Filter.atTop,
      ‖D * K ^ 2 * (Real.log x) ^ (E + A)‖ ≤ ‖x ^ ε‖ :=
    ((isLittleO_log_rpow_rpow_atTop (E + A) hε).const_mul_left
      (D * K ^ 2)).eventuallyLE
  have hlarge : ∀ᶠ x : ℝ in Filter.atTop, 2 * K ^ 2 ≤ x ^ ((1 : ℝ) / 2) :=
    (tendsto_rpow_atTop one_half_pos).eventually_ge_atTop _
  filter_upwards [hsmall, hlarge, Filter.eventually_ge_atTop (Real.exp 1)]
    with x hxsmall hxlarge hx
  intro γ M Q R N hγlower hγupper hM hQ hR hMNlower hMNupper hRlower hRupper hRQ hN
    S β c hsupport hβ hc hS a b₁ b₂ ψ hψ sm w
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hxone : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx
  have hlogone : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have hlog : 0 ≤ Real.log x := zero_le_one.trans hlogone
  have hlogpos : 0 < Real.log x := zero_lt_one.trans_le hlogone
  have hdecay : 0 ≤ (Real.log x) ^ (-A) := by
    rw [Real.rpow_neg hlog]
    exact inv_nonneg.mpr (zero_le_one.trans (Real.one_le_rpow hlogone hA))
  have hγpos : 0 < γ := by linarith only [hγlower, hω, hδ, hε]
  have hxγ : 0 < x ^ γ := zero_lt_one.trans_le (Real.one_le_rpow hxone hγpos.le)
  let U : ℕ := ⌊2 * Q⌋₊
  let V : ℕ := ⌊2 * R⌋₊
  let X : ℕ := ⌊T * M⌋₊ * N
  have hUcap : (U : ℝ) ≤ 2 * Q := Nat.floor_le (by positivity)
  have hVcap : (V : ℝ) ≤ 2 * R := Nat.floor_le (by positivity)
  have hX : (X : ℝ) ≤ F * x := by
    calc
      _ = (⌊T * M⌋₊ : ℝ) * (N : ℝ) := Nat.cast_mul _ _
      _ ≤ (T * M) * (K * x ^ γ) :=
        mul_le_mul (Nat.floor_le (by positivity)) hN
          (Nat.cast_nonneg N) (mul_nonneg hT.le hM.le)
      _ = T * K * (M * x ^ γ) := by ring
      _ ≤ T * K * (K * x) :=
        mul_le_mul_of_nonneg_left hMNupper (mul_nonneg hT.le hKpos.le)
      _ = F * x := by dsimp [F]; ring
  have hQbound : Q ≤ K ^ 2 * x ^ (1 / 2 + 2 * «ω» + δ + 5 * ε - γ) := by
    calc
      _ ≤ (K * x ^ (1 / 2 + 2 * «ω» + ε)) /
          (x ^ (-δ - 4 * ε) * x ^ γ / K) := by
        apply (le_div_iff₀ (by positivity)).mpr
        simpa only [mul_comm] using
          (mul_le_mul_of_nonneg_right hRlower hQ.le).trans hRQ
      _ = K ^ 2 *
          (x ^ (1 / 2 + 2 * «ω» + ε) / (x ^ (-δ - 4 * ε) * x ^ γ)) := by
        rw [div_div_eq_mul_div]
        ring
      _ = K ^ 2 * x ^ (1 / 2 + 2 * «ω» + δ + 5 * ε - γ) := by
        rw [← Real.rpow_add hxpos, ← Real.rpow_sub hxpos]
        congr 2
        ring
  have hQhalf : Q ≤ K ^ 2 * x ^ ((1 : ℝ) / 2) :=
    hQbound.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hxone
        (by linarith only [hγlower, hω, hδ, hε])) (sq_nonneg K))
  have hRhalf : R ≤ K ^ 2 * x ^ ((1 : ℝ) / 2) := by
    calc
      _ ≤ K * x ^ (-2 * ε) * x ^ γ := hRupper
      _ = K * x ^ (γ - 2 * ε) := by
        rw [mul_assoc, ← Real.rpow_add hxpos]
        congr 2
        ring
      _ ≤ K * x ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hxone (by linarith)) hKpos.le
      _ ≤ K ^ 2 * x ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ hK two_ne_zero)
          (Real.rpow_nonneg hxpos.le _)
  have hcap (u : ℝ) (hu : u ≤ K ^ 2 * x ^ ((1 : ℝ) / 2)) : 2 * u ≤ x := by
    calc
      _ ≤ 2 * (K ^ 2 * x ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hu zero_le_two
      _ = (2 * K ^ 2) * x ^ ((1 : ℝ) / 2) := by ring
      _ ≤ x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hxlarge (Real.rpow_nonneg hxpos.le _)
      _ = x := by rw [← Real.rpow_add hxpos]; norm_num
  have hU : (U : ℝ) ≤ x := hUcap.trans (hcap Q hQhalf)
  have hV : (V : ℝ) ≤ x := hVcap.trans (hcap R hRhalf)
  have hlogcap (n : ℕ) (hn : (n : ℝ) ≤ x) : Real.log (n : ℝ) ≤ Real.log x := by
    by_cases hn0 : n = 0
    · simpa only [hn0, Nat.cast_zero, Real.log_zero] using hlog
    · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) hn
  have hu : 1 + Real.log (U : ℝ) ≤ 2 * Real.log x := by
    linarith [hlogcap U hU]
  have hv : 1 + Real.log (V : ℝ) ≤ 2 * Real.log x := by
    linarith [hlogcap V hV]
  have hu₃ : 2 + Real.log (U : ℝ) ≤ 3 * Real.log x := by
    linarith [hlogcap U hU]
  have hlogs :
      (1 + Real.log (V : ℝ)) * (1 + Real.log (U : ℝ)) ^ 2 *
        (2 + Real.log (U : ℝ)) ≤ 24 * (Real.log x) ^ 4 := by
    calc
      _ ≤ (2 * Real.log x) * (2 * Real.log x) ^ 2 * (3 * Real.log x) :=
        mul_le_mul
          (mul_le_mul hv (pow_le_pow_left₀ (by positivity) hu 2)
            (sq_nonneg _) (by positivity))
          hu₃ (by positivity) (by positivity)
      _ = _ := by ring
  have hendpoint : (V : ℝ) * (U : ℝ) ^ 2 ≤ 8 * K ^ 3 * x := by
    calc
      _ ≤ (2 * R) * (2 * Q) ^ 2 :=
        mul_le_mul hVcap (pow_le_pow_left₀ (Nat.cast_nonneg U) hUcap 2)
          (sq_nonneg _) (by positivity)
      _ = 8 * (R * Q) * Q := by ring
      _ ≤ 8 * (K * x ^ (1 / 2 + 2 * «ω» + ε)) *
          (K ^ 2 * x ^ (1 / 2 + 2 * «ω» + δ + 5 * ε - γ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hRQ (by norm_num)) hQbound
          hQ.le (by positivity)
      _ = 8 * K ^ 3 *
          (x ^ (1 / 2 + 2 * «ω» + ε) * x ^ (1 / 2 + 2 * «ω» + δ + 5 * ε - γ)) := by
        ring
      _ = 8 * K ^ 3 * x ^ (1 + 4 * «ω» + δ + 6 * ε - γ) := by
        rw [← Real.rpow_add hxpos]
        congr 2
        ring
      _ ≤ 8 * K ^ 3 * x := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hxone
            (show 1 + 4 * «ω» + δ + 6 * ε - γ ≤ 1 by linarith)
  have hcount :
      (X : ℝ) * (1 + Real.log (V : ℝ)) * (1 + Real.log (U : ℝ)) ^ 2 *
        (2 + Real.log (U : ℝ)) + (V : ℝ) * (U : ℝ) ^ 2 ≤
          H * x * (Real.log x) ^ 4 := by
    calc
      _ = (X : ℝ) * ((1 + Real.log (V : ℝ)) * (1 + Real.log (U : ℝ)) ^ 2 *
          (2 + Real.log (U : ℝ))) + (V : ℝ) * (U : ℝ) ^ 2 := by ring
      _ ≤ (F * x) * (24 * (Real.log x) ^ 4) + 8 * K ^ 3 * x :=
        add_le_add (mul_le_mul hX hlogs (by positivity) (by positivity)) hendpoint
      _ ≤ (F * x) * (24 * (Real.log x) ^ 4) +
          (8 * K ^ 3 * x) * (Real.log x) ^ 4 :=
        add_le_add le_rfl (le_mul_of_one_le_right (by positivity : 0 ≤ 8 * K ^ 3 * x)
          (one_le_pow₀ hlogone))
      _ = H * x * (Real.log x) ^ 4 := by dsimp [H]; ring
  have hXp : (X : ℝ) ^ ε ≤ F ^ ε * x ^ ε :=
    (Real.rpow_le_rpow (Nat.cast_nonneg X) hX hε.le).trans_eq
      (Real.mul_rpow hF.le hxpos.le)
  have hscale :
      x ^ (1 + 2 * ε) / K ^ 2 ≤ M * (x ^ γ) ^ 2 / R := by
    calc
      _ = (x / K * x ^ γ) / (K * x ^ (-2 * ε) * x ^ γ) := by
        calc
          _ = (1 / K ^ 2) * (x ^ ((1 : ℝ) - (-2 * ε))) := by
            rw [neg_mul, sub_neg_eq_add]
            ring
          _ = (x / K) / (K * x ^ (-2 * ε)) := by
            rw [Real.rpow_sub hxpos, Real.rpow_one]
            ring
          _ = _ := (mul_div_mul_right _ _ hxγ.ne').symm
      _ ≤ (M * x ^ γ * x ^ γ) / R :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right hMNlower hxγ.le) hR hRupper
      _ = _ := by ring
  have hfinite' := hfinite S sm w β c ⌊T * M⌋₊ N U V
    (Bβ * (Real.log x) ^ Eβ) (L * (Real.log x) ^ Eψ)
    (by positivity) (by positivity) Finset.Subset.rfl hsupport
    (fun n hn => by simpa only [mul_right_comm] using hβ n hn)
    (fun n _ => hψ ((n : ℝ) / M)) hc
    (fun p hp => by
      rcases hS p hp with ⟨hp₁, hp₂, _, _, hpQ, _, hpR⟩
      exact ⟨hp₁, Nat.le_floor hpQ, hp₂, Nat.le_floor hpR⟩)
    (fun p hp => (hS p hp).2.2.1) a b₁ b₂
  have hlogpower :
      ((Real.log x) ^ Eβ) ^ 2 * (Real.log x) ^ Eψ * (Real.log x) ^ 4 =
        (Real.log x) ^ E := by
    rw [← Real.rpow_mul_natCast hlog, ← Real.rpow_natCast,
      ← Real.rpow_add hlogpos, ← Real.rpow_add hlogpos]
    congr 1
    norm_num [E, mul_comm]
  have henvelope :
      C * (Bβ * (Real.log x) ^ Eβ) ^ 2 * (L * (Real.log x) ^ Eψ) *
        (X : ℝ) ^ ε *
        ((X : ℝ) * (1 + Real.log (V : ℝ)) * (1 + Real.log (U : ℝ)) ^ 2 *
          (2 + Real.log (U : ℝ)) + (V : ℝ) * (U : ℝ) ^ 2) ≤
        D * x ^ (1 + ε) * (Real.log x) ^ E := by
    calc
      _ ≤ C * (Bβ * (Real.log x) ^ Eβ) ^ 2 * (L * (Real.log x) ^ Eψ) *
          (F ^ ε * x ^ ε) * (H * x * (Real.log x) ^ 4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hXp (by positivity)) hcount
          (by positivity) (by positivity)
      _ = (C * Bβ ^ 2 * L * F ^ ε * H) * (x * x ^ ε) *
          (((Real.log x) ^ Eβ) ^ 2 * (Real.log x) ^ Eψ * (Real.log x) ^ 4) := by
        ring
      _ = D * x ^ (1 + ε) * (Real.log x) ^ E := by
        rw [hlogpower, Real.rpow_add hxpos, Real.rpow_one]
  have hsmall' : D * K ^ 2 * (Real.log x) ^ (E + A) ≤ x ^ ε :=
    (Real.le_norm_self _).trans
      (hxsmall.trans_eq (Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le ε)))
  have hlogcancel : (Real.log x) ^ (E + A) * (Real.log x) ^ (-A) =
      (Real.log x) ^ E := by
    rw [← Real.rpow_add hlogpos, add_neg_cancel_right]
  have hscalar : D * (Real.log x) ^ E ≤
      (x ^ ε / K ^ 2) * (Real.log x) ^ (-A) := by
    calc
      _ = (D * K ^ 2 * (Real.log x) ^ (E + A)) / K ^ 2 *
          (Real.log x) ^ (-A) := by
        rw [mul_right_comm D (K ^ 2), mul_div_cancel_right₀ _ (pow_ne_zero 2 hKpos.ne'),
          mul_assoc D ((Real.log x) ^ (E + A)), hlogcancel]
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hsmall' (sq_nonneg K))
          hdecay
  calc
    _ ≤ C * (Bβ * (Real.log x) ^ Eβ) ^ 2 * (L * (Real.log x) ^ Eψ) *
        (X : ℝ) ^ ε *
        ((X : ℝ) * (1 + Real.log (V : ℝ)) * (1 + Real.log (U : ℝ)) ^ 2 *
          (2 + Real.log (U : ℝ)) + (V : ℝ) * (U : ℝ) ^ 2) := hfinite'
    _ ≤ D * x ^ (1 + ε) * (Real.log x) ^ E := henvelope
    _ = x ^ (1 + ε) * (D * (Real.log x) ^ E) := by ring
    _ ≤ x ^ (1 + ε) * ((x ^ ε / K ^ 2) * (Real.log x) ^ (-A)) :=
      mul_le_mul_of_nonneg_left hscalar (Real.rpow_nonneg hxpos.le _)
    _ = (x ^ (1 + 2 * ε) / K ^ 2) * (Real.log x) ^ (-A) := by
      calc
        _ = (x ^ (1 + ε) * x ^ ε) / K ^ 2 * (Real.log x) ^ (-A) := by ring
        _ = _ := by
          rw [← Real.rpow_add hxpos, two_mul, add_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hscale hdecay

theorem opening_lower_selector_target
    (C x M N R Q g «ω» ε c γ : ℝ)
    (hC : 1 ≤ C) (hx : 1 < x)
    (hM : 0 < M) (hN : 0 < N) (hR : 0 < R) (hQ : 0 < Q) (hg : 0 < g)
    (hε : 0 ≤ ε) (hMN : x / C ≤ M * N) (hNγ : N = x ^ γ)
    (hRQ : R * Q ≤ C * x ^ (1 / 2 + 2 * «ω» + ε))
    (hγ : γ ≤ 1 / 2 - 2 * «ω» - c) :
    let H := x ^ ε * R * Q ^ 2 / (g * M)
    (g / C ^ 2) * x ^ (c - 7 * ε) ≤ x ^ (-5 * ε) * Q / H := by
  intro H
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hxε : 0 < x ^ ε := zero_lt_one.trans_le (Real.one_le_rpow hx.le hε)
  have hMlo : x ^ (1 - γ) / C ≤ M := by
    calc
      _ = (x / C) / N := by rw [hNγ, Real.rpow_sub hx₀, Real.rpow_one]; ring
      _ ≤ M := (div_le_iff₀ hN).mpr hMN
  have hquot :
      (g * (x ^ (1 - γ) / C)) / (C * x ^ (1 / 2 + 2 * «ω» + ε)) ≤
        (g * M) / (R * Q) :=
    div_le_div₀ (mul_nonneg hg.le hM.le)
      (mul_le_mul_of_nonneg_left hMlo hg.le) (mul_pos hR hQ) hRQ
  have hpower : x ^ (-6 * ε) = x ^ (-5 * ε) / x ^ ε := by
    rw [← Real.rpow_sub hx₀]
    congr 1
    ring
  calc
    (g / C ^ 2) * x ^ (c - 7 * ε) ≤
        (g / C ^ 2) * x ^ (1 - γ - (1 / 2 + 2 * «ω» + ε) - 6 * ε) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith only [hγ])
    _ = ((g * (x ^ (1 - γ) / C)) / (C * x ^ (1 / 2 + 2 * «ω» + ε))) *
        x ^ (-6 * ε) := by
      rw [Real.rpow_sub hx₀, Real.rpow_sub hx₀,
        show -6 * ε = -(6 * ε) by ring, Real.rpow_neg hx₀.le]
      ring
    _ ≤ ((g * M) / (R * Q)) * x ^ (-6 * ε) :=
      mul_le_mul_of_nonneg_right hquot (Real.rpow_nonneg hx₀.le _)
    _ = x ^ (-5 * ε) * Q / H := by
      rw [hpower]
      dsimp only [H]
      field_simp [hR.ne', hQ.ne', hg.ne', hM.ne', hxε.ne']

theorem opening_lower_selector_target_nat
    (C x M N R Q «ω» ε c γ : ℝ) (g : ℕ)
    (hC : 1 ≤ C) (hx : 1 < x)
    (hM : 0 < M) (hN : 0 < N) (hR : 0 < R) (hQ : 0 < Q) (hg : 0 < g)
    (hε : 0 ≤ ε) (hMN : x / C ≤ M * N) (hNγ : N = x ^ γ)
    (hRQ : R * Q ≤ C * x ^ (1 / 2 + 2 * «ω» + ε))
    (hγ : γ ≤ 1 / 2 - 2 * «ω» - c) :
    let H := x ^ ε * R * Q ^ 2 / ((g : ℝ) * M)
    (1 / C ^ 2) * x ^ (c - 7 * ε) ≤ x ^ (-5 * ε) * Q / H := by
  intro H
  have hg₁ : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hg₀ : (0 : ℝ) < g := zero_lt_one.trans_le hg₁
  calc
    (1 / C ^ 2) * x ^ (c - 7 * ε) ≤
        ((g : ℝ) / C ^ 2) * x ^ (c - 7 * ε) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hg₁ (sq_nonneg C))
        (Real.rpow_nonneg (zero_lt_one.trans hx).le _)
    _ ≤ _ := opening_lower_selector_target C x M N R Q g «ω» ε c γ
      hC hx hM hN hR hQ hg₀ hε hMN hNγ hRQ hγ
end
end PrimeGap186

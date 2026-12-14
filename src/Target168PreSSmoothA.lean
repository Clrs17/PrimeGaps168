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
import Target168PreUDenseD
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

/-! ## Endpoint adapters -/

namespace PrimeGap186

section
open scoped ContDiff

-- PrimeGaps186.lean 68675 .. 68736
theorem typeZero_unitMean_norm_le
    (q : ℕ) [NeZero q] (W : ZMod q → ℂ) (z₀ : ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hW : ∀ z : ZMod q, ‖W z - z₀‖ ≤ C)
    (a : (ZMod q)ˣ) :
    ‖W (a : ZMod q) -
        (q.totient : ℂ)⁻¹ * ∑ b : (ZMod q)ˣ, W (b : ZMod q)‖ ≤ 2 * C := by
  have hmean : ‖(q.totient : ℂ)⁻¹ *
      (∑ b : (ZMod q)ˣ, W (b : ZMod q)) - z₀‖ ≤ C := by
    have h := (RCLike.norm_expect_le (K := ℂ)
      (s := Finset.univ) (f := fun b : (ZMod q)ˣ => W (b : ZMod q) - z₀)).trans
      (Finset.expect_le Finset.univ_nonempty fun b _ =>
        (hW (b : ZMod q)).trans (le_abs_self C))
    simp only [Finset.expect_sub_distrib, Fintype.expect_const] at h
    simpa only [Fintype.expect_eq_sum_div_card, ZMod.card_units_eq_totient,
      div_eq_inv_mul, abs_of_nonneg hC] using h
  simpa only [sub_sub_sub_cancel_right, two_mul] using
    (norm_sub_le_of_le (hW (a : ZMod q)) hmean)

open Classical in
theorem compactProfile_primitive_discrepancy_le
    (k q : ℕ) [NeZero q] (T L N t₀ : ℝ)
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hN : 0 < N)
    (ψ : ℝ → ℂ) (hψ : ContDiff ℝ ∞ ψ)
    (hsupport : Function.support ψ ⊆ Set.Icc (-T) T)
    (hbound : ∀ t : ℝ,
      ‖ψ t‖ ≤ L ∧ ‖iteratedDeriv (k + 2) ψ t‖ ≤ L)
    (a : (ZMod q)ˣ) :
    let w : ℝ → ℂ := fun t => ψ ((t - t₀) / N)
    let A : ℤ := ⌈t₀ - T * N⌉
    let K : ℕ := (⌊t₀ + T * N⌋ + 1 - A).toNat
    let W : ZMod q → ℂ := integerIntervalResidueWeight q A K
      (fun j => w ((A : ℝ) + (j : ℝ)))
    ‖W (a : ZMod q) -
        (q.totient : ℂ)⁻¹ * ∑ b : (ZMod q)ˣ, W (b : ZMod q)‖ ≤
      (2 : ℝ) ^ (k + 5) * T * L / (1 + N / (2 * (q : ℝ))) ^ k := by
  intro w A K W
  let C : ℝ := (2 : ℝ) ^ (k + 4) * T * L / (1 + N / (2 * (q : ℝ))) ^ k
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hempty : (Finset.univ : Finset (ZMod q)).filter
      (fun ξ => ξ ≠ 0 ∧ |(ξ.valMinAbs : ℝ)| ≤ (1 / 2 : ℝ)) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro ξ _ hξ
    apply hξ.1
    apply (ZMod.valMinAbs_eq_zero ξ).mp
    apply Int.abs_lt_one_iff.mp
    exact_mod_cast hξ.2.trans_lt (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨_, _, hpair⟩ := compactProfile_centered_fourier_truncation k q T L N t₀
    (1 / 2) hT hL hN (by norm_num) ψ hψ hsupport hbound
  have hscale : (N / (q : ℝ)) * (1 / 2) = N / (2 * (q : ℝ)) := by ring
  have hW (z : ZMod q) : ‖W z - (q : ℂ)⁻¹ * ∑ y : ZMod q, W y‖ ≤ C := by
    have h := hpair (fun y => if y = z then (1 : ℂ) else 0)
    rw [hempty, Finset.sum_empty, add_zero, hscale] at h
    simpa only [mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq', apply_ite norm,
      norm_one, norm_zero] using h
  calc
    _ ≤ 2 * C := typeZero_unitMean_norm_le q W
      ((q : ℂ)⁻¹ * ∑ y : ZMod q, W y) C hC hW a
    _ = _ := by
      dsimp only [C]
      rw [show k + 5 = (k + 4) + 1 from rfl, pow_succ]
      ring


-- PrimeGaps186.lean 78113 .. 78294
/--
The finitely supported sequence sampling `ψ ((n - t₀) / N)` at positive integers through `⌊t₀ +
T * N⌋₊`, with zero values outside this interval. No support assumption on `ψ` is built into the
definition.
-/
noncomputable def positiveCompactProfileSequence
    (ψ : ℝ → ℂ) (T N t₀ : ℝ) : ℕ →₀ ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊t₀ + T * N⌋₊,
    Finsupp.single n (ψ (((n : ℝ) - t₀) / N))

theorem typeZero_positive_sample_pairing
    (q : ℕ) [NeZero q] (c T N t₀ : ℝ)
    (hc : 0 < c) (hcT : c ≤ T) (hN : 0 < N)
    (hpositive : 0 < t₀ + c * N)
    (ψ : ℝ → ℂ) (hsupport : Function.support ψ ⊆ Set.Icc c T)
    (F : ZMod q → ℂ) :
    let β : ℕ →₀ ℂ := positiveCompactProfileSequence ψ T N t₀
    let w : ℝ → ℂ := fun t => ψ ((t - t₀) / N)
    let A : ℤ := ⌈t₀ - T * N⌉
    let K : ℕ := (⌊t₀ + T * N⌋ + 1 - A).toNat
    let W : ZMod q → ℂ := integerIntervalResidueWeight q A K
      (fun j => w ((A : ℝ) + (j : ℝ)))
    (∑ n ∈ β.support, β n * F (n : ZMod q)) = ∑ z : ZMod q, W z * F z := by
  extract_lets β w A K W
  let B : ℤ := ⌊t₀ + T * N⌋
  let s : Finset ℕ := Finset.Icc 1 ⌊t₀ + T * N⌋₊
  have hwindow (t : ℝ) (ht : w t ≠ 0) :
      0 < t ∧ t₀ - T * N ≤ t ∧ t ≤ t₀ + T * N := by
    have hs := hsupport ht
    have hl : c * N ≤ t - t₀ := (le_div_iff₀ hN).mp hs.1
    have hu : t - t₀ ≤ T * N := (div_le_iff₀ hN).mp hs.2
    have hcN : 0 ≤ c * N := mul_nonneg hc.le hN.le
    have hTN : 0 ≤ T * N := mul_nonneg (hc.le.trans hcT) hN.le
    exact ⟨by linarith, by linarith, by linarith⟩
  have hmemS (n : ℕ) (hn : w (n : ℝ) ≠ 0) : n ∈ s := by
    have h := hwindow (n : ℝ) hn
    exact Finset.mem_Icc.mpr ⟨Nat.cast_pos.mp h.1, Nat.le_floor h.2.2⟩
  have hmemI (z : ℤ) (hz : w (z : ℝ) ≠ 0) : z ∈ Finset.Icc A B := by
    have h := hwindow (z : ℝ) hz
    exact Finset.mem_Icc.mpr
      ⟨Int.ceil_le.mpr h.2.1, Int.le_floor.mpr h.2.2⟩
  have hnat :
      (∑ n ∈ β.support, β n * F (n : ZMod q)) =
        ∑ n ∈ s, w (n : ℝ) * F (n : ZMod q) := by
    change (∑ n ∈ s, Finsupp.single n (w (n : ℝ))).sum
      (fun n z => z * F (n : ZMod q)) = _
    rw [← Finsupp.indicator_eq_sum_single]
    exact Finsupp.sum_indicator_index _ (fun _ _ => zero_mul _)
  have hreindex :
      (∑ n ∈ s, w (n : ℝ) * F (n : ZMod q)) =
        ∑ z ∈ Finset.Icc A B, w (z : ℝ) * F (z : ZMod q) := by
    refine Finset.sum_bij_ne_zero (fun n _ _ => (n : ℤ)) ?_ ?_ ?_ ?_
    · intro n _ hn
      apply hmemI
      simpa only [Int.cast_natCast] using
        (left_ne_zero_of_mul hn : w (n : ℝ) ≠ 0)
    · intro n₁ _ _ n₂ _ _ he
      exact Int.ofNat.inj he
    · intro z _ hz
      have hw : w (z : ℝ) ≠ 0 := left_ne_zero_of_mul hz
      have hzpos : 0 < z := by exact_mod_cast (hwindow (z : ℝ) hw).1
      lift z to ℕ using hzpos.le with n
      simp only [Int.cast_natCast] at hw hz ⊢
      exact ⟨n, hmemS _ hw, hz, rfl⟩
    · intro n _ _
      simp only [Int.cast_natCast]
  have hint :
      (∑ z ∈ Finset.Icc A B, w (z : ℝ) * F (z : ZMod q)) =
        ∑ z : ZMod q, W z * F z := by
    rw [(integerIntervalResidueWeight_spec q A K _).1 F,
      Int.Icc_eq_finset_map, Finset.sum_map]
    simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply,
      addLeftEmbedding_apply, Int.cast_add, Int.cast_natCast, B, K]
  exact hnat.trans (hreindex.trans hint)

theorem typeZero_fullDiscrepancy_convolution
    (q : ℕ) [NeZero q] (α β : ℕ →₀ ℂ)
    (a : ℕ) (ha : Nat.Coprime a q) :
    fullDiscrepancy (finiteConvolution α β) q a =
      ∑ m ∈ α.support with Nat.Coprime m q,
        α m * fullDiscrepancy β q (((a : ZMod q) * (m : ZMod q)⁻¹).val) := by
  let K (b n : ℕ) : ℂ :=
    (if n % q = b % q then 1 else 0) -
      (if Nat.Coprime n q then 1 else 0) / (q.totient : ℂ)
  have hfull (f : ℕ →₀ ℂ) (b : ℕ) :
      fullDiscrepancy f q b = ∑ n ∈ f.support, f n * K b n := by
    simp only [fullDiscrepancy, progressionMass, reducedMass, K,
      div_eq_mul_inv, mul_sub, mul_ite, ite_mul, one_mul, mul_one,
      zero_mul, mul_zero, Finset.sum_sub_distrib, Finset.sum_mul]
  have hkernel (m n : ℕ) :
      K a (m * n) =
        if Nat.Coprime m q then K (((a : ZMod q) * (m : ZMod q)⁻¹).val) n
        else 0 := by
    by_cases hm : Nat.Coprime m q
    · have hmod : (m * n) % q = a % q ↔
          n % q = (((a : ZMod q) * (m : ZMod q)⁻¹).val) % q := by
        rw [← ZMod.natCast_eq_natCast_iff', ← ZMod.natCast_eq_natCast_iff',
          ZMod.natCast_zmod_val, Nat.cast_mul]
        let u := ZMod.unitOfCoprime m hm
        change (u : ZMod q) * (n : ZMod q) = (a : ZMod q) ↔
          (n : ZMod q) = (a : ZMod q) * (u : ZMod q)⁻¹
        rw [ZMod.inv_coe_unit, mul_comm (a : ZMod q)]
        exact (Units.eq_inv_mul_iff_mul_eq (b := u)).symm
      have hcop : Nat.Coprime (m * n) q ↔ Nat.Coprime n q :=
        ⟨Nat.Coprime.coprime_mul_left, hm.mul_left⟩
      simp only [ite_eq_left hm, K, hmod, hcop]
    · have hprod : ¬ Nat.Coprime (m * n) q :=
        fun h => hm h.coprime_mul_right
      have hres : ¬ (m * n) % q = a % q := by
        intro h
        exact hprod ((show Nat.ModEq q (m * n) a from h).gcd_eq.trans ha)
      simp only [ite_eq_right hm, K, ite_eq_right hres, ite_eq_right hprod,
        zero_div, sub_self]
  rw [hfull, finiteConvolution_pairing, Finset.sum_filter]
  simp only [hkernel, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, hfull, Finset.mul_sum, mul_assoc]

theorem positiveCompactProfile_convolution_discrepancy_le
    (k q : ℕ) [NeZero q] (c T L N t₀ : ℝ)
    (hc : 0 < c) (hcT : c ≤ T) (hL : 0 ≤ L) (hN : 0 < N)
    (hpositive : 0 < t₀ + c * N)
    (ψ : ℝ → ℂ) (hψ : ContDiff ℝ ∞ ψ)
    (hsupport : Function.support ψ ⊆ Set.Icc c T)
    (hbound : ∀ t : ℝ,
      ‖ψ t‖ ≤ L ∧ ‖iteratedDeriv (k + 2) ψ t‖ ≤ L)
    (α : ℕ →₀ ℂ) (a : ℕ) (ha : Nat.Coprime a q) :
    ‖fullDiscrepancy
        (finiteConvolution α (positiveCompactProfileSequence ψ T N t₀)) q a‖ ≤
      ((2 : ℝ) ^ (k + 5) * T * L / (1 + N / (2 * (q : ℝ))) ^ k) *
        ∑ m ∈ α.support with Nat.Coprime m q, ‖α m‖ := by
  let β := positiveCompactProfileSequence ψ T N t₀
  let w : ℝ → ℂ := fun t => ψ ((t - t₀) / N)
  let A : ℤ := ⌈t₀ - T * N⌉
  let K : ℕ := (⌊t₀ + T * N⌋ + 1 - A).toNat
  let W : ZMod q → ℂ := integerIntervalResidueWeight q A K
    (fun j => w ((A : ℝ) + (j : ℝ)))
  let C : ℝ := (2 : ℝ) ^ (k + 5) * T * L / (1 + N / (2 * (q : ℝ))) ^ k
  have hT : 0 ≤ T := hc.le.trans hcT
  have hsupport' : Function.support ψ ⊆ Set.Icc (-T) T :=
    hsupport.trans (Set.Icc_subset_Icc (by linarith) le_rfl)
  have hprog (r : ℕ) : progressionMass β q r = W (r : ZMod q) := by
    have h := typeZero_positive_sample_pairing q c T N t₀ hc hcT hN hpositive ψ
      hsupport (fun z => if z = (r : ZMod q) then (1 : ℂ) else 0)
    simpa [progressionMass, ZMod.natCast_eq_natCast_iff', mul_ite] using h
  have hunit : (∑ z : ZMod q, if Nat.Coprime z.val q then W z else 0) =
      ∑ b : (ZMod q)ˣ, W (b : ZMod q) := by
    rw [← Finset.sum_filter]
    calc
      _ = ∑ z : {z : ZMod q // Nat.Coprime z.val q}, W z.1 :=
        Finset.sum_subtype _ (by simp) W
      _ = _ := by
        symm
        apply Fintype.sum_equiv (ZMod.unitsEquivCoprime (n := q))
        intro b
        rfl
  have hred : reducedMass β q = ∑ b : (ZMod q)ˣ, W (b : ZMod q) := by
    rw [← hunit]
    have h := typeZero_positive_sample_pairing q c T N t₀ hc hcT hN hpositive ψ
      hsupport (fun z => if Nat.Coprime z.val q then (1 : ℂ) else 0)
    simpa only [reducedMass, mul_ite, mul_one, mul_zero, ZMod.val_natCast,
      ZMod.coprime_mod_iff_coprime] using h
  have hsingle (u : (ZMod q)ˣ) :
      ‖fullDiscrepancy β q (u : ZMod q).val‖ ≤ C := by
    have h := compactProfile_primitive_discrepancy_le k q T L N t₀
      hT hL hN ψ hψ hsupport' hbound u
    change ‖W (u : ZMod q) -
      (q.totient : ℂ)⁻¹ * ∑ b : (ZMod q)ˣ, W (b : ZMod q)‖ ≤ C at h
    simpa only [fullDiscrepancy, hprog, hred, ZMod.natCast_zmod_val,
      div_eq_mul_inv, mul_comm] using h
  change ‖fullDiscrepancy (finiteConvolution α β) q a‖ ≤ C * _
  rw [typeZero_fullDiscrepancy_convolution q α β a ha]
  calc
    _ ≤ ∑ m ∈ α.support with Nat.Coprime m q, ‖α m‖ * C := by
      apply norm_sum_le_of_le
      intro m hm
      have hmq := (Finset.mem_filter.mp hm).2
      let u : (ZMod q)ˣ := ZMod.unitOfCoprime a ha * (ZMod.unitOfCoprime m hmq)⁻¹
      simpa only [u, Units.val_mul, ← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime] using
        norm_mul_le_of_le (le_refl ‖α m‖) (hsingle u)
    _ = C * ∑ m ∈ α.support with Nat.Coprime m q, ‖α m‖ := by
      rw [← Finset.sum_mul, mul_comm]


-- PrimeGaps186.lean 116770 .. 116794
theorem signed_interval_gcd_sum_le (r L : ℕ) (hr : 0 < r) :
    (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (Int.gcd n (r : ℤ) : ℝ)) ≤
      (r : ℝ) + 2 * (L : ℝ) * (r.divisors.card : ℝ) := by
  have heq (L : ℕ) :
      (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (Int.gcd n (r : ℤ) : ℝ)) =
        (r : ℝ) + 2 * ∑ n ∈ Finset.Icc 1 L, (Nat.gcd r n : ℝ) := by
    induction L with
    | zero => simp
    | succ L ih =>
      have hd : Disjoint (Finset.Icc (-(L : ℤ)) (L : ℤ))
          {-(L + 1 : ℤ), (L + 1 : ℤ)} := by
        apply Finset.disjoint_left.2
        intro z hz hz'
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hz hz'
        omega
      rw [Nat.cast_add, Nat.cast_one, Finset.Icc_succ_succ, Finset.sum_union hd,
        Finset.sum_pair (by omega : -(L + 1 : ℤ) ≠ L + 1), ih,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ L + 1)]
      have hcast : (L : ℤ) + 1 = ((L + 1 : ℕ) : ℤ) := by norm_cast
      simp only [Int.neg_gcd, hcast, Int.gcd_natCast_natCast, Nat.gcd_comm]
      ring
  rw [heq]
  have h := (reciprocal_differencing_gcd_sums r L hr).1
  nlinarith


-- PrimeGaps186.lean 121420 .. 121629
open scoped ContDiff
open Classical in
theorem positiveCompactProfileSequence_apply
    (c T N : ℝ) (hc : 0 < c) (hN : 0 < N)
    (ψ : ℝ → ℂ) (hsupport : Function.support ψ ⊆ Set.Icc c T) (n : ℕ) :
    positiveCompactProfileSequence ψ T N 0 n = ψ ((n : ℝ) / N) := by
  have hmem (hn : ψ ((n : ℝ) / N) ≠ 0) :
      n ∈ Finset.Icc 1 ⌊T * N⌋₊ := by
    have h := hsupport hn
    have hnpos : 0 < (n : ℝ) :=
      (mul_pos hc hN).trans_le ((le_div_iff₀ hN).mp h.1)
    exact Finset.mem_Icc.mpr ⟨Nat.cast_pos.mp hnpos,
      Nat.le_floor ((div_le_iff₀ hN).mp h.2)⟩
  simp only [positiveCompactProfileSequence, zero_add, sub_zero,
    Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
  by_cases hn : n ∈ Finset.Icc 1 ⌊T * N⌋₊
  · simp [hn]
  · have hz : ψ ((n : ℝ) / N) = 0 := by
      by_contra h
      exact hn (hmem h)
    simp [hn, hz]

open Classical in
theorem positiveCompactProfileSequence_intCast_eq
    (c T N : ℝ) (hc : 0 < c) (hN : 0 < N)
    (ψ : ℝ → ℂ) (hsupport : Function.support ψ ⊆ Set.Icc c T) (z : ℤ) :
    Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ)
      (positiveCompactProfileSequence ψ T N 0) z = ψ ((z : ℝ) / N) := by
  by_cases hz : 0 ≤ z
  · lift z to ℕ using hz with n
    change Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ)
      (positiveCompactProfileSequence ψ T N 0) ((Nat.castEmbedding : ℕ ↪ ℤ) n) =
        ψ ((n : ℝ) / N)
    rw [Finsupp.embDomain_apply_self]
    exact positiveCompactProfileSequence_apply c T N hc hN ψ hsupport n
  · rw [Finsupp.embDomain_of_notMem_range]
    · symm
      by_contra hψ
      have hl := (hsupport hψ).1
      have hzR : (z : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hz
      have hneg : (z : ℝ) / N < 0 := div_neg_of_neg_of_pos hzR hN
      linarith
    · rintro ⟨n, hn⟩
      exact hz (hn ▸ Int.natCast_nonneg n)

open Classical in
theorem profileSW_dilation
    (c T N : ℝ) (hc : 0 < c) (hN : 0 < N)
    (ψ : ℝ → ℂ) (hsupport : Function.support ψ ⊆ Set.Icc c T)
    (d : ℕ) (hd : 0 < d) :
    finiteConvolution (Finsupp.single d 1)
        (positiveCompactProfileSequence ψ T (N / (d : ℝ)) 0) =
      (positiveCompactProfileSequence ψ T N 0).filter (fun n => d ∣ n) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  ext n
  rw [Finsupp.filter_apply, positiveCompactProfileSequence_apply c T N hc hN ψ hsupport]
  by_cases hdn : d ∣ n
  · obtain ⟨m, rfl⟩ := hdn
    rw [ite_eq_left (dvd_mul_right d m)]
    change (MonoidAlgebra.single d (1 : ℂ) *
      MonoidAlgebra.ofCoeff (positiveCompactProfileSequence ψ T (N / (d : ℝ)) 0)).coeff
      (d * m) = _
    rw [MonoidAlgebra.coeff_single_mul_eq_mul_coeff m
      (fun k _ => ⟨Nat.mul_left_cancel hd, congrArg (d * ·)⟩), one_mul]
    rw [positiveCompactProfileSequence_apply c T (N / (d : ℝ)) hc
      (div_pos hN hdR) ψ hsupport]
    congr 1
    push_cast
    field_simp
  · rw [ite_eq_right hdn]
    change (MonoidAlgebra.single d (1 : ℂ) *
      MonoidAlgebra.ofCoeff (positiveCompactProfileSequence ψ T (N / (d : ℝ)) 0)).coeff n = 0
    exact MonoidAlgebra.coeff_single_mul_of_forall_mul_ne _ _
      (fun m hm => hdn ⟨m, hm.symm⟩)

open Classical in
theorem profileSW_moebius_filter (f : ℕ →₀ ℂ) (r : ℕ) (hr : 0 < r) :
    f.filter (fun n => Nat.Coprime n r) =
      ∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℂ) • f.filter (fun n => d ∣ n) := by
  ext n
  have hgcd : (n.gcd r).divisors = r.divisors.filter (fun d => d ∣ n) := by
    ext d
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hr.ne',
      (Nat.gcd_pos_of_pos_right n hr).ne', and_comm]
  have hsum : (∑ d ∈ r.divisors, if d ∣ n then (ArithmeticFunction.moebius d : ℂ) else 0) =
      if Nat.Coprime n r then (1 : ℂ) else 0 := by
    rw [← Finset.sum_filter, ← hgcd]
    simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
      ArithmeticFunction.one_apply, Nat.coprime_iff_gcd_eq_one] using
      DFunLike.congr_fun (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ)) (n.gcd r)
  simpa only [Finsupp.filter_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, Finset.sum_mul, ite_mul, zero_mul, one_mul, mul_ite, mul_zero] using
      congrArg (fun z : ℂ => z * f n) hsum.symm

open Classical in
theorem profileSW_discrepancy_linear
    {ι : Type*} (S : Finset ι) (c : ι → ℂ) (f : ι → ℕ →₀ ℂ) (q a : ℕ) :
    fullDiscrepancy (∑ i ∈ S, c i • f i) q a =
      ∑ i ∈ S, c i * fullDiscrepancy (f i) q a := by
  let K : ℕ → ℂ := fun n =>
    (if n % q = a % q then 1 else 0) -
      (if Nat.Coprime n q then 1 else 0) / (q.totient : ℂ)
  have hδ (g : ℕ →₀ ℂ) :
      fullDiscrepancy g q a = Finsupp.linearCombination ℂ K g := by
    simp [Finsupp.linearCombination_apply, smul_eq_mul, fullDiscrepancy,
      progressionMass, reducedMass, Finsupp.sum, K, div_eq_mul_inv, mul_sub,
      Finset.sum_sub_distrib, Finset.sum_mul]
  simp only [hδ, map_sum, map_smul, smul_eq_mul]

open Classical in
theorem positiveCompactProfile_fixedMask_discrepancy_le
    (q r : ℕ) (hq : 0 < q) (hr : 0 < r)
    (c T L N : ℝ) (hc : 0 < c) (hcT : c ≤ T) (hL : 0 ≤ L) (hN : 0 < N)
    (ψ : ℝ → ℂ) (hψ : ContDiff ℝ ∞ ψ)
    (hsupport : Function.support ψ ⊆ Set.Icc c T)
    (hbound : ∀ t : ℝ, ‖ψ t‖ ≤ L ∧ ‖iteratedDeriv 2 ψ t‖ ≤ L)
    (a : ℕ) (ha : Nat.Coprime a q) :
    ‖fullDiscrepancy
      ((positiveCompactProfileSequence ψ T N 0).filter (fun n => Nat.Coprime n r)) q a‖ ≤
        32 * T * L * ((q * r).divisors.card : ℝ) := by
  let : NeZero q := ⟨hq.ne'⟩
  have hT : 0 ≤ T := hc.le.trans hcT
  have hC : 0 ≤ 32 * T * L := by positivity
  have hdivisor (d : ℕ) (hd : d ∈ r.divisors) :
      ‖fullDiscrepancy
        ((positiveCompactProfileSequence ψ T N 0).filter (fun n => d ∣ n)) q a‖ ≤
          32 * T * L := by
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hdpos
    have hN' : 0 < N / (d : ℝ) := div_pos hN hdR
    rw [← profileSW_dilation c T N hc hN ψ hsupport d hdpos]
    have hb := positiveCompactProfile_convolution_discrepancy_le 0 q c T L
      (N / (d : ℝ)) 0 hc hcT hL hN' (by simpa using mul_pos hc hN')
      ψ hψ hsupport hbound (Finsupp.single d 1) a ha
    have hsum : (∑ m ∈ (Finsupp.single d (1 : ℂ)).support with Nat.Coprime m q,
        ‖Finsupp.single d (1 : ℂ) m‖) ≤ 1 := by
      calc
        _ ≤ ∑ m ∈ (Finsupp.single d (1 : ℂ)).support,
            ‖Finsupp.single d (1 : ℂ) m‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => norm_nonneg _)
        _ = 1 := by simp
    norm_num only [zero_add, pow_zero, div_one, pow_succ, pow_zero, mul_one] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_left hsum hC).trans_eq (mul_one _))
  rw [profileSW_moebius_filter _ r hr, profileSW_discrepancy_linear]
  calc
    _ ≤ ∑ d ∈ r.divisors, (32 * T * L) := by
      apply norm_sum_le_of_le
      intro d hd
      have hμ : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      calc
        _ ≤ 1 * (32 * T * L) := norm_mul_le_of_le hμ (hdivisor d hd)
        _ = _ := one_mul _
    _ = 32 * T * L * (r.divisors.card : ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      exact_mod_cast Finset.card_le_card
        (Nat.divisors_subset_of_dvd (Nat.mul_pos hq hr).ne' (dvd_mul_left r q))) hC

open Classical in
theorem positiveCompactProfile_fixedMask_uniform_log_saving
    (A γ₀ c T L E : ℝ) (_hA : 0 < A) (hγ₀ : 0 < γ₀)
    (hc : 0 < c) (hcT : c ≤ T) (hL : 0 ≤ L) :
    ∃ K X : ℝ, 0 < K ∧ Real.exp 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x → ∀ N : ℝ, x ^ γ₀ ≤ N →
      ∀ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ →
      Function.support ψ ⊆ Set.Icc c T →
      (∀ t : ℝ, ‖ψ t‖ ≤ L * (Real.log x) ^ E ∧
        ‖iteratedDeriv 2 ψ t‖ ≤ L * (Real.log x) ^ E) →
      ∀ q : ℕ, 0 < q → ∀ r : ℕ, 0 < r → ∀ a : ℕ, Nat.Coprime a q →
        ‖fullDiscrepancy
          ((positiveCompactProfileSequence ψ T N 0).filter
            (fun n => Nat.Coprime n r)) q a‖ ≤
          K * ((q * r).divisors.card : ℝ) * N / (Real.log x) ^ A := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (E + A) hγ₀).bound
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp hsmall
  let K : ℝ := 32 * T * L + 1
  have hT : 0 ≤ T := hc.le.trans hcT
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, max (Real.exp 1) X0, hK, le_max_left _ _, ?_⟩
  intro x hx N hNL ψ hψ hsupp hb q hq r hr a ha
  have hxexp : Real.exp 1 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hxexp
  have hlog : 0 < Real.log x :=
    zero_lt_one.trans_le ((Real.le_log_iff_exp_le hx0).mpr hxexp)
  have hN : 0 < N := (Real.rpow_pos_of_pos hx0 γ₀).trans_le hNL
  have hlogpow : (Real.log x) ^ (E + A) ≤ x ^ γ₀ := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hlog.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] using
      hX0 x ((le_max_right _ _).trans hx)
  have hlogN : (Real.log x) ^ E ≤ N / (Real.log x) ^ A := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hlog A)).mpr
    rw [← Real.rpow_add hlog]
    exact hlogpow.trans hNL
  have hbase := positiveCompactProfile_fixedMask_discrepancy_le q r hq hr c T
    (L * (Real.log x) ^ E) N hc hcT (by positivity) hN ψ hψ hsupp hb a ha
  have hC : 0 ≤ 32 * T * L := by positivity
  calc
    _ ≤ 32 * T * (L * (Real.log x) ^ E) * ((q * r).divisors.card : ℝ) := hbase
    _ = (32 * T * L * ((q * r).divisors.card : ℝ)) * (Real.log x) ^ E := by ring
    _ ≤ (32 * T * L * ((q * r).divisors.card : ℝ)) * (N / (Real.log x) ^ A) :=
      mul_le_mul_of_nonneg_left hlogN (mul_nonneg hC (Nat.cast_nonneg _))
    _ ≤ (K * ((q * r).divisors.card : ℝ)) * (N / (Real.log x) ^ A) := by
      apply mul_le_mul_of_nonneg_right
      · exact mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (Nat.cast_nonneg _)
      · positivity
    _ = _ := by ring


-- PrimeGaps186.lean 121768 .. 122992
theorem sourceTheta_single_reciprocal_data
    (r q₀ q₁ q₂ a b₁ b₂ : ℕ)
    [NeZero r] [NeZero (q₀ * q₁)] [NeZero q₂]
    [NeZero (Nat.lcm r (q₀ * q₁))]
    (hsq : Squarefree (r * q₀ * q₁ * q₂))
    (ha : Nat.Coprime a r) (hb₁ : Nat.Coprime b₁ (q₀ * q₁))
    (hb₂ : Nat.Coprime b₂ q₂) (ℓ h : ℤ) :
    ∃ c₀ : ZMod (Nat.lcm r (q₀ * q₁)), ∃ c₁ : ZMod q₂,
      (∀ n : ℤ, sourceTheta r q₀ 1 q₁ q₂ a b₁ b₂ ℓ n h =
        reciprocalUnitPhase (Nat.lcm r (q₀ * q₁)) c₀
          (n : ZMod (Nat.lcm r (q₀ * q₁))) *
        reciprocalUnitPhase q₂ c₁
          ((n + ℓ * (r : ℤ) : ℤ) : ZMod q₂)) ∧
      Nat.gcd c₀.val (Nat.lcm r (q₀ * q₁)) =
        Nat.gcd h.natAbs (Nat.lcm r (q₀ * q₁)) ∧
      Nat.gcd c₁.val q₂ = Nat.gcd h.natAbs q₂ := by
  have hunit_cast (d m : ℕ) (hd : d ∣ m) (n : ℤ)
      (hn : IsUnit (n : ZMod m)) : IsUnit (n : ZMod d) := by
    simpa only [map_intCast] using hn.map (ZMod.castHom hd (ZMod d))
  have hunit_lcm (d e : ℕ) (n : ℤ) :
      IsUnit (n : ZMod (Nat.lcm d e)) ↔
        IsUnit (n : ZMod d) ∧ IsUnit (n : ZMod e) := by
    constructor
    · intro hn
      exact ⟨hunit_cast d _ (Nat.dvd_lcm_left d e) n hn,
        hunit_cast e _ (Nat.dvd_lcm_right d e) n hn⟩
    · rintro ⟨hd, he⟩
      apply (ZMod.coe_int_isUnit_iff_isCoprime _ _).mpr
      have hp := ((ZMod.coe_int_isUnit_iff_isCoprime _ _).mp hd).mul_left
        ((ZMod.coe_int_isUnit_iff_isCoprime _ _).mp he)
      apply hp.of_isCoprime_of_dvd_left
      exact_mod_cast Nat.lcm_dvd_mul d e
  have hchar_inflate (d m : ℕ) [NeZero d] [NeZero m]
      (hd : d ∣ m) (z : ZMod m) :
      ZMod.stdAddChar (ZMod.castHom hd (ZMod d) z) =
        ZMod.stdAddChar (((m / d : ℕ) : ZMod m) * z) := by
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective z
    rw [map_intCast, ← Int.cast_natCast (m / d), ← Int.cast_mul,
      ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    congr 1
    simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_div_charZero hd]
    field_simp [NeZero.ne (d : ℂ), NeZero.ne (m : ℂ)]
  have hphase_inflate (d m : ℕ) [NeZero d] [NeZero m]
      (hd : d ∣ m) (c : ZMod d) (n : ℤ) (hn : IsUnit (n : ZMod m)) :
      reciprocalUnitPhase d c (n : ZMod d) =
        ZMod.stdAddChar (((m / d : ℕ) : ZMod m) *
          (c.val : ZMod m) * (n : ZMod m)⁻¹) := by
    have hnd := hunit_cast d m hd n hn
    let π := ZMod.castHom hd (ZMod d)
    have hinv : π ((n : ZMod m)⁻¹) = (n : ZMod d)⁻¹ := by
      symm
      apply ZMod.inv_eq_of_mul_eq_one
      rw [← map_intCast π n, ← map_mul, ZMod.mul_inv_of_unit _ hn, map_one]
    have hc : π (c.val : ZMod m) = c := by
      simp only [map_natCast, ZMod.natCast_zmod_val]
    rw [reciprocalUnitPhase, ite_eq_left hnd]
    calc
      _ = ZMod.stdAddChar (π ((c.val : ZMod m) * (n : ZMod m)⁻¹)) := by
        rw [map_mul π, hc, hinv]
      _ = _ := by rw [hchar_inflate d m hd]; congr 1; ring
  have hphase_scale (q : ℕ) [NeZero q] (c x y : ZMod q) (hy : IsUnit y) :
      reciprocalUnitPhase q c (x * y) =
        reciprocalUnitPhase q (c * y⁻¹) x := by
    by_cases hx : IsUnit x
    · have hi : (x * y)⁻¹ = y⁻¹ * x⁻¹ := by
        apply ZMod.inv_eq_of_mul_eq_one
        calc
          x * y * (y⁻¹ * x⁻¹) = (x * x⁻¹) * (y * y⁻¹) := by ring
          _ = 1 := by rw [ZMod.mul_inv_of_unit _ hx, ZMod.mul_inv_of_unit _ hy, one_mul]
      simp only [reciprocalUnitPhase, ite_eq_left hx,
        ite_eq_left (hx.mul hy), hi, mul_assoc]
    · have hxy : ¬ IsUnit (x * y) := fun h => hx (IsUnit.mul_iff.mp h).1
      simp only [reciprocalUnitPhase, ite_eq_right hx, ite_eq_right hxy]
  have hphase_modulus (d e : ℕ) [NeZero d] [NeZero e] (hde : d = e)
      (b : ℕ) (h n : ℤ) (k : ℕ) :
      reciprocalUnitPhase d ((b : ZMod d) * (h : ZMod d))
        ((n : ZMod d) * (k : ZMod d)) =
      reciprocalUnitPhase e ((b : ZMod e) * (h : ZMod e))
        ((n : ZMod e) * (k : ZMod e)) := by
    subst e
    rfl
  have hgcd_unit (r : ℕ) [NeZero r] (c d : ℤ) (u : ZMod r)
      (hu : IsUnit u) (h : (c : ZMod r) = u * (d : ZMod r)) :
      Int.gcd c (r : ℤ) = Int.gcd d (r : ℤ) := by
    have huc : Nat.Coprime u.val r :=
      (ZMod.isUnit_iff_coprime u.val r).mp (by
        simpa only [ZMod.natCast_zmod_val] using hu)
    have huG : Int.gcd (u.val : ℤ) (r : ℤ) = 1 := by
      simpa only [Int.gcd_natCast_natCast] using huc.gcd_eq_one
    have hmod : Int.ModEq (r : ℤ) c ((u.val : ℤ) * d) :=
      (ZMod.intCast_eq_intCast_iff c ((u.val : ℤ) * d) r).mp (by
        simpa only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using h)
    simpa only [Int.gcd_emod, Int.gcd_mul_right_left_of_gcd_eq_one huG] using
      congrArg (fun a : ℤ => Int.gcd a (r : ℤ)) hmod.eq
  have hphase_merge (d e : ℕ) [NeZero d] [NeZero e] [NeZero (Nat.lcm d e)]
      (c : ZMod d) (f : ZMod e) (n : ℤ) :
      reciprocalUnitPhase d c (n : ZMod d) *
          reciprocalUnitPhase e f (n : ZMod e) =
        reciprocalUnitPhase (Nat.lcm d e)
          (((Nat.lcm d e / d : ℕ) : ZMod (Nat.lcm d e)) *
              (c.val : ZMod (Nat.lcm d e)) +
            ((Nat.lcm d e / e : ℕ) : ZMod (Nat.lcm d e)) *
              (f.val : ZMod (Nat.lcm d e))) (n : ZMod (Nat.lcm d e)) := by
    by_cases hn : IsUnit (n : ZMod (Nat.lcm d e))
    · rw [hphase_inflate d (Nat.lcm d e) (Nat.dvd_lcm_left d e) c n hn,
        hphase_inflate e (Nat.lcm d e) (Nat.dvd_lcm_right d e) f n hn]
      simp only [reciprocalUnitPhase, ite_eq_left hn,
        add_mul, AddChar.map_add_eq_mul]
    · by_cases hnd : IsUnit (n : ZMod d)
      · have hne : ¬ IsUnit (n : ZMod e) :=
          fun hne => hn ((hunit_lcm d e n).2 ⟨hnd, hne⟩)
        simp only [reciprocalUnitPhase, ite_eq_right hne,
          ite_eq_right hn, mul_zero]
      · simp only [reciprocalUnitPhase, ite_eq_right hnd,
          ite_eq_right hn, zero_mul]
  let u := q₀ * q₁
  let m₀ := Nat.lcm r u
  have hsq' : Squarefree (r * (u * q₂)) := by
    simpa only [u, Nat.mul_assoc] using hsq
  have hruq : Nat.Coprime r (u * q₂) := Nat.coprime_of_squarefree_mul hsq'
  have hru : Nat.Coprime r u := hruq.coprime_mul_right_right
  have hrq : Nat.Coprime r q₂ := hruq.coprime_mul_left_right
  have huq : Nat.Coprime u q₂ := Nat.coprime_of_squarefree_mul hsq'.of_mul_right
  have hrm : r ∣ m₀ := Nat.dvd_lcm_left _ _
  have hum : u ∣ m₀ := Nat.dvd_lcm_right _ _
  have hmdivr : m₀ / r = u := by
    dsimp only [m₀]
    rw [hru.lcm_eq_mul, Nat.mul_div_cancel_left _ (NeZero.pos r)]
  have hmdivu : m₀ / u = r := by
    dsimp only [m₀]
    rw [hru.lcm_eq_mul, Nat.mul_div_cancel _ (NeZero.pos u)]
  let ar : ZMod r := (a : ZMod r) * (h : ZMod r) * ((u * q₂ : ℕ) : ZMod r)⁻¹
  let cu : ZMod u := (b₁ : ZMod u) * (h : ZMod u) * ((r * q₂ : ℕ) : ZMod u)⁻¹
  let cv : ZMod q₂ := (b₂ : ZMod q₂) * (h : ZMod q₂) * ((r * u : ℕ) : ZMod q₂)⁻¹
  let c₀ : ZMod m₀ := ((m₀ / r : ℕ) : ZMod m₀) * ar.val +
    ((m₀ / u : ℕ) : ZMod m₀) * cu.val
  have hΘ (n : ℤ) : sourceTheta r q₀ 1 q₁ q₂ a b₁ b₂ ℓ n h =
      reciprocalUnitPhase r ar (n : ZMod r) *
        reciprocalUnitPhase u cu (n : ZMod u) *
        reciprocalUnitPhase q₂ cv
          ((n + ℓ * (r : ℤ) : ℤ) : ZMod q₂) := by
    have hp : r ≠ 0 ∧ q₀ * 1 * q₁ ≠ 0 ∧ q₂ ≠ 0 :=
      ⟨NeZero.ne _, by simpa only [Nat.mul_one] using NeZero.ne u, NeZero.ne _⟩
    let : NeZero (q₀ * 1 * q₁) := ⟨hp.2.1⟩
    rw [sourceTheta, dite_eq_left hp]
    dsimp only
    rw [hphase_modulus (q₀ * 1 * q₁) u
      (by simp only [u, Nat.mul_one]) b₁ h n (r * q₂)]
    simp only [Nat.mul_one]
    rw [show r * q₀ * q₁ = r * u by simp only [u, Nat.mul_assoc]]
    rw [hphase_scale r _ _ _ ((ZMod.isUnit_iff_coprime _ _).2 hruq.symm),
      hphase_scale u _ _ _ ((ZMod.isUnit_iff_coprime _ _).2 (hru.mul_left huq.symm)),
      hphase_scale q₂ _ _ _ ((ZMod.isUnit_iff_coprime _ _).2 (hrq.mul_left huq))]
  have hprojr : (c₀.val : ZMod r) = (u : ZMod r) * ar := by
    calc
      _ = ZMod.castHom hrm (ZMod r) c₀ := by
        simp only [ZMod.castHom_apply, ZMod.natCast_val]
      _ = _ := by
        dsimp only [c₀]
        simp only [map_add, map_mul, map_natCast, hmdivr, hmdivu,
          ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
  have hproju : (c₀.val : ZMod u) = (r : ZMod u) * cu := by
    calc
      _ = ZMod.castHom hum (ZMod u) c₀ := by
        simp only [ZMod.castHom_apply, ZMod.natCast_val]
      _ = _ := by
        dsimp only [c₀]
        simp only [map_add, map_mul, map_natCast, hmdivr, hmdivu,
          ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
  have hinvunit {m : ℕ} [NeZero m] {z : ZMod m} (hz : IsUnit z) : IsUnit z⁻¹ := by
    obtain ⟨w, hw⟩ := hz
    rw [← hw, ZMod.inv_coe_unit]
    exact (w⁻¹).isUnit
  have hgcdr : Nat.gcd c₀.val r = Nat.gcd h.natAbs r := by
    have hh := hgcd_unit r (c₀.val : ℤ) h
      ((u : ZMod r) * (a : ZMod r) * ((u * q₂ : ℕ) : ZMod r)⁻¹)
      ((((ZMod.isUnit_iff_coprime _ _).2 hru.symm).mul
        ((ZMod.isUnit_iff_coprime _ _).2 ha)).mul
        (hinvunit ((ZMod.isUnit_iff_coprime _ _).2 hruq.symm))) (by
          rw [Int.cast_natCast, hprojr]
          dsimp only [ar]
          ring)
    simpa only [Int.gcd_def, Int.natAbs_natCast] using hh
  have hgcdu : Nat.gcd c₀.val u = Nat.gcd h.natAbs u := by
    have hh := hgcd_unit u (c₀.val : ℤ) h
      ((r : ZMod u) * (b₁ : ZMod u) * ((r * q₂ : ℕ) : ZMod u)⁻¹)
      ((((ZMod.isUnit_iff_coprime _ _).2 hru).mul
        ((ZMod.isUnit_iff_coprime _ _).2 hb₁)).mul
        (hinvunit ((ZMod.isUnit_iff_coprime _ _).2 (hru.mul_left huq.symm)))) (by
          rw [Int.cast_natCast, hproju]
          dsimp only [cu]
          ring)
    simpa only [Int.gcd_def, Int.natAbs_natCast] using hh
  refine ⟨c₀, cv, ?_, ?_, ?_⟩
  · intro n
    rw [hΘ, hphase_merge]
  · calc
      Nat.gcd c₀.val (Nat.lcm r u) = Nat.gcd c₀.val (r * u) :=
        congrArg (Nat.gcd c₀.val) hru.lcm_eq_mul
      _ = Nat.gcd h.natAbs (r * u) := by
        rw [Nat.Coprime.gcd_mul _ hru, hgcdr, hgcdu,
          ← Nat.Coprime.gcd_mul _ hru]
      _ = Nat.gcd h.natAbs (Nat.lcm r u) :=
        congrArg (Nat.gcd h.natAbs) hru.lcm_eq_mul.symm
  · have hh := hgcd_unit q₂ (cv.val : ℤ) h
      ((b₂ : ZMod q₂) * ((r * u : ℕ) : ZMod q₂)⁻¹)
      (((ZMod.isUnit_iff_coprime _ _).2 hb₂).mul
        (hinvunit ((ZMod.isUnit_iff_coprime _ _).2 (hrq.mul_left huq)))) (by
          simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
          dsimp only [cv]
          ring)
    simpa only [Int.gcd_def, Int.natAbs_natCast] using hh

open Classical in
theorem sourceTheta_single_smooth_bounds
    (T A₀ A₁ η : ℝ)
    (hT : 1 ≤ T) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r q₀ q₁ q₂ a b₁ b₂ : ℕ),
        Squarefree (r * q₀ * q₁ * q₂) →
        Nat.Coprime a r → Nat.Coprime b₁ (q₀ * q₁) →
        Nat.Coprime b₂ (q₀ * q₂) →
        ∀ (ℓ h : ℤ),
        let P : ℕ := r * q₀ * q₁ * q₂
        ∀ (N t₀ : ℝ), (q₀ : ℝ) ≤ N → N ≤ (P : ℝ) ^ (3 : ℝ) →
        ∀ (ψ : ℝ → ℂ), ContDiff ℝ 1 ψ →
        Function.support ψ ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, ‖ψ t‖ ≤ A₀ ∧ ‖deriv ψ t‖ ≤ A₁) →
        let g : ℕ := Int.gcd (q₀ : ℤ) ℓ
        let D : ℕ := Int.gcd h ((r * q₁ * q₂ : ℕ) : ℤ)
        let F : ℤ → ℂ := fun n =>
          ψ (((n : ℝ) - t₀) / N) * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
            sourceTheta r q₀ 1 q₁ q₂ a b₁ b₂ ℓ n h
        let S : ℂ :=
          ∑ n ∈ Finset.Icc (⌈t₀ - T * N⌉ : ℤ) (⌊t₀ + T * N⌋ : ℤ), F n
        (∑' n : ℤ, F n) = S ∧
          ‖S‖ ≤ C * (P : ℝ) ^ η * (g : ℝ) *
            (Real.sqrt ((P / q₀ : ℕ) : ℝ) +
              (N / (q₀ : ℝ)) * ((D : ℝ) / (r * q₁ * q₂ : ℕ))) ∧
          ∀ (Y : Set.Ici (1 : ℝ)),
            Nonempty (DenseDivisibilityWitness
              Y 1 (r * q₀ * q₁)) →
            Nonempty (DenseDivisibilityWitness
              Y 1 (r * q₀ * q₂)) →
            ‖S‖ ≤ C * (P : ℝ) ^ η * (g : ℝ) *
              (Real.sqrt (N / (q₀ : ℝ)) * ((P : ℝ) * (Y : ℝ)) ^ (1 / 6 : ℝ) +
                (N / (q₀ : ℝ)) * ((D : ℝ) / (r * q₁ * q₂ : ℕ))) := by
  obtain ⟨K, hK, hbound⟩ := reciprocalUnitPhase_pair_smooth_class_bounds
    T A₀ A₁ 0 0 3 η hT hA₀ hA₁ hη
  refine ⟨2 * K, mul_pos (by norm_num) hK, ?_⟩
  intro r q₀ q₁ q₂ a b₁ b₂ hsq ha hb₁ hb₂ ℓ h P N t₀ hNd hN ψ hψ hψs hψb g D F S
  let u := q₀ * q₁
  let m₀ := Nat.lcm r u
  have hsq' : Squarefree (r * (u * q₂)) := by
    simpa only [u, Nat.mul_assoc] using hsq
  have hr : Squarefree r := hsq'.of_mul_left
  have hu : Squarefree u := hsq'.of_mul_right.of_mul_left
  have hq₂ : Squarefree q₂ := hsq'.of_mul_right.of_mul_right
  have hq₀ : Squarefree q₀ := hu.of_mul_left
  have hruq : Nat.Coprime r (u * q₂) := Nat.coprime_of_squarefree_mul hsq'
  have hru : Nat.Coprime r u := hruq.coprime_mul_right_right
  have hrq₂ : Nat.Coprime r q₂ := hruq.coprime_mul_left_right
  have huq₂ : Nat.Coprime u q₂ := Nat.coprime_of_squarefree_mul hsq'.of_mul_right
  have hm₀eq : m₀ = r * u := hru.lcm_eq_mul
  have hm₀sf : Squarefree m₀ := by
    rw [hm₀eq]
    simpa only [u, Nat.mul_assoc] using hsq.of_mul_left
  let : NeZero r := ⟨hr.ne_zero⟩
  let : NeZero u := ⟨hu.ne_zero⟩
  let : NeZero q₂ := ⟨hq₂.ne_zero⟩
  let : NeZero q₀ := ⟨hq₀.ne_zero⟩
  let : NeZero m₀ := ⟨hm₀sf.ne_zero⟩
  have hm₀q₂ : Nat.Coprime m₀ q₂ := by rw [hm₀eq]; exact hrq₂.mul_left huq₂
  have hq₀u : q₀ ∣ u := ⟨q₁, rfl⟩
  have hq₀m₀ : q₀ ∣ m₀ := hq₀u.trans (Nat.dvd_lcm_right r u)
  have hq₀q₂ : Nat.Coprime q₀ q₂ := huq₂.of_dvd_left hq₀u
  have hrq₀ : Nat.Coprime r q₀ := hru.of_dvd_right hq₀u
  have hmP : Nat.lcm m₀ q₂ = P := by
    rw [hm₀q₂.lcm_eq_mul, hm₀eq]
    simp only [P, u, Nat.mul_assoc]
  have hPpos : 0 < P := Nat.pos_of_ne_zero hsq.ne_zero
  have hq₀P : q₀ ∣ P := by
    rw [← hmP]
    exact hq₀m₀.trans (Nat.dvd_lcm_left _ _)
  have hNpos : 0 < N := lt_of_lt_of_le (by exact_mod_cast NeZero.pos q₀) hNd
  have hb₂q₂ : Nat.Coprime b₂ q₂ := hb₂.coprime_mul_left_right
  obtain ⟨c₀, c₁, hphase, hc₀, hc₁⟩ := sourceTheta_single_reciprocal_data
    r q₀ q₁ q₂ a b₁ b₂ hsq ha hb₁ hb₂q₂ ℓ h
  have hquot : m₀ / q₀ = r * q₁ := by
    rw [show m₀ = q₀ * (r * q₁) by rw [hm₀eq]; dsimp only [u]; ring,
      Nat.mul_div_cancel_left _ (NeZero.pos q₀)]
  have he₀dvd : r * q₁ ∣ m₀ := by
    rw [← hquot]
    exact Nat.div_dvd_of_dvd hq₀m₀
  have hcoeff : Nat.gcd c₀.val (r * q₁) = Nat.gcd h.natAbs (r * q₁) := by
    calc
      _ = Nat.gcd (Nat.gcd c₀.val m₀) (r * q₁) := by
        rw [Nat.gcd_assoc, Nat.gcd_eq_right he₀dvd]
      _ = Nat.gcd (Nat.gcd h.natAbs m₀) (r * q₁) := congrArg (fun k => Nat.gcd k (r * q₁)) hc₀
      _ = _ := by rw [Nat.gcd_assoc, Nat.gcd_eq_right he₀dvd]
  have hecop : Nat.Coprime (r * q₁) q₂ := hm₀q₂.of_dvd_left he₀dvd
  let m : Fin 2 → ℕ := ![m₀, q₂]
  let c : Fin 2 → ℤ := ![(c₀.val : ℤ), (c₁.val : ℤ)]
  let shifts : Fin 2 → ℤ := ![0, ℓ * (r : ℤ)]
  have hm : ∀ i, Squarefree (m i) := by intro i; fin_cases i <;> assumption
  let mean : ℝ := ∏ i : Fin 2,
    (Nat.gcd (c i).natAbs (m i / Nat.gcd (m 0) (m 1) /
      Nat.gcd q₀ (m i / Nat.gcd (m 0) (m 1))) : ℝ) /
      (m i / Nat.gcd (m 0) (m 1) / Nat.gcd q₀ (m i / Nat.gcd (m 0) (m 1)) : ℕ)
  have hmean : mean = (D : ℝ) / (r * q₁ * q₂ : ℕ) := by
    dsimp only [mean]
    rw [Fin.prod_univ_two]
    change ((Nat.gcd c₀.val (m₀ / Nat.gcd m₀ q₂ /
      Nat.gcd q₀ (m₀ / Nat.gcd m₀ q₂)) : ℝ) /
        (m₀ / Nat.gcd m₀ q₂ / Nat.gcd q₀ (m₀ / Nat.gcd m₀ q₂) : ℕ)) *
      ((Nat.gcd c₁.val (q₂ / Nat.gcd m₀ q₂ /
      Nat.gcd q₀ (q₂ / Nat.gcd m₀ q₂)) : ℝ) /
        (q₂ / Nat.gcd m₀ q₂ / Nat.gcd q₀ (q₂ / Nat.gcd m₀ q₂) : ℕ)) = _
    simp only [hm₀q₂.gcd_eq_one, Nat.div_one, Nat.gcd_eq_left hq₀m₀,
      hquot, hq₀q₂.gcd_eq_one, hcoeff, hc₁]
    calc
      _ = (Nat.gcd h.natAbs (r * q₁ * q₂) : ℝ) / (r * q₁ * q₂ : ℕ) := by
        rw [Nat.Coprime.gcd_mul _ hecop]
        simp only [Nat.cast_mul]
        exact div_mul_div_comm _ _ _ _
      _ = _ := by simp only [D, Int.gcd_def, Int.natAbs_natCast]
  let I := Finset.Icc (⌈t₀ - T * N⌉ : ℤ) (⌊t₀ + T * N⌋ : ℤ)
  let f : ℤ → ℂ := fun n => ψ (((n : ℝ) - t₀) / N) *
    (reciprocalUnitPhase m₀ c₀ (n : ZMod m₀) *
      reciprocalUnitPhase q₂ c₁ ((n + ℓ * (r : ℤ) : ℤ) : ZMod q₂))
  let R := (Finset.Icc 1 q₀).filter
    (fun z : ℕ => sourceCompatibility r q₀ b₁ b₂ ℓ (z : ℤ) = 1)
  let W : ℕ → ℂ := fun z => ∑ n ∈ I, if Int.ModEq (q₀ : ℤ) n (z : ℤ) then f n else 0
  have hF (n : ℤ) : F n = (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) * f n := by
    dsimp only [F, f]
    rw [hphase]
    ring
  have hS : S = ∑ z ∈ R, W z := by
    change (∑ n ∈ I, F n) = _
    simp_rw [hF]
    exact sourceTheta_single_compat_decompose q₀ r b₁ b₂ ℓ I f
  have hcard : (R.card : ℝ) ≤ 2 * (g : ℝ) := by
    have hh := sourceCompatibility_fixed_shift_count_le q₀ r b₁ b₂ q₀ ℓ
      hb₁.coprime_mul_right_right hrq₀
    simpa only [R, g, div_self (show (q₀ : ℝ) ≠ 0 by exact_mod_cast NeZero.ne q₀),
      one_add_one_eq_two, mul_comm] using hh
  have hsum (B₀ : ℝ) (hB₀ : 0 ≤ B₀)
      (hw : ∀ z ∈ R, ‖W z‖ ≤ K * (P : ℝ) ^ η * B₀) :
      ‖S‖ ≤ (2 * K) * (P : ℝ) ^ η * (g : ℝ) * B₀ := by
    rw [hS]
    calc
      ‖∑ z ∈ R, W z‖ ≤ ∑ _z ∈ R, K * (P : ℝ) ^ η * B₀ := norm_sum_le_of_le _ hw
      _ = (R.card : ℝ) * (K * (P : ℝ) ^ η * B₀) := by simp
      _ ≤ (2 * (g : ℝ)) * (K * (P : ℝ) ^ η * B₀) :=
        mul_le_mul_of_nonneg_right hcard
          (mul_nonneg (mul_nonneg hK.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hB₀)
      _ = _ := by ring
  have hlocal (y : ℝ) (hy : 1 ≤ y)
      (hdense : ∀ X : ℝ, 1 ≤ X → X ≤ y * (P : ℝ) →
        ∃ d : ℕ, d ∣ P ∧ X / y ≤ (d : ℝ) ∧ (d : ℝ) ≤ X) (z : ℕ) :
      ‖W z‖ ≤ K * (P : ℝ) ^ η *
        (Real.sqrt (N / (q₀ : ℝ)) * ((P : ℝ) * y) ^ (1 / 6 : ℝ) +
          (N / (q₀ : ℝ)) * ((D : ℝ) / (r * q₁ * q₂ : ℕ))) ∧
      ‖W z‖ ≤ K * (P : ℝ) ^ η *
        (Real.sqrt ((P / q₀ : ℕ) : ℝ) +
          (N / (q₀ : ℝ)) * ((D : ℝ) / (r * q₁ * q₂ : ℕ))) := by
    have hmp : Nat.lcm (m 0) (m 1) = P := hmP
    have hh := hbound m hm y hy (by simpa only [hmp] using hdense)
      q₀ (by simpa only [hmp] using hq₀P) c shifts (z : ℤ) N t₀ hNd
      (by simpa only [hmp] using hN) ψ hψ hψs (by
        intro t
        simpa only [Real.rpow_zero, mul_one] using hψb t)
    have hphase' (n : ℤ) :
        (∏ i : Fin 2, letI : NeZero (m i) := ⟨(hm i).ne_zero⟩
          reciprocalUnitPhase (m i) (c i : ZMod (m i))
            ((n + shifts i : ℤ) : ZMod (m i))) =
          reciprocalUnitPhase m₀ c₀ (n : ZMod m₀) *
            reciprocalUnitPhase q₂ c₁
              ((n + ℓ * (r : ℤ) : ℤ) : ZMod q₂) := by
      rw [Fin.prod_univ_two]
      change reciprocalUnitPhase m₀ ((c₀.val : ℤ) : ZMod m₀)
        ((n + 0 : ℤ) : ZMod m₀) *
        reciprocalUnitPhase q₂ ((c₁.val : ℤ) : ZMod q₂)
          ((n + ℓ * (r : ℤ) : ℤ) : ZMod q₂) = _
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val, add_zero]
    dsimp only at hh
    simp_rw [hphase'] at hh
    change (∑' n : ℤ, if Int.ModEq (q₀ : ℤ) n (z : ℤ) then f n else 0) = W z ∧
      ‖W z‖ ≤ K * (Nat.lcm (m 0) (m 1) : ℝ) ^ η *
        (Real.sqrt (N / (q₀ : ℝ)) *
            ((Nat.lcm (m 0) (m 1) : ℝ) * y) ^ (1 / 6 : ℝ) +
          (N / (q₀ : ℝ)) * mean) ∧
      ‖W z‖ ≤ K * (Nat.lcm (m 0) (m 1) : ℝ) ^ η *
        (Real.sqrt ((Nat.lcm (m 0) (m 1) / q₀ : ℕ) : ℝ) +
          (N / (q₀ : ℝ)) * mean) at hh
    rw [hmp, hmean] at hh
    exact ⟨hh.2.1, hh.2.2⟩
  refine ⟨?_, ?_, ?_⟩
  · change (∑' n : ℤ, F n) = ∑ n ∈ I, F n
    apply tsum_eq_sum
    intro n hn
    have hz : ψ (((n : ℝ) - t₀) / N) = 0 := by
      by_contra hz
      have hsupport := hψs (show ((n : ℝ) - t₀) / N ∈ Function.support ψ from hz)
      have hlow := (le_div_iff₀ hNpos).1 hsupport.1
      have hupp := (div_le_iff₀ hNpos).1 hsupport.2
      apply hn
      exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith only [hlow]),
        Int.le_floor.mpr (by linarith only [hupp])⟩
    simp only [F, hz, zero_mul]
  · apply hsum _ (by positivity)
    intro z _
    apply (hlocal (P : ℝ) (by exact_mod_cast hPpos) ?_ z).2
    intro X hX hXsq
    have hPR : 0 < (P : ℝ) := by exact_mod_cast hPpos
    by_cases hXP : X ≤ (P : ℝ)
    · refine ⟨1, one_dvd P, (div_le_iff₀ hPR).2 ?_, ?_⟩
      · simpa only [Nat.cast_one, one_mul] using hXP
      · simpa only [Nat.cast_one] using hX
    · exact ⟨P, dvd_rfl, (div_le_iff₀ hPR).2 hXsq, le_of_not_ge hXP⟩
  · intro Y hY₁ hY₂
    have hq₁q₂ : Nat.Coprime q₁ q₂ :=
      huq₂.of_dvd_left (show q₁ ∣ u from dvd_mul_left _ _)
    have hPY : Nat.lcm (r * q₀ * q₁) (r * q₀ * q₂) = P := by
      rw [Nat.lcm_mul_left, hq₁q₂.lcm_eq_mul]
      simp only [P, Nat.mul_assoc]
    have hY : Nonempty (DenseDivisibilityWitness Y 1 P) := by
      rw [← hPY]
      exact sourceTheta_single_dense_lcm Y _ _ hY₁ hY₂
    have hdense : ∀ X : ℝ, 1 ≤ X → X ≤ (Y : ℝ) * (P : ℝ) →
        ∃ d : ℕ, d ∣ P ∧ X / (Y : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ X := by
      intro X hX hXY
      obtain ⟨u, v, huv, _, _, hlow, hupp⟩ :=
        (denseDivisibility_succ_iff.mp hY).2 0 0 rfl X hX hXY
      exact ⟨v, ⟨u, by simpa only [Nat.mul_comm] using huv⟩, hlow, hupp⟩
    apply hsum _ (add_nonneg
      (mul_nonneg (Real.sqrt_nonneg _)
        (Real.rpow_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans Y.property)) _))
      (mul_nonneg (div_nonneg hNpos.le (Nat.cast_nonneg _))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
    intro z _
    exact (hlocal (Y : ℝ) Y.property hdense z).1

theorem sourceSmoothFactor_signed_gcd_sum_le
    (D K : ℕ) (hD : 0 < D) (J : Finset ℤ)
    (hJ : ∀ h ∈ J, h ≠ 0 ∧ -(K : ℤ) ≤ h ∧ h ≤ (K : ℤ)) :
    (∑ h ∈ J, (Int.gcd h (D : ℤ) : ℝ)) ≤
      2 * (K : ℝ) * (D.divisors.card : ℝ) := by
  classical
  let S := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hzero : (0 : ℤ) ∈ S := by simp [S]
  have hsplit := Finset.sum_erase_add S (fun h => (Int.gcd h (D : ℤ) : ℝ)) hzero
  have hbound := signed_interval_gcd_sum_le D K hD
  have herase : (∑ h ∈ S.erase 0, (Int.gcd h (D : ℤ) : ℝ)) ≤
      2 * (K : ℝ) * (D.divisors.card : ℝ) := by
    change (∑ h ∈ S, (Int.gcd h (D : ℤ) : ℝ)) ≤ _ at hbound
    simp only [Int.gcd_zero_left, Int.natAbs_natCast] at hsplit
    linarith
  apply le_trans ?_ herase
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro h hh
    exact Finset.mem_erase.mpr ⟨(hJ h hh).1,
      Finset.mem_Icc.mpr (hJ h hh).2⟩
  · intro h _ _
    exact Nat.cast_nonneg _

theorem sourceSmoothFactor_terminal_geometry
    («ω» δ ε C x M N R Q H q γ : ℝ)
    (hC : 1 ≤ C) (hx : 1 ≤ x) (hε : 0 < ε) (hεsmall : ε ≤ 1 / 1000)
    (hM : 0 < M) (hN : 0 < N) (hR : 0 < R) (hQ : 0 < Q) (hq : 1 ≤ q)
    (hH : H = x ^ ε * R * Q ^ 2 / (q * M))
    (hMN : x / C ≤ M * N) (hNγ : N = x ^ γ)
    (hNR : N ≤ C * x ^ (δ + 6 * ε) * R)
    (hRQ : R * Q ≤ C * x ^ (1 / 2 + 2 * «ω» + ε))
    (hγlo : 1 / 4 + 7 * «ω» + 2 * δ + 100 * ε ≤ γ)
    (hγhi : γ ≤ 1 / 2 + ε) :
    H * Real.sqrt (N / q) *
        (2 * C ^ 2 * R * Q ^ 2 / q * x ^ δ) ^ (1 / 6 : ℝ) / N ≤
      2 * C ^ 5 * x ^ (-50 * ε) ∧
    H * q / (R * Q ^ 2) ≤ C * x ^ (-40 * ε) := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hHpos : 0 < H := by rw [hH]; positivity
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq
  have hlogtwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogMN := Real.log_le_log (div_pos hxpos hCpos) hMN
  have hlogNR := Real.log_le_log hN hNR
  have hlogRQ := Real.log_le_log (mul_pos hR hQ) hRQ
  have hlogN : Real.log N = γ * Real.log x := by
    rw [hNγ, Real.log_rpow hxpos]
  have hlogH : Real.log H = ε * Real.log x + Real.log R + 2 * Real.log Q -
      Real.log q - Real.log M := by
    rw [hH]
    simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow,
      Real.log_rpow, Nat.cast_ofNat]
    ring
  simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_rpow]
    at hlogMN hlogNR hlogRQ
  have hγlower := mul_le_mul_of_nonneg_right hγlo hlogx
  have hγupper := mul_le_mul_of_nonneg_right hγhi hlogx
  have hepslog : 0 ≤ ε * Real.log x := mul_nonneg hε.le hlogx
  have hsmalllog := mul_le_mul_of_nonneg_right hεsmall hlogx
  constructor
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    simp (disch := positivity) only [Real.sqrt_eq_rpow, Real.log_div, Real.log_mul,
      Real.log_pow, Real.log_rpow, Nat.cast_ofNat]
    rw [hlogH]
    nlinarith only [hlogMN, hlogNR, hlogRQ, hlogN, hγlower,
      hlogC, hlogq, hlogtwo, hepslog]
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow,
      Real.log_rpow, Nat.cast_ofNat]
    rw [hlogH]
    nlinarith only [hlogMN, hlogN, hγupper, hsmalllog, hlogx]

theorem sourceSmoothFactor_modulus_geometry
    («ω» δ ε C x N R Q γ : ℝ) (r q₀ q₁ q₂ : ℕ)
    (hω : 0 < «ω») (hδ : 0 < δ) (hε : 0 < ε) (hεsmall : ε ≤ 1 / 1000)
    (hC : 1 ≤ C) (hx : 1 ≤ x) (hlarge : 100 * C ^ 10 ≤ x ^ ε)
    (hN : 0 < N) (hR : 0 < R) (hQ : 0 < Q)
    (hNγ : N = x ^ γ) (hNR : N ≤ C * x ^ (δ + 6 * ε) * R)
    (hRQlo : x ^ (1 / 2 - ε) ≤ C * R * Q)
    (hRQhi : R * Q ≤ C * x ^ (1 / 2 + 2 * «ω» + ε))
    (hγlo : 1 / 4 + 7 * «ω» + 2 * δ + 100 * ε ≤ γ)
    (hγhi : γ ≤ 1 / 2 + ε)
    (hr : 0 < r) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hRr : R ≤ (r : ℝ)) (hrR : (r : ℝ) ≤ 2 * R)
    (hq₁lo : Q ≤ (q₀ * q₁ : ℕ)) (hq₁hi : (q₀ * q₁ : ℕ) ≤ 2 * Q)
    (_hq₂lo : Q ≤ (q₀ * q₂ : ℕ)) (hq₂hi : (q₀ * q₂ : ℕ) ≤ 2 * Q) :
    let P : ℕ := r * q₀ * q₁ * q₂
    (q₀ : ℝ) ≤ N ∧ (P : ℝ) ≤ x ^ (10 : ℝ) ∧
      N ≤ (P : ℝ) ^ (3 : ℝ) ∧
      (P : ℝ) ≤ 8 * R * Q ^ 2 / (q₀ : ℝ) ∧
      R * Q ≤ (P : ℝ) := by
  intro P
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hqpos : (0 : ℝ) < q₀ := by exact_mod_cast hq₀
  have hqone : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀
  have hPpos : (0 : ℝ) < P := by dsimp only [P]; positivity
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have hlog2_100 : Real.log 2 ≤ Real.log 100 :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hlog8_100 : Real.log 8 ≤ Real.log 100 :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hloglarge := Real.log_le_log (by positivity : 0 < 100 * C ^ 10) hlarge
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Real.log_rpow,
    Nat.cast_ofNat] at hloglarge
  have hlogNR := Real.log_le_log hN hNR
  have hlogRQhi := Real.log_le_log (mul_pos hR hQ) hRQhi
  have hlogRQlo := Real.log_le_log (Real.rpow_pos_of_pos hxpos _) hRQlo
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
    at hlogNR hlogRQhi hlogRQlo
  have hlogN : Real.log N = γ * Real.log x := by rw [hNγ, Real.log_rpow hxpos]
  have hγlower := mul_le_mul_of_nonneg_right hγlo hlogx
  have hγupper := mul_le_mul_of_nonneg_right hγhi hlogx
  have hωlog : 0 ≤ «ω» * Real.log x := mul_nonneg hω.le hlogx
  have hδlog : 0 ≤ δ * Real.log x := mul_nonneg hδ.le hlogx
  have hεlog : 0 ≤ ε * Real.log x := mul_nonneg hε.le hlogx
  have hsmalllog := mul_le_mul_of_nonneg_right hεsmall hlogx
  have hPupper : (P : ℝ) ≤ 8 * R * Q ^ 2 / (q₀ : ℝ) := by
    apply (le_div_iff₀ hqpos).mpr
    calc
      (P : ℝ) * (q₀ : ℝ) =
          (r : ℝ) * ((q₀ * q₁ : ℕ) : ℝ) * ((q₀ * q₂ : ℕ) : ℝ) := by
        dsimp only [P]
        push_cast
        ring
      _ ≤ (2 * R) * (2 * Q) * (2 * Q) := by gcongr
      _ = _ := by ring
  have hPlower : R * Q ≤ (P : ℝ) := by
    have hq₂one : (1 : ℝ) ≤ q₂ := by exact_mod_cast hq₂
    calc
      R * Q ≤ (r : ℝ) * ((q₀ * q₁ : ℕ) : ℝ) :=
        mul_le_mul hRr hq₁lo hQ.le (Nat.cast_nonneg _)
      _ ≤ (r : ℝ) * ((q₀ * q₁ : ℕ) : ℝ) * (q₂ : ℝ) :=
        le_mul_of_one_le_right (by positivity) hq₂one
      _ = _ := by dsimp only [P]; push_cast; ring
  have hqN : (q₀ : ℝ) ≤ N := by
    have hqQ : (q₀ : ℝ) ≤ 2 * Q := by
      have hqmul : (q₀ : ℝ) ≤ ((q₀ * q₁ : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_right q₀ hq₁
      exact hqmul.trans hq₁hi
    apply hqQ.trans
    apply (Real.log_le_log_iff (by positivity) hN).mp
    rw [Real.log_mul (by norm_num) hQ.ne']
    nlinarith only [hlogNR, hlogRQhi, hloglarge, hlog2_100, hlogN,
      hγlower, hωlog, hδlog, hεlog, hlogC]
  have hPx : (P : ℝ) ≤ x ^ (10 : ℝ) := by
    have hP' : (P : ℝ) ≤ 8 * R * Q ^ 2 :=
      hPupper.trans (div_le_self (by positivity) hqone)
    have hlogP := Real.log_le_log hPpos hP'
    simp (disch := positivity) only [Real.log_mul, Real.log_pow, Nat.cast_ofNat]
      at hlogP
    apply (Real.log_le_log_iff hPpos (Real.rpow_pos_of_pos hxpos _)).mp
    rw [Real.log_rpow hxpos]
    nlinarith only [hlogP, hlogNR, hlogRQhi, hloglarge, hlog8_100, hlogN,
      hγlower, hωlog, hδlog, hεlog, hlogC, hlogx]
  have hNP : N ≤ (P : ℝ) ^ (3 : ℝ) := by
    have hlogP := Real.log_le_log (mul_pos hR hQ) hPlower
    rw [Real.log_mul hR.ne' hQ.ne'] at hlogP
    apply (Real.log_le_log_iff hN (Real.rpow_pos_of_pos hPpos _)).mp
    rw [Real.log_rpow hPpos]
    nlinarith only [hlogP, hlogRQlo, hloglarge, hlogN, hγupper,
      hsmalllog, hlogC, hlogx, hlog2, hlog2_100]
  exact ⟨hqN, hPx, hNP, hPupper, hPlower⟩

theorem sourceSmoothFactor_normalized_pair
    (cN TN W s : ℝ) (hcN : 0 < cN) (hW : 0 < W)
    (ψ : ℝ → ℂ) (hψ : ContDiff ℝ 1 ψ)
    (hsupport : Function.support ψ ⊆ Set.Icc cN TN)
    (hbound : ∀ t : ℝ, ‖ψ t‖ ≤ W ∧ ‖deriv ψ t‖ ≤ W) :
    ∃ φ : ℝ → ℂ, ContDiff ℝ 1 φ ∧
      Function.support φ ⊆ Set.Icc (-(max 1 TN)) (max 1 TN) ∧
      (∀ t : ℝ, ‖φ t‖ ≤ 1 ∧ ‖deriv φ t‖ ≤ 2) ∧
      ∀ t : ℝ, ψ t * star (ψ (t + s)) = ((W ^ 2 : ℝ) : ℂ) * φ t := by
  let f : ℝ → ℂ := fun t => ψ t * star (ψ (t + s))
  have hshift : ContDiff ℝ 1 (fun t : ℝ => ψ (t + s)) :=
    hψ.comp (contDiff_id.add contDiff_const)
  have hstar : ContDiff ℝ 1 (fun t : ℝ => star (ψ (t + s))) := by
    simpa only [Function.comp_def, Complex.conjCLE_apply, Complex.star_def] using
      Complex.conjCLE.contDiff.comp hshift
  have hf : ContDiff ℝ 1 f := hψ.mul hstar
  let φ : ℝ → ℂ := (W ^ 2)⁻¹ • f
  have hWsq : 0 < W ^ 2 := sq_pos_of_pos hW
  have hφ : ContDiff ℝ 1 φ := ContDiff.const_smul (W ^ 2)⁻¹ hf
  have hφeq (t : ℝ) : f t = ((W ^ 2 : ℝ) : ℂ) * φ t := by
    simp only [φ, Pi.smul_apply, Complex.real_smul, Complex.ofReal_inv]
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hWsq.ne'), one_mul]
  refine ⟨φ, hφ, ?_, ?_, hφeq⟩
  · intro t ht
    have hψt : ψ t ≠ 0 := by
      intro hz
      have hfzero : f t = 0 := by simp only [f, hz, zero_mul]
      exact ht (by simp only [φ, Pi.smul_apply, hfzero, smul_zero])
    have hh := hsupport hψt
    exact ⟨by linarith [hh.1, le_max_left (1 : ℝ) TN], hh.2.trans (le_max_right _ _)⟩
  · intro t
    have hfnorm : ‖f t‖ ≤ W ^ 2 := by
      dsimp only [f]
      rw [norm_mul, norm_star]
      simpa only [pow_two] using
        mul_le_mul (hbound t).1 (hbound (t + s)).1 (norm_nonneg _) hW.le
    have hderiv : ‖deriv f t‖ ≤ 2 * W ^ 2 := by
      dsimp only [f]
      rw [deriv_fun_mul (hψ.differentiable_one t) (hstar.differentiable_one t),
        deriv.star, deriv_comp_add_const]
      calc
        _ ≤ ‖deriv ψ t * star (ψ (t + s))‖ +
          ‖ψ t * star (deriv ψ (t + s))‖ := norm_add_le _ _
        _ ≤ W * W + W * W := by
          simp only [norm_mul, norm_star]
          exact add_le_add
            (mul_le_mul (hbound t).2 (hbound (t + s)).1 (norm_nonneg _) hW.le)
            (mul_le_mul (hbound t).1 (hbound (t + s)).2 (norm_nonneg _) hW.le)
        _ = _ := by ring
    constructor
    · calc
        ‖φ t‖ = (W ^ 2)⁻¹ * ‖f t‖ := by
          simp only [φ, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hWsq.le)]
        _ ≤ (W ^ 2)⁻¹ * W ^ 2 := mul_le_mul_of_nonneg_left hfnorm (inv_nonneg.mpr hWsq.le)
        _ = 1 := inv_mul_cancel₀ hWsq.ne'
    · calc
        ‖deriv φ t‖ = (W ^ 2)⁻¹ * ‖deriv f t‖ := by
          rw [show φ = (W ^ 2)⁻¹ • f from rfl, deriv_const_smul _ (hf.differentiable_one t),
            norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hWsq.le)]
        _ ≤ (W ^ 2)⁻¹ * (2 * W ^ 2) :=
          mul_le_mul_of_nonneg_left hderiv (inv_nonneg.mpr hWsq.le)
        _ = 2 := by field_simp

open Classical in
theorem sourceSmoothFactor_fiber_uniform_power_saving
    («ω» δ ε C cN TN L : ℝ)
    (hω : 0 < «ω») (hδ : 0 < δ) (hε : 0 < ε) (hεsmall : ε ≤ 1 / 1000)
    (hC : 1 ≤ C) (hcN : 0 < cN) (_hNT : cN ≤ TN) (hL : 0 ≤ L) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ M N R Q H γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q →
        x / C ≤ M * N → N = x ^ γ →
        N ≤ C * x ^ (δ + 6 * ε) * R →
        R ≤ C * x ^ (-2 * ε) * N →
        x ^ (1 / 2 - ε) ≤ C * R * Q →
        R * Q ≤ C * x ^ (1 / 2 + 2 * «ω» + ε) →
        1 / 4 + 7 * «ω» + 2 * δ + 100 * ε ≤ γ →
        γ ≤ 1 / 2 + ε →
      ∀ r q₀ a b₁ b₂ : ℕ, 0 < r → 0 < q₀ →
        R ≤ (r : ℝ) → (r : ℝ) ≤ 2 * R →
        H = x ^ ε * R * Q ^ 2 / ((q₀ : ℝ) * M) → 1 ≤ H →
      ∀ (Y : Set.Ici (1 : ℝ)), (Y : ℝ) ≤ x ^ δ →
      ∀ (F : Finset (ℕ × ℕ)) (J : Finset ℤ),
        (∀ q ∈ F,
          0 < q.1 ∧ 0 < q.2 ∧ Squarefree (r * q₀ * q.1 * q.2) ∧
          Q ≤ (q₀ * q.1 : ℕ) ∧ (q₀ * q.1 : ℕ) ≤ 2 * Q ∧
          Q ≤ (q₀ * q.2 : ℕ) ∧ (q₀ * q.2 : ℕ) ≤ 2 * Q) →
        (∀ q ∈ F,
          Nonempty (DenseDivisibilityWitness
            Y 1 (r * q₀ * q.1)) ∧
          Nonempty (DenseDivisibilityWitness
            Y 1 (r * q₀ * q.2))) →
        (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) →
        Nat.Coprime a r →
        (∀ q ∈ F, Nat.Coprime b₁ (q₀ * q.1) ∧ Nat.Coprime b₂ (q₀ * q.2)) →
      ∀ (ℓ : ℤ) (ψN : ℝ → ℂ),
        ContDiff ℝ 1 ψN → Function.support ψN ⊆ Set.Icc cN TN →
        (∀ t : ℝ, ‖ψN t‖ ≤ x ^ (ε / 100) ∧ ‖deriv ψN t‖ ≤ x ^ (ε / 100)) →
      ∀ (c : (ℕ × ℕ) → ℤ → ℂ), (∀ q ∈ F, ∀ h ∈ J, ‖c q h‖ ≤ L) →
      let β : ℕ →₀ ℂ := positiveCompactProfileSequence ψN TN N 0
      let βℤ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      (∑ q ∈ F, ‖∑ n ∈ βℤ.support,
        βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
          (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          ∑ h ∈ J, c q h * sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h‖) ≤
        K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) /
          (q₀ : ℝ) ^ 2 * x ^ (-ε / 4) := by
  obtain ⟨K₀, hK₀, hsingle⟩ := sourceTheta_single_smooth_bounds
    (max 1 TN) 1 2 (ε / 1000) (le_max_left _ _) (by norm_num) (by norm_num) (by positivity)
  obtain ⟨Cτ, hCτ, hτraw⟩ := exists_card_divisors_bound (by positivity : 0 < ε / 2000)
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by positivity : 0 < ε / 200)).eventually_ge_atTop Cτ)
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hε).eventually_ge_atTop (100 * C ^ 10))
  let K : ℝ := 4 * K₀ * (L + 1) * (320 * C ^ 5 + 8 * C)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, max 1 (max X₁ X₂), hK, le_max_left _ _, ?_⟩
  intro x hx M N R Q H γ hM hN hR hQ hMN hNγ hNR hRN hRQlo hRQhi hγlo hγhi
    r q₀ a b₁ b₂ hr hq₀ hRr hrR hH hHone Y hY F J hF hdense hJ ha hb ℓ ψN
    hψ hψs hψb c hc β βℤ
  have hxone : 1 ≤ x := (le_max_left _ _).trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hlarge : 100 * C ^ 10 ≤ x ^ ε :=
    hX₂ x ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hτconstant : Cτ ≤ x ^ (ε / 200) :=
    hX₁ x ((le_max_left _ _).trans ((le_max_right _ _).trans hx))
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hqpos : (0 : ℝ) < q₀ := by exact_mod_cast hq₀
  have hqone : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀
  have hHpos : 0 < H := zero_lt_one.trans_le hHone
  have hYnonneg : 0 ≤ (Y : ℝ) := zero_le_one.trans Y.property
  let D : ℝ := x ^ (ε / 100)
  have hDpos : 0 < D := Real.rpow_pos_of_pos hxpos _
  have hDone : 1 ≤ D := Real.one_le_rpow hxone (by positivity)
  have hτ (n : ℕ) (hn : 0 < n) (hnx : (n : ℝ) ≤ x ^ (10 : ℝ)) :
      (n.divisors.card : ℝ) ≤ D := by
    calc
      _ ≤ Cτ * (n : ℝ) ^ (ε / 2000) := hτraw n hn.ne'
      _ ≤ x ^ (ε / 200) * (x ^ (10 : ℝ)) ^ (ε / 2000) :=
        mul_le_mul hτconstant
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hnx (by positivity))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hxpos.le _)
      _ = D := by
        rw [← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos]
        congr 1
        ring
  let P : (ℕ × ℕ) → ℕ := fun q => r * q₀ * q.1 * q.2
  have hmod (q : ℕ × ℕ) (hq : q ∈ F) :
      (q₀ : ℝ) ≤ N ∧ (P q : ℝ) ≤ x ^ (10 : ℝ) ∧
        N ≤ (P q : ℝ) ^ (3 : ℝ) ∧
        (P q : ℝ) ≤ 8 * R * Q ^ 2 / (q₀ : ℝ) ∧ R * Q ≤ (P q : ℝ) := by
    rcases hF q hq with ⟨hq₁, hq₂, _, hq₁lo, hq₁hi, hq₂lo, hq₂hi⟩
    exact sourceSmoothFactor_modulus_geometry «ω» δ ε C x N R Q γ r q₀ q.1 q.2
      hω hδ hε hεsmall hC hxone hlarge hN hR hQ hNγ hNR hRQlo hRQhi hγlo hγhi
      hr hq₀ hq₁ hq₂ hRr hrR hq₁lo hq₁hi hq₂lo hq₂hi
  have hPlower (q : ℕ × ℕ) (hq : q ∈ F) :
      R * Q ^ 2 / (q₀ : ℝ) ≤ (P q : ℝ) := by
    rcases hF q hq with ⟨_, _, _, hq₁lo, _, hq₂lo, _⟩
    apply (div_le_iff₀ hqpos).mpr
    calc
      R * Q ^ 2 = R * Q * Q := by ring
      _ ≤ (r : ℝ) * ((q₀ * q.1 : ℕ) : ℝ) * ((q₀ * q.2 : ℕ) : ℝ) :=
        mul_le_mul (mul_le_mul hRr hq₁lo hQ.le (Nat.cast_nonneg _))
          hq₂lo hQ.le (by positivity)
      _ = _ := by dsimp only [P]; push_cast; ring
  have hPη (q : ℕ × ℕ) (hq : q ∈ F) : (P q : ℝ) ^ (ε / 1000) ≤ D := by
    calc
      _ ≤ (x ^ (10 : ℝ)) ^ (ε / 1000) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (hmod q hq).2.1 (by positivity)
      _ = D := by rw [← Real.rpow_mul hxpos.le]; congr 1; ring
  let HN : ℕ := ⌊2 * H⌋₊
  have hHN : (HN : ℝ) ≤ 2 * H := Nat.floor_le (by positivity)
  have hJnat (h : ℤ) (hh : h ∈ J) : h ≠ 0 ∧ -(HN : ℤ) ≤ h ∧ h ≤ (HN : ℤ) := by
    have hcast : (h.natAbs : ℝ) = |(h : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hreal : (h.natAbs : ℝ) ≤ 2 * H := by rw [hcast]; exact (hJ h hh).2
    have habs : h.natAbs ≤ HN :=
      (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ 2 * H)).mpr hreal
    exact ⟨(hJ h hh).1, by omega, by omega⟩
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
  have hcoordinate (q : ℕ × ℕ) (hq : q ∈ F) :
      (q.1 : ℝ) ≤ 2 * Q / (q₀ : ℝ) ∧ (q.2 : ℝ) ≤ 2 * Q / (q₀ : ℝ) := by
    rcases hF q hq with ⟨_, _, _, _, hq₁hi, _, hq₂hi⟩
    constructor <;> apply (le_div_iff₀ hqpos).mpr
    · simpa only [Nat.cast_mul, mul_comm] using hq₁hi
    · simpa only [Nat.cast_mul, mul_comm] using hq₂hi
  have hFcard : (F.card : ℝ) ≤ 4 * Q ^ 2 / (q₀ : ℝ) ^ 2 := by
    let QN : ℕ := ⌊2 * Q / (q₀ : ℝ)⌋₊
    have hsub : F ⊆ (Finset.Icc 1 QN) ×ˢ (Finset.Icc 1 QN) := by
      intro q hq
      apply Finset.mem_product.mpr
      constructor
      · exact Finset.mem_Icc.mpr ⟨(hF q hq).1,
          (Nat.le_floor_iff (by positivity)).mpr (hcoordinate q hq).1⟩
      · exact Finset.mem_Icc.mpr ⟨(hF q hq).2.1,
          (Nat.le_floor_iff (by positivity)).mpr (hcoordinate q hq).2⟩
    have hcard : F.card ≤ QN ^ 2 := by
      simpa only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, pow_two] using
        Finset.card_le_card hsub
    calc
      (F.card : ℝ) ≤ (QN : ℝ) ^ 2 := by exact_mod_cast hcard
      _ ≤ (2 * Q / (q₀ : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 2
      _ = _ := by ring
  let B : ℝ := Real.sqrt (N / (q₀ : ℝ)) *
    (8 * C ^ 2 * R * Q ^ 2 / (q₀ : ℝ) * x ^ δ) ^ (1 / 6 : ℝ)
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  have hscale := sourceSmoothFactor_terminal_geometry «ω» δ ε (2 * C) x M N R Q H
    (q₀ : ℝ) γ (by linarith) hxone hε hεsmall hM hN hR hQ hqone hH
    (by
      calc
        x / (2 * C) ≤ x / C :=
          div_le_div_of_nonneg_left hxpos.le hCpos (by linarith)
        _ ≤ M * N := hMN)
    hNγ
    (hNR.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show C ≤ 2 * C by linarith)
        (Real.rpow_nonneg hxpos.le _)) hR.le))
    (hRQhi.trans (mul_le_mul_of_nonneg_right (show C ≤ 2 * C by linarith)
      (Real.rpow_nonneg hxpos.le _)))
    hγlo hγhi
  have hdeep : H * B ≤ 64 * C ^ 5 * N * x ^ (-50 * ε) := by
    have hh := (div_le_iff₀ hN).mp hscale.1
    have hbase : 2 * (2 * C) ^ 2 * R * Q ^ 2 / (q₀ : ℝ) * x ^ δ =
      8 * C ^ 2 * R * Q ^ 2 / (q₀ : ℝ) * x ^ δ := by ring
    rw [hbase] at hh
    dsimp only [B]
    nlinarith only [hh]
  have hmeanScale : H * N * (q₀ : ℝ) / (R * Q ^ 2) ≤
      2 * C * N * x ^ (-40 * ε) := by
    calc
      _ = N * (H * (q₀ : ℝ) / (R * Q ^ 2)) := by ring
      _ ≤ N * (2 * C * x ^ (-40 * ε)) :=
        mul_le_mul_of_nonneg_left hscale.2 hN.le
      _ = _ := by ring
  let g : ℝ := (Int.gcd (q₀ : ℤ) ℓ : ℝ)
  have hg0 : 0 ≤ g := Nat.cast_nonneg _
  obtain ⟨φ, hφ, hφs, hφb, hφeq⟩ := sourceSmoothFactor_normalized_pair
    cN TN D (((ℓ * (r : ℤ) : ℤ) : ℝ) / N) hcN hDpos ψN hψ hψs hψb
  have hβ (n : ℤ) : βℤ n = ψN ((n : ℝ) / N) :=
    positiveCompactProfileSequence_intCast_eq cN TN N hcN hN ψN hψs n
  have hproduct (n : ℤ) :
      βℤ n * star (βℤ (n + ℓ * (r : ℤ))) = ((D ^ 2 : ℝ) : ℂ) * φ ((n : ℝ) / N) := by
    rw [hβ, hβ]
    rw [show (((n + ℓ * (r : ℤ) : ℤ) : ℝ) / N) =
      (n : ℝ) / N + ((ℓ * (r : ℤ) : ℤ) : ℝ) / N by push_cast; ring]
    exact hφeq _
  have hφzero (n : ℤ) (hn : n ∉ βℤ.support) : φ ((n : ℝ) / N) = 0 := by
    have hh := hproduct n
    rw [Finsupp.notMem_support_iff.mp hn, zero_mul] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (by exact_mod_cast (sq_pos_of_pos hDpos).ne')
  let I := Finset.Icc (⌈-((max 1 TN) * N)⌉ : ℤ) (⌊(max 1 TN) * N⌋ : ℤ)
  let S : (ℕ × ℕ) → ℤ → ℂ := fun q h =>
    ∑ n ∈ I, φ ((n : ℝ) / N) * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
      sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h
  have hlocal (q : ℕ × ℕ) (hq : q ∈ F) (h : ℤ) :
      (∑ n ∈ βℤ.support, φ ((n : ℝ) / N) *
        (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h) = S q h ∧
      ‖S q h‖ ≤ K₀ * D * g *
        (B + (N * (q₀ : ℝ) / (R * Q ^ 2)) *
          (Int.gcd h ((r * q.1 * q.2 : ℕ) : ℤ) : ℝ)) := by
    rcases hF q hq with ⟨hq₁, hq₂, hsq, _, _, _, _⟩
    have hh := hsingle r q₀ q.1 q.2 a b₁ b₂ hsq ha (hb q hq).1 (hb q hq).2
      ℓ h N 0 (hmod q hq).1 (hmod q hq).2.2.1 φ hφ hφs hφb
    dsimp only at hh
    simp only [sub_zero, zero_sub, zero_add] at hh
    change (∑' n : ℤ, φ ((n : ℝ) / N) *
        (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h) = S q h ∧ _ at hh
    constructor
    · rw [← hh.1]
      symm
      apply tsum_eq_sum
      intro n hn
      simp only [hφzero n hn, zero_mul]
    · have hd := hh.2.2 Y (hdense q hq).1 (hdense q hq).2
      have hroot : Real.sqrt (N / (q₀ : ℝ)) *
          ((P q : ℝ) * (Y : ℝ)) ^ (1 / 6 : ℝ) ≤ B := by
        apply mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        apply Real.rpow_le_rpow
          (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans Y.property)) ?_ (by norm_num)
        calc
          (P q : ℝ) * (Y : ℝ) ≤
              (8 * R * Q ^ 2 / (q₀ : ℝ)) * x ^ δ :=
            mul_le_mul (hmod q hq).2.2.2.1 hY (zero_le_one.trans Y.property) (by positivity)
          _ ≤ 8 * C ^ 2 * R * Q ^ 2 / (q₀ : ℝ) * x ^ δ := by
            have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
            gcongr
            nlinarith only [hC2]
      have hmean : (N / (q₀ : ℝ)) *
          ((Int.gcd h ((r * q.1 * q.2 : ℕ) : ℤ) : ℝ) / (r * q.1 * q.2 : ℕ)) ≤
          (N * (q₀ : ℝ) / (R * Q ^ 2)) *
            (Int.gcd h ((r * q.1 * q.2 : ℕ) : ℤ) : ℝ) := by
        have hPpos : (0 : ℝ) < P q := by dsimp only [P]; positivity
        have hinv : N / (P q : ℝ) ≤ N * (q₀ : ℝ) / (R * Q ^ 2) := by
          calc
            N / (P q : ℝ) ≤ N / (R * Q ^ 2 / (q₀ : ℝ)) :=
              div_le_div_of_nonneg_left hN.le (by positivity) (hPlower q hq)
            _ = _ := by field_simp
        calc
          _ = (N / (P q : ℝ)) * (Int.gcd h ((r * q.1 * q.2 : ℕ) : ℤ) : ℝ) := by
            dsimp only [P]
            push_cast
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg _)
      exact hd.trans (mul_le_mul
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hPη q hq) hK₀.le) hg0)
        (add_le_add hroot hmean) (by positivity) (by positivity))
  have hgcd (q : ℕ × ℕ) (hq : q ∈ F) :
      (∑ h ∈ J, (Int.gcd h ((r * q.1 * q.2 : ℕ) : ℤ) : ℝ)) ≤ 4 * H * D := by
    have hq₁ := (hF q hq).1
    have hq₂ := (hF q hq).2.1
    have hdpos : 0 < r * q.1 * q.2 := by positivity
    have hdP : r * q.1 * q.2 ≤ P q := by
      simpa only [P, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
        Nat.le_mul_of_pos_right (r * q.1 * q.2) hq₀
    have hdτ := hτ (r * q.1 * q.2) hdpos
      ((Nat.cast_le.mpr hdP).trans (hmod q hq).2.1)
    calc
      _ ≤ 2 * (HN : ℝ) * ((r * q.1 * q.2).divisors.card : ℝ) :=
        sourceSmoothFactor_signed_gcd_sum_le _ HN hdpos J hJnat
      _ ≤ 2 * (2 * H) * D := by gcongr
      _ = _ := by ring
  have hrow (q : ℕ × ℕ) (hq : q ∈ F) :
      ‖∑ n ∈ βℤ.support, βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
        (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
        ∑ h ∈ J, c q h * sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h‖ ≤
      K₀ * L * g * D ^ 3 *
        (5 * H * B + 4 * H * N * (q₀ : ℝ) / (R * Q ^ 2) * D) := by
    have heq :
        (∑ n ∈ βℤ.support, βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
          (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          ∑ h ∈ J, c q h * sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h) =
        ((D ^ 2 : ℝ) : ℂ) * ∑ h ∈ J, c q h * S q h := by
      simp_rw [hproduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      rw [← (hlocal q hq h).1]
      simp only [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg D)]
    calc
      D ^ 2 * ‖∑ h ∈ J, c q h * S q h‖ ≤ D ^ 2 * ∑ h ∈ J,
          L * (K₀ * D * g * (B + (N * (q₀ : ℝ) / (R * Q ^ 2)) *
            (Int.gcd h ((r * q.1 * q.2 : ℕ) : ℤ) : ℝ))) := by
        apply mul_le_mul_of_nonneg_left ?_ (sq_nonneg D)
        apply norm_sum_le_of_le
        intro h hh
        rw [norm_mul]
        exact mul_le_mul (hc q hq h hh) (hlocal q hq h).2 (norm_nonneg _) hL
      _ = K₀ * L * g * D ^ 3 *
          ((J.card : ℝ) * B + (N * (q₀ : ℝ) / (R * Q ^ 2)) *
            ∑ h ∈ J, (Int.gcd h ((r * q.1 * q.2 : ℕ) : ℤ) : ℝ)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          nsmul_eq_mul]
        ring
      _ ≤ K₀ * L * g * D ^ 3 *
          ((5 * H) * B + (N * (q₀ : ℝ) / (R * Q ^ 2)) * (4 * H * D)) := by
        apply mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_right hJcard hB0)
          (mul_le_mul_of_nonneg_left (hgcd q hq) (by positivity))
      _ = _ := by ring
  have hbracket :
      5 * H * B + 4 * H * N * (q₀ : ℝ) / (R * Q ^ 2) * D ≤
        (320 * C ^ 5 + 8 * C) * N * D * x ^ (-40 * ε) := by
    have hpow : x ^ (-50 * ε) ≤ x ^ (-40 * ε) :=
      Real.rpow_le_rpow_of_exponent_le hxone (by linarith)
    have hfirst : 5 * H * B ≤ 320 * C ^ 5 * N * D * x ^ (-40 * ε) := by
      calc
        5 * H * B ≤ 320 * C ^ 5 * N * x ^ (-50 * ε) := by nlinarith only [hdeep]
        _ ≤ 320 * C ^ 5 * N * x ^ (-40 * ε) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_left hDone
            (show 0 ≤ 320 * C ^ 5 * N * x ^ (-40 * ε) by positivity)
          nlinarith only [hh]
    have hsecond : 4 * H * N * (q₀ : ℝ) / (R * Q ^ 2) * D ≤
        8 * C * N * D * x ^ (-40 * ε) := by
      calc
        _ = (H * N * (q₀ : ℝ) / (R * Q ^ 2)) * (4 * D) := by ring
        _ ≤ (2 * C * N * x ^ (-40 * ε)) * (4 * D) :=
          mul_le_mul_of_nonneg_right hmeanScale (by positivity)
        _ = _ := by ring
    nlinarith only [hfirst, hsecond]
  have hpower : D ^ 4 * x ^ (-40 * ε) ≤ x ^ (-ε / 4) := by
    calc
      D ^ 4 * x ^ (-40 * ε) = x ^ ((ε / 100) * 4 + (-40 * ε)) := by
        dsimp only [D]
        rw [← Real.rpow_mul_natCast hxpos.le, ← Real.rpow_add hxpos]
        simp only [Nat.cast_ofNat]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hxone (by linarith)
  have hrowfinal (q : ℕ × ℕ) (hq : q ∈ F) :
      ‖∑ n ∈ βℤ.support, βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
        (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
        ∑ h ∈ J, c q h * sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h‖ ≤
        K₀ * (L + 1) * (320 * C ^ 5 + 8 * C) * g * N * x ^ (-ε / 4) := by
    apply (hrow q hq).trans
    calc
      _ ≤ K₀ * L * g * D ^ 3 *
          ((320 * C ^ 5 + 8 * C) * N * D * x ^ (-40 * ε)) :=
        mul_le_mul_of_nonneg_left hbracket (by positivity)
      _ = (K₀ * L * (320 * C ^ 5 + 8 * C) * g * N) *
          (D ^ 4 * x ^ (-40 * ε)) := by ring
      _ ≤ (K₀ * L * (320 * C ^ 5 + 8 * C) * g * N) * x ^ (-ε / 4) :=
        mul_le_mul_of_nonneg_left hpower (by positivity)
      _ ≤ _ := by gcongr; linarith
  calc
    _ ≤ ∑ _q ∈ F, K₀ * (L + 1) * (320 * C ^ 5 + 8 * C) * g * N * x ^ (-ε / 4) :=
      Finset.sum_le_sum hrowfinal
    _ = (F.card : ℝ) *
        (K₀ * (L + 1) * (320 * C ^ 5 + 8 * C) * g * N * x ^ (-ε / 4)) := by simp
    _ ≤ (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) *
        (K₀ * (L + 1) * (320 * C ^ 5 + 8 * C) * g * N * x ^ (-ε / 4)) :=
      mul_le_mul_of_nonneg_right hFcard (by positivity)
    _ = _ := by dsimp only [K, g]; ring

open Classical in
theorem sourceSmoothFactor_uniform_band
    («ω» δ ε C cM TM cN TN LM : ℝ)
    (hω : 0 < «ω») (hδ : 0 < δ) (hε : 0 < ε) (hεsmall : ε ≤ 1 / 1000)
    (hC : 1 ≤ C) (hcM : 0 < cM) (hMT : cM ≤ TM)
    (hcN : 0 < cN) (hNT : cN ≤ TN) (hLM : 0 ≤ LM) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ M N R Q H γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q →
        x / C ≤ M * N → N = x ^ γ →
        N ≤ C * x ^ (δ + 6 * ε) * R →
        R ≤ C * x ^ (-2 * ε) * N →
        x ^ (1 / 2 - ε) ≤ C * R * Q →
        R * Q ≤ C * x ^ (1 / 2 + 2 * «ω» + ε) →
        1 / 4 + 7 * «ω» + 2 * δ + 100 * ε ≤ γ →
        γ ≤ 1 / 2 + ε →
      ∀ q₀ a b₁ b₂ : ℕ,
        H = x ^ ε * R * Q ^ 2 / ((q₀ : ℝ) * M) → 1 ≤ H →
      ∀ (Y : Set.Ici (1 : ℝ)), (Y : ℝ) ≤ x ^ δ →
      ∀ (𝒜 : Finset (ℕ × ℕ × ℕ × ℕ)) (J : Finset ℤ),
        (∀ t ∈ 𝒜,
          t.2.1 = 1 ∧ 0 < t.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
          Squarefree (t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2) ∧
          R ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * R ∧
          Q ≤ (q₀ * t.2.2.1 : ℕ) ∧ (q₀ * t.2.2.1 : ℕ) ≤ 2 * Q ∧
          Q ≤ (q₀ * t.2.2.2 : ℕ) ∧ (q₀ * t.2.2.2 : ℕ) ≤ 2 * Q) →
        (∀ t ∈ 𝒜,
          Nonempty (DenseDivisibilityWitness
            Y 1 (t.1 * q₀ * t.2.2.1)) ∧
          Nonempty (DenseDivisibilityWitness
            Y 1 (t.1 * q₀ * t.2.2.2))) →
        (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) →
        (∀ t ∈ 𝒜, Nat.Coprime a t.1 ∧
          Nat.Coprime b₁ (q₀ * t.2.2.1) ∧ Nat.Coprime b₂ (q₀ * t.2.2.2)) →
      ∀ (ν : ℕ × ℕ → ℂ),
        (∀ t ∈ 𝒜,
          ‖ν (q₀ * t.2.1 * t.2.2.1, t.1)‖ ≤ 1 ∧
          ‖ν (q₀ * t.2.2.2, t.1)‖ ≤ 1) →
      ∀ (ℓ : ℤ) (ψM : ℝ → ℝ) (ψN : ℝ → ℂ),
        Function.support ψM ⊆ Set.Icc cM TM → (∀ t : ℝ, |ψM t| ≤ LM) →
        ContDiff ℝ 1 ψN → Function.support ψN ⊆ Set.Icc cN TN →
        (∀ t : ℝ, ‖ψN t‖ ≤ x ^ (ε / 100) ∧ ‖deriv ψN t‖ ≤ x ^ (ε / 100)) →
      let β : ℕ →₀ ℂ := positiveCompactProfileSequence ψN TN N 0
      let βℤ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      let P : (ℕ × ℕ × ℕ × ℕ) → ℕ := fun t =>
        t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2
      (∑ t ∈ 𝒜,
        ‖ν (q₀ * t.2.1 * t.2.2.1, t.1) * star (ν (q₀ * t.2.2.2, t.1)) *
          ((M : ℂ) / (P t : ℂ)) *
            ∑ n ∈ βℤ.support.filter (fun n =>
              Int.gcd n ((t.1 * q₀ * t.2.1 * t.2.2.1 : ℕ) : ℤ) = 1 ∧
              Int.gcd (n + ℓ * (t.1 : ℤ)) ((q₀ * t.2.2.2 : ℕ) : ℤ) = 1),
              βℤ n * star (βℤ (n + ℓ * (t.1 : ℤ))) *
                (sourceCompatibility t.1 q₀ b₁ b₂ ℓ n : ℂ) *
                  ∑ h ∈ J, sourcePhi ψM M (P t) h *
                    sourceTheta t.1 q₀ t.2.1 t.2.2.1 t.2.2.2 a b₁ b₂ ℓ n h‖) ≤
        K * M * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) * x ^ (-ε / 4) := by
  have hTM : 0 < TM := hcM.trans_le hMT
  have hPhiBound : 0 ≤ TM * LM := mul_nonneg hTM.le hLM
  obtain ⟨K, X, hK, hX, hfiber⟩ := sourceSmoothFactor_fiber_uniform_power_saving
    «ω» δ ε C cN TN (TM * LM) hω hδ hε hεsmall hC hcN hNT hPhiBound
  refine ⟨2 * K, X, mul_pos (by norm_num) hK, hX, ?_⟩
  intro x hx M N R Q H γ hM hN hR hQ hMN hNγ hNR hRN hRQlo hRQ hγlo hγhi
    q₀ a b₁ b₂ hH hHone Y hYx 𝒜 J h𝒜 h𝒜Y hJ hprimitive ν hν ℓ ψM ψN hψMs hψMb
    hψN hψNs hψNb β βℤ P
  have hxone : 1 ≤ x := hX.trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  by_cases h𝒜empty : 𝒜 = ∅
  · simp only [h𝒜empty, Finset.sum_empty]
    positivity
  obtain ⟨t₀', ht₀'⟩ := Finset.nonempty_iff_ne_empty.mpr h𝒜empty
  have hsf := (h𝒜 t₀' ht₀').2.2.2.2.1
  have hq₀ : 0 < q₀ :=
    Nat.pos_of_ne_zero hsf.of_mul_left.of_mul_left.of_mul_left.of_mul_right.ne_zero
  have hqpos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hPhi (d : ℕ) (h : ℤ) : ‖sourcePhi ψM M d h‖ ≤ TM * LM := by
    have hb := sourcePhiRealFactor_sampling_and_norm cM TM M LM hcM hMT hM hLM
      ψM hψMs hψMb d h
    have heq := hb.2.1 1
    simp only [Nat.cast_one, Nat.one_mul] at heq
    simpa only [heq] using hb.2.2 (1 : ℝ)
  let Rs : Finset ℕ := 𝒜.image Prod.fst
  let F : ℕ → Finset (ℕ × ℕ) := fun r =>
    (𝒜.filter (fun t => t.1 = r)).image (fun t => t.2.2)
  let w : ℕ → (ℕ × ℕ) → ℝ := fun r q =>
    ‖∑ n ∈ βℤ.support, βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
      (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
        ∑ h ∈ J, sourcePhi ψM M (r * q₀ * q.1 * q.2) h *
          sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h‖
  have hw (r : ℕ) (q : ℕ × ℕ) : 0 ≤ w r q := norm_nonneg _
  have hF (r : ℕ) (q : ℕ × ℕ) (hq : q ∈ F r) :
      0 < q.1 ∧ 0 < q.2 ∧ Squarefree (r * q₀ * q.1 * q.2) ∧
        Q ≤ (q₀ * q.1 : ℕ) ∧ (q₀ * q.1 : ℕ) ≤ 2 * Q ∧
        Q ≤ (q₀ * q.2 : ℕ) ∧ (q₀ * q.2 : ℕ) ≤ 2 * Q := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨htA, htr⟩ := Finset.mem_filter.mp ht
    obtain ⟨hu, _, hq₁, hq₂, hsf, _, _, hq₁lo, hq₁hi, hq₂lo, hq₂hi⟩ := h𝒜 t htA
    refine ⟨hq₁, hq₂, ?_, hq₁lo, hq₁hi, hq₂lo, hq₂hi⟩
    simpa only [hu, Nat.mul_one, htr] using hsf
  have hFY (r : ℕ) (q : ℕ × ℕ) (hq : q ∈ F r) :
      Nonempty (DenseDivisibilityWitness Y 1 (r * q₀ * q.1)) ∧
      Nonempty (DenseDivisibilityWitness Y 1 (r * q₀ * q.2)) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨htA, htr⟩ := Finset.mem_filter.mp ht
    simpa only [htr] using h𝒜Y t htA
  have hFprimitive (r : ℕ) (q : ℕ × ℕ) (hq : q ∈ F r) :
      Nat.Coprime b₁ (q₀ * q.1) ∧ Nat.Coprime b₂ (q₀ * q.2) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
    exact (hprimitive t (Finset.mem_filter.mp ht).1).2
  have hrow (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ 𝒜) := by
    obtain ⟨hu, hr, hv, hq₂, _, hRr, _, hQ₁, _, hQ₂, _⟩ := h𝒜 t ht
    have hraw := sourceHighGamma_weighted_row_norm t.1 q₀ t.2.1 t.2.2.1 t.2.2.2
      a b₁ b₂ ℓ M R Q hM hR hQ hr hq₀ (by omega) hv hq₂ hRr
      (by simpa only [hu, Nat.mul_one] using hQ₁) hQ₂
      (ν (q₀ * t.2.1 * t.2.2.1, t.1)) (ν (q₀ * t.2.2.2, t.1))
      (hν t ht).1 (hν t ht).2 βℤ.support J βℤ (fun h => sourcePhi ψM M (P t) h)
    dsimp only at hraw
    conv_rhs at hraw => simp only [P, hu, Nat.mul_one]
    exact hraw
  have hlocal (r : ℕ) (hr : r ∈ Rs) :
      (∑ q ∈ F r, w r q) ≤
        K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) ^ 2 * x ^ (-ε / 4) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨_, hr, _, _, _, hRr, hrR, _, _, _, _⟩ := h𝒜 t ht
    exact hfiber x hx M N R Q H γ hM hN hR hQ hMN hNγ hNR hRN hRQlo hRQ hγlo hγhi
      t.1 q₀ a b₁ b₂ hr hq₀ hRr hrR hH hHone Y hYx (F t.1) J (hF t.1) (hFY t.1)
      hJ (hprimitive t ht).1 (hFprimitive t.1) ℓ ψN hψN hψNs hψNb
      (fun q h => sourcePhi ψM M (t.1 * q₀ * q.1 * q.2) h)
      (fun _ _ h _ => hPhi _ h)
  have hsumr (r : ℕ) :
      (∑ t ∈ 𝒜.filter (fun t => t.1 = r), w t.1 t.2.2) = ∑ q ∈ F r, w r q := by
    have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2)
        (𝒜.filter (fun t => t.1 = r) : Set _) := by
      intro t ht s hs heq
      obtain ⟨htA, htr⟩ := Finset.mem_filter.mp ht
      obtain ⟨hsA, hsr⟩ := Finset.mem_filter.mp hs
      exact Prod.ext (htr.trans hsr.symm)
        (Prod.ext ((h𝒜 t htA).1.trans (h𝒜 s hsA).1.symm) heq)
    calc
      _ = ∑ t ∈ 𝒜.filter (fun t => t.1 = r), w r t.2.2 := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [(Finset.mem_filter.mp ht).2]
      _ = _ := (Finset.sum_image hinj).symm
  have hRcard : (Rs.card : ℝ) ≤ 2 * R := by
    have hsub : Rs ⊆ Finset.Icc 1 ⌊2 * R⌋₊ := by
      intro r hr
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨_, hr, _, _, _, _, hrR, _, _, _, _⟩ := h𝒜 t ht
      exact Finset.mem_Icc.mpr ⟨hr, (Nat.le_floor_iff (by positivity)).mpr hrR⟩
    have hh : Rs.card ≤ ⌊2 * R⌋₊ := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (by positivity))
  have hfamily : (∑ t ∈ 𝒜, w t.1 t.2.2) ≤
      (2 * R) * (K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) /
        (q₀ : ℝ) ^ 2 * x ^ (-ε / 4)) := by
    calc
      _ = ∑ r ∈ Rs, ∑ t ∈ 𝒜.filter (fun t => t.1 = r), w t.1 t.2.2 :=
        (Finset.sum_fiberwise_of_maps_to (s := 𝒜) (t := Rs) (g := Prod.fst)
          (fun t ht => Finset.mem_image_of_mem Prod.fst ht) _).symm
      _ = ∑ r ∈ Rs, ∑ q ∈ F r, w r q := Finset.sum_congr rfl (fun r _ => hsumr r)
      _ ≤ ∑ _r ∈ Rs,
          K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) ^ 2 * x ^ (-ε / 4) :=
        Finset.sum_le_sum hlocal
      _ = (Rs.card : ℝ) *
          (K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) ^ 2 * x ^ (-ε / 4)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hRcard (by positivity)
  calc
    _ ≤ ∑ t ∈ 𝒜, (M * (q₀ : ℝ) / (R * Q ^ 2)) * w t.1 t.2.2 := Finset.sum_le_sum hrow
    _ = (M * (q₀ : ℝ) / (R * Q ^ 2)) * ∑ t ∈ 𝒜, w t.1 t.2.2 := (Finset.mul_sum ..).symm
    _ ≤ (M * (q₀ : ℝ) / (R * Q ^ 2)) *
        ((2 * R) * (K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) /
          (q₀ : ℝ) ^ 2 * x ^ (-ε / 4))) :=
      mul_le_mul_of_nonneg_left hfamily (by positivity)
    _ = _ := by field_simp [hR.ne', hQ.ne', hqpos.ne']


end
#print axioms positiveCompactProfileSequence_apply
#print axioms positiveCompactProfile_fixedMask_uniform_log_saving
#print axioms sourceSmoothFactor_uniform_band
end PrimeGap186

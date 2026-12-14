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

-- PrimeGaps186.lean 64564 .. 64588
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

-- PrimeGaps186.lean 65070 .. 65074
theorem phaseCRT_map_inv {m n : ℕ} (f : ZMod m →+* ZMod n)
    {z : ZMod m} (hz : IsUnit z) : f z⁻¹ = (f z)⁻¹ := by
  symm
  apply ZMod.inv_eq_of_mul_eq_one
  rw [← map_mul, ZMod.mul_inv_of_unit z hz, map_one]

-- PrimeGaps186.lean 66358 .. 66444
section
open Polynomial
theorem profile_interval_hasSum (T N t₀ : ℝ) (hN : 0 < N)
    (ψ : ℝ → ℂ) (hsupp : Function.support ψ ⊆ Set.Icc (-T) T)
    (d : ℕ) (a : ℤ) (F : ℤ → ℂ) :
    HasSum (fun n : ℤ => if Int.ModEq (d : ℤ) n a
      then ψ (((n : ℝ) - t₀) / N) * F n else 0)
        (∑ n ∈ Finset.Icc (⌈t₀ - T * N⌉ : ℤ) (⌊t₀ + T * N⌋ : ℤ),
          if Int.ModEq (d : ℤ) n a then ψ (((n : ℝ) - t₀) / N) * F n else 0) := by
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  have hzero : ψ (((n : ℝ) - t₀) / N) = 0 := by
    by_contra he
    have hh := hsupp (show ((n : ℝ) - t₀) / N ∈ Function.support ψ from he)
    have hl : t₀ - T * N ≤ (n : ℝ) := by
      have := (le_div_iff₀ hN).1 hh.1
      linarith
    have hu : (n : ℝ) ≤ t₀ + T * N := by
      have := (div_le_iff₀ hN).1 hh.2
      linarith
    apply hn
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hl, Int.le_floor.mpr hu⟩
  simp only [hzero, zero_mul, ite_self]

theorem progression_sampling (ψ : ℝ → ℂ) (hψ : ContDiff ℝ 1 ψ)
    (D : ℝ) (hD : 0 ≤ D) (hb : ∀ x, ‖ψ x‖ ≤ D ∧ ‖deriv ψ x‖ ≤ D)
    (N t₀ : ℝ) (d : ℕ) (hd : 0 < d) (hNd : (d : ℝ) ≤ N)
    (U : ℝ) (hU : 1 ≤ U) (β : ℤ) (k : ℕ)
    (hk : (k : ℝ) ≤ (U - 1) * (N / (d : ℝ))) :
    let w : ℕ → ℂ := fun j => ψ ((((β + (d : ℤ) * (j : ℤ)) : ℝ) - t₀) / N)
    let V : ℝ := if k = 0 then 0 else
      ‖w (k - 1)‖ + ∑ j ∈ Finset.range (k - 1), ‖w (j + 1) - w j‖
    V ≤ U * D ∧ ‖∑ j ∈ Finset.range k, w j‖ ≤ U * D * (N / (d : ℝ)) ∧
      Real.sqrt (k : ℝ) ≤ U * Real.sqrt (N / (d : ℝ)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hnR : 0 < N := lt_of_lt_of_le hdR hNd
  let X := N / (d : ℝ)
  have hX : 1 ≤ X := (le_div_iff₀ hdR).2 (by simpa using hNd)
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  let w : ℕ → ℂ := fun j => ψ ((((β + (d : ℤ) * (j : ℤ)) : ℝ) - t₀) / N)
  have hw (j : ℕ) : ‖w j‖ ≤ D := (hb _).1
  have hadj (j : ℕ) : ‖w (j + 1) - w j‖ ≤ D / X := by
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hψ.differentiable_one x) (fun x _ => (hb x).2)
      (convex_univ : Convex ℝ (Set.univ : Set ℝ))
      (Set.mem_univ ((((β + (d : ℤ) * (j : ℤ)) : ℝ) - t₀) / N))
      (Set.mem_univ ((((β + (d : ℤ) * ((j + 1 : ℕ) : ℤ)) : ℝ) - t₀) / N))
    change ‖w (j + 1) - w j‖ ≤ _ at hm
    have hslope : ((((β + (d : ℤ) * ((j + 1 : ℕ) : ℤ)) : ℝ) - t₀) / N) -
        ((((β + (d : ℤ) * (j : ℤ)) : ℝ) - t₀) / N) = (d : ℝ) / N := by
      push_cast
      ring
    simp only [hslope, Real.norm_eq_abs, abs_of_pos (div_pos hdR hnR)] at hm
    simpa [X, div_div, mul_comm, mul_left_comm, div_eq_mul_inv] using hm
  constructor
  · by_cases he : k = 0
    · simp [he, mul_nonneg (le_trans zero_le_one hU) hD]
    simp only [he, ↓reduceIte]
    have hsum : (∑ j ∈ Finset.range (k - 1), ‖w (j + 1) - w j‖) ≤
        (k : ℝ) * (D / X) := by
      calc
        _ ≤ ∑ _j ∈ Finset.range (k - 1), D / X := Finset.sum_le_sum (fun j _ => hadj j)
        _ = (k - 1 : ℕ) * (D / X) := by simp
        _ ≤ (k : ℝ) * (D / X) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.sub_le k 1) (div_nonneg hD hXpos.le)
    have hquot : (k : ℝ) / X ≤ U - 1 := (div_le_iff₀ hXpos).2 hk
    have hterm : (k : ℝ) * (D / X) ≤ (U - 1) * D := by
      calc
        _ = (k : ℝ) / X * D := by ring
        _ ≤ (U - 1) * D := mul_le_mul_of_nonneg_right hquot hD
    linarith only [hw (k - 1), hsum, hterm]
  constructor
  · calc
      ‖∑ j ∈ Finset.range k, w j‖ ≤ ∑ j ∈ Finset.range k, ‖w j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range k, D := Finset.sum_le_sum (fun j _ => hw j)
      _ = (k : ℝ) * D := by simp
      _ ≤ U * D * X := by
        have hk' : (k : ℝ) ≤ U * X := hk.trans (by nlinarith only [hXpos])
        nlinarith only [mul_le_mul_of_nonneg_right hk' hD]
  · calc
      Real.sqrt (k : ℝ) ≤ Real.sqrt ((U - 1) * X) := Real.sqrt_le_sqrt hk
      _ ≤ U * Real.sqrt X := by
        rw [Real.sqrt_mul (by linarith)]
        have hu : Real.sqrt (U - 1) ≤ U := by
          apply Real.sqrt_le_iff.mpr
          constructor
          · linarith
          · nlinarith
        exact mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _)
end

-- PrimeGaps186.lean 66789 .. 66809
theorem full_weighted_sum_dft
    (m : ℕ) [NeZero m] (w F : ZMod m → ℂ) :
    (∑ x : ZMod m, w x * F x) =
      (m : ℂ)⁻¹ * ∑ ξ : ZMod m, ZMod.dft w ξ * ZMod.dft F (-ξ) := by
  classical
  have hinv (x : ZMod m) : w x = (m : ℂ)⁻¹ * ∑ ξ : ZMod m,
      ZMod.stdAddChar (ξ * x) * ZMod.dft w ξ := by
    simpa only [LinearEquiv.symm_apply_apply, smul_eq_mul] using
      ZMod.invDFT_apply (ZMod.dft w) x
  have hpair (ξ : ZMod m) : ZMod.dft F (-ξ) = ∑ x : ZMod m,
      ZMod.stdAddChar (ξ * x) * F x := by
    simp [ZMod.dft_apply, smul_eq_mul, mul_comm]
  calc
    _ = (m : ℂ)⁻¹ * ∑ x : ZMod m, ∑ ξ : ZMod m,
        ZMod.stdAddChar (ξ * x) * ZMod.dft w ξ * F x := by
      conv_lhs => simp only [hinv]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = (m : ℂ)⁻¹ * ∑ ξ : ZMod m, ZMod.dft w ξ * ZMod.dft F (-ξ) := by
      rw [Finset.sum_comm]
      simp_rw [hpair, Finset.mul_sum]
      simp only [mul_assoc, mul_left_comm, mul_comm]

-- PrimeGaps186.lean 67047 .. 67164
theorem compactProfile_second_difference_bounds
    (T Lw N t₀ : ℝ)
    (hT : 0 ≤ T) (hLw : 0 ≤ Lw) (hN : 0 < N)
    (ψ : ℝ → ℂ) (hψ : ContDiff ℝ 2 ψ)
    (hsupport : Function.support ψ ⊆ Set.Icc (-T) T)
    (hbound : ∀ t : ℝ,
      ‖ψ t‖ ≤ Lw ∧ ‖deriv ψ t‖ ≤ Lw ∧ ‖deriv (deriv ψ) t‖ ≤ Lw) :
    let A : ℤ := ⌈t₀ - T * N⌉
    let B : ℤ := ⌊t₀ + T * N⌋
    let a : ℤ → ℂ := fun n => ψ (((n : ℝ) - t₀) / N)
    let Δ₂ : ℤ → ℂ := fun n => a (n + 2) - 2 * a (n + 1) + a n
    (∀ n : ℤ, n ∉ Finset.Icc A B → a n = 0) ∧
    (∑ n ∈ Finset.Icc A B, ‖a n‖) ≤ (2 * T * N + 1) * Lw ∧
    (∀ n : ℤ, n ∉ Finset.Icc (A - 2) B → Δ₂ n = 0) ∧
    (∀ n : ℤ, ‖Δ₂ n‖ ≤ Lw / N ^ 2) ∧
    (∑ n ∈ Finset.Icc (A - 2) B, ‖Δ₂ n‖) ≤
      (2 * T * N + 3) * Lw / N ^ 2 := by
  classical
  intro A B a Δ₂
  have hA : t₀ - T * N ≤ (A : ℝ) := Int.le_ceil _
  have hB : (B : ℝ) ≤ t₀ + T * N := Int.floor_le _
  have hcard (j : ℕ) :
      ((Finset.Icc (A - (j : ℤ)) B).card : ℝ) ≤ 2 * T * N + (j : ℝ) + 1 := by
    have hab : A ≤ B + 1 :=
      (Int.ceil_mono (show t₀ - T * N ≤ t₀ + T * N by
        nlinarith [mul_nonneg hT hN.le])).trans (Int.ceil_le_floor_add_one _)
    have he : ((Finset.Icc (A - (j : ℤ)) B).card : ℝ) =
        (B : ℝ) + 1 - ((A : ℝ) - (j : ℝ)) := by
      exact_mod_cast (Int.card_Icc_of_le (A - (j : ℤ)) B (by omega))
    rw [he]
    linarith
  have hzero (n : ℤ) (hn : n ∉ Finset.Icc A B) : a n = 0 := by
    by_contra he
    have hh := hsupport (show ((n : ℝ) - t₀) / N ∈ Function.support ψ from he)
    have hlo : t₀ - T * N ≤ (n : ℝ) := by
      have := (le_div_iff₀ hN).mp hh.1
      linarith
    have hhi : (n : ℝ) ≤ t₀ + T * N := by
      have := (div_le_iff₀ hN).mp hh.2
      linarith
    exact hn (Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hlo, Int.le_floor.mpr hhi⟩)
  have hmass : (∑ n ∈ Finset.Icc A B, ‖a n‖) ≤ (2 * T * N + 1) * Lw := by
    calc
      _ ≤ ∑ _n ∈ Finset.Icc A B, Lw :=
        Finset.sum_le_sum (fun n hn => (hbound _).1)
      _ = ((Finset.Icc A B).card : ℝ) * Lw := by simp
      _ ≤ (2 * T * N + 1) * Lw := by
        apply mul_le_mul_of_nonneg_right _ hLw
        simpa only [Nat.cast_zero, sub_zero, add_zero] using hcard 0
  have hΔzero (n : ℤ) (hn : n ∉ Finset.Icc (A - 2) B) : Δ₂ n = 0 := by
    have hn₀ : n ∉ Finset.Icc A B := by
      simp only [Finset.mem_Icc] at hn ⊢
      omega
    have hn₁ : n + 1 ∉ Finset.Icc A B := by
      simp only [Finset.mem_Icc] at hn ⊢
      omega
    have hn₂ : n + 2 ∉ Finset.Icc A B := by
      simp only [Finset.mem_Icc] at hn ⊢
      omega
    simp only [Δ₂, hzero n hn₀, hzero (n + 1) hn₁, hzero (n + 2) hn₂,
      mul_zero, sub_self, add_zero]
  let h : ℝ := 1 / N
  have hh : 0 < h := one_div_pos.mpr hN
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  let g : ℝ → ℂ := fun x => ψ (x + h) - ψ x
  have hshift : Differentiable ℝ (fun x : ℝ => ψ (x + h)) :=
    hψd.comp (differentiable_id.add_const h)
  have hg : Differentiable ℝ g := hshift.sub hψd
  have hgderiv (x : ℝ) : deriv g x = deriv ψ (x + h) - deriv ψ x := by
    dsimp only [g]
    rw [deriv_fun_sub (hshift x) (hψd x), deriv_comp_add_const]
  have hgbound (x : ℝ) : ‖deriv g x‖ ≤ Lw * h := by
    rw [hgderiv]
    have hx := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun y _ => hψ.differentiable_deriv_two y) (fun y _ => (hbound y).2.2)
      (convex_univ : Convex ℝ (Set.univ : Set ℝ))
      (Set.mem_univ x) (Set.mem_univ (x + h))
    simpa only [add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos hh] using hx
  have hsecond (x : ℝ) :
      ‖ψ (x + 2 * h) - 2 * ψ (x + h) + ψ x‖ ≤ Lw * h ^ 2 := by
    have hx := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun y _ => hg y) (fun y _ => hgbound y)
      (convex_univ : Convex ℝ (Set.univ : Set ℝ))
      (Set.mem_univ x) (Set.mem_univ (x + h))
    have he : g (x + h) - g x = ψ (x + 2 * h) - 2 * ψ (x + h) + ψ x := by
      dsimp only [g]
      rw [show x + h + h = x + 2 * h by ring]
      ring
    rw [he, add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos hh] at hx
    calc
      _ ≤ (Lw * h) * h := hx
      _ = Lw * h ^ 2 := by ring
  have hΔbound (n : ℤ) : ‖Δ₂ n‖ ≤ Lw / N ^ 2 := by
    let x : ℝ := ((n : ℝ) - t₀) / N
    have h₁ : (((n + 1 : ℤ) : ℝ) - t₀) / N = x + h := by
      dsimp only [x, h]
      push_cast
      ring
    have h₂ : (((n + 2 : ℤ) : ℝ) - t₀) / N = x + 2 * h := by
      dsimp only [x, h]
      push_cast
      ring
    change ‖ψ ((((n + 2 : ℤ) : ℝ) - t₀) / N) -
      2 * ψ ((((n + 1 : ℤ) : ℝ) - t₀) / N) + ψ x‖ ≤ Lw / N ^ 2
    rw [h₁, h₂]
    calc
      _ ≤ Lw * h ^ 2 := hsecond x
      _ = Lw / N ^ 2 := by
        dsimp only [h]
        field_simp
  refine ⟨hzero, hmass, hΔzero, hΔbound, ?_⟩
  calc
    _ ≤ ∑ _n ∈ Finset.Icc (A - 2) B, Lw / N ^ 2 :=
      Finset.sum_le_sum (fun n hn => hΔbound n)
    _ = ((Finset.Icc (A - 2) B).card : ℝ) * (Lw / N ^ 2) := by simp
    _ ≤ (2 * T * N + (2 : ℝ) + 1) * (Lw / N ^ 2) :=
      mul_le_mul_of_nonneg_right (hcard 2) (div_nonneg hLw (sq_nonneg N))
    _ = (2 * T * N + 3) * Lw / N ^ 2 := by ring

-- PrimeGaps186.lean 67460 .. 67504
theorem sourcePhase_inv_mul {q : ℕ} (x y : ZMod q)
    (hx : IsUnit x) (hy : IsUnit y) : (x * y)⁻¹ = y⁻¹ * x⁻¹ := by
  rcases hx with ⟨u, rfl⟩
  rcases hy with ⟨v, rfl⟩
  simp only [← Units.val_mul, ZMod.inv_coe_unit, mul_inv_rev]

theorem sourcePhase_stdAddChar_three
    (r U V : ℕ) [NeZero r] [NeZero U] [NeZero V]
    (hru : Nat.Coprime r (U * V)) (huv : Nat.Coprime U V) (j : ℤ) :
    ZMod.stdAddChar (j : ZMod (r * (U * V))) =
      ZMod.stdAddChar (((U * V : ℕ) : ZMod r)⁻¹ * (j : ZMod r)) *
        ZMod.stdAddChar (((r * V : ℕ) : ZMod U)⁻¹ * (j : ZMod U)) *
        ZMod.stdAddChar (((r * U : ℕ) : ZMod V)⁻¹ * (j : ZMod V)) := by
  let πU : ZMod (U * V) →+* ZMod U :=
    (RingHom.fst (ZMod U) (ZMod V)).comp (ZMod.chineseRemainder huv).toRingHom
  let πV : ZMod (U * V) →+* ZMod V :=
    (RingHom.snd (ZMod U) (ZMod V)).comp (ZMod.chineseRemainder huv).toRingHom
  have hunit : IsUnit (r : ZMod (U * V)) :=
    (ZMod.isUnit_iff_coprime r (U * V)).mpr hru
  have hinvU : ((r * V : ℕ) : ZMod U)⁻¹ =
      (V : ZMod U)⁻¹ * (r : ZMod U)⁻¹ := by
    rw [Nat.cast_mul, sourcePhase_inv_mul (r : ZMod U) (V : ZMod U)
      ((ZMod.isUnit_iff_coprime r U).mpr hru.coprime_mul_right_right)
      ((ZMod.isUnit_iff_coprime V U).mpr huv.symm)]
  have hinvV : ((r * U : ℕ) : ZMod V)⁻¹ =
      (U : ZMod V)⁻¹ * (r : ZMod V)⁻¹ := by
    rw [Nat.cast_mul, sourcePhase_inv_mul (r : ZMod V) (U : ZMod V)
      ((ZMod.isUnit_iff_coprime r V).mpr hru.coprime_mul_left_right)
      ((ZMod.isUnit_iff_coprime U V).mpr huv)]
  have hinner :
      ZMod.stdAddChar ((r : ZMod (U * V))⁻¹ * (j : ZMod (U * V))) =
        ZMod.stdAddChar (((r * V : ℕ) : ZMod U)⁻¹ * (j : ZMod U)) *
          ZMod.stdAddChar (((r * U : ℕ) : ZMod V)⁻¹ * (j : ZMod V)) := by
    have hchar := stdAddChar_coprime_crt U V huv
      ((r : ZMod (U * V))⁻¹ * (j : ZMod (U * V)))
    change ZMod.stdAddChar ((r : ZMod (U * V))⁻¹ * (j : ZMod (U * V))) =
      ZMod.stdAddChar ((V : ZMod U)⁻¹ *
        πU ((r : ZMod (U * V))⁻¹ * (j : ZMod (U * V)))) *
      ZMod.stdAddChar ((U : ZMod V)⁻¹ *
        πV ((r : ZMod (U * V))⁻¹ * (j : ZMod (U * V)))) at hchar
    simpa only [map_mul, phaseCRT_map_inv πU hunit, phaseCRT_map_inv πV hunit,
      map_natCast, map_intCast, hinvU, hinvV, mul_assoc] using hchar
  have houter := stdAddChar_coprime_crt r (U * V) hru (j : ZMod (r * (U * V)))
  simp only [map_intCast, Prod.fst_intCast, Prod.snd_intCast] at houter
  rw [houter, hinner, mul_assoc]

-- PrimeGaps186.lean 67801 .. 67960
section
open scoped FourierTransform SchwartzMap ContDiff
theorem poisson_grid_reindex (m : ℕ) [NeZero m] (F : ℝ → ℂ)
    (hs : Summable (fun j : ℤ => ‖F ((j : ℝ) / (m : ℝ))‖)) :
    (∀ ξ : ZMod m,
      Summable (fun k : ℤ => ‖F ((k : ℝ) + (ξ.val : ℝ) / (m : ℝ))‖)) ∧
    (∑ ξ : ZMod m, ∑' k : ℤ,
      ‖F ((k : ℝ) + (ξ.val : ℝ) / (m : ℝ))‖) =
      ∑' j : ℤ, ‖F ((j : ℝ) / (m : ℝ))‖ := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpoint (p : ℤ × Fin (m + 1)) :
        (((Int.divModEquiv (m + 1)).symm p : ℤ) : ℝ) / ((m + 1 : ℕ) : ℝ) =
          (p.1 : ℝ) + (p.2.val : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      rw [Int.divModEquiv_symm_apply]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
      rw [add_div, mul_div_cancel_right₀ _ hm]
    have he : Summable (fun p : ℤ × Fin (m + 1) =>
        ‖F ((((Int.divModEquiv (m + 1)).symm p : ℤ) : ℝ) /
          ((m + 1 : ℕ) : ℝ))‖) :=
      ((Int.divModEquiv (m + 1)).symm.summable_iff
        (f := fun j : ℤ => ‖F ((j : ℝ) / ((m + 1 : ℕ) : ℝ))‖)).mpr hs
    have hp : Summable (fun p : ℤ × Fin (m + 1) =>
        ‖F ((p.1 : ℝ) + (p.2.val : ℝ) / ((m + 1 : ℕ) : ℝ))‖) :=
      he.congr fun p => congrArg (fun t : ℝ => ‖F t‖) (hpoint p)
    refine ⟨fun ξ => hp.prod_symm.prod_factor ξ, ?_⟩
    calc
      (∑ ξ : Fin (m + 1), ∑' k : ℤ,
          ‖F ((k : ℝ) + (ξ.val : ℝ) / ((m + 1 : ℕ) : ℝ))‖) =
          ∑' p : ℤ × Fin (m + 1),
            ‖F ((p.1 : ℝ) + (p.2.val : ℝ) / ((m + 1 : ℕ) : ℝ))‖ := by
        simpa only [tsum_fintype] using
          (hp.tsum_comm (f := fun (k : ℤ) (ξ : Fin (m + 1)) =>
            ‖F ((k : ℝ) + (ξ.val : ℝ) / ((m + 1 : ℕ) : ℝ))‖)).trans
              hp.tsum_prod.symm
      _ = ∑' j : ℤ, ‖F ((j : ℝ) / ((m + 1 : ℕ) : ℝ))‖ := by
        simpa only [hpoint] using (Int.divModEquiv (m + 1)).symm.tsum_eq
          (fun j : ℤ => ‖F ((j : ℝ) / ((m + 1 : ℕ) : ℝ))‖)

theorem compactProfile_poisson_completion
    (m : ℕ) [NeZero m] (T N t₀ : ℝ)
    (hT : 0 ≤ T) (hN : 0 < N)
    (ψ : ℝ → ℂ) (hψ : ContDiff ℝ ∞ ψ)
    (hsupport : Function.support ψ ⊆ Set.Icc (-T) T) :
    let w : ℝ → ℂ := fun t => ψ ((t - t₀) / N)
    let A : ℤ := ⌈t₀ - T * N⌉
    let K : ℕ := (⌊t₀ + T * N⌋ + 1 - A).toNat
    let W : ZMod m → ℂ := integerIntervalResidueWeight m A K
      (fun j => w ((A : ℝ) + (j : ℝ)))
    Summable (fun j : ℤ => ‖𝓕 w ((j : ℝ) / (m : ℝ))‖) ∧
    (∀ ξ : ZMod m,
      HasSum (fun k : ℤ => 𝓕 w ((k : ℝ) + (ξ.val : ℝ) / (m : ℝ)))
        (ZMod.dft W ξ)) ∧
    (1 / (m : ℝ)) * ∑ ξ : ZMod m, ‖ZMod.dft W ξ‖ ≤
      (1 / (m : ℝ)) * ∑' j : ℤ, ‖𝓕 w ((j : ℝ) / (m : ℝ))‖ := by
  classical
  let w : ℝ → ℂ := fun t => ψ ((t - t₀) / N)
  let A : ℤ := ⌈t₀ - T * N⌉
  let B : ℤ := ⌊t₀ + T * N⌋
  let K : ℕ := (B + 1 - A).toNat
  let W : ZMod m → ℂ := integerIntervalResidueWeight m A K
    (fun j => w ((A : ℝ) + (j : ℝ)))
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hwsupport : Function.support w ⊆ Set.Icc (t₀ - T * N) (t₀ + T * N) := by
    intro t ht
    have h := hsupport ht
    constructor <;> linarith [(le_div_iff₀ hN).mp h.1, (div_le_iff₀ hN).mp h.2]
  have hwcompact : HasCompactSupport w := by
    have ht : t₀ - T * N ≤ t₀ + T * N := by
      nlinarith [mul_nonneg hT hN.le]
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_uIcc : IsCompact (Set.uIcc (t₀ - T * N) (t₀ + T * N)))
    simpa only [Set.uIcc_of_le ht] using hwsupport
  have hwsmooth : ContDiff ℝ ∞ w := hψ.comp (by fun_prop)
  let f : 𝓢(ℝ, ℂ) := hwcompact.toSchwartzMap hwsmooth
  let e : ℝ ≃L[ℝ] ℝ :=
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (m : ℝ) hm)).symm
  let G : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (𝓕 f)
  have hG (t : ℝ) : G t = 𝓕 w (t / (m : ℝ)) := by
    change 𝓕 w (e t) = _
    simp [e, div_eq_mul_inv]
  have hgrid : Summable (fun j : ℤ => ‖𝓕 w ((j : ℝ) / (m : ℝ))‖) := by
    have hs : Summable (fun j : ℤ => G (j : ℝ)) := by
      apply summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      simpa only [Function.comp_def, Real.norm_eq_abs] using
        (G.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite
    simpa only [hG] using hs.norm
  have hsample (n : ℤ) (hn : n ∉ Finset.Icc A B) : w (n : ℝ) = 0 := by
    by_contra he
    have ht := hwsupport he
    exact hn (Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ht.1, Int.le_floor.mpr ht.2⟩)
  have hdft (ξ : ZMod m) :
      HasSum (fun n : ℤ => w (n : ℝ) * ZMod.stdAddChar (-((n : ZMod m) * ξ)))
        (ZMod.dft W ξ) := by
    have hfinite : ZMod.dft W ξ =
        ∑ n ∈ Finset.Icc A B, w (n : ℝ) * ZMod.stdAddChar (-((n : ZMod m) * ξ)) := by
      rw [(integerIntervalResidueWeight_spec m A K _).2.1 ξ,
        Int.Icc_eq_finset_map, Finset.sum_map]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply,
        addLeftEmbedding_apply, Int.cast_add, Int.cast_natCast]
    rw [hfinite]
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    rw [hsample n hn, zero_mul]
  obtain ⟨haliasnorm, hgrid_sum⟩ := poisson_grid_reindex m (𝓕 w) hgrid
  have halias (ξ : ZMod m) :
      HasSum (fun k : ℤ => 𝓕 w ((k : ℝ) + (ξ.val : ℝ) / (m : ℝ)))
        (ZMod.dft W ξ) := by
    let θ : ℝ := (ξ.val : ℝ) / (m : ℝ)
    let g : ℝ → ℂ := fun t =>
      w t * Complex.exp (((-2 * Real.pi * t * θ : ℝ) : ℂ) * Complex.I)
    have hgcompact : HasCompactSupport g := hwcompact.mul_right
    have hgsmooth : ContDiff ℝ ∞ g := by
      apply hwsmooth.mul
      apply ContDiff.cexp
      exact (Complex.ofRealCLM.contDiff.comp
        (show ContDiff ℝ ∞ (fun t : ℝ => -2 * Real.pi * t * θ) by fun_prop)).mul contDiff_const
    let gs : 𝓢(ℝ, ℂ) := hgcompact.toSchwartzMap hgsmooth
    have hfourier (y : ℝ) : 𝓕 g y = 𝓕 w (y + θ) := by
      rw [Real.fourier_real_eq_integral_exp_smul,
        Real.fourier_real_eq_integral_exp_smul]
      congr 1 with t
      simp only [g, smul_eq_mul]
      calc
        _ = Complex.exp (((-2 * Real.pi * t * y : ℝ) : ℂ) * Complex.I +
            ((-2 * Real.pi * t * θ : ℝ) : ℂ) * Complex.I) * w t := by
          rw [Complex.exp_add]
          ring
        _ = _ := by
          congr 2
          push_cast
          ring
    have hchar (n : ℤ) :
        g (n : ℝ) = w (n : ℝ) * ZMod.stdAddChar (-((n : ZMod m) * ξ)) := by
      have hz : -((n : ZMod m) * ξ) = ((-(n * (ξ.val : ℤ)) : ℤ) : ZMod m) := by
        simp
      simp only [g, hz, ZMod.stdAddChar_coe]
      congr 2
      dsimp only [θ]
      push_cast
      ring
    have hp := SchwartzMap.tsum_eq_tsum_fourier gs 0
    change (∑' n : ℤ, g (0 + (n : ℝ))) =
      ∑' k : ℤ, 𝓕 g (k : ℝ) * fourier k ((0 : ℝ) : UnitAddCircle) at hp
    simp only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one, hfourier] at hp
    exact (haliasnorm ξ).of_norm.hasSum_iff.mpr
      (hp.symm.trans ((hdft ξ).congr_fun hchar).tsum_eq)
  refine ⟨hgrid, halias, ?_⟩
  apply mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    (∑ ξ : ZMod m, ‖ZMod.dft W ξ‖) ≤
        ∑ ξ : ZMod m, ∑' k : ℤ,
          ‖𝓕 w ((k : ℝ) + (ξ.val : ℝ) / (m : ℝ))‖ := by
      apply Finset.sum_le_sum
      intro ξ _
      rw [← (halias ξ).tsum_eq]
      exact norm_tsum_le_tsum_norm (haliasnorm ξ)
    _ = _ := hgrid_sum
end

-- PrimeGaps186.lean 68283 .. 68588
section
open scoped FourierTransform SchwartzMap ContDiff RealInnerProductSpace
theorem compactProfile_fourier_decay_bound_order
    (k : ℕ) (T L N t₀ : ℝ)
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hN : 0 < N)
    (ψ : ℝ → ℂ) (hψ : ContDiff ℝ k ψ)
    (hsupport : Function.support ψ ⊆ Set.Icc (-T) T)
    (hbound : ∀ t : ℝ, ‖ψ t‖ ≤ L ∧ ‖iteratedDeriv k ψ t‖ ≤ L) :
    let w : ℝ → ℂ := fun t => ψ ((t - t₀) / N)
    ∀ y : ℝ,
      ‖𝓕 w y‖ ≤ (2 : ℝ) ^ (k + 1) * T * L * N / (1 + N * |y|) ^ k := by
  intro w y
  have hwC : ContDiff ℝ k w :=
    hψ.comp ((contDiff_id.sub contDiff_const).div_const N)
  have hwderiv : iteratedDeriv k w =
      fun t => (N⁻¹ : ℝ) ^ k • iteratedDeriv k ψ ((t - t₀) / N) := by
    have hh := iteratedDeriv_comp_sub_const k (fun t : ℝ => ψ (N⁻¹ * t)) t₀
    rw [iteratedDeriv_comp_const_smul hψ (N⁻¹ : ℝ)] at hh
    simpa only [w, div_eq_mul_inv, mul_comm] using hh
  have hsuppw : Function.support w ⊆ Set.Icc (t₀ - T * N) (t₀ + T * N) := by
    intro t ht
    have hh := hsupport ht
    constructor <;> linarith [(le_div_iff₀ hN).mp hh.1, (div_le_iff₀ hN).mp hh.2]
  have htsw : tsupport w ⊆ Set.Icc (t₀ - T * N) (t₀ + T * N) :=
    closure_minimal hsuppw isClosed_Icc
  have hwcompact : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsuppw
  have hwi (j : ℕ) (hj : j ≤ k) : Integrable (iteratedDeriv j w) := by
    apply (hwC.continuous_iteratedDeriv j (by exact_mod_cast hj)).integrable_of_hasCompactSupport
    rw [iteratedDeriv_eq_equiv_comp]
    exact (hwcompact.iteratedFDeriv j).comp_left (map_zero _)
  have hsuppD : Function.support (iteratedDeriv k w) ⊆
      Set.Icc (t₀ - T * N) (t₀ + T * N) := by
    rw [iteratedDeriv_eq_equiv_comp]
    exact (Function.support_comp_subset (map_zero _) _).trans
      ((support_iteratedFDeriv_subset (𝕜 := ℝ) (f := w) k).trans htsw)
  have hwbound (t : ℝ) : ‖w t‖ ≤ L := (hbound _).1
  have hwboundD (t : ℝ) : ‖iteratedDeriv k w t‖ ≤ L / N ^ k := by
    rw [hwderiv]
    simp only [norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN)]
    simpa only [mul_comm, inv_pow, div_eq_mul_inv] using
      mul_le_mul (hbound ((t - t₀) / N)).2 (le_refl ((N⁻¹ : ℝ) ^ k))
        (pow_nonneg (inv_nonneg.mpr hN.le) k) hL
  have hab : t₀ - T * N ≤ t₀ + T * N := by
    nlinarith [mul_nonneg hT hN.le]
  have hl1 (f : ℝ → ℂ) (C : ℝ)
      (hs : Function.support f ⊆ Set.Icc (t₀ - T * N) (t₀ + T * N))
      (hC : ∀ t : ℝ, ‖f t‖ ≤ C) :
      (∫ t : ℝ, ‖f t‖) ≤ (2 * T * N) * C := by
    have hz : ∀ t : ℝ, t ∉ Set.Icc (t₀ - T * N) (t₀ + T * N) → ‖f t‖ = 0 := by
      intro t ht
      rw [Function.support_subset_iff'.mp hs t ht, norm_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    calc
      _ ≤ ∫ _t : ℝ in Set.Icc (t₀ - T * N) (t₀ + T * N), C :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          continuous_const.integrableOn_Icc (Filter.Eventually.of_forall hC)
      _ = (2 * T * N) * C := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul]
        ring
  have hmass : (∫ t : ℝ, ‖w t‖) ≤ 2 * T * L * N := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      hl1 w L hsuppw hwbound
  have hmassD : (∫ t : ℝ, ‖iteratedDeriv k w t‖) ≤ (2 * T * L * N) / N ^ k := by
    calc
      _ ≤ (2 * T * N) * (L / N ^ k) :=
        hl1 (iteratedDeriv k w) (L / N ^ k) hsuppD hwboundD
      _ = (2 * T * L * N) / N ^ k := by ring
  let F : ℝ := ‖𝓕 w y‖
  let u : ℝ := N * |y|
  let M : ℝ := 2 * T * L * N
  have hF : 0 ≤ F := norm_nonneg _
  have hu : 0 ≤ u := mul_nonneg hN.le (abs_nonneg _)
  have hnorm (f : ℝ → ℂ) : ‖𝓕 f y‖ ≤ ∫ t : ℝ, ‖f t‖ :=
    VectorFourier.norm_fourierIntegral_le_integral_norm
      Real.fourierChar volume (innerₗ ℝ) f y
  have hlow : F ≤ M := (hnorm w).trans hmass
  have hhigh : (2 * Real.pi * |y|) ^ k * F ≤ M / N ^ k := by
    have hD := congrFun
      (Real.fourier_iteratedDeriv (N := k) hwC
        (fun j hj => hwi j (by exact_mod_cast hj)) (n := k) le_rfl) y
    have hc : ‖2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)‖ =
        2 * Real.pi * |y| := by
      simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    calc
      _ = ‖(2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) ^ k • 𝓕 w y‖ := by
        rw [norm_smul, norm_pow, hc]
      _ = ‖𝓕 (iteratedDeriv k w) y‖ := congrArg norm hD.symm
      _ ≤ ∫ t : ℝ, ‖iteratedDeriv k w t‖ := hnorm _
      _ ≤ _ := hmassD
  have hpi : 1 ≤ (2 * Real.pi) ^ k :=
    one_le_pow₀ (by linarith [Real.one_le_pi_div_two])
  have hweighted : u ^ k * F ≤ M := by
    have hh := mul_le_mul_of_nonneg_left hhigh (pow_nonneg hN.le k)
    have he : N ^ k * (M / N ^ k) = M := by field_simp [hN.ne']
    have he' : N ^ k * ((2 * Real.pi * |y|) ^ k * F) =
        (2 * Real.pi) ^ k * (u ^ k * F) := by
      dsimp only [u]
      simp only [mul_pow]
      ring
    rw [he, he'] at hh
    exact (le_mul_of_one_le_left (mul_nonneg (pow_nonneg hu k) hF) hpi).trans hh
  have hfinal : (1 + u) ^ k * F ≤ (2 : ℝ) ^ k * M := by
    rcases le_total u 1 with hu₁ | h₁u
    · have hp : (1 + u) ^ k ≤ (2 : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith) k
      exact (mul_le_mul_of_nonneg_right hp hF).trans
        (mul_le_mul_of_nonneg_left hlow (pow_nonneg (by norm_num) k))
    · calc
        _ ≤ (2 * u) ^ k * F := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by linarith) k) hF
        _ = (2 : ℝ) ^ k * (u ^ k * F) := by rw [mul_pow]; ring
        _ ≤ (2 : ℝ) ^ k * M :=
          mul_le_mul_of_nonneg_left hweighted (pow_nonneg (by norm_num) k)
  change F ≤ (2 : ℝ) ^ (k + 1) * T * L * N / (1 + u) ^ k
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < (1 + u) ^ k)).2
  calc
    _ = (1 + u) ^ k * F := mul_comm _ _
    _ ≤ (2 : ℝ) ^ k * M := hfinal
    _ = _ := by dsimp only [M]; rw [pow_succ]; ring

open Classical in
theorem compactProfile_centered_fourier_truncation
    (k m : ℕ) [NeZero m] (T L N t₀ H : ℝ)
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hN : 0 < N) (hH : 0 ≤ H)
    (ψ : ℝ → ℂ) (hψ : ContDiff ℝ ∞ ψ)
    (hsupport : Function.support ψ ⊆ Set.Icc (-T) T)
    (hbound : ∀ t : ℝ, ‖ψ t‖ ≤ L ∧ ‖iteratedDeriv (k + 2) ψ t‖ ≤ L) :
    let w : ℝ → ℂ := fun t => ψ ((t - t₀) / N)
    let A : ℤ := ⌈t₀ - T * N⌉
    let K : ℕ := (⌊t₀ + T * N⌋ + 1 - A).toNat
    let W : ZMod m → ℂ := integerIntervalResidueWeight m A K
      (fun j => w ((A : ℝ) + (j : ℝ)))
    let S : Finset (ZMod m) := Finset.univ.filter
      (fun ξ => ξ ≠ 0 ∧ |(ξ.valMinAbs : ℝ)| ≤ H)
    let C : ℝ := (2 : ℝ) ^ (k + 4) * T * L / (1 + (N / (m : ℝ)) * H) ^ k
    ((1 / (m : ℝ)) *
        ∑ ξ ∈ (Finset.univ : Finset (ZMod m)).filter
          (fun ξ => H < |(ξ.valMinAbs : ℝ)|), ‖ZMod.dft W ξ‖ ≤
      (1 / (m : ℝ)) * ∑' j : ℤ,
        if H < |(j : ℝ)| then ‖𝓕 w ((j : ℝ) / (m : ℝ))‖ else 0) ∧
    ((1 / (m : ℝ)) * ∑' j : ℤ,
        (if H < |(j : ℝ)| then ‖𝓕 w ((j : ℝ) / (m : ℝ))‖ else 0) ≤ C) ∧
    (∀ F : ZMod m → ℂ,
      ‖(∑ z : ZMod m, W z * F z) -
          (m : ℂ)⁻¹ * ((∑ z : ZMod m, W z) * (∑ z : ZMod m, F z) +
            ∑ ξ ∈ S, ZMod.dft W ξ * ZMod.dft F (-ξ))‖ ≤
        C * ∑ z : ZMod m, ‖F z‖) := by
  intro w A K W S C
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  let a : ℝ := N / (m : ℝ)
  have ha : 0 < a := div_pos hN hm
  let D : Finset (ZMod m) := Finset.univ.filter
    (fun ξ => H < |(ξ.valMinAbs : ℝ)|)
  obtain ⟨hgrid, halias, _⟩ :=
    compactProfile_poisson_completion m T N t₀ hT hN ψ hψ hsupport
  change Summable (fun j : ℤ => ‖𝓕 w ((j : ℝ) / (m : ℝ))‖) at hgrid
  change ∀ ξ : ZMod m,
    HasSum (fun j : ℤ => 𝓕 w ((j : ℝ) + (ξ.val : ℝ) / (m : ℝ)))
      (ZMod.dft W ξ) at halias
  let G : ℝ → ℂ := fun y => if H < |(m : ℝ) * y| then 𝓕 w y else 0
  have hGgrid (j : ℤ) :
      ‖G ((j : ℝ) / (m : ℝ))‖ =
        if H < |(j : ℝ)| then ‖𝓕 w ((j : ℝ) / (m : ℝ))‖ else 0 := by
    dsimp only [G]
    rw [mul_div_cancel₀ _ hm.ne']
    split_ifs <;> simp
  have hGs : Summable (fun j : ℤ => ‖G ((j : ℝ) / (m : ℝ))‖) :=
    (hgrid.indicator {j : ℤ | H < |(j : ℝ)|}).congr fun j => (hGgrid j).symm
  obtain ⟨hrows, hreindex⟩ := poisson_grid_reindex m G hGs
  have hminimal (ξ : ZMod m) (j : ℤ) (hj : (j : ZMod m) = ξ) :
      |(ξ.valMinAbs : ℝ)| ≤ |(j : ℝ)| := by
    have h := ZMod.natAbs_min_of_le_div_two m ξ.valMinAbs j
      ((ZMod.coe_valMinAbs ξ).trans hj.symm) (ZMod.natAbs_valMinAbs_le ξ)
    have hr : (ξ.valMinAbs.natAbs : ℝ) ≤ (j.natAbs : ℝ) := by exact_mod_cast h
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hr
  have hrow (ξ : ZMod m) (hξ : H < |(ξ.valMinAbs : ℝ)|) :
      ‖ZMod.dft W ξ‖ ≤
        ∑' j : ℤ, ‖G ((j : ℝ) + (ξ.val : ℝ) / (m : ℝ))‖ := by
    apply (halias ξ).norm_le_of_bounded (hrows ξ).hasSum
    intro j
    let b : ℤ := (m : ℤ) * j + (ξ.val : ℤ)
    have hb : (b : ZMod m) = ξ := by simp [b]
    have he : (m : ℝ) * ((j : ℝ) + (ξ.val : ℝ) / (m : ℝ)) = (b : ℝ) := by
      rw [mul_add, mul_div_cancel₀ _ hm.ne']
      simp only [b, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    have hh : H < |(m : ℝ) * ((j : ℝ) + (ξ.val : ℝ) / (m : ℝ))| := by
      rw [he]
      exact hξ.trans_le (hminimal ξ b hb)
    simp only [G, ite_eq_left hh, le_refl]
  have hcompare :
      (1 / (m : ℝ)) * ∑ ξ ∈ D, ‖ZMod.dft W ξ‖ ≤
        (1 / (m : ℝ)) * ∑' j : ℤ,
          if H < |(j : ℝ)| then ‖𝓕 w ((j : ℝ) / (m : ℝ))‖ else 0 := by
    apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr hm.le)
    calc
      _ ≤ ∑ ξ ∈ D, ∑' j : ℤ,
          ‖G ((j : ℝ) + (ξ.val : ℝ) / (m : ℝ))‖ :=
        Finset.sum_le_sum fun ξ hξ => hrow ξ (Finset.mem_filter.mp hξ).2
      _ ≤ ∑ ξ : ZMod m, ∑' j : ℤ,
          ‖G ((j : ℝ) + (ξ.val : ℝ) / (m : ℝ))‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
          (fun _ _ _ => tsum_nonneg fun _ => norm_nonneg _)
      _ = _ := hreindex.trans (tsum_congr hGgrid)
  let q : ℤ → ℝ := fun j =>
    if (0 : ℝ) < |(j : ℝ)| then (1 + a * |(j : ℝ)|)⁻¹ ^ 2 else 0
  have hquad := reciprocalSquare_integer_lattice_bounds a ha
  have hqs : Summable q := hquad.1.indicator {j : ℤ | (0 : ℝ) < |(j : ℝ)|}
  have hq : (∑' j : ℤ, q j) ≤ 2 / a := by
    simpa only [q, Nat.cast_zero, mul_zero, add_zero, mul_one] using hquad.2.2 0
  let c : ℝ := (2 : ℝ) ^ (k + 3) * T * L * N / (1 + a * H) ^ k
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have htailPoint (j : ℤ) :
      (if H < |(j : ℝ)| then ‖𝓕 w ((j : ℝ) / (m : ℝ))‖ else 0) ≤ c * q j := by
    by_cases hj : H < |(j : ℝ)|
    · have hj0 : (0 : ℝ) < |(j : ℝ)| := hH.trans_lt hj
      simp only [ite_eq_left hj, q, ite_eq_left hj0]
      have hy : N * |(j : ℝ) / (m : ℝ)| = a * |(j : ℝ)| := by
        rw [abs_div, abs_of_pos hm]
        dsimp only [a]
        ring
      have hd : ‖𝓕 w ((j : ℝ) / (m : ℝ))‖ ≤
          (2 : ℝ) ^ (k + 3) * T * L * N / (1 + a * |(j : ℝ)|) ^ (k + 2) := by
        simpa only [Nat.add_assoc, hy] using
          compactProfile_fourier_decay_bound_order (k + 2) T L N t₀ hT hL hN ψ
            (hψ.of_le (by simp)) hsupport hbound ((j : ℝ) / (m : ℝ))
      have hb : 0 < 1 + a * |(j : ℝ)| := by positivity
      have hbH : 0 < 1 + a * H := by positivity
      have hpow : (1 + a * H) ^ k ≤ (1 + a * |(j : ℝ)|) ^ k := by
        gcongr
      calc
        _ ≤ (2 : ℝ) ^ (k + 3) * T * L * N /
            (1 + a * |(j : ℝ)|) ^ (k + 2) := hd
        _ ≤ (2 : ℝ) ^ (k + 3) * T * L * N /
            ((1 + a * H) ^ k * (1 + a * |(j : ℝ)|) ^ 2) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          rw [pow_add]
          exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
        _ = c * (1 + a * |(j : ℝ)|)⁻¹ ^ 2 := by
          dsimp only [c]
          field_simp [hb.ne', hbH.ne']
    · rw [ite_eq_right hj]
      exact mul_nonneg hc (by dsimp only [q]; split_ifs <;> positivity)
  have htail :
      (1 / (m : ℝ)) * ∑' j : ℤ,
          (if H < |(j : ℝ)| then ‖𝓕 w ((j : ℝ) / (m : ℝ))‖ else 0) ≤ C := by
    have hs := hGs.congr hGgrid
    calc
      _ ≤ (1 / (m : ℝ)) * ∑' j : ℤ, c * q j :=
        mul_le_mul_of_nonneg_left (hs.tsum_le_tsum htailPoint (hqs.mul_left c))
          (one_div_nonneg.mpr hm.le)
      _ = (1 / (m : ℝ)) * (c * ∑' j : ℤ, q j) := by rw [tsum_mul_left]
      _ ≤ (1 / (m : ℝ)) * (c * (2 / a)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hc)
          (one_div_nonneg.mpr hm.le)
      _ = C := by
        dsimp only [c, C, a]
        rw [show k + 4 = (k + 3) + 1 by omega, pow_succ]
        field_simp [hm.ne', hN.ne']
        ring
  refine ⟨hcompare, htail, ?_⟩
  intro F
  have hS : ((Finset.univ : Finset (ZMod m)).erase 0).filter
      (fun ξ => |(ξ.valMinAbs : ℝ)| ≤ H) = S := by
    ext ξ
    simp [S, Finset.mem_erase]
  have hD : ((Finset.univ : Finset (ZMod m)).erase 0).filter
      (fun ξ => H < |(ξ.valMinAbs : ℝ)|) = D := by
    rw [Finset.filter_erase]
    exact Finset.erase_eq_of_notMem (by simp [not_lt.mpr hH])
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset (ZMod m)).erase 0)
    (fun ξ => |(ξ.valMinAbs : ℝ)| ≤ H)
    (fun ξ => ZMod.dft W ξ * ZMod.dft F (-ξ))
  simp only [not_le, hS, hD] at hsplit
  have hdecomp :
      (∑ ξ : ZMod m, ZMod.dft W ξ * ZMod.dft F (-ξ)) =
        (∑ z : ZMod m, W z) * (∑ z : ZMod m, F z) +
          (∑ ξ ∈ S, ZMod.dft W ξ * ZMod.dft F (-ξ)) +
          ∑ ξ ∈ D, ZMod.dft W ξ * ZMod.dft F (-ξ) := by
    rw [← Finset.sum_erase_add (Finset.univ : Finset (ZMod m)) _ (Finset.mem_univ 0),
      ← hsplit, neg_zero, ZMod.dft_apply_zero, ZMod.dft_apply_zero]
    ring
  have herr :
      (∑ z : ZMod m, W z * F z) -
          (m : ℂ)⁻¹ * ((∑ z : ZMod m, W z) * (∑ z : ZMod m, F z) +
            ∑ ξ ∈ S, ZMod.dft W ξ * ZMod.dft F (-ξ)) =
        (m : ℂ)⁻¹ * ∑ ξ ∈ D, ZMod.dft W ξ * ZMod.dft F (-ξ) := by
    rw [full_weighted_sum_dft, hdecomp]
    ring
  have hF (ξ : ZMod m) : ‖ZMod.dft F ξ‖ ≤ ∑ z : ZMod m, ‖F z‖ := by
    rw [ZMod.dft_apply]
    exact norm_sum_le_of_le _ fun _ _ => by simp
  have hnorm : ‖∑ ξ ∈ D, ZMod.dft W ξ * ZMod.dft F (-ξ)‖ ≤
      (∑ ξ ∈ D, ‖ZMod.dft W ξ‖) * ∑ z : ZMod m, ‖F z‖ := by
    rw [Finset.sum_mul]
    exact norm_sum_le_of_le D fun ξ _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hF (-ξ)) (norm_nonneg _)
  rw [herr, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (m : ℝ)⁻¹ * ((∑ ξ ∈ D, ‖ZMod.dft W ξ‖) * ∑ z : ZMod m, ‖F z‖) :=
      mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hm.le)
    _ = ((1 / (m : ℝ)) * ∑ ξ ∈ D, ‖ZMod.dft W ξ‖) *
        ∑ z : ZMod m, ‖F z‖ := by rw [one_div]; ring
    _ ≤ C * ∑ z : ZMod m, ‖F z‖ :=
      mul_le_mul_of_nonneg_right (hcompare.trans htail)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)
end

-- PrimeGaps186.lean 68739 .. 68795
theorem compactProfile_natural_sample_mass_le
    (sm : Finset ℕ) (T L M t₀ : ℝ)
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hM : 0 < M)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (hsupport : Function.support ψ ⊆ Set.Icc (-T) T)
    (hbound : ∀ t : ℝ,
      |ψ t| ≤ L ∧ |deriv ψ t| ≤ L ∧ |deriv (deriv ψ) t| ≤ L) :
    (∑ n ∈ sm, |ψ (((n : ℝ) - t₀) / M)|) ≤ (2 * T * M + 1) * L ∧
    |∑ n ∈ sm, ψ (((n : ℝ) - t₀) / M)| ≤ (2 * T * M + 1) * L ∧
    (1 ≤ M → |∑ n ∈ sm, ψ (((n : ℝ) - t₀) / M)| ≤ (2 * T + 1) * L * M) := by
  classical
  let Ψ : ℝ → ℂ := fun t => (ψ t : ℂ)
  have hΨ : ContDiff ℝ 2 Ψ := Complex.ofRealCLM.contDiff.comp hψ
  have hΨsupport : Function.support Ψ ⊆ Set.Icc (-T) T :=
    (Function.support_comp_subset Complex.ofReal_zero ψ).trans hsupport
  have hderiv : deriv Ψ = fun t => ((deriv ψ t : ℝ) : ℂ) := by
    funext t
    exact ((hψ.differentiable (by norm_num) t).hasDerivAt.ofReal_comp).deriv
  have hderiv₂ : deriv (deriv Ψ) = fun t => ((deriv (deriv ψ) t : ℝ) : ℂ) := by
    rw [hderiv]
    funext t
    exact ((hψ.differentiable_deriv_two t).hasDerivAt.ofReal_comp).deriv
  have hΨbound : ∀ t : ℝ,
      ‖Ψ t‖ ≤ L ∧ ‖deriv Ψ t‖ ≤ L ∧ ‖deriv (deriv Ψ) t‖ ≤ L := by
    intro t
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Ψ, Complex.norm_real, Real.norm_eq_abs] using (hbound t).1
    · rw [hderiv]
      simpa only [Complex.norm_real, Real.norm_eq_abs] using (hbound t).2.1
    · rw [hderiv₂]
      simpa only [Complex.norm_real, Real.norm_eq_abs] using (hbound t).2.2
  let I : Finset ℤ := Finset.Icc ⌈t₀ - T * M⌉ ⌊t₀ + T * M⌋
  let a : ℤ → ℂ := fun n => Ψ (((n : ℝ) - t₀) / M)
  obtain ⟨hzero, hfull, _⟩ := compactProfile_second_difference_bounds
    T L M t₀ hT hL hM Ψ hΨ hΨsupport hΨbound
  have hsubset : (sm.filter (fun n : ℕ => ‖a (n : ℤ)‖ ≠ 0)).image
      (fun n : ℕ => (n : ℤ)) ⊆ I := by
    intro z hz
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
    by_contra h
    exact (Finset.mem_filter.mp hn).2 (norm_eq_zero.mpr (hzero _ h))
  have hmass : (∑ n ∈ sm, |ψ (((n : ℝ) - t₀) / M)|) ≤
      (2 * T * M + 1) * L := by
    have hcomparison :
        (∑ n ∈ sm.filter (fun n : ℕ => ‖a (n : ℤ)‖ ≠ 0), ‖a (n : ℤ)‖) ≤
          ∑ n ∈ I, ‖a n‖ :=
      Finset.sum_le_sum_of_injOn (fun n : ℕ => (n : ℤ))
        (fun _ _ _ _ h => Int.natCast_inj.mp h) hsubset
        (fun _ _ => le_rfl) (fun _ _ _ => norm_nonneg _)
    rw [Finset.sum_filter_ne_zero] at hcomparison
    simpa only [a, Ψ, Int.cast_natCast, Complex.norm_real, Real.norm_eq_abs]
      using hcomparison.trans hfull
  have hsigned : |∑ n ∈ sm, ψ (((n : ℝ) - t₀) / M)| ≤
      (2 * T * M + 1) * L :=
    (Finset.abs_sum_le_sum_abs (fun n : ℕ => ψ (((n : ℝ) - t₀) / M)) sm).trans hmass
  refine ⟨hmass, hsigned, fun hM₁ => hsigned.trans ?_⟩
  nlinarith [mul_nonneg hL (sub_nonneg.mpr hM₁)]

-- PrimeGaps186.lean 69605 .. 69684
theorem denseDivisibility_succ_iff {r N : ℕ} {Y : Set.Ici (1 : ℝ)} :
    Nonempty (DenseDivisibilityWitness Y (r + 1) N) ↔
      0 < N ∧ ∀ j k : ℕ, j + k = r →
        ∀ X : ℝ, 1 ≤ X → X ≤ (Y : ℝ) * (N : ℝ) →
          ∃ u v : ℕ, N = u * v ∧ Nonempty (DenseDivisibilityWitness Y j u) ∧
            Nonempty (DenseDivisibilityWitness Y k v) ∧
            X / (Y : ℝ) ≤ (v : ℝ) ∧ (v : ℝ) ≤ X := by
  constructor
  · rintro ⟨h⟩
    cases h with
    | succ positive factor =>
      refine ⟨positive, ?_⟩
      intro j k hjk X hX hXY
      cases factor j k hjk X hX hXY with
      | intro u v product left right lower upper =>
        exact ⟨u, v, product, ⟨left⟩, ⟨right⟩, lower, upper⟩
  · rintro ⟨positive, factor⟩
    refine ⟨.succ positive fun j k hjk X hX hXY => Classical.choice ?_⟩
    obtain ⟨u, v, product, left, right, lower, upper⟩ := factor j k hjk X hX hXY
    exact ⟨.intro u v product (Classical.choice left) (Classical.choice right) lower upper⟩

theorem denseDivisibility_pos {r N : ℕ} {Y : Set.Ici (1 : ℝ)}
    (h : Nonempty (DenseDivisibilityWitness Y r N)) : 0 < N := by
  rcases h with ⟨h⟩
  cases h with
  | zero positive => exact positive
  | succ positive _ => exact positive

theorem denseDivisibility_one (r : ℕ) (Y : Set.Ici (1 : ℝ)) :
    Nonempty (DenseDivisibilityWitness Y r 1) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero => exact ⟨.zero Nat.zero_lt_one⟩
    | succ r =>
      apply denseDivisibility_succ_iff.mpr
      refine ⟨Nat.zero_lt_one, ?_⟩
      intro j k hjk X hX hXY
      refine ⟨1, 1, by simp, ih j (by omega), ih k (by omega), ?_, ?_⟩
      · apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one Y.property)).2
        simpa using hXY
      · simpa using hX

theorem denseDivisibility_pred {r N : ℕ} {Y : Set.Ici (1 : ℝ)}
    (h : Nonempty (DenseDivisibilityWitness Y (r + 1) N)) :
    Nonempty (DenseDivisibilityWitness Y r N) := by
  have hYpos : 0 < (Y : ℝ) := lt_of_lt_of_le zero_lt_one Y.property
  have hNone : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (denseDivisibility_pos h)
  have hYN : 1 ≤ (Y : ℝ) * (N : ℝ) :=
    one_le_mul_of_one_le_of_one_le Y.property hNone
  obtain ⟨u, v, huv, _, hv, hlo, _⟩ :=
    (denseDivisibility_succ_iff.mp h).2 0 r (by simp) _ hYN le_rfl
  have hNv : (N : ℝ) ≤ v := by simpa [hYpos.ne'] using hlo
  have hvN : v ≤ N := Nat.le_of_dvd (denseDivisibility_pos h)
    ⟨u, by simpa [Nat.mul_comm] using huv⟩
  have hvEq : v = N := Nat.le_antisymm hvN (Nat.cast_le.mp hNv)
  simpa [hvEq] using hv

theorem denseDivisibility_mono_order {r s N : ℕ} {Y : Set.Ici (1 : ℝ)}
    (h : Nonempty (DenseDivisibilityWitness Y r N)) (hsr : s ≤ r) :
    Nonempty (DenseDivisibilityWitness Y s N) :=
  Nat.decreasingInduction (fun _ _ => denseDivisibility_pred) h hsr

theorem denseDivisibility_succ_of_small_targets {r N : ℕ} {Y : Set.Ici (1 : ℝ)}
    (hN : 0 < N)
    (hlower : ∀ s ≤ r, Nonempty (DenseDivisibilityWitness Y s N))
    (htarget : ∀ j k : ℕ, j + k = r →
      ∀ X : ℝ, 1 ≤ X → X ≤ (N : ℝ) →
        ∃ u v : ℕ, N = u * v ∧ Nonempty (DenseDivisibilityWitness Y j u) ∧
          Nonempty (DenseDivisibilityWitness Y k v) ∧ X / (Y : ℝ) ≤ (v : ℝ) ∧ (v : ℝ) ≤ X) :
    Nonempty (DenseDivisibilityWitness Y (r + 1) N) := by
  apply denseDivisibility_succ_iff.mpr
  refine ⟨hN, ?_⟩
  intro j k hjk X hX hXY
  by_cases hXN : X ≤ (N : ℝ)
  · exact htarget j k hjk X hX hXN
  · refine ⟨1, N, by simp, denseDivisibility_one j Y, hlower k (by omega),
      ?_, le_of_not_ge hXN⟩
    exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one Y.property)).2
      (by simpa [mul_comm] using hXY)

-- PrimeGaps186.lean 69940 .. 69998
theorem single_dense_iff {Y : Set.Ici (1 : ℝ)} {n : ℕ} :
    Nonempty (DenseDivisibilityWitness Y 1 n) ↔
      0 < n ∧ ∀ X : ℝ, 1 ≤ X → X ≤ (n : ℝ) →
        ∃ d : ℕ, d ∣ n ∧ X / (Y : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ X := by
  have hY : 0 < (Y : ℝ) := lt_of_lt_of_le zero_lt_one Y.property
  constructor
  · intro h
    refine ⟨denseDivisibility_pos h, ?_⟩
    intro X hX hXn
    have hXY : X ≤ (Y : ℝ) * n :=
      hXn.trans (le_mul_of_one_le_left (Nat.cast_nonneg n) Y.property)
    obtain ⟨u, d, hprod, _, _, hlow, hupp⟩ :=
      (denseDivisibility_succ_iff.mp h).2 0 0 rfl X hX hXY
    exact ⟨d, ⟨u, by simpa [mul_comm] using hprod⟩, hlow, hupp⟩
  · rintro ⟨hn, h⟩
    apply denseDivisibility_succ_iff.mpr
    refine ⟨hn, ?_⟩
    intro j k hjk X hX hXY
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hjk
    have hex : ∃ d : ℕ, d ∣ n ∧ X / (Y : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ X := by
      by_cases hXn : X ≤ (n : ℝ)
      · exact h X hX hXn
      · refine ⟨n, dvd_rfl, ?_, le_of_not_ge hXn⟩
        exact (div_le_iff₀ hY).2 (by simpa [mul_comm] using hXY)
    obtain ⟨d, hd, hlow, hupp⟩ := hex
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
    refine ⟨n / d, d, (Nat.div_mul_cancel hd).symm,
      ⟨.zero (Nat.div_pos (Nat.le_of_dvd hn hd) hdpos)⟩, ⟨.zero hdpos⟩, hlow, hupp⟩

theorem single_dense_div {Y Z : Set.Ici (1 : ℝ)} {n c : ℕ}
    (h : Nonempty (DenseDivisibilityWitness Y 1 n)) (hc : 0 < c) (hcn : c ∣ n)
    (hscale : (c : ℝ) * (Y : ℝ) ≤ (Z : ℝ)) :
    Nonempty (DenseDivisibilityWitness Z 1 (n / c)) := by
  obtain ⟨hn, hdense⟩ := single_dense_iff.mp h
  refine single_dense_iff.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn hcn) hc, ?_⟩
  intro X hX hXn
  have hXold : X ≤ (n : ℝ) :=
    hXn.trans (by exact_mod_cast Nat.div_le_self n c)
  obtain ⟨d, hd, hlow, hupp⟩ := hdense X hX hXold
  have hdvd : d / d.gcd c ∣ n / c := by
    apply (Nat.dvd_div_iff_mul_dvd hcn).2
    rw [← Nat.mul_div_assoc c (Nat.gcd_dvd_left d c), Nat.mul_comm c d,
      ← Nat.lcm_eq_mul_div]
    exact Nat.lcm_dvd hd hcn
  have hquot : (d : ℝ) ≤ (d / d.gcd c : ℕ) * (c : ℝ) := by
    exact_mod_cast calc
      d = (d / d.gcd c) * d.gcd c := (Nat.div_mul_cancel (Nat.gcd_dvd_left d c)).symm
      _ ≤ (d / d.gcd c) * c := Nat.mul_le_mul_left _ (Nat.gcd_le_right d hc)
  have hY : 0 < (Y : ℝ) := lt_of_lt_of_le zero_lt_one Y.property
  have hZ : 0 < (Z : ℝ) := lt_of_lt_of_le zero_lt_one Z.property
  refine ⟨d / d.gcd c, hdvd, (div_le_iff₀ hZ).2 ?_, ?_⟩
  · calc
      X ≤ (d : ℝ) * (Y : ℝ) := (div_le_iff₀ hY).1 hlow
      _ ≤ ((d / d.gcd c : ℕ) : ℝ) * c * (Y : ℝ) :=
        mul_le_mul_of_nonneg_right hquot hY.le
      _ = ((d / d.gcd c : ℕ) : ℝ) * ((c : ℝ) * (Y : ℝ)) := by ring
      _ ≤ ((d / d.gcd c : ℕ) : ℝ) * (Z : ℝ) :=
        mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg _)
  · exact le_trans (by exact_mod_cast Nat.div_le_self d (d.gcd c)) hupp

-- PrimeGaps186.lean 70773 .. 71189
section
open Polynomial
theorem quotient_single_dense (q d : ℕ) (hq : 0 < q) (hd : d ∣ q)
    (y : ℝ) (hy : 1 ≤ y)
    (h : ∀ X : ℝ, 1 ≤ X → X ≤ y * (q : ℝ) →
      ∃ v : ℕ, v ∣ q ∧ X / y ≤ (v : ℝ) ∧ (v : ℝ) ≤ X) :
    ∀ Z : ℝ, 1 ≤ Z → Z ≤ (y * (d : ℝ)) * (q / d : ℕ) →
      ∃ w : ℕ, w ∣ q / d ∧ Z / (y * (d : ℝ)) ≤ (w : ℝ) ∧ (w : ℝ) ≤ Z := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hq
  have hD : (0 : ℝ) < d := by exact_mod_cast hd0
  have hY : 0 < y := lt_of_lt_of_le zero_lt_one hy
  intro Z hZ hZ'
  have hyq : (y * (d : ℝ)) * (q / d : ℕ) = y * (q : ℝ) := by
    rw [mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hd]
  obtain ⟨v, hv, hlo, hhi⟩ := h Z hZ (hyq ▸ hZ')
  let w : ℕ := v / Nat.gcd v d
  have hwdvd : w ∣ q / d := by
    apply (Nat.dvd_div_iff_mul_dvd hd).2
    have heq : d * w = Nat.lcm d v := by
      dsimp only [w]
      rw [Nat.lcm_eq_mul_div, Nat.gcd_comm d v, Nat.mul_div_assoc _ (Nat.gcd_dvd_left v d)]
    rw [heq]
    exact Nat.lcm_dvd hd hv
  have hle : (w : ℝ) ≤ v := by exact_mod_cast Nat.div_le_self v (Nat.gcd v d)
  have hmul : (v : ℝ) ≤ (w : ℝ) * d := by
    have heq : w * Nat.gcd v d = v := Nat.div_mul_cancel (Nat.gcd_dvd_left v d)
    have hg : (Nat.gcd v d : ℝ) ≤ d := by exact_mod_cast Nat.gcd_le_right v hd0
    calc
      (v : ℝ) = (w : ℝ) * Nat.gcd v d := by exact_mod_cast heq.symm
      _ ≤ (w : ℝ) * d := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)
  refine ⟨w, hwdvd, ?_, hle.trans hhi⟩
  apply (div_le_iff₀ (mul_pos hY hD)).2
  have hh : Z ≤ y * (w : ℝ) * (d : ℝ) := by
    calc
      Z ≤ (v : ℝ) * y := (div_le_iff₀ hY).1 hlo
      _ ≤ (w : ℝ) * (d : ℝ) * y := mul_le_mul_of_nonneg_right hmul hY.le
      _ = y * (w : ℝ) * (d : ℝ) := by ring
  nlinarith only [hh]

theorem exists_coprime_factorization_of_dense_divisors (q d : ℕ) (hq : Squarefree q) (hd : d ∣ q)
    (y : ℝ) (hy : 1 ≤ y)
    (hdense : ∀ X : ℝ, 1 ≤ X → X ≤ y * (q : ℝ) →
      ∃ v : ℕ, v ∣ q ∧ X / y ≤ (v : ℝ) ∧ (v : ℝ) ≤ X) :
    ∃ r s : ℕ, Nat.Coprime r s ∧ r * s = q / d ∧
      Real.sqrt (r : ℝ) ≤ ((q : ℝ) * y) ^ (1 / 6 : ℝ) ∧
      Real.sqrt (Real.sqrt (s : ℝ)) ≤ ((q : ℝ) * y) ^ (1 / 6 : ℝ) := by
  have hqpos : 0 < q := Nat.pos_of_ne_zero hq.ne_zero
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hqpos
  let t := q / d
  let Y := y * (d : ℝ)
  let P := (q : ℝ) * y
  let Z := P ^ (1 / 3 : ℝ)
  have hYP : Y * (t : ℝ) = P := by
    dsimp only [Y, t, P]
    rw [mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hd, mul_comm]
  have hpone : 1 ≤ P := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hqpos) hy
  have hppos : 0 < P := lt_of_lt_of_le zero_lt_one hpone
  have hZlo : 1 ≤ Z := Real.one_le_rpow hpone (by norm_num)
  have hZhi : Z ≤ Y * (t : ℝ) := hYP ▸ Real.rpow_le_self_of_one_le hpone (by norm_num)
  obtain ⟨r, hr, hrlo, hrhi⟩ := quotient_single_dense q d hqpos hd y hy hdense Z hZlo hZhi
  let s : ℕ := t / r
  have hrs : r * s = t := Nat.mul_div_cancel' hr
  have htS : Squarefree t := hq.squarefree_of_dvd (Nat.div_dvd_of_dvd hd)
  have hcop : Nat.Coprime r s := Nat.coprime_of_squarefree_mul (by rwa [hrs])
  have hYpos : 0 < Y := mul_pos (lt_of_lt_of_le zero_lt_one hy) (by exact_mod_cast hdpos)
  have hZle : Z ≤ Y * (r : ℝ) := by
    simpa only [mul_comm] using ((div_le_iff₀ hYpos).1 hrlo)
  have hPlaw : Z * P ^ (2 / 3 : ℝ) = P := by
    rw [← Real.rpow_add hppos]
    norm_num [Z]
  have hsmul : Z * (s : ℝ) ≤ P := by
    calc
      _ ≤ Y * (r : ℝ) * (s : ℝ) := mul_le_mul_of_nonneg_right hZle (Nat.cast_nonneg _)
      _ = P := by rw [mul_assoc, ← Nat.cast_mul, hrs, hYP]
  have hsle : (s : ℝ) ≤ P ^ (2 / 3 : ℝ) := by
    apply le_of_mul_le_mul_left (b := (s : ℝ)) (c := P ^ (2 / 3 : ℝ)) ?_
      (lt_of_lt_of_le zero_lt_one hZlo)
    rwa [hPlaw]
  refine ⟨r, s, hcop, hrs, ?_, ?_⟩
  · calc
      Real.sqrt (r : ℝ) ≤ Real.sqrt Z := Real.sqrt_le_sqrt hrhi
      _ = P ^ (1 / 6 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hppos.le]; norm_num
  · calc
      Real.sqrt (Real.sqrt (s : ℝ)) ≤ Real.sqrt (Real.sqrt (P ^ (2 / 3 : ℝ))) :=
        Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hsle)
      _ = P ^ (1 / 6 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hppos.le,
          ← Real.rpow_mul hppos.le]
        norm_num

open Classical in
theorem smoothed_progression_bounds
    (m : Fin 2 → ℕ) (hm : ∀ i, Squarefree (m i))
    (d : ℕ) (hd : d ∣ Nat.lcm (m 0) (m 1)) (c ℓ : Fin 2 → ℤ)
    (β : ℤ) (K : ℕ) (w : ℕ → ℂ) (L : ℝ) (hL0 : 0 ≤ L)
    (U : ℝ) (hu : 3 ≤ U) (X : ℝ) (hX : 1 ≤ X) (P : ℝ) (hp : 0 ≤ P)
    (habs : L * ((12 : ℝ) ^ (Nat.lcm (m 0) (m 1)).primeFactors.card *
      (((Nat.lcm (m 0) (m 1)).divisors.card) : ℝ) * (1 + Real.log (Nat.lcm (m 0) (m 1)))) ≤ P)
    (y : ℝ) (hy : 1 ≤ y)
    (hdense : ∀ Z : ℝ, 1 ≤ Z → Z ≤ y * (Nat.lcm (m 0) (m 1) : ℝ) →
      ∃ v : ℕ, v ∣ Nat.lcm (m 0) (m 1) ∧ Z / y ≤ (v : ℝ) ∧ (v : ℝ) ≤ Z)
    (hv : (if K = 0 then 0 else ‖w (K - 1)‖ + ∑ j ∈ Finset.range (K - 1),
      ‖w (j + 1) - w j‖) ≤ U * L)
    (hw : ‖∑ j ∈ Finset.range K, w j‖ ≤ U * L * X)
    (hkroot : Real.sqrt (K : ℝ) ≤ U * Real.sqrt X) :
    let q : ℕ := Nat.lcm (m 0) (m 1)
    let F : ℤ → ℂ := fun t => ∏ i : Fin 2,
      letI : NeZero (m i) := ⟨(hm i).ne_zero⟩
      reciprocalUnitPhase (m i) (c i : ZMod (m i)) ((t + ℓ i : ℤ) : ZMod (m i))
    let δ : Fin 2 → ℕ := fun i => m i / Nat.gcd (m 0) (m 1)
    let δ' : Fin 2 → ℕ := fun i => δ i / Nat.gcd d (δ i)
    let B : ℝ := ∏ i : Fin 2, (Nat.gcd (c i).natAbs (δ' i) : ℝ) / (δ' i : ℝ)
    let sum : ℂ := ∑ j ∈ Finset.range K, w j * F (β + (d : ℤ) * (j : ℤ))
    (‖sum‖ ≤ (14 * U ^ 2 * P) * (Real.sqrt X * ((q : ℝ) * y) ^ (1 / 6 : ℝ) + X * B)) ∧
    (‖sum‖ ≤ (14 * U ^ 2 * P) * (Real.sqrt ((q / d : ℕ) : ℝ) + X * B)) := by
  let q := Nat.lcm (m 0) (m 1)
  let δ : Fin 2 → ℕ := fun i => m i / Nat.gcd (m 0) (m 1)
  let δ' : Fin 2 → ℕ := fun i => δ i / Nat.gcd d (δ i)
  let B : ℝ := ∏ i : Fin 2, (Nat.gcd (c i).natAbs (δ' i) : ℝ) / (δ' i : ℝ)
  let V : ℝ := if K = 0 then 0 else
    ‖w (K - 1)‖ + ∑ j ∈ Finset.range (K - 1), ‖w (j + 1) - w j‖
  let H := 1 + Real.log (q : ℝ)
  let loss := (12 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) * H
  have hB : 0 ≤ B := Finset.prod_nonneg (fun _ _ => by positivity)
  have hv0 : 0 ≤ V := by dsimp only [V]; split_ifs <;> positivity
  have hq : Squarefree q := squarefree_lcm_pair (hm 0) (hm 1)
  have hqone : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero hq.ne_zero
  have hH : 1 ≤ H := by dsimp [H]; linarith [Real.log_nonneg hqone]
  have htau : (1 : ℝ) ≤ q.divisors.card := by
    exact_mod_cast Finset.one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hq.ne_zero⟩
  have h6le : (6 : ℝ) ^ q.primeFactors.card * H ≤ loss := by
    have hpow : (6 : ℝ) ^ q.primeFactors.card ≤ (12 : ℝ) ^ q.primeFactors.card :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    calc
      (6 : ℝ) ^ q.primeFactors.card * H ≤
          (12 : ℝ) ^ q.primeFactors.card * H := mul_le_mul_of_nonneg_right hpow (by linarith)
      _ ≤ loss := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) htau) (by linarith only [hH])
  have hloss : 1 ≤ loss := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) htau) hH
  have hlabs : L ≤ P := le_trans (by nlinarith only [hloss, hL0]) habs
  obtain ⟨r, s, hco, hrs, hrroot, hsroot⟩ :=
    exists_coprime_factorization_of_dense_divisors q d hq hd y hy hdense
  have hbnd := reciprocalUnitPhase_pair_progression_bounds m hm d r s hd hco hrs c ℓ β K w
  have hmean : ‖∑ j ∈ Finset.range K, w j‖ * B ≤ U * P * X * B := by
    calc
      _ ≤ (U * L * X) * B := mul_le_mul_of_nonneg_right hw hB
      _ ≤ U * P * X * B := by gcongr
  constructor
  · calc
      _ ≤ 7 * V * loss * Real.sqrt (K : ℝ) *
            (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ))) +
            ‖∑ j ∈ Finset.range K, w j‖ * B := hbnd.2
      _ ≤ (14 * U ^ 2 * P) * (Real.sqrt X * ((q : ℝ) * y) ^ (1 / 6 : ℝ) + X * B) := by
        have hprod : V * loss * Real.sqrt (K : ℝ) ≤ U ^ 2 * P * Real.sqrt X := by
          calc
            _ ≤ (U * L) * loss * (U * Real.sqrt X) := by gcongr
            _ = U ^ 2 * (L * loss) * Real.sqrt X := by ring
            _ ≤ U ^ 2 * P * Real.sqrt X := by gcongr
        have hrr : Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ)) ≤
            2 * ((q : ℝ) * y) ^ (1 / 6 : ℝ) := by linarith only [hrroot, hsroot]
        have hdiff : 7 * V * loss * Real.sqrt (K : ℝ) *
              (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ))) ≤
              14 * U ^ 2 * P * (Real.sqrt X * (((q : ℝ) * y) ^ (1 / 6 : ℝ))) := by
          calc
            _ = 7 * (V * loss * Real.sqrt (K : ℝ)) *
                  (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ))) := by ring
            _ = 7 * (V * loss * Real.sqrt (K : ℝ)) *
                  (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ))) := by ring
            _ ≤ 7 * (U ^ 2 * P * Real.sqrt X) * (2 * (((q : ℝ) * y) ^ (1 / 6 : ℝ))) := by
              gcongr
            _ = _ := by ring
        have huu : U ≤ 14 * U ^ 2 := by nlinarith
        nlinarith only [hdiff, hmean,
          mul_le_mul_of_nonneg_right huu (mul_nonneg (mul_nonneg hp (by linarith only [hX])) hB)]
  · calc
      _ ≤ 3 * V * (6 : ℝ) ^ q.primeFactors.card * Real.sqrt ((q / d : ℕ) : ℝ) * H +
            ‖∑ j ∈ Finset.range K, w j‖ * B := hbnd.1
      _ ≤ (14 * U ^ 2 * P) * (Real.sqrt ((q / d : ℕ) : ℝ) + X * B) := by
        have hcomp : V * ((6 : ℝ) ^ q.primeFactors.card * H) ≤ U * P := by
          calc
            _ ≤ (U * L) * loss := by gcongr
            _ = U * (L * loss) := by ring
            _ ≤ _ := by gcongr
        have huu : 3 * U ≤ 14 * U ^ 2 := by nlinarith
        have huu1 : U ≤ 14 * U ^ 2 := by nlinarith
        nlinarith only [hmean,
          mul_le_mul_of_nonneg_right hcomp (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3)
            (Real.sqrt_nonneg ((q / d : ℕ) : ℝ))),
          mul_le_mul_of_nonneg_right huu (mul_nonneg hp (Real.sqrt_nonneg ((q / d : ℕ) : ℝ))),
          mul_le_mul_of_nonneg_right huu1 (mul_nonneg (mul_nonneg hp (by linarith only [hX])) hB)]

open Classical in
theorem reciprocalUnitPhase_pair_smooth_dense_bounds
    (T E C₀ ε : ℝ) (hT : 1 ≤ T) (hE : 0 ≤ E)
    (hC₀ : 0 < C₀) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m : Fin 2 → ℕ) (hm : ∀ i, Squarefree (m i)),
        let q : ℕ := Nat.lcm (m 0) (m 1)
        ∀ (y : ℝ), (hy : 1 ≤ y) →
          (hdense : ∀ X : ℝ, 1 ≤ X → X ≤ y * (q : ℝ) →
            ∃ r : ℕ, r ∣ q ∧ X / y ≤ (r : ℝ) ∧ (r : ℝ) ≤ X) →
          ∀ (d : ℕ), (hd : d ∣ q) → ∀ (c ℓ : Fin 2 → ℤ) (a : ℤ)
          (N t₀ : ℝ), (hNd : (d : ℝ) ≤ N) → (hN : N ≤ (q : ℝ) ^ C₀) →
          ∀ (ψ : ℝ → ℂ), (hψ : ContDiff ℝ 1 ψ) →
          (hψsupport : Function.support ψ ⊆ Set.Icc (-T) T) →
          (hψbounds : ∀ t : ℝ,
            ‖ψ t‖ ≤ (Real.log (2 * (q : ℝ) * N)) ^ E ∧
              ‖deriv ψ t‖ ≤ (Real.log (2 * (q : ℝ) * N)) ^ E) →
          let F : ℤ → ℂ := fun t => ∏ i : Fin 2,
            letI : NeZero (m i) := ⟨(hm i).ne_zero⟩
            reciprocalUnitPhase (m i) (c i : ZMod (m i))
              ((t + ℓ i : ℤ) : ZMod (m i))
          let δ : Fin 2 → ℕ := fun i => m i / Nat.gcd (m 0) (m 1)
          let δ' : Fin 2 → ℕ := fun i => δ i / Nat.gcd d (δ i)
          let B : ℝ := ∏ i : Fin 2,
            (Nat.gcd (c i).natAbs (δ' i) : ℝ) / (δ' i : ℝ)
          let G : ℤ → ℂ := fun n =>
            if Int.ModEq (d : ℤ) n a then
              ψ (((n : ℝ) - t₀) / N) * F n else 0
          let S : ℂ := ∑ n ∈ Finset.Icc
            (⌈t₀ - T * N⌉ : ℤ) (⌊t₀ + T * N⌋ : ℤ), G n
          (∑' n : ℤ, G n) = S ∧
            (‖S‖ ≤ C * (q : ℝ) ^ ε *
              (Real.sqrt (N / (d : ℝ)) * ((q : ℝ) * y) ^ (1 / 6 : ℝ) +
                (N / (d : ℝ)) * B)) ∧
            (‖S‖ ≤ C * (q : ℝ) ^ ε *
              (Real.sqrt ((q / d : ℕ) : ℝ) + (N / (d : ℝ)) * B)) := by
  obtain ⟨D, hDp, hD⟩ := ambient_reciprocal_loss E C₀ ε hE hC₀ hε
  let U := 2 * T + 3
  have hu : 3 ≤ U := by dsimp [U]; linarith
  let C := 14 * U ^ 2 * D
  have hC : 0 < C := mul_pos (by nlinarith) hDp
  refine ⟨C, hC, ?_⟩
  intro m hm q y hy hdense d hd c ℓ a N t₀ hNd hN ψ hψ hψsupport hψbounds
  let F : ℤ → ℂ := fun t => ∏ i : Fin 2,
    letI : NeZero (m i) := ⟨(hm i).ne_zero⟩
    reciprocalUnitPhase (m i) (c i : ZMod (m i)) ((t + ℓ i : ℤ) : ZMod (m i))
  let δ : Fin 2 → ℕ := fun i => m i / Nat.gcd (m 0) (m 1)
  let δ' : Fin 2 → ℕ := fun i => δ i / Nat.gcd d (δ i)
  let B : ℝ := ∏ i : Fin 2, (Nat.gcd (c i).natAbs (δ' i) : ℝ) / (δ' i : ℝ)
  let G : ℤ → ℂ := fun n => if Int.ModEq (d : ℤ) n a then ψ (((n : ℝ) - t₀) / N) * F n else 0
  let lo : ℤ := ⌈t₀ - T * N⌉
  let hi : ℤ := ⌊t₀ + T * N⌋
  let S : ℂ := ∑ n ∈ Finset.Icc lo hi, G n
  have hq : Squarefree q := squarefree_lcm_pair (hm 0) (hm 1)
  have hq0 : 0 < q := Nat.pos_of_ne_zero hq.ne_zero
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hq0
  have hdd : (0 : ℝ) < d := by exact_mod_cast hd0
  have hNN : 0 < N := lt_of_lt_of_le hdd hNd
  have hNone : 1 ≤ N := le_trans (by exact_mod_cast hd0) hNd
  let X : ℝ := N / (d : ℝ)
  have hX : 1 ≤ X := (le_div_iff₀ hdd).2 (by simpa using hNd)
  let L := (Real.log (2 * (q : ℝ) * N)) ^ E
  have hL0 : 0 ≤ L := by
    apply Real.rpow_nonneg
    apply Real.log_nonneg
    have hqq : (1 : ℝ) ≤ q := by exact_mod_cast hq0
    nlinarith
  have hsum : (∑' n : ℤ, G n) = S := (profile_interval_hasSum T N t₀ hNN ψ hψsupport d a F).tsum_eq
  refine ⟨hsum, ?_⟩
  have hpTN : 1 ≤ T * N := one_le_mul_of_one_le_of_one_le hT hNone
  have hhilo : lo ≤ hi + 1 := by
    have l1 := Int.ceil_lt_add_one (t₀ - T * N)
    have h1 := Int.sub_one_lt_floor (t₀ + T * N)
    have : ((lo : ℝ)) ≤ (hi : ℝ) + 1 := by dsimp [lo, hi]; linarith
    exact_mod_cast this
  let M : ℕ := (hi + 1 - lo).toNat
  have hcastM : (M : ℝ) ≤ 2 * T * N + 1 := by
    have heq : ((M : ℕ) : ℤ) = hi + 1 - lo := Int.toNat_of_nonneg (by omega)
    have hlo := Int.le_ceil (t₀ - T * N)
    have hhi := Int.floor_le (t₀ + T * N)
    have heqR : (M : ℝ) = (hi : ℝ) + 1 - lo := by exact_mod_cast heq
    linarith
  let l : ℤ := ⌈((lo - a : ℤ) : ℚ) / (d : ℚ)⌉
  let u : ℤ := ⌈((lo + (M : ℤ) - a : ℤ) : ℚ) / (d : ℚ)⌉
  let K := (u - l).toNat
  let β := a + (d : ℤ) * l
  let w : ℕ → ℂ := fun j => ψ ((((β + (d : ℤ) * (j : ℤ)) : ℝ) - t₀) / N)
  have hire := integer_interval_modEq_reindex_count lo M d hd0 a
  have hK : (K : ℝ) ≤ (U - 1) * X := by
    have ht := (abs_le.mp hire.2.2).2
    calc
      (K : ℝ) ≤ (M : ℝ) / (d : ℝ) + 1 := by linarith
      _ ≤ (2 * T * N + 1) / (d : ℝ) + 1 := by gcongr
      _ ≤ (U - 1) * X := by
        have hdone : (1 : ℝ) ≤ d := by exact_mod_cast hd0
        dsimp only [U, X]
        field_simp
        nlinarith [hNd]
  have hS : S = ∑ j ∈ Finset.range K, w j * F (β + (d : ℤ) * (j : ℤ)) := by
    calc
      S = (∑ j ∈ Finset.range M,
        if Int.ModEq (d : ℤ) (lo + j) a then ψ (((((lo + (j : ℤ)) : ℤ) : ℝ) - t₀) / N) *
          F (lo + (j : ℤ)) else 0) := by
            dsimp only [S, M, lo, hi]
            rw [Int.Icc_eq_finset_map, Finset.sum_map]
            rfl
      _ = ∑ j ∈ Finset.range K, w j * F (β + (d : ℤ) * (j : ℤ)) := by
        simpa only [w, K, u, l, β, Int.cast_add, Int.cast_mul, Int.cast_natCast] using
          hire.1 (fun n : ℤ => ψ (((n : ℝ) - t₀) / N) * F n)
  let V : ℝ := if K = 0 then 0 else
    ‖w (K - 1)‖ + ∑ n ∈ Finset.range (K - 1), ‖w (n + 1) - w n‖
  have hsamp := progression_sampling ψ hψ L hL0 hψbounds N t₀ d hd0 hNd U (by linarith) β K hK
  have hv : V ≤ U * L := hsamp.1
  have hw : ‖∑ j ∈ Finset.range K, w j‖ ≤ U * L * X := hsamp.2.1
  have hkroot : Real.sqrt (K : ℝ) ≤ U * Real.sqrt X := hsamp.2.2
  have habs := hD q hq N hNone hN
  have hpq : 0 ≤ D * (q : ℝ) ^ ε := by positivity
  have hh := smoothed_progression_bounds m hm d hd c ℓ β K w L hL0 U hu X hX
    (D * (q : ℝ) ^ ε) hpq habs y hy hdense hv hw hkroot
  change (‖S‖ ≤ C * (q : ℝ) ^ ε * (Real.sqrt X * ((q : ℝ) * y) ^ (1 / 6 : ℝ) + X * B)) ∧
    (‖S‖ ≤ C * (q : ℝ) ^ ε * (Real.sqrt ((q / d : ℕ) : ℝ) + X * B))
  rw [hS]
  simpa only [C, mul_assoc] using hh

open Classical in
theorem reciprocalUnitPhase_pair_smooth_class_bounds
    (T A₀ A₁ E₀ E₁ Csrc ε : ℝ) (hT : 1 ≤ T) (ha0 : 0 ≤ A₀) (ha1 : 0 ≤ A₁) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m : Fin 2 → ℕ) (hm : ∀ i, Squarefree (m i)),
        let q : ℕ := Nat.lcm (m 0) (m 1)
        ∀ (y : ℝ), (hy : 1 ≤ y) →
          (hdense : ∀ X : ℝ, 1 ≤ X → X ≤ y * (q : ℝ) →
            ∃ r : ℕ, r ∣ q ∧ X / y ≤ (r : ℝ) ∧ (r : ℝ) ≤ X) →
          ∀ (d : ℕ), (hd : d ∣ q) → ∀ (c ℓ : Fin 2 → ℤ) (a : ℤ)
          (N t₀ : ℝ), (hNd : (d : ℝ) ≤ N) → (hN : N ≤ (q : ℝ) ^ Csrc) →
          ∀ (ψ : ℝ → ℂ), (hψ : ContDiff ℝ 1 ψ) →
          (hψs : Function.support ψ ⊆ Set.Icc (-T) T) →
          (hψb : ∀ t : ℝ, ‖ψ t‖ ≤ A₀ * (Real.log (2 * (q : ℝ) * N)) ^ E₀ ∧
            ‖deriv ψ t‖ ≤ A₁ * (Real.log (2 * (q : ℝ) * N)) ^ E₁) →
          let F : ℤ → ℂ := fun t => ∏ i : Fin 2,
            letI : NeZero (m i) := ⟨(hm i).ne_zero⟩
            reciprocalUnitPhase (m i) (c i : ZMod (m i)) ((t + ℓ i : ℤ) : ZMod (m i))
          let δ : Fin 2 → ℕ := fun i => m i / Nat.gcd (m 0) (m 1)
          let δ' : Fin 2 → ℕ := fun i => δ i / Nat.gcd d (δ i)
          let B : ℝ := ∏ i : Fin 2, (Nat.gcd (c i).natAbs (δ' i) : ℝ) / (δ' i : ℝ)
          let G : ℤ → ℂ := fun n => if Int.ModEq (d : ℤ) n a
            then ψ (((n : ℝ) - t₀) / N) * F n else 0
          let S : ℂ := ∑ n ∈ Finset.Icc (⌈t₀ - T * N⌉ : ℤ) (⌊t₀ + T * N⌋ : ℤ), G n
          (∑' n : ℤ, G n) = S ∧
            (‖S‖ ≤ C * (q : ℝ) ^ ε * (Real.sqrt (N / (d : ℝ)) * ((q : ℝ) * y) ^ (1 / 6 : ℝ) +
              (N / (d : ℝ)) * B)) ∧ (‖S‖ ≤ C * (q : ℝ) ^ ε * (Real.sqrt ((q / d : ℕ) : ℝ) +
                (N / (d : ℝ)) * B)) := by
  let E := max 0 (max E₀ E₁)
  let C₀ := max 1 Csrc
  let A := max (1 : ℝ) (max (A₀ * max 1 ((Real.log 2) ^ (E₀ - E)))
    (A₁ * max 1 ((Real.log 2) ^ (E₁ - E))))
  have hpA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨C, hpC, hh⟩ := reciprocalUnitPhase_pair_smooth_dense_bounds T E C₀ ε hT
    (le_max_left _ _) (by dsimp [C₀]; linarith [le_max_left (1 : ℝ) Csrc]) hε
  refine ⟨A * C, mul_pos hpA hpC, fun m hm y hy hdense d hd c ℓ a N t₀ hNd hN ψ hψ hψs hψb => ?_⟩
  let q := Nat.lcm (m 0) (m 1)
  let F : ℤ → ℂ := fun t => ∏ i : Fin 2,
    letI : NeZero (m i) := ⟨(hm i).ne_zero⟩
    reciprocalUnitPhase (m i) (c i : ZMod (m i)) ((t + ℓ i : ℤ) : ZMod (m i))
  let δ : Fin 2 → ℕ := fun i => m i / Nat.gcd (m 0) (m 1)
  let δ' : Fin 2 → ℕ := fun i => δ i / Nat.gcd d (δ i)
  let B : ℝ := ∏ i : Fin 2, (Nat.gcd (c i).natAbs (δ' i) : ℝ) / (δ' i : ℝ)
  have hq : Squarefree q := squarefree_lcm_pair (hm 0) (hm 1)
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hq.ne_zero)
  have hNd0 : (1 : ℝ) ≤ N := le_trans (by exact_mod_cast hd0) hNd
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hNd0
  have hqone : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero hq.ne_zero
  have hsrc : N ≤ (q : ℝ) ^ C₀ :=
    hN.trans (Real.rpow_le_rpow_of_exponent_le hqone (le_max_right _ _))
  let R := Real.log (2 * (q : ℝ) * N)
  have hR : Real.log (2 : ℝ) ≤ R := by
    apply Real.log_le_log (by norm_num)
    nlinarith
  let f := A⁻¹ • ψ
  have hf : ContDiff ℝ 1 f := ContDiff.const_smul (A⁻¹) hψ
  have hfs : Function.support f ⊆ Set.Icc (-T) T :=
    (Function.support_const_smul_subset _ _).trans hψs
  have hsmall (t : ℝ) : ‖f t‖ ≤ R ^ E ∧ ‖deriv f t‖ ≤ R ^ E := by
    have hj0 := (hψb t).1
    have hj1 := (hψb t).2
    have hdiv0 := profile_bound_enlargement A₀ E₀ E R A ha0
      ((le_max_left _ _).trans (le_max_right (0 : ℝ) _)) hR
      ((le_max_left _ _).trans (le_max_right _ _))
    have hdiv1 := profile_bound_enlargement A₁ E₁ E R A ha1
      ((le_max_right _ _).trans (le_max_right (0 : ℝ) _)) hR
      ((le_max_right _ _).trans (le_max_right _ _))
    have hinv : 0 ≤ A⁻¹ := le_of_lt (inv_pos.mpr hpA)
    rw [show f = A⁻¹ • ψ from rfl, deriv_const_smul _ (hψ.differentiable_one t), Pi.smul_apply]
    simp only [norm_smul, Real.norm_of_nonneg hinv]
    constructor
    · simpa only [← mul_assoc, inv_mul_cancel₀ hpA.ne', one_mul] using
        mul_le_mul_of_nonneg_left (hj0.trans hdiv0) hinv
    · simpa only [← mul_assoc, inv_mul_cancel₀ hpA.ne', one_mul] using
        mul_le_mul_of_nonneg_left (hj1.trans hdiv1) hinv
  have hit := hh m hm y hy hdense d hd c ℓ a N t₀ hNd hsrc f hf hfs hsmall
  let g : ℤ → ℂ := fun n => if Int.ModEq (d : ℤ) n a then ψ (((n : ℝ) - t₀) / N) * F n else 0
  let g' : ℤ → ℂ := fun n => if Int.ModEq (d : ℤ) n a then f (((n : ℝ) - t₀) / N) * F n else 0
  let I := Finset.Icc (⌈t₀ - T * N⌉ : ℤ) (⌊t₀ + T * N⌋ : ℤ)
  have heq : g = A • g' := by
    funext n
    by_cases hn : Int.ModEq (d : ℤ) n a
    · simp only [g, g', hn, ↓reduceIte, Pi.smul_apply, f,
        smul_mul_assoc, smul_smul, mul_inv_cancel₀ hpA.ne', one_smul]
    · simp [g, g', hn]
  have summ := (profile_interval_hasSum T N t₀ hN0 f hfs d a F).summable
  have hsum := summ.tsum_const_smul A
  have hsfin : (∑ n ∈ I, g n) = A • (∑ n ∈ I, g' n) := by simp [heq, Finset.smul_sum]
  change (∑' n : ℤ, g' n) = (∑ n ∈ I, g' n) ∧
    (‖∑ n ∈ I, g' n‖ ≤ C * (q : ℝ) ^ ε * (Real.sqrt (N / (d : ℝ)) * ((q : ℝ) * y) ^ (1 / 6 : ℝ) +
        (N / (d : ℝ)) * B)) ∧
    (‖∑ n ∈ I, g' n‖ ≤ C * (q : ℝ) ^ ε * (Real.sqrt ((q / d : ℕ) : ℝ) + (N / (d : ℝ)) * B)) at hit
  change (∑' n : ℤ, g n) = (∑ n ∈ I, g n) ∧
    (‖∑ n ∈ I, g n‖ ≤ (A * C) * (q : ℝ) ^ ε *
      (Real.sqrt (N / (d : ℝ)) * ((q : ℝ) * y) ^ (1 / 6 : ℝ) + (N / (d : ℝ)) * B)) ∧
    (‖∑ n ∈ I, g n‖ ≤ (A * C) * (q : ℝ) ^ ε * (Real.sqrt ((q / d : ℕ) : ℝ) + (N / (d : ℝ)) * B))
  constructor
  · rw [hsfin, heq]
    simpa only [Pi.smul_apply, g'] using
      (hsum.trans (congrArg (fun z : ℂ => A • z) hit.1))
  rw [hsfin, norm_smul, Real.norm_of_nonneg hpA.le]
  constructor <;> nlinarith only [hit.2.1, hit.2.2,
    mul_le_mul_of_nonneg_left hit.2.1 hpA.le, mul_le_mul_of_nonneg_left hit.2.2 hpA.le]
end

-- PrimeGaps186.lean 72046 .. 72343
open Classical in
theorem sourcePhase_moduli_and_guard
    (r q₀ u₁ v q₂ b₁ b₂ n₁ n₂ : ℕ)
    (hsq : Squarefree (r * q₀ * u₁ * v * q₂))
    (ℓ : ℤ) (hshift : (n₂ : ℤ) = (n₁ : ℤ) + ℓ * (r : ℤ)) :
    Nat.gcd (q₀ * u₁ * v) (q₀ * q₂) = q₀ ∧
    r * Nat.lcm (q₀ * u₁ * v) (q₀ * q₂) = r * q₀ * u₁ * v * q₂ ∧
    ((Nat.Coprime n₁ ((q₀ * u₁ * v) * r) ∧
        Nat.Coprime n₂ ((q₀ * q₂) * r) ∧ Nat.ModEq r n₁ n₂ ∧
        Nat.ModEq (Nat.gcd (q₀ * u₁ * v) (q₀ * q₂)) (b₁ * n₂) (b₂ * n₁)) ↔
      (Nat.Coprime n₁ (r * q₀ * u₁ * v) ∧ Nat.Coprime n₂ (q₀ * q₂) ∧
        (b₁ : ZMod q₀) * (n₁ : ZMod q₀)⁻¹ =
          (b₂ : ZMod q₀) * (n₂ : ZMod q₀)⁻¹)) := by
  have hcop : Nat.Coprime (u₁ * v) q₂ :=
    (Nat.coprime_of_squarefree_mul hsq).of_dvd_left ⟨r * q₀, by ac_rfl⟩
  have hgcd : Nat.gcd (q₀ * u₁ * v) (q₀ * q₂) = q₀ := by
    simp only [Nat.mul_assoc, Nat.gcd_mul_left, hcop.gcd_eq_one, Nat.mul_one]
  have hlcm : r * Nat.lcm (q₀ * u₁ * v) (q₀ * q₂) = r * q₀ * u₁ * v * q₂ := by
    simp only [Nat.mul_assoc, Nat.lcm_mul_left, hcop.lcm_eq_mul]
  have hnr : Nat.ModEq r n₁ n₂ := Int.natCast_modEq_iff.mp (by simp [hshift])
  have hinverse (hn₁ : Nat.Coprime n₁ q₀) (hn₂ : Nat.Coprime n₂ q₀) :
      Nat.ModEq q₀ (b₁ * n₂) (b₂ * n₁) ↔
        (b₁ : ZMod q₀) * (n₁ : ZMod q₀)⁻¹ =
          (b₂ : ZMod q₀) * (n₂ : ZMod q₀)⁻¹ := by
    simpa only [← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime,
      ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff] using
      (Units.mul_inv_eq_mul_inv_iff (b₁ : ZMod q₀) (b₂ : ZMod q₀)
        (ZMod.unitOfCoprime n₁ hn₁) (ZMod.unitOfCoprime n₂ hn₂)).symm
  refine ⟨hgcd, hlcm, ?_⟩
  rw [hgcd, show r * q₀ * u₁ * v = (q₀ * u₁ * v) * r by ac_rfl]
  constructor
  · rintro ⟨hn₁, hn₂, _, hcross⟩
    exact ⟨hn₁, hn₂.coprime_mul_right_right,
      (hinverse
        hn₁.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_right_right
        hn₂.coprime_mul_right_right.coprime_mul_right_right).mp hcross⟩
  · rintro ⟨hn₁, hn₂, he⟩
    have hn₂r : Nat.Coprime n₂ r :=
      hnr.gcd_eq.symm.trans hn₁.coprime_mul_left_right.gcd_eq_one
    exact ⟨hn₁, hn₂.mul_right hn₂r, hnr,
      (hinverse
        hn₁.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_right_right
        hn₂.coprime_mul_right_right).mpr he⟩

theorem sourcePhase_fiber_singleton
    (q₁ q₂ r a b₁ b₂ n₁ n₂ : ℕ) [NeZero q₁] [NeZero q₂] [NeZero r]
    (hqr₁ : Nat.Coprime q₁ r) (hqr₂ : Nat.Coprime q₂ r)
    (ha : Nat.Coprime a r) (hb₁ : Nat.Coprime b₁ q₁)
    (hb₂ : Nat.Coprime b₂ q₂)
    (hn₁ : Nat.Coprime n₁ (q₁ * r)) (hn₂ : Nat.Coprime n₂ (q₂ * r))
    (hnr : Nat.ModEq r n₁ n₂)
    (hcompat : Nat.ModEq (Nat.gcd q₁ q₂) (b₁ * n₂) (b₂ * n₁)) :
    ∃ t : ℕ,
      mixedFiber (Finset.range (r * Nat.lcm q₁ q₂)) q₁ q₂ r a b₁ b₂ n₁ n₂ = {t} ∧
      Nat.ModEq r (t * n₁) a ∧ Nat.ModEq q₁ (t * n₁) b₁ ∧
        Nat.ModEq q₂ (t * n₂) b₂ := by
  obtain ⟨t, ⟨htlt, htunit, htr, htq₁, htr₂, htq₂⟩, hunique⟩ :=
    mixedFiber_progression_residue_exists_unique q₁ q₂ r a b₁ b₂ n₁ n₂
      hqr₁ hqr₂ ha hb₁ hb₂ hn₁ hn₂ hnr hcompat
  refine ⟨t, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩, htr, htq₁, htq₂⟩
  · refine Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr htlt, ?_, hn₁, ?_, hn₂, htr, htq₁, htr₂, htq₂⟩
    · exact (htunit.coprime_mul_left_right.of_dvd_right
        (Nat.dvd_lcm_left q₁ q₂)).mul_right htunit.coprime_mul_right_right
    · exact (htunit.coprime_mul_left_right.of_dvd_right
        (Nat.dvd_lcm_right q₁ q₂)).mul_right htunit.coprime_mul_right_right
  · intro m hm
    obtain ⟨hmrange, hm₁, _, hm₂, _, hmr, hmq₁, hmr₂, hmq₂⟩ := Finset.mem_filter.mp hm
    exact hunique m ⟨Finset.mem_range.mp hmrange,
      hm₁.coprime_mul_left_right.mul_right
        (fiberCRT_coprime_lcm hm₁.coprime_mul_right_right hm₂.coprime_mul_right_right),
      hmr, hmq₁, hmr₂, hmq₂⟩

theorem sourcePhase_character_reciprocal
    (q t n b k : ℕ) [NeZero q] (h : ℤ)
    (hn : Nat.Coprime n q) (hk : Nat.Coprime k q)
    (ht : Nat.ModEq q (t * n) b) :
    ZMod.stdAddChar ((k : ZMod q)⁻¹ * ((t : ZMod q) * (h : ZMod q))) =
      reciprocalUnitPhase q ((b : ZMod q) * (h : ZMod q))
        ((n : ZMod q) * (k : ZMod q)) := by
  classical
  have hun : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hn
  have huk : IsUnit (k : ZMod q) := (ZMod.isUnit_iff_coprime k q).mpr hk
  have htn : (t : ZMod q) * (n : ZMod q) = (b : ZMod q) := by
    simpa only [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff _ _ q).mpr ht
  have ht' : (t : ZMod q) = (b : ZMod q) * (n : ZMod q)⁻¹ :=
    (Units.eq_mul_inv_iff_mul_eq (ZMod.unitOfCoprime n hn)).mpr htn
  rw [reciprocalUnitPhase, ite_eq_left (hun.mul huk),
    sourcePhase_inv_mul _ _ hun huk, ht']
  congr 1
  ac_rfl

theorem mixedCorrelation_outer_coefficient_mass_le
    (S : Finset (ℕ × ℕ)) (β : ℕ →₀ ℂ) (c : ℕ × ℕ → ℂ)
    (N Q R d : ℕ) (B H : ℝ) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hβ : β.support ⊆ Finset.Icc 1 N)
    (hc : ∀ p ∈ S, ‖c p‖ ≤ 1)
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ Q ∧ 1 ≤ p.2 ∧ p.2 ≤ R)
    (henv : ∀ n ∈ β.support,
      ‖β n‖ ≤ B * ((Nat.divisors n).card : ℝ) ^ d * H) :
    (∑ r ∈ S.image Prod.snd,
      ∑ p₁ ∈ S.filter (fun p => p.2 = r),
        ∑ p₂ ∈ S.filter (fun p => p.2 = r),
          ‖c p₁‖ * ‖c p₂‖ *
            ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
              ‖β n₁‖ * ‖β n₂‖) ≤
      (R : ℝ) * (Q : ℝ) ^ 2 * (B * H * (N : ℝ) ^ (d + 1)) ^ 2 := by
  have hβcard : (β.support.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (show β.support.card ≤ N by
      simpa using Finset.card_le_card hβ)
  have hβpoint (n : ℕ) (hn : n ∈ β.support) :
      ‖β n‖ ≤ B * (N : ℝ) ^ d * H := by
    have hdiv : ((Nat.divisors n).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.le_trans (Nat.card_divisors_le_self n)
        (Finset.mem_Icc.mp (hβ hn)).2)
    exact (henv n hn).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv d) hB) hH)
  have hβsum : (∑ n ∈ β.support, ‖β n‖) ≤
      B * H * (N : ℝ) ^ (d + 1) := by
    calc
      (∑ n ∈ β.support, ‖β n‖) ≤
          (β.support.card : ℝ) * (B * (N : ℝ) ^ d * H) := by
        simpa using Finset.sum_le_card_nsmul β.support _ _ hβpoint
      _ ≤ (N : ℝ) * (B * (N : ℝ) ^ d * H) :=
        mul_le_mul_of_nonneg_right hβcard (by positivity)
      _ = B * H * (N : ℝ) ^ (d + 1) := by rw [pow_succ]; ring
  have hβpairs :
      (∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support, ‖β n₁‖ * ‖β n₂‖) ≤
        (B * H * (N : ℝ) ^ (d + 1)) ^ 2 := by
    simpa only [pow_two, Finset.sum_mul_sum] using
      pow_le_pow_left₀ (Finset.sum_nonneg fun n _ => norm_nonneg (β n)) hβsum 2
  have hβpairs_nonneg :
      0 ≤ ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support, ‖β n₁‖ * ‖β n₂‖ :=
    Finset.sum_nonneg fun n₁ _ => Finset.sum_nonneg fun n₂ _ =>
      mul_nonneg (norm_nonneg (β n₁)) (norm_nonneg (β n₂))
  have hfiber (r : ℕ) :
      ((S.filter (fun p => p.2 = r)).card : ℝ) ≤ (Q : ℝ) := by
    have hcard : (S.filter (fun p => p.2 = r)).card ≤
        (Finset.Icc 1 Q).card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro p hp
        exact Finset.mem_Icc.mpr
          ⟨(hS p (Finset.mem_filter.mp hp).1).1,
            (hS p (Finset.mem_filter.mp hp).1).2.1⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        exact Prod.ext heq
          ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
    exact_mod_cast (show (S.filter (fun p => p.2 = r)).card ≤ Q by
      simpa using hcard)
  have hrimage : S.image Prod.snd ⊆ Finset.Icc 1 R := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_Icc.mpr ⟨(hS p hp).2.2.1, (hS p hp).2.2.2⟩
  have hrcard : ((S.image Prod.snd).card : ℝ) ≤ (R : ℝ) := by
    exact_mod_cast (show (S.image Prod.snd).card ≤ R by
      simpa using Finset.card_le_card hrimage)
  calc
    (∑ r ∈ S.image Prod.snd,
        ∑ p₁ ∈ S.filter (fun p => p.2 = r),
          ∑ p₂ ∈ S.filter (fun p => p.2 = r),
            ‖c p₁‖ * ‖c p₂‖ *
              ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                ‖β n₁‖ * ‖β n₂‖) ≤
        ∑ r ∈ S.image Prod.snd,
          ∑ _p₁ ∈ S.filter (fun p => p.2 = r),
            ∑ _p₂ ∈ S.filter (fun p => p.2 = r),
              (B * H * (N : ℝ) ^ (d + 1)) ^ 2 := by
      apply Finset.sum_le_sum
      intro r _hr
      apply Finset.sum_le_sum
      intro p₁ hp₁
      apply Finset.sum_le_sum
      intro p₂ hp₂
      have hcprod : ‖c p₁‖ * ‖c p₂‖ ≤ (1 : ℝ) :=
        (mul_le_of_le_one_left (norm_nonneg (c p₂))
          (hc p₁ (Finset.mem_filter.mp hp₁).1)).trans
          (hc p₂ (Finset.mem_filter.mp hp₂).1)
      exact (mul_le_of_le_one_left hβpairs_nonneg hcprod).trans hβpairs
    _ ≤ ∑ _r ∈ S.image Prod.snd,
        (Q : ℝ) ^ 2 * (B * H * (N : ℝ) ^ (d + 1)) ^ 2 := by
      apply Finset.sum_le_sum
      intro r _hr
      calc
        (∑ _p₁ ∈ S.filter (fun p => p.2 = r),
            ∑ _p₂ ∈ S.filter (fun p => p.2 = r),
              (B * H * (N : ℝ) ^ (d + 1)) ^ 2) =
            ((S.filter (fun p => p.2 = r)).card : ℝ) ^ 2 *
              (B * H * (N : ℝ) ^ (d + 1)) ^ 2 := by
          simp [pow_two, mul_assoc]
        _ ≤ (Q : ℝ) ^ 2 * (B * H * (N : ℝ) ^ (d + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (hfiber r) 2) (sq_nonneg _)
    _ = ((S.image Prod.snd).card : ℝ) *
        ((Q : ℝ) ^ 2 * (B * H * (N : ℝ) ^ (d + 1)) ^ 2) := by simp
    _ ≤ (R : ℝ) * ((Q : ℝ) ^ 2 * (B * H * (N : ℝ) ^ (d + 1)) ^ 2) :=
      mul_le_mul_of_nonneg_right hrcard (by positivity)
    _ = (R : ℝ) * (Q : ℝ) ^ 2 * (B * H * (N : ℝ) ^ (d + 1)) ^ 2 := by
      ring

theorem mixedCorrelation_outer_coefficient_mass_eventually_le_rpow
    (d : ℕ) (E κ B η : ℝ)
    (hκ : 0 ≤ κ) (hB : 0 ≤ B) (hη : 0 < η) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (S : Finset (ℕ × ℕ)) (β : ℕ →₀ ℂ)
        (c : ℕ × ℕ → ℂ) (N : ℕ),
        β.support ⊆ Finset.Icc 1 N →
        (N : ℝ) ≤ x ^ κ →
        (∀ n ∈ β.support,
          ‖β n‖ ≤ B * ((Nat.divisors n).card : ℝ) ^ d * (Real.log x) ^ E) →
        (∀ p ∈ S, ‖c p‖ ≤ 1) →
        (∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧
          (p.1 : ℝ) ≤ x ^ κ ∧ (p.2 : ℝ) ≤ x ^ κ) →
        (∑ r ∈ S.image Prod.snd,
          ∑ p₁ ∈ S.filter (fun p => p.2 = r),
            ∑ p₂ ∈ S.filter (fun p => p.2 = r),
              ‖c p₁‖ * ‖c p₂‖ *
                ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                  ‖β n₁‖ * ‖β n₂‖) ≤
          x ^ ((((2 * d + 5 : ℕ) : ℝ) * κ) + η) := by
  have hsmall : ∀ᶠ x : ℝ in Filter.atTop,
      ‖B ^ 2 * (Real.log x) ^ (2 * E)‖ ≤ ‖x ^ η‖ := by
    simpa only [one_mul] using
      ((isLittleO_log_rpow_rpow_atTop (2 * E) hη).const_mul_left (B ^ 2)).bound
        (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hsmall, Filter.eventually_ge_atTop (Real.exp 1)] with x hxsmall hx
  intro S β c N hβ hN henv hc hS
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hxone : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hxone
  let X : ℝ := x ^ κ
  let U : ℕ := ⌊X⌋₊
  let H : ℝ := (Real.log x) ^ E
  have hX : 0 ≤ X := zero_le_one.trans (Real.one_le_rpow hxone hκ)
  have hU : (U : ℝ) ≤ X := Nat.floor_le hX
  have hH : 0 ≤ H := Real.rpow_nonneg hlog E
  have hbox : ∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ U ∧ 1 ≤ p.2 ∧ p.2 ≤ U := by
    intro p hp
    obtain ⟨hqpos, hrpos, hq, hr⟩ := hS p hp
    exact ⟨hqpos, Nat.le_floor hq, hrpos, Nat.le_floor hr⟩
  have hfinite := mixedCorrelation_outer_coefficient_mass_le S β c N U U d B H
    hB hH hβ hc hbox henv
  have hcoefficient : B * H * (N : ℝ) ^ (d + 1) ≤ B * H * X ^ (d + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg N) hN (d + 1))
      (mul_nonneg hB hH)
  have hpair : (U : ℝ) * (U : ℝ) ^ 2 ≤ X * X ^ 2 :=
    mul_le_mul hU (pow_le_pow_left₀ (Nat.cast_nonneg U) hU 2) (sq_nonneg _) hX
  have hpolynomial : X * X ^ 2 * (B * H * X ^ (d + 1)) ^ 2 =
      B ^ 2 * H ^ 2 * X ^ (2 * d + 5) := by
    calc
      _ = B ^ 2 * H ^ 2 * (X ^ 3 * (X ^ (d + 1)) ^ 2) := by ring
      _ = _ := by
        rw [← pow_mul, ← pow_add, show 3 + (d + 1) * 2 = 2 * d + 5 by omega]
  have hHpower : H ^ 2 = (Real.log x) ^ (2 * E) := by
    simpa only [H, Nat.cast_ofNat, mul_comm] using
      (Real.rpow_mul_natCast hlog E 2).symm
  have hXpower : X ^ (2 * d + 5) = x ^ (((2 * d + 5 : ℕ) : ℝ) * κ) := by
    simpa only [X, mul_comm] using
      (Real.rpow_mul_natCast hxpos.le κ (2 * d + 5)).symm
  have hscalar : B ^ 2 * (Real.log x) ^ (2 * E) ≤ x ^ η := by
    simpa only [Real.norm_of_nonneg (mul_nonneg (sq_nonneg B) (Real.rpow_nonneg hlog (2 * E))),
      Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le η)] using hxsmall
  calc
    _ ≤ (U : ℝ) * (U : ℝ) ^ 2 * (B * H * (N : ℝ) ^ (d + 1)) ^ 2 := hfinite
    _ ≤ X * X ^ 2 * (B * H * X ^ (d + 1)) ^ 2 :=
      mul_le_mul hpair (pow_le_pow_left₀ (by positivity) hcoefficient 2)
        (sq_nonneg _) (mul_nonneg hX (sq_nonneg X))
    _ = B ^ 2 * (Real.log x) ^ (2 * E) * x ^ (((2 * d + 5 : ℕ) : ℝ) * κ) := by
      rw [hpolynomial, hHpower, hXpower]
    _ ≤ x ^ η * x ^ (((2 * d + 5 : ℕ) : ℝ) * κ) :=
      mul_le_mul_of_nonneg_right hscalar (Real.rpow_nonneg hxpos.le _)
    _ = _ := by rw [← Real.rpow_add hxpos, add_comm η]

theorem eventually_scale_dominates_cutoff_of_product_lower
    (c C σ ε K : ℝ) (hc : 0 < c) (hC : 0 < C) (hK : 0 < K)
    (hgap : σ + ε < 1) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ M N : ℝ,
      0 < N → N ≤ C * x ^ σ → c * x ≤ M * N → K * x ^ ε < M := by
  have hmargin : 0 < 1 - σ - ε := by linarith
  have hgrow : Filter.Tendsto (fun x : ℝ => c / C * x ^ (1 - σ - ε))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (div_pos hc hC) (tendsto_rpow_atTop hmargin)
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    hgrow.eventually_ge_atTop (2 * K)] with x hx hlarge
  intro M N hN hNupper hMN
  have hM : 0 < M :=
    pos_of_mul_pos_left ((mul_pos hc hx).trans_le hMN) hN.le
  have hstrict : K < c / C * x ^ (1 - σ - ε) := by linarith
  have hxε : 0 < x ^ ε := Real.rpow_pos_of_pos hx ε
  have hxσ : 0 < x ^ σ := Real.rpow_pos_of_pos hx σ
  calc
    K * x ^ ε < (c / C * x ^ (1 - σ - ε)) * x ^ ε :=
      mul_lt_mul_of_pos_right hstrict hxε
    _ = c * x / (C * x ^ σ) := by
      rw [Real.rpow_sub hx, Real.rpow_sub hx, Real.rpow_one]
      field_simp [hC.ne', hxε.ne', hxσ.ne']
    _ ≤ M := (div_le_iff₀ (mul_pos hC hxσ)).mpr
      (hMN.trans (mul_le_mul_of_nonneg_left hNupper hM.le))

-- PrimeGaps186.lean 72349 .. 72386
noncomputable def sourcePhi (ψM : ℝ → ℝ) (M : ℝ) (P : ℕ) (h : ℤ) : ℂ :=
  (M : ℂ)⁻¹ * ∑' t : ℤ, (ψM ((t : ℝ) / M) : ℂ) *
    (Real.fourierChar (-((t : ℝ) * (h : ℝ) / (P : ℝ))) : ℂ)

open Classical in
/--
The real indicator that `n * (n + ℓ * r)` is coprime to `q₀` and the inverse residue
prescriptions `b₁ / n` and `b₂ / (n + ℓ * r)` agree modulo `q₀`.
-/
noncomputable def sourceCompatibility
    (r q₀ b₁ b₂ : ℕ) (ℓ n : ℤ) : ℝ :=
  if Int.gcd (n * (n + ℓ * (r : ℤ))) (q₀ : ℤ) = 1 ∧
      (b₁ : ZMod q₀) * (n : ZMod q₀)⁻¹ =
        (b₂ : ZMod q₀) * ((n + ℓ * (r : ℤ) : ℤ) : ZMod q₀)⁻¹
  then 1 else 0

/--
The product of three reciprocal-unit phases at moduli `r`, `q₀ * u * v`, and `q₂`, encoding
frequencies `a * h`, `b₁ * h`, and `b₂ * h` with the appropriate complementary-modulus
denominators. It is zero if any of the three moduli is zero.
-/
noncomputable def sourceTheta
    (r q₀ u v q₂ a b₁ b₂ : ℕ) (ℓ n h : ℤ) : ℂ :=
  if hp : r ≠ 0 ∧ q₀ * u * v ≠ 0 ∧ q₂ ≠ 0 then
    let _ : NeZero r := ⟨hp.1⟩
    let _ : NeZero (q₀ * u * v) := ⟨hp.2.1⟩
    let _ : NeZero q₂ := ⟨hp.2.2⟩
    reciprocalUnitPhase r
      ((a : ZMod r) * (h : ZMod r))
      ((n : ZMod r) * ((q₀ * u * v * q₂ : ℕ) : ZMod r)) *
    reciprocalUnitPhase (q₀ * u * v)
      ((b₁ : ZMod (q₀ * u * v)) * (h : ZMod (q₀ * u * v)))
      ((n : ZMod (q₀ * u * v)) * ((r * q₂ : ℕ) : ZMod (q₀ * u * v))) *
    reciprocalUnitPhase q₂
      ((b₂ : ZMod q₂) * (h : ZMod q₂))
      (((n + ℓ * (r : ℤ) : ℤ) : ZMod q₂) *
        ((r * q₀ * u * v : ℕ) : ZMod q₂))
  else 0

-- PrimeGaps186.lean 72413 .. 72622
theorem sourceAssembly_gcd_factorization
    (q₁ q₂ r u₀ d : ℕ)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hr : 0 < r)
    (hsq₁ : Squarefree (q₁ * r)) (hsq₂ : Squarefree (q₂ * r))
    (hprim₁ : Nat.Coprime d (q₁ * r))
    (hprim₂ : Nat.Coprime d (q₂ * r))
    (hu₀ : 0 < u₀ ∧ u₀ ∣ q₁ / Nat.gcd q₁ q₂) :
    let g := Nat.gcd q₁ q₂
    let v := (q₁ / g) / u₀
    let k₂ := q₂ / g
    0 < g ∧ 0 < v ∧ 0 < k₂ ∧
      g * u₀ * v = q₁ ∧ g * k₂ = q₂ ∧
      r * Nat.lcm q₁ q₂ = r * g * u₀ * v * k₂ ∧
      Squarefree (r * g * u₀ * v * k₂) ∧
      Nat.Coprime (r * g * u₀ * v * k₂) d := by
  intro g v k₂
  have hv : 0 < v :=
    Nat.div_pos (Nat.le_of_dvd (Nat.div_gcd_pos_of_pos_left q₂ hq₁) hu₀.2) hu₀.1
  have hq₁' : g * u₀ * v = q₁ := by
    rw [Nat.mul_assoc, Nat.mul_div_cancel' hu₀.2,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left q₁ q₂)]
  have hperiod : r * Nat.lcm q₁ q₂ = r * g * u₀ * v * k₂ := by
    rw [show Nat.lcm q₁ q₂ = q₁ * k₂ from
      Nat.mul_div_assoc q₁ (Nat.gcd_dvd_right q₁ q₂), ← hq₁']
    ring
  have hne₁ : q₁ * r ≠ 0 := by positivity
  have hne₂ : q₂ * r ≠ 0 := by positivity
  have hsquare : Squarefree (Nat.lcm (q₁ * r) (q₂ * r)) := by
    apply Nat.squarefree_of_factorization_le_one (Nat.lcm_ne_zero hne₁ hne₂)
    intro p
    rw [Nat.factorization_lcm hne₁ hne₂, Finsupp.sup_apply]
    exact max_le (hsq₁.natFactorization_le_one p) (hsq₂.natFactorization_le_one p)
  have hP : Nat.lcm (q₁ * r) (q₂ * r) = r * g * u₀ * v * k₂ := by
    rw [Nat.lcm_mul_right, Nat.mul_comm (Nat.lcm q₁ q₂) r]
    exact hperiod
  exact ⟨by positivity, hv, Nat.div_gcd_pos_of_pos_right q₁ hq₂, hq₁',
    Nat.mul_div_cancel' (Nat.gcd_dvd_right q₁ q₂), hperiod, hP ▸ hsquare,
    hP ▸ (fiberCRT_coprime_lcm hprim₁ hprim₂).symm⟩

theorem sourceAssembly_signed_support_reindex
    (β : ℕ →₀ ℂ) (r : ℕ) (hr : 0 < r)
    (F : ℕ → ℕ → ℂ)
    (hF : ∀ n₁ ∈ β.support, ∀ n₂ ∈ β.support,
      ¬ Nat.ModEq r n₁ n₂ → F n₁ n₂ = 0) :
    let γ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
    let L : Finset ℤ :=
      ((γ.support ×ˢ γ.support).filter
        (fun p => p.1 ≠ p.2 ∧ Int.ModEq (r : ℤ) p.1 p.2)).image
          (fun p => (p.2 - p.1) / (r : ℤ))
    (∀ ℓ ∈ L, ℓ ≠ 0 ∧
      ∃ n ∈ γ.support, n + ℓ * (r : ℤ) ∈ γ.support) ∧
    (∀ A N : ℕ, β.support ⊆ Finset.Icc A (A + N) →
      ∀ ℓ ∈ L, ℓ.natAbs * r ≤ N) ∧
    ((∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
        if n₁ = n₂ then 0 else β n₁ * star (β n₂) * F n₁ n₂) =
      ∑ ℓ ∈ L,
        ∑ n ∈ γ.support.filter (fun n => n + ℓ * (r : ℤ) ∈ γ.support),
          γ n * star (γ (n + ℓ * (r : ℤ))) *
            F n.toNat (n + ℓ * (r : ℤ)).toNat) := by
  intro γ L
  let D := (γ.support ×ˢ γ.support).filter
    (fun p => p.1 ≠ p.2 ∧ Int.ModEq (r : ℤ) p.1 p.2)
  let e : ℤ × ℤ → ℤ × ℤ := fun p => ((p.2 - p.1) / (r : ℤ), p.1)
  let T := (L ×ˢ γ.support).filter (fun p => p.2 + p.1 * (r : ℤ) ∈ γ.support)
  have hrZ : (r : ℤ) ≠ 0 := by positivity
  have hshift (p : ℤ × ℤ) (hp : p ∈ D) : p.1 + (e p).1 * (r : ℤ) = p.2 := by
    dsimp only [e]
    rw [Int.ediv_mul_cancel_of_dvd (Finset.mem_filter.mp hp).2.2.dvd, add_sub_cancel]
  have hL : ∀ ℓ ∈ L, ℓ ≠ 0 ∧
      ∃ n ∈ γ.support, n + ℓ * (r : ℤ) ∈ γ.support := by
    intro ℓ hℓ
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hℓ
    have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    refine ⟨?_, p.1, hp'.1, ?_⟩
    · change (e p).1 ≠ 0
      intro hz
      apply (Finset.mem_filter.mp hp).2.1
      simpa only [hz, zero_mul, add_zero] using hshift p hp
    · rw [hshift p hp]
      exact hp'.2
  have hwidth : ∀ A N : ℕ, β.support ⊆ Finset.Icc A (A + N) →
      ∀ ℓ ∈ L, ℓ.natAbs * r ≤ N := by
    intro A N hβ ℓ hℓ
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hℓ
    have hsupport (n : ℤ) (hn : n ∈ γ.support) :
        (A : ℤ) ≤ n ∧ n ≤ (A : ℤ) + (N : ℤ) := by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hn
      simp only [Nat.castEmbedding_apply]
      exact_mod_cast (Finset.mem_Icc.mp (hβ hm))
    have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hn₁ := hsupport p.1 hp'.1
    have hn₂ := hsupport p.2 hp'.2
    have hdiff : |p.2 - p.1| ≤ (N : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have hmulNat := congrArg Int.natAbs (eq_sub_of_add_eq' (hshift p hp))
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hmulNat
    simpa only [← Int.natCast_natAbs, Int.ofNat_le, ← hmulNat] using hdiff
  have hnat :
      (∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
        if n₁ = n₂ then 0 else β n₁ * star (β n₂) * F n₁ n₂) =
      ∑ p ∈ D, γ p.1 * star (γ p.2) * F p.1.toNat p.2.toNat := by
    have hemb (n : ℕ) :
        (Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β) (n : ℤ) = β n :=
      Finsupp.embDomain_apply_self (Nat.castEmbedding : ℕ ↪ ℤ) β n
    simp only [D, Finset.sum_filter, Finset.sum_product, γ,
      Finsupp.support_embDomain, Finset.sum_map, Nat.castEmbedding_apply,
      Int.toNat_natCast, Int.natCast_modEq_iff, hemb]
    apply Finset.sum_congr rfl
    intro n₁ hn₁
    apply Finset.sum_congr rfl
    intro n₂ hn₂
    by_cases hmod : Nat.ModEq r n₁ n₂
    · simp [hmod]
    · simp [hmod, hF n₁ hn₁ n₂ hn₂ hmod]
  have hsum :
      (∑ p ∈ D, γ p.1 * star (γ p.2) * F p.1.toNat p.2.toNat) =
      ∑ ℓ ∈ L,
        ∑ n ∈ γ.support.filter (fun n => n + ℓ * (r : ℤ) ∈ γ.support),
          γ n * star (γ (n + ℓ * (r : ℤ))) *
            F n.toNat (n + ℓ * (r : ℤ)).toNat := by
    calc
      _ = ∑ p ∈ T, γ p.2 * star (γ (p.2 + p.1 * (r : ℤ))) *
          F p.2.toNat (p.2 + p.1 * (r : ℤ)).toNat := by
        apply Finset.sum_nbij e
        · intro p hp
          have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_image_of_mem _ hp, hp'.1⟩, ?_⟩
          rw [hshift p hp]
          exact hp'.2
        · exact Set.LeftInvOn.injOn
            (f₁' := fun p : ℤ × ℤ => (p.2, p.2 + p.1 * (r : ℤ)))
            (fun p hp => Prod.ext rfl (hshift p hp))
        · intro t ht
          have ht' := Finset.mem_filter.mp ht
          have htp := Finset.mem_product.mp ht'.1
          refine ⟨(t.2, t.2 + t.1 * (r : ℤ)), ?_, ?_⟩
          · refine Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨htp.2, ht'.2⟩, ?_, ?_⟩
            · exact left_ne_add.mpr (mul_ne_zero (hL t.1 htp.1).1 hrZ)
            · exact Int.modEq_add_mul_modulus_iff.mpr Int.ModEq.rfl
          · simp only [e, add_sub_cancel_left, Int.mul_ediv_cancel t.1 hrZ]
        · intro p hp
          rw [hshift p hp]
      _ = _ := by simp only [T, Finset.sum_filter, Finset.sum_product]
  exact ⟨hL, hwidth, hnat.trans hsum⟩

theorem sourceAssembly_ordered_gcd_sum
    (S : Finset (ℕ × ℕ)) (u : ℕ → ℕ → ℕ)
    (F : ℕ → (ℕ × ℕ) → (ℕ × ℕ) → ℂ)
    (hu : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁.2 = p₂.2 →
      let g := Nat.gcd p₁.1 p₂.1
      u g (p₁.1 / g) ∣ p₁.1 / g) :
    let Ω := (S ×ˢ S).filter (fun p => p.1.2 = p.2.2)
    let G := Ω.image (fun p => Nat.gcd p.1.1 p.2.1)
    let 𝒜 : ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun g =>
      (Ω.filter (fun p => Nat.gcd p.1.1 p.2.1 = g)).image (fun p =>
        (p.1.2, u g (p.1.1 / g), (p.1.1 / g) / u g (p.1.1 / g), p.2.1 / g))
    (∑ r ∈ S.image Prod.snd,
      ∑ p₁ ∈ S.filter (fun p => p.2 = r),
        ∑ p₂ ∈ S.filter (fun p => p.2 = r), F r p₁ p₂) =
      ∑ g ∈ G, ∑ t ∈ 𝒜 g,
        F t.1 (g * t.2.1 * t.2.2.1, t.1) (g * t.2.2.2, t.1) := by
  intro Ω G 𝒜
  let φ : ℕ → (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ := fun g p =>
    (p.1.2, u g (p.1.1 / g), (p.1.1 / g) / u g (p.1.1 / g), p.2.1 / g)
  let ρ : ℕ → (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) := fun g t =>
    ((g * t.2.1 * t.2.2.1, t.1), (g * t.2.2.2, t.1))
  have hrec (g : ℕ) : Set.LeftInvOn (ρ g) (φ g)
      (Ω.filter (fun p => Nat.gcd p.1.1 p.2.1 = g)) := by
    intro p hp
    obtain ⟨hpΩ, hg⟩ := Finset.mem_filter.mp hp
    subst g
    obtain ⟨hpS, hr⟩ := Finset.mem_filter.mp hpΩ
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hpS
    dsimp only [ρ, φ]
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ hr)
    · rw [Nat.mul_assoc, Nat.mul_div_cancel' (hu p.1 hp₁ p.2 hp₂ hr),
        Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1.1 p.2.1)]
    · exact Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1.1 p.2.1)
  calc
    _ = ∑ p ∈ Ω, F p.1.2 p.1 p.2 := by
      rw [Finset.sum_finset_product' (f := fun p₁ p₂ => F p₁.2 p₁ p₂) Ω S
        (fun p₁ => S.filter (fun p₂ => p₂.2 = p₁.2))
        (fun p => by simp only [Ω, Finset.mem_filter, Finset.mem_product, and_assoc, eq_comm])]
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := S) (t := S.image Prod.snd) (g := Prod.snd)
        (fun _ hp => Finset.mem_image_of_mem _ hp)
        (fun p₁ => ∑ p₂ ∈ S.filter (fun p₂ => p₂.2 = p₁.2), F p₁.2 p₁ p₂)]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro p₁ hp₁
      rw [(Finset.mem_filter.mp hp₁).2]
    _ = ∑ g ∈ G, ∑ p ∈ Ω.filter (fun p => Nat.gcd p.1.1 p.2.1 = g),
        F p.1.2 p.1 p.2 :=
      (Finset.sum_fiberwise_of_maps_to
        (s := Ω) (t := G) (g := fun p => Nat.gcd p.1.1 p.2.1)
        (fun _ hp => Finset.mem_image_of_mem _ hp)
        (fun p => F p.1.2 p.1 p.2)).symm
    _ = ∑ g ∈ G, ∑ t ∈ 𝒜 g,
        F t.1 (g * t.2.1 * t.2.2.1, t.1) (g * t.2.2.2, t.1) := by
      apply Finset.sum_congr rfl
      intro g _
      change _ =
          ∑ t ∈ (Ω.filter (fun p => Nat.gcd p.1.1 p.2.1 = g)).image (φ g),
            F t.1 (ρ g t).1 (ρ g t).2
      rw [Finset.sum_image (hrec g).injOn]
      apply Finset.sum_congr rfl
      intro p hp
      rw [hrec g hp]

-- PrimeGaps186.lean 72961 .. 73095
open Classical in
theorem sourceCompatibility_fixed_shift_count_le
    (q₀ r b₁ b₂ N : ℕ) [NeZero q₀] (ℓ : ℤ)
    (hb₁ : Nat.Coprime b₁ q₀) (hr : Nat.Coprime r q₀) :
    (((Finset.Icc 1 N).filter (fun n : ℕ =>
      sourceCompatibility r q₀ b₁ b₂ ℓ (n : ℤ) = 1)).card : ℝ) ≤
        (Int.gcd (q₀ : ℤ) ℓ : ℝ) * (1 + (N : ℝ) / (q₀ : ℝ)) := by
  have hq : 0 < q₀ := Nat.pos_of_ne_zero (NeZero.ne q₀)
  have hqz : (0 : ℤ) < q₀ := by exact_mod_cast hq
  have hqr : (0 : ℝ) < q₀ := by exact_mod_cast hq
  let S := (Finset.Icc 1 N).filter (fun n : ℕ =>
    sourceCompatibility r q₀ b₁ b₂ ℓ (n : ℤ) = 1)
  let g : ℕ := Int.gcd (q₀ : ℤ) ℓ
  change (S.card : ℝ) ≤ (g : ℝ) * (1 + (N : ℝ) / (q₀ : ℝ))
  by_cases hS : S.Nonempty
  · obtain ⟨n₀, hn₀⟩ := hS
    have hlinear (n : ℤ) (hn : sourceCompatibility r q₀ b₁ b₂ ℓ n = 1) :
        Int.ModEq (q₀ : ℤ) (((b₁ : ℤ) - (b₂ : ℤ)) * n)
          (-((b₁ : ℤ) * ℓ * (r : ℤ))) := by
      have hcondition : Int.gcd (n * (n + ℓ * (r : ℤ))) (q₀ : ℤ) = 1 ∧
          (b₁ : ZMod q₀) * (n : ZMod q₀)⁻¹ =
            (b₂ : ZMod q₀) * ((n + ℓ * (r : ℤ) : ℤ) : ZMod q₀)⁻¹ :=
        (one_ne_zero : (1 : ℝ) ≠ 0).ite_eq_left_iff.mp hn
      have hcop : IsCoprime (n * (n + ℓ * (r : ℤ))) (q₀ : ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.mpr hcondition.1
      have hninv : (n : ZMod q₀)⁻¹ * (n : ZMod q₀) = 1 :=
        ZMod.coe_int_inv_mul_eq_one hcop.of_mul_left_left
      have hshiftinv : ((n + ℓ * (r : ℤ) : ℤ) : ZMod q₀)⁻¹ *
          ((n + ℓ * (r : ℤ) : ℤ) : ZMod q₀) = 1 :=
        ZMod.coe_int_inv_mul_eq_one hcop.of_mul_left_right
      have hcross : (b₁ : ZMod q₀) * ((n + ℓ * (r : ℤ) : ℤ) : ZMod q₀) =
          (b₂ : ZMod q₀) * (n : ZMod q₀) := by
        calc
          _ = ((b₁ : ZMod q₀) * (n : ZMod q₀)⁻¹) * (n : ZMod q₀) *
              ((n + ℓ * (r : ℤ) : ℤ) : ZMod q₀) := by
            rw [mul_assoc (b₁ : ZMod q₀) (n : ZMod q₀)⁻¹ (n : ZMod q₀),
              hninv, mul_one]
          _ = ((b₂ : ZMod q₀) * ((n + ℓ * (r : ℤ) : ℤ) : ZMod q₀)⁻¹) *
              (n : ZMod q₀) * ((n + ℓ * (r : ℤ) : ℤ) : ZMod q₀) :=
            congrArg (fun z : ZMod q₀ => z * (n : ZMod q₀) *
              ((n + ℓ * (r : ℤ) : ℤ) : ZMod q₀)) hcondition.2
          _ = ((b₂ : ZMod q₀) * (n : ZMod q₀)) *
              (((n + ℓ * (r : ℤ) : ℤ) : ZMod q₀)⁻¹ *
                ((n + ℓ * (r : ℤ) : ℤ) : ZMod q₀)) := by ring
          _ = _ := by rw [hshiftinv, mul_one]
      have hcrossInt : Int.ModEq (q₀ : ℤ)
          ((b₁ : ℤ) * (n + ℓ * (r : ℤ))) ((b₂ : ℤ) * n) := by
        apply (ZMod.intCast_eq_intCast_iff _ _ q₀).mp
        simpa only [Int.cast_mul, Int.cast_natCast] using hcross
      apply Int.modEq_of_dvd
      convert hcrossInt.dvd using 1
      ring
    let d : ℕ := Int.gcd (q₀ : ℤ) ((b₁ : ℤ) - (b₂ : ℤ))
    let m : ℤ := (q₀ : ℤ) / (d : ℤ)
    have hgpos : 0 < g := Int.gcd_pos_of_ne_zero_left _ hqz.ne'
    have hdq : (d : ℤ) ∣ (q₀ : ℤ) := Int.gcd_dvd_left _ _
    have hdc : (d : ℤ) ∣ (b₁ : ℤ) - (b₂ : ℤ) := Int.gcd_dvd_right _ _
    have hmpos : 0 < m :=
      Int.ediv_pos_of_pos_of_dvd hqz (Int.natCast_nonneg d) hdq
    have hn₀compat : sourceCompatibility r q₀ b₁ b₂ ℓ (n₀ : ℤ) = 1 :=
      (Finset.mem_filter.mp hn₀).2
    have hdnegative : (d : ℤ) ∣ -((b₁ : ℤ) * ℓ * (r : ℤ)) := by
      have hsub := hdq.trans ((hlinear n₀ hn₀compat).dvd)
      have hmultiple : (d : ℤ) ∣ ((b₁ : ℤ) - (b₂ : ℤ)) * (n₀ : ℤ) :=
        dvd_mul_of_dvd_left hdc _
      simpa only [sub_add_cancel] using dvd_add hsub hmultiple
    have hdproduct : (d : ℤ) ∣ ((b₁ : ℤ) * (r : ℤ)) * ℓ := by
      simpa only [dvd_neg, mul_right_comm (b₁ : ℤ) ℓ (r : ℤ)] using hdnegative
    have hcopProduct : IsCoprime ((b₁ : ℤ) * (r : ℤ)) (q₀ : ℤ) :=
      hb₁.isCoprime.mul_left hr.isCoprime
    have hcopD : IsCoprime (d : ℤ) ((b₁ : ℤ) * (r : ℤ)) :=
      hcopProduct.symm.of_isCoprime_of_dvd_left hdq
    have hdell : (d : ℤ) ∣ ℓ := hcopD.dvd_of_dvd_mul_left hdproduct
    have hdg : d ∣ g := Int.dvd_gcd hdq hdell
    have hdgReal : (d : ℝ) ≤ (g : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd hgpos hdg)
    have hgOne : (1 : ℝ) ≤ (g : ℝ) := Nat.one_le_cast.mpr hgpos
    let T := (Finset.Ioc (0 : ℤ) (N : ℤ)).filter
      (fun n => Int.ModEq m n (n₀ : ℤ))
    have hcardST : S.card ≤ T.card := by
      apply Finset.card_le_card_of_injOn (fun n : ℕ => (n : ℤ))
      · intro n hn
        have hnr := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Int.natCast_pos.mpr hnr.1
        · exact Int.ofNat_le.mpr hnr.2
        · exact Int.ModEq.cancel_left_div_gcd hqz
            ((hlinear n (Finset.mem_filter.mp hn).2).trans
              (hlinear n₀ hn₀compat).symm)
      · intro n hn k hk heq
        exact Int.ofNat_inj.mp heq
    have hmq : (0 : ℚ) < m := by exact_mod_cast hmpos
    let upper : ℚ := ((N : ℚ) - (n₀ : ℚ)) / (m : ℚ)
    let lower : ℚ := (-(n₀ : ℚ)) / (m : ℚ)
    have hlowerUpper : lower ≤ upper := by
      dsimp [lower, upper]
      apply div_le_div_of_nonneg_right _ hmq.le
      have hN : (0 : ℚ) ≤ N := Nat.cast_nonneg N
      linarith
    have hfloorNonneg : 0 ≤ ⌊upper⌋ - ⌊lower⌋ :=
      sub_nonneg.mpr (Int.floor_mono hlowerUpper)
    have hcardInt : (T.card : ℤ) = ⌊upper⌋ - ⌊lower⌋ := by
      have h := Int.Ioc_filter_modEq_card (0 : ℤ) (N : ℤ) hmpos (n₀ : ℤ)
      simp only [Int.cast_zero, Int.cast_natCast, zero_sub] at h
      change (T.card : ℤ) = max (⌊upper⌋ - ⌊lower⌋) 0 at h
      rwa [max_eq_left hfloorNonneg] at h
    have hcardRat : (T.card : ℚ) = (⌊upper⌋ : ℚ) - (⌊lower⌋ : ℚ) := by
      exact_mod_cast hcardInt
    have hcountRat : (T.card : ℚ) ≤ (N : ℚ) / (m : ℚ) + 1 := by
      rw [hcardRat]
      have hu := Int.floor_le upper
      have hl := Int.lt_floor_add_one lower
      have hwidth : upper - lower = (N : ℚ) / (m : ℚ) := by
        dsimp [upper, lower]
        ring
      linarith
    have hcountReal : (T.card : ℝ) ≤ (N : ℝ) / (m : ℝ) + 1 := by
      exact_mod_cast hcountRat
    have hmReal : (m : ℝ) = (q₀ : ℝ) / (d : ℝ) := by
      simpa only [m, Int.cast_natCast] using (Int.cast_div_charZero (k := ℝ) hdq)
    have hwidthReal : (N : ℝ) / (m : ℝ) = (N : ℝ) * (d : ℝ) / (q₀ : ℝ) := by
      rw [hmReal, div_div_eq_mul_div]
    calc
      (S.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcardST
      _ ≤ (N : ℝ) / (m : ℝ) + 1 := hcountReal
      _ = 1 + (N : ℝ) * (d : ℝ) / (q₀ : ℝ) := by rw [hwidthReal]; ring
      _ ≤ 1 + (N : ℝ) * (g : ℝ) / (q₀ : ℝ) :=
        add_le_add_right
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdgReal (Nat.cast_nonneg N)) hqr.le) 1
      _ ≤ (g : ℝ) + (N : ℝ) * (g : ℝ) / (q₀ : ℝ) :=
        add_le_add_left hgOne _
      _ = (g : ℝ) * (1 + (N : ℝ) / (q₀ : ℝ)) := by ring
  · have hEmpty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    rw [hEmpty, Finset.card_empty, Nat.cast_zero]
    positivity

-- PrimeGaps186.lean 75019 .. 75130
theorem terminal_truncated_gcd_sum_le_divisor_card
    (m : ℕ) (hm : 0 < m) (a b : ℤ) (K T : ℝ)
    (hK : 0 ≤ K) (hT : max 1 K ≤ T) :
    (∑ j ∈ (Finset.Icc (Int.ceil (-K)) (Int.floor K)).filter
        (fun j => (Int.gcd (a * j + b) (m : ℤ) : ℝ) ≤ T),
      (Int.gcd (a * j + b) (m : ℤ) : ℝ)) ≤
      3 * (m.divisors.card : ℝ) * (Int.gcd a (m : ℤ) : ℝ) * T := by
  classical
  let S := (Finset.Icc (Int.ceil (-K)) (Int.floor K)).filter
    (fun j => (Int.gcd (a * j + b) (m : ℤ) : ℝ) ≤ T)
  let G := Int.gcd a (m : ℤ)
  have hmZ : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hGpos : 0 < G := Int.gcd_pos_of_ne_zero_right a hmZ
  have hG1 : (1 : ℝ) ≤ G := by exact_mod_cast hGpos
  have hT1 : 1 ≤ T := (le_max_left 1 K).trans hT
  have hT0 : 0 ≤ T := zero_le_one.trans hT1
  have hKT : K ≤ T := (le_max_right 1 K).trans hT
  have hS (j : ℤ) (hj : j ∈ S) : -K ≤ (j : ℝ) ∧ (j : ℝ) ≤ K := by
    have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
    exact ⟨Int.ceil_le.mp hI.1, Int.le_floor.mp hI.2⟩
  have hmaps (j : ℤ) (_hj : j ∈ S) : Int.gcd (a * j + b) (m : ℤ) ∈ m.divisors :=
    Nat.mem_divisors.mpr
      ⟨Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (a * j + b) (m : ℤ)), hm.ne'⟩
  have hfiber (e : ℕ) (he : e ∈ m.divisors) :
      (∑ j ∈ S.filter (fun j => Int.gcd (a * j + b) (m : ℤ) = e), (e : ℝ)) ≤
        3 * (G : ℝ) * T := by
    let F := S.filter (fun j => Int.gcd (a * j + b) (m : ℤ) = e)
    change (∑ j ∈ F, (e : ℝ)) ≤ 3 * (G : ℝ) * T
    by_cases hF : F.Nonempty
    · let j₀ := F.min' hF
      have hj₀ : j₀ ∈ F := Finset.min'_mem F hF
      have hFS (j : ℤ) (hj : j ∈ F) : j ∈ S := (Finset.mem_filter.mp hj).1
      have hFe (j : ℤ) (hj : j ∈ F) : Int.gcd (a * j + b) (m : ℤ) = e :=
        (Finset.mem_filter.mp hj).2
      have heT : (e : ℝ) ≤ T := by
        simpa only [hFe j₀ hj₀] using (Finset.mem_filter.mp (hFS j₀ hj₀)).2
      have heZ : (0 : ℤ) < e := by exact_mod_cast Nat.pos_of_mem_divisors he
      let g := Int.gcd (e : ℤ) a
      let q : ℤ := (e : ℤ) / (g : ℤ)
      have hge : (g : ℤ) ∣ (e : ℤ) := Int.gcd_dvd_left (e : ℤ) a
      have hqpos : 0 < q :=
        Int.ediv_pos_of_pos_of_dvd heZ (Int.natCast_nonneg g) hge
      have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
      have heq : q * (g : ℤ) = (e : ℤ) := Int.ediv_mul_cancel hge
      have heqR : (q : ℝ) * (g : ℝ) = (e : ℝ) := by exact_mod_cast heq
      have hgG : g ∣ G := by
        change Int.gcd (e : ℤ) a ∣ Int.gcd a (m : ℤ)
        rw [Int.gcd_comm (e : ℤ) a]
        exact Int.gcd_dvd_gcd_of_dvd_right a
          (Int.natCast_dvd_natCast.mpr (Nat.mem_divisors.mp he).1)
      have hgGle : (g : ℝ) ≤ G := by
        exact_mod_cast Nat.le_of_dvd hGpos hgG
      have hdiv (j : ℤ) (hj : j ∈ F) : q ∣ j - j₀ := by
        have hd (k : ℤ) (hk : k ∈ F) : (e : ℤ) ∣ a * k + b := by
          rw [← hFe k hk]
          exact Int.gcd_dvd_left (a * k + b) (m : ℤ)
        have hmod : a * j₀ ≡ a * j [ZMOD (e : ℤ)] := by
          apply Int.modEq_iff_dvd.mpr
          simpa only [Int.add_sub_add_right] using dvd_sub (hd j hj) (hd j₀ hj₀)
        exact (Int.ModEq.cancel_left_div_gcd heZ hmod).dvd
      let U := Finset.Icc (0 : ℤ) (Int.floor (2 * K / (q : ℝ)))
      have hinto (j : ℤ) (hj : j ∈ F) : (j - j₀) / q ∈ U := by
        have hjmin : j₀ ≤ j := Finset.min'_le F j hj
        apply Finset.mem_Icc.mpr
        refine ⟨Int.ediv_nonneg (sub_nonneg.mpr hjmin) hqpos.le, ?_⟩
        apply Int.le_floor.mpr
        rw [Int.cast_div (hdiv j hj) hqR.ne', Int.cast_sub]
        apply div_le_div_of_nonneg_right _ hqR.le
        have hleft := (hS j₀ (hFS j₀ hj₀)).1
        have hright := (hS j (hFS j hj)).2
        linarith
      have hinj : Set.InjOn (fun j : ℤ => (j - j₀) / q) (F : Set ℤ) := by
        intro i hi j hj hij
        exact (Int.sub_left_inj j₀).mp
          ((Int.ediv_left_inj (hdiv i hi) (hdiv j hj)).mp hij)
      have hfloor0 : (0 : ℤ) ≤ Int.floor (2 * K / (q : ℝ)) :=
        Int.floor_nonneg.mpr (div_nonneg (mul_nonneg (by norm_num) hK) hqR.le)
      have hcardR : (U.card : ℝ) = (Int.floor (2 * K / (q : ℝ)) : ℝ) + 1 := by
        norm_cast
        simpa only [U, sub_zero] using
          (Int.card_Icc_of_le (a := 0) (b := Int.floor (2 * K / (q : ℝ))) (by omega))
      have hcard : (F.card : ℝ) ≤ 2 * K / (q : ℝ) + 1 := by
        calc
          (F.card : ℝ) ≤ (U.card : ℝ) := by
            exact_mod_cast Finset.card_le_card_of_injOn
              (fun j : ℤ => (j - j₀) / q) hinto hinj
          _ = (Int.floor (2 * K / (q : ℝ)) : ℝ) + 1 := hcardR
          _ ≤ 2 * K / (q : ℝ) + 1 := add_le_add (Int.floor_le _) le_rfl
      have hweighted : (F.card : ℝ) * (e : ℝ) ≤ 3 * (G : ℝ) * T := by
        calc
          (F.card : ℝ) * (e : ℝ) ≤ (2 * K / (q : ℝ) + 1) * (e : ℝ) :=
            mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg e)
          _ = 2 * K * (g : ℝ) + (e : ℝ) := by
            rw [← heqR, add_mul, one_mul, ← mul_assoc,
              div_mul_cancel₀ _ hqR.ne']
          _ ≤ 2 * T * (G : ℝ) + T := by gcongr
          _ ≤ 3 * (G : ℝ) * T := by
            nlinarith [le_mul_of_one_le_left hT0 hG1]
      simpa only [Finset.sum_const, nsmul_eq_mul] using hweighted
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.sum_empty]
      positivity
  change (∑ j ∈ S, (Int.gcd (a * j + b) (m : ℤ) : ℝ)) ≤
    3 * (m.divisors.card : ℝ) * (G : ℝ) * T
  calc
    (∑ j ∈ S, (Int.gcd (a * j + b) (m : ℤ) : ℝ)) =
        ∑ e ∈ m.divisors,
          ∑ j ∈ S.filter (fun j => Int.gcd (a * j + b) (m : ℤ) = e), (e : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to' hmaps (fun e : ℕ => (e : ℝ))).symm
    _ ≤ ∑ _e ∈ m.divisors, 3 * (G : ℝ) * T := Finset.sum_le_sum hfiber
    _ = 3 * (m.divisors.card : ℝ) * (G : ℝ) * T := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

-- PrimeGaps186.lean 75656 .. 75659
def inflatedScale (Y Z : Set.Ici (1 : ℝ)) : Set.Ici (1 : ℝ) :=
  ⟨(Y : ℝ) * (Z : ℝ), by
    change (1 : ℝ) ≤ (Y : ℝ) * (Z : ℝ)
    exact one_le_mul_of_one_le_of_one_le Y.property Z.property⟩

-- PrimeGaps186.lean 77149 .. 77232
theorem compactProfile_noncoprimeOffDiagonalZeroMode_four_sign_log_saving
    (A E F κ ε K B T Cψ η : ℝ) (k : ℕ)
    (hκ : 0 ≤ κ) (hε : 0 < ε) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hT : 0 ≤ T) (hCψ : 0 ≤ Cψ) (hη : 0 < η) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (sm : Finset ℕ) (S : Finset (ℕ × ℕ))
        (β : ℕ →₀ ℂ) (c : ℕ × ℕ → ℂ) (M t₀ : ℝ) (ψ : ℝ → ℝ)
        (N R Q a b₁ b₂ : ℕ),
        1 ≤ M → ContDiff ℝ 2 ψ →
        Function.support ψ ⊆ Set.Icc (-T) T →
        (∀ t : ℝ,
          |ψ t| ≤ Cψ * (Real.log x) ^ F ∧
          |deriv ψ t| ≤ Cψ * (Real.log x) ^ F ∧
          |deriv (deriv ψ) t| ≤ Cψ * (Real.log x) ^ F) →
        0 < N → 0 < R → 0 < Q →
        β.support ⊆ Finset.Icc 1 N →
        (∀ n ∈ β.support,
          ‖β n‖ ≤ B * ((Nat.divisors n).card : ℝ) ^ k * (Real.log x) ^ E) →
        (∀ p ∈ S, ‖c p‖ ≤ 1) →
        (∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ Q ∧ R ≤ p.2 ∧ p.2 ≤ 2 * R ∧
          Nat.Coprime p.1 p.2) →
        (∀ p ∈ S, Nat.Coprime (a * b₁ * b₂) (p.1 * p.2)) →
        (∀ p ∈ S, ∀ t : ℕ, Nat.Prime t → t ∣ p.1 →
          Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (t : ℝ)) →
        (N : ℝ) ≤ x ^ κ → (Q : ℝ) ≤ x ^ κ →
        (R : ℝ) ≤ K * x ^ (-2 * ε) * (N : ℝ) →
        let w : ℕ → ℝ := fun n => ψ (((n : ℝ) - t₀) / M)
        ‖noncoprimeOffDiagonalZeroMode sm w S β c a b₁ b₁ -
            noncoprimeOffDiagonalZeroMode sm w S β c a b₁ b₂ -
            noncoprimeOffDiagonalZeroMode sm w S β c a b₂ b₁ +
            noncoprimeOffDiagonalZeroMode sm w S β c a b₂ b₂‖ ≤
          η * (M * (N : ℝ) ^ 2 / (R : ℝ)) * (Real.log x) ^ (-A) := by
  let C₀ : ℝ := (2 * T + 1) * Cψ
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hden : 0 < C₀ + 1 := by linarith only [hC₀]
  let δ : ℝ := η / (C₀ + 1)
  have hδ : 0 < δ := div_pos hη hden
  have hδC : δ * C₀ ≤ η := by
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith
  have hmain := noncoprimeOffDiagonalZeroMode_four_sign_uniform_log_saving
    (A + F) E κ ε K B δ k hκ hε hK hB hδ
  filter_upwards [hmain, Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
  intro sm S β c M t₀ ψ N R Q a b₁ b₂ hM hψ hsupport hprofile
    hN hR hQ hβ hcoeff hc hS hprim hrough hNx hQx hRN
  let w : ℕ → ℝ := fun n => ψ (((n : ℝ) - t₀) / M)
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hlog : 0 < Real.log x := Real.log_pos hx1
  have hL : 0 ≤ Cψ * (Real.log x) ^ F :=
    mul_nonneg hCψ (Real.rpow_nonneg hlog.le F)
  have hmass := (compactProfile_natural_sample_mass_le
    sm T (Cψ * (Real.log x) ^ F) M t₀ hT hL hMpos ψ hψ hsupport hprofile).2.2 hM
  have hW : |∑ m ∈ sm, w m| ≤ C₀ * M * (Real.log x) ^ F := by
    calc
      _ ≤ (2 * T + 1) * (Cψ * (Real.log x) ^ F) * M := hmass
      _ = _ := by dsimp [C₀]; ring
  have hfour := hx sm w S β c N R Q a b₁ b₂ hN hR hQ
    hβ hcoeff hc hS hprim hrough hNx hQx hRN
  have hpow : (Real.log x) ^ F * (Real.log x) ^ (-(A + F)) =
      (Real.log x) ^ (-A) := by
    rw [← Real.rpow_add hlog]
    congr 1
    ring
  have hscale : 0 ≤ M * (N : ℝ) ^ 2 / (R : ℝ) := by positivity
  calc
    _ ≤ δ * (|∑ m ∈ sm, w m| * (N : ℝ) ^ 2 / (R : ℝ)) *
        (Real.log x) ^ (-(A + F)) := hfour
    _ ≤ δ * ((C₀ * M * (Real.log x) ^ F) * (N : ℝ) ^ 2 / (R : ℝ)) *
        (Real.log x) ^ (-(A + F)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hW (sq_nonneg _)) hRr.le) hδ.le)
        (Real.rpow_nonneg hlog.le (-(A + F)))
    _ = (δ * C₀) * (M * (N : ℝ) ^ 2 / (R : ℝ)) *
        (Real.log x) ^ (-A) := by
      rw [← hpow]
      ring
    _ ≤ η * (M * (N : ℝ) ^ 2 / (R : ℝ)) * (Real.log x) ^ (-A) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hδC hscale)
        (Real.rpow_nonneg hlog.le (-A))

-- PrimeGaps186.lean 77373 .. 77911
section
open scoped FourierTransform SchwartzMap ContDiff RealInnerProductSpace
open Classical in
theorem compactProfile_nat_sampling_boundary
    (sm : Finset ℕ) (w : ℕ → ℝ) (T M t₀ : ℝ)
    (hT : 0 ≤ T) (hM : 0 < M) (ψ : ℝ → ℂ)
    (hsupport : Function.support ψ ⊆ Set.Icc (-T) T) :
    let f : ℝ → ℂ := fun t => ψ ((t - t₀) / M)
    let A : ℤ := ⌈t₀ - T * M⌉
    let K : ℕ := (⌊t₀ + T * M⌋ + 1 - A).toNat
    let J : Finset ℕ := (Finset.range K).filter
      (fun j => A + (j : ℤ) < 0 ∨ (A + (j : ℤ)).toNat ∉ sm)
    ∀ (q : ℕ) (F : ZMod q → ℂ),
      (∑ n ∈ sm, (w n : ℂ) * F (n : ZMod q)) =
        (∑ j ∈ Finset.range K,
          f ((A : ℝ) + (j : ℝ)) * F ((A + (j : ℤ) : ℤ) : ZMod q)) +
        (∑ n ∈ sm, ((w n : ℂ) - f (n : ℝ)) * F (n : ZMod q)) -
        ∑ j ∈ J,
          f ((A : ℝ) + (j : ℝ)) * F ((A + (j : ℤ) : ℤ) : ZMod q) := by
  intro f A K J q F
  let B : ℤ := ⌊t₀ + T * M⌋
  let g : ℕ → ℂ := fun j =>
    f ((A : ℝ) + (j : ℝ)) * F ((A + (j : ℤ) : ℤ) : ZMod q)
  let G : Finset ℕ := (Finset.range K).filter
    (fun j => ¬ (A + (j : ℤ) < 0 ∨ (A + (j : ℤ)).toNat ∉ sm))
  have hAB : A ≤ B + 1 :=
    (Int.ceil_mono (show t₀ - T * M ≤ t₀ + T * M by
      nlinarith [mul_nonneg hT hM.le])).trans (Int.ceil_le_floor_add_one _)
  have hK : (K : ℤ) = B + 1 - A := Int.toNat_of_nonneg (by omega)
  have hsample (z : ℤ) (hz : f (z : ℝ) ≠ 0) : A ≤ z ∧ z ≤ B := by
    have h := hsupport hz
    constructor
    · apply Int.ceil_le.mpr
      linarith [(le_div_iff₀ hM).mp h.1]
    · apply Int.le_floor.mpr
      linarith [(div_le_iff₀ hM).mp h.2]
  have hgood (j : ℕ) (hj : j ∈ G) :
      0 ≤ A + (j : ℤ) ∧ (A + (j : ℤ)).toNat ∈ sm := by
    simpa only [not_or, not_lt, not_not] using (Finset.mem_filter.mp hj).2
  have hpoint (j : ℕ) (hj : 0 ≤ A + (j : ℤ)) :
      g j = f (((A + (j : ℤ)).toNat : ℕ) : ℝ) *
        F ((A + (j : ℤ)).toNat : ZMod q) := by
    simpa only [g, Int.cast_add, Int.cast_natCast] using
      congrArg (fun z : ℤ => f (z : ℝ) * F (z : ZMod q)) (Int.toNat_of_nonneg hj).symm
  have hcore : (∑ j ∈ G, g j) = ∑ n ∈ sm, f (n : ℝ) * F (n : ZMod q) := by
    refine Finset.sum_bij_ne_zero (fun j _ _ => (A + (j : ℤ)).toNat)
      ?_ ?_ ?_ ?_
    · intro j hj _
      exact (hgood j hj).2
    · intro j₁ hj₁ _ j₂ hj₂ _ he
      have h₁ := Int.toNat_of_nonneg (hgood j₁ hj₁).1
      have h₂ := Int.toNat_of_nonneg (hgood j₂ hj₂).1
      omega
    · intro n hn hn₀
      have hnI : A ≤ (n : ℤ) ∧ (n : ℤ) ≤ B :=
        hsample n (by simpa only [Int.cast_natCast] using left_ne_zero_of_mul hn₀)
      let j : ℕ := ((n : ℤ) - A).toNat
      have hjeq : A + (j : ℤ) = (n : ℤ) := by
        simp only [j, Int.toNat_of_nonneg (sub_nonneg.mpr hnI.1), add_sub_cancel]
      have hjrange : j ∈ Finset.range K := Finset.mem_range.mpr (by omega)
      have hjnonneg : 0 ≤ A + (j : ℤ) := by omega
      have hjnat : (A + (j : ℤ)).toNat = n := by rw [hjeq]; simp
      have hjG : j ∈ G := by
        apply Finset.mem_filter.mpr
        refine ⟨hjrange, ?_⟩
        rw [hjnat]
        exact not_or.mpr ⟨not_lt.mpr hjnonneg, not_not.mpr hn⟩
      refine ⟨j, hjG, ?_, hjnat⟩
      simpa only [hpoint j hjnonneg, hjnat] using hn₀
    · intro j hj _
      exact hpoint j (hgood j hj).1
  have hsplit : (∑ j ∈ J, g j) + (∑ j ∈ G, g j) =
      ∑ j ∈ Finset.range K, g j :=
    Finset.sum_filter_add_sum_filter_not (Finset.range K)
      (fun j => A + (j : ℤ) < 0 ∨ (A + (j : ℤ)).toNat ∉ sm) g
  rw [hcore] at hsplit
  rw [← hsplit]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

open Classical in
theorem positiveCompactProfile_complete_nat_sampling
    (c T M : ℝ) (hc : 0 < c) (hcT : c ≤ T) (hM : 0 < M)
    (ψ : ℝ → ℝ) (hsupport : Function.support ψ ⊆ Set.Icc c T) :
    let sm : Finset ℕ := Finset.Icc 1 ⌊T * M⌋₊
    let w : ℕ → ℝ := fun n => ψ ((n : ℝ) / M)
    ∀ z : ℤ,
      (if 0 ≤ z ∧ z.toNat ∈ sm then (w z.toNat : ℂ) else 0) =
        (ψ ((z : ℝ) / M) : ℂ) := by
  dsimp only
  intro z
  split_ifs with hz
  · have hcast : (z.toNat : ℝ) = (z : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hz.1
    rw [hcast]
  · symm
    apply Complex.ofReal_eq_zero.mpr
    by_contra hne
    have hs := hsupport hne
    have hzpos : 0 < (z : ℝ) :=
      (mul_pos hc hM).trans_le ((le_div_iff₀ hM).mp hs.1)
    have hzi : 0 < z := by exact_mod_cast hzpos
    apply hz
    refine ⟨hzi.le, Finset.mem_Icc.mpr ⟨by omega, ?_⟩⟩
    apply (Nat.le_floor_iff (mul_nonneg (hc.le.trans hcT) hM.le)).mpr
    have hcast : (z.toNat : ℝ) = (z : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hzi.le
    rw [hcast]
    exact (div_le_iff₀ hM).mp hs.2

open Classical in
theorem mixedFiberMass_centered_smooth_truncation
    (k : ℕ) (sm : Finset ℕ) (w : ℕ → ℝ) (T L M t₀ H : ℝ)
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hM : 0 < M) (hH : 0 ≤ H)
    (ψ : ℝ → ℂ) (hψ : ContDiff ℝ ∞ ψ)
    (hsupport : Function.support ψ ⊆ Set.Icc (-T) T)
    (hbound : ∀ t : ℝ, ‖ψ t‖ ≤ L ∧ ‖iteratedDeriv (k + 2) ψ t‖ ≤ L)
    (q₁ q₂ r a b₁ b₂ n₁ n₂ : ℕ) [NeZero q₁] [NeZero q₂] [NeZero r]
    (hqr₁ : Nat.Coprime q₁ r) (hqr₂ : Nat.Coprime q₂ r)
    (ha : Nat.Coprime a r) (hb₁ : Nat.Coprime b₁ q₁)
    (hb₂ : Nat.Coprime b₂ q₂) :
    let f : ℝ → ℂ := fun t => ψ ((t - t₀) / M)
    let A : ℤ := ⌈t₀ - T * M⌉
    let K : ℕ := (⌊t₀ + T * M⌋ + 1 - A).toNat
    let J : Finset ℕ := (Finset.range K).filter
      (fun j => A + (j : ℤ) < 0 ∨ (A + (j : ℤ)).toNat ∉ sm)
    let E : ℝ := (∑ n ∈ sm, ‖(w n : ℂ) - f (n : ℝ)‖) +
      ∑ j ∈ J, ‖f ((A : ℝ) + (j : ℝ))‖
    let P : ℕ := r * Nat.lcm q₁ q₂
    let S : Finset ℕ := (Finset.range P).filter
      (fun h => h ≠ 0 ∧ |((h : ZMod P).valMinAbs : ℝ)| ≤ H)
    let C : ℝ := (2 : ℝ) ^ (k + 4) * T * L /
      (1 + (M / (P : ℝ)) * H) ^ k
    ‖(mixedFiberMass sm w q₁ q₂ r a b₁ b₂ n₁ n₂ : ℂ) -
        (mixedFiberFourierCoefficient sm w q₁ q₂ r a b₁ b₂ n₁ n₂ 0 +
          ∑ h ∈ S,
            mixedFiberFourierCoefficient sm w q₁ q₂ r a b₁ b₂ n₁ n₂ h)‖ ≤
      if Nat.Coprime n₁ (q₁ * r) ∧ Nat.Coprime n₂ (q₂ * r) ∧
          Nat.ModEq r n₁ n₂ ∧
          Nat.ModEq (Nat.gcd q₁ q₂) (b₁ * n₂) (b₂ * n₁)
      then C + 2 * E else 0 := by
  intro f A K J E P S C
  have hP : P ≠ 0 := Nat.mul_ne_zero (NeZero.ne r)
    (Nat.lcm_ne_zero (NeZero.ne q₁) (NeZero.ne q₂))
  let _ : NeZero P := ⟨hP⟩
  have hPR : 0 < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hE : 0 ≤ E := add_nonneg
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  by_cases hg : Nat.Coprime n₁ (q₁ * r) ∧ Nat.Coprime n₂ (q₂ * r) ∧
      Nat.ModEq r n₁ n₂ ∧
      Nat.ModEq (Nat.gcd q₁ q₂) (b₁ * n₂) (b₂ * n₁)
  · rw [ite_eq_left hg]
    obtain ⟨t, ⟨ht, _, hcr, hc₁, _, hc₂⟩, _⟩ :=
      mixedFiber_progression_residue_exists_unique q₁ q₂ r a b₁ b₂ n₁ n₂
        hqr₁ hqr₂ ha hb₁ hb₂ hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
    have hsingle : mixedFiber (Finset.range P) q₁ q₂ r a b₁ b₂ n₁ n₂ = {t} := by
      rw [(mixedFiberMass_progression_fourier (Finset.range P) w q₁ q₂ r a b₁ b₂
        n₁ n₂ hqr₁ hqr₂ ha hb₁ hb₂ hg.1 hg.2.1 hg.2.2.1 t hcr hc₁ hc₂).1]
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hm, hmt⟩
        exact hmt.eq_of_lt_of_lt hm ht
      · rintro rfl
        exact ⟨ht, rfl⟩
    let b : ℕ → ℂ := fun j => f ((A : ℝ) + (j : ℝ))
    let W : ZMod P → ℂ := integerIntervalResidueWeight P A K b
    let B : ZMod P → ℂ := fun ξ =>
      ∑ n ∈ sm, (w n : ℂ) * ZMod.stdAddChar (-((n : ZMod P) * ξ))
    let v : ℕ → ℂ :=
      mixedFiberFourierCoefficient sm w q₁ q₂ r a b₁ b₂ n₁ n₂
    let D : Finset ℕ := (Finset.range P).filter
      (fun h => H < |((h : ZMod P).valMinAbs : ℝ)|)
    have hdiff (ξ : ZMod P) : ‖B ξ - ZMod.dft W ξ‖ ≤ E := by
      let F : ZMod P → ℂ := fun z => ZMod.stdAddChar (-(z * ξ))
      let U : ℂ := ∑ n ∈ sm, ((w n : ℂ) - f (n : ℝ)) * F (n : ZMod P)
      let V : ℂ := ∑ j ∈ J, b j * F ((A + (j : ℤ) : ℤ) : ZMod P)
      have hb := compactProfile_nat_sampling_boundary sm w T M t₀ hT hM ψ hsupport P F
      have hd := (integerIntervalResidueWeight_spec P A K b).2.1 ξ
      rw [← hd] at hb
      change B ξ = ZMod.dft W ξ + U - V at hb
      have hU : ‖U‖ ≤ ∑ n ∈ sm, ‖(w n : ℂ) - f (n : ℝ)‖ := by
        apply norm_sum_le_of_le sm
        intro n _
        simp only [F, norm_mul, AddChar.norm_apply, mul_one, le_refl]
      have hV : ‖V‖ ≤ ∑ j ∈ J, ‖b j‖ := by
        apply norm_sum_le_of_le J
        intro j _
        simp only [F, norm_mul, AddChar.norm_apply, mul_one, le_refl]
      calc
        ‖B ξ - ZMod.dft W ξ‖ = ‖U - V‖ := by rw [hb]; congr 1; ring
        _ ≤ ‖U‖ + ‖V‖ := norm_sub_le _ _
        _ ≤ E := add_le_add hU hV
    have hcoef (h : ℕ) :
        v h = (P : ℂ)⁻¹ * B (h : ZMod P) *
          ZMod.stdAddChar ((t : ZMod P) * (h : ZMod P)) := by
      dsimp only [v, B]
      dsimp only [P] at hP hsingle ⊢
      simp only [mixedFiberFourierCoefficient, dite_eq_right hP, hsingle,
        Finset.sum_singleton]
    have hnorm (h : ℕ) :
        ‖v h‖ ≤ (P : ℝ)⁻¹ * (‖ZMod.dft W (h : ZMod P)‖ + E) := by
      rw [hcoef]
      simp only [norm_mul, norm_inv, Complex.norm_natCast, AddChar.norm_apply, mul_one]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hPR.le)
      exact (norm_le_norm_add_norm_sub' (B (h : ZMod P))
        (ZMod.dft W (h : ZMod P))).trans
          (add_le_add le_rfl (hdiff (h : ZMod P)))
    have hS : ((Finset.range P).erase 0).filter
        (fun h : ℕ => |((h : ZMod P).valMinAbs : ℝ)| ≤ H) = S := by
      ext h
      simp only [S, Finset.mem_filter, Finset.mem_erase, and_assoc, and_left_comm]
    have hD : ((Finset.range P).erase 0).filter
        (fun h : ℕ => H < |((h : ZMod P).valMinAbs : ℝ)|) = D := by
      rw [Finset.filter_erase]
      exact Finset.erase_eq_of_notMem (by simp [not_lt.mpr hH])
    have hsplit := Finset.sum_filter_add_sum_filter_not ((Finset.range P).erase 0)
      (fun h => |((h : ZMod P).valMinAbs : ℝ)| ≤ H) v
    simp only [not_le, hS, hD] at hsplit
    have hsum := (mixedFiberFourierCoefficient_zero_and_sum sm w q₁ q₂ r a b₁ b₂ n₁ n₂
      hqr₁ hqr₂ ha hb₁ hb₂).2
    have herr :
        (mixedFiberMass sm w q₁ q₂ r a b₁ b₂ n₁ n₂ : ℂ) -
            (v 0 + ∑ h ∈ S, v h) = ∑ h ∈ D, v h := by
      rw [hsum, ← Finset.add_sum_erase (Finset.range P) v
        (Finset.mem_range.mpr (NeZero.pos P)), ← hsplit]
      ring
    have htail_reindex :
        (∑ ξ ∈ (Finset.univ : Finset (ZMod P)).filter
          (fun ξ => H < |(ξ.valMinAbs : ℝ)|), ‖ZMod.dft W ξ‖) =
          ∑ h ∈ D, ‖ZMod.dft W (h : ZMod P)‖ := by
      simp only [D, Finset.sum_filter]
      simpa only [Complex.re_sum, apply_ite, Complex.ofReal_re, Complex.zero_re] using
        congrArg Complex.re (sum_zmod_eq_sum_range_natCast P (fun ξ =>
          if H < |(ξ.valMinAbs : ℝ)| then (‖ZMod.dft W ξ‖ : ℂ) else 0))
    obtain ⟨htail, hmass, _⟩ :=
      compactProfile_centered_fourier_truncation k P T L M t₀ H
        hT hL hM hH ψ hψ hsupport hbound
    have hsmall : (P : ℝ)⁻¹ * ∑ h ∈ D, ‖ZMod.dft W (h : ZMod P)‖ ≤ C := by
      rw [← htail_reindex]
      simpa only [one_div] using htail.trans hmass
    have hcard : (D.card : ℝ) ≤ (P : ℝ) := by
      exact_mod_cast (Finset.card_filter_le (Finset.range P) _).trans (Finset.card_range P).le
    rw [herr]
    calc
      ‖∑ h ∈ D, v h‖ ≤ ∑ h ∈ D, ‖v h‖ := norm_sum_le _ _
      _ ≤ ∑ h ∈ D, (P : ℝ)⁻¹ * (‖ZMod.dft W (h : ZMod P)‖ + E) :=
        Finset.sum_le_sum fun h _ => hnorm h
      _ = (P : ℝ)⁻¹ * (∑ h ∈ D, ‖ZMod.dft W (h : ZMod P)‖) +
          ((D.card : ℝ) / (P : ℝ)) * E := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ C + E := add_le_add hsmall
        (mul_le_of_le_one_left hE ((div_le_one hPR).mpr hcard))
      _ ≤ C + 2 * E := by linarith
  · rw [ite_eq_right hg, (mixedFiber_badGuard_zero sm w q₁ q₂ r a b₁ b₂ n₁ n₂ hg).2]
    have he := (mixedFiber_badGuard_zero (Finset.range P) w
      q₁ q₂ r a b₁ b₂ n₁ n₂ hg).1
    have hz (h : ℕ) :
        mixedFiberFourierCoefficient sm w q₁ q₂ r a b₁ b₂ n₁ n₂ h = 0 := by
      dsimp only [P] at hP he ⊢
      simp only [mixedFiberFourierCoefficient, dite_eq_right hP, he,
        Finset.sum_empty, mul_zero]
    simp only [Complex.ofReal_zero, hz, Finset.sum_const_zero, zero_add, sub_self,
      norm_zero, le_refl]

open Classical in
theorem mixedCorrelation_centered_smooth_truncation
    (k : ℕ) (sm : Finset ℕ) (w : ℕ → ℝ)
    (S : Finset (ℕ × ℕ)) (β : ℕ →₀ ℂ) (c : ℕ × ℕ → ℂ)
    (a b₁ b₂ : ℕ) (T L M t₀ : ℝ) (H : ℕ → ℕ → ℕ → ℝ)
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hM : 0 < M)
    (ψ : ℝ → ℂ) (hψ : ContDiff ℝ ∞ ψ)
    (hsupport : Function.support ψ ⊆ Set.Icc (-T) T)
    (hbound : ∀ t : ℝ, ‖ψ t‖ ≤ L ∧ ‖iteratedDeriv (k + 2) ψ t‖ ≤ L)
    (hS : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2)
    (hprim : ∀ p ∈ S, Nat.Coprime (a * b₁ * b₂) (p.1 * p.2))
    (hH : ∀ r ∈ S.image Prod.snd,
      ∀ p₁ ∈ S.filter (fun p => p.2 = r),
      ∀ p₂ ∈ S.filter (fun p => p.2 = r), 0 ≤ H r p₁.1 p₂.1) :
    let f : ℝ → ℂ := fun t => ψ ((t - t₀) / M)
    let A : ℤ := ⌈t₀ - T * M⌉
    let K : ℕ := (⌊t₀ + T * M⌋ + 1 - A).toNat
    let J : Finset ℕ := (Finset.range K).filter
      (fun j => A + (j : ℤ) < 0 ∨ (A + (j : ℤ)).toNat ∉ sm)
    let E : ℝ := (∑ n ∈ sm, ‖(w n : ℂ) - f (n : ℝ)‖) +
      ∑ j ∈ J, ‖f ((A : ℝ) + (j : ℝ))‖
    let P : ℕ → ℕ → ℕ → ℕ := fun r q₁ q₂ => r * Nat.lcm q₁ q₂
    let I : ℕ → ℕ → ℕ → Finset ℕ := fun r q₁ q₂ =>
      (Finset.range (P r q₁ q₂)).filter
        (fun h => h ≠ 0 ∧
          |((h : ZMod (P r q₁ q₂)).valMinAbs : ℝ)| ≤ H r q₁ q₂)
    let C : ℕ → ℕ → ℕ → ℝ := fun r q₁ q₂ =>
      (2 : ℝ) ^ (k + 4) * T * L /
        (1 + (M / (P r q₁ q₂ : ℝ)) * H r q₁ q₂) ^ k + 2 * E
    let V : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun r q₁ q₂ n₁ n₂ =>
      if n₁ = n₂ then (mixedFiberMass sm w q₁ q₂ r a b₁ b₂ n₁ n₂ : ℂ)
      else mixedFiberFourierCoefficient sm w q₁ q₂ r a b₁ b₂ n₁ n₂ 0 +
        ∑ h ∈ I r q₁ q₂,
          mixedFiberFourierCoefficient sm w q₁ q₂ r a b₁ b₂ n₁ n₂ h
    ‖mixedCorrelation sm w S β c a b₁ b₂ -
        (∑ r ∈ S.image Prod.snd,
          ∑ p₁ ∈ S.filter (fun p => p.2 = r),
            ∑ p₂ ∈ S.filter (fun p => p.2 = r),
              c p₁ * star (c p₂) *
                ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                  β n₁ * star (β n₂) * V r p₁.1 p₂.1 n₁ n₂)‖ ≤
      ∑ r ∈ S.image Prod.snd,
        ∑ p₁ ∈ S.filter (fun p => p.2 = r),
          ∑ p₂ ∈ S.filter (fun p => p.2 = r),
            ‖c p₁‖ * ‖c p₂‖ *
              ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                ‖β n₁‖ * ‖β n₂‖ *
                  if n₁ ≠ n₂ ∧ Nat.Coprime n₁ (p₁.1 * r) ∧
                      Nat.Coprime n₂ (p₂.1 * r) ∧ Nat.ModEq r n₁ n₂ ∧
                      Nat.ModEq (Nat.gcd p₁.1 p₂.1) (b₁ * n₂) (b₂ * n₁)
                  then C r p₁.1 p₂.1 else 0 := by
  intro f A K J E P I C V
  simp only [mixedCorrelation, ← Finset.sum_sub_distrib, ← mul_sub]
  apply norm_sum_le_of_le
  intro r hrS
  apply norm_sum_le_of_le
  intro p₁ hp₁
  apply norm_sum_le_of_le
  intro p₂ hp₂
  rw [norm_mul, norm_mul, norm_star]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  apply norm_sum_le_of_le
  intro n₁ _
  apply norm_sum_le_of_le
  intro n₂ _
  rw [norm_mul, norm_mul, norm_star]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  by_cases hn : n₁ = n₂
  · simp [V, hn]
  · obtain ⟨hp₁S, hp₁r⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hp₂S, hp₂r⟩ := Finset.mem_filter.mp hp₂
    obtain ⟨hq₁, hr₁, hqr₁⟩ := hS p₁ hp₁S
    obtain ⟨hq₂, _, hqr₂⟩ := hS p₂ hp₂S
    have hr : 0 < r := by simpa only [hp₁r] using hr₁
    have hqr₁' : Nat.Coprime p₁.1 r := by simpa only [hp₁r] using hqr₁
    have hqr₂' : Nat.Coprime p₂.1 r := by simpa only [hp₂r] using hqr₂
    have hab₁ : Nat.Coprime (a * b₁ * b₂) (p₁.1 * r) := by
      simpa only [hp₁r] using hprim p₁ hp₁S
    have hab₂ : Nat.Coprime (a * b₁ * b₂) (p₂.1 * r) := by
      simpa only [hp₂r] using hprim p₂ hp₂S
    let _ : NeZero p₁.1 := ⟨Nat.ne_of_gt hq₁⟩
    let _ : NeZero p₂.1 := ⟨Nat.ne_of_gt hq₂⟩
    let _ : NeZero r := ⟨Nat.ne_of_gt hr⟩
    simpa only [V, ite_eq_right hn, ne_eq, hn, not_false_eq_true, true_and] using
      mixedFiberMass_centered_smooth_truncation k sm w T L M t₀
        (H r p₁.1 p₂.1) hT hL hM (hH r hrS p₁ hp₁ p₂ hp₂)
        ψ hψ hsupport hbound p₁.1 p₂.1 r a b₁ b₂ n₁ n₂ hqr₁' hqr₂'
        hab₁.coprime_mul_right.coprime_mul_right.coprime_mul_left_right
        hab₁.coprime_mul_right.coprime_mul_left.coprime_mul_right_right
        hab₂.coprime_mul_left.coprime_mul_right_right

open Classical in
theorem centered_residue_sum_eq_signed
    (P : ℕ) [NeZero P] (H : ℝ) (hH : 0 ≤ H) (f : ℕ → ℂ) :
    let S : Finset ℕ := (Finset.range P).filter
      (fun h => h ≠ 0 ∧ |((h : ZMod P).valMinAbs : ℝ)| ≤ H)
    let J : Finset ℤ := (Finset.Icc (-⌊H⌋) ⌊H⌋).filter (fun h => h ≠ 0)
    ((∑ h ∈ S, f h) =
      ∑ h ∈ J.filter (fun h => -(P : ℤ) < 2 * h ∧ 2 * h ≤ (P : ℤ)),
        f ((h : ZMod P).val)) ∧
    (2 * H < (P : ℝ) →
      (∑ h ∈ S, f h) = ∑ h ∈ J, f ((h : ZMod P).val)) := by
  intro S J
  have hcut (z : ℤ) :
      z ∈ Finset.Icc (-⌊H⌋) ⌊H⌋ ↔ |(z : ℝ)| ≤ H := by
    rw [Finset.mem_Icc, ← abs_le, ← Int.natCast_floor_eq_floor hH, Int.abs_eq_natAbs,
      Int.ofNat_le, Nat.le_floor_iff hH, Nat.cast_natAbs, Int.cast_abs]
  have hsum : (∑ h ∈ S, f h) =
      ∑ h ∈ J.filter (fun h => -(P : ℤ) < 2 * h ∧ 2 * h ≤ (P : ℤ)),
        f ((h : ZMod P).val) := by
    refine Finset.sum_bij (fun h _ => (h : ZMod P).valMinAbs) ?_ ?_ ?_ ?_
    · intro h hh
      obtain ⟨hrange, hnz, habs⟩ := Finset.mem_filter.mp hh
      have hlt : h < P := Finset.mem_range.mp hrange
      have hzmod : (h : ZMod P) ≠ 0 :=
        (ZMod.val_ne_zero _).mp (by simpa only [ZMod.val_natCast_of_lt hlt] using hnz)
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨(hcut _).mpr habs,
          fun hz => hzmod ((ZMod.valMinAbs_eq_zero _).mp hz)⟩
      · simpa only [Set.mem_Ioc, mul_comm] using ZMod.valMinAbs_mem_Ioc (h : ZMod P)
    · intro h hh k hk heq
      have hlt : h < P := Finset.mem_range.mp (Finset.mem_filter.mp hh).1
      have hkt : k < P := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      simpa only [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast_of_lt hkt] using
        congrArg (fun x : ZMod P => x.val) (ZMod.injective_valMinAbs heq)
    · intro z hz
      obtain ⟨hzJ, hcanonical⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzrange, hznz⟩ := Finset.mem_filter.mp hzJ
      have hspec : (z : ZMod P).valMinAbs = z :=
        (ZMod.valMinAbs_spec (z : ZMod P) z).mpr
          ⟨rfl, by simpa only [Set.mem_Ioc, mul_comm] using hcanonical⟩
      refine ⟨(z : ZMod P).val, ?_, ?_⟩
      · refine Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (ZMod.val_lt (z : ZMod P)), ?_, ?_⟩
        · rw [ZMod.val_ne_zero, ne_eq, ← ZMod.valMinAbs_eq_zero (z : ZMod P), hspec]
          exact hznz
        · rw [ZMod.natCast_zmod_val, hspec]
          exact (hcut z).mp hzrange
      · rw [ZMod.natCast_zmod_val, hspec]
    · intro h hh
      congr 1
      rw [ZMod.coe_valMinAbs,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hh).1)]
  refine ⟨hsum, ?_⟩
  intro hshort
  have hfilter : J.filter (fun h => -(P : ℤ) < 2 * h ∧ 2 * h ≤ (P : ℤ)) = J := by
    apply Finset.filter_eq_self.mpr
    intro z hz
    have habs := (hcut z).mp (Finset.mem_filter.mp hz).1
    obtain ⟨hlo, hhi⟩ := abs_le.mp habs
    have hlo' : -(P : ℝ) < 2 * (z : ℝ) := by linarith
    have hhi' : 2 * (z : ℝ) ≤ (P : ℝ) := by linarith
    exact ⟨by exact_mod_cast hlo', by exact_mod_cast hhi'⟩
  rw [hsum, hfilter]

theorem mixedPeriod_dyadic_common_cutoff
    (q₁ q₂ r : ℕ) [NeZero q₁] [NeZero q₂] [NeZero r]
    (Q R x ε M : ℝ) (hQ : 0 < Q) (hR : 0 < R)
    (hx : 1 ≤ x) (hM : 0 < M)
    (hq₁ : Q ≤ (q₁ : ℝ) ∧ (q₁ : ℝ) ≤ 2 * Q)
    (hq₂ : Q ≤ (q₂ : ℝ) ∧ (q₂ : ℝ) ≤ 2 * Q)
    (hr : R ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2 * R) :
    let g : ℕ := Nat.gcd q₁ q₂
    let P : ℕ := r * Nat.lcm q₁ q₂
    let H : ℝ := x ^ ε * R * Q ^ 2 / ((g : ℝ) * M)
    ((P : ℝ) = (r : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) / (g : ℝ)) ∧
    (R * Q ^ 2 / (g : ℝ) ≤ (P : ℝ)) ∧
    ((P : ℝ) ≤ 8 * R * Q ^ 2 / (g : ℝ)) ∧
    (x ^ ε / 8 ≤ (M / (P : ℝ)) * H) ∧
    (2 * x ^ ε < M → 2 * H < (P : ℝ)) ∧
    (∀ (k : ℕ) (T L : ℝ), 0 ≤ T → 0 ≤ L →
      (2 : ℝ) ^ (k + 4) * T * L / (1 + (M / (P : ℝ)) * H) ^ k ≤
        (2 : ℝ) ^ (4 * k + 4) * T * L * x ^ (-((k : ℝ) * ε))) := by
  intro g P H
  have hg : 0 < (g : ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_left q₂ (NeZero.pos q₁)
  have hPpos : 0 < (P : ℝ) := by
    exact_mod_cast Nat.mul_pos (NeZero.pos r)
      (Nat.lcm_pos (NeZero.pos q₁) (NeZero.pos q₂))
  have hP : (P : ℝ) = (r : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) / (g : ℝ) := by
    apply (eq_div_iff hg.ne').2
    exact_mod_cast (show P * g = r * q₁ * q₂ by
      simp only [P, g, Nat.mul_assoc, Nat.lcm_mul_gcd])
  have hlo : R * Q ^ 2 ≤ (r : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) := by
    calc
      R * Q ^ 2 = R * Q * Q := by ring
      _ ≤ (r : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) :=
        mul_le_mul
          (mul_le_mul hr.1 hq₁.1 hQ.le (Nat.cast_nonneg r))
          hq₂.1 hQ.le (mul_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg q₁))
  have hhi : (r : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) ≤ 8 * R * Q ^ 2 := by
    calc
      (r : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) ≤ (2 * R) * (2 * Q) * (2 * Q) :=
        mul_le_mul
          (mul_le_mul hr.2 hq₁.2 (Nat.cast_nonneg q₁) (by positivity))
          hq₂.2 (Nat.cast_nonneg q₂) (by positivity)
      _ = 8 * R * Q ^ 2 := by ring
  have hPlow : R * Q ^ 2 / (g : ℝ) ≤ (P : ℝ) := by
    simpa only [hP] using div_le_div_of_nonneg_right hlo hg.le
  have hPupper : (P : ℝ) ≤ 8 * R * Q ^ 2 / (g : ℝ) := by
    simpa only [hP] using div_le_div_of_nonneg_right hhi hg.le
  let D : ℝ := R * Q ^ 2 / (g : ℝ)
  let X : ℝ := x ^ ε
  have hD : 0 < D := by
    dsimp only [D]
    positivity
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hX : 0 < X := Real.rpow_pos_of_pos hxpos ε
  have hDupper : (P : ℝ) ≤ 8 * D := by
    simpa only [D, mul_div_assoc, mul_assoc] using hPupper
  have hH : H = X * D / M := by
    dsimp only [H, X, D]
    field_simp [hg.ne', hM.ne']
  have hscale : (M / (P : ℝ)) * H = X * D / (P : ℝ) := by
    rw [hH]
    field_simp [hM.ne', hPpos.ne']
  have hcut : X / 8 ≤ (M / (P : ℝ)) * H := by
    rw [hscale]
    apply (div_le_div_iff₀ (by norm_num : 0 < (8 : ℝ)) hPpos).2
    nlinarith [mul_le_mul_of_nonneg_left hDupper hX.le]
  refine ⟨hP, hPlow, hPupper, hcut, ?_, ?_⟩
  · intro hshort
    calc
      2 * H = (2 * X / M) * D := by rw [hH]; ring
      _ < D := by
        simpa only [one_mul] using
          mul_lt_mul_of_pos_right ((div_lt_one hM).2 hshort) hD
      _ ≤ (P : ℝ) := hPlow
  · intro k T L hT hL
    have hbase : 0 < X / 8 := div_pos hX (by norm_num)
    have hden : (X / 8) ^ k ≤ (1 + (M / (P : ℝ)) * H) ^ k :=
      pow_le_pow_left₀ hbase.le (by linarith only [hcut]) k
    have hconstant : (2 : ℝ) ^ (k + 4) * (8 : ℝ) ^ k =
        (2 : ℝ) ^ (4 * k + 4) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul, ← pow_add]
      congr 1
      omega
    have hXpow : (X ^ k)⁻¹ = x ^ (-((k : ℝ) * ε)) := by
      dsimp only [X]
      rw [Real.rpow_neg hxpos.le, mul_comm (k : ℝ) ε,
        Real.rpow_mul_natCast hxpos.le ε k]
    calc
      (2 : ℝ) ^ (k + 4) * T * L / (1 + (M / (P : ℝ)) * H) ^ k ≤
          (2 : ℝ) ^ (k + 4) * T * L / (X / 8) ^ k :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hbase k) hden
      _ = ((2 : ℝ) ^ (k + 4) * (8 : ℝ) ^ k) * T * L * (X ^ k)⁻¹ := by
        rw [div_pow, div_div_eq_mul_div, div_eq_mul_inv]
        ring
      _ = (2 : ℝ) ^ (4 * k + 4) * T * L * x ^ (-((k : ℝ) * ε)) := by
        rw [hconstant, hXpow]

open Classical in
theorem positiveCompactProfile_nat_boundary_error_zero
    (c₀ T M : ℝ) (hc₀ : 0 < c₀) (hcT : c₀ ≤ T) (hM : 0 < M)
    (ψ : ℝ → ℝ) (hsupport : Function.support ψ ⊆ Set.Icc c₀ T) :
    let sm : Finset ℕ := Finset.Icc 1 ⌊T * M⌋₊
    let w : ℕ → ℝ := fun n => ψ ((n : ℝ) / M)
    let f : ℝ → ℂ := fun t => (ψ (t / M) : ℂ)
    let A : ℤ := ⌈-T * M⌉
    let K : ℕ := (⌊T * M⌋ + 1 - A).toNat
    let J : Finset ℕ := (Finset.range K).filter
      (fun j => A + (j : ℤ) < 0 ∨ (A + (j : ℤ)).toNat ∉ sm)
    (∑ n ∈ sm, ‖(w n : ℂ) - f (n : ℝ)‖) +
      (∑ j ∈ J, ‖f ((A : ℝ) + (j : ℝ))‖) = 0 := by
  intro sm w f A K J
  simp only [w, f, sub_self, norm_zero, Finset.sum_const_zero, zero_add]
  apply Finset.sum_eq_zero
  intro j hj
  have hbad : ¬ (0 ≤ A + (j : ℤ) ∧ (A + (j : ℤ)).toNat ∈ sm) := by
    simpa only [not_and_or, not_le] using (Finset.mem_filter.mp hj).2
  have hs := positiveCompactProfile_complete_nat_sampling
    c₀ T M hc₀ hcT hM ψ hsupport (A + (j : ℤ))
  rw [ite_eq_right hbad] at hs
  simpa only [Int.cast_add, Int.cast_natCast, norm_zero] using congrArg norm hs.symm
end

-- PrimeGaps186.lean 78414 .. 78615
theorem sourcePhase_sample_transform
    (c T M : ℝ) (hc : 0 < c) (hcT : c ≤ T) (hM : 0 < M)
    (ψ : ℝ → ℝ) (hsupport : Function.support ψ ⊆ Set.Icc c T)
    (P : ℕ) [NeZero P] (h : ℤ) :
    (∑ m ∈ Finset.Icc 1 ⌊T * M⌋₊,
      (ψ ((m : ℝ) / M) : ℂ) *
        ZMod.stdAddChar (-((m : ZMod P) * (h : ZMod P)))) =
      ∑' t : ℤ, (ψ ((t : ℝ) / M) : ℂ) *
        (Real.fourierChar (-((t : ℝ) * (h : ℝ) / (P : ℝ))) : ℂ) := by
  classical
  let sm : Finset ℕ := Finset.Icc 1 ⌊T * M⌋₊
  let g : ℤ → ℂ := fun t => (ψ ((t : ℝ) / M) : ℂ) *
    (Real.fourierChar (-((t : ℝ) * (h : ℝ) / (P : ℝ))) : ℂ)
  have hchar (t : ℤ) :
      ZMod.stdAddChar (-((t : ZMod P) * (h : ZMod P))) =
        (Real.fourierChar (-((t : ℝ) * (h : ℝ) / (P : ℝ))) : ℂ) := by
    rw [show -((t : ZMod P) * (h : ZMod P)) =
      ((-(t * h) : ℤ) : ZMod P) by simp,
      ZMod.stdAddChar_coe, Real.fourierChar_apply]
    congr 1
    push_cast
    ring
  have hsum : (∑' t : ℤ, g t) =
      ∑ t ∈ sm.map (Nat.castEmbedding (R := ℤ)), g t := by
    apply tsum_eq_sum
    intro t ht
    have hbad : ¬ (0 ≤ t ∧ t.toNat ∈ sm) := by
      intro hgood
      apply ht
      exact Finset.mem_map.mpr ⟨t.toNat, hgood.2, by
        simpa only [Nat.castEmbedding_apply] using Int.toNat_of_nonneg hgood.1⟩
    have hs :
        (if 0 ≤ t ∧ t.toNat ∈ sm then (ψ ((t.toNat : ℝ) / M) : ℂ) else 0) =
          (ψ ((t : ℝ) / M) : ℂ) :=
      positiveCompactProfile_complete_nat_sampling c T M hc hcT hM ψ hsupport t
    rw [ite_eq_right hbad] at hs
    dsimp only [g]
    rw [← hs, zero_mul]
  calc
    _ = ∑ m ∈ sm, g (m : ℤ) := by
      apply Finset.sum_congr rfl
      intro m _
      simpa only [g, Int.cast_natCast] using
        congrArg (fun z : ℂ => (ψ ((m : ℝ) / M) : ℂ) * z) (hchar (m : ℤ))
    _ = ∑ t ∈ sm.map (Nat.castEmbedding (R := ℤ)), g t :=
      (Finset.sum_map sm (Nat.castEmbedding (R := ℤ)) g).symm
    _ = _ := hsum.symm

open Classical in
theorem mixedFiberFourierCoefficient_sourcePhiTheta
    (c T M : ℝ) (hc : 0 < c) (hcT : c ≤ T) (hM : 0 < M)
    (ψ : ℝ → ℝ) (hsupport : Function.support ψ ⊆ Set.Icc c T)
    (r q₀ u₁ v q₂ a b₁ b₂ n₁ n₂ : ℕ)
    [NeZero r] [NeZero q₀] [NeZero u₁] [NeZero v] [NeZero q₂]
    (hsq : Squarefree (r * q₀ * u₁ * v * q₂))
    (hprim : Nat.Coprime (r * q₀ * u₁ * v * q₂) (a * b₁ * b₂))
    (ℓ h : ℤ) (hshift : (n₂ : ℤ) = (n₁ : ℤ) + ℓ * (r : ℤ)) :
    let sm : Finset ℕ := Finset.Icc 1 ⌊T * M⌋₊
    let w : ℕ → ℝ := fun n => ψ ((n : ℝ) / M)
    let P : ℕ := r * q₀ * u₁ * v * q₂
    let Φ : ℂ := (M : ℂ)⁻¹ *
      ∑' t : ℤ, (ψ ((t : ℝ) / M) : ℂ) *
        (Real.fourierChar (-((t : ℝ) * (h : ℝ) / (P : ℝ))) : ℂ)
    let C : ℂ := if Nat.Coprime (n₁ * n₂) q₀ ∧
        (b₁ : ZMod q₀) * (n₁ : ZMod q₀)⁻¹ =
          (b₂ : ZMod q₀) * (n₂ : ZMod q₀)⁻¹ then 1 else 0
    let Θ : ℂ :=
      reciprocalUnitPhase r
        ((a : ZMod r) * (h : ZMod r))
        ((n₁ : ZMod r) * ((q₀ * u₁ * v * q₂ : ℕ) : ZMod r)) *
      reciprocalUnitPhase (q₀ * u₁ * v)
        ((b₁ : ZMod (q₀ * u₁ * v)) * (h : ZMod (q₀ * u₁ * v)))
        ((n₁ : ZMod (q₀ * u₁ * v)) * ((r * q₂ : ℕ) : ZMod (q₀ * u₁ * v))) *
      reciprocalUnitPhase q₂
        ((b₂ : ZMod q₂) * (h : ZMod q₂))
        ((n₂ : ZMod q₂) * ((r * q₀ * u₁ * v : ℕ) : ZMod q₂))
    mixedFiberFourierCoefficient sm w (q₀ * u₁ * v) (q₀ * q₂)
      r a b₁ b₂ n₁ n₂ ((h : ZMod P).val) =
      ((M : ℂ) / (P : ℂ)) * C * Φ * Θ := by
  extract_lets sm w P Φ C Θ
  let U : ℕ := q₀ * u₁ * v
  have hsq' : Squarefree (r * (U * q₂)) := by
    simpa only [U, Nat.mul_assoc] using hsq
  have hru : Nat.Coprime r (U * q₂) := Nat.coprime_of_squarefree_mul hsq'
  have huv : Nat.Coprime U q₂ := Nat.coprime_of_squarefree_mul hsq'.of_mul_right
  have hrU : Nat.Coprime r U := hru.coprime_mul_right_right
  have hrV : Nat.Coprime r q₂ := hru.coprime_mul_left_right
  have hq₀U : q₀ ∣ U := ⟨u₁ * v, by simp only [U, Nat.mul_assoc]⟩
  have hrq₀ : Nat.Coprime r q₀ := hrU.of_dvd_right hq₀U
  have hmod := sourcePhase_moduli_and_guard r q₀ u₁ v q₂ b₁ b₂ n₁ n₂ hsq ℓ hshift
  have hperiod : r * Nat.lcm U (q₀ * q₂) = P := hmod.2.1
  have ha : Nat.Coprime a r := by
    have hd : r ∣ P := ⟨q₀ * u₁ * v * q₂, by simp only [P, Nat.mul_assoc]⟩
    exact (hprim.of_dvd_left hd).coprime_mul_right_right.coprime_mul_right_right.symm
  have hb₁ : Nat.Coprime b₁ U := by
    have hd : U ∣ P := ⟨r * q₂, by dsimp only [P, U]; ac_rfl⟩
    exact (hprim.of_dvd_left hd).coprime_mul_right_right.coprime_mul_left_right.symm
  have hb₂ : Nat.Coprime b₂ (q₀ * q₂) := by
    have hd : q₀ * q₂ ∣ P := ⟨r * u₁ * v, by dsimp only [P]; ac_rfl⟩
    exact (hprim.of_dvd_left hd).coprime_mul_left_right.symm
  have hΘ : Θ =
      reciprocalUnitPhase r ((a : ZMod r) * (h : ZMod r))
        ((n₁ : ZMod r) * ((U * q₂ : ℕ) : ZMod r)) *
      reciprocalUnitPhase U ((b₁ : ZMod U) * (h : ZMod U))
        ((n₁ : ZMod U) * ((r * q₂ : ℕ) : ZMod U)) *
      reciprocalUnitPhase q₂ ((b₂ : ZMod q₂) * (h : ZMod q₂))
        ((n₂ : ZMod q₂) * ((r * U : ℕ) : ZMod q₂)) := by
    simp only [Θ, U, Nat.mul_assoc]
  have hcomplete :
      (∑ t ∈ mixedFiber (Finset.range P) U (q₀ * q₂) r a b₁ b₂ n₁ n₂,
        ZMod.stdAddChar ((t : ZMod P) * (h : ZMod P))) = C * Θ := by
    by_cases hg : Nat.Coprime n₁ (U * r) ∧
        Nat.Coprime n₂ ((q₀ * q₂) * r) ∧ Nat.ModEq r n₁ n₂ ∧
        Nat.ModEq (Nat.gcd U (q₀ * q₂)) (b₁ * n₂) (b₂ * n₁)
    · obtain ⟨t, hf, htr, htU, htV⟩ := sourcePhase_fiber_singleton
        U (q₀ * q₂) r a b₁ b₂ n₁ n₂ hrU.symm
        (hrq₀.mul_right hrV).symm ha hb₁ hb₂
        hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
      rw [hperiod] at hf
      rw [hf, Finset.sum_singleton]
      have hsrc := hmod.2.2.mp hg
      have hn₁r : Nat.Coprime n₁ r := hg.1.coprime_mul_left_right
      have hn₁U : Nat.Coprime n₁ U := hg.1.coprime_mul_right_right
      have hn₂V : Nat.Coprime n₂ q₂ :=
        hg.2.1.coprime_mul_right_right.coprime_mul_left_right
      have hn₁q₀ : Nat.Coprime n₁ q₀ := hn₁U.of_dvd_right hq₀U
      have hn₂q₀ : Nat.Coprime n₂ q₀ :=
        hg.2.1.coprime_mul_right_right.coprime_mul_right_right
      have hC : C = 1 := ite_eq_left ⟨hn₁q₀.mul_left hn₂q₀, hsrc.2.2⟩
      rw [hC, one_mul]
      have htriple := sourcePhase_stdAddChar_three
        r U q₂ hru huv ((t : ℤ) * h)
      rw [ZMod.stdAddChar_coe] at htriple
      have htriple' :
          ZMod.stdAddChar ((t : ZMod P) * (h : ZMod P)) =
            ZMod.stdAddChar (((U * q₂ : ℕ) : ZMod r)⁻¹ *
              ((t : ZMod r) * (h : ZMod r))) *
            ZMod.stdAddChar (((r * q₂ : ℕ) : ZMod U)⁻¹ *
              ((t : ZMod U) * (h : ZMod U))) *
            ZMod.stdAddChar (((r * U : ℕ) : ZMod q₂)⁻¹ *
              ((t : ZMod q₂) * (h : ZMod q₂))) := by
        have hcast : (t : ZMod P) * (h : ZMod P) =
            (((t : ℤ) * h : ℤ) : ZMod P) := by
          simp only [Int.cast_mul, Int.cast_natCast]
        rw [hcast, ZMod.stdAddChar_coe]
        simpa only [P, U, Nat.mul_assoc, Int.cast_mul, Int.cast_natCast] using htriple
      rw [htriple',
        sourcePhase_character_reciprocal r t n₁ a (U * q₂) h hn₁r hru.symm htr,
        sourcePhase_character_reciprocal U t n₁ b₁ (r * q₂) h hn₁U
          (hrU.mul_left huv.symm) htU,
        sourcePhase_character_reciprocal q₂ t n₂ b₂ (r * U) h hn₂V
          (hrV.mul_left huv) (htV.of_dvd (dvd_mul_left q₂ q₀))]
      simp only [Θ, U, Nat.mul_assoc]
    · have hf := (mixedFiber_badGuard_zero (Finset.range P) w
        U (q₀ * q₂) r a b₁ b₂ n₁ n₂ hg).1
      rw [hf, Finset.sum_empty]
      by_cases hC : Nat.Coprime (n₁ * n₂) q₀ ∧
          (b₁ : ZMod q₀) * (n₁ : ZMod q₀)⁻¹ =
            (b₂ : ZMod q₀) * (n₂ : ZMod q₀)⁻¹
      · have hC1 : C = 1 := ite_eq_left hC
        rw [hC1, one_mul, hΘ]
        by_cases hur : IsUnit ((n₁ : ZMod r) * ((U * q₂ : ℕ) : ZMod r))
        · by_cases huU : IsUnit ((n₁ : ZMod U) * ((r * q₂ : ℕ) : ZMod U))
          · by_cases huV : IsUnit ((n₂ : ZMod q₂) * ((r * U : ℕ) : ZMod q₂))
            · have hn₁r : Nat.Coprime n₁ r :=
                (ZMod.isUnit_iff_coprime n₁ r).mp (isUnit_of_mul_isUnit_left hur)
              have hn₁U : Nat.Coprime n₁ U :=
                (ZMod.isUnit_iff_coprime n₁ U).mp (isUnit_of_mul_isUnit_left huU)
              have hn₂V : Nat.Coprime n₂ q₂ :=
                (ZMod.isUnit_iff_coprime n₂ q₂).mp (isUnit_of_mul_isUnit_left huV)
              exfalso
              apply hg
              apply hmod.2.2.mpr
              refine ⟨?_, hC.1.coprime_mul_left.mul_right hn₂V, hC.2⟩
              simpa only [U, Nat.mul_assoc] using hn₁r.mul_right hn₁U
            · simp only [reciprocalUnitPhase, ite_eq_right huV, mul_zero]
          · simp only [reciprocalUnitPhase, ite_eq_right huU,
              mul_zero, zero_mul]
        · simp only [reciprocalUnitPhase, ite_eq_right hur, zero_mul]
      · have hC0 : C = 0 := ite_eq_right hC
        rw [hC0, zero_mul]
  have hsample :
      (∑ m ∈ sm, (w m : ℂ) *
        ZMod.stdAddChar (-((m : ZMod P) * (h : ZMod P)))) = (M : ℂ) * Φ := by
    simpa only [Φ, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hM.ne')] using
      sourcePhase_sample_transform c T M hc hcT hM ψ hsupport P h
  change mixedFiberFourierCoefficient sm w U (q₀ * q₂)
    r a b₁ b₂ n₁ n₂ ((h : ZMod P).val) = _
  have hform (Q : ℕ) [NeZero Q] (hQ : r * Nat.lcm U (q₀ * q₂) = Q) :
      mixedFiberFourierCoefficient sm w U (q₀ * q₂)
          r a b₁ b₂ n₁ n₂ ((h : ZMod Q).val) =
        (Q : ℂ)⁻¹ *
          (∑ m ∈ sm, (w m : ℂ) *
            ZMod.stdAddChar (-((m : ZMod Q) * (h : ZMod Q)))) *
          ∑ t ∈ mixedFiber (Finset.range Q) U (q₀ * q₂) r a b₁ b₂ n₁ n₂,
            ZMod.stdAddChar ((t : ZMod Q) * (h : ZMod Q)) := by
    subst Q
    simp only [mixedFiberFourierCoefficient,
      dite_eq_right (NeZero.ne (r * Nat.lcm U (q₀ * q₂))), ZMod.natCast_zmod_val]
  rw [hform P hperiod, hcomplete, hsample]
  simp only [div_eq_mul_inv]
  ac_rfl

-- PrimeGaps186.lean 78696 .. 78948
open Classical in
theorem mixedFourier_offDiagonal_gcd_shift_factorization
    (sm : Finset ℕ) (w : ℕ → ℝ) (S : Finset (ℕ × ℕ))
    (β : ℕ →₀ ℂ) (c : ℕ × ℕ → ℂ) (a b₁ b₂ : ℕ)
    (J : ℕ → Finset ℤ) (u : ℕ → ℕ → ℕ)
    (hS : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Squarefree (p.1 * p.2))
    (hprim : ∀ p ∈ S, Nat.Coprime (a * b₁ * b₂) (p.1 * p.2))
    (hu : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁.2 = p₂.2 →
      let g := Nat.gcd p₁.1 p₂.1
      0 < u g (p₁.1 / g) ∧ u g (p₁.1 / g) ∣ p₁.1 / g) :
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
    (∀ g ∈ G, 0 < g ∧ ∀ t ∈ 𝒜 g,
      0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
      (g * t.2.1 * t.2.2.1, t.1) ∈ S ∧ (g * t.2.2.2, t.1) ∈ S ∧
      Nat.gcd (g * t.2.1 * t.2.2.1) (g * t.2.2.2) = g ∧
      t.1 * Nat.lcm (g * t.2.1 * t.2.2.1) (g * t.2.2.2) =
        t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2 ∧
      Squarefree (t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2) ∧
      Nat.Coprime (t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2) (a * b₁ * b₂)) ∧
    (∀ r ∈ S.image Prod.snd, ∀ ℓ ∈ L r,
      ℓ ≠ 0 ∧ ∃ n ∈ γ.support, n + ℓ * (r : ℤ) ∈ γ.support) ∧
    (∀ A N : ℕ, β.support ⊆ Finset.Icc A (A + N) →
      ∀ r ∈ S.image Prod.snd, ∀ ℓ ∈ L r, ℓ.natAbs * r ≤ N) ∧
    ((∑ r ∈ S.image Prod.snd,
        ∑ p₁ ∈ S.filter (fun p => p.2 = r),
          ∑ p₂ ∈ S.filter (fun p => p.2 = r),
            c p₁ * star (c p₂) *
              ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                if n₁ = n₂ then 0 else
                  β n₁ * star (β n₂) *
                    ∑ h ∈ J (Nat.gcd p₁.1 p₂.1),
                      mixedFiberFourierCoefficient sm w p₁.1 p₂.1 r a b₁ b₂ n₁ n₂
                        ((h : ZMod (r * Nat.lcm p₁.1 p₂.1)).val)) =
      ∑ g ∈ G, ∑ t ∈ 𝒜 g,
        c (g * t.2.1 * t.2.2.1, t.1) * star (c (g * t.2.2.2, t.1)) *
          ∑ ℓ ∈ L t.1,
            ∑ n ∈ γ.support.filter (fun n => n + ℓ * (t.1 : ℤ) ∈ γ.support),
              γ n * star (γ (n + ℓ * (t.1 : ℤ))) *
                ∑ h ∈ J g,
                  mixedFiberFourierCoefficient sm w
                    (g * t.2.1 * t.2.2.1) (g * t.2.2.2) t.1 a b₁ b₂
                    n.toNat (n + ℓ * (t.1 : ℤ)).toNat
                    ((h : ZMod (t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2)).val)) := by
  intro Ω G 𝒜 γ L
  have hpos : ∀ r ∈ S.image Prod.snd, 0 < r :=
    Finset.forall_mem_image.mpr (fun p hp => (hS p hp).2.1)
  have hmeta : ∀ g ∈ G, 0 < g ∧ ∀ t ∈ 𝒜 g,
      0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
      (g * t.2.1 * t.2.2.1, t.1) ∈ S ∧ (g * t.2.2.2, t.1) ∈ S ∧
      Nat.gcd (g * t.2.1 * t.2.2.1) (g * t.2.2.2) = g ∧
      t.1 * Nat.lcm (g * t.2.1 * t.2.2.1) (g * t.2.2.2) =
        t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2 ∧
      Squarefree (t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2) ∧
      Nat.Coprime (t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2) (a * b₁ * b₂) := by
    intro g hg
    obtain ⟨p, hp, hpg⟩ := Finset.mem_image.mp hg
    have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    refine ⟨hpg ▸ Nat.gcd_pos_of_pos_left p.2.1 (hS p.1 hp'.1).1, ?_⟩
    intro t ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    have hqg := (Finset.mem_filter.mp hq).2
    have hqΩ := Finset.mem_filter.mp (Finset.mem_filter.mp hq).1
    have hqS := Finset.mem_product.mp hqΩ.1
    have huq := hu q.1 hqS.1 q.2 hqS.2 hqΩ.2
    have hf := sourceAssembly_gcd_factorization q.1.1 q.2.1 q.1.2
      (u (Nat.gcd q.1.1 q.2.1) (q.1.1 / Nat.gcd q.1.1 q.2.1)) (a * b₁ * b₂)
      (hS q.1 hqS.1).1 (hS q.2 hqS.2).1 (hS q.1 hqS.1).2.1
      (hS q.1 hqS.1).2.2 (by simpa only [hqΩ.2] using (hS q.2 hqS.2).2.2)
      (hprim q.1 hqS.1) (by simpa only [hqΩ.2] using hprim q.2 hqS.2) huq
    simp only [hqg] at hf huq
    rcases hf with ⟨_, hv, hk₂, hrec₁, hrec₂, hperiod, hsq, hprimitive⟩
    refine ⟨(hS q.1 hqS.1).2.1, huq.1, hv, hk₂, ?_, ?_, ?_, ?_, hsq, hprimitive⟩
    · simpa only [hrec₁] using hqS.1
    · simpa only [hrec₂, hqΩ.2] using hqS.2
    · simpa only [hrec₁, hrec₂] using hqg
    · simpa only [hrec₁, hrec₂] using hperiod
  refine ⟨hmeta, ?_, ?_, ?_⟩
  · intro r hr
    exact (sourceAssembly_signed_support_reindex β r (hpos r hr)
      (fun _ _ => 0) (by simp)).1
  · intro A N hβ r hr
    exact (sourceAssembly_signed_support_reindex β r (hpos r hr)
      (fun _ _ => 0) (by simp)).2.1 A N hβ
  · let K : ℕ → (ℕ × ℕ) → (ℕ × ℕ) → ℂ := fun r p₁ p₂ =>
      c p₁ * star (c p₂) *
        ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
          if n₁ = n₂ then 0 else β n₁ * star (β n₂) *
            ∑ h ∈ J (Nat.gcd p₁.1 p₂.1),
              mixedFiberFourierCoefficient sm w p₁.1 p₂.1 r a b₁ b₂ n₁ n₂
                ((h : ZMod (r * Nat.lcm p₁.1 p₂.1)).val)
    refine (sourceAssembly_ordered_gcd_sum S u K
      (fun p₁ hp₁ p₂ hp₂ heq => (hu p₁ hp₁ p₂ hp₂ heq).2)).trans ?_
    apply Finset.sum_congr rfl
    intro g hg
    apply Finset.sum_congr rfl
    intro t ht
    rcases (hmeta g hg).2 t ht with ⟨hrt, _, _, _, _, _, hgd, hper, _, _⟩
    dsimp only [K]
    rw [hgd, hper]
    congr 1
    let F : ℕ → ℕ → ℂ := fun n₁ n₂ =>
      ∑ h ∈ J g,
        mixedFiberFourierCoefficient sm w
          (g * t.2.1 * t.2.2.1) (g * t.2.2.2) t.1 a b₁ b₂ n₁ n₂
          ((h : ZMod (t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2)).val)
    have hF : ∀ n₁ ∈ β.support, ∀ n₂ ∈ β.support,
        ¬ Nat.ModEq t.1 n₁ n₂ → F n₁ n₂ = 0 := by
      intro n₁ _ n₂ _ hbad
      have he := (mixedFiber_badGuard_zero
        (Finset.range (t.1 * Nat.lcm (g * t.2.1 * t.2.2.1) (g * t.2.2.2))) w
        (g * t.2.1 * t.2.2.1) (g * t.2.2.2) t.1 a b₁ b₂ n₁ n₂
        (by intro hguard; exact hbad hguard.2.2.1)).1
      dsimp only [F, mixedFiberFourierCoefficient]
      simp [he]
    exact (sourceAssembly_signed_support_reindex β t.1 hrt F hF).2.2

open Classical in
theorem factoredMixedFourier_sourcePhiTheta
    (cM TM M : ℝ) (hcM : 0 < cM) (hcMT : cM ≤ TM) (hM : 0 < M)
    (ψM : ℝ → ℝ) (hsupport : Function.support ψM ⊆ Set.Icc cM TM)
    (𝒜 : Finset (ℕ × ℕ × ℕ × ℕ)) (β : ℕ →₀ ℂ)
    (c : ℕ × ℕ → ℂ) (q₀ a b₁ b₂ : ℕ) [NeZero q₀]
    (ℓ : ℤ) (J : Finset ℤ)
    (h𝒜 : ∀ t ∈ 𝒜,
      0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
      Squarefree (t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2) ∧
      Nat.Coprime (t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2) (a * b₁ * b₂)) :
    let sm : Finset ℕ := Finset.Icc 1 ⌊TM * M⌋₊
    let w : ℕ → ℝ := fun n => ψM ((n : ℝ) / M)
    let γ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
    let P : (ℕ × ℕ × ℕ × ℕ) → ℕ := fun t =>
      t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2
    (∑ t ∈ 𝒜,
      c (q₀ * t.2.1 * t.2.2.1, t.1) * star (c (q₀ * t.2.2.2, t.1)) *
        ∑ n ∈ γ.support.filter (fun n => n + ℓ * (t.1 : ℤ) ∈ γ.support),
          γ n * star (γ (n + ℓ * (t.1 : ℤ))) *
            ∑ h ∈ J,
              mixedFiberFourierCoefficient sm w
                (q₀ * t.2.1 * t.2.2.1) (q₀ * t.2.2.2) t.1 a b₁ b₂
                n.toNat (n + ℓ * (t.1 : ℤ)).toNat ((h : ZMod (P t)).val)) =
      ∑ t ∈ 𝒜,
        c (q₀ * t.2.1 * t.2.2.1, t.1) * star (c (q₀ * t.2.2.2, t.1)) *
          ((M : ℂ) / (P t : ℂ)) *
            ∑ n ∈ γ.support.filter (fun n =>
              Int.gcd n ((t.1 * q₀ * t.2.1 * t.2.2.1 : ℕ) : ℤ) = 1 ∧
              Int.gcd (n + ℓ * (t.1 : ℤ)) ((q₀ * t.2.2.2 : ℕ) : ℤ) = 1),
              γ n * star (γ (n + ℓ * (t.1 : ℤ))) *
                (sourceCompatibility t.1 q₀ b₁ b₂ ℓ n : ℂ) *
                  ∑ h ∈ J, sourcePhi ψM M (P t) h *
                    sourceTheta t.1 q₀ t.2.1 t.2.2.1 t.2.2.2 a b₁ b₂ ℓ n h := by
  extract_lets sm w γ P
  have hγcast (n : ℤ) (hn : n ∈ γ.support) : ((n.toNat : ℕ) : ℤ) = n := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hn
    simp
  have hcastZ (m : ℕ) (z : ℤ) (hz : ((z.toNat : ℕ) : ℤ) = z) :
      (z.toNat : ZMod m) = (z : ZMod m) := by
    conv_rhs => rw [← hz, Int.cast_natCast]
  have hgcdcast (z : ℤ) (hz : ((z.toNat : ℕ) : ℤ) = z) (m : ℕ) :
      Int.gcd z (m : ℤ) = 1 ↔ Nat.Coprime z.toNat m := by
    conv_lhs => rw [← hz, Int.gcd_natCast_natCast]
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨hr, hu, hv, hq₂, hsq, hprim⟩ := h𝒜 t ht
  let : NeZero t.1 := NeZero.of_gt hr
  let : NeZero t.2.1 := NeZero.of_gt hu
  let : NeZero t.2.2.1 := NeZero.of_gt hv
  let : NeZero t.2.2.2 := NeZero.of_gt hq₂
  have hp : t.1 ≠ 0 ∧ q₀ * t.2.1 * t.2.2.1 ≠ 0 ∧ t.2.2.2 ≠ 0 :=
    ⟨NeZero.ne _, NeZero.ne _, NeZero.ne _⟩
  let ρ : ℂ := (M : ℂ) / (P t : ℂ)
  let good : ℤ → Prop := fun n =>
    Int.gcd n ((t.1 * q₀ * t.2.1 * t.2.2.1 : ℕ) : ℤ) = 1 ∧
      Int.gcd (n + ℓ * (t.1 : ℤ)) ((q₀ * t.2.2.2 : ℕ) : ℤ) = 1
  let leftTerm : ℤ → ℂ := fun n =>
    γ n * star (γ (n + ℓ * (t.1 : ℤ))) *
      ∑ h ∈ J, mixedFiberFourierCoefficient sm w
        (q₀ * t.2.1 * t.2.2.1) (q₀ * t.2.2.2) t.1 a b₁ b₂
        n.toNat (n + ℓ * (t.1 : ℤ)).toNat ((h : ZMod (P t)).val)
  let rightTerm : ℤ → ℂ := fun n =>
    γ n * star (γ (n + ℓ * (t.1 : ℤ))) *
      (sourceCompatibility t.1 q₀ b₁ b₂ ℓ n : ℂ) *
        ∑ h ∈ J, sourcePhi ψM M (P t) h *
          sourceTheta t.1 q₀ t.2.1 t.2.2.1 t.2.2.2 a b₁ b₂ ℓ n h
  have hphase (n : ℤ) (hn : n ∈ γ.support)
      (hn₂ : n + ℓ * (t.1 : ℤ) ∈ γ.support) (h : ℤ) :
      mixedFiberFourierCoefficient sm w
        (q₀ * t.2.1 * t.2.2.1) (q₀ * t.2.2.2) t.1 a b₁ b₂
        n.toNat (n + ℓ * (t.1 : ℤ)).toNat ((h : ZMod (P t)).val) =
      ρ * (sourceCompatibility t.1 q₀ b₁ b₂ ℓ n : ℂ) *
        sourcePhi ψM M (P t) h *
          sourceTheta t.1 q₀ t.2.1 t.2.2.1 t.2.2.2 a b₁ b₂ ℓ n h := by
    have hncast := hγcast n hn
    have hn₂cast := hγcast (n + ℓ * (t.1 : ℤ)) hn₂
    have hcoprod :
        Nat.Coprime (n.toNat * (n + ℓ * (t.1 : ℤ)).toNat) q₀ ↔
          Int.gcd (n * (n + ℓ * (t.1 : ℤ))) (q₀ : ℤ) = 1 := by
      rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_natCast_natCast,
        Nat.cast_mul, hncast, hn₂cast]
    dsimp only [sourcePhi, sourceTheta, sourceCompatibility]
    simpa only [sm, w, P, ρ,
      dite_eq_left hp, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
      hcoprod, hcastZ q₀ n hncast,
      hcastZ q₀ (n + ℓ * (t.1 : ℤ)) hn₂cast,
      hcastZ t.1 n hncast, hcastZ (q₀ * t.2.1 * t.2.2.1) n hncast,
      hcastZ t.2.2.2 (n + ℓ * (t.1 : ℤ)) hn₂cast] using
      (mixedFiberFourierCoefficient_sourcePhiTheta
        cM TM M hcM hcMT hM ψM hsupport
        t.1 q₀ t.2.1 t.2.2.1 t.2.2.2 a b₁ b₂
        n.toNat (n + ℓ * (t.1 : ℤ)).toNat hsq hprim ℓ h
        (by rw [hncast, hn₂cast]))
  have hpoint (n : ℤ) (hn : n ∈ γ.support)
      (hn₂ : n + ℓ * (t.1 : ℤ) ∈ γ.support) :
      leftTerm n = if good n then ρ * rightTerm n else 0 := by
    by_cases hg : good n
    · rw [ite_eq_left hg]
      dsimp only [leftTerm, rightTerm]
      simp_rw [hphase n hn hn₂]
      simp only [Finset.mul_sum, mul_assoc, mul_left_comm]
    · rw [ite_eq_right hg]
      have he := (mixedFiber_badGuard_zero
        (Finset.range (t.1 * Nat.lcm (q₀ * t.2.1 * t.2.2.1) (q₀ * t.2.2.2))) w
        (q₀ * t.2.1 * t.2.2.1) (q₀ * t.2.2.2) t.1 a b₁ b₂
        n.toNat (n + ℓ * (t.1 : ℤ)).toNat (by
          intro hguard
          apply hg
          exact ⟨(hgcdcast n (hγcast n hn) _).mpr (by
              simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hguard.1),
            (hgcdcast (n + ℓ * (t.1 : ℤ)) (hγcast _ hn₂) _).mpr
              hguard.2.1.coprime_mul_right_right⟩)).1
      dsimp only [leftTerm, mixedFiberFourierCoefficient]
      simp [he]
  have hsum :
      (∑ n ∈ γ.support.filter (fun n => n + ℓ * (t.1 : ℤ) ∈ γ.support), leftTerm n) =
        ρ * ∑ n ∈ γ.support.filter good, rightTerm n := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hn₂ : n + ℓ * (t.1 : ℤ) ∈ γ.support
    · rw [ite_eq_left hn₂, hpoint n hn hn₂, mul_ite_zero]
    · have hz : γ (n + ℓ * (t.1 : ℤ)) = 0 := Finsupp.notMem_support_iff.mp hn₂
      simp [hn₂, rightTerm, hz]
  dsimp only [leftTerm, rightTerm, good, ρ] at hsum
  rw [hsum]
  ring

-- PrimeGaps186.lean 82421 .. 82485
section
open scoped ContDiff
noncomputable def sourcePhiRealFactor
    (ψM : ℝ → ℝ) (M : ℝ) (R : ℕ) (h : ℤ) (d : ℝ) : ℂ :=
  (M : ℂ)⁻¹ * ∑' t : ℤ, (ψM ((t : ℝ) / M) : ℂ) *
    (Real.fourierChar (-((t : ℝ) * (h : ℝ) / (d * (R : ℝ)))) : ℂ)

theorem sourcePhiRealFactor_sampling_and_norm
    (c T M L : ℝ) (hc : 0 < c) (hcT : c ≤ T) (hM : 0 < M) (hL : 0 ≤ L)
    (ψ : ℝ → ℝ) (hsupport : Function.support ψ ⊆ Set.Icc c T)
    (hbound : ∀ t : ℝ, |ψ t| ≤ L) (R : ℕ) (h : ℤ) :
    let sm : Finset ℕ := Finset.Icc 1 ⌊T * M⌋₊
    (∀ d : ℝ, sourcePhiRealFactor ψ M R h d =
      (M : ℂ)⁻¹ * ∑ t ∈ sm, (ψ ((t : ℝ) / M) : ℂ) *
        (Real.fourierChar (-((t : ℝ) * (h : ℝ) / (d * (R : ℝ)))) : ℂ)) ∧
    (∀ d : ℕ, sourcePhiRealFactor ψ M R h (d : ℝ) =
      sourcePhi ψ M (d * R) h) ∧
    ∀ d : ℝ, ‖sourcePhiRealFactor ψ M R h d‖ ≤ T * L := by
  intro sm
  have hsample (d : ℝ) : sourcePhiRealFactor ψ M R h d =
      (M : ℂ)⁻¹ * ∑ t ∈ sm, (ψ ((t : ℝ) / M) : ℂ) *
        (Real.fourierChar (-((t : ℝ) * (h : ℝ) / (d * (R : ℝ)))) : ℂ) := by
    unfold sourcePhiRealFactor
    congr 1
    calc
      (∑' t : ℤ, (ψ ((t : ℝ) / M) : ℂ) *
          (Real.fourierChar (-((t : ℝ) * (h : ℝ) / (d * (R : ℝ)))) : ℂ)) =
          ∑ t ∈ sm.map (Nat.castEmbedding (R := ℤ)),
            (ψ ((t : ℝ) / M) : ℂ) *
              (Real.fourierChar (-((t : ℝ) * (h : ℝ) / (d * (R : ℝ)))) : ℂ) := by
        apply tsum_eq_sum
        intro t ht
        have hbad : ¬(0 ≤ t ∧ t.toNat ∈ sm) := by
          intro hgood
          apply ht
          exact Finset.mem_map.mpr ⟨t.toNat, hgood.2, by
            simpa only [Nat.castEmbedding_apply] using Int.toNat_of_nonneg hgood.1⟩
        rw [← positiveCompactProfile_complete_nat_sampling c T M hc hcT hM
          ψ hsupport t, ite_eq_right hbad, zero_mul]
      _ = _ := by
        simp only [Finset.sum_map, Nat.castEmbedding_apply, Int.cast_natCast]
  refine ⟨hsample, ?_, ?_⟩
  · intro d
    delta sourcePhiRealFactor sourcePhi
    rw [Nat.cast_mul]
  · intro d
    have hsum :
        ‖∑ t ∈ sm, (ψ ((t : ℝ) / M) : ℂ) *
          (Real.fourierChar (-((t : ℝ) * (h : ℝ) / (d * (R : ℝ)))) : ℂ)‖ ≤
          (sm.card : ℝ) * L := by
      calc
        _ ≤ ∑ _t ∈ sm, L := norm_sum_le_of_le sm fun t _ => by
          simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Circle.norm_coe, mul_one] using hbound ((t : ℝ) / M)
        _ = _ := by simp
    have hcard : (sm.card : ℝ) ≤ T * M := by
      simpa [sm, Nat.card_Icc] using
        Nat.floor_le (mul_nonneg (hc.le.trans hcT) hM.le)
    rw [hsample d, norm_mul, norm_inv, Complex.norm_of_nonneg hM.le]
    calc
      _ ≤ M⁻¹ * ((sm.card : ℝ) * L) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hM.le)
      _ ≤ M⁻¹ * ((T * M) * L) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hL)
          (inv_nonneg.mpr hM.le)
      _ = (M⁻¹ * M) * (T * L) := by ring
      _ = T * L := by rw [inv_mul_cancel₀ hM.ne', one_mul]
end

-- PrimeGaps186.lean 86695 .. 86764
theorem sum_signed_dyadic_shells {A : Type*} [AddCommMonoid A]
    (k : ℕ) (f : ℤ → A) :
    (∑ h ∈ (Finset.Ioo (-((2 : ℤ) ^ k)) ((2 : ℤ) ^ k)).erase 0, f h) =
      ∑ j ∈ Finset.range k,
        ((∑ h ∈ Finset.Ico ((2 : ℤ) ^ j) ((2 : ℤ) ^ (j + 1)), f h) +
          ∑ h ∈ Finset.Ioc (-((2 : ℤ) ^ (j + 1))) (-((2 : ℤ) ^ j)), f h) := by
  induction k with
  | zero => norm_num [Int.Ioo_eq_finset_map]
  | succ k ih =>
      have hp : 0 < (2 : ℤ) ^ k := by positivity
      have hnext : (2 : ℤ) ^ k ≤ (2 : ℤ) ^ (k + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
      have he :
          (Finset.Ioo (-((2 : ℤ) ^ (k + 1))) ((2 : ℤ) ^ (k + 1))).erase 0 =
            ((Finset.Ioo (-((2 : ℤ) ^ k)) ((2 : ℤ) ^ k)).erase 0 ∪
              Finset.Ico ((2 : ℤ) ^ k) ((2 : ℤ) ^ (k + 1))) ∪
                Finset.Ioc (-((2 : ℤ) ^ (k + 1))) (-((2 : ℤ) ^ k)) := by
        ext z
        simp only [Finset.mem_erase, Finset.mem_Ioo, Finset.mem_union,
          Finset.mem_Ico, Finset.mem_Ioc]
        omega
      have hd₁ : Disjoint
          ((Finset.Ioo (-((2 : ℤ) ^ k)) ((2 : ℤ) ^ k)).erase 0)
          (Finset.Ico ((2 : ℤ) ^ k) ((2 : ℤ) ^ (k + 1))) :=
        (Finset.Ico_disjoint_Ico_consecutive _ _ _).mono_left
          ((Finset.erase_subset _ _).trans Finset.Ioo_subset_Ico_self)
      have hd₂ : Disjoint
          ((Finset.Ioo (-((2 : ℤ) ^ k)) ((2 : ℤ) ^ k)).erase 0 ∪
            Finset.Ico ((2 : ℤ) ^ k) ((2 : ℤ) ^ (k + 1)))
          (Finset.Ioc (-((2 : ℤ) ^ (k + 1))) (-((2 : ℤ) ^ k))) := by
        rw [Finset.disjoint_left]
        intro z hz hz'
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_Ioo,
          Finset.mem_Ico, Finset.mem_Ioc] at hz hz'
        omega
      rw [he, Finset.sum_union hd₂, Finset.sum_union hd₁, ih,
        Finset.sum_range_succ, add_assoc]

theorem padded_dyadic_cutoff_bounds (H : ℝ) (hH : 1 ≤ H) :
    let L : ℕ := ⌊H⌋₊
    let k : ℕ := Nat.log 2 L + 1
    let B : ℕ := 2 ^ k - 1
    1 ≤ k ∧ 1 ≤ B ∧ L ≤ B ∧ H / 2 ≤ (B : ℝ) ∧ (B : ℝ) < 2 * H ∧
      (k : ℝ) ≤ 1 + Real.log H / Real.log 2 ∧
      ∀ j ∈ Finset.range k, (1 : ℝ) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ H := by
  let L : ℕ := ⌊H⌋₊
  let k : ℕ := Nat.log 2 L + 1
  let B : ℕ := 2 ^ k - 1
  have hL : 0 < L := Nat.floor_pos.mpr hH
  have hfloor : (L : ℝ) ≤ H := Nat.floor_le (zero_le_one.trans hH)
  have hhigh : L < 2 ^ k := Nat.lt_pow_succ_log_self (by decide : 1 < 2) L
  have hLB : L ≤ B := Nat.le_sub_one_of_lt hhigh
  refine ⟨by simp, hL.trans_le hLB, hLB, ?_, ?_, ?_, ?_⟩
  · have htop : H < (L : ℝ) + 1 := Nat.lt_floor_add_one H
    have hLreal : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr hL
    have hLBreal : (L : ℝ) ≤ B := Nat.cast_le.mpr hLB
    linarith
  · have hlow : 2 ^ Nat.log 2 L ≤ L := Nat.pow_log_le_self 2 hL.ne'
    have hpow : 2 ^ k = 2 ^ Nat.log 2 L * 2 := by simp [k, pow_succ]
    have hBlt : B < 2 * L := by dsimp only [B]; omega
    have hb : (B : ℝ) < 2 * (L : ℝ) := by exact_mod_cast hBlt
    linarith
  · simpa [L, Real.logb, add_comm] using add_le_add_right
      ((Real.natLog_le_logb L 2).trans
        (Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hL) hfloor)) 1
  · intro j hj
    have hjlog : j ≤ Nat.log 2 L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpowj : (2 : ℝ) ^ j ≤ L := by
      exact_mod_cast (Nat.pow_le_of_le_log hL.ne' hjlog)
    exact ⟨one_le_pow₀ (by norm_num), hpowj.trans hfloor⟩
end PrimeGap186

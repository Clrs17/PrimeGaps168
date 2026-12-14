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
import Target168PreUSieve
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

/-! ## Endpoint adapters -/

namespace PrimeGap186

-- PrimeGaps186.lean 70029 .. 70104
open scoped Classical in
theorem masked_discrepancy_eq_nonprincipal_character_sum
    (q r : ℕ) [NeZero q] (hr : 0 < r)
    (a : (ZMod q)ˣ) (f : ℕ →₀ ℂ) :
    (∑ n ∈ f.support,
        if Nat.Coprime n r ∧ (n : ZMod q) = (a : ZMod q) then f n else 0) -
      (q.totient : ℂ)⁻¹ *
        (∑ n ∈ f.support,
          if Nat.Coprime n r ∧ Nat.Coprime n q then f n else 0) =
      (q.totient : ℂ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
          χ ((a : ZMod q)⁻¹) *
            ∑ n ∈ f.support,
              if Nat.Coprime n r then f n * χ (n : ZMod q) else 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  let S : ℂ := ∑ n ∈ f.support,
    if Nat.Coprime n (s + 1) ∧ (n : ZMod q) = (a : ZMod q) then f n else 0
  let M : ℂ := ∑ n ∈ f.support,
    if Nat.Coprime n (s + 1) ∧ Nat.Coprime n q then f n else 0
  let T : DirichletCharacter ℂ q → ℂ := fun χ =>
    χ ((a : ZMod q)⁻¹) *
      ∑ n ∈ f.support, if Nat.Coprime n (s + 1) then f n * χ (n : ZMod q) else 0
  have hall : ∑ χ, T χ = (q.totient : ℂ) * S := by
    simp only [T, S, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hnr : Nat.Coprime n (s + 1)
    · simp_rw [ite_eq_left hnr]
      have hif : (if Nat.Coprime n (s + 1) ∧ (n : ZMod q) = (a : ZMod q)
          then f n else 0) = (if (n : ZMod q) = (a : ZMod q) then f n else 0) := by
        by_cases hna : (n : ZMod q) = (a : ZMod q)
        · rw [ite_eq_left ⟨hnr, hna⟩, ite_eq_left hna]
        · rw [ite_eq_right (fun h => hna h.2), ite_eq_right hna]
      rw [hif]
      calc
        (∑ χ : DirichletCharacter ℂ q,
            χ ((a : ZMod q)⁻¹) * (f n * χ (n : ZMod q))) =
            f n * ∑ χ : DirichletCharacter ℂ q,
              χ ((a : ZMod q)⁻¹) * χ (n : ZMod q) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro χ hχ
          ring
        _ = f n * (if (a : ZMod q) = (n : ZMod q) then (q.totient : ℂ) else 0) := by
          rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit]
        _ = (q.totient : ℂ) *
            (if (n : ZMod q) = (a : ZMod q) then f n else 0) := by
          by_cases hna : (n : ZMod q) = (a : ZMod q)
          · simp [hna, mul_comm]
          · simp [hna, Ne.symm hna]
    · simp [hnr]
  have hone : T 1 = M := by
    simp only [T, M]
    rw [ZMod.inv_coe_unit, MulChar.one_apply_coe, one_mul]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hnr : Nat.Coprime n (s + 1)
    · rw [ite_eq_left hnr]
      by_cases hnq : Nat.Coprime n q
      · rw [ite_eq_left ⟨hnr, hnq⟩,
          MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).2 hnq), mul_one]
      · have hnu : ¬ IsUnit (n : ZMod q) := by
          simpa only [ZMod.isUnit_iff_coprime] using hnq
        rw [ite_eq_right (fun h => hnq h.2), MulChar.map_nonunit _ hnu, mul_zero]
    · rw [ite_eq_right hnr, ite_eq_right (fun h => hnr h.1)]
  have hs : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1, T χ) + M =
      (q.totient : ℂ) * S := by
    rw [← hone, Finset.sum_erase_add _ _ (Finset.mem_univ _), hall]
  have hφ : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q.totient)
  change S - (q.totient : ℂ)⁻¹ * M =
    (q.totient : ℂ)⁻¹ * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1, T χ
  apply mul_left_cancel₀ hφ
  rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hφ, one_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hφ, one_mul]
  linear_combination -hs

-- PrimeGaps186.lean 86813 .. 87576
open scoped Classical in
theorem balanced_bv_large_conductor (u v : ℕ →₀ ℂ) (P R Q F r U : ℕ)
    (hu : u.support ⊆ Finset.Ioc 0 P) (hv : v.support ⊆ Finset.Ioc 0 R)
    (hQ : 1 ≤ Q) (hF : 1 ≤ F) (hU : U ≤ Q) :
    (∑ f ∈ (Finset.Ioc 1 U).filter (fun f => F < f),
      (f.totient : ℝ)⁻¹ *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter
            (fun ψ => ψ.IsPrimitive),
          ‖(∑ m ∈ u.support,
              if Nat.Coprime m r then u m * ψ (m : ZMod f) else 0) *
            (∑ n ∈ v.support,
              if Nat.Coprime n r then v n * ψ (n : ZMod f) else 0)‖) ≤
      ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
        Real.sqrt (∑ m ∈ u.support, ‖u m‖ ^ 2) *
        Real.sqrt (∑ n ∈ v.support, ‖v n‖ ^ 2) *
        (2 * Real.sqrt (P : ℝ) * Real.sqrt (R : ℝ) / (F : ℝ) +
          2 * (Real.sqrt (P : ℝ) + Real.sqrt (R : ℝ)) + 4 * (Q : ℝ)) := by
  classical
  let a : ℕ → ℂ := fun m => if Nat.Coprime m r then u m else 0
  let b : ℕ → ℂ := fun n => if Nat.Coprime n r then v n else 0
  let Eu := Real.sqrt (∑ m ∈ u.support, ‖u m‖ ^ 2)
  let Ev := Real.sqrt (∑ n ∈ v.support, ‖v n‖ ^ 2)
  let D := 2 * Real.sqrt (P : ℝ) * Real.sqrt (R : ℝ) / (F : ℝ) +
    2 * (Real.sqrt (P : ℝ) + Real.sqrt (R : ℝ)) + 4 * (Q : ℝ)
  let Z (f : ℕ) : ℝ :=
    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter
        (fun ψ => ψ.IsPrimitive),
      ‖(∑ m ∈ u.support,
          if Nat.Coprime m r then u m * ψ (m : ZMod f) else 0) *
        (∑ n ∈ v.support,
          if Nat.Coprime n r then v n * ψ (n : ZMod f) else 0)‖
  have hEu : 0 ≤ Eu := Real.sqrt_nonneg _
  have hEv : 0 ≤ Ev := Real.sqrt_nonneg _
  have hQ0 : (0 : ℝ) ≤ Q := by
    exact_mod_cast (le_trans (Nat.zero_le 1) hQ)
  have hD : 0 ≤ D :=
    add_nonneg
      (add_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg F))
        (by positivity))
      (mul_nonneg (by norm_num) hQ0)
  have hZ (f : ℕ) : 0 ≤ Z f :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have henergy (w : ℕ →₀ ℂ) :
      Real.sqrt (∑ m ∈ w.support,
        ‖if Nat.Coprime m r then w m else 0‖ ^ 2) ≤
        Real.sqrt (∑ m ∈ w.support, ‖w m‖ ^ 2) := by
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro m _
    by_cases hm : Nat.Coprime m r
    · exact (congrArg (fun z : ℂ => ‖z‖ ^ 2) (ite_eq_left hm)).le
    · simp [hm]
  have hZu (f : ℕ) :
      (∑ ψ : primitiveCharacters f,
        ‖∑ m ∈ u.support, ∑ n ∈ v.support,
          a m * b n * ψ.1 (m * n)‖) = Z f := by
    rw [← Finset.sum_subtype
      (p := fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive)
      (F := primitiveCharactersFintype f)
      ((Finset.univ : Finset (DirichletCharacter ℂ f)).filter
        (fun ψ => ψ.IsPrimitive))
      (by intro ψ; simp)
      (fun ψ : DirichletCharacter ℂ f =>
        ‖∑ m ∈ u.support, ∑ n ∈ v.support,
          a m * b n * ψ (m * n)‖)]
    apply Finset.sum_congr rfl
    intro ψ _
    rw [show (∑ m ∈ u.support, ∑ n ∈ v.support,
        a m * b n * ψ (m * n)) =
        (∑ m ∈ u.support, a m * ψ m) *
          (∑ n ∈ v.support, b n * ψ n) by
      simp only [Finset.sum_mul_sum, map_mul, mul_mul_mul_comm]]
    simp only [a, b, ite_mul, zero_mul]
  have hrectangle (L : ℕ) :
      (∑ f ∈ Finset.Ioc 0 L, (f : ℝ) / (f.totient : ℝ) * Z f) ≤
        Real.sqrt ((P : ℝ) + (L : ℝ) ^ 2) *
          Real.sqrt ((R : ℝ) + (L : ℝ) ^ 2) * Eu * Ev := by
    have hraw :=
      sum_weighted_norm_bilinear_primitiveTwists_subset_Ioc_le
        L 0 P 0 R u.support v.support
        (by simpa using hu) (by simpa using hv) a b
    have hEa : Real.sqrt (∑ m ∈ u.support, ‖a m‖ ^ 2) ≤ Eu := by
      simpa only [a, Eu] using henergy u
    have hEb : Real.sqrt (∑ n ∈ v.support, ‖b n‖ ^ 2) ≤ Ev := by
      simpa only [b, Ev] using henergy v
    calc
      (∑ f ∈ Finset.Ioc 0 L, (f : ℝ) / (f.totient : ℝ) * Z f) =
          ∑ f ∈ Finset.Ioc 0 L, (f : ℝ) / (f.totient : ℝ) *
            ∑ ψ : primitiveCharacters f,
              ‖∑ m ∈ u.support, ∑ n ∈ v.support,
                a m * b n * ψ.1 (m * n)‖ := by
        apply Finset.sum_congr rfl
        intro f _
        rw [hZu f]
      _ ≤ Real.sqrt ((P : ℝ) + (L : ℝ) ^ 2) *
          Real.sqrt ((R : ℝ) + (L : ℝ) ^ 2) *
          Real.sqrt (∑ m ∈ u.support, ‖a m‖ ^ 2) *
          Real.sqrt (∑ n ∈ v.support, ‖b n‖ ^ 2) := hraw
      _ ≤ Real.sqrt ((P : ℝ) + (L : ℝ) ^ 2) *
          Real.sqrt ((R : ℝ) + (L : ℝ) ^ 2) * Eu * Ev :=
        mul_le_mul (mul_le_mul_of_nonneg_left hEa (by positivity)) hEb
          (Real.sqrt_nonneg _) (by positivity)
  let S := (Finset.Ioc 1 U).filter (fun f => F < f)
  let exponent : ℕ → ℕ := fun f => Nat.log 2 (f - 1)
  have hS (f : ℕ) (hf : f ∈ S) : 2 ≤ f ∧ f ≤ Q := by
    have hfU := Finset.mem_Ioc.mp (Finset.mem_filter.mp hf).1
    exact ⟨by omega, hfU.2.trans hU⟩
  have hmaps : ∀ f ∈ S,
      exponent f ∈ Finset.range (Nat.log 2 Q + 1) := by
    intro f hf
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le
      (Nat.log_mono_right ((Nat.sub_le f 1).trans (hS f hf).2))
  have hpartition (w : ℕ → ℝ) :
      (∑ f ∈ S, w f) =
        ∑ j ∈ Finset.range (Nat.log 2 Q + 1),
          ∑ f ∈ S.filter (fun f => exponent f = j), w f :=
    (Finset.sum_fiberwise_of_maps_to hmaps w).symm
  have hsqrt (K L : ℕ) :
      Real.sqrt ((K : ℝ) + (L : ℝ) ^ 2) ≤
        Real.sqrt (K : ℝ) + (L : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg K : (0 : ℝ) ≤ K),
      mul_nonneg (Real.sqrt_nonneg (K : ℝ)) (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  have hband (j : ℕ) :
      (∑ f ∈ S.filter (fun f => exponent f = j),
        (f.totient : ℝ)⁻¹ * Z f) ≤ Eu * Ev * D := by
    let T := S.filter (fun f => exponent f = j)
    change (∑ f ∈ T, (f.totient : ℝ)⁻¹ * Z f) ≤ Eu * Ev * D
    by_cases hT : T = ∅
    · simpa [hT] using mul_nonneg (mul_nonneg hEu hEv) hD
    obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hT
    let V := 2 ^ j
    have hVnat : 0 < V := by dsimp [V]; positivity
    have hV : (0 : ℝ) < V := by exact_mod_cast hVnat
    have hb (f : ℕ) (hf : f ∈ T) : V < f ∧ f ≤ 2 * V := by
      have hfS := (Finset.mem_filter.mp hf).1
      have hj := (Finset.mem_filter.mp hf).2
      have hf2 := (hS f hfS).1
      have hlo := Nat.pow_log_le_self 2 (show f - 1 ≠ 0 by omega)
      have hhi := Nat.lt_pow_succ_log_self Nat.one_lt_two (f - 1)
      change Nat.log 2 (f - 1) = j at hj
      rw [hj] at hlo hhi
      constructor
      · dsimp [V]
        omega
      · have hupper : f ≤ 2 ^ (j + 1) := by
          simpa only [Nat.succ_eq_add_one] using
            (show f ≤ 2 ^ j.succ by omega)
        simpa only [pow_succ, Nat.mul_comm, V] using hupper
    have hFV : F < 2 * V :=
      lt_of_lt_of_le (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2
        (hb f₀ hf₀).2
    have hVQ : V ≤ Q := (Nat.le_of_lt (hb f₀ hf₀).1).trans
      (hS f₀ (Finset.mem_filter.mp hf₀).1).2
    have hFpos : (0 : ℝ) < F := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hF)
    have hVQreal : (V : ℝ) ≤ Q := by exact_mod_cast hVQ
    have hinv : 1 / (V : ℝ) ≤ 2 / (F : ℝ) := by
      rw [div_le_div_iff₀ hV hFpos, one_mul]
      exact_mod_cast hFV.le
    have hmain : Real.sqrt (P : ℝ) * Real.sqrt (R : ℝ) / (V : ℝ) ≤
        2 * Real.sqrt (P : ℝ) * Real.sqrt (R : ℝ) / (F : ℝ) := by
      calc
        Real.sqrt (P : ℝ) * Real.sqrt (R : ℝ) / (V : ℝ) =
            (Real.sqrt (P : ℝ) * Real.sqrt (R : ℝ)) * (1 / (V : ℝ)) := by ring
        _ ≤ (Real.sqrt (P : ℝ) * Real.sqrt (R : ℝ)) * (2 / (F : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv
            (mul_nonneg (Real.sqrt_nonneg (P : ℝ)) (Real.sqrt_nonneg (R : ℝ)))
        _ = 2 * Real.sqrt (P : ℝ) * Real.sqrt (R : ℝ) / (F : ℝ) := by ring
    have hscalar :
        (V : ℝ)⁻¹ *
          (Real.sqrt ((P : ℝ) + ((2 * V : ℕ) : ℝ) ^ 2) *
            Real.sqrt ((R : ℝ) + ((2 * V : ℕ) : ℝ) ^ 2)) ≤ D := by
      have hP : Real.sqrt ((P : ℝ) + ((2 * V : ℕ) : ℝ) ^ 2) ≤
          Real.sqrt (P : ℝ) + 2 * (V : ℝ) := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hsqrt P (2 * V)
      have hR : Real.sqrt ((R : ℝ) + ((2 * V : ℕ) : ℝ) ^ 2) ≤
          Real.sqrt (R : ℝ) + 2 * (V : ℝ) := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hsqrt R (2 * V)
      calc
        (V : ℝ)⁻¹ *
            (Real.sqrt ((P : ℝ) + ((2 * V : ℕ) : ℝ) ^ 2) *
              Real.sqrt ((R : ℝ) + ((2 * V : ℕ) : ℝ) ^ 2)) ≤
            (V : ℝ)⁻¹ *
              ((Real.sqrt (P : ℝ) + 2 * (V : ℝ)) *
                (Real.sqrt (R : ℝ) + 2 * (V : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hP hR (Real.sqrt_nonneg _) (by positivity))
            (inv_nonneg.mpr hV.le)
        _ = Real.sqrt (P : ℝ) * Real.sqrt (R : ℝ) / (V : ℝ) +
            2 * (Real.sqrt (P : ℝ) + Real.sqrt (R : ℝ)) + 4 * (V : ℝ) := by
          calc
            _ = Real.sqrt (P : ℝ) * Real.sqrt (R : ℝ) / (V : ℝ) +
                2 * (Real.sqrt (P : ℝ) + Real.sqrt (R : ℝ)) *
                  ((V : ℝ)⁻¹ * (V : ℝ)) +
                4 * (V : ℝ) * ((V : ℝ)⁻¹ * (V : ℝ)) := by ring
            _ = _ := by rw [inv_mul_cancel₀ hV.ne', mul_one, mul_one]
        _ ≤ D := by
          dsimp only [D]
          linarith
    have hsubset : T ⊆ Finset.Ioc 0 (2 * V) := by
      intro f hf
      exact Finset.mem_Ioc.mpr ⟨hVnat.trans (hb f hf).1, (hb f hf).2⟩
    calc
      (∑ f ∈ T, (f.totient : ℝ)⁻¹ * Z f) ≤
          (V : ℝ)⁻¹ * ∑ f ∈ T, (f : ℝ) / (f.totient : ℝ) * Z f := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro f hf
        have hVf : (V : ℝ) ≤ f := by exact_mod_cast (hb f hf).1.le
        have hw := mul_le_mul_of_nonneg_right hVf
          (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg f.totient)) (hZ f))
        calc
          (f.totient : ℝ)⁻¹ * Z f =
              (V : ℝ)⁻¹ * ((V : ℝ) * ((f.totient : ℝ)⁻¹ * Z f)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hV.ne', one_mul]
          _ ≤ (V : ℝ)⁻¹ * ((f : ℝ) * ((f.totient : ℝ)⁻¹ * Z f)) :=
            mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hV.le)
          _ = (V : ℝ)⁻¹ * ((f : ℝ) / (f.totient : ℝ) * Z f) := by
            rw [div_eq_mul_inv]
            ring
      _ ≤ (V : ℝ)⁻¹ *
          ∑ f ∈ Finset.Ioc 0 (2 * V), (f : ℝ) / (f.totient : ℝ) * Z f := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hV.le)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsubset fun f _ _ =>
          mul_nonneg (div_nonneg (Nat.cast_nonneg f) (Nat.cast_nonneg f.totient))
            (hZ f)
      _ ≤ (V : ℝ)⁻¹ *
          (Real.sqrt ((P : ℝ) + ((2 * V : ℕ) : ℝ) ^ 2) *
            Real.sqrt ((R : ℝ) + ((2 * V : ℕ) : ℝ) ^ 2) * Eu * Ev) :=
        mul_le_mul_of_nonneg_left (hrectangle (2 * V)) (inv_nonneg.mpr hV.le)
      _ = Eu * Ev *
          ((V : ℝ)⁻¹ *
            (Real.sqrt ((P : ℝ) + ((2 * V : ℕ) : ℝ) ^ 2) *
              Real.sqrt ((R : ℝ) + ((2 * V : ℕ) : ℝ) ^ 2))) := by ring
      _ ≤ Eu * Ev * D :=
        mul_le_mul_of_nonneg_left hscalar (mul_nonneg hEu hEv)
  change (∑ f ∈ S, (f.totient : ℝ)⁻¹ * Z f) ≤
    ((Nat.log 2 Q + 1 : ℕ) : ℝ) * Eu * Ev * D
  calc
    (∑ f ∈ S, (f.totient : ℝ)⁻¹ * Z f) =
        ∑ j ∈ Finset.range (Nat.log 2 Q + 1),
          ∑ f ∈ S.filter (fun f => exponent f = j), (f.totient : ℝ)⁻¹ * Z f :=
      hpartition _
    _ ≤ ∑ _j ∈ Finset.range (Nat.log 2 Q + 1), Eu * Ev * D :=
      Finset.sum_le_sum fun j _ => hband j
    _ = ((Nat.log 2 Q + 1 : ℕ) : ℝ) * Eu * Ev * D := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

open scoped Classical in
theorem balanced_bv_twist_bound (q : ℕ) (hq : 0 < q) (g : ℕ →₀ ℂ)
    (ψ : DirichletCharacter ℂ q) (hψ : ψ ≠ 1)
    (D : ℝ) (hD : 0 ≤ D)
    (hg : ∀ a : ℕ, Nat.Coprime a q →
      ‖fullDiscrepancy g q a‖ ≤ D) :
    ‖∑ n ∈ g.support, g n * ψ (n : ZMod q)‖ ≤ (q : ℝ) * D := by
  classical
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hprogression :
      (∑ a : ZMod q, ψ a * progressionMass g q a.val) =
        ∑ n ∈ g.support, g n * ψ (n : ZMod q) := by
    simp only [progressionMass, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    have hres (a : ZMod q) :
        n % q = a.val % q ↔ (n : ZMod q) = a := by
      rw [← ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val]
    calc
      (∑ a : ZMod q, ψ a * (if n % q = a.val % q then g n else 0)) =
          ψ (n : ZMod q) *
            (if n % q = (n : ZMod q).val % q then g n else 0) :=
        Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) (by
          intro a _ hne
          rw [ite_eq_right (fun h => hne ((hres a).1 h).symm), mul_zero])
      _ = g n * ψ (n : ZMod q) := by
        rw [ite_eq_left ((hres _).2 rfl)]
        exact mul_comm _ _
  have hmean :
      (∑ a : ZMod q, ψ a * (reducedMass g q / (q.totient : ℂ))) = 0 := by
    rw [← Finset.sum_mul, MulChar.sum_eq_zero_of_ne_one hψ, zero_mul]
  have hidentity :
      (∑ a : ZMod q, ψ a * fullDiscrepancy g q a.val) =
        ∑ n ∈ g.support, g n * ψ (n : ZMod q) := by
    simp only [fullDiscrepancy, mul_sub, Finset.sum_sub_distrib]
    rw [hprogression, hmean, sub_zero]
  rw [← hidentity]
  calc
    ‖∑ a : ZMod q, ψ a * fullDiscrepancy g q a.val‖ ≤
        ∑ a : ZMod q, ‖ψ a * fullDiscrepancy g q a.val‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _a : ZMod q, D := by
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : IsUnit a
      · have hcop : Nat.Coprime a.val q :=
          (ZMod.isUnit_iff_coprime a.val q).1
            (by simpa only [ZMod.natCast_zmod_val] using ha)
        rw [norm_mul]
        calc
          ‖ψ a‖ * ‖fullDiscrepancy g q a.val‖ ≤
              1 * ‖fullDiscrepancy g q a.val‖ :=
            mul_le_mul_of_nonneg_right (ψ.norm_le_one a) (norm_nonneg _)
          _ ≤ D := by simpa only [one_mul] using hg a.val hcop
      · rw [MulChar.map_nonunit ψ ha, zero_mul, norm_zero]
        exact hD
    _ = (q : ℝ) * D := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

open scoped Classical in
theorem balanced_bv_small_conductor (s : ℕ) (u v : ℕ →₀ ℂ) (F U e h : ℕ)
    (Lα K N₀ : ℝ) (hF : 1 ≤ F) (he : 0 < e) (hh : 0 < h)
    (hLα : 0 ≤ Lα) (hK : 0 ≤ K) (hN₀ : 0 ≤ N₀)
    (hu : (∑ n ∈ u.support, ‖u n‖) ≤ Lα)
    (hv : ∀ q r a : ℕ, 0 < q → 0 < r → Nat.Coprime a q →
      ‖fullDiscrepancy (v.filter (fun n : ℕ => Nat.Coprime n r)) q a‖ ≤
        K * ((q * r).divisors.card : ℝ) ^ s * N₀) :
    (∑ f ∈ (Finset.Ioc 1 U).filter (fun f => f ≤ F), (f.totient : ℝ)⁻¹ *
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter
          (fun ψ => ψ.IsPrimitive),
        ‖(∑ m ∈ u.support,
            if Nat.Coprime m (e * h) then u m * ψ (m : ZMod f) else 0) *
          (∑ n ∈ v.support,
            if Nat.Coprime n (e * h) then v n * ψ (n : ZMod f) else 0)‖) ≤
      Lα * K * N₀ * (e.divisors.card : ℝ) ^ s * (h.divisors.card : ℝ) ^ s *
        (F : ℝ) ^ (s + 2) := by
  classical
  have htwist_bound := balanced_bv_twist_bound
  have htau_mul (a b : ℕ) :
      ((a * b).divisors.card : ℝ) ≤
        (a.divisors.card : ℝ) * (b.divisors.card : ℝ) := by
    have hn : (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
      rw [Nat.divisors_mul]
      exact Finset.card_mul_le
    exact_mod_cast hn
  let S : Finset ℕ := (Finset.Ioc 1 U).filter (fun f => f ≤ F)
  let T : ℝ :=
    Lα * K * N₀ * (e.divisors.card : ℝ) ^ s * (h.divisors.card : ℝ) ^ s
  have hT : 0 ≤ T := by
    dsimp only [T]
    positivity
  have hFR : 0 ≤ (F : ℝ) :=
    (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hF)).le
  have hmask (f : ℕ) (ψ : DirichletCharacter ℂ f) :
      (∑ n ∈ (v.filter (fun n : ℕ => Nat.Coprime n (e * h))).support,
        (v.filter (fun n : ℕ => Nat.Coprime n (e * h))) n *
          ψ (n : ZMod f)) =
        ∑ n ∈ v.support,
          if Nat.Coprime n (e * h) then v n * ψ (n : ZMod f) else 0 := by
    rw [Finsupp.support_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : Nat.Coprime n (e * h)
    · rw [ite_eq_left hn, Finsupp.filter_apply, ite_eq_left hn, ite_eq_left hn]
    · rw [ite_eq_right hn, ite_eq_right hn]
  have hleft (f : ℕ) (ψ : DirichletCharacter ℂ f) :
      ‖∑ m ∈ u.support,
        if Nat.Coprime m (e * h) then u m * ψ (m : ZMod f) else 0‖ ≤ Lα := by
    calc
      ‖∑ m ∈ u.support,
          if Nat.Coprime m (e * h) then u m * ψ (m : ZMod f) else 0‖ ≤
          ∑ m ∈ u.support,
            ‖if Nat.Coprime m (e * h) then u m * ψ (m : ZMod f) else 0‖ :=
        norm_sum_le _ _
      _ ≤ ∑ m ∈ u.support, ‖u m‖ := by
        apply Finset.sum_le_sum
        intro m _
        by_cases hm : Nat.Coprime m (e * h)
        · rw [ite_eq_left hm, norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)
        · rw [ite_eq_right hm, norm_zero]
          exact norm_nonneg _
      _ ≤ Lα := hu
  have hpoint (f : ℕ) (hf : f ∈ S) :
      (f.totient : ℝ)⁻¹ *
        (∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter
            (fun ψ => ψ.IsPrimitive),
          ‖(∑ m ∈ u.support,
              if Nat.Coprime m (e * h) then u m * ψ (m : ZMod f) else 0) *
            (∑ n ∈ v.support,
              if Nat.Coprime n (e * h) then v n * ψ (n : ZMod f) else 0)‖) ≤
        T * (F : ℝ) ^ (s + 1) := by
    have hf1 : 1 < f := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hf).1).1
    have hfF : f ≤ F := (Finset.mem_filter.mp hf).2
    have hfpos : 0 < f := lt_trans Nat.zero_lt_one hf1
    let : NeZero f := ⟨Nat.ne_of_gt hfpos⟩
    have hφ : 0 < (f.totient : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr hfpos)
    have htau :
        ((f * (e * h)).divisors.card : ℝ) ^ s ≤
          (f : ℝ) ^ s * (e.divisors.card : ℝ) ^ s *
            (h.divisors.card : ℝ) ^ s := by
      have hfcard : (f.divisors.card : ℝ) ≤ (f : ℝ) := by
        exact_mod_cast Nat.card_divisors_le_self f
      have hbase :
          ((f * (e * h)).divisors.card : ℝ) ≤
            (f : ℝ) * (e.divisors.card : ℝ) * (h.divisors.card : ℝ) := by
        calc
          ((f * (e * h)).divisors.card : ℝ) ≤
              (f.divisors.card : ℝ) * ((e * h).divisors.card : ℝ) :=
            htau_mul f (e * h)
          _ ≤ (f : ℝ) * ((e.divisors.card : ℝ) * (h.divisors.card : ℝ)) :=
            mul_le_mul hfcard (htau_mul e h) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          _ = (f : ℝ) * (e.divisors.card : ℝ) * (h.divisors.card : ℝ) :=
            (mul_assoc _ _ _).symm
      simpa only [mul_pow] using
        pow_le_pow_left₀ (Nat.cast_nonneg _) hbase s
    have hterm (ψ : DirichletCharacter ℂ f) (hψ : ψ.IsPrimitive) :
        ‖(∑ m ∈ u.support,
            if Nat.Coprime m (e * h) then u m * ψ (m : ZMod f) else 0) *
          (∑ n ∈ v.support,
            if Nat.Coprime n (e * h) then v n * ψ (n : ZMod f) else 0)‖ ≤
          T * (F : ℝ) ^ (s + 1) := by
      have hψne : ψ ≠ 1 := by
        intro hψone
        have hc := (DirichletCharacter.isPrimitive_def ψ).mp hψ
        rw [hψone, DirichletCharacter.conductor_one] at hc
        omega
      have hright :
          ‖∑ n ∈ v.support,
            if Nat.Coprime n (e * h) then v n * ψ (n : ZMod f) else 0‖ ≤
            (f : ℝ) * (K * ((f * (e * h)).divisors.card : ℝ) ^ s * N₀) := by
        rw [← hmask f ψ]
        exact htwist_bound f hfpos
          (v.filter (fun n : ℕ => Nat.Coprime n (e * h))) ψ hψne
          (K * ((f * (e * h)).divisors.card : ℝ) ^ s * N₀) (by positivity)
          (fun a ha => hv f (e * h) a hfpos (Nat.mul_pos he hh) ha)
      rw [norm_mul]
      calc
        ‖∑ m ∈ u.support,
            if Nat.Coprime m (e * h) then u m * ψ (m : ZMod f) else 0‖ *
            ‖∑ n ∈ v.support,
              if Nat.Coprime n (e * h) then v n * ψ (n : ZMod f) else 0‖ ≤
            Lα * ((f : ℝ) *
              (K * ((f * (e * h)).divisors.card : ℝ) ^ s * N₀)) :=
          mul_le_mul (hleft f ψ) hright (norm_nonneg _) hLα
        _ ≤ Lα * ((f : ℝ) *
            (K * ((f : ℝ) ^ s * (e.divisors.card : ℝ) ^ s *
              (h.divisors.card : ℝ) ^ s) * N₀)) := by
          apply mul_le_mul_of_nonneg_left _ hLα
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg f)
          apply mul_le_mul_of_nonneg_right _ hN₀
          exact mul_le_mul_of_nonneg_left htau hK
        _ = T * (f : ℝ) ^ (s + 1) := by
          dsimp only [T]
          rw [pow_succ]
          ring
        _ ≤ T * (F : ℝ) ^ (s + 1) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg f) (Nat.cast_le.mpr hfF) _) hT
    let P : Finset (DirichletCharacter ℂ f) :=
      Finset.univ.filter (fun ψ => ψ.IsPrimitive)
    have hcard : (P.card : ℝ) ≤ (f.totient : ℝ) := by
      have hnat : P.card ≤ f.totient := by
        calc
          P.card ≤ Fintype.card (DirichletCharacter ℂ f) := by
            simpa only [P, Finset.card_univ] using
              Finset.card_filter_le
                (Finset.univ : Finset (DirichletCharacter ℂ f)) (fun ψ => ψ.IsPrimitive)
          _ = f.totient := by
            rw [← Nat.card_eq_fintype_card]
            exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ f
      exact_mod_cast hnat
    have hsum :
        (∑ ψ ∈ P,
          ‖(∑ m ∈ u.support,
              if Nat.Coprime m (e * h) then u m * ψ (m : ZMod f) else 0) *
            (∑ n ∈ v.support,
              if Nat.Coprime n (e * h) then v n * ψ (n : ZMod f) else 0)‖) ≤
          (f.totient : ℝ) * (T * (F : ℝ) ^ (s + 1)) := by
      calc
        (∑ ψ ∈ P,
            ‖(∑ m ∈ u.support,
                if Nat.Coprime m (e * h) then u m * ψ (m : ZMod f) else 0) *
              (∑ n ∈ v.support,
                if Nat.Coprime n (e * h) then v n * ψ (n : ZMod f) else 0)‖) ≤
            ∑ _ψ ∈ P, T * (F : ℝ) ^ (s + 1) :=
          Finset.sum_le_sum fun ψ hψ => hterm ψ (Finset.mem_filter.mp hψ).2
        _ = (P.card : ℝ) * (T * (F : ℝ) ^ (s + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (f.totient : ℝ) * (T * (F : ℝ) ^ (s + 1)) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg hT (pow_nonneg hFR _))
    calc
      (f.totient : ℝ)⁻¹ *
          (∑ ψ ∈ P,
            ‖(∑ m ∈ u.support,
                if Nat.Coprime m (e * h) then u m * ψ (m : ZMod f) else 0) *
              (∑ n ∈ v.support,
                if Nat.Coprime n (e * h) then v n * ψ (n : ZMod f) else 0)‖) ≤
          (f.totient : ℝ)⁻¹ *
            ((f.totient : ℝ) * (T * (F : ℝ) ^ (s + 1))) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hφ.le)
      _ = T * (F : ℝ) ^ (s + 1) := by
        rw [← mul_assoc, inv_mul_cancel₀ hφ.ne', one_mul]
  have hcardS : (S.card : ℝ) ≤ (F : ℝ) := by
    have hsub : S ⊆ Finset.Ioc 0 F := by
      intro f hf
      have hm := Finset.mem_filter.mp hf
      exact Finset.mem_Ioc.mpr
        ⟨lt_trans Nat.zero_lt_one (Finset.mem_Ioc.mp hm.1).1, hm.2⟩
    have hnat : S.card ≤ F := by
      simpa only [Nat.card_Ioc, Nat.sub_zero] using Finset.card_le_card hsub
    exact_mod_cast hnat
  change (∑ f ∈ S, (f.totient : ℝ)⁻¹ *
    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter
        (fun ψ => ψ.IsPrimitive),
      ‖(∑ m ∈ u.support,
          if Nat.Coprime m (e * h) then u m * ψ (m : ZMod f) else 0) *
        (∑ n ∈ v.support,
          if Nat.Coprime n (e * h) then v n * ψ (n : ZMod f) else 0)‖) ≤
    T * (F : ℝ) ^ (s + 2)
  calc
    (∑ f ∈ S, (f.totient : ℝ)⁻¹ *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter
            (fun ψ => ψ.IsPrimitive),
          ‖(∑ m ∈ u.support,
              if Nat.Coprime m (e * h) then u m * ψ (m : ZMod f) else 0) *
            (∑ n ∈ v.support,
              if Nat.Coprime n (e * h) then v n * ψ (n : ZMod f) else 0)‖) ≤
        ∑ _f ∈ S, T * (F : ℝ) ^ (s + 1) :=
      Finset.sum_le_sum hpoint
    _ = (S.card : ℝ) * (T * (F : ℝ) ^ (s + 1)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (F : ℝ) * (T * (F : ℝ) ^ (s + 1)) :=
      mul_le_mul_of_nonneg_right hcardS (mul_nonneg hT (pow_nonneg hFR _))
    _ = T * (F : ℝ) ^ (s + 2) := by
      rw [show s + 2 = (s + 1) + 1 by omega, pow_succ]
      ring

open scoped Classical in
theorem balanced_bv_large_geometry (C η : ℝ) (hCpos : 0 < C)
    (x M₀ N₀ : ℝ) (P R Q F : ℕ) (D : ℝ)
    (hx : Real.exp 1 ≤ x) (hD : 0 ≤ D) (hMN : M₀ * N₀ ≤ C * x)
    (hM : x ^ η ≤ M₀) (hN : x ^ η ≤ N₀)
    (hP : (P : ℝ) ≤ 2 * C * M₀) (hR : (R : ℝ) ≤ 2 * C * N₀)
    (hF : (Real.log x) ^ D / 2 ≤ (F : ℝ))
    (hQ : (Q : ℝ) ≤ Real.sqrt x / (Real.log x) ^ D)
    (hlog : (Real.log x) ^ D ≤ x ^ (η / 2)) :
    Real.sqrt M₀ * Real.sqrt N₀ *
        (2 * Real.sqrt (P : ℝ) * Real.sqrt (R : ℝ) / (F : ℝ) +
          2 * (Real.sqrt (P : ℝ) + Real.sqrt (R : ℝ)) + 4 * (Q : ℝ)) ≤
      (8 * C ^ 2 + 4 * C * Real.sqrt (2 * C) + 4 * Real.sqrt C) * x /
        (Real.log x) ^ D := by
  classical
  let L := (Real.log x) ^ D
  let S := Real.sqrt M₀ * Real.sqrt N₀
  let T := Real.sqrt (2 * C)
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hlog1 : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have hL1 : 1 ≤ L := Real.one_le_rpow hlog1 hD
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hMpos : 0 < M₀ := (Real.rpow_pos_of_pos hxpos η).trans_le hM
  have hNpos : 0 < N₀ := (Real.rpow_pos_of_pos hxpos η).trans_le hN
  have hS : 0 ≤ S := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have h2C : 0 ≤ 2 * C := mul_nonneg (by norm_num) hCpos.le
  have hpower : Real.sqrt (x ^ η) = x ^ (η / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le, mul_one_div]
  change L / 2 ≤ (F : ℝ) at hF
  change (Q : ℝ) ≤ Real.sqrt x / L at hQ
  change L ≤ x ^ (η / 2) at hlog
  have hLM : L ≤ Real.sqrt M₀ :=
    hlog.trans (hpower.symm.trans_le (Real.sqrt_le_sqrt hM))
  have hLN : L ≤ Real.sqrt N₀ :=
    hlog.trans (hpower.symm.trans_le (Real.sqrt_le_sqrt hN))
  have hFpos : (0 : ℝ) < F :=
    (div_pos hL (by norm_num : (0 : ℝ) < 2)).trans_le hF
  have hLF : L / (F : ℝ) ≤ 2 := by
    apply (div_le_iff₀ hFpos).2
    linarith
  have hQL : (Q : ℝ) * L ≤ Real.sqrt x := (le_div_iff₀ hL).mp hQ
  have hP' : Real.sqrt (P : ℝ) ≤ T * Real.sqrt M₀ :=
    (Real.sqrt_le_sqrt hP).trans_eq (Real.sqrt_mul h2C M₀)
  have hR' : Real.sqrt (R : ℝ) ≤ T * Real.sqrt N₀ :=
    (Real.sqrt_le_sqrt hR).trans_eq (Real.sqrt_mul h2C N₀)
  have hPR : Real.sqrt (P : ℝ) * Real.sqrt (R : ℝ) ≤ 2 * C * S := by
    calc
      Real.sqrt (P : ℝ) * Real.sqrt (R : ℝ) ≤
          (T * Real.sqrt M₀) * (T * Real.sqrt N₀) :=
        mul_le_mul hP' hR' (Real.sqrt_nonneg _) (mul_nonneg hT (Real.sqrt_nonneg _))
      _ = 2 * C * S := by
        dsimp only [T, S]
        rw [mul_mul_mul_comm, Real.mul_self_sqrt h2C]
  have hSsq : S ^ 2 = M₀ * N₀ := by
    dsimp only [S]
    rw [mul_pow, Real.sq_sqrt hMpos.le, Real.sq_sqrt hNpos.le]
  have hSx : S ≤ Real.sqrt C * Real.sqrt x := by
    calc
      S = Real.sqrt (M₀ * N₀) := (Real.sqrt_mul hMpos.le N₀).symm
      _ ≤ Real.sqrt (C * x) := Real.sqrt_le_sqrt hMN
      _ = Real.sqrt C * Real.sqrt x := Real.sqrt_mul hCpos.le x
  have hfirst :
      S * (2 * Real.sqrt (P : ℝ) * Real.sqrt (R : ℝ) / (F : ℝ)) * L ≤
        8 * C ^ 2 * x := by
    calc
      S * (2 * Real.sqrt (P : ℝ) * Real.sqrt (R : ℝ) / (F : ℝ)) * L =
          (2 * S * (Real.sqrt (P : ℝ) * Real.sqrt (R : ℝ))) * (L / (F : ℝ)) :=
        by ring
      _ ≤ (2 * S * (Real.sqrt (P : ℝ) * Real.sqrt (R : ℝ))) * 2 :=
        mul_le_mul_of_nonneg_left hLF (by positivity)
      _ = 4 * S * (Real.sqrt (P : ℝ) * Real.sqrt (R : ℝ)) := by ring
      _ ≤ 4 * S * (2 * C * S) :=
        mul_le_mul_of_nonneg_left hPR (mul_nonneg (by norm_num) hS)
      _ = 8 * C * (M₀ * N₀) := by rw [← hSsq]; ring
      _ ≤ 8 * C * (C * x) :=
        mul_le_mul_of_nonneg_left hMN (by positivity)
      _ = 8 * C ^ 2 * x := by ring
  have hLP : L * Real.sqrt (P : ℝ) ≤ T * S := by
    calc
      L * Real.sqrt (P : ℝ) ≤ L * (T * Real.sqrt M₀) :=
        mul_le_mul_of_nonneg_left hP' hL.le
      _ = (T * Real.sqrt M₀) * L := by ring
      _ ≤ (T * Real.sqrt M₀) * Real.sqrt N₀ :=
        mul_le_mul_of_nonneg_left hLN (mul_nonneg hT (Real.sqrt_nonneg _))
      _ = T * S := by dsimp only [S]; ring
  have hLR : L * Real.sqrt (R : ℝ) ≤ T * S := by
    calc
      L * Real.sqrt (R : ℝ) ≤ L * (T * Real.sqrt N₀) :=
        mul_le_mul_of_nonneg_left hR' hL.le
      _ = (T * Real.sqrt N₀) * L := by ring
      _ ≤ (T * Real.sqrt N₀) * Real.sqrt M₀ :=
        mul_le_mul_of_nonneg_left hLM (mul_nonneg hT (Real.sqrt_nonneg _))
      _ = T * S := by dsimp only [S]; ring
  have hsum : L * (Real.sqrt (P : ℝ) + Real.sqrt (R : ℝ)) ≤ 2 * T * S := by
    linarith
  have hmiddle :
      S * (2 * (Real.sqrt (P : ℝ) + Real.sqrt (R : ℝ))) * L ≤ 4 * C * T * x := by
    calc
      S * (2 * (Real.sqrt (P : ℝ) + Real.sqrt (R : ℝ))) * L =
          2 * S * (L * (Real.sqrt (P : ℝ) + Real.sqrt (R : ℝ))) := by ring
      _ ≤ 2 * S * (2 * T * S) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) hS)
      _ = 4 * T * (M₀ * N₀) := by rw [← hSsq]; ring
      _ ≤ 4 * T * (C * x) :=
        mul_le_mul_of_nonneg_left hMN (mul_nonneg (by norm_num) hT)
      _ = 4 * C * T * x := by ring
  have hlast : S * (4 * (Q : ℝ)) * L ≤ 4 * Real.sqrt C * x := by
    calc
      S * (4 * (Q : ℝ)) * L = 4 * S * ((Q : ℝ) * L) := by ring
      _ ≤ 4 * S * Real.sqrt x :=
        mul_le_mul_of_nonneg_left hQL (mul_nonneg (by norm_num) hS)
      _ ≤ 4 * (Real.sqrt C * Real.sqrt x) * Real.sqrt x :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hSx (by norm_num)) (Real.sqrt_nonneg _)
      _ = 4 * Real.sqrt C * (Real.sqrt x * Real.sqrt x) := by ring
      _ = 4 * Real.sqrt C * x := by rw [Real.mul_self_sqrt hxpos.le]
  change S *
      (2 * Real.sqrt (P : ℝ) * Real.sqrt (R : ℝ) / (F : ℝ) +
        2 * (Real.sqrt (P : ℝ) + Real.sqrt (R : ℝ)) + 4 * (Q : ℝ)) ≤
    (8 * C ^ 2 + 4 * C * T + 4 * Real.sqrt C) * x / L
  apply (le_div_iff₀ hL).2
  calc
    S *
        (2 * Real.sqrt (P : ℝ) * Real.sqrt (R : ℝ) / (F : ℝ) +
          2 * (Real.sqrt (P : ℝ) + Real.sqrt (R : ℝ)) + 4 * (Q : ℝ)) * L =
        S * (2 * Real.sqrt (P : ℝ) * Real.sqrt (R : ℝ) / (F : ℝ)) * L +
          S * (2 * (Real.sqrt (P : ℝ) + Real.sqrt (R : ℝ))) * L +
          S * (4 * (Q : ℝ)) * L := by ring
    _ ≤ 8 * C ^ 2 * x + 4 * C * T * x + 4 * Real.sqrt C * x :=
      add_le_add (add_le_add hfirst hmiddle) hlast
    _ = (8 * C ^ 2 + 4 * C * T + 4 * Real.sqrt C) * x := by ring

theorem sum_norm_meanTerm_le_harmonic_of_masked_bv
    (f : ℕ →₀ ℂ) (U V s : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (S : Finset (ℕ × ℕ)) (a : ℕ)
    (hS : ∀ p ∈ S, 0 < p.1 ∧ p.1 ≤ U ∧ 0 < p.2 ∧ p.2 ≤ V ∧
      Nat.Coprime p.1 p.2 ∧ Nat.Coprime a (p.1 * p.2))
    (hBV : ∀ q : ℕ, 0 < q → q ≤ U →
      (∑ r ∈ Finset.Ioc 0 V,
        ⨆ b : (ZMod r)ˣ,
          ‖fullDiscrepancy (f.filter (fun n => Nat.Coprime n q))
            r (b : ZMod r).val‖) ≤ K * (q.divisors.card : ℝ) ^ s) :
    (∑ p ∈ S, ‖meanTerm f p.1 p.2 a‖) ≤
      K * (harmonic U : ℝ) ^ (2 ^ (s + 1)) := by
  classical
  let H (q r : ℕ) : ℝ :=
    ⨆ b : (ZMod r)ˣ,
      ‖fullDiscrepancy (f.filter (fun n => Nat.Coprime n q)) r (b : ZMod r).val‖
  have hmax (q r b : ℕ) (hr : 0 < r) (hb : Nat.Coprime b r) :
      ‖fullDiscrepancy (f.filter (fun n => Nat.Coprime n q)) r b‖ ≤ H q r := by
    let : NeZero r := ⟨hr.ne'⟩
    have hrep :
        fullDiscrepancy (f.filter (fun n => Nat.Coprime n q)) r
            (ZMod.unitOfCoprime b hb : ZMod r).val =
          fullDiscrepancy (f.filter (fun n => Nat.Coprime n q)) r b := by
      simp only [fullDiscrepancy, progressionMass, ZMod.coe_unitOfCoprime,
        ZMod.val_natCast, Nat.mod_mod]
    exact Finite.le_ciSup_of_le (ZMod.unitOfCoprime b hb)
      (le_of_eq (congrArg norm hrep.symm))
  have hH (q r : ℕ) (hr : 0 < r) : 0 ≤ H q r :=
    (norm_nonneg _).trans (hmax q r 1 hr (Nat.coprime_one_left r))
  have hsubset : S ⊆ (Finset.Ioc 0 U).product (Finset.Ioc 0 V) := by
    intro p hp
    obtain ⟨hq, hqU, hr, hrV, _, _⟩ := hS p hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hq, hqU⟩, Finset.mem_Ioc.mpr ⟨hr, hrV⟩⟩
  have hpoint (p : ℕ × ℕ) (hp : p ∈ S) :
      ‖meanTerm f p.1 p.2 a‖ ≤ H p.1 p.2 / (p.1.totient : ℝ) := by
    obtain ⟨_, _, hr, _, hqr, ha⟩ := hS p hp
    rw [meanTerm_eq_fullDiscrepancy_filter_coprime f p.1 p.2 a hqr,
      norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right
      (hmax p.1 p.2 a hr (Nat.coprime_mul_iff_right.mp ha).2)
      (Nat.cast_nonneg p.1.totient)
  have hmoment :
      (∑ q ∈ Finset.Ioc 0 U, (q.divisors.card : ℝ) ^ s / (q.totient : ℝ)) ≤
        (harmonic U : ℝ) ^ (2 ^ (s + 1)) := by
    rw [← Finset.Icc_succ_left_eq_Ioc (0 : ℕ) U]
    calc
      (∑ q ∈ Finset.Icc 1 U, (q.divisors.card : ℝ) ^ s / (q.totient : ℝ)) ≤
          ∑ q ∈ Finset.Icc 1 U, (q.divisors.card : ℝ) ^ (s + 1) / (q : ℝ) := by
        apply Finset.sum_le_sum
        intro q hq
        have hqpos : 0 < q := (Finset.mem_Icc.mp hq).1
        have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hqpos
        have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hqpos)
        calc
          (q.divisors.card : ℝ) ^ s / (q.totient : ℝ) =
              ((q.divisors.card : ℝ) ^ s * ((q : ℝ) / q.totient)) / q := by
            field_simp [hqR.ne', hφ.ne']
          _ ≤ ((q.divisors.card : ℝ) ^ s * (q.divisors.card : ℝ)) / q :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (div_totient_le_card_divisors q)
                (pow_nonneg (Nat.cast_nonneg _) _)) hqR.le
          _ = (q.divisors.card : ℝ) ^ (s + 1) / q := by rw [pow_succ]
      _ ≤ ∑ q ∈ Finset.Icc 1 U,
          (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (2 ^ (s + 1))) q : ℝ) /
            (q : ℝ) := by
        apply Finset.sum_le_sum
        intro q hq
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
        exact_mod_cast card_divisors_pow_le_zeta_pow (s + 1) q
          (Finset.mem_Icc.mp hq).1
      _ ≤ (harmonic U : ℝ) ^ (2 ^ (s + 1)) :=
        sum_zeta_pow_div_le_harmonic_pow (2 ^ (s + 1)) U
  calc
    (∑ p ∈ S, ‖meanTerm f p.1 p.2 a‖) ≤
        ∑ p ∈ S, H p.1 p.2 / (p.1.totient : ℝ) := Finset.sum_le_sum hpoint
    _ ≤ ∑ p ∈ (Finset.Ioc 0 U).product (Finset.Ioc 0 V),
        H p.1 p.2 / (p.1.totient : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro p hp _
      exact div_nonneg (hH p.1 p.2 (Finset.mem_Ioc.mp (Finset.mem_product.mp hp).2).1)
        (Nat.cast_nonneg p.1.totient)
    _ = ∑ q ∈ Finset.Ioc 0 U,
        ∑ r ∈ Finset.Ioc 0 V, H q r / (q.totient : ℝ) := Finset.sum_product _ _ _
    _ ≤ ∑ q ∈ Finset.Ioc 0 U, K * (q.divisors.card : ℝ) ^ s / (q.totient : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right
        (hBV q (Finset.mem_Ioc.mp hq).1 (Finset.mem_Ioc.mp hq).2)
        (Nat.cast_nonneg q.totient)
    _ = K * ∑ q ∈ Finset.Ioc 0 U, (q.divisors.card : ℝ) ^ s / (q.totient : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ ≤ K * (harmonic U : ℝ) ^ (2 ^ (s + 1)) :=
      mul_le_mul_of_nonneg_left hmoment hK

-- PrimeGaps186.lean 111791 .. 112175
open scoped Classical in
theorem nonprincipal_character_sum_eq_primitive_conductors
    (q : ℕ) [NeZero q] {M : Type*} [AddCommMonoid M]
    (F : DirichletCharacter ℂ q → M) :
    (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1, F χ) =
      ∑ f ∈ q.divisors.attach.filter (fun f => 1 < f.1),
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f.1)).filter
            (fun ψ => ψ.IsPrimitive),
          F (DirichletCharacter.changeLevel (Nat.dvd_of_mem_divisors f.2) ψ)
:= by
  classical
  have hfiber (d : ℕ) (hd : d ∣ q) :
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.conductor = d), F χ) =
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            (fun ψ => ψ.IsPrimitive),
          F (DirichletCharacter.changeLevel hd ψ) := by
    symm
    refine Finset.sum_bij (fun ψ _ => DirichletCharacter.changeLevel hd ψ)
      ?_ ?_ ?_ ?_
    · intro ψ hψ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [DirichletCharacter.conductor_changeLevel]
      exact (DirichletCharacter.isPrimitive_def ψ).mp (Finset.mem_filter.mp hψ).2
    · intro ψ _ ξ _ h
      exact DirichletCharacter.changeLevel_injective hd h
    · intro χ hχ
      have hc : χ.conductor = d := (Finset.mem_filter.mp hχ).2
      subst d
      refine ⟨χ.primitiveCharacter, ?_, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, χ.primitiveCharacter_isPrimitive⟩
      · exact χ.changeLevel_primitiveCharacter
    · intro ψ _
      rfl
  let D : DirichletCharacter ℂ q → {d : ℕ // d ∈ q.divisors} :=
    fun χ => ⟨χ.conductor,
      Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne q⟩⟩
  have hD : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
      D χ ∈ q.divisors.attach.filter (fun d => 1 < d.1) := by
    intro χ hχ
    refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
    change 1 < χ.conductor
    have hc0 := χ.conductor_ne_zero
    have hc1 : χ.conductor ≠ 1 := by
      intro hc
      exact (Finset.mem_erase.mp hχ).1
        (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc)
    omega
  calc
    (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1, F χ) =
        ∑ d ∈ q.divisors.attach.filter (fun d => 1 < d.1),
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).filter
              (fun χ => D χ = d), F χ :=
      (Finset.sum_fiberwise_of_maps_to hD F).symm
    _ = ∑ d ∈ q.divisors.attach.filter (fun d => 1 < d.1),
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d.1)).filter
              (fun ψ => ψ.IsPrimitive),
            F (DirichletCharacter.changeLevel (Nat.dvd_of_mem_divisors d.2) ψ) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd1 : 1 < d.1 := (Finset.mem_filter.mp hd).2
      have hfilter :
          ((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).filter
              (fun χ => D χ = d) =
            (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ => χ.conductor = d.1) := by
        ext χ
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
          and_true, true_and]
        constructor
        · rintro ⟨_, hχ⟩
          exact congrArg Subtype.val hχ
        · intro hc
          refine ⟨?_, Subtype.ext hc⟩
          intro hχ
          subst χ
          have : 1 = d.1 := by
            simpa only [DirichletCharacter.conductor_one] using hc
          omega
      rw [hfilter]
      exact hfiber d.1 (Nat.dvd_of_mem_divisors d.2)

open scoped Classical in
theorem masked_finiteConvolution_changeLevel_pairing
    (α β : ℕ →₀ ℂ) (e f h : ℕ) (ψ : DirichletCharacter ℂ f) :
    (∑ n ∈ (finiteConvolution α β).support,
      if Nat.Coprime n h then
        finiteConvolution α β n *
          DirichletCharacter.changeLevel (Nat.dvd_mul_left f e) ψ (n : ZMod (e * f))
      else 0) =
      (∑ m ∈ α.support,
        if Nat.Coprime m (e * h) then α m * ψ (m : ZMod f) else 0) *
      (∑ n ∈ β.support,
        if Nat.Coprime n (e * h) then β n * ψ (n : ZMod f) else 0)
:= by
  classical
  have hlift (k : ℕ) :
      DirichletCharacter.changeLevel (Nat.dvd_mul_left f e) ψ
          (k : ZMod (e * f)) =
        if Nat.Coprime k e then ψ (k : ZMod f) else 0 := by
    by_cases hu : IsUnit (k : ZMod (e * f))
    · have he : Nat.Coprime k e :=
        (Nat.coprime_mul_iff_right.mp
          ((ZMod.isUnit_iff_coprime k (e * f)).mp hu)).1
      rw [ite_eq_left he]
      obtain ⟨u, hu⟩ := hu
      have hv := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ
        (Nat.dvd_mul_left f e) u
      rw [hu, ZMod.cast_natCast (Nat.dvd_mul_left f e)] at hv
      exact hv
    · rw [MulChar.map_nonunit _ hu]
      by_cases he : Nat.Coprime k e
      · have hf : ¬ Nat.Coprime k f := by
          intro hf
          exact hu ((ZMod.isUnit_iff_coprime k (e * f)).mpr
            (Nat.coprime_mul_iff_right.mpr ⟨he, hf⟩))
        rw [ite_eq_left he, MulChar.map_nonunit ψ
          ((ZMod.isUnit_iff_coprime k f).not.mpr hf)]
      · rw [ite_eq_right he]
  let K : ℕ → ℂ := fun k =>
    if Nat.Coprime k h then
      DirichletCharacter.changeLevel (Nat.dvd_mul_left f e) ψ
        (k : ZMod (e * f))
    else 0
  have hkernel (m n : ℕ) :
      α m * β n * K (m * n) =
        (if Nat.Coprime m (e * h) then α m * ψ (m : ZMod f) else 0) *
          (if Nat.Coprime n (e * h) then β n * ψ (n : ZMod f) else 0) := by
    simp only [K, hlift, Nat.cast_mul, map_mul,
      Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, mul_ite, ite_mul,
      zero_mul, mul_zero, ← ite_and, and_assoc, and_left_comm, and_comm,
      mul_mul_mul_comm]
  calc
    (∑ n ∈ (finiteConvolution α β).support,
        if Nat.Coprime n h then
          finiteConvolution α β n *
            DirichletCharacter.changeLevel (Nat.dvd_mul_left f e) ψ
              (n : ZMod (e * f))
        else 0) =
        ∑ n ∈ (finiteConvolution α β).support, finiteConvolution α β n * K n := by
      simp only [K, mul_ite, mul_zero]
    _ = ∑ m ∈ α.support, ∑ n ∈ β.support, α m * β n * K (m * n) :=
      finiteConvolution_pairing α β K
    _ = (∑ m ∈ α.support,
          if Nat.Coprime m (e * h) then α m * ψ (m : ZMod f) else 0) *
        (∑ n ∈ β.support,
          if Nat.Coprime n (e * h) then β n * ψ (n : ZMod f) else 0) := by
      simp_rw [hkernel, ← Finset.mul_sum, ← Finset.sum_mul]

open scoped Classical in
theorem sum_max_masked_finiteConvolution_discrepancy_le_conductor_sum
    (α β : ℕ →₀ ℂ) (Q h : ℕ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      ⨆ a : (ZMod q)ˣ,
        ‖fullDiscrepancy
          ((finiteConvolution α β).filter (fun n : ℕ => Nat.Coprime n h))
          q (a : ZMod q).val‖) ≤
      ∑ e ∈ Finset.Ioc 0 Q, (e.totient : ℝ)⁻¹ *
        ∑ f ∈ Finset.Ioc 1 (Q / e), (f.totient : ℝ)⁻¹ *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter
              (fun ψ => ψ.IsPrimitive),
            ‖(∑ m ∈ α.support,
                if Nat.Coprime m (e * h) then α m * ψ (m : ZMod f) else 0) *
              (∑ n ∈ β.support,
                if Nat.Coprime n (e * h) then β n * ψ (n : ZMod f) else 0)‖
:= by
  classical
  let g : ℕ →₀ ℂ :=
    (finiteConvolution α β).filter (fun n : ℕ => Nat.Coprime n h)
  let Z (q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
    ∑ n ∈ (finiteConvolution α β).support,
      if Nat.Coprime n h then finiteConvolution α β n * χ (n : ZMod q) else 0
  let T (e f : ℕ) : ℝ :=
    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter
        (fun ψ => ψ.IsPrimitive),
      ‖(∑ m ∈ α.support,
          if Nat.Coprime m (e * h) then α m * ψ (m : ZMod f) else 0) *
        (∑ n ∈ β.support,
          if Nat.Coprime n (e * h) then β n * ψ (n : ZMod f) else 0)‖
  let W (e f : ℕ) : ℝ := (e.totient : ℝ)⁻¹ * ((f.totient : ℝ)⁻¹ * T e f)
  have hT (e f : ℕ) : 0 ≤ T e f :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have htwist (q : ℕ) (χ : DirichletCharacter ℂ q) :
      (∑ n ∈ g.support, g n * χ (n : ZMod q)) = Z q χ := by
    change (∑ n ∈ (finiteConvolution α β).support.filter
        (fun n : ℕ => Nat.Coprime n h),
      ((finiteConvolution α β).filter (fun n : ℕ => Nat.Coprime n h)) n *
        χ (n : ZMod q)) = _
    simp only [Finset.sum_filter, Finsupp.filter_apply, Z, ite_mul, zero_mul,
      ← ite_and, and_self]
  have herase (q : ℕ) [NeZero q] :
      @Finset.erase (DirichletCharacter ℂ q)
          (fun x y => Classical.propDecidable (x = y)) Finset.univ 1 =
        (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1 :=
    congrArg
      (fun inst : DecidableEq (DirichletCharacter ℂ q) =>
        @Finset.erase (DirichletCharacter ℂ q) inst Finset.univ 1)
      (Subsingleton.elim _ _)
  have hchar (q : ℕ) (hq : 0 < q) (a : (ZMod q)ˣ) :
      fullDiscrepancy g q (a : ZMod q).val =
        (q.totient : ℂ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
            χ ((a : ZMod q)⁻¹) * Z q χ := by
    let : NeZero q := ⟨Nat.ne_of_gt hq⟩
    rw [herase q]
    have hp :
        (∑ n ∈ g.support,
          if (n : ZMod q) = (a : ZMod q) then g n else 0) =
          progressionMass g q (a : ZMod q).val := by
      change (∑ n ∈ g.support,
          if (n : ZMod q) = (a : ZMod q) then g n else 0) =
        ∑ n ∈ g.support,
          if n % q = (a : ZMod q).val % q then g n else 0
      apply Finset.sum_congr rfl
      intro n _
      have hc := ZMod.natCast_eq_natCast_iff' n (a : ZMod q).val q
      rw [ZMod.natCast_zmod_val] at hc
      simp only [hc]
    have hc :
        (∑ n ∈ g.support,
          if (n : ZMod q) = (a : ZMod q) then g n else 0) -
          (q.totient : ℂ)⁻¹ *
            (∑ n ∈ g.support, if Nat.Coprime n q then g n else 0) =
          (q.totient : ℂ)⁻¹ *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
              χ ((a : ZMod q)⁻¹) * ∑ n ∈ g.support, g n * χ (n : ZMod q) := by
      simpa only [Nat.coprime_one_right_eq_true, true_and, ite_true] using
        masked_discrepancy_eq_nonprincipal_character_sum
          q 1 (by decide) a g
    rw [hp] at hc
    simp_rw [htwist] at hc
    calc
      fullDiscrepancy g q (a : ZMod q).val =
          progressionMass g q (a : ZMod q).val -
            (q.totient : ℂ)⁻¹ * reducedMass g q := by
        rw [fullDiscrepancy, div_eq_mul_inv,
          mul_comm (reducedMass g q) ((q.totient : ℂ)⁻¹)]
      _ = (q.totient : ℂ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
            χ ((a : ZMod q)⁻¹) * Z q χ := hc
  have hqbound (q : ℕ) (hq : 0 < q) (a : (ZMod q)ˣ) :
      ‖fullDiscrepancy g q (a : ZMod q).val‖ ≤
        ∑ d ∈ q.divisors.attach.filter (fun d => 1 < d.1), W (q / d.1) d.1 := by
    let : NeZero q := ⟨Nat.ne_of_gt hq⟩
    have hnorm :
        ‖fullDiscrepancy g q (a : ZMod q).val‖ ≤
          (q.totient : ℝ)⁻¹ *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
              ‖Z q χ‖ := by
      rw [hchar q hq a, herase q, norm_mul, norm_inv, Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      exact norm_sum_le_of_le _ (fun χ _ => by
        rw [norm_mul, ZMod.inv_coe_unit,
          DirichletCharacter.unit_norm_eq_one, one_mul])
    rw [nonprincipal_character_sum_eq_primitive_conductors
      q (fun χ => ‖Z q χ‖)] at hnorm
    calc
      ‖fullDiscrepancy g q (a : ZMod q).val‖ ≤
          (q.totient : ℝ)⁻¹ *
            ∑ d ∈ q.divisors.attach.filter (fun d => 1 < d.1),
              ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d.1)).filter
                  (fun ψ => ψ.IsPrimitive),
                ‖Z q (DirichletCharacter.changeLevel
                  (Nat.dvd_of_mem_divisors d.2) ψ)‖ := hnorm
      _ = ∑ d ∈ q.divisors.attach.filter (fun d => 1 < d.1),
            (q.totient : ℝ)⁻¹ * T (q / d.1) d.1 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        apply congrArg (fun x : ℝ => (q.totient : ℝ)⁻¹ * x)
        dsimp only [T]
        apply Finset.sum_congr rfl
        intro ψ _
        have hp := masked_finiteConvolution_changeLevel_pairing α β
          (q / d.1) d.1 h ψ
        have htransport (q' : ℕ) (he : q / d.1 * d.1 = q') (hd' : d.1 ∣ q') :
            Z q' (DirichletCharacter.changeLevel hd' ψ) =
              Z (q / d.1 * d.1)
                (DirichletCharacter.changeLevel (Nat.dvd_mul_left d.1 (q / d.1)) ψ) := by
          subst q'
          rfl
        rw [htransport q (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors d.2))
          (Nat.dvd_of_mem_divisors d.2)]
        exact congrArg norm hp
      _ ≤ ∑ d ∈ q.divisors.attach.filter (fun d => 1 < d.1),
            W (q / d.1) d.1 := by
        apply Finset.sum_le_sum
        intro d _
        have hd : d.1 ∣ q := Nat.dvd_of_mem_divisors d.2
        have hdpos : 0 < d.1 := Nat.pos_of_mem_divisors d.2
        have hepos : 0 < q / d.1 :=
          Nat.div_pos (Nat.le_of_dvd hq hd) hdpos
        have hφe : 0 < ((q / d.1).totient : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr hepos
        have hφd : 0 < (d.1.totient : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr hdpos
        have hφ :
            ((q / d.1).totient : ℝ) * (d.1.totient : ℝ) ≤ (q.totient : ℝ) := by
          have hn := Nat.totient_super_multiplicative (q / d.1) d.1
          rw [Nat.div_mul_cancel hd] at hn
          exact_mod_cast hn
        have hi :
            (q.totient : ℝ)⁻¹ ≤
              ((q / d.1).totient : ℝ)⁻¹ * (d.1.totient : ℝ)⁻¹ := by
          have hn := one_div_le_one_div_of_le (mul_pos hφe hφd) hφ
          simpa only [one_div, mul_inv_rev, mul_comm] using hn
        simpa only [W, mul_assoc] using
          mul_le_mul_of_nonneg_right hi (hT (q / d.1) d.1)
  have hreindex :
      (∑ q ∈ Finset.Ioc 0 Q,
        ∑ d ∈ q.divisors.attach.filter (fun d => 1 < d.1), W (q / d.1) d.1) =
        ∑ e ∈ Finset.Ioc 0 Q, ∑ f ∈ Finset.Ioc 1 (Q / e), W e f := by
    let S : Finset (ℕ × ℕ) := Finset.Ioc 0 Q ×ˢ Finset.Ioc 0 Q
    let F : ℕ × ℕ → ℝ := fun p => if 1 < p.2 then W p.1 p.2 else 0
    let P : Finset (ℕ × ℕ) :=
      (S.filter (fun p => p.1 * p.2 ∈ Finset.Ioc 0 Q)).filter (fun p => 1 < p.2)
    have hP (p : ℕ × ℕ) :
        p ∈ P ↔ p.1 ∈ Finset.Ioc 0 Q ∧ p.2 ∈ Finset.Ioc 1 (Q / p.1) := by
      dsimp only [P, S]
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨he, _⟩, hp⟩, hf⟩
        refine ⟨he, hf, ?_⟩
        apply (Nat.le_div_iff_mul_le he.1).mpr
        simpa only [Nat.mul_comm] using hp.2
      · rintro ⟨he, hf⟩
        have hfpos : 0 < p.2 := lt_trans Nat.zero_lt_one hf.1
        have hp : p.1 * p.2 ≤ Q := by
          have hm := (Nat.le_div_iff_mul_le he.1).mp hf.2
          simpa only [Nat.mul_comm] using hm
        exact ⟨⟨⟨he, ⟨hfpos, le_trans hf.2 (Nat.div_le_self _ _)⟩⟩,
          ⟨Nat.mul_pos he.1 hfpos, hp⟩⟩, hf.1⟩
    calc
      (∑ q ∈ Finset.Ioc 0 Q,
          ∑ d ∈ q.divisors.attach.filter (fun d => 1 < d.1),
            W (q / d.1) d.1) =
          ∑ q ∈ Finset.Ioc 0 Q,
            ∑ d ∈ q.divisors, if 1 < d then W (q / d) d else 0 := by
        apply Finset.sum_congr rfl
        intro q _
        rw [Finset.sum_filter]
        exact Finset.sum_attach q.divisors (fun d => if 1 < d then W (q / d) d else 0)
      _ = ∑ q ∈ Finset.Ioc 0 Q, ∑ p ∈ q.divisorsAntidiagonal, F p := by
        apply Finset.sum_congr rfl
        intro q _
        exact (Nat.sum_divisorsAntidiagonal'
          (fun e f => if 1 < f then W e f else 0)).symm
      _ = ∑ q ∈ Finset.Ioc 0 Q,
          ∑ p ∈ S.filter (fun p => p.1 * p.2 = q), F p := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le
          (Nat.ne_of_gt (Finset.mem_Ioc.mp hq).1) (Finset.mem_Ioc.mp hq).2]
      _ = ∑ p ∈ S.filter (fun p => p.1 * p.2 ∈ Finset.Ioc 0 Q), F p :=
        Finset.sum_fiberwise_eq_sum_filter S (Finset.Ioc 0 Q)
          (fun p => p.1 * p.2) F
      _ = ∑ p ∈ P, W p.1 p.2 :=
        (Finset.sum_filter
          (s := S.filter (fun p => p.1 * p.2 ∈ Finset.Ioc 0 Q))
          (fun p : ℕ × ℕ => 1 < p.2) (fun p => W p.1 p.2)).symm
      _ = ∑ e ∈ Finset.Ioc 0 Q, ∑ f ∈ Finset.Ioc 1 (Q / e), W e f :=
        Finset.sum_finset_product' P (Finset.Ioc 0 Q)
          (fun e => Finset.Ioc 1 (Q / e)) hP
  calc
    (∑ q ∈ Finset.Ioc 0 Q,
        ⨆ a : (ZMod q)ˣ, ‖fullDiscrepancy g q (a : ZMod q).val‖) ≤
        ∑ q ∈ Finset.Ioc 0 Q,
          ∑ d ∈ q.divisors.attach.filter (fun d => 1 < d.1),
            W (q / d.1) d.1 := by
      apply Finset.sum_le_sum
      intro q hq
      apply ciSup_le
      intro a
      exact hqbound q (Finset.mem_Ioc.mp hq).1 a
    _ = ∑ e ∈ Finset.Ioc 0 Q, ∑ f ∈ Finset.Ioc 1 (Q / e), W e f := hreindex
    _ = ∑ e ∈ Finset.Ioc 0 Q, (e.totient : ℝ)⁻¹ *
        ∑ f ∈ Finset.Ioc 1 (Q / e), (f.totient : ℝ)⁻¹ *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter
              (fun ψ => ψ.IsPrimitive),
            ‖(∑ m ∈ α.support,
                if Nat.Coprime m (e * h) then α m * ψ (m : ZMod f) else 0) *
              (∑ n ∈ β.support,
                if Nat.Coprime n (e * h) then β n * ψ (n : ZMod f) else 0)‖ := by
      simp only [W, T, Finset.mul_sum]

-- PrimeGaps186.lean 114601 .. 115321
open scoped Classical in
theorem balanced_bv_masked_uniform_log_saving
    {ι : Type*} (M N : ℝ → ι → ℝ)
    (α β : ℝ → ι → ℕ →₀ ℂ)
    (c C W η X₀ : ℝ) (k s : ℕ)
    (hc : 0 < c) (hC : 1 ≤ C) (hW : 0 ≤ W)
    (hη : 0 < η) (hX₀ : Real.exp 1 ≤ X₀)
    (hscale : ∀ x : ℝ, X₀ ≤ x → ∀ i : ι,
      x / C ≤ M x i * N x i ∧
      M x i * N x i ≤ C * x ∧
      x ^ η ≤ M x i ∧ x ^ η ≤ N x i)
    (hsupport : ∀ x : ℝ, X₀ ≤ x → ∀ i : ι,
      (∀ n ∈ (α x i).support,
        c * M x i ≤ (n : ℝ) ∧ (n : ℝ) ≤ C * M x i) ∧
      (∀ n ∈ (β x i).support,
        c * N x i ≤ (n : ℝ) ∧ (n : ℝ) ≤ C * N x i))
    (hcoeff : ∀ x : ℝ, X₀ ≤ x → ∀ i : ι, ∀ n : ℕ,
      ‖α x i n‖ ≤ W * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ k ∧
      ‖β x i n‖ ≤ W * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ k)
    (hSW : ∀ A : ℝ, 0 < A →
      ∃ KSW XSW : ℝ, 0 < KSW ∧ X₀ ≤ XSW ∧
        ∀ x : ℝ, XSW ≤ x → ∀ i : ι,
        ∀ q r a : ℕ, 0 < q → 0 < r → Nat.Coprime a q →
          ‖fullDiscrepancy
              ((β x i).filter (fun n : ℕ => Nat.Coprime n r)) q a‖ ≤
            KSW * ((q * r).divisors.card : ℝ) ^ s * N x i /
              (Real.log x) ^ A) :
    ∀ A : ℝ, 0 < A →
      ∃ B K X : ℝ, 0 < B ∧ 0 < K ∧ X₀ ≤ X ∧
        ∀ x : ℝ, X ≤ x → ∀ i : ι,
        ∀ h : ℕ, 0 < h →
          (∑ q ∈ Finset.Ioc 0
              (Nat.floor (Real.sqrt x / (Real.log x) ^ B)),
            ⨆ a : (ZMod q)ˣ,
              ‖fullDiscrepancy
                  ((finiteConvolution (α x i) (β x i)).filter
                    (fun n : ℕ => Nat.Coprime n h))
                  q (a : ZMod q).val‖) ≤
            K * (h.divisors.card : ℝ) ^ s * x / (Real.log x) ^ A
:= by
  classical
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  let Rlog : ℝ := 2 + Real.log (2 * C ^ 2)
  have hbase : 1 ≤ 2 * C ^ 2 := by nlinarith [sq_nonneg (C - 1)]
  have hRlog2 : 2 ≤ Rlog := by
    dsimp only [Rlog]
    linarith [Real.log_nonneg hbase]
  have hRlog0 : 0 ≤ Rlog := le_trans (by norm_num) hRlog2
  have hreciprocal_moment (j Q : ℕ) :
      (∑ e ∈ Finset.Ioc 0 Q,
        (e.divisors.card : ℝ) ^ j / (e.totient : ℝ)) ≤
          (harmonic Q : ℝ) ^ (2 ^ (j + 1)) := by
    rw [← Finset.Icc_succ_left_eq_Ioc (0 : ℕ) Q]
    calc
      (∑ e ∈ Finset.Icc 1 Q,
          (e.divisors.card : ℝ) ^ j / (e.totient : ℝ)) ≤
          ∑ e ∈ Finset.Icc 1 Q, (e.divisors.card : ℝ) ^ (j + 1) / (e : ℝ) := by
        apply Finset.sum_le_sum
        intro e he
        have hepos : 0 < e := (Finset.mem_Icc.mp he).1
        have heR : 0 < (e : ℝ) := Nat.cast_pos.mpr hepos
        have hφ : 0 < (e.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hepos)
        calc
          (e.divisors.card : ℝ) ^ j / (e.totient : ℝ) =
              ((e.divisors.card : ℝ) ^ j * ((e : ℝ) / e.totient)) / e := by
            field_simp [heR.ne', hφ.ne']
          _ ≤ ((e.divisors.card : ℝ) ^ j * (e.divisors.card : ℝ)) / e :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (div_totient_le_card_divisors e)
                (pow_nonneg (Nat.cast_nonneg _) _)) heR.le
          _ = (e.divisors.card : ℝ) ^ (j + 1) / e := by rw [pow_succ]
      _ ≤ ∑ e ∈ Finset.Icc 1 Q,
          (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (2 ^ (j + 1))) e : ℝ) /
            (e : ℝ) := by
        apply Finset.sum_le_sum
        intro e he
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg e)
        exact_mod_cast card_divisors_pow_le_zeta_pow (j + 1) e
          (Finset.mem_Icc.mp he).1
      _ ≤ (harmonic Q : ℝ) ^ (2 ^ (j + 1)) :=
        sum_zeta_pow_div_le_harmonic_pow (2 ^ (j + 1)) Q
  have hceil_geometry (T : ℝ) (hT : 1 ≤ T) (u : ℕ →₀ ℂ)
      (hsu : ∀ n ∈ u.support, 0 < n ∧ (n : ℝ) ≤ C * T) :
      (0 < ⌈C * T⌉₊ ∧ (⌈C * T⌉₊ : ℝ) ≤ 2 * C * T) ∧
        u.support ⊆ Finset.Ioc 0 ⌈C * T⌉₊ := by
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    have hCT : 1 ≤ C * T :=
      hT.trans (le_mul_of_one_le_left hTpos.le hC)
    refine ⟨⟨Nat.ceil_pos.mpr (mul_pos hCpos hTpos), ?_⟩, ?_⟩
    · have hceil := Nat.ceil_lt_add_one (mul_nonneg hCpos.le hTpos.le)
      linarith
    · intro n hn
      exact Finset.mem_Ioc.mpr ⟨(hsu n hn).1,
        Nat.cast_le.mp ((hsu n hn).2.trans (Nat.le_ceil (C * T)))⟩
  have hcoefficient_moment (j : ℕ) (x T : ℝ)
      (hx : Real.exp 1 ≤ x) (hT : 1 ≤ T) (hTx : T ≤ C * x)
      (u : ℕ →₀ ℂ)
      (hsu : ∀ n ∈ u.support, 0 < n ∧ (n : ℝ) ≤ C * T)
      (hcu : ∀ n ∈ u.support,
        ‖u n‖ ≤ W * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ k) :
      (∑ n ∈ u.support, ‖u n‖ ^ j) ≤
        2 * C * W ^ j * Rlog ^ (2 ^ (k * j) - 1) * T *
          (Real.log x) ^ (k * j + (2 ^ (k * j) - 1)) := by
    let L : ℝ := Real.log x
    let P : ℕ := ⌈C * T⌉₊
    let b : ℕ := 2 ^ (k * j) - 1
    have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hL : 1 ≤ L := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
    have hL0 : 0 ≤ L := le_trans zero_le_one hL
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    obtain ⟨⟨hPpos, hP⟩, huP⟩ := hceil_geometry T hT u hsu
    have huP' : u.support ⊆ Finset.Icc 1 P := by
      intro n hn
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ioc.mp (huP hn)).1,
        (Finset.mem_Ioc.mp (huP hn)).2⟩
    have hPx : (P : ℝ) ≤ 2 * C ^ 2 * x := by
      calc
        (P : ℝ) ≤ 2 * C * T := hP
        _ ≤ 2 * C * (C * x) := mul_le_mul_of_nonneg_left hTx (by positivity)
        _ = 2 * C ^ 2 * x := by ring
    have hPlog0 : 0 ≤ 1 + Real.log (P : ℝ) := by
      have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hPpos
      linarith [Real.log_nonneg hP1]
    have hPlog : 1 + Real.log (P : ℝ) ≤ Rlog * L := by
      have hpR : 0 < (P : ℝ) := Nat.cast_pos.mpr hPpos
      have hcc : 0 < 2 * C ^ 2 := by positivity
      have hh := Real.log_le_log hpR hPx
      rw [Real.log_mul hcc.ne' hxpos.ne'] at hh
      have hprod := mul_nonneg (Real.log_nonneg hbase) (sub_nonneg.mpr hL)
      dsimp only [Rlog, L] at *
      nlinarith
    have hpoint (n : ℕ) (hn : n ∈ u.support) :
        ‖u n‖ ^ j ≤ W ^ j * (n.divisors.card : ℝ) ^ (k * j) * L ^ (k * j) := by
      simpa only [mul_pow, ← pow_mul] using
        pow_le_pow_left₀ (norm_nonneg (u n)) (hcu n hn) j
    have hsum :
        (∑ n ∈ u.support, ‖u n‖ ^ j) ≤
          W ^ j * (∑ n ∈ Finset.Icc 1 P, (n.divisors.card : ℝ) ^ (k * j)) *
            L ^ (k * j) := by
      calc
        (∑ n ∈ u.support, ‖u n‖ ^ j) ≤
            ∑ n ∈ u.support, W ^ j * (n.divisors.card : ℝ) ^ (k * j) *
              L ^ (k * j) := Finset.sum_le_sum hpoint
        _ = W ^ j * (∑ n ∈ u.support, (n.divisors.card : ℝ) ^ (k * j)) *
            L ^ (k * j) := by rw [Finset.mul_sum, Finset.sum_mul]
        _ ≤ W ^ j * (∑ n ∈ Finset.Icc 1 P, (n.divisors.card : ℝ) ^ (k * j)) *
            L ^ (k * j) := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hL0 _)
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hW _)
          exact Finset.sum_le_sum_of_subset_of_nonneg huP'
            (fun n _ _ => pow_nonneg (Nat.cast_nonneg _) _)
    change (∑ n ∈ u.support, ‖u n‖ ^ j) ≤
      2 * C * W ^ j * Rlog ^ b * T * L ^ (k * j + b)
    calc
      (∑ n ∈ u.support, ‖u n‖ ^ j) ≤
          W ^ j * (∑ n ∈ Finset.Icc 1 P, (n.divisors.card : ℝ) ^ (k * j)) *
            L ^ (k * j) := hsum
      _ ≤ W ^ j * ((P : ℝ) * (1 + Real.log (P : ℝ)) ^ b) * L ^ (k * j) := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hL0 _)
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hW _)
        exact sum_card_divisors_pow_le_mul_log_pow (k * j) P
      _ ≤ W ^ j * ((2 * C * T) * (Rlog * L) ^ b) * L ^ (k * j) := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hL0 _)
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hW _)
        exact mul_le_mul hP (pow_le_pow_left₀ hPlog0 hPlog b)
          (pow_nonneg hPlog0 _) (by positivity)
      _ = 2 * C * W ^ j * Rlog ^ b * T * L ^ (k * j + b) := by
        rw [mul_pow, pow_add]
        ring
  have hlarge_conductor := balanced_bv_large_conductor
  have hsmall_conductor := balanced_bv_small_conductor s
  have hlarge_geometry := balanced_bv_large_geometry C η hCpos
  have hfinite_bound (u v : ℕ →₀ ℂ) (P R Q F h : ℕ)
      (Lα K N₀ : ℝ) (hQ : 1 ≤ Q) (hF : 1 ≤ F) (hh : 0 < h)
      (huP : u.support ⊆ Finset.Ioc 0 P) (hvR : v.support ⊆ Finset.Ioc 0 R)
      (hLα : 0 ≤ Lα) (hK : 0 ≤ K) (hN₀ : 0 ≤ N₀)
      (hu : (∑ n ∈ u.support, ‖u n‖) ≤ Lα)
      (hv : ∀ q r a : ℕ, 0 < q → 0 < r → Nat.Coprime a q →
        ‖fullDiscrepancy (v.filter (fun n : ℕ => Nat.Coprime n r)) q a‖ ≤
          K * ((q * r).divisors.card : ℝ) ^ s * N₀) :
      (∑ q ∈ Finset.Ioc 0 Q, ⨆ a : (ZMod q)ˣ,
        ‖fullDiscrepancy ((finiteConvolution u v).filter
          (fun n : ℕ => Nat.Coprime n h)) q (a : ZMod q).val‖) ≤
        Lα * K * N₀ * (h.divisors.card : ℝ) ^ s * (F : ℝ) ^ (s + 2) *
            (harmonic Q : ℝ) ^ (2 ^ (s + 1)) +
          ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
            Real.sqrt (∑ m ∈ u.support, ‖u m‖ ^ 2) *
            Real.sqrt (∑ n ∈ v.support, ‖v n‖ ^ 2) *
            (2 * Real.sqrt (P : ℝ) * Real.sqrt (R : ℝ) / (F : ℝ) +
              2 * (Real.sqrt (P : ℝ) + Real.sqrt (R : ℝ)) + 4 * (Q : ℝ)) *
            (harmonic Q : ℝ) ^ 2 := by
    let Z (e f : ℕ) : ℝ := (f.totient : ℝ)⁻¹ *
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter
          (fun ψ => ψ.IsPrimitive),
        ‖(∑ m ∈ u.support,
            if Nat.Coprime m (e * h) then u m * ψ (m : ZMod f) else 0) *
          (∑ n ∈ v.support,
            if Nat.Coprime n (e * h) then v n * ψ (n : ZMod f) else 0)‖
    let T : ℝ := Lα * K * N₀ * (h.divisors.card : ℝ) ^ s * (F : ℝ) ^ (s + 2)
    let V : ℝ := ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
      Real.sqrt (∑ m ∈ u.support, ‖u m‖ ^ 2) *
      Real.sqrt (∑ n ∈ v.support, ‖v n‖ ^ 2) *
      (2 * Real.sqrt (P : ℝ) * Real.sqrt (R : ℝ) / (F : ℝ) +
        2 * (Real.sqrt (P : ℝ) + Real.sqrt (R : ℝ)) + 4 * (Q : ℝ))
    have hT : 0 ≤ T := by dsimp only [T]; positivity
    have hV : 0 ≤ V := by dsimp only [V]; positivity
    have hsplit (e : ℕ) :
        (∑ f ∈ Finset.Ioc 1 (Q / e), Z e f) =
          (∑ f ∈ (Finset.Ioc 1 (Q / e)).filter (fun f => f ≤ F), Z e f) +
            ∑ f ∈ (Finset.Ioc 1 (Q / e)).filter (fun f => F < f), Z e f := by
      simpa only [not_le] using
        (Finset.sum_filter_add_sum_filter_not (Finset.Ioc 1 (Q / e))
          (fun f => f ≤ F) (Z e)).symm
    have hpoint (e : ℕ) (he : e ∈ Finset.Ioc 0 Q) :
        (e.totient : ℝ)⁻¹ * (∑ f ∈ Finset.Ioc 1 (Q / e), Z e f) ≤
          T * ((e.divisors.card : ℝ) ^ s / (e.totient : ℝ)) +
            V * (e.totient : ℝ)⁻¹ := by
      have hepos : 0 < e := (Finset.mem_Ioc.mp he).1
      have hsmall := hsmall_conductor u v F (Q / e) e h Lα K N₀
        hF hepos hh hLα hK hN₀ hu hv
      have hlarge := hlarge_conductor u v P R Q F (e * h) (Q / e)
        huP hvR hQ hF (Nat.div_le_self Q e)
      change (∑ f ∈ (Finset.Ioc 1 (Q / e)).filter (fun f => f ≤ F), Z e f) ≤
        Lα * K * N₀ * (e.divisors.card : ℝ) ^ s * (h.divisors.card : ℝ) ^ s *
          (F : ℝ) ^ (s + 2) at hsmall
      change (∑ f ∈ (Finset.Ioc 1 (Q / e)).filter (fun f => F < f), Z e f) ≤ V
        at hlarge
      rw [hsplit]
      calc
        (e.totient : ℝ)⁻¹ *
            ((∑ f ∈ (Finset.Ioc 1 (Q / e)).filter (fun f => f ≤ F), Z e f) +
              ∑ f ∈ (Finset.Ioc 1 (Q / e)).filter (fun f => F < f), Z e f) ≤
            (e.totient : ℝ)⁻¹ *
              (Lα * K * N₀ * (e.divisors.card : ℝ) ^ s *
                (h.divisors.card : ℝ) ^ s * (F : ℝ) ^ (s + 2) + V) :=
          mul_le_mul_of_nonneg_left (add_le_add hsmall hlarge)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = T * ((e.divisors.card : ℝ) ^ s / (e.totient : ℝ)) +
            V * (e.totient : ℝ)⁻¹ := by
          dsimp only [T]
          rw [div_eq_mul_inv]
          ring
    have hrecip : (∑ e ∈ Finset.Ioc 0 Q, (e.totient : ℝ)⁻¹) ≤
        (harmonic Q : ℝ) ^ 2 := by
      simpa only [pow_zero, one_div, Nat.zero_add, pow_one] using hreciprocal_moment 0 Q
    change (∑ q ∈ Finset.Ioc 0 Q, ⨆ a : (ZMod q)ˣ,
      ‖fullDiscrepancy ((finiteConvolution u v).filter
        (fun n : ℕ => Nat.Coprime n h)) q (a : ZMod q).val‖) ≤
      T * (harmonic Q : ℝ) ^ (2 ^ (s + 1)) + V * (harmonic Q : ℝ) ^ 2
    calc
      (∑ q ∈ Finset.Ioc 0 Q, ⨆ a : (ZMod q)ˣ,
          ‖fullDiscrepancy ((finiteConvolution u v).filter
            (fun n : ℕ => Nat.Coprime n h)) q (a : ZMod q).val‖) ≤
          ∑ e ∈ Finset.Ioc 0 Q, (e.totient : ℝ)⁻¹ *
            ∑ f ∈ Finset.Ioc 1 (Q / e), Z e f :=
        sum_max_masked_finiteConvolution_discrepancy_le_conductor_sum u v Q h
      _ ≤ ∑ e ∈ Finset.Ioc 0 Q,
          (T * ((e.divisors.card : ℝ) ^ s / (e.totient : ℝ)) +
            V * (e.totient : ℝ)⁻¹) := Finset.sum_le_sum hpoint
      _ = T * (∑ e ∈ Finset.Ioc 0 Q, (e.divisors.card : ℝ) ^ s / (e.totient : ℝ)) +
          V * (∑ e ∈ Finset.Ioc 0 Q, (e.totient : ℝ)⁻¹) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ T * (harmonic Q : ℝ) ^ (2 ^ (s + 1)) + V * (harmonic Q : ℝ) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left (hreciprocal_moment s Q) hT)
          (mul_le_mul_of_nonneg_left hrecip hV)
  have hlog_threshold (D : ℝ) (hD : 0 < D) :
      ∀ᶠ x : ℝ in Filter.atTop,
        Real.exp 1 ≤ x ∧ 2 ≤ (Real.log x) ^ D ∧
          (Real.log x) ^ D ≤ x ^ (η / 2) := by
    have hlarge : ∀ᶠ x : ℝ in Filter.atTop, 2 ≤ (Real.log x) ^ D :=
      ((tendsto_rpow_atTop hD).comp Real.tendsto_log_atTop).eventually_ge_atTop 2
    have hsmall := (isLittleO_log_rpow_rpow_atTop D (half_pos hη)).bound
      (by norm_num : (0 : ℝ) < 1)
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1), hlarge, hsmall]
      with x hx hlarge hsmall
    refine ⟨hx, hlarge, ?_⟩
    have hx0 : 0 ≤ x := (lt_of_lt_of_le (Real.exp_pos 1) hx).le
    have hpow0 : 0 ≤ (Real.log x) ^ D := le_trans (by norm_num) hlarge
    simpa only [Real.norm_of_nonneg hpow0,
      Real.norm_of_nonneg (Real.rpow_nonneg hx0 (η / 2)), one_mul] using hsmall
  have hlog_sums (x : ℝ) (Q : ℕ) (hx : Real.exp 1 ≤ x)
      (hQ : 1 ≤ Q) (hQx : (Q : ℝ) ≤ x) :
      (harmonic Q : ℝ) ≤ 2 * Real.log x ∧
        ((Nat.log 2 Q + 1 : ℕ) : ℝ) ≤
          (2 + 1 / Real.log 2) * Real.log x := by
    have hlogx : 1 ≤ Real.log x := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
    have hQpos : 0 < (Q : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hQ)
    have hlogQ : Real.log (Q : ℝ) ≤ Real.log x :=
      Real.log_le_log hQpos hQx
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    constructor
    · exact (harmonic_le_one_add_log Q).trans (by linarith)
    · have hnat : (Nat.log 2 Q : ℝ) ≤ Real.log (Q : ℝ) / Real.log 2 := by
        simpa only [Real.logb, Nat.cast_ofNat] using Real.natLog_le_logb Q 2
      have hnatx : (Nat.log 2 Q : ℝ) ≤ Real.log x / Real.log 2 :=
        hnat.trans (div_le_div_of_nonneg_right hlogQ hlog2.le)
      rw [Nat.cast_add, Nat.cast_one]
      calc
        (Nat.log 2 Q : ℝ) + 1 ≤ Real.log x / Real.log 2 + 1 :=
          by linarith only [hnatx]
        _ ≤ (2 + 1 / Real.log 2) * Real.log x := by
          have hdiv : Real.log x / Real.log 2 = (1 / Real.log 2) * Real.log x := by
            ring
          rw [hdiv]
          nlinarith
  have hpower_saving (L a A D : ℝ) (hL : 1 ≤ L) (hD : A + a ≤ D) :
      L ^ a / L ^ D ≤ 1 / L ^ A := by
    have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
    calc
      L ^ a / L ^ D = L ^ (a - D) := (Real.rpow_sub hLpos a D).symm
      _ ≤ L ^ (-A) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
      _ = 1 / L ^ A := by rw [Real.rpow_neg hLpos.le, one_div]
  intro A hA
  let p₁ : ℕ := k + (2 ^ k - 1)
  let p₂ : ℕ := 2 * k + (2 ^ (2 * k) - 1)
  let ρ : ℕ := 2 ^ (s + 1)
  let Acoef : ℝ := 2 * C * W * Rlog ^ (2 ^ k - 1)
  let Ecoef : ℝ := 2 * C * W ^ 2 * Rlog ^ (2 ^ (2 * k) - 1)
  let J : ℝ := 2 + 1 / Real.log 2
  let G : ℝ := 8 * C ^ 2 + 4 * C * Real.sqrt (2 * C) + 4 * Real.sqrt C
  let D : ℝ := A + p₂ + 4
  let A' : ℝ := A + p₁ + ρ + (s + 2 : ℕ) * D + 1
  have hAcoef : 0 ≤ Acoef := by dsimp only [Acoef]; positivity
  have hEcoef : 0 ≤ Ecoef := by dsimp only [Ecoef]; positivity
  have hJ : 0 ≤ J := by
    dsimp only [J]
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  have hA' : 0 < A' := by dsimp only [A']; positivity
  obtain ⟨KSW, XSW, hKSW, hXSW, hSW'⟩ := hSW A' hA'
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp (hlog_threshold D hD)
  let Ks : ℝ := C * Acoef * KSW * 2 ^ ρ
  let Kl : ℝ := 4 * J * Ecoef * G
  have hKs : 0 ≤ Ks := by dsimp only [Ks]; positivity
  have hKl : 0 ≤ Kl := by dsimp only [Kl]; positivity
  refine ⟨D, 1 + Ks + Kl, max X₀ (max XSW X₁), hD, by positivity,
    le_max_left _ _, ?_⟩
  intro x hx i h hh
  have hx₀ : X₀ ≤ x := (le_max_left _ _).trans hx
  have hxSW : XSW ≤ x := (le_max_left XSW X₁).trans ((le_max_right _ _).trans hx)
  have hx₁ : X₁ ≤ x := (le_max_right XSW X₁).trans ((le_max_right _ _).trans hx)
  obtain ⟨_, hLD2, hLDsmall⟩ := hX₁ x hx₁
  have hxexp : Real.exp 1 ≤ x := hX₀.trans hx₀
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxexp
  have hx1 : 1 ≤ x := by
    exact (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 1)).trans hxexp
  let L : ℝ := Real.log x
  let Q : ℕ := ⌊Real.sqrt x / L ^ D⌋₊
  let F : ℕ := ⌊L ^ D⌋₊
  let P : ℕ := ⌈C * M x i⌉₊
  let R : ℕ := ⌈C * N x i⌉₊
  have hL1 : 1 ≤ L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxexp
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hLDpos : 0 < L ^ D := Real.rpow_pos_of_pos hLpos D
  have hLApos : 0 < L ^ A := Real.rpow_pos_of_pos hLpos A
  have hLA'pos : 0 < L ^ A' := Real.rpow_pos_of_pos hLpos A'
  have hF : 1 ≤ F := (Nat.one_le_floor_iff (L ^ D)).mpr (by linarith)
  have hFupper : (F : ℝ) ≤ L ^ D := Nat.floor_le hLDpos.le
  have hFlower : L ^ D / 2 ≤ (F : ℝ) := by
    have hf := Nat.lt_floor_add_one (L ^ D)
    change L ^ D < (F : ℝ) + 1 at hf
    change 2 ≤ L ^ D at hLD2
    linarith
  have hQcut : (Q : ℝ) ≤ Real.sqrt x / L ^ D :=
    Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) hLDpos.le)
  have hQx : (Q : ℝ) ≤ x := by
    calc
      (Q : ℝ) ≤ Real.sqrt x / L ^ D := hQcut
      _ ≤ Real.sqrt x := div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hL1 hD.le)
      _ ≤ x := Real.sqrt_le_self_iff.mpr (Or.inr hx1)
  have hτh : 1 ≤ (h.divisors.card : ℝ) ^ s := by
    apply one_le_pow₀
    exact_mod_cast Finset.one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr (Nat.ne_of_gt hh)⟩
  change (∑ q ∈ Finset.Ioc 0 Q, ⨆ a : (ZMod q)ˣ,
    ‖fullDiscrepancy ((finiteConvolution (α x i) (β x i)).filter
      (fun n : ℕ => Nat.Coprime n h)) q (a : ZMod q).val‖) ≤
    (1 + Ks + Kl) * (h.divisors.card : ℝ) ^ s * x / L ^ A
  by_cases hQzero : Q = 0
  · simp only [hQzero, Finset.Ioc_self, Finset.sum_empty]
    positivity
  have hQ : 1 ≤ Q := Nat.pos_of_ne_zero hQzero
  obtain ⟨hH, hcount⟩ := hlog_sums x Q hxexp hQ hQx
  change (harmonic Q : ℝ) ≤ 2 * L at hH
  change ((Nat.log 2 Q + 1 : ℕ) : ℝ) ≤ J * L at hcount
  have hH0 : 0 ≤ (harmonic Q : ℝ) := by
    exact_mod_cast (harmonic_pos hQzero).le
  obtain ⟨_, hMN, hM, hN⟩ := hscale x hx₀ i
  have hM1 : 1 ≤ M x i := (Real.one_le_rpow hx1 hη.le).trans hM
  have hN1 : 1 ≤ N x i := (Real.one_le_rpow hx1 hη.le).trans hN
  have hMpos : 0 < M x i := lt_of_lt_of_le zero_lt_one hM1
  have hNpos : 0 < N x i := lt_of_lt_of_le zero_lt_one hN1
  have hMx : M x i ≤ C * x :=
    (le_mul_of_one_le_right hMpos.le hN1).trans hMN
  have hNx : N x i ≤ C * x := by
    calc
      N x i ≤ M x i * N x i := le_mul_of_one_le_left hNpos.le hM1
      _ ≤ C * x := hMN
  obtain ⟨hαsupport, hβsupport⟩ := hsupport x hx₀ i
  have hαpos : ∀ n ∈ (α x i).support, 0 < n ∧ (n : ℝ) ≤ C * M x i := by
    intro n hn
    exact ⟨Nat.cast_pos.mp ((mul_pos hc hMpos).trans_le (hαsupport n hn).1),
      (hαsupport n hn).2⟩
  have hβpos : ∀ n ∈ (β x i).support, 0 < n ∧ (n : ℝ) ≤ C * N x i := by
    intro n hn
    exact ⟨Nat.cast_pos.mp ((mul_pos hc hNpos).trans_le (hβsupport n hn).1),
      (hβsupport n hn).2⟩
  obtain ⟨⟨_, hPupper⟩, hαP⟩ := hceil_geometry (M x i) hM1 (α x i) hαpos
  obtain ⟨⟨_, hRupper⟩, hβR⟩ := hceil_geometry (N x i) hN1 (β x i) hβpos
  have hαone : (∑ n ∈ (α x i).support, ‖α x i n‖) ≤ Acoef * M x i * L ^ p₁ := by
    simpa only [mul_one, pow_one, Acoef, p₁, L] using
      hcoefficient_moment 1 x (M x i) hxexp hM1 hMx (α x i) hαpos
        (fun n _ => (hcoeff x hx₀ i n).1)
  have hαtwo : (∑ n ∈ (α x i).support, ‖α x i n‖ ^ 2) ≤ Ecoef * M x i * L ^ p₂ := by
    simpa only [Ecoef, p₂, L, Nat.mul_comm] using
      hcoefficient_moment 2 x (M x i) hxexp hM1 hMx (α x i) hαpos
        (fun n _ => (hcoeff x hx₀ i n).1)
  have hβtwo : (∑ n ∈ (β x i).support, ‖β x i n‖ ^ 2) ≤ Ecoef * N x i * L ^ p₂ := by
    simpa only [Ecoef, p₂, L, Nat.mul_comm] using
      hcoefficient_moment 2 x (N x i) hxexp hN1 hNx (β x i) hβpos
        (fun n _ => (hcoeff x hx₀ i n).2)
  have henergy :
      Real.sqrt (∑ n ∈ (α x i).support, ‖α x i n‖ ^ 2) *
          Real.sqrt (∑ n ∈ (β x i).support, ‖β x i n‖ ^ 2) ≤
        Ecoef * Real.sqrt (M x i) * Real.sqrt (N x i) * L ^ p₂ := by
    calc
      Real.sqrt (∑ n ∈ (α x i).support, ‖α x i n‖ ^ 2) *
          Real.sqrt (∑ n ∈ (β x i).support, ‖β x i n‖ ^ 2) ≤
          Real.sqrt (Ecoef * M x i * L ^ p₂) * Real.sqrt (Ecoef * N x i * L ^ p₂) :=
        mul_le_mul (Real.sqrt_le_sqrt hαtwo) (Real.sqrt_le_sqrt hβtwo)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (Real.sqrt Ecoef) ^ 2 * (Real.sqrt (L ^ p₂)) ^ 2 *
          Real.sqrt (M x i) * Real.sqrt (N x i) := by
        rw [Real.sqrt_mul (mul_nonneg hEcoef hMpos.le),
          Real.sqrt_mul (mul_nonneg hEcoef hNpos.le),
          Real.sqrt_mul hEcoef, Real.sqrt_mul hEcoef]
        ring
      _ = Ecoef * Real.sqrt (M x i) * Real.sqrt (N x i) * L ^ p₂ := by
        rw [Real.sq_sqrt hEcoef, Real.sq_sqrt (pow_nonneg hLpos.le _)]
        ring
  have hβSW : ∀ q r a : ℕ, 0 < q → 0 < r → Nat.Coprime a q →
      ‖fullDiscrepancy ((β x i).filter (fun n : ℕ => Nat.Coprime n r)) q a‖ ≤
        (KSW / L ^ A') * ((q * r).divisors.card : ℝ) ^ s * N x i := by
    intro q r a hq hr ha
    convert hSW' x hxSW i q r a hq hr ha using 1
    ring
  have hfinite := hfinite_bound (α x i) (β x i) P R Q F h
    (Acoef * M x i * L ^ p₁) (KSW / L ^ A') (N x i)
    hQ hF hh hαP hβR (by positivity) (div_nonneg hKSW.le hLA'pos.le)
    hNpos.le hαone hβSW
  have hpre : 0 ≤ Acoef * M x i * L ^ p₁ * (KSW / L ^ A') * N x i *
      (h.divisors.card : ℝ) ^ s :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg hAcoef hMpos.le) (pow_nonneg hLpos.le _))
          (div_nonneg hKSW.le hLA'pos.le)) hNpos.le)
      (pow_nonneg (Nat.cast_nonneg _) _)
  have hsmall :
      Acoef * M x i * L ^ p₁ * (KSW / L ^ A') * N x i *
          (h.divisors.card : ℝ) ^ s * (F : ℝ) ^ (s + 2) * (harmonic Q : ℝ) ^ ρ ≤
        Ks * (h.divisors.card : ℝ) ^ s * x / L ^ A := by
    have hpowers : L ^ p₁ * (L ^ D) ^ (s + 2) * L ^ ρ =
        L ^ ((p₁ : ℝ) + (s + 2 : ℕ) * D + (ρ : ℝ)) := by
      have hpowD : (L ^ D) ^ (s + 2) = L ^ ((s + 2 : ℕ) * D) := by
        rw [← Real.rpow_natCast (L ^ D) (s + 2),
          ← Real.rpow_mul hLpos.le D ((s + 2 : ℕ) : ℝ)]
        congr 1
        ring
      rw [Real.rpow_add hLpos ((p₁ : ℝ) + (s + 2 : ℕ) * D) (ρ : ℝ),
        Real.rpow_add hLpos (p₁ : ℝ) ((s + 2 : ℕ) * D),
        Real.rpow_natCast L p₁, Real.rpow_natCast L ρ, hpowD]
    calc
      Acoef * M x i * L ^ p₁ * (KSW / L ^ A') * N x i *
          (h.divisors.card : ℝ) ^ s * (F : ℝ) ^ (s + 2) * (harmonic Q : ℝ) ^ ρ ≤
          Acoef * M x i * L ^ p₁ * (KSW / L ^ A') * N x i *
            (h.divisors.card : ℝ) ^ s * (L ^ D) ^ (s + 2) * (2 * L) ^ ρ :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg F) hFupper _) hpre)
          (pow_le_pow_left₀ hH0 hH _) (pow_nonneg hH0 _)
          (mul_nonneg hpre (pow_nonneg hLDpos.le _))
      _ = Acoef * KSW * (M x i * N x i) * (h.divisors.card : ℝ) ^ s * 2 ^ ρ *
          (L ^ p₁ * (L ^ D) ^ (s + 2) * L ^ ρ / L ^ A') := by
        rw [mul_pow]
        ring
      _ ≤ Acoef * KSW * (C * x) * (h.divisors.card : ℝ) ^ s * 2 ^ ρ *
          (L ^ p₁ * (L ^ D) ^ (s + 2) * L ^ ρ / L ^ A') := by
        apply mul_le_mul_of_nonneg_right _
          (div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hLpos.le _)
            (pow_nonneg hLDpos.le _)) (pow_nonneg hLpos.le _)) hLA'pos.le)
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by norm_num) _)
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) _)
        exact mul_le_mul_of_nonneg_left hMN (mul_nonneg hAcoef hKSW.le)
      _ = Ks * (h.divisors.card : ℝ) ^ s * x *
          (L ^ ((p₁ : ℝ) + (s + 2 : ℕ) * D + (ρ : ℝ)) / L ^ A') := by
        rw [hpowers]
        dsimp only [Ks]
        ring
      _ ≤ Ks * (h.divisors.card : ℝ) ^ s * x * (1 / L ^ A) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hpower_saving L _ A A' hL1 (by dsimp only [A']; linarith)
      _ = Ks * (h.divisors.card : ℝ) ^ s * x / L ^ A := by ring
  let V : ℝ := 2 * Real.sqrt (P : ℝ) * Real.sqrt (R : ℝ) / (F : ℝ) +
    2 * (Real.sqrt (P : ℝ) + Real.sqrt (R : ℝ)) + 4 * (Q : ℝ)
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hgeometry : Real.sqrt (M x i) * Real.sqrt (N x i) * V ≤ G * x / L ^ D :=
    hlarge_geometry x (M x i) (N x i) P R Q F D hxexp hD.le hMN hM hN
      hPupper hRupper hFlower hQcut hLDsmall
  have hlarge : ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
      Real.sqrt (∑ n ∈ (α x i).support, ‖α x i n‖ ^ 2) *
      Real.sqrt (∑ n ∈ (β x i).support, ‖β x i n‖ ^ 2) * V *
        (harmonic Q : ℝ) ^ 2 ≤ Kl * (h.divisors.card : ℝ) ^ s * x / L ^ A := by
    calc
      ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
          Real.sqrt (∑ n ∈ (α x i).support, ‖α x i n‖ ^ 2) *
          Real.sqrt (∑ n ∈ (β x i).support, ‖β x i n‖ ^ 2) * V *
            (harmonic Q : ℝ) ^ 2 =
          ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
            (Real.sqrt (∑ n ∈ (α x i).support, ‖α x i n‖ ^ 2) *
              Real.sqrt (∑ n ∈ (β x i).support, ‖β x i n‖ ^ 2)) * V *
            (harmonic Q : ℝ) ^ 2 := by ring
      _ ≤ (J * L) * (Ecoef * Real.sqrt (M x i) * Real.sqrt (N x i) * L ^ p₂) * V *
          (2 * L) ^ 2 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right
            (mul_le_mul hcount henergy (by positivity) (mul_nonneg hJ hLpos.le)) hV)
          (pow_le_pow_left₀ hH0 hH _) (pow_nonneg hH0 _) (by positivity)
      _ = 4 * J * Ecoef * L ^ (p₂ + 3) *
          (Real.sqrt (M x i) * Real.sqrt (N x i) * V) := by
        rw [pow_add]
        ring
      _ ≤ 4 * J * Ecoef * L ^ (p₂ + 3) * (G * x / L ^ D) :=
        mul_le_mul_of_nonneg_left hgeometry (by positivity)
      _ = Kl * x * (L ^ ((p₂ + 3 : ℕ) : ℝ) / L ^ D) := by
        rw [Real.rpow_natCast]
        dsimp only [Kl]
        ring
      _ ≤ Kl * x * (1 / L ^ A) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hKl hxpos.le)
        apply hpower_saving L _ A D hL1
        dsimp only [D]
        push_cast
        linarith
      _ = Kl * x / L ^ A := by ring
      _ ≤ Kl * (h.divisors.card : ℝ) ^ s * x / L ^ A :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hKl hτh) hxpos.le) hLApos.le
  calc
    (∑ q ∈ Finset.Ioc 0 Q, ⨆ a : (ZMod q)ˣ,
        ‖fullDiscrepancy ((finiteConvolution (α x i) (β x i)).filter
          (fun n : ℕ => Nat.Coprime n h)) q (a : ZMod q).val‖) ≤
        Acoef * M x i * L ^ p₁ * (KSW / L ^ A') * N x i *
            (h.divisors.card : ℝ) ^ s * (F : ℝ) ^ (s + 2) * (harmonic Q : ℝ) ^ ρ +
          ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
            Real.sqrt (∑ n ∈ (α x i).support, ‖α x i n‖ ^ 2) *
            Real.sqrt (∑ n ∈ (β x i).support, ‖β x i n‖ ^ 2) * V *
              (harmonic Q : ℝ) ^ 2 := hfinite
    _ ≤ Ks * (h.divisors.card : ℝ) ^ s * x / L ^ A +
        Kl * (h.divisors.card : ℝ) ^ s * x / L ^ A := add_le_add hsmall hlarge
    _ = (Ks + Kl) * (h.divisors.card : ℝ) ^ s * x / L ^ A := by
      rw [← add_div, ← add_mul, ← add_mul]
    _ ≤ (1 + Ks + Kl) * (h.divisors.card : ℝ) ^ s * x / L ^ A := by
      have hsum : Ks + Kl ≤ 1 + Ks + Kl :=
        (le_add_of_nonneg_left zero_le_one :
          Ks + Kl ≤ 1 + (Ks + Kl)).trans_eq
            (add_assoc (1 : ℝ) Ks Kl).symm
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsum (zero_le_one.trans hτh))
          hxpos.le) hLApos.le

open scoped Classical in
theorem balanced_bv_meanTerm_uniform_log_saving
    {ι : Type*} (M N : ℝ → ι → ℝ)
    (α β : ℝ → ι → ℕ →₀ ℂ)
    (c C W η X₀ : ℝ) (k s : ℕ)
    (hc : 0 < c) (hC : 1 ≤ C) (hW : 0 ≤ W)
    (hη : 0 < η) (hX₀ : Real.exp 1 ≤ X₀)
    (hscale : ∀ x : ℝ, X₀ ≤ x → ∀ i : ι,
      x / C ≤ M x i * N x i ∧
      M x i * N x i ≤ C * x ∧
      x ^ η ≤ M x i ∧ x ^ η ≤ N x i)
    (hsupport : ∀ x : ℝ, X₀ ≤ x → ∀ i : ι,
      (∀ n ∈ (α x i).support,
        c * M x i ≤ (n : ℝ) ∧ (n : ℝ) ≤ C * M x i) ∧
      (∀ n ∈ (β x i).support,
        c * N x i ≤ (n : ℝ) ∧ (n : ℝ) ≤ C * N x i))
    (hcoeff : ∀ x : ℝ, X₀ ≤ x → ∀ i : ι, ∀ n : ℕ,
      ‖α x i n‖ ≤ W * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ k ∧
      ‖β x i n‖ ≤ W * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ k)
    (hSW : ∀ A : ℝ, 0 < A →
      ∃ KSW XSW : ℝ, 0 < KSW ∧ X₀ ≤ XSW ∧
        ∀ x : ℝ, XSW ≤ x → ∀ i : ι,
        ∀ q r a : ℕ, 0 < q → 0 < r → Nat.Coprime a q →
          ‖fullDiscrepancy
              ((β x i).filter (fun n : ℕ => Nat.Coprime n r)) q a‖ ≤
            KSW * ((q * r).divisors.card : ℝ) ^ s * N x i /
              (Real.log x) ^ A)
    (T θ : ℝ) (hT : 0 ≤ T) (hθ : θ < 1 / 2) :
    ∀ A : ℝ, 0 < A →
      ∃ K X : ℝ, 0 < K ∧ X₀ ≤ X ∧
        ∀ x : ℝ, X ≤ x → ∀ i : ι,
        ∀ S : Finset (ℕ × ℕ),
        (∀ p ∈ S, 0 < p.1 ∧ p.1 ≤ ⌊x ^ T⌋₊ ∧
          0 < p.2 ∧ p.2 ≤ ⌊x ^ θ⌋₊ ∧ Nat.Coprime p.1 p.2) →
        ∀ a : ℕ, (∀ p ∈ S, Nat.Coprime a (p.1 * p.2)) →
          (∑ p ∈ S, ‖meanTerm (finiteConvolution (α x i) (β x i)) p.1 p.2 a‖) ≤
            K * x / (Real.log x) ^ A := by
  classical
  intro A hA
  let ρ : ℕ := 2 ^ (s + 1)
  let A' : ℝ := A + ρ
  have hA' : 0 < A' := by dsimp only [A']; positivity
  obtain ⟨B, K, XB, hB, hK, hXB, hBV⟩ :=
    balanced_bv_masked_uniform_log_saving M N α β c C W η X₀ k s
      hc hC hW hη hX₀ hscale hsupport hcoeff hSW A' hA'
  have hgap : 0 < (1 / 2 : ℝ) - θ := sub_pos.mpr hθ
  have hsmall : ∀ᶠ x : ℝ in Filter.atTop,
      ‖(Real.log x) ^ B‖ ≤ ‖x ^ ((1 / 2 : ℝ) - θ)‖ := by
    simpa only [one_mul] using
      (isLittleO_log_rpow_rpow_atTop B hgap).bound (by norm_num : (0 : ℝ) < 1)
  obtain ⟨XP, hXP⟩ := Filter.eventually_atTop.mp hsmall
  let J : ℝ := (1 + T) ^ ρ
  have hJ : 0 < J := pow_pos (by linarith) _
  refine ⟨K * J, max XB XP, mul_pos hK hJ, hXB.trans (le_max_left _ _), ?_⟩
  intro x hx i S hS a ha
  have hxB : XB ≤ x := (le_max_left _ _).trans hx
  have hxP : XP ≤ x := (le_max_right _ _).trans hx
  have hx₀ : X₀ ≤ x := hXB.trans hxB
  have hxexp : Real.exp 1 ≤ x := hX₀.trans hx₀
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxexp
  have hx1 : 1 ≤ x :=
    (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 1)).trans hxexp
  let L : ℝ := Real.log x
  let U : ℕ := ⌊x ^ T⌋₊
  let V : ℕ := ⌊x ^ θ⌋₊
  let Q : ℕ := ⌊Real.sqrt x / L ^ B⌋₊
  have hL1 : 1 ≤ L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxexp
  have hLpos : 0 < L := zero_lt_one.trans_le hL1
  have hLB : 0 < L ^ B := Real.rpow_pos_of_pos hLpos B
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hLpos A
  have hLA' : 0 < L ^ A' := Real.rpow_pos_of_pos hLpos A'
  have hcut : x ^ θ ≤ Real.sqrt x / L ^ B := by
    have hp : L ^ B ≤ x ^ ((1 / 2 : ℝ) - θ) := by
      simpa only [Real.norm_of_nonneg hLB.le,
        Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _), L] using hXP x hxP
    apply (le_div_iff₀ hLB).mpr
    calc
      x ^ θ * L ^ B ≤ x ^ θ * x ^ ((1 / 2 : ℝ) - θ) :=
        mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hxpos θ ((1 / 2 : ℝ) - θ)]
        congr 1
        ring
      _ = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
  have hVQ : V ≤ Q := Nat.floor_mono hcut
  have hprefix (q : ℕ) (hq : 0 < q) (_hqU : q ≤ U) :
      (∑ r ∈ Finset.Ioc 0 V, ⨆ b : (ZMod r)ˣ,
        ‖fullDiscrepancy
          ((finiteConvolution (α x i) (β x i)).filter
            (fun n : ℕ => Nat.Coprime n q)) r (b : ZMod r).val‖) ≤
        (K * x / L ^ A') * (q.divisors.card : ℝ) ^ s := by
    let Z (r : ℕ) : ℝ := ⨆ b : (ZMod r)ˣ,
      ‖fullDiscrepancy
        ((finiteConvolution (α x i) (β x i)).filter
          (fun n : ℕ => Nat.Coprime n q)) r (b : ZMod r).val‖
    have hnonneg (r : ℕ) (hr : 0 < r) : 0 ≤ Z r := by
      let : NeZero r := ⟨Nat.ne_of_gt hr⟩
      have hb : BddAbove (Set.range (fun b : (ZMod r)ˣ =>
          ‖fullDiscrepancy
            ((finiteConvolution (α x i) (β x i)).filter
              (fun n : ℕ => Nat.Coprime n q)) r (b : ZMod r).val‖)) :=
        (Set.finite_range _).bddAbove
      exact (norm_nonneg _).trans (le_ciSup hb (1 : (ZMod r)ˣ))
    change (∑ r ∈ Finset.Ioc 0 V, Z r) ≤ _
    calc
      (∑ r ∈ Finset.Ioc 0 V, Z r) ≤ ∑ r ∈ Finset.Ioc 0 Q, Z r := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro r hr
          exact Finset.mem_Ioc.mpr
            ⟨(Finset.mem_Ioc.mp hr).1, (Finset.mem_Ioc.mp hr).2.trans hVQ⟩
        · intro r hr _
          exact hnonneg r (Finset.mem_Ioc.mp hr).1
      _ ≤ K * (q.divisors.card : ℝ) ^ s * x / L ^ A' := hBV x hxB i q hq
      _ = (K * x / L ^ A') * (q.divisors.card : ℝ) ^ s := by ring
  have hfinite := sum_norm_meanTerm_le_harmonic_of_masked_bv
    (finiteConvolution (α x i) (β x i)) U V s (K * x / L ^ A')
    (div_nonneg (mul_nonneg hK.le hxpos.le) hLA'.le) S a
    (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1, (hS p hp).2.2.1,
      (hS p hp).2.2.2.1, (hS p hp).2.2.2.2, ha p hp⟩) hprefix
  have hU1 : 1 ≤ U := (Nat.one_le_floor_iff (x ^ T)).mpr (Real.one_le_rpow hx1 hT)
  have hUpos : (0 : ℝ) < U := Nat.cast_pos.mpr hU1
  have hUupper : (U : ℝ) ≤ x ^ T := Nat.floor_le (Real.rpow_nonneg hxpos.le _)
  have hlogU : Real.log (U : ℝ) ≤ T * L := by
    have hp := Real.log_le_log hUpos hUupper
    rwa [Real.log_rpow hxpos] at hp
  have hH : (harmonic U : ℝ) ≤ (1 + T) * L := by
    apply (harmonic_le_one_add_log U).trans
    nlinarith only [hlogU, hL1]
  have hH0 : 0 ≤ (harmonic U : ℝ) := by
    exact_mod_cast (harmonic_pos (Nat.ne_of_gt hU1)).le
  have hpowers : L ^ A' = L ^ A * L ^ ρ := by
    dsimp only [A']
    rw [Real.rpow_add hLpos A (ρ : ℝ), Real.rpow_natCast]
  calc
    (∑ p ∈ S, ‖meanTerm (finiteConvolution (α x i) (β x i)) p.1 p.2 a‖) ≤
        (K * x / L ^ A') * (harmonic U : ℝ) ^ ρ := hfinite
    _ ≤ (K * x / L ^ A') * ((1 + T) * L) ^ ρ :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH0 hH _)
        (div_nonneg (mul_nonneg hK.le hxpos.le) hLA'.le)
    _ = K * J * x / L ^ A := by
      rw [mul_pow, hpowers]
      dsimp only [J]
      field_simp [hLA.ne', (pow_pos hLpos ρ).ne']
end PrimeGap186

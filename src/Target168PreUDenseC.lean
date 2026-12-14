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
import Target168PreUDenseB
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

/-! ## Endpoint adapters -/

namespace PrimeGap186

-- PrimeGaps186.lean 121630 .. 121766
section

open scoped ContDiff
theorem sourceTheta_single_compat_decompose (q₀ r b₁ b₂ : ℕ) [NeZero q₀] (ℓ : ℤ)
    (I : Finset ℤ) (f : ℤ → ℂ) :
    (∑ n ∈ I, (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) * f n) =
      ∑ a ∈ (Finset.Icc 1 q₀).filter (fun a : ℕ =>
        sourceCompatibility r q₀ b₁ b₂ ℓ (a : ℤ) = 1),
        ∑ n ∈ I, if Int.ModEq (q₀ : ℤ) n (a : ℤ) then f n else 0 := by
  classical
  have hcompat_period (u v : ℤ) (huv : Int.ModEq (q₀ : ℤ) u v) :
      sourceCompatibility r q₀ b₁ b₂ ℓ u =
        sourceCompatibility r q₀ b₁ b₂ ℓ v := by
    have hprod : Int.ModEq (q₀ : ℤ)
        (u * (u + ℓ * (r : ℤ))) (v * (v + ℓ * (r : ℤ))) :=
      huv.mul (huv.add_right (ℓ * (r : ℤ)))
    have hgcd : Int.gcd (u * (u + ℓ * (r : ℤ))) (q₀ : ℤ) =
        Int.gcd (v * (v + ℓ * (r : ℤ))) (q₀ : ℤ) := by
      calc
        _ = Int.gcd ((u * (u + ℓ * (r : ℤ))) % (q₀ : ℤ)) (q₀ : ℤ) :=
          (Int.gcd_emod _ _).symm
        _ = Int.gcd ((v * (v + ℓ * (r : ℤ))) % (q₀ : ℤ)) (q₀ : ℤ) :=
          congrArg (fun z : ℤ => Int.gcd z (q₀ : ℤ)) hprod.eq
        _ = _ := Int.gcd_emod _ _
    have hcast : (u : ZMod q₀) = (v : ZMod q₀) :=
      (ZMod.intCast_eq_intCast_iff u v q₀).2 huv
    have hshift : ((u + ℓ * (r : ℤ) : ℤ) : ZMod q₀) =
        ((v + ℓ * (r : ℤ) : ℤ) : ZMod q₀) :=
      (ZMod.intCast_eq_intCast_iff _ _ q₀).2 (huv.add_right (ℓ * (r : ℤ)))
    simp only [sourceCompatibility, hgcd, hcast, hshift]
  have hqpos : (0 : ℤ) < (q₀ : ℤ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q₀))
  have hrep (n : ℤ) : ∃ a : ℕ, a ∈ Finset.Icc 1 q₀ ∧
      Int.ModEq (q₀ : ℤ) n (a : ℤ) := by
    obtain ⟨z, hzq, hzn⟩ := Int.existsUnique_equiv_nat (n - 1) hqpos
    have hzlt : z < q₀ := by exact_mod_cast hzq
    refine ⟨z + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simpa only [Nat.cast_add, Nat.cast_one, sub_add_cancel] using
      (hzn.add_right 1).symm
  have huniq (a b : ℕ) (ha : a ∈ Finset.Icc 1 q₀)
      (hb : b ∈ Finset.Icc 1 q₀)
      (hab : Int.ModEq (q₀ : ℤ) (a : ℤ) (b : ℤ)) : a = b := by
    obtain ⟨ha1, haq⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb1, hbq⟩ := Finset.mem_Icc.mp hb
    have haeq : ((a : ℤ) - 1) % (q₀ : ℤ) = (a : ℤ) - 1 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have hbeq : ((b : ℤ) - 1) % (q₀ : ℤ) = (b : ℤ) - 1 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have hmod := (hab.sub_right 1).eq
    rw [haeq, hbeq] at hmod
    omega
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hc : sourceCompatibility r q₀ b₁ b₂ ℓ n = 1
  · obtain ⟨a, ha, hna⟩ := hrep n
    have haS : a ∈ (Finset.Icc 1 q₀).filter (fun a : ℕ =>
        sourceCompatibility r q₀ b₁ b₂ ℓ (a : ℤ) = 1) :=
      Finset.mem_filter.mpr ⟨ha, (hcompat_period n a hna).symm.trans hc⟩
    have hsingle :
        (∑ b ∈ (Finset.Icc 1 q₀).filter (fun b : ℕ =>
          sourceCompatibility r q₀ b₁ b₂ ℓ (b : ℤ) = 1),
          if Int.ModEq (q₀ : ℤ) n (b : ℤ) then f n else 0) = f n := by
      calc
        _ = if Int.ModEq (q₀ : ℤ) n (a : ℤ) then f n else 0 := by
          apply Finset.sum_eq_single_of_mem a haS
          intro b hb hba
          have hnb : ¬ Int.ModEq (q₀ : ℤ) n (b : ℤ) := by
            intro hnb
            exact hba (huniq b a (Finset.mem_filter.mp hb).1 ha (hnb.symm.trans hna))
          exact ite_eq_right hnb
        _ = f n := ite_eq_left hna
    rw [hc]
    simpa only [Complex.ofReal_one, one_mul] using hsingle.symm
  · have hc0 : sourceCompatibility r q₀ b₁ b₂ ℓ n = 0 := by
      unfold sourceCompatibility at hc ⊢
      split_ifs at hc ⊢ with h
      · exact (hc rfl).elim
      · rfl
    rw [hc0, Complex.ofReal_zero, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro a ha
    have hna : ¬ Int.ModEq (q₀ : ℤ) n (a : ℤ) := by
      intro hna
      exact hc ((hcompat_period n a hna).trans (Finset.mem_filter.mp ha).2)
    exact ite_eq_right hna

theorem sourceTheta_single_dense_lcm (Y : Set.Ici (1 : ℝ)) (m n : ℕ)
    (hm : Nonempty (DenseDivisibilityWitness Y 1 m))
    (hn : Nonempty (DenseDivisibilityWitness Y 1 n)) :
    Nonempty (DenseDivisibilityWitness Y 1 (Nat.lcm m n)) := by
  have hordered (u v : ℕ) (hu : 0 < u) (huv : u ≤ v)
      (hv : Nonempty (DenseDivisibilityWitness Y 1 v)) :
      Nonempty (DenseDivisibilityWitness Y 1 (Nat.lcm u v)) := by
    obtain ⟨hvpos, hvdense⟩ := single_dense_iff.mp hv
    have hlcmpos : 0 < Nat.lcm u v := Nat.lcm_pos hu hvpos
    let k : ℕ := Nat.lcm u v / v
    have hkv : k * v = Nat.lcm u v := Nat.div_mul_cancel (Nat.dvd_lcm_right u v)
    have hkpos : 0 < k :=
      Nat.div_pos (Nat.le_of_dvd hlcmpos (Nat.dvd_lcm_right u v)) hvpos
    have hlcmdvd : Nat.lcm u v ∣ u * v :=
      Nat.lcm_dvd ⟨v, rfl⟩ ⟨u, Nat.mul_comm u v⟩
    have hku : k ≤ u := by
      apply Nat.le_of_mul_le_mul_right ?_ hvpos
      rw [hkv]
      exact Nat.le_of_dvd (Nat.mul_pos hu hvpos) hlcmdvd
    have hkR : 0 < (k : ℝ) := by exact_mod_cast hkpos
    have hkvR : (k : ℝ) * (v : ℝ) = (Nat.lcm u v : ℝ) := by
      exact_mod_cast hkv
    have hY : 0 < (Y : ℝ) := lt_of_lt_of_le zero_lt_one Y.property
    refine single_dense_iff.mpr ⟨hlcmpos, ?_⟩
    intro X hX hXlcm
    by_cases hXv : X ≤ (v : ℝ)
    · obtain ⟨d, hd, hlow, hupp⟩ := hvdense X hX hXv
      exact ⟨d, hd.trans (Nat.dvd_lcm_right u v), hlow, hupp⟩
    · have hkX : (k : ℝ) ≤ X :=
        (show (k : ℝ) ≤ (v : ℝ) by exact_mod_cast hku.trans huv).trans
          (le_of_not_ge hXv)
      have htarget : X / (k : ℝ) ≤ (v : ℝ) := by
        apply (div_le_iff₀ hkR).2
        calc
          X ≤ (Nat.lcm u v : ℝ) := hXlcm
          _ = (v : ℝ) * (k : ℝ) := by rw [← hkvR, mul_comm]
      obtain ⟨d, hd, hlow, hupp⟩ :=
        hvdense (X / (k : ℝ)) ((one_le_div hkR).2 hkX) htarget
      refine ⟨k * d, ?_, (div_le_iff₀ hY).2 ?_, ?_⟩
      · rw [← hkv]
        exact mul_dvd_mul_left k hd
      · calc
          X ≤ ((d : ℝ) * (Y : ℝ)) * (k : ℝ) :=
            (div_le_iff₀ hkR).1 ((div_le_iff₀ hY).1 hlow)
          _ = ((k * d : ℕ) : ℝ) * (Y : ℝ) := by
            simp only [Nat.cast_mul]
            ring
      · simpa only [Nat.cast_mul, mul_comm] using (le_div_iff₀ hkR).1 hupp
  rcases le_total m n with hmn | hnm
  · exact hordered m n (single_dense_iff.mp hm).1 hmn hn
  · simpa only [Nat.lcm_comm] using
      hordered n m (single_dense_iff.mp hn).1 hnm hm
end

-- PrimeGaps186.lean 124129 .. 124720
open Classical in
theorem sourceTheta_pair_smooth_correlation_bounds
    (T A₀ A₁ E₀ E₁ Csrc ε : ℝ)
    (hT : 1 ≤ T) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r q₀ q₁ q₂ s₁ s₂ a b₁ b₂ : ℕ),
        Squarefree (r * q₀ * q₁ * q₂) →
        Squarefree (r * q₀ * s₁ * s₂) →
        Nat.Coprime a r → Nat.Coprime b₁ q₀ →
        ∀ (ℓ h₁ h₂ : ℤ),
        let P : ℕ := Nat.lcm (r * q₀ * q₁ * q₂) (r * q₀ * s₁ * s₂)
        ∀ (N t₀ : ℝ), (q₀ : ℝ) ≤ N → N ≤ (P : ℝ) ^ Csrc →
        ∀ (ψ : ℝ → ℂ), ContDiff ℝ 1 ψ →
        Function.support ψ ⊆ Set.Icc (-T) T →
        (∀ t : ℝ,
          ‖ψ t‖ ≤ A₀ * (Real.log (2 * (P : ℝ) * N)) ^ E₀ ∧
          ‖deriv ψ t‖ ≤ A₁ * (Real.log (2 * (P : ℝ) * N)) ^ E₁) →
        let Δ : ℤ := h₁ * (s₁ : ℤ) * (s₂ : ℤ) - h₂ * (q₁ : ℤ) * (q₂ : ℤ)
        let g : ℕ := Int.gcd (q₀ : ℤ) ℓ
        let D : ℕ := Int.gcd (r : ℤ) Δ
        let F : ℤ → ℂ := fun n =>
          ψ (((n : ℝ) - t₀) / N) * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
            (sourceTheta r q₀ 1 q₁ q₂ a b₁ b₂ ℓ n h₁ *
              star (sourceTheta r q₀ 1 s₁ s₂ a b₁ b₂ ℓ n h₂))
        let S : ℂ :=
          ∑ n ∈ Finset.Icc (⌈t₀ - T * N⌉ : ℤ) (⌊t₀ + T * N⌋ : ℤ), F n
        (∑' n : ℤ, F n) = S ∧
          ‖S‖ ≤ C * (P : ℝ) ^ ε * (g : ℝ) *
            (Real.sqrt ((P / q₀ : ℕ) : ℝ) +
              (N / (q₀ : ℝ)) * ((D : ℝ) / (r : ℝ))) ∧
          ∀ (Y : Set.Ici (1 : ℝ)),
            Nonempty (DenseDivisibilityWitness
              Y 1 (r * q₀ * q₁)) →
            Nonempty (DenseDivisibilityWitness
              Y 1 (r * q₀ * q₂)) →
            Nonempty (DenseDivisibilityWitness
              Y 1 (r * q₀ * s₁)) →
            Nonempty (DenseDivisibilityWitness
              Y 1 (r * q₀ * s₂)) →
            ‖S‖ ≤ C * (P : ℝ) ^ ε * (g : ℝ) *
              (Real.sqrt (N / (q₀ : ℝ)) * ((P : ℝ) * (Y : ℝ)) ^ (1 / 6 : ℝ) +
                (N / (q₀ : ℝ)) * ((D : ℝ) / (r : ℝ))) := by
  have hsquarefree_lcm {u v : ℕ} (hu : Squarefree u) (hv : Squarefree v) :
      Squarefree (Nat.lcm u v) := by
    apply Nat.squarefree_of_factorization_le_one (Nat.lcm_ne_zero hu.ne_zero hv.ne_zero)
    intro p
    rw [Nat.factorization_lcm hu.ne_zero hv.ne_zero, Finsupp.sup_apply]
    exact max_le (hu.natFactorization_le_one p) (hv.natFactorization_le_one p)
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
  have hchar_star (q : ℕ) [NeZero q] (c : ZMod q) :
      star (ZMod.stdAddChar c) = ZMod.stdAddChar (-c) := by
    simpa only [Complex.star_def] using (AddChar.map_neg_eq_conj ZMod.stdAddChar c).symm
  have hphase_star (q : ℕ) [NeZero q] (c x : ZMod q) :
      star (reciprocalUnitPhase q c x) =
        reciprocalUnitPhase q (-c) x := by
    by_cases hx : IsUnit x
    · simp only [reciprocalUnitPhase, ite_eq_left hx, hchar_star, neg_mul]
    · simp only [reciprocalUnitPhase, ite_eq_right hx, star_zero]
  have hphase_add (q : ℕ) [NeZero q] (c d x : ZMod q) :
      reciprocalUnitPhase q c x *
        reciprocalUnitPhase q d x =
          reciprocalUnitPhase q (c + d) x := by
    by_cases hx : IsUnit x
    · simp only [reciprocalUnitPhase, ite_eq_left hx,
        add_mul, AddChar.map_add_eq_mul]
    · simp only [reciprocalUnitPhase, ite_eq_right hx, zero_mul]
  have hdense_lcm (Y : Set.Ici (1 : ℝ)) (m n : ℕ)
      (hm : Nonempty (DenseDivisibilityWitness Y 1 m))
      (hn : Nonempty (DenseDivisibilityWitness Y 1 n)) :
      Nonempty (DenseDivisibilityWitness Y 1 (Nat.lcm m n)) :=
    sourceTheta_single_dense_lcm Y m n hm hn
  have hdense_any (q : ℕ) (hq : 0 < q) :
      ∀ X : ℝ, 1 ≤ X → X ≤ (q : ℝ) * (q : ℝ) →
        ∃ d : ℕ, d ∣ q ∧ X / (q : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ X := by
    have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
    intro X hX hXsq
    by_cases hXq : X ≤ (q : ℝ)
    · refine ⟨1, one_dvd q, (div_le_iff₀ hqR).2 ?_, ?_⟩
      · simpa only [Nat.cast_one, one_mul] using hXq
      · simpa only [Nat.cast_one] using hX
    · exact ⟨q, dvd_rfl, (div_le_iff₀ hqR).2 hXsq, le_of_not_ge hXq⟩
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
  have hgcd_ratio (c : ℤ) (r d : ℕ) (hr : 0 < r) (hd : 0 < d) (hrd : r ∣ d) :
      (Nat.gcd c.natAbs d : ℝ) / (d : ℝ) ≤
        (Nat.gcd c.natAbs r : ℝ) / (r : ℝ) := by
    obtain ⟨k, rfl⟩ := hrd
    have hk : 0 < k := Nat.pos_of_mul_pos_left hd
    have hdiv : Nat.gcd c.natAbs (r * k) ∣ Nat.gcd c.natAbs r * k :=
      (Nat.gcd_mul_right_dvd_mul_gcd c.natAbs r k).trans
        (Nat.mul_dvd_mul (dvd_refl _) (Nat.gcd_dvd_right c.natAbs k))
    have hle : Nat.gcd c.natAbs (r * k) ≤ Nat.gcd c.natAbs r * k :=
      Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right c.natAbs hr) hk) hdiv
    have hcross : Nat.gcd c.natAbs (r * k) * r ≤
        Nat.gcd c.natAbs r * (r * k) := by
      calc
        Nat.gcd c.natAbs (r * k) * r ≤ (Nat.gcd c.natAbs r * k) * r :=
          Nat.mul_le_mul_right r hle
        _ = Nat.gcd c.natAbs r * (r * k) := by ring
    apply (div_le_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast hr)).2
    exact_mod_cast hcross
  have hdiv_remove (r m n : ℕ) (hrm : r ∣ m) (hcop : Nat.Coprime r n) :
      r ∣ m / Nat.gcd m n := by
    have hc : Nat.Coprime r (Nat.gcd m n) :=
      hcop.of_dvd_right (Nat.gcd_dvd_right m n)
    apply hc.dvd_of_dvd_mul_left
    simpa only [Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)] using hrm
  have hcompat_decompose (q₀ r b₁ b₂ : ℕ) [NeZero q₀] (ℓ : ℤ)
      (I : Finset ℤ) (f : ℤ → ℂ) :
      (∑ n ∈ I, (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) * f n) =
        ∑ a ∈ (Finset.Icc 1 q₀).filter (fun a : ℕ =>
          sourceCompatibility r q₀ b₁ b₂ ℓ (a : ℤ) = 1),
          ∑ n ∈ I, if Int.ModEq (q₀ : ℤ) n (a : ℤ) then f n else 0 :=
    sourceTheta_single_compat_decompose q₀ r b₁ b₂ ℓ I f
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
  have hphase_merge_three (d e f : ℕ) [NeZero d] [NeZero e] [NeZero f]
      [NeZero (Nat.lcm d (Nat.lcm e f))]
      (cd : ZMod d) (ce : ZMod e) (cf : ZMod f) (n : ℤ) :
      reciprocalUnitPhase d cd (n : ZMod d) *
          reciprocalUnitPhase e ce (n : ZMod e) *
          reciprocalUnitPhase f cf (n : ZMod f) =
        reciprocalUnitPhase (Nat.lcm d (Nat.lcm e f))
          (((Nat.lcm d (Nat.lcm e f) / d : ℕ) : ZMod (Nat.lcm d (Nat.lcm e f))) *
              (cd.val : ZMod (Nat.lcm d (Nat.lcm e f))) +
            ((Nat.lcm d (Nat.lcm e f) / e : ℕ) : ZMod (Nat.lcm d (Nat.lcm e f))) *
              (ce.val : ZMod (Nat.lcm d (Nat.lcm e f))) +
            ((Nat.lcm d (Nat.lcm e f) / f : ℕ) : ZMod (Nat.lcm d (Nat.lcm e f))) *
              (cf.val : ZMod (Nat.lcm d (Nat.lcm e f))))
          (n : ZMod (Nat.lcm d (Nat.lcm e f))) := by
    have hedvd : e ∣ Nat.lcm d (Nat.lcm e f) :=
      (Nat.dvd_lcm_left e f).trans (Nat.dvd_lcm_right d (Nat.lcm e f))
    have hfdvd : f ∣ Nat.lcm d (Nat.lcm e f) :=
      (Nat.dvd_lcm_right e f).trans (Nat.dvd_lcm_right d (Nat.lcm e f))
    by_cases hn : IsUnit (n : ZMod (Nat.lcm d (Nat.lcm e f)))
    · rw [hphase_inflate d (Nat.lcm d (Nat.lcm e f))
          (Nat.dvd_lcm_left d (Nat.lcm e f)) cd n hn,
        hphase_inflate e (Nat.lcm d (Nat.lcm e f)) hedvd ce n hn,
        hphase_inflate f (Nat.lcm d (Nat.lcm e f)) hfdvd cf n hn]
      simp only [reciprocalUnitPhase, ite_eq_left hn,
        add_mul, AddChar.map_add_eq_mul]
    · by_cases hnd : IsUnit (n : ZMod d)
      · have hnef : ¬ IsUnit (n : ZMod (Nat.lcm e f)) :=
          fun hef => hn ((hunit_lcm d (Nat.lcm e f) n).2 ⟨hnd, hef⟩)
        by_cases hne : IsUnit (n : ZMod e)
        · have hnf : ¬ IsUnit (n : ZMod f) :=
            fun hnf => hnef ((hunit_lcm e f n).2 ⟨hne, hnf⟩)
          simp only [reciprocalUnitPhase, ite_eq_right hnf,
            ite_eq_right hn, mul_zero]
        · simp only [reciprocalUnitPhase, ite_eq_right hne,
            ite_eq_right hn, mul_zero, zero_mul]
      · simp only [reciprocalUnitPhase, ite_eq_right hnd,
          ite_eq_right hn, zero_mul]
  have hgcd_inflated (r u v m : ℕ) [NeZero r] [NeZero u] [NeZero v] [NeZero m]
      (hr : r ∣ m) (hu : u ∣ m) (hv : v ∣ m)
      (hru : Nat.Coprime r u) (hrv : Nat.Coprime r v)
      (hmr : Nat.Coprime (m / r) r)
      (cr : ZMod r) (cu : ZMod u) (cv : ZMod v)
      (Δ : ℤ) (w : ZMod r) (hw : IsUnit w) (hcr : cr = w * (Δ : ZMod r)) :
      let c : ZMod m :=
        ((m / r : ℕ) : ZMod m) * (cr.val : ZMod m) +
          ((m / u : ℕ) : ZMod m) * (cu.val : ZMod m) +
          ((m / v : ℕ) : ZMod m) * (cv.val : ZMod m)
      Int.gcd (c.val : ℤ) (r : ℤ) = Int.gcd Δ (r : ℤ) := by
    intro c
    have hdivu : r ∣ m / u := by
      apply hru.dvd_of_dvd_mul_left
      simpa only [Nat.mul_div_cancel' hu] using hr
    have hdivv : r ∣ m / v := by
      apply hrv.dvd_of_dvd_mul_left
      simpa only [Nat.mul_div_cancel' hv] using hr
    have hmu : ((m / u : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff (m / u) r).mpr hdivu
    have hmv : ((m / v : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff (m / v) r).mpr hdivv
    have hproj : (c.val : ZMod r) = ((m / r : ℕ) : ZMod r) * cr := by
      calc
        (c.val : ZMod r) = ZMod.castHom hr (ZMod r) c := by
          simp only [ZMod.castHom_apply, ZMod.natCast_val]
        _ = ((m / r : ℕ) : ZMod r) * cr := by
          dsimp only [c]
          simp only [map_add, map_mul, map_natCast, hmu, hmv, zero_mul, add_zero,
            ZMod.natCast_zmod_val]
    apply hgcd_unit r (c.val : ℤ) Δ (((m / r : ℕ) : ZMod r) * w)
      (((ZMod.isUnit_iff_coprime (m / r) r).mpr hmr).mul hw)
    rw [Int.cast_natCast, hproj, hcr, mul_assoc]
  obtain ⟨K, hK, hbound⟩ := reciprocalUnitPhase_pair_smooth_class_bounds
    T A₀ A₁ E₀ E₁ Csrc ε hT hA₀ hA₁ hε
  refine ⟨2 * K, mul_pos (by norm_num) hK, ?_⟩
  intro r q₀ q₁ q₂ s₁ s₂ a b₁ b₂ hsq₁ hsq₂ ha hb₁ ℓ h₁ h₂ P
    N t₀ hNd hN ψ hψ hψs hψb Δ g D F S
  let u₁ := q₀ * q₁
  let u₂ := q₀ * s₁
  have hs₁ : Squarefree (r * (u₁ * q₂)) := by
    simpa only [u₁, Nat.mul_assoc] using hsq₁
  have hs₂ : Squarefree (r * (u₂ * s₂)) := by
    simpa only [u₂, Nat.mul_assoc] using hsq₂
  have hr : Squarefree r := hs₁.of_mul_left
  have hu₁ : Squarefree u₁ := hs₁.of_mul_right.of_mul_left
  have hu₂ : Squarefree u₂ := hs₂.of_mul_right.of_mul_left
  have hq₂ : Squarefree q₂ := hs₁.of_mul_right.of_mul_right
  have hs₂sf : Squarefree s₂ := hs₂.of_mul_right.of_mul_right
  have hq₀ : Squarefree q₀ := hu₁.of_mul_left
  let : NeZero r := ⟨hr.ne_zero⟩
  let : NeZero u₁ := ⟨hu₁.ne_zero⟩
  let : NeZero u₂ := ⟨hu₂.ne_zero⟩
  let : NeZero q₂ := ⟨hq₂.ne_zero⟩
  let : NeZero s₂ := ⟨hs₂sf.ne_zero⟩
  let : NeZero q₀ := ⟨hq₀.ne_zero⟩
  have hr₁ : Nat.Coprime r (u₁ * q₂) := Nat.coprime_of_squarefree_mul hs₁
  have hr₂ : Nat.Coprime r (u₂ * s₂) := Nat.coprime_of_squarefree_mul hs₂
  have huq : Nat.Coprime u₁ q₂ := Nat.coprime_of_squarefree_mul hs₁.of_mul_right
  have hus : Nat.Coprime u₂ s₂ := Nat.coprime_of_squarefree_mul hs₂.of_mul_right
  have hru₁ : Nat.Coprime r u₁ := hr₁.coprime_mul_right_right
  have hru₂ : Nat.Coprime r u₂ := hr₂.coprime_mul_right_right
  have hrq₂ : Nat.Coprime r q₂ := hr₁.coprime_mul_left_right
  have hrs₂ : Nat.Coprime r s₂ := hr₂.coprime_mul_left_right
  have hq₀u₁ : q₀ ∣ u₁ := ⟨q₁, rfl⟩
  have hrq₀ : Nat.Coprime r q₀ := hru₁.of_dvd_right hq₀u₁
  let m₀ := Nat.lcm r (Nat.lcm u₁ u₂)
  let m₁ := Nat.lcm q₂ s₂
  have hm₀sf : Squarefree m₀ := hsquarefree_lcm hr (hsquarefree_lcm hu₁ hu₂)
  have hm₁sf : Squarefree m₁ := hsquarefree_lcm hq₂ hs₂sf
  let : NeZero m₀ := ⟨hm₀sf.ne_zero⟩
  let : NeZero m₁ := ⟨hm₁sf.ne_zero⟩
  have hrm₀ : r ∣ m₀ := Nat.dvd_lcm_left _ _
  have hu₁m₀ : u₁ ∣ m₀ := (Nat.dvd_lcm_left u₁ u₂).trans (Nat.dvd_lcm_right _ _)
  have hu₂m₀ : u₂ ∣ m₀ := (Nat.dvd_lcm_right u₁ u₂).trans (Nat.dvd_lcm_right _ _)
  have hq₂m₁ : q₂ ∣ m₁ := Nat.dvd_lcm_left _ _
  have hs₂m₁ : s₂ ∣ m₁ := Nat.dvd_lcm_right _ _
  have hrm₁ : Nat.Coprime r m₁ :=
    (hrq₂.mul_right hrs₂).of_dvd_right (Nat.lcm_dvd_mul q₂ s₂)
  have hP₁ : Nat.lcm (Nat.lcm r u₁) q₂ = r * q₀ * q₁ * q₂ := by
    rw [hru₁.lcm_eq_mul, (hrq₂.mul_left huq).lcm_eq_mul]
    simp only [u₁, Nat.mul_assoc]
  have hP₂ : Nat.lcm (Nat.lcm r u₂) s₂ = r * q₀ * s₁ * s₂ := by
    rw [hru₂.lcm_eq_mul, (hrs₂.mul_left hus).lcm_eq_mul]
    simp only [u₂, Nat.mul_assoc]
  have hmP : Nat.lcm m₀ m₁ = P := by
    have hleft : Nat.lcm (Nat.lcm r u₁) q₂ ∣ P := by
      rw [hP₁]
      exact Nat.dvd_lcm_left _ _
    have hright : Nat.lcm (Nat.lcm r u₂) s₂ ∣ P := by
      rw [hP₂]
      exact Nat.dvd_lcm_right _ _
    apply Nat.dvd_antisymm
    · apply Nat.lcm_dvd
      · exact Nat.lcm_dvd
          ((Nat.dvd_lcm_left r u₁).trans ((Nat.dvd_lcm_left _ _).trans hleft))
          (Nat.lcm_dvd
            ((Nat.dvd_lcm_right r u₁).trans ((Nat.dvd_lcm_left _ _).trans hleft))
            ((Nat.dvd_lcm_right r u₂).trans ((Nat.dvd_lcm_left _ _).trans hright)))
      · exact Nat.lcm_dvd ((Nat.dvd_lcm_right _ _).trans hleft)
          ((Nat.dvd_lcm_right _ _).trans hright)
    · apply Nat.lcm_dvd
      · rw [← hP₁]
        exact Nat.lcm_dvd
          (Nat.lcm_dvd (hrm₀.trans (Nat.dvd_lcm_left _ _))
            (hu₁m₀.trans (Nat.dvd_lcm_left _ _)))
          (hq₂m₁.trans (Nat.dvd_lcm_right _ _))
      · rw [← hP₂]
        exact Nat.lcm_dvd
          (Nat.lcm_dvd (hrm₀.trans (Nat.dvd_lcm_left _ _))
            (hu₂m₀.trans (Nat.dvd_lcm_left _ _)))
          (hs₂m₁.trans (Nat.dvd_lcm_right _ _))
  have hPpos : 0 < P := by rw [← hmP]; exact Nat.lcm_pos (NeZero.pos _) (NeZero.pos _)
  have hq₀P : q₀ ∣ P := by
    rw [← hmP]
    exact hq₀u₁.trans (hu₁m₀.trans (Nat.dvd_lcm_left _ _))
  have hNpos : 0 < N := lt_of_lt_of_le (by exact_mod_cast NeZero.pos q₀) hNd
  let ar₁ : ZMod r := (a : ZMod r) * (h₁ : ZMod r) * ((u₁ * q₂ : ℕ) : ZMod r)⁻¹
  let ar₂ : ZMod r := (a : ZMod r) * (h₂ : ZMod r) * ((u₂ * s₂ : ℕ) : ZMod r)⁻¹
  let cu₁ : ZMod u₁ := (b₁ : ZMod u₁) * (h₁ : ZMod u₁) * ((r * q₂ : ℕ) : ZMod u₁)⁻¹
  let cu₂ : ZMod u₂ := (b₁ : ZMod u₂) * (h₂ : ZMod u₂) * ((r * s₂ : ℕ) : ZMod u₂)⁻¹
  let cv₁ : ZMod q₂ := (b₂ : ZMod q₂) * (h₁ : ZMod q₂) * ((r * u₁ : ℕ) : ZMod q₂)⁻¹
  let cv₂ : ZMod s₂ := (b₂ : ZMod s₂) * (h₂ : ZMod s₂) * ((r * u₂ : ℕ) : ZMod s₂)⁻¹
  let cr : ZMod r := ar₁ - ar₂
  let c₀ : ZMod m₀ := ((m₀ / r : ℕ) : ZMod m₀) * cr.val +
    ((m₀ / u₁ : ℕ) : ZMod m₀) * cu₁.val +
    ((m₀ / u₂ : ℕ) : ZMod m₀) * (-cu₂).val
  let c₁ : ZMod m₁ := ((m₁ / q₂ : ℕ) : ZMod m₁) * cv₁.val +
    ((m₁ / s₂ : ℕ) : ZMod m₁) * (-cv₂).val
  have hΘ₁ (n : ℤ) : sourceTheta r q₀ 1 q₁ q₂ a b₁ b₂ ℓ n h₁ =
      reciprocalUnitPhase r ar₁ (n : ZMod r) *
        reciprocalUnitPhase u₁ cu₁ (n : ZMod u₁) *
        reciprocalUnitPhase q₂ cv₁ ((n + ℓ * (r : ℤ) : ℤ) : ZMod q₂) := by
    have hp : r ≠ 0 ∧ q₀ * 1 * q₁ ≠ 0 ∧ q₂ ≠ 0 :=
      ⟨hr.ne_zero, by simpa only [Nat.mul_one] using hu₁.ne_zero, hq₂.ne_zero⟩
    let : NeZero (q₀ * 1 * q₁) := ⟨hp.2.1⟩
    rw [sourceTheta, dite_eq_left hp]
    dsimp only
    rw [hphase_modulus (q₀ * 1 * q₁) u₁ (by simp only [u₁, Nat.mul_one]) b₁ h₁ n (r * q₂)]
    simp only [Nat.mul_one]
    rw [show r * q₀ * q₁ = r * u₁ by simp only [u₁, Nat.mul_assoc]]
    rw [hphase_scale r _ _ _ ((ZMod.isUnit_iff_coprime _ _).2 hr₁.symm),
      hphase_scale u₁ _ _ _ ((ZMod.isUnit_iff_coprime _ _).2 (hru₁.mul_left huq.symm)),
      hphase_scale q₂ _ _ _ ((ZMod.isUnit_iff_coprime _ _).2 (hrq₂.mul_left huq))]
  have hΘ₂ (n : ℤ) : sourceTheta r q₀ 1 s₁ s₂ a b₁ b₂ ℓ n h₂ =
      reciprocalUnitPhase r ar₂ (n : ZMod r) *
        reciprocalUnitPhase u₂ cu₂ (n : ZMod u₂) *
        reciprocalUnitPhase s₂ cv₂ ((n + ℓ * (r : ℤ) : ℤ) : ZMod s₂) := by
    have hp : r ≠ 0 ∧ q₀ * 1 * s₁ ≠ 0 ∧ s₂ ≠ 0 :=
      ⟨hr.ne_zero, by simpa only [Nat.mul_one] using hu₂.ne_zero, hs₂sf.ne_zero⟩
    let : NeZero (q₀ * 1 * s₁) := ⟨hp.2.1⟩
    rw [sourceTheta, dite_eq_left hp]
    dsimp only
    rw [hphase_modulus (q₀ * 1 * s₁) u₂ (by simp only [u₂, Nat.mul_one]) b₁ h₂ n (r * s₂)]
    simp only [Nat.mul_one]
    rw [show r * q₀ * s₁ = r * u₂ by simp only [u₂, Nat.mul_assoc]]
    rw [hphase_scale r _ _ _ ((ZMod.isUnit_iff_coprime _ _).2 hr₂.symm),
      hphase_scale u₂ _ _ _ ((ZMod.isUnit_iff_coprime _ _).2 (hru₂.mul_left hus.symm)),
      hphase_scale s₂ _ _ _ ((ZMod.isUnit_iff_coprime _ _).2 (hrs₂.mul_left hus))]
  have hphase (n : ℤ) :
      sourceTheta r q₀ 1 q₁ q₂ a b₁ b₂ ℓ n h₁ *
        star (sourceTheta r q₀ 1 s₁ s₂ a b₁ b₂ ℓ n h₂) =
      reciprocalUnitPhase m₀ c₀ (n : ZMod m₀) *
        reciprocalUnitPhase m₁ c₁ ((n + ℓ * (r : ℤ) : ℤ) : ZMod m₁) := by
    rw [hΘ₁, hΘ₂, star_mul, star_mul, hphase_star, hphase_star, hphase_star]
    calc
      _ = ((reciprocalUnitPhase r ar₁ (n : ZMod r) *
          reciprocalUnitPhase r (-ar₂) (n : ZMod r)) *
          reciprocalUnitPhase u₁ cu₁ (n : ZMod u₁) *
          reciprocalUnitPhase u₂ (-cu₂) (n : ZMod u₂)) *
          (reciprocalUnitPhase q₂ cv₁ ((n + ℓ * (r : ℤ) : ℤ) : ZMod q₂) *
          reciprocalUnitPhase s₂ (-cv₂) ((n + ℓ * (r : ℤ) : ℤ) : ZMod s₂)) := by ring
      _ = _ := by
        rw [hphase_add, hphase_merge_three, hphase_merge]
        simp only [c₀, c₁, cr, m₀, m₁, sub_eq_add_neg]
  let t : ZMod r := ((q₀ * q₁ * q₂ * s₁ * s₂ : ℕ) : ZMod r)
  have ht : IsUnit t := by
    apply (ZMod.isUnit_iff_coprime _ _).2
    simpa only [u₁, u₂, Nat.mul_assoc] using
      (hr₁.mul_right (hr₂.coprime_mul_right_right.coprime_mul_left_right.mul_right hrs₂)).symm
  have hi₁ : ((u₁ * q₂ : ℕ) : ZMod r)⁻¹ = ((s₁ * s₂ : ℕ) : ZMod r) * t⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    calc
      _ = t * t⁻¹ := by dsimp [t, u₁]; push_cast; ring
      _ = 1 := ZMod.mul_inv_of_unit _ ht
  have hi₂ : ((u₂ * s₂ : ℕ) : ZMod r)⁻¹ = ((q₁ * q₂ : ℕ) : ZMod r) * t⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    calc
      _ = t * t⁻¹ := by dsimp [t, u₂]; push_cast; ring
      _ = 1 := ZMod.mul_inv_of_unit _ ht
  have htinv : IsUnit t⁻¹ := by
    obtain ⟨v, hv⟩ := ht
    rw [← hv, ZMod.inv_coe_unit]
    exact (v⁻¹).isUnit
  have hcr : cr = ((a : ZMod r) * t⁻¹) * (Δ : ZMod r) := by
    dsimp only [cr, ar₁, ar₂]
    rw [hi₁, hi₂]
    dsimp only [Δ]
    push_cast
    ring
  have hmr : Nat.Coprime (m₀ / r) r := by
    apply Nat.coprime_of_squarefree_mul
    simpa only [Nat.div_mul_cancel hrm₀] using hm₀sf
  have hc₀gcd : Nat.gcd c₀.val r = D := by
    have hc := hgcd_inflated r u₁ u₂ m₀ hrm₀ hu₁m₀ hu₂m₀ hru₁ hru₂ hmr
      cr cu₁ (-cu₂) Δ ((a : ZMod r) * t⁻¹)
      (((ZMod.isUnit_iff_coprime _ _).2 ha).mul htinv) hcr
    change Nat.gcd c₀.val r = Int.gcd Δ (r : ℤ) at hc
    exact hc.trans (Int.gcd_comm Δ (r : ℤ))
  let d₀ := m₀ / Nat.gcd m₀ m₁
  let d₁ := m₁ / Nat.gcd m₀ m₁
  let e₀ := d₀ / Nat.gcd q₀ d₀
  let e₁ := d₁ / Nat.gcd q₀ d₁
  have hd₀ : 0 < d₀ := Nat.div_gcd_pos_of_pos_left _ (NeZero.pos _)
  have hd₁ : 0 < d₁ := Nat.div_gcd_pos_of_pos_right _ (NeZero.pos _)
  have he₀ : 0 < e₀ := Nat.div_gcd_pos_of_pos_right _ hd₀
  have he₁ : 0 < e₁ := Nat.div_gcd_pos_of_pos_right _ hd₁
  have hre₀ : r ∣ e₀ := by
    have hrd₀ := hdiv_remove r m₀ m₁ hrm₀ hrm₁
    simpa only [e₀, Nat.gcd_comm] using hdiv_remove r d₀ q₀ hrd₀ hrq₀
  have hratio₀ : (Nat.gcd c₀.val e₀ : ℝ) / (e₀ : ℝ) ≤ (D : ℝ) / (r : ℝ) := by
    simpa only [Int.natAbs_natCast, hc₀gcd] using
      hgcd_ratio (c₀.val : ℤ) r e₀ (NeZero.pos _) he₀ hre₀
  have hratio₁ : (Nat.gcd c₁.val e₁ : ℝ) / (e₁ : ℝ) ≤ 1 := by
    apply (div_le_one (by exact_mod_cast he₁)).2
    exact_mod_cast Nat.gcd_le_right c₁.val he₁
  let m : Fin 2 → ℕ := ![m₀, m₁]
  let c : Fin 2 → ℤ := ![(c₀.val : ℤ), (c₁.val : ℤ)]
  let shifts : Fin 2 → ℤ := ![0, ℓ * (r : ℤ)]
  have hm : ∀ i, Squarefree (m i) := by intro i; fin_cases i <;> assumption
  let mean : ℝ := ∏ i : Fin 2,
    (Nat.gcd (c i).natAbs (m i / Nat.gcd (m 0) (m 1) /
      Nat.gcd q₀ (m i / Nat.gcd (m 0) (m 1))) : ℝ) /
      (m i / Nat.gcd (m 0) (m 1) / Nat.gcd q₀ (m i / Nat.gcd (m 0) (m 1)) : ℕ)
  have hmean : mean ≤ (D : ℝ) / (r : ℝ) := by
    dsimp only [mean]
    rw [Fin.prod_univ_two]
    change ((Nat.gcd c₀.val e₀ : ℝ) / (e₀ : ℝ)) *
      ((Nat.gcd c₁.val e₁ : ℝ) / (e₁ : ℝ)) ≤ _
    exact (mul_le_of_le_one_right (by positivity) hratio₁).trans hratio₀
  let I := Finset.Icc (⌈t₀ - T * N⌉ : ℤ) (⌊t₀ + T * N⌋ : ℤ)
  let f : ℤ → ℂ := fun n => ψ (((n : ℝ) - t₀) / N) *
    (reciprocalUnitPhase m₀ c₀ (n : ZMod m₀) *
      reciprocalUnitPhase m₁ c₁ ((n + ℓ * (r : ℤ) : ℤ) : ZMod m₁))
  let R := (Finset.Icc 1 q₀).filter (fun z : ℕ => sourceCompatibility r q₀ b₁ b₂ ℓ (z : ℤ) = 1)
  let W : ℕ → ℂ := fun z => ∑ n ∈ I, if Int.ModEq (q₀ : ℤ) n (z : ℤ) then f n else 0
  have hF (n : ℤ) : F n = (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) * f n := by
    dsimp only [F, f]
    rw [hphase]
    ring
  have hS : S = ∑ z ∈ R, W z := by
    change (∑ n ∈ I, F n) = _
    simp_rw [hF]
    exact hcompat_decompose q₀ r b₁ b₂ ℓ I f
  have hcard : (R.card : ℝ) ≤ 2 * (g : ℝ) := by
    have hh := sourceCompatibility_fixed_shift_count_le q₀ r b₁ b₂ q₀ ℓ hb₁ hrq₀
    simpa only [R, g, div_self (show (q₀ : ℝ) ≠ 0 by exact_mod_cast NeZero.ne q₀),
      one_add_one_eq_two, mul_comm] using hh
  have hsum (B₀ : ℝ) (hB₀ : 0 ≤ B₀) (hw : ∀ z ∈ R, ‖W z‖ ≤ K * (P : ℝ) ^ ε * B₀) :
      ‖S‖ ≤ (2 * K) * (P : ℝ) ^ ε * (g : ℝ) * B₀ := by
    rw [hS]
    calc
      ‖∑ z ∈ R, W z‖ ≤ ∑ _z ∈ R, K * (P : ℝ) ^ ε * B₀ := norm_sum_le_of_le _ hw
      _ = (R.card : ℝ) * (K * (P : ℝ) ^ ε * B₀) := by simp
      _ ≤ (2 * (g : ℝ)) * (K * (P : ℝ) ^ ε * B₀) :=
        mul_le_mul_of_nonneg_right hcard
          (mul_nonneg (mul_nonneg hK.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hB₀)
      _ = _ := by ring
  have hlocal (y : ℝ) (hy : 1 ≤ y)
      (hdense : ∀ X : ℝ, 1 ≤ X → X ≤ y * (P : ℝ) →
        ∃ d : ℕ, d ∣ P ∧ X / y ≤ (d : ℝ) ∧ (d : ℝ) ≤ X) (z : ℕ) :
      ‖W z‖ ≤ K * (P : ℝ) ^ ε *
        (Real.sqrt (N / (q₀ : ℝ)) * ((P : ℝ) * y) ^ (1 / 6 : ℝ) +
          (N / (q₀ : ℝ)) * ((D : ℝ) / (r : ℝ))) ∧
      ‖W z‖ ≤ K * (P : ℝ) ^ ε *
        (Real.sqrt ((P / q₀ : ℕ) : ℝ) + (N / (q₀ : ℝ)) * ((D : ℝ) / (r : ℝ))) := by
    have hmp : Nat.lcm (m 0) (m 1) = P := hmP
    have hh := hbound m hm y hy (by simpa only [hmp] using hdense)
      q₀ (by simpa only [hmp] using hq₀P) c shifts (z : ℤ) N t₀ hNd
      (by simpa only [hmp] using hN) ψ hψ hψs (by simpa only [hmp] using hψb)
    have hphase' (n : ℤ) :
        (∏ i : Fin 2, letI : NeZero (m i) := ⟨(hm i).ne_zero⟩
          reciprocalUnitPhase (m i) (c i : ZMod (m i))
            ((n + shifts i : ℤ) : ZMod (m i))) =
          reciprocalUnitPhase m₀ c₀ (n : ZMod m₀) *
            reciprocalUnitPhase m₁ c₁ ((n + ℓ * (r : ℤ) : ℤ) : ZMod m₁) := by
      rw [Fin.prod_univ_two]
      change reciprocalUnitPhase m₀ ((c₀.val : ℤ) : ZMod m₀)
        ((n + 0 : ℤ) : ZMod m₀) *
        reciprocalUnitPhase m₁ ((c₁.val : ℤ) : ZMod m₁)
          ((n + ℓ * (r : ℤ) : ℤ) : ZMod m₁) = _
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val, add_zero]
    dsimp only at hh
    simp_rw [hphase'] at hh
    change (∑' n : ℤ, if Int.ModEq (q₀ : ℤ) n (z : ℤ) then f n else 0) = W z ∧
      ‖W z‖ ≤ K * (Nat.lcm (m 0) (m 1) : ℝ) ^ ε *
        (Real.sqrt (N / (q₀ : ℝ)) * ((Nat.lcm (m 0) (m 1) : ℝ) * y) ^ (1 / 6 : ℝ) +
          (N / (q₀ : ℝ)) * mean) ∧
      ‖W z‖ ≤ K * (Nat.lcm (m 0) (m 1) : ℝ) ^ ε *
        (Real.sqrt ((Nat.lcm (m 0) (m 1) / q₀ : ℕ) : ℝ) + (N / (q₀ : ℝ)) * mean) at hh
    rw [hmp] at hh
    have hb : (N / (q₀ : ℝ)) * mean ≤ (N / (q₀ : ℝ)) * ((D : ℝ) / (r : ℝ)) :=
      mul_le_mul_of_nonneg_left hmean (div_nonneg hNpos.le (Nat.cast_nonneg _))
    have hk : 0 ≤ K * (P : ℝ) ^ ε := mul_nonneg hK.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact ⟨hh.2.1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) hk),
      hh.2.2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) hk)⟩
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
    exact (hlocal (P : ℝ) (by exact_mod_cast hPpos) (hdense_any P hPpos) z).2
  · intro Y hY₁ hY₂ hY₃ hY₄
    have hq₁q₂ : Nat.Coprime q₁ q₂ := huq.of_dvd_left (by dsimp [u₁]; exact dvd_mul_left _ _)
    have hs₁s₂ : Nat.Coprime s₁ s₂ := hus.of_dvd_left (by dsimp [u₂]; exact dvd_mul_left _ _)
    have hPY : Nat.lcm (Nat.lcm (r * q₀ * q₁) (r * q₀ * q₂))
        (Nat.lcm (r * q₀ * s₁) (r * q₀ * s₂)) = P := by
      rw [Nat.lcm_mul_left, Nat.lcm_mul_left, hq₁q₂.lcm_eq_mul, hs₁s₂.lcm_eq_mul]
      simp only [P, Nat.mul_assoc]
    have hY : Nonempty (DenseDivisibilityWitness Y 1 P) := by
      rw [← hPY]
      exact hdense_lcm Y _ _ (hdense_lcm Y _ _ hY₁ hY₂) (hdense_lcm Y _ _ hY₃ hY₄)
    have hdense : ∀ X : ℝ, 1 ≤ X → X ≤ (Y : ℝ) * (P : ℝ) →
        ∃ d : ℕ, d ∣ P ∧ X / (Y : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ X := by
      intro X hX hXY
      obtain ⟨u, v, huv, _, _, hlow, hupp⟩ :=
        (denseDivisibility_succ_iff.mp hY).2 0 0 rfl X hX hXY
      exact ⟨v, ⟨u, by simpa only [Nat.mul_comm] using huv⟩, hlow, hupp⟩
    apply hsum _ (add_nonneg
      (mul_nonneg (Real.sqrt_nonneg _)
        (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans Y.property)) _))
      (mul_nonneg (div_nonneg hNpos.le (Nat.cast_nonneg _))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
    intro z _
    exact (hlocal (Y : ℝ) Y.property hdense z).1

-- PrimeGaps186.lean 124724 .. 124993
section
open scoped ContDiff
open Classical in
theorem sourceTheta_pair_finite_cauchy_bounds
    (T A₀ A₁ Csrc ε : ℝ)
    (hT : 1 ≤ T) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r q₀ a b₁ b₂ N₀ : ℕ),
      ∀ (F : Finset (ℕ × ℕ)) (J : Finset ℤ),
        (∀ q ∈ F, Squarefree (r * q₀ * q.1 * q.2)) →
        Nat.Coprime a r → Nat.Coprime b₁ q₀ →
        ∀ (ℓ : ℤ) (N t₀ W L : ℝ),
          (q₀ : ℝ) ≤ N → 0 ≤ W → 0 ≤ L →
          (∀ q ∈ F, ∀ s ∈ F,
            N ≤ (Nat.lcm (r * q₀ * q.1 * q.2)
              (r * q₀ * s.1 * s.2) : ℝ) ^ Csrc) →
        ∀ (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ →
          Function.support ψ ⊆ Set.Icc (-T) T →
          (∀ t : ℝ, 0 ≤ ψ t) →
          (∀ t : ℝ, |ψ t| ≤ A₀ ∧ |deriv ψ t| ≤ A₁) →
        ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 N₀ →
          (∀ n ∈ β.support, ‖β n‖ ≤ W) →
          (∀ n ∈ β.support, 1 ≤ ψ (((n : ℝ) - t₀) / N)) →
        ∀ (c : (ℕ × ℕ) → ℤ → ℂ),
          (∀ q ∈ F, ∀ h ∈ J, ‖c q h‖ ≤ L) →
        let γ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
        let g : ℕ := Int.gcd (q₀ : ℤ) ℓ
        let P : (ℕ × ℕ) → (ℕ × ℕ) → ℕ := fun q s =>
          Nat.lcm (r * q₀ * q.1 * q.2) (r * q₀ * s.1 * s.2)
        let V : ℝ := (∑ q ∈ F, ‖∑ n ∈ γ.support,
          γ n * star (γ (n + ℓ * (r : ℤ))) *
            (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
            ∑ h ∈ J, c q h * sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h‖) ^ 2
        V ≤
          C * W ^ 4 * (g : ℝ) ^ 2 * (1 + (N₀ : ℝ) / (q₀ : ℝ)) * L ^ 2 *
            ∑ q ∈ F, ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J,
              (P q s : ℝ) ^ ε *
                (Real.sqrt ((P q s / q₀ : ℕ) : ℝ) +
                  (N / (q₀ : ℝ)) *
                    ((Int.gcd (r : ℤ)
                      (h * (s.1 : ℤ) * (s.2 : ℤ) -
                        k * (q.1 : ℤ) * (q.2 : ℤ)) : ℝ) / (r : ℝ))) ∧
        ∀ (Y : Set.Ici (1 : ℝ)),
          (∀ q ∈ F,
            Nonempty (DenseDivisibilityWitness
              Y 1 (r * q₀ * q.1)) ∧
            Nonempty (DenseDivisibilityWitness
              Y 1 (r * q₀ * q.2))) →
          V ≤
            C * W ^ 4 * (g : ℝ) ^ 2 * (1 + (N₀ : ℝ) / (q₀ : ℝ)) * L ^ 2 *
              ∑ q ∈ F, ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J,
                (P q s : ℝ) ^ ε *
                  (Real.sqrt (N / (q₀ : ℝ)) *
                    ((P q s : ℝ) * (Y : ℝ)) ^ (1 / 6 : ℝ) +
                    (N / (q₀ : ℝ)) *
                      ((Int.gcd (r : ℤ)
                        (h * (s.1 : ℤ) * (s.2 : ℤ) -
                          k * (q.1 : ℤ) * (q.2 : ℤ)) : ℝ) / (r : ℝ))) := by
  obtain ⟨C, hC, hcorr⟩ := sourceTheta_pair_smooth_correlation_bounds
    T A₀ A₁ 0 0 Csrc ε hT hA₀ hA₁ hε
  refine ⟨C, hC, ?_⟩
  intro r q₀ a b₁ b₂ N₀ F J hF ha hb₁ ℓ N t₀ W L hN hW hL
    hNP ψ hψ hψsupport hψnonneg hψbound β hβsupport hβ hψmajor c hc γ g P V
  by_cases hFempty : F = ∅
  · simp [V, hFempty]
  obtain ⟨q, hqF⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
  have hrq : Squarefree (r * q₀) := (hF q hqF).of_mul_left.of_mul_left
  have hq₀ : 0 < q₀ := Nat.pos_of_ne_zero hrq.of_mul_right.ne_zero
  have hq₀R : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hNpos : 0 < N := hq₀R.trans_le hN
  let : NeZero q₀ := ⟨hq₀.ne'⟩
  have hγ (n : ℤ) : ‖γ n‖ ≤ W := by
    by_cases hn : n ∈ γ.support
    · change n ∈ β.support.map (Nat.castEmbedding : ℕ ↪ ℤ) at hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hn
      simpa only [γ, Finsupp.embDomain_apply_self] using hβ m hm
    · rw [Finsupp.notMem_support_iff.mp hn, norm_zero]
      exact hW
  let b : ℤ → ℂ := fun n => γ n * star (γ (n + ℓ * (r : ℤ)))
  let χ : ℤ → ℝ := fun n => ψ (((n : ℝ) - t₀) / N)
  let I := Finset.Icc (⌈t₀ - T * N⌉ : ℤ) (⌊t₀ + T * N⌋ : ℤ)
  let K := γ.support ∪ I
  let S := K.filter (fun n => sourceCompatibility r q₀ b₁ b₂ ℓ n = 1)
  let f : (ℕ × ℕ) → ℤ → ℂ := fun q n =>
    ∑ h ∈ J, c q h * sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h
  have hcompat (n : ℤ) : sourceCompatibility r q₀ b₁ b₂ ℓ n = 1 ∨
      sourceCompatibility r q₀ b₁ b₂ ℓ n = 0 := ite_eq_or_eq _ _ _
  have hχzero (n : ℤ) (hn : n ∉ I) : χ n = 0 := by
    by_contra hne
    have ht := hψsupport hne
    have hlow : t₀ - T * N ≤ (n : ℝ) := by
      have := (le_div_iff₀ hNpos).mp ht.1
      linarith
    have hupp : (n : ℝ) ≤ t₀ + T * N := by
      have := (div_le_iff₀ hNpos).mp ht.2
      linarith
    exact hn (Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hlow, Int.le_floor.mpr hupp⟩)
  have hbzero (n : ℤ) (hn : n ∉ γ.support) : b n = 0 := by
    simp [b, Finsupp.notMem_support_iff.mp hn]
  have hmajor (n : ℤ) (_hn : n ∈ S) (hb : b n ≠ 0) : 1 ≤ χ n := by
    have hn : n ∈ γ.support := by
      by_contra hn
      exact hb (hbzero n hn)
    change n ∈ β.support.map (Nat.castEmbedding : ℕ ↪ ℤ) at hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hn
    simpa only [χ, Nat.castEmbedding_apply, Int.cast_natCast] using hψmajor m hm
  have hleft (q : ℕ × ℕ) :
      (∑ n ∈ γ.support, b n * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) * f q n) =
        ∑ n ∈ S, b n * f q n := by
    calc
      _ = ∑ n ∈ K, b n * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) * f q n := by
        apply Finset.sum_subset Finset.subset_union_left
        intro n _ hn
        simp only [hbzero n hn, zero_mul]
      _ = _ := by
        dsimp only [S]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n _
        rcases hcompat n with hn | hn <;> simp [hn]
  have hmoment : (∑ n ∈ S, ‖b n‖ ^ 2) ≤
      (g : ℝ) * (1 + (N₀ : ℝ) / (q₀ : ℝ)) * W ^ 4 := by
    have hb (n : ℤ) : ‖b n‖ ^ 2 ≤ W ^ 4 := by
      calc
        ‖b n‖ ^ 2 = (‖γ n‖ * ‖γ (n + ℓ * (r : ℤ))‖) ^ 2 := by
          simp only [b, norm_mul, norm_star]
        _ ≤ (W * W) ^ 2 := pow_le_pow_left₀ (by positivity)
          (mul_le_mul (hγ n) (hγ _) (norm_nonneg _) hW) 2
        _ = _ := by ring
    calc
      (∑ n ∈ S, ‖b n‖ ^ 2) =
          ∑ n ∈ γ.support,
            if sourceCompatibility r q₀ b₁ b₂ ℓ n = 1 then ‖b n‖ ^ 2 else 0 := by
        dsimp only [S]
        rw [Finset.sum_filter]
        symm
        apply Finset.sum_subset Finset.subset_union_left
        intro n _ hn
        simp only [hbzero n hn, norm_zero, zero_pow (by decide : 2 ≠ 0), ite_self]
      _ ≤ ∑ n ∈ γ.support,
          if sourceCompatibility r q₀ b₁ b₂ ℓ n = 1 then W ^ 4 else 0 := by
        apply Finset.sum_le_sum
        intro n _
        split_ifs
        · exact hb n
        · exact le_refl _
      _ = ∑ n ∈ β.support,
          if sourceCompatibility r q₀ b₁ b₂ ℓ (n : ℤ) = 1 then W ^ 4 else 0 := by
        simp [γ]
      _ ≤ ∑ n ∈ Finset.Icc 1 N₀,
          if sourceCompatibility r q₀ b₁ b₂ ℓ (n : ℤ) = 1 then W ^ 4 else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg hβsupport
          (fun _ _ _ => ite_nonneg (pow_nonneg hW 4) le_rfl)
      _ = (((Finset.Icc 1 N₀).filter (fun n : ℕ =>
          sourceCompatibility r q₀ b₁ b₂ ℓ (n : ℤ) = 1)).card : ℝ) * W ^ 4 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (sourceCompatibility_fixed_shift_count_le q₀ r b₁ b₂ N₀ ℓ hb₁
          (Nat.coprime_of_squarefree_mul hrq)) (pow_nonneg hW 4)
  let Ψ : ℝ → ℂ := fun t => (ψ t : ℂ)
  have hΨ : ContDiff ℝ 1 Ψ := Complex.ofRealCLM.contDiff.comp hψ
  have hΨsupport : Function.support Ψ ⊆ Set.Icc (-T) T :=
    (Function.support_comp_subset Complex.ofReal_zero ψ).trans hψsupport
  have hderiv : deriv Ψ = fun t => ((deriv ψ t : ℝ) : ℂ) := by
    funext t
    exact ((hψ.differentiable (by norm_num) t).hasDerivAt.ofReal_comp).deriv
  have hgram (q s : ℕ × ℕ) :
      (∑ n ∈ S, (χ n : ℂ) * f q n * star (f s n)) =
        ∑ h ∈ J, ∑ k ∈ J, c q h * star (c s k) *
          ∑ n ∈ I, (χ n : ℂ) * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
            (sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h *
              star (sourceTheta r q₀ 1 s.1 s.2 a b₁ b₂ ℓ n k)) := by
    calc
      _ = ∑ n ∈ K, (χ n : ℂ) * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          f q n * star (f s n) := by
        dsimp only [S]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n _
        rcases hcompat n with hn | hn <;> simp [hn]
      _ = ∑ n ∈ I, (χ n : ℂ) * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          f q n * star (f s n) := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro n _ hn
        simp only [hχzero n hn, Complex.ofReal_zero, zero_mul]
      _ = ∑ n ∈ I, ∑ h ∈ J, ∑ k ∈ J,
          c q h * star (c s k) *
            ((χ n : ℂ) * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
              (sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h *
                star (sourceTheta r q₀ 1 s.1 s.2 a b₁ b₂ ℓ n k))) := by
        simp only [f, star_sum, star_mul, Finset.mul_sum,
          mul_assoc, mul_left_comm, mul_comm]
        apply Finset.sum_congr rfl
        intro n _
        exact Finset.sum_comm
      _ = _ := by
        rw [← Finset.sum_comm_cycle]
        simp only [Finset.mul_sum]
  have hconsume (E : (ℕ × ℕ) → (ℕ × ℕ) → ℤ → ℤ → ℝ)
      (hpair : ∀ q ∈ F, ∀ s ∈ F, ∀ h k : ℤ,
        ‖∑ n ∈ I, (χ n : ℂ) * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          (sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h *
            star (sourceTheta r q₀ 1 s.1 s.2 a b₁ b₂ ℓ n k))‖ ≤
              C * (g : ℝ) * E q s h k) :
      V ≤ C * W ^ 4 * (g : ℝ) ^ 2 * (1 + (N₀ : ℝ) / (q₀ : ℝ)) * L ^ 2 *
        ∑ q ∈ F, ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J, E q s h k := by
    have hgrambound (q : ℕ × ℕ) (hq : q ∈ F) (s : ℕ × ℕ) (hs : s ∈ F) :
        ‖∑ n ∈ S, (χ n : ℂ) * f q n * star (f s n)‖ ≤
          L ^ 2 * C * (g : ℝ) * ∑ h ∈ J, ∑ k ∈ J, E q s h k := by
      rw [hgram]
      conv_rhs => simp only [Finset.mul_sum]
      refine norm_sum_le_of_le _ (fun h hh => ?_)
      refine norm_sum_le_of_le _ (fun k hk => ?_)
      have hcoeff : ‖c q h * star (c s k)‖ ≤ L ^ 2 := by
        simpa only [norm_mul, norm_star, pow_two] using
          mul_le_mul (hc q hq h hh) (hc s hs k hk) (norm_nonneg _) hL
      calc
        _ = ‖c q h * star (c s k)‖ * ‖∑ n ∈ I,
            (χ n : ℂ) * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
              (sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h *
                star (sourceTheta r q₀ 1 s.1 s.2 a b₁ b₂ ℓ n k))‖ := norm_mul _ _
        _ ≤ L ^ 2 * (C * (g : ℝ) * E q s h k) :=
          mul_le_mul hcoeff (hpair q hq s hs h k) (norm_nonneg _) (sq_nonneg _)
        _ = _ := by ring
    have henergy : (∑ q ∈ F, ∑ s ∈ F,
        ‖∑ n ∈ S, (χ n : ℂ) * f q n * star (f s n)‖) ≤
          L ^ 2 * C * (g : ℝ) * ∑ q ∈ F, ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J, E q s h k := by
      calc
        _ ≤ ∑ q ∈ F, ∑ s ∈ F,
            L ^ 2 * C * (g : ℝ) * ∑ h ∈ J, ∑ k ∈ J, E q s h k :=
          Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun s hs => hgrambound q hq s hs
        _ = _ := by simp only [Finset.mul_sum]
    have hcs := sourceTheta_finite_weighted_cauchy F S b f χ
      (fun n _ => hψnonneg _) hmajor
    change (∑ q ∈ F, ‖∑ n ∈ γ.support,
      b n * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) * f q n‖) ^ 2 ≤ _
    simp_rw [hleft]
    calc
      _ ≤ (∑ n ∈ S, ‖b n‖ ^ 2) * ∑ q ∈ F, ∑ s ∈ F,
          ‖∑ n ∈ S, (χ n : ℂ) * f q n * star (f s n)‖ := hcs
      _ ≤ ((g : ℝ) * (1 + (N₀ : ℝ) / (q₀ : ℝ)) * W ^ 4) *
          (L ^ 2 * C * (g : ℝ) * ∑ q ∈ F, ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J, E q s h k) :=
        mul_le_mul hmoment henergy (by positivity) (by positivity)
      _ = _ := by ring
  have hΨbound (q s : ℕ × ℕ) : ∀ t : ℝ,
      ‖Ψ t‖ ≤ A₀ * (Real.log (2 * (P q s : ℝ) * N)) ^ (0 : ℝ) ∧
      ‖deriv Ψ t‖ ≤ A₁ * (Real.log (2 * (P q s : ℝ) * N)) ^ (0 : ℝ) := by
    intro t
    simpa only [Ψ, hderiv, Complex.norm_real, Real.norm_eq_abs,
      Real.rpow_zero, mul_one] using hψbound t
  constructor
  · apply hconsume
    intro q hq s hs h k
    have hh := (hcorr r q₀ q.1 q.2 s.1 s.2 a b₁ b₂
      (hF q hq) (hF s hs) ha hb₁ ℓ h k N t₀ hN (hNP q hq s hs)
      Ψ hΨ hΨsupport (hΨbound q s)).2.1
    change _ ≤ C * (P q s : ℝ) ^ ε * (g : ℝ) * _ at hh
    calc
      _ ≤ C * (P q s : ℝ) ^ ε * (g : ℝ) * _ := hh
      _ = _ := by ring
  · intro Y hY
    apply hconsume
    intro q hq s hs h k
    have hh := (hcorr r q₀ q.1 q.2 s.1 s.2 a b₁ b₂
      (hF q hq) (hF s hs) ha hb₁ ℓ h k N t₀ hN (hNP q hq s hs)
      Ψ hΨ hΨsupport (hΨbound q s)).2.2 Y
        (hY q hq).1 (hY q hq).2 (hY s hs).1 (hY s hs).2
    change _ ≤ C * (P q s : ℝ) ^ ε * (g : ℝ) * _ at hh
    calc
      _ ≤ C * (P q s : ℝ) ^ ε * (g : ℝ) * _ := hh
      _ = _ := by ring
end

-- PrimeGaps186.lean 125265 .. 125493
section
open scoped ContDiff
open Classical in
theorem sourceTheta_split_fiber_dense_cauchy_bound
    (T A₀ A₁ κ η : ℝ)
    (hT : 1 ≤ T) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (hκ : 0 < κ) (hη : 0 < η) :
    ∃ C X : ℝ, 0 < C ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ r q₀ u q₂ a b₁ b₂ N₀ H K : ℕ,
        0 < r → 0 < q₀ → 0 < u → 0 < q₂ →
        (r : ℝ) ≤ x ^ κ → (H : ℝ) * (K : ℝ) ≤ x ^ κ →
        (r : ℝ) * (q₀ : ℝ) * (u : ℝ) * (K : ℝ) ^ 2 * (q₂ : ℝ) ≤ x ^ κ →
      ∀ (F : Finset ℕ) (J : Finset ℤ),
        (∀ v ∈ F, 0 < v ∧ v ≤ K ∧ Squarefree (r * q₀ * (u * v) * q₂)) →
        (∀ h ∈ J, h ≠ 0 ∧ -(H : ℤ) ≤ h ∧ h ≤ (H : ℤ)) →
        Nat.Coprime a r → Nat.Coprime b₁ q₀ →
      ∀ (ℓ : ℤ) (N t₀ W L : ℝ),
        (q₀ : ℝ) ≤ N → N ≤ (r : ℝ) ^ (3 : ℝ) → 0 ≤ W → 0 ≤ L →
      ∀ (Y : Set.Ici (1 : ℝ)),
        (∀ v ∈ F,
          Nonempty (DenseDivisibilityWitness
            Y 1 (r * q₀ * (u * v))) ∧
          Nonempty (DenseDivisibilityWitness
            Y 1 (r * q₀ * q₂))) →
      ∀ (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ →
        Function.support ψ ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, 0 ≤ ψ t) →
        (∀ t : ℝ, |ψ t| ≤ A₀ ∧ |deriv ψ t| ≤ A₁) →
      ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 N₀ →
        (∀ n ∈ β.support, ‖β n‖ ≤ W) →
        (∀ n ∈ β.support, 1 ≤ ψ (((n : ℝ) - t₀) / N)) →
      ∀ (c : ℕ → ℤ → ℂ), (∀ v ∈ F, ∀ h ∈ J, ‖c v h‖ ≤ L) →
      let βℤ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      let P₀ : ℝ := (r : ℝ) * (q₀ : ℝ) * (u : ℝ) * (K : ℝ) ^ 2 * (q₂ : ℝ)
      (∑ v ∈ F, ‖∑ n ∈ βℤ.support,
        βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
          (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          ∑ h ∈ J, c v h * sourceTheta r q₀ 1 (u * v) q₂ a b₁ b₂ ℓ n h‖) ^ 2 ≤
        C * W ^ 4 * (Int.gcd (q₀ : ℤ) ℓ : ℝ) ^ 2 *
          (1 + (N₀ : ℝ) / (q₀ : ℝ)) * L ^ 2 * x ^ η *
          ((J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 *
              (Real.sqrt (N / (q₀ : ℝ)) * (P₀ * (Y : ℝ)) ^ (1 / 6 : ℝ)) +
            (N / (q₀ : ℝ) / (r : ℝ)) *
              (x ^ η * (J.card : ℝ) * (F.card : ℝ) *
                ((H : ℝ) * (K : ℝ) + (r : ℝ)))) := by
  obtain ⟨C, hC, hphase⟩ := sourceTheta_pair_finite_cauchy_bounds
    T A₀ A₁ 3 (η / κ) hT hA₀ hA₁ (div_pos hη hκ)
  obtain ⟨X, hX, hgcd⟩ := sourceSignedProduct_pair_gcd_sum_uniform κ η hκ hη
  refine ⟨C, X, hC, hX, ?_⟩
  intro x hx r q₀ u q₂ a b₁ b₂ N₀ H K hr hq₀ hu hq₂ hrx hHKx hP₀x
    F J hF hJ ha hb₁ ℓ N t₀ W L hN hNr hW hL Y hY ψ hψ hψs hψ0 hψb
    β hβs hβ hψmajor c hc βℤ P₀
  have hxone : 1 ≤ x := hX.trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast hr
  have hq₀pos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hNpos : 0 < N := hq₀pos.trans_le hN
  have hYpos : 0 < (Y : ℝ) := zero_lt_one.trans_le Y.property
  by_cases hFempty : F = ∅
  · simp only [hFempty, Finset.sum_empty, zero_pow (by decide : 2 ≠ 0),
      Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero, add_zero, le_refl]
  obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
  have hK : 0 < K := (hF v₀ hv₀).1.trans_le (hF v₀ hv₀).2.1
  have hP₀pos : 0 < P₀ := by dsimp only [P₀]; positivity
  let f : ℕ → ℕ × ℕ := fun v => (u * v, q₂)
  let Fq : Finset (ℕ × ℕ) := F.image f
  have hfinj : Function.Injective f := by
    intro v w hvw
    exact Nat.eq_of_mul_eq_mul_left hu (congrArg Prod.fst hvw)
  have hsum (g : (ℕ × ℕ) → ℝ) :
      (∑ q ∈ Fq, g q) = ∑ v ∈ F, g (f v) :=
    Finset.sum_image (fun _ _ _ _ hvw => hfinj hvw)
  have hFq (q : ℕ × ℕ) (hq : q ∈ Fq) : Squarefree (r * q₀ * q.1 * q.2) := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    exact (hF v hv).2.2
  have hYq (q : ℕ × ℕ) (hq : q ∈ Fq) :
      Nonempty (DenseDivisibilityWitness Y 1 (r * q₀ * q.1)) ∧
      Nonempty (DenseDivisibilityWitness Y 1 (r * q₀ * q.2)) := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    exact hY v hv
  let P : ℕ → ℕ → ℕ := fun v w =>
    Nat.lcm (r * q₀ * (u * v) * q₂) (r * q₀ * (u * w) * q₂)
  have hP (v : ℕ) (hv : v ∈ F) (w : ℕ) (hw : w ∈ F) :
      0 < P v w ∧ (r : ℝ) ≤ (P v w : ℝ) ∧ (P v w : ℝ) ≤ P₀ := by
    have hvpos : 0 < v := (hF v hv).1
    have hwpos : 0 < w := (hF w hw).1
    have hp : 0 < P v w := Nat.pos_of_ne_zero
      (Nat.lcm_ne_zero (hF v hv).2.2.ne_zero (hF w hw).2.2.ne_zero)
    have hdr : r ∣ P v w :=
      (show r ∣ r * q₀ * (u * v) * q₂ from ⟨q₀ * (u * v) * q₂, by ring⟩).trans
        (Nat.dvd_lcm_left _ _)
    have hdP : P v w ∣ r * q₀ * u * v * w * q₂ := by
      apply Nat.lcm_dvd
      · exact ⟨w, by ring⟩
      · exact ⟨v, by ring⟩
    refine ⟨hp, by exact_mod_cast Nat.le_of_dvd hp hdr, ?_⟩
    calc
      (P v w : ℝ) ≤ ((r * q₀ * u * v * w * q₂ : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (by positivity) hdP
      _ = (r : ℝ) * (q₀ : ℝ) * (u : ℝ) * ((v : ℝ) * (w : ℝ)) * (q₂ : ℝ) := by
        push_cast
        ring
      _ ≤ P₀ := by
        dsimp only [P₀]
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul (Nat.cast_le.mpr (hF v hv).2.1)
              (Nat.cast_le.mpr (hF w hw).2.1) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (by positivity)) (Nat.cast_nonneg q₂)
  have hNP (q : ℕ × ℕ) (hq : q ∈ Fq) (s : ℕ × ℕ) (hs : s ∈ Fq) :
      N ≤ (Nat.lcm (r * q₀ * q.1 * q.2) (r * q₀ * s.1 * s.2) : ℝ) ^ (3 : ℝ) := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
    exact hNr.trans (Real.rpow_le_rpow hrpos.le (hP v hv w hw).2.1 (by norm_num))
  have hPη (v : ℕ) (hv : v ∈ F) (w : ℕ) (hw : w ∈ F) :
      (P v w : ℝ) ^ (η / κ) ≤ x ^ η := by
    calc
      _ ≤ (x ^ κ) ^ (η / κ) := Real.rpow_le_rpow (Nat.cast_nonneg _)
        ((hP v hv w hw).2.2.trans hP₀x) (div_nonneg hη.le hκ.le)
      _ = x ^ η := by rw [← Real.rpow_mul hxpos.le]; congr 1; field_simp
  have hcop : Int.gcd ((u * q₂ : ℕ) : ℤ) (r : ℤ) = 1 := by
    have hsf : Squarefree (r * (u * q₂)) := by
      have hh : Squarefree ((r * (u * q₂)) * (q₀ * v₀)) := by
        convert (hF v₀ hv₀).2.2 using 1
        ring
      exact hh.of_mul_left
    have hh := (Nat.coprime_of_squarefree_mul hsf).symm.gcd_eq_one
    simpa only [Int.gcd_natCast_natCast] using hh
  have hdet (v w : ℕ) (h k : ℤ) :
      Int.gcd (r : ℤ) (h * ((u * w : ℕ) : ℤ) * (q₂ : ℤ) -
        k * ((u * v : ℕ) : ℤ) * (q₂ : ℤ)) =
      Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) := by
    rw [Int.gcd_comm]
    have heq : h * ((u * w : ℕ) : ℤ) * (q₂ : ℤ) -
        k * ((u * v : ℕ) : ℤ) * (q₂ : ℤ) =
        ((u * q₂ : ℕ) : ℤ) * (h * (w : ℤ) - k * (v : ℤ)) := by push_cast; ring
    rw [heq, Int.gcd_mul_right_left_of_gcd_eq_one hcop]
  let F₁ : Finset (ℕ × ℕ) := F.image (fun v => (v, 1))
  have hsum₁ (g : (ℕ × ℕ) → ℝ) :
      (∑ q ∈ F₁, g q) = ∑ v ∈ F, g (v, 1) :=
    Finset.sum_image (fun _ _ _ _ hvw => congrArg Prod.fst hvw)
  have hcard₁ : F₁.card = F.card :=
    Finset.card_image_of_injective F (fun _ _ hvw => congrArg Prod.fst hvw)
  have hG₁ := hgcd x hx r H K hr hrx hHKx J F₁ hJ (by
    intro t ht
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨(hF v hv).1, by norm_num, by simpa using (hF v hv).2.1⟩)
  simp_rw [hsum₁] at hG₁
  simp only [Nat.cast_one, mul_one, hcard₁] at hG₁
  let G : ℝ := ∑ v ∈ F, ∑ w ∈ F, ∑ h ∈ J, ∑ k ∈ J,
    (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ)
  have hG : G ≤ x ^ η * (J.card : ℝ) * (F.card : ℝ) *
      ((H : ℝ) * (K : ℝ) + (r : ℝ)) := by
    have heq : G = ∑ h ∈ J, ∑ w ∈ F, ∑ k ∈ J, ∑ v ∈ F,
        (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ) := by
      calc
        G = ∑ w ∈ F, ∑ v ∈ F, ∑ h ∈ J, ∑ k ∈ J,
            (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ) := Finset.sum_comm
        _ = ∑ w ∈ F, ∑ h ∈ J, ∑ k ∈ J, ∑ v ∈ F,
            (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ) := by
          apply Finset.sum_congr rfl
          intro w _
          exact Finset.sum_comm_cycle.symm
        _ = _ := Finset.sum_comm
    rw [heq]
    exact hG₁
  let c' : (ℕ × ℕ) → ℤ → ℂ := fun q h => c (q.1 / u) h
  have hc' (q : ℕ × ℕ) (hq : q ∈ Fq) (h : ℤ) (hh : h ∈ J) : ‖c' q h‖ ≤ L := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    simpa only [c', f, Nat.mul_div_cancel_left _ hu] using hc v hv h hh
  have hraw := (hphase r q₀ a b₁ b₂ N₀ Fq J hFq ha hb₁ ℓ N t₀ W L
    hN hW hL hNP ψ hψ hψs hψ0 hψb β hβs hβ hψmajor c' hc').2 Y hYq
  simp_rw [hsum] at hraw
  simp only [f, c', Nat.mul_div_cancel_left _ hu] at hraw
  change _ ≤ C * W ^ 4 * (Int.gcd (q₀ : ℤ) ℓ : ℝ) ^ 2 *
    (1 + (N₀ : ℝ) / (q₀ : ℝ)) * L ^ 2 *
      ∑ v ∈ F, ∑ w ∈ F, ∑ h ∈ J, ∑ k ∈ J,
        (P v w : ℝ) ^ (η / κ) *
          (Real.sqrt (N / (q₀ : ℝ)) * ((P v w : ℝ) * (Y : ℝ)) ^ (1 / 6 : ℝ) +
            (N / (q₀ : ℝ)) * ((Int.gcd (r : ℤ)
              (h * ((u * w : ℕ) : ℤ) * (q₂ : ℤ) -
                k * ((u * v : ℕ) : ℤ) * (q₂ : ℤ)) : ℝ) / (r : ℝ))) at hraw
  simp_rw [hdet] at hraw
  let B : ℝ := Real.sqrt (N / (q₀ : ℝ)) * (P₀ * (Y : ℝ)) ^ (1 / 6 : ℝ)
  let A : ℝ := N / (q₀ : ℝ) / (r : ℝ)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hmain : (∑ v ∈ F, ‖∑ n ∈ βℤ.support,
      βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
        (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
        ∑ h ∈ J, c v h * sourceTheta r q₀ 1 (u * v) q₂ a b₁ b₂ ℓ n h‖) ^ 2 ≤
      C * W ^ 4 * (Int.gcd (q₀ : ℤ) ℓ : ℝ) ^ 2 *
      (1 + (N₀ : ℝ) / (q₀ : ℝ)) * L ^ 2 *
      ∑ v ∈ F, ∑ w ∈ F, ∑ h ∈ J, ∑ k ∈ J,
        x ^ η * (B + A * (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ)) := by
    apply hraw.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro v hv
    apply Finset.sum_le_sum
    intro w hw
    apply Finset.sum_le_sum
    intro h _
    apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul (hPη v hv w hw) ?_ (by positivity) (Real.rpow_nonneg hxpos.le _)
    have hroot : Real.sqrt (N / (q₀ : ℝ)) *
        ((P v w : ℝ) * (Y : ℝ)) ^ (1 / 6 : ℝ) ≤ B := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      exact Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right (hP v hv w hw).2.2 (zero_le_one.trans Y.property))
        (by norm_num)
    have hmean : (N / (q₀ : ℝ)) *
        ((Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ) / (r : ℝ)) =
        A * (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ) := by
      dsimp only [A]
      ring
    rw [hmean]
    exact add_le_add hroot le_rfl
  have hsumAffine : (∑ v ∈ F, ∑ w ∈ F, ∑ h ∈ J, ∑ k ∈ J,
        x ^ η * (B + A * (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ))) =
      x ^ η * ((J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * B + A * G) :=
    sourceHighGamma_four_sum_affine F J (x ^ η) B A
      (fun v w h k => (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ))
  rw [hsumAffine] at hmain
  apply hmain.trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hG hA)
end

-- PrimeGaps186.lean 127848 .. 129635
section
open scoped ContDiff
open Classical in
theorem sourceTheta_fixed_first_fiber_dense_cauchy_bound
    (T A₀ A₁ κ η : ℝ)
    (hT : 1 ≤ T) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (hκ : 0 < κ) (hη : 0 < η) :
    ∃ C X : ℝ, 0 < C ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ r q₀ q₁ a b₁ b₂ N₀ H K : ℕ,
        0 < r → 0 < q₀ → 0 < q₁ →
        (r : ℝ) ≤ x ^ κ → (H : ℝ) * (K : ℝ) ≤ x ^ κ →
        (r : ℝ) * (q₀ : ℝ) * (q₁ : ℝ) * (K : ℝ) ^ 2 ≤ x ^ κ →
      ∀ (F : Finset ℕ) (J : Finset ℤ),
        (∀ v ∈ F, 0 < v ∧ v ≤ K ∧ Squarefree (r * q₀ * q₁ * v)) →
        (∀ h ∈ J, h ≠ 0 ∧ -(H : ℤ) ≤ h ∧ h ≤ (H : ℤ)) →
        Nat.Coprime a r → Nat.Coprime b₁ q₀ →
      ∀ (ℓ : ℤ) (N t₀ W L : ℝ),
        (q₀ : ℝ) ≤ N → N ≤ (r : ℝ) ^ (3 : ℝ) → 0 ≤ W → 0 ≤ L →
      ∀ (Y : Set.Ici (1 : ℝ)),
        (∀ v ∈ F,
          Nonempty (DenseDivisibilityWitness
            Y 1 (r * q₀ * q₁)) ∧
          Nonempty (DenseDivisibilityWitness
            Y 1 (r * q₀ * v))) →
      ∀ (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ →
        Function.support ψ ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, 0 ≤ ψ t) →
        (∀ t : ℝ, |ψ t| ≤ A₀ ∧ |deriv ψ t| ≤ A₁) →
      ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 N₀ →
        (∀ n ∈ β.support, ‖β n‖ ≤ W) →
        (∀ n ∈ β.support, 1 ≤ ψ (((n : ℝ) - t₀) / N)) →
      ∀ (c : ℕ → ℤ → ℂ), (∀ v ∈ F, ∀ h ∈ J, ‖c v h‖ ≤ L) →
      let βℤ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      let P₀ : ℝ := (r : ℝ) * (q₀ : ℝ) * (q₁ : ℝ) * (K : ℝ) ^ 2
      (∑ v ∈ F, ‖∑ n ∈ βℤ.support,
        βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
          (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          ∑ h ∈ J, c v h * sourceTheta r q₀ 1 q₁ v a b₁ b₂ ℓ n h‖) ^ 2 ≤
        C * W ^ 4 * (Int.gcd (q₀ : ℤ) ℓ : ℝ) ^ 2 *
          (1 + (N₀ : ℝ) / (q₀ : ℝ)) * L ^ 2 * x ^ η *
          ((J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 *
              (Real.sqrt (N / (q₀ : ℝ)) * (P₀ * (Y : ℝ)) ^ (1 / 6 : ℝ)) +
            (N / (q₀ : ℝ) / (r : ℝ)) *
              (x ^ η * (J.card : ℝ) * (F.card : ℝ) *
                ((H : ℝ) * (K : ℝ) + (r : ℝ)))) := by
  obtain ⟨C, hC, hphase⟩ := sourceTheta_pair_finite_cauchy_bounds
    T A₀ A₁ 3 (η / κ) hT hA₀ hA₁ (div_pos hη hκ)
  obtain ⟨X, hX, hgcd⟩ := sourceSignedProduct_pair_gcd_sum_uniform κ η hκ hη
  refine ⟨C, X, hC, hX, ?_⟩
  intro x hx r q₀ q₁ a b₁ b₂ N₀ H K hr hq₀ hq₁ hrx hHKx hP₀x
    F J hF hJ ha hb₁ ℓ N t₀ W L hN hNr hW hL Y hY ψ hψ hψs hψ0 hψb
    β hβs hβ hψmajor c hc βℤ P₀
  have hxone : 1 ≤ x := hX.trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast hr
  have hq₀pos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hNpos : 0 < N := hq₀pos.trans_le hN
  have hYpos : 0 < (Y : ℝ) := zero_lt_one.trans_le Y.property
  by_cases hFempty : F = ∅
  · simp only [hFempty, Finset.sum_empty, zero_pow (by decide : 2 ≠ 0),
      Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero, add_zero, le_refl]
  obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
  have hK : 0 < K := (hF v₀ hv₀).1.trans_le (hF v₀ hv₀).2.1
  have hP₀pos : 0 < P₀ := by dsimp only [P₀]; positivity
  let f : ℕ → ℕ × ℕ := fun v => (q₁, v)
  let Fq : Finset (ℕ × ℕ) := F.image f
  have hfinj : Function.Injective f := by
    intro v w hvw
    exact congrArg Prod.snd hvw
  have hsum (g : (ℕ × ℕ) → ℝ) :
      (∑ q ∈ Fq, g q) = ∑ v ∈ F, g (f v) :=
    Finset.sum_image (fun _ _ _ _ hvw => hfinj hvw)
  have hFq (q : ℕ × ℕ) (hq : q ∈ Fq) : Squarefree (r * q₀ * q.1 * q.2) := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    exact (hF v hv).2.2
  have hYq (q : ℕ × ℕ) (hq : q ∈ Fq) :
      Nonempty (DenseDivisibilityWitness Y 1 (r * q₀ * q.1)) ∧
      Nonempty (DenseDivisibilityWitness Y 1 (r * q₀ * q.2)) := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    exact hY v hv
  let P : ℕ → ℕ → ℕ := fun v w =>
    Nat.lcm (r * q₀ * q₁ * v) (r * q₀ * q₁ * w)
  have hP (v : ℕ) (hv : v ∈ F) (w : ℕ) (hw : w ∈ F) :
      0 < P v w ∧ (r : ℝ) ≤ (P v w : ℝ) ∧ (P v w : ℝ) ≤ P₀ := by
    have hvpos : 0 < v := (hF v hv).1
    have hwpos : 0 < w := (hF w hw).1
    have hp : 0 < P v w := Nat.pos_of_ne_zero
      (Nat.lcm_ne_zero (hF v hv).2.2.ne_zero (hF w hw).2.2.ne_zero)
    have hdr : r ∣ P v w :=
      (show r ∣ r * q₀ * q₁ * v from ⟨q₀ * q₁ * v, by ring⟩).trans
        (Nat.dvd_lcm_left _ _)
    have hdP : P v w ∣ r * q₀ * q₁ * v * w := by
      apply Nat.lcm_dvd
      · exact ⟨w, by ring⟩
      · exact ⟨v, by ring⟩
    refine ⟨hp, by exact_mod_cast Nat.le_of_dvd hp hdr, ?_⟩
    calc
      (P v w : ℝ) ≤ ((r * q₀ * q₁ * v * w : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (by positivity) hdP
      _ = (r : ℝ) * (q₀ : ℝ) * (q₁ : ℝ) * ((v : ℝ) * (w : ℝ)) := by
        push_cast
        ring
      _ ≤ P₀ := by
        dsimp only [P₀]
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (Nat.cast_le.mpr (hF v hv).2.1)
            (Nat.cast_le.mpr (hF w hw).2.1) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (by positivity)
  have hNP (q : ℕ × ℕ) (hq : q ∈ Fq) (s : ℕ × ℕ) (hs : s ∈ Fq) :
      N ≤ (Nat.lcm (r * q₀ * q.1 * q.2) (r * q₀ * s.1 * s.2) : ℝ) ^ (3 : ℝ) := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
    exact hNr.trans (Real.rpow_le_rpow hrpos.le (hP v hv w hw).2.1 (by norm_num))
  have hPη (v : ℕ) (hv : v ∈ F) (w : ℕ) (hw : w ∈ F) :
      (P v w : ℝ) ^ (η / κ) ≤ x ^ η := by
    calc
      _ ≤ (x ^ κ) ^ (η / κ) := Real.rpow_le_rpow (Nat.cast_nonneg _)
        ((hP v hv w hw).2.2.trans hP₀x) (div_nonneg hη.le hκ.le)
      _ = x ^ η := by rw [← Real.rpow_mul hxpos.le]; congr 1; field_simp
  have hcop : Int.gcd (q₁ : ℤ) (r : ℤ) = 1 := by
    have hsf : Squarefree (r * q₁) := by
      have hh : Squarefree ((r * q₁) * (q₀ * v₀)) := by
        convert (hF v₀ hv₀).2.2 using 1
        ring
      exact hh.of_mul_left
    have hh := (Nat.coprime_of_squarefree_mul hsf).symm.gcd_eq_one
    simpa only [Int.gcd_natCast_natCast] using hh
  have hdet (v w : ℕ) (h k : ℤ) :
      Int.gcd (r : ℤ) (h * (q₁ : ℤ) * (w : ℤ) -
        k * (q₁ : ℤ) * (v : ℤ)) =
      Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) := by
    rw [Int.gcd_comm]
    have heq : h * (q₁ : ℤ) * (w : ℤ) -
        k * (q₁ : ℤ) * (v : ℤ) =
        (q₁ : ℤ) * (h * (w : ℤ) - k * (v : ℤ)) := by ring
    rw [heq, Int.gcd_mul_right_left_of_gcd_eq_one hcop]
  let F₁ : Finset (ℕ × ℕ) := F.image (fun v => (v, 1))
  have hsum₁ (g : (ℕ × ℕ) → ℝ) :
      (∑ q ∈ F₁, g q) = ∑ v ∈ F, g (v, 1) :=
    Finset.sum_image (fun _ _ _ _ hvw => congrArg Prod.fst hvw)
  have hcard₁ : F₁.card = F.card :=
    Finset.card_image_of_injective F (fun _ _ hvw => congrArg Prod.fst hvw)
  have hG₁ := hgcd x hx r H K hr hrx hHKx J F₁ hJ (by
    intro t ht
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨(hF v hv).1, by norm_num, by simpa using (hF v hv).2.1⟩)
  simp_rw [hsum₁] at hG₁
  simp only [Nat.cast_one, mul_one, hcard₁] at hG₁
  let G : ℝ := ∑ v ∈ F, ∑ w ∈ F, ∑ h ∈ J, ∑ k ∈ J,
    (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ)
  have hG : G ≤ x ^ η * (J.card : ℝ) * (F.card : ℝ) *
      ((H : ℝ) * (K : ℝ) + (r : ℝ)) := by
    have heq : G = ∑ h ∈ J, ∑ w ∈ F, ∑ k ∈ J, ∑ v ∈ F,
        (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ) := by
      calc
        G = ∑ w ∈ F, ∑ v ∈ F, ∑ h ∈ J, ∑ k ∈ J,
            (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ) := Finset.sum_comm
        _ = ∑ w ∈ F, ∑ h ∈ J, ∑ k ∈ J, ∑ v ∈ F,
            (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ) := by
          apply Finset.sum_congr rfl
          intro w _
          exact Finset.sum_comm_cycle.symm
        _ = _ := Finset.sum_comm
    rw [heq]
    exact hG₁
  let c' : (ℕ × ℕ) → ℤ → ℂ := fun q h => c q.2 h
  have hc' (q : ℕ × ℕ) (hq : q ∈ Fq) (h : ℤ) (hh : h ∈ J) : ‖c' q h‖ ≤ L := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    simpa only [c', f] using hc v hv h hh
  have hraw := (hphase r q₀ a b₁ b₂ N₀ Fq J hFq ha hb₁ ℓ N t₀ W L
    hN hW hL hNP ψ hψ hψs hψ0 hψb β hβs hβ hψmajor c' hc').2 Y hYq
  simp_rw [hsum] at hraw
  simp only [f, c'] at hraw
  change _ ≤ C * W ^ 4 * (Int.gcd (q₀ : ℤ) ℓ : ℝ) ^ 2 *
    (1 + (N₀ : ℝ) / (q₀ : ℝ)) * L ^ 2 *
      ∑ v ∈ F, ∑ w ∈ F, ∑ h ∈ J, ∑ k ∈ J,
        (P v w : ℝ) ^ (η / κ) *
          (Real.sqrt (N / (q₀ : ℝ)) * ((P v w : ℝ) * (Y : ℝ)) ^ (1 / 6 : ℝ) +
            (N / (q₀ : ℝ)) * ((Int.gcd (r : ℤ)
              (h * (q₁ : ℤ) * (w : ℤ) -
                k * (q₁ : ℤ) * (v : ℤ)) : ℝ) / (r : ℝ))) at hraw
  simp_rw [hdet] at hraw
  let B : ℝ := Real.sqrt (N / (q₀ : ℝ)) * (P₀ * (Y : ℝ)) ^ (1 / 6 : ℝ)
  let A : ℝ := N / (q₀ : ℝ) / (r : ℝ)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hmain : (∑ v ∈ F, ‖∑ n ∈ βℤ.support,
      βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
        (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
        ∑ h ∈ J, c v h * sourceTheta r q₀ 1 q₁ v a b₁ b₂ ℓ n h‖) ^ 2 ≤
      C * W ^ 4 * (Int.gcd (q₀ : ℤ) ℓ : ℝ) ^ 2 *
      (1 + (N₀ : ℝ) / (q₀ : ℝ)) * L ^ 2 *
      ∑ v ∈ F, ∑ w ∈ F, ∑ h ∈ J, ∑ k ∈ J,
        x ^ η * (B + A * (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ)) := by
    apply hraw.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro v hv
    apply Finset.sum_le_sum
    intro w hw
    apply Finset.sum_le_sum
    intro h _
    apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul (hPη v hv w hw) ?_ (by positivity) (Real.rpow_nonneg hxpos.le _)
    have hroot : Real.sqrt (N / (q₀ : ℝ)) *
        ((P v w : ℝ) * (Y : ℝ)) ^ (1 / 6 : ℝ) ≤ B := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      exact Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right (hP v hv w hw).2.2 (zero_le_one.trans Y.property))
        (by norm_num)
    have hmean : (N / (q₀ : ℝ)) *
        ((Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ) / (r : ℝ)) =
        A * (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ) := by
      dsimp only [A]
      ring
    rw [hmean]
    exact add_le_add hroot le_rfl
  have hsumAffine : (∑ v ∈ F, ∑ w ∈ F, ∑ h ∈ J, ∑ k ∈ J,
        x ^ η * (B + A * (Int.gcd (h * (w : ℤ) - k * (v : ℤ)) (r : ℤ) : ℝ))) =
      x ^ η * ((J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * B + A * G) := by
    simp only [G, mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  rw [hsumAffine] at hmain
  apply hmain.trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hG hA)

open Classical in
theorem sourceTheta_lower_typeIOne_uniform_power_saving
    («ω» δ σ c₀ ρ C T TN A₀ A₁ L : ℝ)
    (hω : 0 < «ω») (hδ : 0 < δ) (hσ : 0 ≤ σ) (hρ : 0 < ρ)
    (hmargin : 54 * «ω» + 15 * δ + 5 * σ + 10000 * ρ < 1)
    (hc₀ : 100 * ρ < c₀)
    (hC : 1 ≤ C) (hT : 1 ≤ T) (hTN : 1 ≤ TN)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hL : 0 ≤ L) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ M N R Q H γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q →
        x / C ≤ M * N → N = x ^ γ →
        x ^ (-δ - 6 * ρ) * N ≤ R →
        R ≤ x ^ (-4 * ρ) * N →
        R * Q ≤ x ^ (1 / 2 + 2 * «ω» + ρ) →
        1 / 2 - σ ≤ γ → γ ≤ 1 / 2 - 2 * «ω» - c₀ →
      ∀ r q₀ q₁ a b₁ b₂ : ℕ,
        R ≤ (r : ℝ) → (r : ℝ) ≤ 2 * R →
        (q₀ : ℝ) * (q₁ : ℝ) ≤ 2 * Q →
        H = x ^ ρ * R * Q ^ 2 / ((q₀ : ℝ) * M) → 1 ≤ H →
      ∀ (F : Finset ℕ) (J : Finset ℤ),
        (∀ v ∈ F, 0 < v ∧ (v : ℝ) ≤ 2 * Q / (q₀ : ℝ) ∧
          Squarefree (r * q₀ * q₁ * v)) →
        (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) →
        Nat.Coprime a r → Nat.Coprime b₁ q₀ →
      ∀ (ℓ : ℤ) (t₀ : ℝ) (Y : Set.Ici (1 : ℝ)), (Y : ℝ) ≤ x ^ δ →
        (∀ v ∈ F,
          Nonempty (DenseDivisibilityWitness
            Y 1 (r * q₀ * q₁)) ∧
          Nonempty (DenseDivisibilityWitness
            Y 1 (r * q₀ * v))) →
      ∀ (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ →
        Function.support ψ ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, 0 ≤ ψ t) →
        (∀ t : ℝ, |ψ t| ≤ A₀ ∧ |deriv ψ t| ≤ A₁) →
      ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 ⌊TN * N⌋₊ →
        (∀ n ∈ β.support, ‖β n‖ ≤ x ^ (ρ / 100)) →
        (∀ n ∈ β.support, 1 ≤ ψ (((n : ℝ) - t₀) / N)) →
      ∀ (c : ℕ → ℤ → ℂ), (∀ v ∈ F, ∀ h ∈ J, ‖c v h‖ ≤ L) →
      let βℤ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      (∑ v ∈ F, ‖∑ n ∈ βℤ.support,
        βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
          (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          ∑ h ∈ J, c v h * sourceTheta r q₀ 1 q₁ v a b₁ b₂ ℓ n h‖) ≤
        K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * Q / (q₀ : ℝ) * x ^ (-ρ / 2) := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hTNpos : 0 < TN := zero_lt_one.trans_le hTN
  have hc₀pos : 0 < c₀ := by linarith only [hc₀, hρ]
  obtain ⟨C₀, X₀, hC₀, hX₀, hraw⟩ := sourceTheta_fixed_first_fiber_dense_cauchy_bound
    T A₀ A₁ 10 (ρ / 100) hT hA₀ hA₁ (by norm_num) (by positivity)
  obtain ⟨Xρ, hXρ⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hρ).eventually_ge_atTop (max C 2))
  let K := Real.sqrt (250 * C₀ * (1 + TN) * L ^ 2 + 1)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, max 16 (max X₀ Xρ), hK,
    le_trans (by norm_num : (1 : ℝ) ≤ 16) (le_max_left _ _), ?_⟩
  intro x hx M N R Q H γ hM hN hR hQ hMN hNγ hNR hRN hRQ hγlo hγcut
    r q₀ q₁ a b₁ b₂ hRr hrR hq₁Q hH hHone F J hF hJ ha hb₁
    ℓ t₀ Y hYx hY ψ hψ hψs hψ0 hψb β hβs hβ hψmajor c hc βℤ
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
  have hxgt : 1 < x := by linarith only [hx16]
  have hxone : 1 ≤ x := hxgt.le
  have hxpos : 0 < x := zero_lt_one.trans hxgt
  have hx₀ : X₀ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxρ : Xρ ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hCpower : C ≤ x ^ ρ := (le_max_left _ _).trans (hXρ x hxρ)
  have htwopower : 2 ≤ x ^ ρ := (le_max_right _ _).trans (hXρ x hxρ)
  have hMNcost : x ^ (1 - ρ) ≤ M * N := by
    calc
      x ^ (1 - ρ) = x / x ^ ρ := by rw [Real.rpow_sub hxpos, Real.rpow_one]
      _ ≤ x / C := div_le_div_of_nonneg_left hxpos.le hCpos hCpower
      _ ≤ M * N := hMN
  by_cases hFempty : F = ∅
  · simp only [hFempty, Finset.sum_empty]
    positivity
  obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
  have hsf := (hF v₀ hv₀).2.2
  have hq₀ : 0 < q₀ := Nat.pos_of_ne_zero hsf.of_mul_left.of_mul_left.of_mul_right.ne_zero
  have hq₁ : 0 < q₁ := Nat.pos_of_ne_zero hsf.of_mul_left.of_mul_right.ne_zero
  have hqpos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hqone : 1 ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hrpos : 0 < (r : ℝ) := hR.trans_le hRr
  have hrnat : 0 < r := by exact_mod_cast hrpos
  have hHpos : 0 < H := zero_lt_one.trans_le hHone
  have hγhi : γ ≤ 1 / 2 := by linarith only [hγcut, hω, hc₀pos]
  let HN : ℕ := ⌊2 * H⌋₊
  let KN : ℕ := ⌊2 * Q / (q₀ : ℝ)⌋₊
  let P₀ : ℝ := (r : ℝ) * (q₀ : ℝ) * (q₁ : ℝ) * (KN : ℝ) ^ 2
  obtain ⟨hqN, hNr, hrx, hHKx, hPx, hPupper, hHK⟩ :=
    sourceLowerTypeIOne_geometry «ω» δ σ ρ x M N R Q H γ r q₀ q₁
      hω hδ hσ hρ hmargin hx16 htwopower hM hN hR hQ hq₀ hq₁
      hMNcost hNγ hNR hRN hRQ hγlo hγhi hRr hrR hH hHone hq₁Q
  have hHN : (HN : ℝ) ≤ 2 * H := Nat.floor_le (by positivity)
  have hKN : (KN : ℝ) ≤ 2 * Q / (q₀ : ℝ) := Nat.floor_le (by positivity)
  have hFnat (v : ℕ) (hv : v ∈ F) : 0 < v ∧ v ≤ KN ∧ Squarefree (r * q₀ * q₁ * v) :=
    ⟨(hF v hv).1, (Nat.le_floor_iff (by positivity)).mpr (hF v hv).2.1, (hF v hv).2.2⟩
  have hKNpos : 0 < KN := (hFnat v₀ hv₀).1.trans_le (hFnat v₀ hv₀).2.1
  have hPpos : 0 < P₀ := by dsimp only [P₀]; positivity
  have hJnat (h : ℤ) (hh : h ∈ J) : h ≠ 0 ∧ -(HN : ℤ) ≤ h ∧ h ≤ (HN : ℤ) := by
    have hreal : (h.natAbs : ℝ) ≤ 2 * H := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact (hJ h hh).2
    have habs : h.natAbs ≤ HN := (Nat.le_floor_iff (by positivity)).mpr hreal
    exact ⟨(hJ h hh).1, by omega, by omega⟩
  have hFcard : (F.card : ℝ) ≤ 2 * Q / (q₀ : ℝ) := by
    have hsub : F ⊆ Finset.Icc 1 KN := fun v hv =>
      Finset.mem_Icc.mpr ⟨(hFnat v hv).1, (hFnat v hv).2.1⟩
    have hh : F.card ≤ KN := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hh).trans hKN
  have hJcard : (J.card : ℝ) ≤ 5 * H := by
    have hsub : J ⊆ Finset.Icc (-(HN : ℤ)) (HN : ℤ) :=
      fun h hh => Finset.mem_Icc.mpr (hJnat h hh).2
    have hcard := Int.card_Icc_of_le (a := -(HN : ℤ)) (b := (HN : ℤ)) (by omega)
    have hcardR : ((Finset.Icc (-(HN : ℤ)) (HN : ℤ)).card : ℝ) =
        (HN : ℝ) + 1 - (-(HN : ℝ)) := by exact_mod_cast hcard
    have hh : (J.card : ℝ) ≤ ((Finset.Icc (-(HN : ℤ)) (HN : ℤ)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith only [hh, hcardR, hHN, hHone]
  let D : ℝ := x ^ (ρ / 100)
  have hDpos : 0 < D := Real.rpow_pos_of_pos hxpos _
  have hDone : 1 ≤ D := Real.one_le_rpow hxone (by positivity)
  let A : ℝ := Real.sqrt (N / (q₀ : ℝ)) * (P₀ * (Y : ℝ)) ^ (1 / 6 : ℝ)
  let B : ℝ := N / (q₀ : ℝ) / (r : ℝ)
  have hYpos : 0 < (Y : ℝ) := zero_lt_one.trans_le Y.property
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  let S : ℝ := (J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A +
    B * (D * (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ)))
  have hS0 : 0 ≤ S :=
    add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hA0)
      (mul_nonneg hB0 (mul_nonneg
        (mul_nonneg (mul_nonneg hDpos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))))
  let U : ℝ := ∑ v ∈ F, ‖∑ n ∈ βℤ.support,
    βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
      (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
      ∑ h ∈ J, c v h * sourceTheta r q₀ 1 q₁ v a b₁ b₂ ℓ n h‖
  let g : ℝ := (Int.gcd (q₀ : ℤ) ℓ : ℝ)
  let Z : ℝ := g * N * Q / (q₀ : ℝ)
  have hU : 0 ≤ U := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hg : 0 ≤ g := Nat.cast_nonneg _
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hbound := hraw x hx₀ r q₀ q₁ a b₁ b₂ ⌊TN * N⌋₊ HN KN
    hrnat hq₀ hq₁ hrx hHKx hPx F J hFnat hJnat ha hb₁
    ℓ N t₀ D L hqN hNr hDpos.le hL Y hY ψ hψ hψs hψ0 hψb β hβs hβ hψmajor c hc
  clear hraw
  change U ^ 2 ≤ C₀ * D ^ 4 * g ^ 2 *
    (1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ)) * L ^ 2 * D * S at hbound
  have hmass : 1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ) ≤ (1 + TN) * N / (q₀ : ℝ) := by
    have hf := Nat.floor_le (show 0 ≤ TN * N by positivity)
    calc
      _ ≤ N / (q₀ : ℝ) + (TN * N) / (q₀ : ℝ) :=
        add_le_add ((one_le_div hqpos).mpr hqN) (div_le_div_of_nonneg_right hf hqpos.le)
      _ = _ := by ring
  let E : ℝ := (5 * H) ^ 2 * (2 * Q / (q₀ : ℝ)) ^ 2 * A +
    B * (5 * H) * (2 * Q / (q₀ : ℝ)) * (4 * H * Q / (q₀ : ℝ) + (r : ℝ))
  have hbracket : S ≤ D * E := by
    have hparts : (J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A ≤
        (5 * H) ^ 2 * (2 * Q / (q₀ : ℝ)) ^ 2 * A :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hJcard 2)
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hFcard 2) (sq_nonneg _) (sq_nonneg _)) hA0
    have hmean : (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ)) ≤
        (5 * H) * (2 * Q / (q₀ : ℝ)) * (4 * H * Q / (q₀ : ℝ) + (r : ℝ)) := by gcongr
    have hfirst := hparts.trans (le_mul_of_one_le_left (by positivity) hDone)
    have hsecond := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hmean hDpos.le) hB0
    dsimp only [S, E]
    nlinarith only [hfirst, hsecond]
  have hNloCost : x ^ (1 / 2 - σ) ≤ N := by
    rw [hNγ]
    exact Real.rpow_le_rpow_of_exponent_le hxone hγlo
  have hNhiCost : N ≤ x ^ (1 / 2 : ℝ) := by
    rw [hNγ]
    exact Real.rpow_le_rpow_of_exponent_le hxone hγhi
  have hNcutCost : N ≤ x ^ (1 / 2 - 2 * «ω» - c₀) := by
    rw [hNγ]
    exact Real.rpow_le_rpow_of_exponent_le hxone hγcut
  have hHcost : H ≤ x ^ ρ * R * Q ^ 2 / M := by
    rw [hH]
    exact div_le_div_of_nonneg_left (by positivity) hM
      (le_mul_of_one_le_left hM.le hqone)
  obtain ⟨hleadCost, _, hsecondaryCost, _, hcollisionCost, _⟩ :=
    lower_order_normalized_cost_bounds x M N R Q H «ω» δ σ c₀ ρ
      hxgt hM hN hR hQ hHpos.le hρ.le hMNcost hNloCost hNhiCost hNR hRN hRQ hHcost
  have hlead : H ^ 2 * Real.sqrt Q * R ^ (1 / 6 : ℝ) *
      x ^ (δ / 6) / Real.sqrt N ≤ x ^ (-2 * ρ) :=
    hleadCost.trans (Real.rpow_le_rpow_of_exponent_le hxone
      (by linarith only [hmargin, hρ]))
  have hsecondary : H ^ 2 / R ≤ x ^ (-2 * ρ) :=
    hsecondaryCost.trans (Real.rpow_le_rpow_of_exponent_le hxone
      (by linarith only [hmargin, hω, hδ, hσ, hρ]))
  have hcollision : H / Q ≤ x ^ (-2 * ρ) :=
    (hcollisionCost hNcutCost).trans (Real.rpow_le_rpow_of_exponent_le hxone
      (by linarith only [hc₀, hρ]))
  have hnormalized : (N / (q₀ : ℝ)) * E ≤
      250 * (N * Q / (q₀ : ℝ)) ^ 2 * x ^ (-2 * ρ) :=
    sourceLowerTypeIOne_normalized_envelope δ x H N R Q (r : ℝ) (q₀ : ℝ) P₀ (Y : ℝ)
      (x ^ (-2 * ρ)) hxone hHpos hN hR hQ hRr hqone hPpos hYpos hYx hPupper
      hlead hsecondary hcollision
  have hfinalsq : U ^ 2 ≤
      (250 * C₀ * (1 + TN) * L ^ 2) * Z ^ 2 * D ^ 6 * x ^ (-2 * ρ) := by
    apply hbound.trans
    calc
      _ ≤ C₀ * D ^ 4 * g ^ 2 * ((1 + TN) * N / (q₀ : ℝ)) * L ^ 2 * D * (D * E) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmass (by positivity)) (sq_nonneg L)) hDpos.le)
          hbracket hS0 (by positivity)
      _ = (C₀ * (1 + TN) * L ^ 2 * g ^ 2 * D ^ 6) * ((N / (q₀ : ℝ)) * E) := by ring
      _ ≤ (C₀ * (1 + TN) * L ^ 2 * g ^ 2 * D ^ 6) *
          (250 * (N * Q / (q₀ : ℝ)) ^ 2 * x ^ (-2 * ρ)) :=
        mul_le_mul_of_nonneg_left hnormalized (by positivity)
      _ = _ := by dsimp only [Z]; ring
  have hpower : D ^ 6 * x ^ (-2 * ρ) ≤ x ^ (-ρ) := by
    calc
      D ^ 6 * x ^ (-2 * ρ) = x ^ (6 * (ρ / 100) - 2 * ρ) := by
        dsimp only [D]
        rw [← Real.rpow_mul_natCast hxpos.le, ← Real.rpow_add hxpos]
        congr 1
        ring
      _ ≤ x ^ (-ρ) := Real.rpow_le_rpow_of_exponent_le hxone (by linarith only [hρ])
  have hKsq : K ^ 2 = 250 * C₀ * (1 + TN) * L ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hsq : U ^ 2 ≤ (K * Z * x ^ (-ρ / 2)) ^ 2 := by
    calc
      U ^ 2 ≤ (250 * C₀ * (1 + TN) * L ^ 2) * Z ^ 2 *
          (D ^ 6 * x ^ (-2 * ρ)) := by simpa only [mul_assoc] using hfinalsq
      _ ≤ K ^ 2 * Z ^ 2 * x ^ (-ρ) := by
        gcongr
        rw [hKsq]
        linarith
      _ = _ := by
        rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hxpos.le]
        congr 1
        ring_nf
  have hfinal : U ≤ K * Z * x ^ (-ρ / 2) := (sq_le_sq₀ hU (by positivity)).mp hsq
  change U ≤ _
  convert hfinal using 1
  dsimp only [Z, g]
  ring

open Classical in
theorem sourceLowerOne_uniform_band
    («ω» δ σ c₀ ρ C cM TM TN T A₀ A₁ LM : ℝ)
    (hω : 0 < «ω») (hδ : 0 < δ) (hσ : 0 ≤ σ) (hρ : 0 < ρ)
    (hmargin : 54 * «ω» + 15 * δ + 5 * σ + 10000 * ρ < 1)
    (hc₀ : 100 * ρ < c₀)
    (hC : 1 ≤ C) (hcM : 0 < cM) (hMT : cM ≤ TM)
    (hTN : 1 ≤ TN) (hT : 1 ≤ T) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hLM : 0 ≤ LM) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ M N R Q H γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q →
        x / C ≤ M * N → N = x ^ γ →
        x ^ (-δ - 6 * ρ) * N ≤ R →
        R ≤ x ^ (-4 * ρ) * N →
        R * Q ≤ x ^ (1 / 2 + 2 * «ω» + ρ) →
        1 / 2 - σ ≤ γ → γ ≤ 1 / 2 - 2 * «ω» - c₀ →
      ∀ q₀ a b₁ b₂ : ℕ,
        H = x ^ ρ * R * Q ^ 2 / ((q₀ : ℝ) * M) → 1 ≤ H →
      ∀ (𝒜 : Finset (ℕ × ℕ × ℕ × ℕ)) (J : Finset ℤ),
        (∀ t ∈ 𝒜,
          t.2.1 = 1 ∧ 0 < t.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
          Squarefree (t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2) ∧
          R ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * R ∧
          Q ≤ (q₀ * t.2.2.1 : ℕ) ∧ (q₀ * t.2.2.1 : ℕ) ≤ 2 * Q ∧
          Q ≤ (q₀ * t.2.2.2 : ℕ) ∧ (q₀ * t.2.2.2 : ℕ) ≤ 2 * Q) →
        (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) →
        (∀ t ∈ 𝒜, Nat.Coprime a t.1) → Nat.Coprime b₁ q₀ →
      ∀ (ν : ℕ × ℕ → ℂ),
        (∀ t ∈ 𝒜,
          ‖ν (q₀ * t.2.1 * t.2.2.1, t.1)‖ ≤ 1 ∧
          ‖ν (q₀ * t.2.2.2, t.1)‖ ≤ 1) →
      ∀ (ℓ : ℤ) (t₀ : ℝ) (Y : Set.Ici (1 : ℝ)), (Y : ℝ) ≤ x ^ δ →
        (∀ t ∈ 𝒜,
          Nonempty (DenseDivisibilityWitness
            Y 1 (t.1 * q₀ * t.2.2.1)) ∧
          Nonempty (DenseDivisibilityWitness
            Y 1 (t.1 * q₀ * t.2.2.2))) →
      ∀ (ψM ψN : ℝ → ℝ),
        Function.support ψM ⊆ Set.Icc cM TM → (∀ t : ℝ, |ψM t| ≤ LM) →
        ContDiff ℝ 1 ψN → Function.support ψN ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, 0 ≤ ψN t) →
        (∀ t : ℝ, |ψN t| ≤ A₀ ∧ |deriv ψN t| ≤ A₁) →
      ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 ⌊TN * N⌋₊ →
        (∀ n ∈ β.support, ‖β n‖ ≤ x ^ (ρ / 100)) →
        (∀ n ∈ β.support, 1 ≤ ψN (((n : ℝ) - t₀) / N)) →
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
        K * M * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) * x ^ (-ρ / 2) := by
  have hTM : 0 < TM := hcM.trans_le hMT
  have hPhiBound : 0 ≤ TM * LM := mul_nonneg hTM.le hLM
  obtain ⟨K, X, hK, hX, hnear⟩ := sourceTheta_lower_typeIOne_uniform_power_saving
    «ω» δ σ c₀ ρ C T TN A₀ A₁ (TM * LM) hω hδ hσ hρ hmargin hc₀
      hC hT hTN hA₀ hA₁ hPhiBound
  refine ⟨4 * K, X, mul_pos (by norm_num) hK, hX, ?_⟩
  intro x hx M N R Q H γ hM hN hR hQ hMN hNγ hNR hRN hRQ hγlo hγhi
    q₀ a b₁ b₂ hH hHone 𝒜 J h𝒜 hJ ha hb₁ ν hν ℓ t₀ Y hYx hY ψM ψN hψMs hψMb
    hψN hψNs hψN0 hψNb β hβs hβ hψmajor βℤ P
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
  let key : (ℕ × ℕ × ℕ × ℕ) → ℕ × ℕ := fun t => (t.1, t.2.2.1)
  let Bs : Finset (ℕ × ℕ) := 𝒜.image key
  let F : (ℕ × ℕ) → Finset ℕ := fun b =>
    (𝒜.filter (fun t => key t = b)).image (fun t => t.2.2.2)
  let w : (ℕ × ℕ) → ℕ → ℝ := fun b v =>
    ‖∑ n ∈ βℤ.support, βℤ n * star (βℤ (n + ℓ * (b.1 : ℤ))) *
      (sourceCompatibility b.1 q₀ b₁ b₂ ℓ n : ℂ) *
        ∑ h ∈ J, sourcePhi ψM M (b.1 * q₀ * b.2 * v) h *
          sourceTheta b.1 q₀ 1 b.2 v a b₁ b₂ ℓ n h‖
  have hw (b : ℕ × ℕ) (v : ℕ) : 0 ≤ w b v := norm_nonneg _
  have hF (b : ℕ × ℕ) (v : ℕ) (hv : v ∈ F b) :
      0 < v ∧ (v : ℝ) ≤ 2 * Q / (q₀ : ℝ) ∧ Squarefree (b.1 * q₀ * b.2 * v) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨htA, htb⟩ := Finset.mem_filter.mp ht
    have htr : t.1 = b.1 := congrArg Prod.fst htb
    have htq : t.2.2.1 = b.2 := congrArg Prod.snd htb
    obtain ⟨hu, _, _, hv, hsf, _, _, _, _, _, hq₂hi⟩ := h𝒜 t htA
    refine ⟨hv, ?_, ?_⟩
    · apply (le_div_iff₀ hqpos).mpr
      simpa only [Nat.cast_mul, mul_comm] using hq₂hi
    · simpa only [hu, Nat.mul_one, htr, htq] using hsf
  have hYF (b : ℕ × ℕ) (v : ℕ) (hv : v ∈ F b) :
      Nonempty (DenseDivisibilityWitness Y 1 (b.1 * q₀ * b.2)) ∧
      Nonempty (DenseDivisibilityWitness Y 1 (b.1 * q₀ * v)) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨htA, htb⟩ := Finset.mem_filter.mp ht
    have htr : t.1 = b.1 := congrArg Prod.fst htb
    have htq : t.2.2.1 = b.2 := congrArg Prod.snd htb
    simpa only [htr, htq] using hY t htA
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
  have hlocal (b : ℕ × ℕ) (hb : b ∈ Bs) :
      (∑ v ∈ F b, w b v) ≤
        K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * Q / (q₀ : ℝ) * x ^ (-ρ / 2) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨_, _, _, _, _, hRr, hrR, _, hq₁hi, _, _⟩ := h𝒜 t ht
    exact hnear x hx M N R Q H γ hM hN hR hQ hMN hNγ hNR hRN hRQ hγlo hγhi
      t.1 q₀ t.2.2.1 a b₁ b₂ hRr hrR (by simpa only [Nat.cast_mul] using hq₁hi)
      hH hHone (F (key t)) J (hF (key t)) hJ (ha t ht) hb₁
      ℓ t₀ Y hYx (hYF (key t)) ψN hψN hψNs hψN0 hψNb β hβs hβ hψmajor
      (fun v h => sourcePhi ψM M (t.1 * q₀ * t.2.2.1 * v) h)
      (fun _ _ h _ => hPhi _ h)
  have hsumr (b : ℕ × ℕ) :
      (∑ t ∈ 𝒜.filter (fun t => key t = b), w (key t) t.2.2.2) =
        ∑ v ∈ F b, w b v := by
    have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2)
        (𝒜.filter (fun t => key t = b) : Set _) := by
      intro t ht s hs heq
      obtain ⟨htA, htb⟩ := Finset.mem_filter.mp ht
      obtain ⟨hsA, hsb⟩ := Finset.mem_filter.mp hs
      have hkeys : key t = key s := htb.trans hsb.symm
      have htr : t.1 = s.1 := congrArg (fun b : ℕ × ℕ => b.1) hkeys
      have htq : t.2.2.1 = s.2.2.1 := congrArg (fun b : ℕ × ℕ => b.2) hkeys
      exact Prod.ext htr
        (Prod.ext ((h𝒜 t htA).1.trans (h𝒜 s hsA).1.symm)
          (Prod.ext htq heq))
    calc
      _ = ∑ t ∈ 𝒜.filter (fun t => key t = b), w b t.2.2.2 := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [(Finset.mem_filter.mp ht).2]
      _ = _ := (Finset.sum_image hinj).symm
  have hBcard : (Bs.card : ℝ) ≤ 4 * R * Q / (q₀ : ℝ) := by
    have hsub : Bs ⊆ (Finset.Icc 1 ⌊2 * R⌋₊) ×ˢ
        (Finset.Icc 1 ⌊2 * Q / (q₀ : ℝ)⌋₊) := by
      intro b hb
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨_, hr, hq₁, _, _, _, hrR, _, hq₁hi, _, _⟩ := h𝒜 t ht
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · exact Finset.mem_Icc.mpr ⟨hr, (Nat.le_floor_iff (by positivity)).mpr hrR⟩
      · refine Finset.mem_Icc.mpr ⟨hq₁, (Nat.le_floor_iff (by positivity)).mpr ?_⟩
        apply (le_div_iff₀ hqpos).mpr
        simpa only [Nat.cast_mul, mul_comm] using hq₁hi
    have hh : Bs.card ≤ ⌊2 * R⌋₊ * ⌊2 * Q / (q₀ : ℝ)⌋₊ := by
      simpa only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel] using
        Finset.card_le_card hsub
    calc
      _ ≤ (⌊2 * R⌋₊ : ℝ) * (⌊2 * Q / (q₀ : ℝ)⌋₊ : ℝ) := by exact_mod_cast hh
      _ ≤ (2 * R) * (2 * Q / (q₀ : ℝ)) :=
        mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
          (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hfamily : (∑ t ∈ 𝒜, w (key t) t.2.2.2) ≤
      (4 * R * Q / (q₀ : ℝ)) *
        (K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * Q / (q₀ : ℝ) * x ^ (-ρ / 2)) := by
    calc
      _ = ∑ b ∈ Bs, ∑ t ∈ 𝒜.filter (fun t => key t = b), w (key t) t.2.2.2 :=
        (Finset.sum_fiberwise_of_maps_to (s := 𝒜) (t := Bs) (g := key)
          (fun t ht => Finset.mem_image_of_mem key ht) _).symm
      _ = ∑ b ∈ Bs, ∑ v ∈ F b, w b v := Finset.sum_congr rfl (fun b _ => hsumr b)
      _ ≤ ∑ _b ∈ Bs, K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * Q / (q₀ : ℝ) * x ^ (-ρ / 2) :=
        Finset.sum_le_sum hlocal
      _ = (Bs.card : ℝ) *
          (K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * Q / (q₀ : ℝ) * x ^ (-ρ / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hBcard (by positivity)
  calc
    _ ≤ ∑ t ∈ 𝒜, (M * (q₀ : ℝ) / (R * Q ^ 2)) * w (key t) t.2.2.2 :=
      Finset.sum_le_sum hrow
    _ = (M * (q₀ : ℝ) / (R * Q ^ 2)) * ∑ t ∈ 𝒜, w (key t) t.2.2.2 :=
      (Finset.mul_sum ..).symm
    _ ≤ (M * (q₀ : ℝ) / (R * Q ^ 2)) *
        ((4 * R * Q / (q₀ : ℝ)) *
          (K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * Q / (q₀ : ℝ) * x ^ (-ρ / 2))) :=
      mul_le_mul_of_nonneg_left hfamily (by positivity)
    _ = _ := by field_simp [hR.ne', hQ.ne', hqpos.ne']

open Classical in
theorem sourceTheta_lower_typeII_uniform_power_saving
    («ω» δ c₀ ρ C T TN A₀ A₁ L : ℝ)
    (hω : 0 < «ω») (hδ : 0 < δ) (hc₀ : 0 < c₀) (hρ : 0 < ρ)
    (hmargin : 68 * «ω» + 14 * δ + 100 * c₀ + 10000 * ρ < 1)
    (hC : 1 ≤ C) (hT : 1 ≤ T) (hTN : 1 ≤ TN)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hL : 0 ≤ L) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ M N R Q H γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q →
        x / C ≤ M * N → N = x ^ γ →
        x ^ (-δ - 6 * ρ) * N ≤ R →
        R ≤ x ^ (-4 * ρ) * N →
        R * Q ≤ x ^ (1 / 2 + 2 * «ω» + ρ) →
        1 / 2 - 2 * «ω» - c₀ ≤ γ → γ ≤ 1 / 2 →
      ∀ r q₀ a b₁ b₂ : ℕ,
        R ≤ (r : ℝ) → (r : ℝ) ≤ 2 * R →
        H = x ^ ρ * R * Q ^ 2 / ((q₀ : ℝ) * M) → 1 ≤ H →
      ∀ (F : Finset (ℕ × ℕ)) (J : Finset ℤ),
        (∀ q ∈ F,
          Squarefree (r * q₀ * q.1 * q.2) ∧
          Q ≤ (q₀ * q.1 : ℕ) ∧ (q₀ * q.1 : ℕ) ≤ 2 * Q ∧
          Q ≤ (q₀ * q.2 : ℕ) ∧ (q₀ * q.2 : ℕ) ≤ 2 * Q) →
        (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) →
        Nat.Coprime a r → Nat.Coprime b₁ q₀ →
      ∀ (ℓ : ℤ) (t₀ : ℝ) (ψ : ℝ → ℝ),
        ContDiff ℝ 1 ψ → Function.support ψ ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, 0 ≤ ψ t) →
        (∀ t : ℝ, |ψ t| ≤ A₀ ∧ |deriv ψ t| ≤ A₁) →
      ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 ⌊TN * N⌋₊ →
        (∀ n ∈ β.support, ‖β n‖ ≤ x ^ (ρ / 100)) →
        (∀ n ∈ β.support, 1 ≤ ψ (((n : ℝ) - t₀) / N)) →
      ∀ (c : (ℕ × ℕ) → ℤ → ℂ),
        (∀ q ∈ F, ∀ h ∈ J, ‖c q h‖ ≤ L) →
      let βℤ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      (∑ q ∈ F, ‖∑ n ∈ βℤ.support,
        βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
          (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          ∑ h ∈ J, c q h * sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h‖) ≤
        K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) ^ 2 *
          x ^ (-ρ / 2) := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hTNpos : 0 < TN := zero_lt_one.trans_le hTN
  have hρsmall : ρ ≤ 1 / 100 := by
    linarith
  have hδsmall : (δ + 2 * ρ) + 4 * ρ ≤ 1 / 12 := by
    linarith
  have hRQexponent : 1 / 2 + 2 * «ω» + ρ ≤ 7 / 12 := by
    linarith
  obtain ⟨C₀, hC₀, hphase⟩ := sourceTheta_pair_finite_cauchy_bounds
    T A₀ A₁ 3 (ρ / 1000) hT hA₀ hA₁ (by positivity)
  obtain ⟨Xg, hXg, hgcd⟩ := sourceSignedProduct_pair_gcd_sum_uniform
    10 (ρ / 100) (by norm_num) (by positivity)
  obtain ⟨Xc, hXc⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually_ge_atTop (100 * C))
  obtain ⟨Xρ, hXρ⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hρ).eventually_ge_atTop C)
  let K := Real.sqrt (2600 * C₀ * (1 + TN) * L ^ 2 + 1)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, max 2 (max Xg (max Xc Xρ)), hK,
    le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_max_left _ _), ?_⟩
  intro x hx M N R Q H γ hM hN hR hQ hMN hNγ hNR hRN hRQ hγlo hγhi
    r q₀ a b₁ b₂ hRr hrR hH hHone F J hF hJ ha hb₁ ℓ t₀ ψ hψ hψs hψ0 hψb
    β hβs hβ hψmajor c hc βℤ
  have hxtwo : 2 ≤ x := (le_max_left _ _).trans hx
  have hxone : 1 ≤ x := by linarith
  have hxgt : 1 < x := by linarith
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hxg : Xg ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxc : Xc ≤ x := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hxρ : Xρ ≤ x := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hCpower : C ≤ x ^ ρ := hXρ x hxρ
  have hxlarge : 100 * C ≤ x ^ (1 / 100 : ℝ) := hXc x hxc
  by_cases hFempty : F = ∅
  · simp only [hFempty, Finset.sum_empty]
    positivity
  have hγlower : 5 / 12 ≤ γ := by linarith
  have hNRgeo : N ≤ C * x ^ ((δ + 2 * ρ) + 4 * ρ) * R := by
    calc
      N = x ^ (δ + 6 * ρ) * (x ^ (-δ - 6 * ρ) * N) := by
        rw [← mul_assoc, ← Real.rpow_add hxpos]
        simp only [show δ + 6 * ρ + (-δ - 6 * ρ) = 0 by ring, Real.rpow_zero, one_mul]
      _ ≤ x ^ (δ + 6 * ρ) * R := mul_le_mul_of_nonneg_left hNR (by positivity)
      _ ≤ C * x ^ (δ + 6 * ρ) * R := by
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left (by positivity) hC) hR.le
      _ = _ := by
        rw [show δ + 6 * ρ = (δ + 2 * ρ) + 4 * ρ by ring]
  have hRNgeo : R ≤ C * x ^ (-2 * ρ) * N := by
    calc
      R ≤ x ^ (-4 * ρ) * N := hRN
      _ ≤ x ^ (-2 * ρ) * N := by gcongr; linarith
      _ ≤ C * x ^ (-2 * ρ) * N :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hC) hN.le
  have hRQgeo : R * Q ≤ C * x ^ (1 / 2 + 2 * «ω» + ρ) :=
    hRQ.trans (le_mul_of_one_le_left (by positivity) hC)
  let P : (ℕ × ℕ) → (ℕ × ℕ) → ℕ := fun t s =>
    Nat.lcm (r * q₀ * t.1 * t.2) (r * q₀ * s.1 * s.2)
  let HN : ℕ := ⌊2 * H⌋₊
  let KN : ℕ := ⌊4 * Q ^ 2 / (q₀ : ℝ) ^ 2⌋₊
  obtain ⟨hq₀, hq₀N, hrx, hPbounds, hJcard, hFcard, hHK, hHKx, hJnat, hFnat⟩ :=
    sourceHighGamma_near_geometry «ω» (δ + 2 * ρ) ρ C x M N R Q H γ r q₀ F J
      hC hxone hxlarge hρ hρsmall hδsmall hRQexponent hM hN hR hQ
      hMN hNγ hNRgeo hRNgeo hRQgeo hγlower hγhi hRr hrR hH hHone
      (Finset.nonempty_iff_ne_empty.mpr hFempty) hF hJ
  have hq₀R : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hq₀one : 1 ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hrpos : 0 < (r : ℝ) := hR.trans_le hRr
  have hrnat : 0 < r := by exact_mod_cast hrpos
  have hHpos : 0 < H := zero_lt_one.trans_le hHone
  have hPscale (t : ℕ × ℕ) (ht : t ∈ F) (s : ℕ × ℕ) (hs : s ∈ F) :
      N ≤ (P t s : ℝ) ^ (3 : ℝ) ∧ (P t s : ℝ) ≤ x ^ (10 : ℝ) :=
    ⟨(hPbounds t ht s hs).1, (hPbounds t ht s hs).2.1⟩
  have hPsqrt (t : ℕ × ℕ) (ht : t ∈ F) (s : ℕ × ℕ) (hs : s ∈ F) :
      Real.sqrt ((P t s / q₀ : ℕ) : ℝ) ≤ 6 * Real.sqrt R * Q ^ 2 / (q₀ : ℝ) ^ 2 :=
    (hPbounds t ht s hs).2.2
  let D : ℝ := x ^ (ρ / 100)
  have hDpos : 0 < D := Real.rpow_pos_of_pos hxpos _
  have hDone : 1 ≤ D := Real.one_le_rpow hxone (by positivity)
  have hPρ (t : ℕ × ℕ) (ht : t ∈ F) (s : ℕ × ℕ) (hs : s ∈ F) :
      (P t s : ℝ) ^ (ρ / 1000) ≤ D := by
    calc
      _ ≤ (x ^ (10 : ℝ)) ^ (ρ / 1000) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (hPscale t ht s hs).2 (by positivity)
      _ = D := by rw [← Real.rpow_mul hxpos.le]; congr 1; ring
  let G : ℝ := ∑ t ∈ F, ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J,
    (Int.gcd (r : ℤ) (h * (s.1 : ℤ) * (s.2 : ℤ) -
      k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ)
  have hG : G ≤ D * (5 * H) * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) *
      (8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 + 2 * R) := by
    have hraw := hgcd x hxg r HN KN hrnat hrx hHKx J F hJnat hFnat
    have heq : G = ∑ h ∈ J, ∑ s ∈ F, ∑ k ∈ J, ∑ t ∈ F,
        (Int.gcd (h * (s.1 : ℤ) * (s.2 : ℤ) -
          k * (t.1 : ℤ) * (t.2 : ℤ)) (r : ℤ) : ℝ) := by
      calc
        G = ∑ s ∈ F, ∑ t ∈ F, ∑ h ∈ J, ∑ k ∈ J,
            (Int.gcd (r : ℤ) (h * (s.1 : ℤ) * (s.2 : ℤ) -
              k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ) := Finset.sum_comm
        _ = ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J, ∑ t ∈ F,
            (Int.gcd (r : ℤ) (h * (s.1 : ℤ) * (s.2 : ℤ) -
              k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ) := by
          apply Finset.sum_congr rfl
          intro s _
          exact Finset.sum_comm_cycle.symm
        _ = ∑ h ∈ J, ∑ s ∈ F, ∑ k ∈ J, ∑ t ∈ F,
            (Int.gcd (r : ℤ) (h * (s.1 : ℤ) * (s.2 : ℤ) -
              k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ) := Finset.sum_comm
        _ = _ := by simp only [Int.gcd_comm]
    rw [heq]
    apply hraw.trans
    change D * (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ)) ≤ _
    gcongr
  let B : ℝ := 6 * Real.sqrt R * Q ^ 2 / (q₀ : ℝ) ^ 2
  let A : ℝ := (N / (q₀ : ℝ) / (r : ℝ))
  let E : ℝ := ∑ t ∈ F, ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J,
    (P t s : ℝ) ^ (ρ / 1000) *
      (Real.sqrt ((P t s / q₀ : ℕ) : ℝ) +
        (N / (q₀ : ℝ)) *
          ((Int.gcd (r : ℤ) (h * (s.1 : ℤ) * (s.2 : ℤ) -
            k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ) / (r : ℝ)))
  have hEsum : E ≤ D *
      ((J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * B + A * G) := by
    calc
      E ≤ ∑ t ∈ F, ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J,
          D * (B + A * (Int.gcd (r : ℤ)
            (h * (s.1 : ℤ) * (s.2 : ℤ) -
              k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ)) := by
        apply Finset.sum_le_sum
        intro t ht
        apply Finset.sum_le_sum
        intro s hs
        apply Finset.sum_le_sum
        intro h _
        apply Finset.sum_le_sum
        intro k _
        apply mul_le_mul (hPρ t ht s hs) ?_ (by positivity) hDpos.le
        have hh := hPsqrt t ht s hs
        simpa only [A, B, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, add_comm] using
          add_le_add_right hh ((N / (q₀ : ℝ)) *
            ((Int.gcd (r : ℤ) (h * (s.1 : ℤ) * (s.2 : ℤ) -
              k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ) / (r : ℝ)))
      _ = _ := sourceHighGamma_four_sum_affine F J D B A
        (fun t s h k => (Int.gcd (r : ℤ)
          (h * (s.1 : ℤ) * (s.2 : ℤ) - k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ))
  have hEbound : E ≤ D ^ 2 *
      ((5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B +
        A * (5 * H) * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) *
          (8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 + 2 * R)) := by
    apply hEsum.trans
    have hB0 : 0 ≤ B := by dsimp only [B]; positivity
    have hA0 : 0 ≤ A := by dsimp only [A]; positivity
    have hcards : (J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * B ≤
        (5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hJcard 2)
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hFcard 2) (sq_nonneg _) (sq_nonneg _)) hB0
    calc
      D * ((J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * B + A * G) ≤
          D * ((5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B +
            A * (D * (5 * H) * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) *
              (8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 + 2 * R))) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hcards (mul_le_mul_of_nonneg_left hG hA0)) hDpos.le
      _ ≤ D * (D *
          ((5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B +
            A * (5 * H) * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) *
              (8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 + 2 * R))) := by
        have hh : (5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B ≤
            D * ((5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B) :=
          le_mul_of_one_le_left (by positivity) hDone
        nlinarith only [mul_le_mul_of_nonneg_left hh hDpos.le]
      _ = _ := by ring
  let U : ℝ := ∑ t ∈ F, ‖∑ n ∈ βℤ.support,
    βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
      (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
      ∑ h ∈ J, c t h * sourceTheta r q₀ 1 t.1 t.2 a b₁ b₂ ℓ n h‖
  let g : ℝ := (Int.gcd (q₀ : ℤ) ℓ : ℝ)
  let Z : ℝ := Q ^ 2 * N * g / (q₀ : ℝ) ^ 2
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hg : 0 ≤ g := Nat.cast_nonneg _
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hraw := (hphase r q₀ a b₁ b₂ ⌊TN * N⌋₊ F J
    (fun t ht => (hF t ht).1) ha hb₁ ℓ N t₀ D L hq₀N hDpos.le hL
    (fun t ht s hs => (hPscale t ht s hs).1) ψ hψ hψs hψ0 hψb
    β hβs hβ hψmajor c hc).1
  change U ^ 2 ≤ C₀ * D ^ 4 * g ^ 2 *
    (1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ)) * L ^ 2 * E at hraw
  have hmass : 1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ) ≤ (1 + TN) * N / (q₀ : ℝ) := by
    have hf := Nat.floor_le (show 0 ≤ TN * N by positivity)
    calc
      _ ≤ N / (q₀ : ℝ) + (TN * N) / (q₀ : ℝ) :=
        add_le_add ((one_le_div hq₀R).mpr hq₀N)
          (div_le_div_of_nonneg_right hf hq₀R.le)
      _ = _ := by ring
  have hMNcost : x ^ (1 - ρ) ≤ M * N := by
    calc
      x ^ (1 - ρ) = x / x ^ ρ := by rw [Real.rpow_sub hxpos, Real.rpow_one]
      _ ≤ x / C := div_le_div_of_nonneg_left hxpos.le hCpos hCpower
      _ ≤ M * N := hMN
  have hNloCost : x ^ (1 / 2 - (2 * «ω» + c₀)) ≤ N := by
    rw [hNγ]
    apply Real.rpow_le_rpow_of_exponent_le hxone
    linarith
  have hNhiCost : N ≤ x ^ (1 / 2 : ℝ) := by
    rw [hNγ]
    exact Real.rpow_le_rpow_of_exponent_le hxone hγhi
  have hHcost : H ≤ x ^ ρ * R * Q ^ 2 / M := by
    rw [hH]
    apply div_le_div_of_nonneg_left (by positivity) hM
    exact le_mul_of_one_le_left hM.le hq₀one
  obtain ⟨_, _, _, hcollision, _, hIIcost⟩ := lower_order_normalized_cost_bounds
    x M N R Q H «ω» δ (2 * «ω» + c₀) c₀ ρ hxgt hM hN hR hQ hHpos.le hρ.le
    hMNcost hNloCost hNhiCost hNR hRN hRQ hHcost
  obtain ⟨hleadCost, hsecondaryCost⟩ := hIIcost (by
    simpa only [sub_add_eq_sub_sub] using hNloCost)
  have hlead : H ^ 2 * Q ^ 2 * Real.sqrt R / N ≤ x ^ (-2 * ρ) :=
    hleadCost.trans (Real.rpow_le_rpow_of_exponent_le hxone (by linarith))
  have hsecondary : H ^ 2 / R ≤ x ^ (-2 * ρ) :=
    hsecondaryCost.trans (Real.rpow_le_rpow_of_exponent_le hxone (by linarith))
  have hnormalized := sourceHighGamma_normalized_completion_envelope
    H N R Q (r : ℝ) (q₀ : ℝ) (x ^ (-2 * ρ)) hHpos.le hN hR hQ hRr hq₀one
      hlead hsecondary hcollision
  have hE0 : 0 ≤ E := by dsimp only [E]; positivity
  have hUfinal : U ^ 2 ≤
      (2600 * C₀ * (1 + TN) * L ^ 2) * Z ^ 2 * D ^ 6 * x ^ (-2 * ρ) := by
    clear_value U E
    apply hraw.trans
    calc
      C₀ * D ^ 4 * g ^ 2 * (1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ)) * L ^ 2 * E ≤
          C₀ * D ^ 4 * g ^ 2 * ((1 + TN) * N / (q₀ : ℝ)) * L ^ 2 *
            (D ^ 2 * ((5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B +
              A * (5 * H) * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) *
                (8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 + 2 * R))) := by
        gcongr
      _ = (C₀ * (1 + TN) * L ^ 2 * g ^ 2 * D ^ 6) *
          ((N / (q₀ : ℝ)) *
            ((5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B +
              A * (5 * H) * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) *
                (8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 + 2 * R))) := by ring
      _ ≤ (C₀ * (1 + TN) * L ^ 2 * g ^ 2 * D ^ 6) *
          (2600 * (Q ^ 2 * N / (q₀ : ℝ) ^ 2) ^ 2 * (x ^ (-2 * ρ))) :=
        mul_le_mul_of_nonneg_left hnormalized (by positivity)
      _ = _ := by dsimp only [Z]; ring
  have hpower : D ^ 6 * x ^ (-2 * ρ) ≤ x ^ (-ρ) := by
    calc
      D ^ 6 * x ^ (-2 * ρ) = x ^ (6 * (ρ / 100) - 2 * ρ) := by
        dsimp only [D]
        rw [← Real.rpow_mul_natCast hxpos.le, ← Real.rpow_add hxpos]
        congr 1
        ring
      _ ≤ x ^ (-ρ) := Real.rpow_le_rpow_of_exponent_le hxone (by linarith only [hρ])
  have hKsq : K ^ 2 = 2600 * C₀ * (1 + TN) * L ^ 2 + 1 := by
    exact Real.sq_sqrt (by positivity)
  have hsq : U ^ 2 ≤ (K * Z * x ^ (-ρ / 2)) ^ 2 := by
    clear_value U
    calc
      U ^ 2 ≤ (2600 * C₀ * (1 + TN) * L ^ 2) * Z ^ 2 *
          (D ^ 6 * x ^ (-2 * ρ)) := by simpa only [mul_assoc] using hUfinal
      _ ≤ K ^ 2 * Z ^ 2 * x ^ (-ρ) := by
        gcongr
        · rw [hKsq]
          linarith
      _ = _ := by
        rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hxpos.le,
          show (-ρ / 2) * ((2 : ℕ) : ℝ) = -ρ by
            simpa only [Nat.cast_ofNat] using
              (div_mul_cancel₀ (-ρ) (by norm_num : (2 : ℝ) ≠ 0))]
  have hfinal : U ≤ K * Z * x ^ (-ρ / 2) :=
    (sq_le_sq₀ hU (by positivity)).mp hsq
  change U ≤ _
  apply hfinal.trans_eq
  dsimp only [Z, g]
  ring

open Classical in
theorem sourceLowerTypeII_uniform_band
    («ω» δ c₀ ρ C cM TM TN T A₀ A₁ LM : ℝ)
    (hω : 0 < «ω») (hδ : 0 < δ) (hc₀ : 0 < c₀) (hρ : 0 < ρ)
    (hmargin : 68 * «ω» + 14 * δ + 100 * c₀ + 10000 * ρ < 1)
    (hC : 1 ≤ C) (hcM : 0 < cM) (hMT : cM ≤ TM)
    (hTN : 1 ≤ TN) (hT : 1 ≤ T) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hLM : 0 ≤ LM) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ M N R Q H γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q →
        x / C ≤ M * N → N = x ^ γ →
        x ^ (-δ - 6 * ρ) * N ≤ R →
        R ≤ x ^ (-4 * ρ) * N →
        R * Q ≤ x ^ (1 / 2 + 2 * «ω» + ρ) →
        1 / 2 - 2 * «ω» - c₀ ≤ γ → γ ≤ 1 / 2 →
      ∀ q₀ a b₁ b₂ : ℕ,
        H = x ^ ρ * R * Q ^ 2 / ((q₀ : ℝ) * M) → 1 ≤ H →
      ∀ (𝒜 : Finset (ℕ × ℕ × ℕ × ℕ)) (J : Finset ℤ),
        (∀ t ∈ 𝒜,
          t.2.1 = 1 ∧ 0 < t.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
          Squarefree (t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2) ∧
          R ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * R ∧
          Q ≤ (q₀ * t.2.2.1 : ℕ) ∧ (q₀ * t.2.2.1 : ℕ) ≤ 2 * Q ∧
          Q ≤ (q₀ * t.2.2.2 : ℕ) ∧ (q₀ * t.2.2.2 : ℕ) ≤ 2 * Q) →
        (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) →
        (∀ t ∈ 𝒜, Nat.Coprime a t.1) → Nat.Coprime b₁ q₀ →
      ∀ (ν : ℕ × ℕ → ℂ),
        (∀ t ∈ 𝒜,
          ‖ν (q₀ * t.2.1 * t.2.2.1, t.1)‖ ≤ 1 ∧
          ‖ν (q₀ * t.2.2.2, t.1)‖ ≤ 1) →
      ∀ (ℓ : ℤ) (t₀ : ℝ) (ψM ψN : ℝ → ℝ),
        Function.support ψM ⊆ Set.Icc cM TM → (∀ t : ℝ, |ψM t| ≤ LM) →
        ContDiff ℝ 1 ψN → Function.support ψN ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, 0 ≤ ψN t) →
        (∀ t : ℝ, |ψN t| ≤ A₀ ∧ |deriv ψN t| ≤ A₁) →
      ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 ⌊TN * N⌋₊ →
        (∀ n ∈ β.support, ‖β n‖ ≤ x ^ (ρ / 100)) →
        (∀ n ∈ β.support, 1 ≤ ψN (((n : ℝ) - t₀) / N)) →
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
        K * M * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) * x ^ (-ρ / 2) := by
  have hTM : 0 < TM := hcM.trans_le hMT
  have hPhiBound : 0 ≤ TM * LM := mul_nonneg hTM.le hLM
  obtain ⟨K, X, hK, hX, hnear⟩ := sourceTheta_lower_typeII_uniform_power_saving
    «ω» δ c₀ ρ C T TN A₀ A₁ (TM * LM) hω hδ hc₀ hρ hmargin hC hT hTN hA₀ hA₁ hPhiBound
  refine ⟨2 * K, X, mul_pos (by norm_num) hK, hX, ?_⟩
  intro x hx M N R Q H γ hM hN hR hQ hMN hNγ hNR hRN hRQ hγlo hγhi
    q₀ a b₁ b₂ hH hHone 𝒜 J h𝒜 hJ ha hb₁ ν hν ℓ t₀ ψM ψN hψMs hψMb
    hψN hψNs hψN0 hψNb β hβs hβ hψmajor βℤ P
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
      Squarefree (r * q₀ * q.1 * q.2) ∧
        Q ≤ (q₀ * q.1 : ℕ) ∧ (q₀ * q.1 : ℕ) ≤ 2 * Q ∧
        Q ≤ (q₀ * q.2 : ℕ) ∧ (q₀ * q.2 : ℕ) ≤ 2 * Q := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨htA, htr⟩ := Finset.mem_filter.mp ht
    obtain ⟨hu, _, _, _, hsf, _, _, hq₁lo, hq₁hi, hq₂lo, hq₂hi⟩ := h𝒜 t htA
    refine ⟨?_, hq₁lo, hq₁hi, hq₂lo, hq₂hi⟩
    simpa only [hu, Nat.mul_one, htr] using hsf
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
        K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) ^ 2 * x ^ (-ρ / 2) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨_, _, _, _, _, hRr, hrR, _, _, _, _⟩ := h𝒜 t ht
    exact hnear x hx M N R Q H γ hM hN hR hQ hMN hNγ hNR hRN hRQ hγlo hγhi
      t.1 q₀ a b₁ b₂ hRr hrR hH hHone (F t.1) J (hF t.1) hJ (ha t ht) hb₁
      ℓ t₀ ψN hψN hψNs hψN0 hψNb β hβs hβ hψmajor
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
        (q₀ : ℝ) ^ 2 * x ^ (-ρ / 2)) := by
    calc
      _ = ∑ r ∈ Rs, ∑ t ∈ 𝒜.filter (fun t => t.1 = r), w t.1 t.2.2 :=
        (Finset.sum_fiberwise_of_maps_to (s := 𝒜) (t := Rs) (g := Prod.fst)
          (fun t ht => Finset.mem_image_of_mem Prod.fst ht) _).symm
      _ = ∑ r ∈ Rs, ∑ q ∈ F r, w r q := Finset.sum_congr rfl (fun r _ => hsumr r)
      _ ≤ ∑ _r ∈ Rs,
          K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) ^ 2 * x ^ (-ρ / 2) :=
        Finset.sum_le_sum hlocal
      _ = (Rs.card : ℝ) *
          (K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) ^ 2 * x ^ (-ρ / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hRcard (by positivity)
  calc
    _ ≤ ∑ t ∈ 𝒜, (M * (q₀ : ℝ) / (R * Q ^ 2)) * w t.1 t.2.2 := Finset.sum_le_sum hrow
    _ = (M * (q₀ : ℝ) / (R * Q ^ 2)) * ∑ t ∈ 𝒜, w t.1 t.2.2 := (Finset.mul_sum ..).symm
    _ ≤ (M * (q₀ : ℝ) / (R * Q ^ 2)) *
        ((2 * R) * (K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) /
          (q₀ : ℝ) ^ 2 * x ^ (-ρ / 2))) :=
      mul_le_mul_of_nonneg_left hfamily (by positivity)
    _ = _ := by field_simp [hR.ne', hQ.ne', hqpos.ne']

open Classical in
theorem sourceTheta_lowerTwo_uniform_power_saving
    («ω» δ σ ε C T TN A₀ A₁ L : ℝ)
    (hω : 0 < «ω») (hδ : 0 < δ) (hσ : 0 < σ) (hε : 0 < ε)
    (hworking : 56 * «ω» + 16 * δ + 4 * σ + 10000 * ε < 1)
    (hC : 1 ≤ C) (hT : 1 ≤ T) (hTN : 1 ≤ TN)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hL : 0 ≤ L) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ M N R Q H V γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q → 0 < V →
        x / C ≤ M * N → N = x ^ γ →
        N ≤ C * x ^ (δ + 4 * ε) * R →
        R ≤ C * x ^ (-2 * ε) * N →
        R * Q ≤ C * x ^ (1 / 2 + 2 * «ω» + ε) →
        1 / 2 - σ ≤ γ → γ ≤ 1 / 2 →
      ∀ r q₀ u q₂ a b₁ b₂ : ℕ,
        R ≤ (r : ℝ) → (r : ℝ) ≤ 2 * R →
        H = x ^ ε * R * Q ^ 2 / ((q₀ : ℝ) * M) → 1 ≤ H →
        (u : ℝ) * V ≤ C * Q / (q₀ : ℝ) →
        (q₀ : ℝ) * (q₂ : ℝ) ≤ C * Q →
        x ^ (5 * ε) * H / (q₀ : ℝ) ≤ C * V →
        V ≤ C * x ^ (δ + 5 * ε) * H →
      ∀ (F : Finset ℕ) (J : Finset ℤ),
        (∀ v ∈ F, 0 < v ∧ (v : ℝ) ≤ C * V ∧ Squarefree (r * q₀ * (u * v) * q₂)) →
        (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) →
        Nat.Coprime a r → Nat.Coprime b₁ q₀ →
      ∀ (ℓ : ℤ) (t₀ : ℝ) (Y : Set.Ici (1 : ℝ)), (Y : ℝ) ≤ x ^ δ →
        (∀ v ∈ F,
          Nonempty (DenseDivisibilityWitness
            Y 1 (r * q₀ * (u * v))) ∧
          Nonempty (DenseDivisibilityWitness
            Y 1 (r * q₀ * q₂))) →
      ∀ (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ → Function.support ψ ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, 0 ≤ ψ t) →
        (∀ t : ℝ, |ψ t| ≤ A₀ ∧ |deriv ψ t| ≤ A₁) →
      ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 ⌊TN * N⌋₊ →
        (∀ n ∈ β.support, ‖β n‖ ≤ x ^ (ε / 100)) →
        (∀ n ∈ β.support, 1 ≤ ψ (((n : ℝ) - t₀) / N)) →
      ∀ (c : ℕ → ℤ → ℂ), (∀ v ∈ F, ∀ h ∈ J, ‖c v h‖ ≤ L) →
      let βℤ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      (∑ v ∈ F, ‖∑ n ∈ βℤ.support,
        βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
          (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          ∑ h ∈ J, c v h * sourceTheta r q₀ 1 (u * v) q₂ a b₁ b₂ ℓ n h‖) ≤
        K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * V * x ^ (-2 * ε) := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hTNpos : 0 < TN := zero_lt_one.trans_le hTN
  have hεsmall : ε ≤ 1 / 100 := by
    linarith only [hworking, hω, hδ, hσ]
  have hδsmall : δ + 4 * ε ≤ 1 / 12 := by
    linarith only [hworking, hω, hσ, hε]
  have hδ₅ : δ + 5 * ε ≤ 1 / 10 := by
    linarith only [hworking, hω, hσ, hε]
  have hRQexponent : 1 / 2 + 2 * «ω» + ε ≤ 7 / 12 := by
    linarith only [hworking, hδ, hσ, hε]
  obtain ⟨C₀, X₀, hC₀, hX₀, hraw⟩ := sourceTheta_split_fiber_dense_cauchy_bound
    T A₀ A₁ 10 (ε / 100) hT hA₀ hA₁ (by norm_num) (by positivity)
  obtain ⟨Xc, hXc⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually_ge_atTop (100 * C))
  let K := Real.sqrt (65 * C₀ * (1 + TN) * L ^ 2 * C ^ 15 + 1)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, max 1 (max X₀ Xc), hK, le_max_left _ _, ?_⟩
  intro x hx M N R Q H V γ hM hN hR hQ hV hMN hNγ hNR hRN hRQ hγlo hγhi
    r q₀ u q₂ a b₁ b₂ hRr hrR hH hHone huV hq₂Q hVlower hVupper F J hF hJ
    ha hb₁ ℓ t₀ Y hYx hY ψ hψ hψs hψ0 hψb β hβs hβ hψmajor c hc βℤ
  have hxone : 1 ≤ x := (le_max_left _ _).trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hx₀ : X₀ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxc : Xc ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hxlarge : 100 * C ≤ x ^ (1 / 100 : ℝ) := hXc x hxc
  by_cases hFempty : F = ∅
  · simp only [hFempty, Finset.sum_empty]
    positivity
  obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
  have hsf := (hF v₀ hv₀).2.2
  have hq₀ : 0 < q₀ := Nat.pos_of_ne_zero hsf.of_mul_left.of_mul_left.of_mul_right.ne_zero
  have hu : 0 < u := Nat.pos_of_ne_zero hsf.of_mul_left.of_mul_right.of_mul_left.ne_zero
  have hq₂ : 0 < q₂ := Nat.pos_of_ne_zero hsf.of_mul_right.ne_zero
  have hqpos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hqone : 1 ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hrpos : 0 < (r : ℝ) := hR.trans_le hRr
  have hrnat : 0 < r := by exact_mod_cast hrpos
  have hHpos : 0 < H := zero_lt_one.trans_le hHone
  have hγcritical : 1 / 4 + 14 * «ω» + 4 * δ + 100 * ε ≤ γ := by
    linarith only [hworking, hγlo, hε]
  have hγlower : 1 / 4 ≤ γ := by linarith only [hγcritical, hω, hδ, hε]
  let HN : ℕ := ⌊2 * H⌋₊
  let KN : ℕ := ⌊C * V⌋₊
  let P₀ : ℝ := (r : ℝ) * (q₀ : ℝ) * (u : ℝ) * (KN : ℝ) ^ 2 * (q₂ : ℝ)
  obtain ⟨hqN, hNr, hrx, hHKx, hPx, hPupper, hHK⟩ :=
    sourceHighGamma_split_geometry «ω» δ ε C x M N R Q H V γ r q₀ u q₂ hω.le hδ.le
      hC hxone hxlarge hε hεsmall hδsmall hδ₅ hRQexponent hM hN hR hQ hV hq₀ hu hq₂
      hMN hNγ hNR hRN hRQ hγcritical hγlower hγhi hRr hrR hH hHone huV hq₂Q hVupper
  have hHN : (HN : ℝ) ≤ 2 * H := Nat.floor_le (by positivity)
  have hKN : (KN : ℝ) ≤ C * V := Nat.floor_le (by positivity)
  have hFnat (v : ℕ) (hv : v ∈ F) : 0 < v ∧ v ≤ KN ∧ Squarefree (r * q₀ * (u * v) * q₂) :=
    ⟨(hF v hv).1, (Nat.le_floor_iff (by positivity)).mpr (hF v hv).2.1, (hF v hv).2.2⟩
  have hKNpos : 0 < KN := (hFnat v₀ hv₀).1.trans_le (hFnat v₀ hv₀).2.1
  have hPpos : 0 < P₀ := by dsimp only [P₀]; positivity
  have hJnat (h : ℤ) (hh : h ∈ J) : h ≠ 0 ∧ -(HN : ℤ) ≤ h ∧ h ≤ (HN : ℤ) := by
    have hreal : (h.natAbs : ℝ) ≤ 2 * H := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact (hJ h hh).2
    have habs : h.natAbs ≤ HN := (Nat.le_floor_iff (by positivity)).mpr hreal
    exact ⟨(hJ h hh).1, by omega, by omega⟩
  have hFcard : (F.card : ℝ) ≤ C * V := by
    have hsub : F ⊆ Finset.Icc 1 KN := fun v hv =>
      Finset.mem_Icc.mpr ⟨(hFnat v hv).1, (hFnat v hv).2.1⟩
    have hh : F.card ≤ KN := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hh).trans hKN
  have hJcard : (J.card : ℝ) ≤ 5 * H := by
    have hsub : J ⊆ Finset.Icc (-(HN : ℤ)) (HN : ℤ) :=
      fun h hh => Finset.mem_Icc.mpr (hJnat h hh).2
    have hcard := Int.card_Icc_of_le (a := -(HN : ℤ)) (b := (HN : ℤ)) (by omega)
    have hcardR : ((Finset.Icc (-(HN : ℤ)) (HN : ℤ)).card : ℝ) =
        (HN : ℝ) + 1 - (-(HN : ℝ)) := by exact_mod_cast hcard
    have hh : (J.card : ℝ) ≤ ((Finset.Icc (-(HN : ℤ)) (HN : ℤ)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith only [hh, hcardR, hHN, hHone]
  let D : ℝ := x ^ (ε / 100)
  have hDpos : 0 < D := Real.rpow_pos_of_pos hxpos _
  have hDone : 1 ≤ D := Real.one_le_rpow hxone (by positivity)
  let A : ℝ := Real.sqrt (N / (q₀ : ℝ)) * (P₀ * (Y : ℝ)) ^ (1 / 6 : ℝ)
  let B : ℝ := N / (q₀ : ℝ) / (r : ℝ)
  have hYpos : 0 < (Y : ℝ) := zero_lt_one.trans_le Y.property
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  have hS0 : 0 ≤ (J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A +
      B * (D * (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ))) :=
    add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hA0)
      (mul_nonneg hB0 (mul_nonneg
        (mul_nonneg (mul_nonneg hDpos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))))
  let U : ℝ := ∑ v ∈ F, ‖∑ n ∈ βℤ.support,
    βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
      (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
      ∑ h ∈ J, c v h * sourceTheta r q₀ 1 (u * v) q₂ a b₁ b₂ ℓ n h‖
  let g : ℝ := (Int.gcd (q₀ : ℤ) ℓ : ℝ)
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hg : 0 ≤ g := Nat.cast_nonneg _
  have hbound := hraw x hx₀ r q₀ u q₂ a b₁ b₂ ⌊TN * N⌋₊ HN KN
    hrnat hq₀ hu hq₂ hrx hHKx hPx F J hFnat hJnat ha hb₁
    ℓ N t₀ D L hqN hNr hDpos.le hL Y hY ψ hψ hψs hψ0 hψb β hβs hβ hψmajor c hc
  clear hraw
  change U ^ 2 ≤ C₀ * D ^ 4 * g ^ 2 * (1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ)) * L ^ 2 * D *
    ((J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A +
      B * (D * (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ)))) at hbound
  have hmass : 1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ) ≤ (1 + TN) * N / (q₀ : ℝ) := by
    have hf := Nat.floor_le (show 0 ≤ TN * N by positivity)
    calc
      _ ≤ N / (q₀ : ℝ) + (TN * N) / (q₀ : ℝ) :=
        add_le_add ((one_le_div hqpos).mpr hqN) (div_le_div_of_nonneg_right hf hqpos.le)
      _ = _ := by ring
  have hparts : (J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A ≤ (5 * H) ^ 2 * (C * V) ^ 2 * A :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hJcard 2)
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hFcard 2) (sq_nonneg _) (sq_nonneg _)) hA0
  have hmean : (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ)) ≤
      (5 * H) * (C * V) * (2 * C * H * V + (r : ℝ)) := by gcongr
  have hbracket : (J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A +
      B * (D * (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ))) ≤
      D * ((5 * H) ^ 2 * (C * V) ^ 2 * A + B * (5 * H) * (C * V) *
        (2 * C * H * V + (r : ℝ))) := by
    have hfirst : (J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A ≤
        D * ((5 * H) ^ 2 * (C * V) ^ 2 * A) :=
      hparts.trans (le_mul_of_one_le_left (by positivity) hDone)
    have hsecond := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hmean hDpos.le) hB0
    nlinarith only [hfirst, hsecond]
  have hscale := sourceLowerTwo_scale_envelopes «ω» δ ε C x M N R Q H
    (q₀ : ℝ) γ V hω hδ hε hC hxone hM hN hR hQ hqone hV
      hMN hNγ hNR hRQ hH hγcritical hVlower
  have hnormalized := sourceHighGamma_split_normalized_envelope
    δ ε C x H N R Q V (r : ℝ) (q₀ : ℝ) P₀ (Y : ℝ) (C ^ 12 * x ^ (-5 * ε))
      hC hxone hHpos hN hR hQ hV hRr hqone hPpos
      (zero_lt_one.trans_le Y.property) hYx hPupper hVupper hscale.1 hscale.2.1 hscale.2.2
  change U ≤ K * g * N * V * x ^ (-2 * ε)
  exact sourceHighGamma_split_energy_finish C₀ C TN L x ε N V (q₀ : ℝ) U g
    (1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ))
    ((J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * A +
      B * (D * (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ))))
    ((5 * H) ^ 2 * (C * V) ^ 2 * A + B * (5 * H) * (C * V) *
      (2 * C * H * V + (r : ℝ)))
    hC₀ hC hTN hxone hε hN hV hqpos hU hg hS0
    hbound hmass hbracket hnormalized

open Classical in
theorem sourceLowerTwo_uniform_band
    («ω» δ σ ε C cM TM TN T A₀ A₁ LM : ℝ)
    (hω : 0 < «ω») (hδ : 0 < δ) (hσ : 0 < σ) (hε : 0 < ε)
    (hworking : 56 * «ω» + 16 * δ + 4 * σ + 10000 * ε < 1)
    (hC : 1 ≤ C) (hcM : 0 < cM) (hMT : cM ≤ TM)
    (hTN : 1 ≤ TN) (hT : 1 ≤ T) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hLM : 0 ≤ LM) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ M N R Q H U V γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q → 0 < U → 0 < V →
        x / C ≤ M * N → N = x ^ γ →
        N ≤ C * x ^ (δ + 4 * ε) * R →
        R ≤ C * x ^ (-2 * ε) * N →
        R * Q ≤ C * x ^ (1 / 2 + 2 * «ω» + ε) →
        1 / 2 - σ ≤ γ → γ ≤ 1 / 2 →
      ∀ q₀ a b₁ b₂ : ℕ, 0 < q₀ →
        H = x ^ ε * R * Q ^ 2 / ((q₀ : ℝ) * M) → 1 ≤ H →
        U * V ≤ C * Q / (q₀ : ℝ) →
        x ^ (5 * ε) * H / (q₀ : ℝ) ≤ C * V →
        V ≤ C * x ^ (δ + 5 * ε) * H →
      ∀ (Y : Set.Ici (1 : ℝ)), (Y : ℝ) ≤ x ^ δ →
      ∀ (𝒜 : Finset (ℕ × ℕ × ℕ × ℕ)) (J : Finset ℤ),
        (∀ t ∈ 𝒜,
          0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
          Squarefree (t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2) ∧
          R ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * R ∧
          (t.2.1 : ℝ) ≤ C * U ∧ (t.2.2.1 : ℝ) ≤ C * V ∧
          Q ≤ (q₀ * t.2.1 * t.2.2.1 : ℕ) ∧
          Q ≤ (q₀ * t.2.2.2 : ℕ) ∧ (q₀ * t.2.2.2 : ℕ) ≤ C * Q) →
        (∀ t ∈ 𝒜,
          Nonempty (DenseDivisibilityWitness
            Y 1 (t.1 * q₀ * t.2.1 * t.2.2.1)) ∧
          Nonempty (DenseDivisibilityWitness
            Y 1 (t.1 * q₀ * t.2.2.2))) →
        (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) →
        (∀ t ∈ 𝒜, Nat.Coprime a t.1) → Nat.Coprime b₁ q₀ →
      ∀ (ν : ℕ × ℕ → ℂ),
        (∀ t ∈ 𝒜,
          ‖ν (q₀ * t.2.1 * t.2.2.1, t.1)‖ ≤ 1 ∧
          ‖ν (q₀ * t.2.2.2, t.1)‖ ≤ 1) →
      ∀ (ℓ : ℤ) (t₀ : ℝ) (ψM ψN : ℝ → ℝ),
        Function.support ψM ⊆ Set.Icc cM TM → (∀ t : ℝ, |ψM t| ≤ LM) →
        ContDiff ℝ 1 ψN → Function.support ψN ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, 0 ≤ ψN t) →
        (∀ t : ℝ, |ψN t| ≤ A₀ ∧ |deriv ψN t| ≤ A₁) →
      ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 ⌊TN * N⌋₊ →
        (∀ n ∈ β.support, ‖β n‖ ≤ x ^ (ε / 100)) →
        (∀ n ∈ β.support, 1 ≤ ψN (((n : ℝ) - t₀) / N)) →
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
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hTM : 0 < TM := hcM.trans_le hMT
  let D : ℝ := 4 * C ^ 2
  have hCD : C ≤ D := by dsimp only [D]; nlinarith only [hC, sq_nonneg (C - 1)]
  have hC₂D : C ^ 2 ≤ D := by dsimp only [D]; nlinarith only [sq_nonneg C]
  have hD : 1 ≤ D := hC.trans hCD
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  obtain ⟨K, X, hK, hX, hsplit⟩ := sourceTheta_lowerTwo_uniform_power_saving
    «ω» δ σ ε D T TN A₀ A₁ (TM * LM) hω hδ hσ hε hworking hD hT hTN
      hA₀ hA₁ (mul_nonneg hTM.le hLM)
  refine ⟨2 * C ^ 3 * K, X, by positivity, hX, ?_⟩
  intro x hx M N R Q H U V γ hM hN hR hQ hU hV hMN hNγ hNR hRN hRQ hγlo hγhi
    q₀ a b₁ b₂ hq₀ hH hHone hUV hVlo hVhi Y hYx 𝒜 J h𝒜 h𝒜Y hJ ha hb₁
    ν hν ℓ t₀ ψM ψN hψMs hψMb hψN hψNs hψN0 hψNb β hβs hβ hψmajor βℤ P
  have hxone : 1 ≤ x := hX.trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hqpos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hMN' : x / D ≤ M * N :=
    (div_le_div_of_nonneg_left hxpos.le hCpos hCD).trans hMN
  have hNR' : N ≤ D * x ^ (δ + 4 * ε) * R := hNR.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hxpos.le _)) hR.le)
  have hRN' : R ≤ D * x ^ (-2 * ε) * N := hRN.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hxpos.le _)) hN.le)
  have hRQ' : R * Q ≤ D * x ^ (1 / 2 + 2 * «ω» + ε) := hRQ.trans
    (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hxpos.le _))
  have hVlo' : x ^ (5 * ε) * H / (q₀ : ℝ) ≤ D * V :=
    hVlo.trans (mul_le_mul_of_nonneg_right hCD hV.le)
  have hVhi' : V ≤ D * x ^ (δ + 5 * ε) * H := hVhi.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hxpos.le _))
      (zero_le_one.trans hHone))
  have hPhi (d : ℕ) (h : ℤ) : ‖sourcePhi ψM M d h‖ ≤ TM * LM := by
    have hh := sourcePhiRealFactor_sampling_and_norm cM TM M LM hcM hMT hM hLM
      ψM hψMs hψMb d h
    have heq := hh.2.1 1
    simp only [Nat.cast_one, Nat.one_mul] at heq
    simpa only [heq] using hh.2.2 (1 : ℝ)
  let π : (ℕ × ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ := fun t => (t.1, t.2.1, t.2.2.2)
  let I : Finset (ℕ × ℕ × ℕ) := 𝒜.image π
  let F : (ℕ × ℕ × ℕ) → Finset ℕ := fun i =>
    (𝒜.filter (fun t => π t = i)).image (fun t => t.2.2.1)
  let w : (ℕ × ℕ × ℕ) → ℕ → ℝ := fun i v =>
    ‖∑ n ∈ βℤ.support, βℤ n * star (βℤ (n + ℓ * (i.1 : ℤ))) *
      (sourceCompatibility i.1 q₀ b₁ b₂ ℓ n : ℂ) *
        ∑ h ∈ J, sourcePhi ψM M (i.1 * q₀ * (i.2.1 * v) * i.2.2) h *
          sourceTheta i.1 q₀ 1 (i.2.1 * v) i.2.2 a b₁ b₂ ℓ n h‖
  have hFmem (i : ℕ × ℕ × ℕ) (v : ℕ) (hv : v ∈ F i) :
      (i.1, i.2.1, v, i.2.2) ∈ 𝒜 := by
    obtain ⟨t, ht, htv⟩ := Finset.mem_image.mp hv
    obtain ⟨htA, hti⟩ := Finset.mem_filter.mp ht
    have hfirst : t.1 = i.1 := congrArg (fun p : ℕ × ℕ × ℕ => p.1) hti
    have hsecond : t.2.1 = i.2.1 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hti
    have hfourth : t.2.2.2 = i.2.2 := by
      simpa only [π] using congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hti
    have heq : t = (i.1, i.2.1, v, i.2.2) :=
      Prod.ext hfirst (Prod.ext hsecond (Prod.ext htv hfourth))
    exact heq ▸ htA
  have hTheta (r u v q₂ : ℕ) (n h : ℤ) :
      sourceTheta r q₀ u v q₂ a b₁ b₂ ℓ n h =
        sourceTheta r q₀ 1 (u * v) q₂ a b₁ b₂ ℓ n h := by
    let θ : ℕ → ℂ := fun z =>
      if hp : r ≠ 0 ∧ z ≠ 0 ∧ q₂ ≠ 0 then
        let _ : NeZero r := ⟨hp.1⟩
        let _ : NeZero z := ⟨hp.2.1⟩
        let _ : NeZero q₂ := ⟨hp.2.2⟩
        reciprocalUnitPhase r ((a : ZMod r) * (h : ZMod r))
          ((n : ZMod r) * ((z * q₂ : ℕ) : ZMod r)) *
        reciprocalUnitPhase z ((b₁ : ZMod z) * (h : ZMod z))
          ((n : ZMod z) * ((r * q₂ : ℕ) : ZMod z)) *
        reciprocalUnitPhase q₂ ((b₂ : ZMod q₂) * (h : ZMod q₂))
          (((n + ℓ * (r : ℤ) : ℤ) : ZMod q₂) * ((r * z : ℕ) : ZMod q₂))
      else 0
    have hf (u v : ℕ) : sourceTheta r q₀ u v q₂ a b₁ b₂ ℓ n h = θ (q₀ * u * v) := by
      unfold sourceTheta
      dsimp only [θ]
      split_ifs
      · congr 3
        push_cast
        ring
      · rfl
    rw [hf u v, hf 1 (u * v)]
    congr 1
    ring
  have hrow (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ 𝒜) :
      ‖ν (q₀ * t.2.1 * t.2.2.1, t.1) * star (ν (q₀ * t.2.2.2, t.1)) *
        ((M : ℂ) / (P t : ℂ)) *
          ∑ n ∈ βℤ.support.filter (fun n =>
            Int.gcd n ((t.1 * q₀ * t.2.1 * t.2.2.1 : ℕ) : ℤ) = 1 ∧
            Int.gcd (n + ℓ * (t.1 : ℤ)) ((q₀ * t.2.2.2 : ℕ) : ℤ) = 1),
            βℤ n * star (βℤ (n + ℓ * (t.1 : ℤ))) *
              (sourceCompatibility t.1 q₀ b₁ b₂ ℓ n : ℂ) *
                ∑ h ∈ J, sourcePhi ψM M (P t) h *
                  sourceTheta t.1 q₀ t.2.1 t.2.2.1 t.2.2.2 a b₁ b₂ ℓ n h‖ ≤
        (M * (q₀ : ℝ) / (R * Q ^ 2)) * w (π t) t.2.2.1 := by
    obtain ⟨hr, hu, hv, hq₂, _, hRr, _, _, _, hQ₁, hQ₂, _⟩ := h𝒜 t ht
    have hh := sourceHighGamma_weighted_row_norm t.1 q₀ t.2.1 t.2.2.1 t.2.2.2
      a b₁ b₂ ℓ M R Q hM hR hQ hr hq₀ hu hv hq₂ hRr hQ₁ hQ₂
      (ν (q₀ * t.2.1 * t.2.2.1, t.1)) (ν (q₀ * t.2.2.2, t.1))
      (hν t ht).1 (hν t ht).2 βℤ.support J βℤ (fun h => sourcePhi ψM M (P t) h)
    dsimp only at hh
    have hTh : sourceTheta t.1 q₀ t.2.1 t.2.2.1 t.2.2.2 a b₁ b₂ ℓ =
        sourceTheta t.1 q₀ 1 (t.2.1 * t.2.2.1) t.2.2.2 a b₁ b₂ ℓ :=
      funext fun n => funext fun h => hTheta _ _ _ _ n h
    conv_rhs at hh => rw [hTh]
    simpa only [P, w, π, Nat.mul_assoc] using hh
  have hlocal (i : ℕ × ℕ × ℕ) (hi : i ∈ I) :
      (∑ v ∈ F i, w i v) ≤
        K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * V * x ^ (-2 * ε) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨_, _, _, _, _, hRr, hrR, huU, _, _, _, hq₂Q⟩ := h𝒜 t ht
    have huV : (t.2.1 : ℝ) * V ≤ D * Q / (q₀ : ℝ) := by
      calc
        _ ≤ (C * U) * V := mul_le_mul_of_nonneg_right huU hV.le
        _ = C * (U * V) := by ring
        _ ≤ C * (C * Q / (q₀ : ℝ)) := mul_le_mul_of_nonneg_left hUV hCpos.le
        _ = C ^ 2 * Q / (q₀ : ℝ) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC₂D hQ.le) hqpos.le
    have hq₂Q' : (q₀ : ℝ) * (t.2.2.2 : ℝ) ≤ D * Q := by
      have hh : (q₀ : ℝ) * (t.2.2.2 : ℝ) ≤ C * Q := by
        simpa only [Nat.cast_mul] using hq₂Q
      exact hh.trans (mul_le_mul_of_nonneg_right hCD hQ.le)
    have hFdata (v : ℕ) (hv : v ∈ F (π t)) :
        0 < v ∧ (v : ℝ) ≤ D * V ∧ Squarefree (t.1 * q₀ * (t.2.1 * v) * t.2.2.2) := by
      obtain ⟨_, _, hvpos, _, hsf, _, _, _, hvV, _, _, _⟩ :=
        h𝒜 _ (hFmem (π t) v hv)
      refine ⟨hvpos, hvV.trans (mul_le_mul_of_nonneg_right hCD hV.le), ?_⟩
      simpa only [π, Nat.mul_assoc] using hsf
    have hFdense (v : ℕ) (hv : v ∈ F (π t)) :
        Nonempty (DenseDivisibilityWitness
          Y 1 (t.1 * q₀ * (t.2.1 * v))) ∧
        Nonempty (DenseDivisibilityWitness
          Y 1 (t.1 * q₀ * t.2.2.2)) := by
      simpa only [π, Nat.mul_assoc] using h𝒜Y _ (hFmem (π t) v hv)
    exact hsplit x hx M N R Q H V γ hM hN hR hQ hV hMN' hNγ hNR' hRN' hRQ'
      hγlo hγhi t.1 q₀ t.2.1 t.2.2.2 a b₁ b₂ hRr hrR hH hHone huV hq₂Q'
      hVlo' hVhi' (F (π t)) J hFdata hJ (ha t ht) hb₁ ℓ t₀ Y hYx hFdense
      ψN hψN hψNs hψN0 hψNb β hβs hβ hψmajor
      (fun v h => sourcePhi ψM M (t.1 * q₀ * (t.2.1 * v) * t.2.2.2) h)
      (fun _ _ h _ => hPhi _ h)
  have hsumfiber (i : ℕ × ℕ × ℕ) :
      (∑ t ∈ 𝒜.filter (fun t => π t = i), w (π t) t.2.2.1) =
        ∑ v ∈ F i, w i v := by
    have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1)
        (𝒜.filter (fun t => π t = i) : Set _) := by
      intro t ht s hs hv
      have heq : π t = π s := (Finset.mem_filter.mp ht).2.trans
        (Finset.mem_filter.mp hs).2.symm
      have hfirst : t.1 = s.1 := congrArg (fun p : ℕ × ℕ × ℕ => p.1) heq
      have hsecond : t.2.1 = s.2.1 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) heq
      have hfourth : t.2.2.2 = s.2.2.2 := by
        simpa only [π] using congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) heq
      exact Prod.ext hfirst (Prod.ext hsecond (Prod.ext hv hfourth))
    calc
      _ = ∑ t ∈ 𝒜.filter (fun t => π t = i), w i t.2.2.1 := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [(Finset.mem_filter.mp ht).2]
      _ = _ := (Finset.sum_image hinj).symm
  have hIcard : (I.card : ℝ) ≤ 2 * C ^ 2 * R * U * Q / (q₀ : ℝ) := by
    let IR := Finset.Icc 1 ⌊2 * R⌋₊
    let IU := Finset.Icc 1 ⌊C * U⌋₊
    let IQ := Finset.Icc 1 ⌊C * Q / (q₀ : ℝ)⌋₊
    have hsub : I ⊆ IR ×ˢ (IU ×ˢ IQ) := by
      intro i hi
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hr, hu, _, hq₂, _, _, hrR, huU, _, _, _, hq₂Q⟩ := h𝒜 t ht
      have hq₂bound : (t.2.2.2 : ℝ) ≤ C * Q / (q₀ : ℝ) := by
        apply (le_div_iff₀ hqpos).mpr
        simpa only [Nat.cast_mul, mul_comm] using hq₂Q
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hr, Nat.le_floor hrR⟩,
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu, Nat.le_floor huU⟩,
            Finset.mem_Icc.mpr ⟨hq₂, Nat.le_floor hq₂bound⟩⟩⟩
    have hc : I.card ≤ ⌊2 * R⌋₊ * (⌊C * U⌋₊ * ⌊C * Q / (q₀ : ℝ)⌋₊) := by
      simpa only [Finset.card_product, IR, IU, IQ, Nat.card_Icc, Nat.add_sub_cancel] using
        Finset.card_le_card hsub
    calc
      (I.card : ℝ) ≤ (⌊2 * R⌋₊ : ℝ) *
          ((⌊C * U⌋₊ : ℝ) * (⌊C * Q / (q₀ : ℝ)⌋₊ : ℝ)) := by exact_mod_cast hc
      _ ≤ (2 * R) * ((C * U) * (C * Q / (q₀ : ℝ))) := by
        gcongr <;> exact Nat.floor_le (by positivity)
      _ = _ := by ring
  have hfamily : (∑ t ∈ 𝒜, w (π t) t.2.2.1) ≤
      (2 * C ^ 2 * R * U * Q / (q₀ : ℝ)) *
        (K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * V * x ^ (-2 * ε)) := by
    calc
      _ = ∑ i ∈ I, ∑ t ∈ 𝒜.filter (fun t => π t = i), w (π t) t.2.2.1 :=
        (Finset.sum_fiberwise_of_maps_to (s := 𝒜) (t := I) (g := π)
          (fun t ht => Finset.mem_image_of_mem π ht) _).symm
      _ = ∑ i ∈ I, ∑ v ∈ F i, w i v :=
        Finset.sum_congr rfl (fun i _ => hsumfiber i)
      _ ≤ ∑ _i ∈ I, K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * V * x ^ (-2 * ε) :=
        Finset.sum_le_sum hlocal
      _ = (I.card : ℝ) *
          (K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * V * x ^ (-2 * ε)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hIcard (by positivity)
  have hpow : x ^ (-2 * ε) ≤ x ^ (-ε / 4) :=
    Real.rpow_le_rpow_of_exponent_le hxone (by linarith only [hε])
  calc
    _ ≤ ∑ t ∈ 𝒜, (M * (q₀ : ℝ) / (R * Q ^ 2)) * w (π t) t.2.2.1 :=
      Finset.sum_le_sum hrow
    _ = (M * (q₀ : ℝ) / (R * Q ^ 2)) * ∑ t ∈ 𝒜, w (π t) t.2.2.1 :=
      (Finset.mul_sum ..).symm
    _ ≤ (M * (q₀ : ℝ) / (R * Q ^ 2)) *
        ((2 * C ^ 2 * R * U * Q / (q₀ : ℝ)) *
          (K * (Int.gcd (q₀ : ℤ) ℓ : ℝ) * N * V * x ^ (-2 * ε))) :=
      mul_le_mul_of_nonneg_left hfamily (by positivity)
    _ = (2 * C ^ 2 * K * M * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ)) *
        ((U * V) / Q) * x ^ (-2 * ε) := by
      field_simp [hR.ne', hQ.ne', hqpos.ne']
    _ ≤ (2 * C ^ 2 * K * M * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ)) *
        (C / (q₀ : ℝ)) * x ^ (-ε / 4) := by
      apply mul_le_mul _ hpow (Real.rpow_nonneg hxpos.le _) (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        (U * V) / Q ≤ (C * Q / (q₀ : ℝ)) / Q :=
          div_le_div_of_nonneg_right hUV hQ.le
        _ = C / (q₀ : ℝ) := by field_simp [hQ.ne', hqpos.ne']
    _ = _ := by ring

open Classical in
theorem sourceLowerLow_uniform_band
    (j : ℕ) («ω» δ σ c₀ ε C cM TM TN T A₀ A₁ LM : ℝ)
    (hω : 0 < «ω») (hδ : 0 < δ) (hσ : 0 < σ) (hε : 0 < ε)
    (hI : (j = 1 ∧ 54 * «ω» + 15 * δ + 5 * σ + 20000 * ε < 1) ∨
      (j = 2 ∧ 56 * «ω» + 16 * δ + 4 * σ + 20000 * ε < 1))
    (hc₀ : 100 * ε < c₀)
    (hC : 2 ≤ C) (hcM : 0 < cM) (hMT : cM ≤ TM)
    (hTN : 1 ≤ TN) (hT : 1 ≤ T) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hLM : 0 ≤ LM) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ M N R Q H U V γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q → 0 < U → 0 < V →
        x / C ≤ M * N → N = x ^ γ →
        x ^ (-δ - 6 * ε) * N ≤ R → R ≤ x ^ (-4 * ε) * N →
        R * Q ≤ x ^ (1 / 2 + 2 * «ω» + ε) →
        1 / 2 - σ ≤ γ → γ ≤ 1 / 2 - 2 * «ω» - c₀ →
      ∀ q₀ a b₁ b₂ : ℕ, 0 < q₀ →
        H = x ^ ε * R * Q ^ 2 / ((q₀ : ℝ) * M) → 1 ≤ H →
      ∀ (Y : Set.Ici (1 : ℝ)), (Y : ℝ) ≤ x ^ δ →
      ∀ (𝒜 : Finset (ℕ × ℕ × ℕ × ℕ)) (J : Finset ℤ),
        (∀ t ∈ 𝒜,
          0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
          Squarefree (t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2) ∧
          R ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * R ∧
          Q ≤ (q₀ * t.2.1 * t.2.2.1 : ℕ) ∧
          (q₀ * t.2.1 * t.2.2.1 : ℕ) ≤ 2 * Q ∧
          Q ≤ (q₀ * t.2.2.2 : ℕ) ∧ (q₀ * t.2.2.2 : ℕ) ≤ 2 * Q) →
        (j = 1 → ∀ t ∈ 𝒜, t.2.1 = 1) →
        (j = 2 →
          U * V ≤ C * Q / (q₀ : ℝ) ∧
          x ^ (5 * ε) * H / (q₀ : ℝ) ≤ C * V ∧
          V ≤ C * x ^ (δ + 5 * ε) * H ∧
          ∀ t ∈ 𝒜, (t.2.1 : ℝ) ≤ C * U ∧ (t.2.2.1 : ℝ) ≤ C * V) →
        (∀ t ∈ 𝒜,
          Nonempty (DenseDivisibilityWitness
            Y 1 (t.1 * q₀ * t.2.1 * t.2.2.1)) ∧
          Nonempty (DenseDivisibilityWitness
            Y 1 (t.1 * q₀ * t.2.2.2))) →
        (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) →
        (∀ t ∈ 𝒜, Nat.Coprime a t.1) → Nat.Coprime b₁ q₀ →
      ∀ (ν : ℕ × ℕ → ℂ),
        (∀ t ∈ 𝒜,
          ‖ν (q₀ * t.2.1 * t.2.2.1, t.1)‖ ≤ 1 ∧
          ‖ν (q₀ * t.2.2.2, t.1)‖ ≤ 1) →
      ∀ (ℓ : ℤ) (t₀ : ℝ) (ψM ψN : ℝ → ℝ),
        Function.support ψM ⊆ Set.Icc cM TM → (∀ t : ℝ, |ψM t| ≤ LM) →
        ContDiff ℝ 1 ψN → Function.support ψN ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, 0 ≤ ψN t) →
        (∀ t : ℝ, |ψN t| ≤ A₀ ∧ |deriv ψN t| ≤ A₁) →
      ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 ⌊TN * N⌋₊ →
        (∀ n ∈ β.support, ‖β n‖ ≤ x ^ (ε / 100)) →
        (∀ n ∈ β.support, 1 ≤ ψN (((n : ℝ) - t₀) / N)) →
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
  have hC1 : 1 ≤ C := (by norm_num : (1 : ℝ) ≤ 2).trans hC
  rcases hI with ⟨rfl, hI⟩ | ⟨rfl, hI⟩
  · obtain ⟨K, X, hK, hX, hAt⟩ := sourceLowerOne_uniform_band
      «ω» δ σ c₀ ε C cM TM TN T A₀ A₁ LM
      hω hδ hσ.le hε (by linarith only [hI, hε]) hc₀
      hC1 hcM hMT hTN hT hA₀ hA₁ hLM
    refine ⟨K, X, hK, hX, ?_⟩
    intro x hx M N R Q H U V γ hM hN hR hQ _hU _hV hMN hNγ hNR hRN hRQ hγlo hγhi
      q₀ a b₁ b₂ hq₀ hH hHone Y hY 𝒜 J h𝒜 hUnit _hGeometry hDense hJ ha hb
      ν hν ℓ t₀ ψM ψN hψMs hψMb hψN hψNs hψN0 hψNb β hβs hβ hMajor βℤ P
    have hFamily : ∀ t ∈ 𝒜,
        t.2.1 = 1 ∧ 0 < t.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
        Squarefree (t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2) ∧
        R ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * R ∧
        Q ≤ (q₀ * t.2.2.1 : ℕ) ∧ (q₀ * t.2.2.1 : ℕ) ≤ 2 * Q ∧
        Q ≤ (q₀ * t.2.2.2 : ℕ) ∧ (q₀ * t.2.2.2 : ℕ) ≤ 2 * Q := by
      intro t ht
      obtain ⟨hr, _, hv, hq, hsf, hrlo, hrhi, hq₁lo, hq₁hi, hq₂lo, hq₂hi⟩ := h𝒜 t ht
      exact ⟨hUnit rfl t ht, hr, hv, hq, hsf, hrlo, hrhi,
        by simpa only [hUnit rfl t ht, Nat.mul_one] using hq₁lo,
        by simpa only [hUnit rfl t ht, Nat.mul_one] using hq₁hi, hq₂lo, hq₂hi⟩
    have hDense' : ∀ t ∈ 𝒜,
        Nonempty (DenseDivisibilityWitness
          Y 1 (t.1 * q₀ * t.2.2.1)) ∧
        Nonempty (DenseDivisibilityWitness
          Y 1 (t.1 * q₀ * t.2.2.2)) := by
      intro t ht
      simpa only [hUnit rfl t ht, Nat.mul_one] using hDense t ht
    have hraw := hAt x hx M N R Q H γ hM hN hR hQ hMN hNγ hNR hRN hRQ hγlo hγhi
      q₀ a b₁ b₂ hH hHone 𝒜 J hFamily hJ ha hb ν hν ℓ t₀ Y hY hDense'
      ψM ψN hψMs hψMb hψN hψNs hψN0 hψNb β hβs hβ hMajor
    refine hraw.trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (hX.trans hx) (by linarith only [hε]))
      (by positivity)
  · have hδ' : 0 < δ + 2 * ε := by positivity
    obtain ⟨K, X, hK, hX, hAt⟩ := sourceLowerTwo_uniform_band
      «ω» (δ + 2 * ε) σ ε C cM TM TN T A₀ A₁ LM
      hω hδ' hσ hε (by linarith only [hI, hε])
      hC1 hcM hMT hTN hT hA₀ hA₁ hLM
    refine ⟨K, X, hK, hX, ?_⟩
    intro x hx M N R Q H U V γ hM hN hR hQ hU hV hMN hNγ hNR hRN hRQ hγlo hγhi
      q₀ a b₁ b₂ hq₀ hH hHone Y hY 𝒜 J h𝒜 _hUnit hGeometry hDense hJ ha hb
      ν hν ℓ t₀ ψM ψN hψMs hψMb hψN hψNs hψN0 hψNb β hβs hβ hMajor βℤ P
    have hxone : 1 ≤ x := hX.trans hx
    have hxpos : 0 < x := zero_lt_one.trans_le hxone
    have hCpos : 0 < C := zero_lt_one.trans_le hC1
    have hNR' : N ≤ C * x ^ ((δ + 2 * ε) + 4 * ε) * R := by
      have hmul := mul_le_mul_of_nonneg_left hNR
        (Real.rpow_nonneg hxpos.le (δ + 6 * ε))
      have hcancel : x ^ (δ + 6 * ε) * (x ^ (-δ - 6 * ε) * N) = N := by
        rw [← mul_assoc, ← Real.rpow_add hxpos]
        simp only [show δ + 6 * ε + (-δ - 6 * ε) = 0 by ring, Real.rpow_zero, one_mul]
      rw [hcancel] at hmul
      calc
        N ≤ x ^ (δ + 6 * ε) * R := hmul
        _ ≤ C * (x ^ (δ + 6 * ε) * R) := le_mul_of_one_le_left (by positivity) hC1
        _ = C * x ^ ((δ + 2 * ε) + 4 * ε) * R := by
          rw [show (δ + 2 * ε) + 4 * ε = δ + 6 * ε by ring]
          ring
    have hRN' : R ≤ C * x ^ (-2 * ε) * N := hRN.trans (by
      calc
        x ^ (-4 * ε) * N ≤ x ^ (-2 * ε) * N := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hxone (by linarith only [hε])) hN.le
        _ ≤ C * (x ^ (-2 * ε) * N) := le_mul_of_one_le_left (by positivity) hC1
        _ = _ := by ring)
    have hRQ' : R * Q ≤ C * x ^ (1 / 2 + 2 * «ω» + ε) := hRQ.trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hxpos.le _) hC1)
    obtain ⟨hUV, hVlo, hVhi, hsize⟩ := hGeometry rfl
    have hVhi' : V ≤ C * x ^ ((δ + 2 * ε) + 5 * ε) * H := hVhi.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hxone (by linarith only [hε])) hCpos.le)
        (zero_lt_one.trans_le hHone).le)
    have hY' : (Y : ℝ) ≤ x ^ (δ + 2 * ε) := hY.trans
      (Real.rpow_le_rpow_of_exponent_le hxone (by linarith only [hε]))
    have hFamily : ∀ t ∈ 𝒜,
        0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
        Squarefree (t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2) ∧
        R ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * R ∧
        (t.2.1 : ℝ) ≤ C * U ∧ (t.2.2.1 : ℝ) ≤ C * V ∧
        Q ≤ (q₀ * t.2.1 * t.2.2.1 : ℕ) ∧
        Q ≤ (q₀ * t.2.2.2 : ℕ) ∧ (q₀ * t.2.2.2 : ℕ) ≤ C * Q := by
      intro t ht
      obtain ⟨hr, hu, hv, hq, hsf, hrlo, hrhi, hq₁lo, _, hq₂lo, hq₂hi⟩ := h𝒜 t ht
      have hq₂C : (q₀ * t.2.2.2 : ℕ) ≤ C * Q :=
        hq₂hi.trans (mul_le_mul_of_nonneg_right hC hQ.le)
      exact ⟨hr, hu, hv, hq, hsf, hrlo, hrhi, (hsize t ht).1,
        (hsize t ht).2, hq₁lo, hq₂lo, hq₂C⟩
    exact hAt x hx M N R Q H U V γ hM hN hR hQ hU hV hMN hNγ hNR' hRN' hRQ'
      hγlo (by linarith only [hγhi, hω, hc₀, hε]) q₀ a b₁ b₂ hq₀ hH hHone
      hUV hVlo hVhi' Y hY' 𝒜 J hFamily hDense hJ ha hb ν hν ℓ t₀
      ψM ψN hψMs hψMb hψN hψNs hψN0 hψNb β hβs hβ hMajor
end
end PrimeGap186

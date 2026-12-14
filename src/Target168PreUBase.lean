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
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

/-! ## Endpoint adapters -/

namespace PrimeGap186

-- PrimeGaps186.lean 47876 .. 48382
section
open scoped ContDiff

theorem sum_card_divisors_pow_div_le_log_pow (e Z : ℕ) :
    (∑ d ∈ Finset.Icc 1 Z, (d.divisors.card : ℝ) ^ e / (d : ℝ)) ≤
      (1 + Real.log (Z : ℝ)) ^ (2 ^ e) := by
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 Z,
        (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (2 ^ e)) d : ℝ) /
          (d : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
      exact_mod_cast card_divisors_pow_le_zeta_pow e d
        (Finset.mem_Icc.mp hd).1
    _ ≤ (harmonic Z : ℝ) ^ (2 ^ e) := sum_zeta_pow_div_le_harmonic_pow _ _
    _ ≤ _ := pow_le_pow_left₀ (by unfold harmonic; positivity)
      (harmonic_le_one_add_log Z) _

theorem sum_Ico_card_divisors_pow_modEq_le
    (Y K k X : ℕ) (hY : 2 ≤ Y) (hX : X ≤ Y ^ K)
    (b c q a : ℕ) (hb : 1 ≤ b) (hbc : b ≤ c) (hc : c ≤ X + 1)
    (hq : 0 < q) (ha : Nat.Coprime a q) :
    (∑ n ∈ (Finset.Ico b c).filter (fun n : ℕ => n % q = a % q),
      (n.divisors.card : ℝ) ^ k) ≤
      (2 : ℝ) ^ (K * k) * (1 + Real.log (Y ^ 2 : ℕ)) ^ (2 ^ (K * k)) *
        (((c - b : ℕ) : ℝ) / q + (Y ^ 2 : ℕ)) := by
  classical
  have hsmall (n : ℕ) (hYn : Y ≤ n) :
      ∃ d : ℕ, d ∣ n ∧ Y ≤ d ∧ (d ≤ Y ^ 2 ∨ d.Prime) := by
    have hex : ∃ d : ℕ, d ∣ n ∧ Y ≤ d := ⟨n, dvd_rfl, hYn⟩
    let d := Nat.find hex
    have hd : d ∣ n ∧ Y ≤ d := Nat.find_spec hex
    have hdpos : 0 < d := by omega
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    have hpdle : p ≤ d := Nat.le_of_dvd hdpos hpd
    have hquotdvd : d / p ∣ n := (Nat.div_dvd_of_dvd hpd).trans hd.1
    have hquotlt : d / p < d := Nat.div_lt_self hdpos hp.one_lt
    have hquotY : d / p < Y := Nat.lt_of_not_ge
      (fun h => Nat.find_min hex hquotlt ⟨hquotdvd, h⟩)
    refine ⟨d, hd.1, hd.2, ?_⟩
    by_cases hYp : Y ≤ p
    · have hdp : d ≤ p := Nat.find_min' hex ⟨hpd.trans hd.1, hYp⟩
      have heq : d = p := Nat.le_antisymm hdp hpdle
      exact Or.inr (heq ▸ hp)
    · apply Or.inl
      calc
        d = p * (d / p) := (Nat.mul_div_cancel' hpd).symm
        _ ≤ Y * Y := Nat.mul_le_mul (by omega) (by omega)
        _ = Y ^ 2 := (pow_two Y).symm
  have hgroup (s m n : ℕ) (hm : 2 ≤ m) (hn : 0 < n) (hnY : n ≤ Y ^ s)
      (hbound : ∀ d : ℕ, d ∣ n → d ≤ Y ^ 2 → d.divisors.card ≤ m) :
      n.divisors.card ≤ m ^ s := by
    induction s generalizing n with
    | zero =>
      have hn1 : n = 1 := by
        simpa only [pow_zero] using Nat.le_antisymm hnY hn
      simp [hn1]
    | succ s ih =>
      by_cases hnsmall : n < Y
      · have hnY2 : n ≤ Y ^ 2 := by nlinarith
        exact (hbound n dvd_rfl hnY2).trans
          (le_self_pow₀ (show 1 ≤ m by omega) (Nat.succ_ne_zero s))
      · obtain ⟨d, hdn, hYd, hdcase⟩ := hsmall n (by omega)
        have hdpos : 0 < d := by omega
        have hquotpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) hdpos
        have hprod : d * (n / d) = n := Nat.mul_div_cancel' hdn
        have hquotpow : n / d ≤ Y ^ s := Nat.div_le_of_le_mul (by
          calc
            n ≤ Y * Y ^ s := by simpa only [pow_succ, Nat.mul_comm] using hnY
            _ ≤ d * Y ^ s := Nat.mul_le_mul_right _ hYd)
        have hquot : (n / d).divisors.card ≤ m ^ s :=
          ih (n / d) hquotpos hquotpow (fun e he heY =>
            hbound e (he.trans (Nat.div_dvd_of_dvd hdn)) heY)
        have hdcard : d.divisors.card ≤ m := by
          rcases hdcase with hdsmall | hdprime
          · exact hbound d hdn hdsmall
          · simpa only [hdprime.divisors, Finset.card_pair hdprime.ne_one.symm] using hm
        calc
          n.divisors.card = (d * (n / d)).divisors.card := by rw [hprod]
          _ ≤ d.divisors.card * (n / d).divisors.card := by
            rw [Nat.divisors_mul]
            exact Finset.card_mul_le
          _ ≤ m * m ^ s := Nat.mul_le_mul hdcard hquot
          _ = m ^ (s + 1) := by rw [pow_succ, Nat.mul_comm]
  have hmajorant (n : ℕ) (hn : 0 < n) (hnY : n ≤ Y ^ K) :
      n.divisors.card ^ k ≤
        2 ^ (K * k) * ∑ d ∈ n.divisors.filter (fun d => d ≤ Y ^ 2),
          d.divisors.card ^ (K * k) := by
    let V := n.divisors.filter (fun d => d ≤ Y ^ 2)
    have hone : 1 ∈ V := Finset.mem_filter.mpr
      ⟨Nat.one_mem_divisors.mpr hn.ne', by nlinarith⟩
    let m := V.sup (fun d : ℕ => d.divisors.card)
    have hm : 1 ≤ m := Finset.le_sup_of_le hone (by simp)
    have hfull : n.divisors.card ≤ (2 * m) ^ K :=
      hgroup K (2 * m) n (by omega) hn hnY (by
        intro d hdn hdY
        have hdV : d ∈ V := Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨hdn, hn.ne'⟩, hdY⟩
        exact (Finset.le_sup (f := fun d : ℕ => d.divisors.card) hdV).trans (by omega))
    obtain ⟨d, hd, hmax⟩ := Finset.exists_mem_eq_sup V ⟨1, hone⟩
      (fun d : ℕ => d.divisors.card)
    have hmaxsum : m ^ (K * k) ≤ ∑ e ∈ V, e.divisors.card ^ (K * k) := by
      rw [show m = d.divisors.card from hmax]
      exact Finset.single_le_sum (f := fun e : ℕ => e.divisors.card ^ (K * k))
        (fun _ _ => Nat.zero_le _) hd
    calc
      n.divisors.card ^ k ≤ ((2 * m) ^ K) ^ k := Nat.pow_le_pow_left hfull k
      _ = 2 ^ (K * k) * m ^ (K * k) := by rw [← pow_mul, mul_pow]
      _ ≤ _ := Nat.mul_le_mul_left _ hmaxsum
  have hfilter (n : ℕ) (hn : 0 < n) :
      n.divisors.filter (fun d => d ≤ Y ^ 2) =
        (Finset.Icc 1 (Y ^ 2)).filter (fun d => d ∣ n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hd, _⟩, hdY⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, hdY⟩, hd⟩
    · rintro ⟨⟨_, hdY⟩, hd⟩
      exact ⟨⟨hd, hn.ne'⟩, hdY⟩
  have hcount (b c q v : ℕ) (hbc : b ≤ c) (hq : 0 < q) :
      |({n ∈ Finset.Ico b c | Nat.ModEq q n v}.card : ℝ) -
        ((c : ℝ) - b) / q| ≤ 1 := by
    let s : ℚ := ((c : ℚ) - v) / q
    let t : ℚ := ((b : ℚ) - v) / q
    have hqQ : (0 : ℚ) < q := Nat.cast_pos.mpr hq
    have hts : t ≤ s := by
      dsimp [s, t]
      exact div_le_div_of_nonneg_right
        (sub_le_sub_right (by exact_mod_cast hbc) _) hqQ.le
    have hdiff : 0 ≤ (⌈s⌉ : ℤ) - ⌈t⌉ := sub_nonneg.mpr (Int.ceil_mono hts)
    have hcardZ :
        ({n ∈ Finset.Ico b c | Nat.ModEq q n v}.card : ℤ) =
          (⌈s⌉ : ℤ) - ⌈t⌉ := by
      simpa [s, t, max_eq_left hdiff] using Nat.Ico_filter_modEq_card b c hq v
    have hcardR :
        ({n ∈ Finset.Ico b c | Nat.ModEq q n v}.card : ℝ) =
          (((⌈s⌉ : ℤ) - ⌈t⌉ : ℤ) : ℝ) := by exact_mod_cast hcardZ
    have herr : |((⌈s⌉ : ℚ) - ⌈t⌉) - (s - t)| ≤ 1 := by
      rw [abs_le]
      constructor <;>
        linarith [Int.le_ceil s, Int.ceil_lt_add_one s, Int.le_ceil t, Int.ceil_lt_add_one t]
    have herrR :
        |(((⌈s⌉ : ℤ) - ⌈t⌉ : ℤ) : ℝ) - ((s - t : ℚ) : ℝ)| ≤ 1 := by
      exact_mod_cast herr
    have hst : ((s - t : ℚ) : ℝ) = ((c : ℝ) - b) / q := by
      dsimp [s, t]
      push_cast
      ring
    rw [hcardR, ← hst]
    exact herrR
  have hcrt (b c d q v : ℕ) (hbc : b ≤ c) (hd : 0 < d)
      (hq : 0 < q) (hv : Nat.Coprime v q) :
      (((Finset.Ico b c).filter (fun n => n % q = v % q ∧ d ∣ n)).card : ℝ) ≤
        ((c - b : ℕ) : ℝ) / (d * q : ℕ) + 1 := by
    by_cases hdq : Nat.Coprime d q
    · have hset :
          (Finset.Ico b c).filter (fun n => n % q = v % q ∧ d ∣ n) =
          (Finset.Ico b c).filter (fun n =>
            Nat.ModEq (d * q) n (Nat.chineseRemainder hdq 0 v).val) := by
        ext n
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hn, hmod, hdiv⟩
          exact ⟨hn, Nat.chineseRemainder_modEq_unique hdq
            (Nat.modEq_zero_iff_dvd.mpr hdiv) hmod⟩
        · rintro ⟨hn, hmod⟩
          obtain ⟨hd', hq'⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hdq).mpr hmod
          have hc := (Nat.chineseRemainder hdq 0 v).property
          exact ⟨hn, hq'.trans hc.2, Nat.modEq_zero_iff_dvd.mp (hd'.trans hc.1)⟩
      have herr := (abs_le.mp (hcount b c (d * q)
        (Nat.chineseRemainder hdq 0 v).val hbc (Nat.mul_pos hd hq))).2
      rw [hset, Nat.cast_sub hbc]
      linarith
    · have hempty :
          (Finset.Ico b c).filter (fun n => n % q = v % q ∧ d ∣ n) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro n _ hjoint
        have hncop : Nat.Coprime n q :=
          (show Nat.ModEq q n v from hjoint.1).gcd_eq.trans hv
        exact hdq (Nat.Coprime.of_dvd_left hjoint.2 hncop)
      simp only [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  let Z := Y ^ 2
  have hZ : 1 ≤ Z := one_le_pow₀ (by omega : 1 ≤ Y)
  let e := K * k
  let T := (1 + Real.log (Z : ℝ)) ^ (2 ^ e)
  have hT : 0 ≤ ((c - b : ℕ) : ℝ) / q := by positivity
  have hdouble :
      (∑ d ∈ Finset.Icc 1 Z, (d.divisors.card : ℝ) ^ e *
        (((Finset.Ico b c).filter (fun n => n % q = a % q ∧ d ∣ n)).card : ℝ)) ≤
        (((c - b : ℕ) : ℝ) / q + Z) * T := by
    calc
      _ ≤ ∑ d ∈ Finset.Icc 1 Z, (d.divisors.card : ℝ) ^ e *
          (((c - b : ℕ) : ℝ) / (d * q : ℕ) + 1) := by
        apply Finset.sum_le_sum
        intro d hd
        exact mul_le_mul_of_nonneg_left
          (hcrt b c d q a hbc (Finset.mem_Icc.mp hd).1 hq ha) (by positivity)
      _ = (((c - b : ℕ) : ℝ) / q) *
          (∑ d ∈ Finset.Icc 1 Z, (d.divisors.card : ℝ) ^ e / d) +
            ∑ d ∈ Finset.Icc 1 Z, (d.divisors.card : ℝ) ^ e := by
        simp only [mul_add, mul_one, Finset.sum_add_distrib, Finset.mul_sum, Nat.cast_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro d _
        ring
      _ ≤ (((c - b : ℕ) : ℝ) / q) * T + (Z : ℝ) * T := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left
            (sum_card_divisors_pow_div_le_log_pow e Z) hT
        · refine (sum_card_divisors_pow_le_mul_log_pow e Z).trans ?_
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg Z)
          apply pow_le_pow_right₀
          · exact le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hZ))
          · exact Nat.sub_le _ _
      _ = _ := by ring
  have hswap :
      (∑ n ∈ (Finset.Ico b c).filter (fun n => n % q = a % q),
        ∑ d ∈ n.divisors.filter (fun d => d ≤ Y ^ 2), (d.divisors.card : ℝ) ^ e) =
        ∑ d ∈ Finset.Icc 1 Z, (d.divisors.card : ℝ) ^ e *
          (((Finset.Ico b c).filter (fun n => n % q = a % q ∧ d ∣ n)).card : ℝ) := by
    calc
      _ = ∑ n ∈ (Finset.Ico b c).filter (fun n => n % q = a % q),
          ∑ d ∈ Finset.Icc 1 Z, if d ∣ n then (d.divisors.card : ℝ) ^ e else 0 := by
        apply Finset.sum_congr rfl
        intro n hn
        have hnpos : 0 < n := hb.trans
          (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
        rw [hfilter n hnpos, Finset.sum_filter]
      _ = ∑ d ∈ Finset.Icc 1 Z,
          ∑ n ∈ (Finset.Ico b c).filter (fun n => n % q = a % q),
            if d ∣ n then (d.divisors.card : ℝ) ^ e else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro d _
        rw [← Finset.sum_filter]
        simp only [Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc
    _ ≤ (2 : ℝ) ^ e *
        ∑ n ∈ (Finset.Ico b c).filter (fun n => n % q = a % q),
          ∑ d ∈ n.divisors.filter (fun d => d ≤ Y ^ 2), (d.divisors.card : ℝ) ^ e := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hbn, hnc⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
      have hnpos : 0 < n := hb.trans hbn
      have hnX : n ≤ X := by omega
      exact_mod_cast hmajorant n hnpos (hnX.trans hX)
    _ = (2 : ℝ) ^ e * ∑ d ∈ Finset.Icc 1 Z, (d.divisors.card : ℝ) ^ e *
        (((Finset.Ico b c).filter (fun n => n % q = a % q ∧ d ∣ n)).card : ℝ) := by
      rw [hswap]
    _ ≤ (2 : ℝ) ^ e * ((((c - b : ℕ) : ℝ) / q + Z) * T) :=
      mul_le_mul_of_nonneg_left hdouble (by positivity)
    _ = _ := by dsimp [T, e, Z]; ring

theorem long_progression_card_divisors_pow_bound
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (k : ℕ) (Cscale : ℝ) (hCscale : 1 ≤ Cscale) :
    ∃ P : ℕ, ∃ K : ℝ, 0 < K ∧
      ∀ x : ℝ, Real.exp 1 ≤ x →
      ∀ q a : ℕ, 0 < q → (q : ℝ) ≤ x ^ θ → Nat.Coprime a q →
        (∑ n ∈ (Finset.Icc 1 ⌈Cscale * x⌉₊).filter
            (fun n : ℕ => n % q = a % q), (n.divisors.card : ℝ) ^ k) ≤
          K * x / q * (Real.log x) ^ P := by
  obtain ⟨κ, hκ⟩ := exists_nat_gt (max (3 : ℝ) (2 / (1 - θ)))
  have hκpos : (0 : ℝ) < κ := lt_of_lt_of_le (by positivity) hκ.le
  let α : ℝ := 2 / (κ : ℝ)
  have hαpos : 0 < α := div_pos (by norm_num) hκpos
  have hαgap : α < 1 - θ :=
    (div_lt_comm₀ hκpos (sub_pos.mpr hθ1)).mpr ((le_max_right _ _).trans_lt hκ)
  have hα1 : α ≤ 1 := hαgap.le.trans (sub_le_self 1 hθ0.le)
  let P : ℕ := 2 ^ (κ * k)
  have hCscale0 : 0 < Cscale := zero_lt_one.trans_le hCscale
  let cY : ℝ := 32 * Cscale
  have hcY1 : 1 ≤ cY := by dsimp only [cY]; linarith only [hCscale]
  have hcYpos : 0 < cY := zero_lt_one.trans_le hcY1
  have hlogcY : 0 ≤ Real.log cY := Real.log_nonneg hcY1
  let dY : ℝ := 2 + Real.log cY
  have hdYpos : 0 < dY := add_pos_of_pos_of_nonneg (by norm_num) hlogcY
  let Kraw : ℝ := 34 * Cscale * (2 : ℝ) ^ (κ * k) * dY ^ P
  have hKraw : 0 < Kraw := by dsimp only [Kraw]; positivity
  refine ⟨P, Kraw, hKraw, ?_⟩
  intro x hxexp q a hq hqx ha
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxexp
  have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hxexp
  have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxexp
  have hlogpos : 0 < Real.log x := zero_lt_one.trans_le hlog1
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  let X : ℕ := ⌈Cscale * x⌉₊
  let t : ℝ := (X : ℝ) ^ (1 / (κ : ℝ))
  let Y : ℕ := 2 + ⌈t⌉₊
  have hCx1 : 1 ≤ Cscale * x := one_le_mul_of_one_le_of_one_le hCscale hx1
  have hX1r : (1 : ℝ) ≤ X := hCx1.trans (Nat.le_ceil _)
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hXupper : (X : ℝ) ≤ 2 * Cscale * x := by
    have h := (Nat.ceil_lt_add_one (zero_le_one.trans hCx1)).le
    change (X : ℝ) ≤ Cscale * x + 1 at h
    nlinarith only [h, hCx1]
  have ht1 : 1 ≤ t := Real.one_le_rpow hX1r (by positivity)
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have hY : 2 ≤ Y := by dsimp only [Y]; omega
  have htY : t ≤ (Y : ℝ) := by
    simpa only [Y, Nat.cast_add, Nat.cast_ofNat] using
      (Nat.le_ceil t).trans (le_add_of_nonneg_left zero_le_two)
  have hYupper : (Y : ℝ) ≤ 4 * t := by
    have h := (Nat.ceil_lt_add_one ht0).le
    change ((2 + ⌈t⌉₊ : ℕ) : ℝ) ≤ 4 * t
    push_cast
    linarith only [h, ht1]
  have ht2 : t ^ 2 = (X : ℝ) ^ α := by
    dsimp only [t, α]
    rw [← Real.rpow_mul_natCast hX0]
    congr 1
    ring
  have hXscale : X ≤ Y ^ κ := by
    have h := (Real.rpow_inv_le_iff_of_pos hX0 (Nat.cast_nonneg Y) hκpos).mp
      (by simpa only [t, one_div] using htY)
    rw [Real.rpow_natCast] at h
    exact_mod_cast h
  have hCpow : (2 * Cscale) ^ α ≤ 2 * Cscale := Real.rpow_le_self_of_one_le
    (show (1 : ℝ) ≤ 2 * Cscale by linarith only [hCscale]) hα1
  have hY2 : ((Y ^ 2 : ℕ) : ℝ) ≤ 32 * Cscale * x ^ α := by
    calc
      _ = (Y : ℝ) ^ 2 := by simp only [Nat.cast_pow]
      _ ≤ (4 * t) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hYupper 2
      _ = 16 * (X : ℝ) ^ α := by
        rw [show (4 * t) ^ 2 = 16 * t ^ 2 by ring, ht2]
      _ ≤ 16 * (2 * Cscale * x) ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hX0 hXupper hαpos.le)
          (by norm_num)
      _ = 16 * (2 * Cscale) ^ α * x ^ α := by
        rw [Real.mul_rpow (by positivity) hxpos.le]
        ring
      _ ≤ 16 * (2 * Cscale) * x ^ α :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hCpow (by norm_num))
          (Real.rpow_nonneg hxpos.le _)
      _ = _ := by ring
  have hYsq1 : (1 : ℝ) ≤ (Y ^ 2 : ℕ) := by
    exact_mod_cast (one_le_pow₀ (show 1 ≤ Y by omega) : 1 ≤ Y ^ 2)
  have hYsqpos : (0 : ℝ) < (Y ^ 2 : ℕ) := zero_lt_one.trans_le hYsq1
  have hxα : x ^ α ≤ x := Real.rpow_le_self_of_one_le hx1 hα1
  have hYsmall : ((Y ^ 2 : ℕ) : ℝ) ≤ cY * x :=
    hY2.trans (mul_le_mul_of_nonneg_left hxα hcYpos.le)
  have hlogY0 : 0 ≤ 1 + Real.log (Y ^ 2 : ℕ) :=
    add_nonneg zero_le_one (Real.log_nonneg hYsq1)
  have hlogY : 1 + Real.log (Y ^ 2 : ℕ) ≤ dY * Real.log x := by
    have h := Real.log_le_log hYsqpos hYsmall
    rw [Real.log_mul hcYpos.ne' hxpos.ne'] at h
    dsimp only [dY]
    nlinarith only [h, hlog1, hlogcY,
      mul_nonneg hlogcY (sub_nonneg.mpr hlog1)]
  have hxαq : x ^ α * (q : ℝ) ≤ x := by
    calc
      _ ≤ x ^ α * x ^ θ :=
        mul_le_mul_of_nonneg_left hqx (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (α + θ) := (Real.rpow_add hxpos α θ).symm
      _ ≤ x := Real.rpow_le_self_of_one_le hx1 (by linarith only [hαgap])
  have hxαdiv : x ^ α ≤ x / q := (le_div_iff₀ hqpos).mpr hxαq
  have hYq : ((Y ^ 2 : ℕ) : ℝ) ≤ 32 * Cscale * x / q := by
    calc
      _ ≤ 32 * Cscale * x ^ α := hY2
      _ ≤ 32 * Cscale * (x / q) :=
        mul_le_mul_of_nonneg_left hxαdiv (by positivity)
      _ = _ := by ring
  have hXq : (X : ℝ) / q ≤ 2 * Cscale * x / q :=
    div_le_div_of_nonneg_right hXupper hqpos.le
  have hsize : (X : ℝ) / q + (Y ^ 2 : ℕ) ≤ 34 * Cscale * x / q := by
    calc
      _ ≤ 2 * Cscale * x / q + 32 * Cscale * x / q := add_le_add hXq hYq
      _ = _ := by ring
  have hI : Finset.Ico 1 (X + 1) = Finset.Icc 1 X := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hraw :
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => n % q = a % q),
        (n.divisors.card : ℝ) ^ k) ≤
        (2 : ℝ) ^ (κ * k) * (1 + Real.log (Y ^ 2 : ℕ)) ^ P *
          ((X : ℝ) / q + (Y ^ 2 : ℕ)) := by
    simpa only [hI, Nat.add_sub_cancel] using
      sum_Ico_card_divisors_pow_modEq_le Y κ k X hY hXscale
        1 (X + 1) q a le_rfl (by omega) le_rfl hq ha
  calc
    _ ≤ (2 : ℝ) ^ (κ * k) * (1 + Real.log (Y ^ 2 : ℕ)) ^ P *
        ((X : ℝ) / q + (Y ^ 2 : ℕ)) := hraw
    _ ≤ (2 : ℝ) ^ (κ * k) * (dY * Real.log x) ^ P *
        (34 * Cscale * x / q) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogY0 hlogY P)
          (by positivity)) hsize (by positivity) (by positivity)
    _ = Kraw * x / q * (Real.log x) ^ P := by
      dsimp only [Kraw]
      rw [mul_pow]
      ring

theorem exceptional_smallPrimePart_reciprocal_moment_bound
    (x : ℝ) (hx : Real.exp 1 ≤ x) (J Q : ℕ) :
    (∑ q ∈ (Finset.Icc 1 Q).filter (fun q : ℕ =>
        Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) <
          (smallPrimePart
            ⌊Real.exp ((Real.log x) ^ (1 / 3 : ℝ))⌋₊ q : ℝ)),
      (q.divisors.card : ℝ) ^ J / q) ≤
        Real.exp (-(Real.log 2 * (Real.log x) ^ (1 / 3 : ℝ))) *
          (1 + Real.log (Q : ℝ)) ^ (2 ^ (J + 1)) := by
  classical
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hlog : 0 < Real.log x :=
    zero_lt_one.trans_le ((Real.le_log_iff_exp_le hx0).2 hx)
  let t : ℝ := (Real.log x) ^ (1 / 3 : ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos hlog _
  have ht2 : t ^ 2 = (Real.log x) ^ (2 / 3 : ℝ) := by
    calc
      t ^ 2 = (Real.log x) ^ ((1 / 3 : ℝ) * (2 : ℕ)) :=
        (Real.rpow_mul_natCast hlog.le _ 2).symm
      _ = (Real.log x) ^ (2 / 3 : ℝ) := by norm_num
  let T : Finset ℕ := (Finset.Icc 1 Q).filter (fun q : ℕ =>
    Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) <
      (smallPrimePart ⌊Real.exp t⌋₊ q : ℝ))
  have hweight (q : ℕ) (hq : q ∈ T) :
      (q.divisors.card : ℝ) ^ J / q ≤
        Real.exp (-(Real.log 2 * t)) * ((q.divisors.card : ℝ) ^ (J + 1) / q) := by
    obtain ⟨hqI, hqex⟩ := Finset.mem_filter.mp hq
    have hq0 : q ≠ 0 := by
      have := (Finset.mem_Icc.mp hqI).1
      omega
    let F : Finset ℕ := q.primeFactors.filter (fun p : ℕ => p ≤ ⌊Real.exp t⌋₊)
    have hprod : (smallPrimePart ⌊Real.exp t⌋₊ q : ℝ) ≤
        Real.exp (t * (F.card : ℝ)) := by
      calc
        (smallPrimePart ⌊Real.exp t⌋₊ q : ℝ) =
            ∏ p ∈ F, (p : ℝ) := by
          simp only [smallPrimePart, F, Nat.cast_prod]
        _ ≤ ∏ _p ∈ F, Real.exp t := by
          apply Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg p)
          intro p hp
          exact (Nat.le_floor_iff (Real.exp_pos t).le).mp (Finset.mem_filter.mp hp).2
        _ = Real.exp t ^ F.card := by simp only [Finset.prod_const]
        _ = Real.exp ((F.card : ℝ) * t) := (Real.exp_nat_mul t F.card).symm
        _ = Real.exp (t * (F.card : ℝ)) := by rw [mul_comm (F.card : ℝ) t]
    have hsq : t ^ 2 < t * (F.card : ℝ) := by
      rw [ht2]
      exact Real.exp_lt_exp.mp (hqex.trans_le hprod)
    have htF : t < (F.card : ℝ) :=
      (mul_lt_mul_iff_right₀ ht).mp (by simpa only [pow_two] using hsq)
    have hF : F.card ≤ q.primeFactors.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hdivisorCount : 2 ^ q.primeFactors.card ≤ q.divisors.card := by
      rw [Nat.card_divisors hq0, ← Finset.prod_const]
      apply Finset.prod_le_prod
      intro p hp
      exact Nat.succ_le_succ
        ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hq0
          (Nat.dvd_of_mem_primeFactors hp))
    have htau : Real.exp (Real.log 2 * t) < (q.divisors.card : ℝ) := by
      calc
        Real.exp (Real.log 2 * t) < Real.exp (Real.log 2 * (F.card : ℝ)) :=
          Real.exp_lt_exp.mpr
            (mul_lt_mul_of_pos_left htF (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
        _ = (2 : ℝ) ^ F.card := by
          rw [mul_comm (Real.log 2) (F.card : ℝ), Real.exp_nat_mul,
            Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        _ ≤ (2 : ℝ) ^ q.primeFactors.card :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hF
        _ ≤ (q.divisors.card : ℝ) := by exact_mod_cast hdivisorCount
    have hcancel : Real.exp (-(Real.log 2 * t)) * Real.exp (Real.log 2 * t) = 1 := by
      rw [Real.exp_neg]
      exact inv_mul_cancel₀ (Real.exp_ne_zero _)
    have hone : 1 ≤ Real.exp (-(Real.log 2 * t)) * (q.divisors.card : ℝ) := by
      calc
        1 = Real.exp (-(Real.log 2 * t)) * Real.exp (Real.log 2 * t) := hcancel.symm
        _ ≤ Real.exp (-(Real.log 2 * t)) * (q.divisors.card : ℝ) :=
          mul_le_mul_of_nonneg_left htau.le (Real.exp_pos _).le
    have hpow : (q.divisors.card : ℝ) ^ J ≤
        Real.exp (-(Real.log 2 * t)) * (q.divisors.card : ℝ) ^ (J + 1) := by
      calc
        (q.divisors.card : ℝ) ^ J = 1 * (q.divisors.card : ℝ) ^ J := by rw [one_mul]
        _ ≤ (Real.exp (-(Real.log 2 * t)) * (q.divisors.card : ℝ)) *
            (q.divisors.card : ℝ) ^ J :=
          mul_le_mul_of_nonneg_right hone (pow_nonneg (Nat.cast_nonneg _) _)
        _ = Real.exp (-(Real.log 2 * t)) * (q.divisors.card : ℝ) ^ (J + 1) := by
          rw [pow_succ]
          ring
    simpa only [mul_div_assoc] using
      div_le_div_of_nonneg_right hpow (Nat.cast_nonneg q)
  change (∑ q ∈ T, (q.divisors.card : ℝ) ^ J / q) ≤
    Real.exp (-(Real.log 2 * t)) * (1 + Real.log (Q : ℝ)) ^ (2 ^ (J + 1))
  calc
    (∑ q ∈ T, (q.divisors.card : ℝ) ^ J / q) ≤
        ∑ q ∈ T, Real.exp (-(Real.log 2 * t)) *
          ((q.divisors.card : ℝ) ^ (J + 1) / q) := Finset.sum_le_sum hweight
    _ = Real.exp (-(Real.log 2 * t)) *
        ∑ q ∈ T, (q.divisors.card : ℝ) ^ (J + 1) / q :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-(Real.log 2 * t)) *
        ∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) ^ (J + 1) / q := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro q _hq _hqT
      exact div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg q)
    _ ≤ Real.exp (-(Real.log 2 * t)) *
        (1 + Real.log (Q : ℝ)) ^ (2 ^ (J + 1)) :=
      mul_le_mul_of_nonneg_left (sum_card_divisors_pow_div_le_log_pow (J + 1) Q)
        (Real.exp_pos _).le

end

-- PrimeGaps186.lean 67777 .. 67796
theorem interval_modEq_card_le
    (A : ℤ) (N q : ℕ) (hq : 0 < q) (b : ℤ) :
    (((Finset.Ico A (A + (N : ℤ))).filter
      (fun n => Int.ModEq (q : ℤ) n b)).card : ℝ) ≤ (N : ℝ) / q + 1 := by
  have h := integer_interval_modEq_reindex_count A N q hq b
  have hc := congrArg Complex.re (h.1 (fun _ => 1))
  simp only [Finset.sum_boole, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, Complex.natCast_re] at hc
  have he := h.2.2
  rw [← hc] at he
  have hcard :
      ((Finset.Ico A (A + (N : ℤ))).filter
        (fun n => Int.ModEq (q : ℤ) n b)).card =
      ((Finset.range N).filter
        (fun n : ℕ => Int.ModEq (q : ℤ) (A + (n : ℤ)) b)).card := by
    rw [Int.Ico_eq_finset_map, Finset.filter_map, Finset.card_map]
    simp only [add_sub_cancel_left, Int.toNat_natCast]
    rfl
  rw [hcard]
  linarith [(abs_le.mp he).2]

-- PrimeGaps186.lean 67967 .. 68055
section
open scoped FourierTransform RealInnerProductSpace

theorem reciprocalSquare_nat_tail
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Summable (fun n : ℕ => (b + a * ((n : ℝ) + 1))⁻¹ ^ 2) ∧
      (∑' n : ℕ, (b + a * ((n : ℝ) + 1))⁻¹ ^ 2) ≤ (a * b)⁻¹ := by
  let u : ℕ → ℝ := fun n => (b + a * (n : ℝ))⁻¹
  have hstep (n : ℕ) :
      (b + a * ((n : ℝ) + 1))⁻¹ ^ 2 ≤ a⁻¹ * (u n - u (n + 1)) := by
    have h0 : 0 < b + a * (n : ℝ) := by positivity
    have h1 : 0 < b + a * ((n : ℝ) + 1) := by positivity
    calc
      _ ≤ (b + a * (n : ℝ))⁻¹ * (b + a * ((n : ℝ) + 1))⁻¹ := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ h0 (by nlinarith))
          (inv_nonneg.mpr h1.le)
      _ = _ := by
        dsimp only [u]
        push_cast
        field_simp
        ring
  have hpartial (k : ℕ) :
      (∑ n ∈ Finset.range k, (b + a * ((n : ℝ) + 1))⁻¹ ^ 2) ≤ (a * b)⁻¹ := by
    calc
      _ ≤ ∑ n ∈ Finset.range k, a⁻¹ * (u n - u (n + 1)) :=
        Finset.sum_le_sum fun n _ => hstep n
      _ = a⁻¹ * (u 0 - u k) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub']
      _ ≤ a⁻¹ * u 0 :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (by dsimp [u]; positivity))
          (inv_nonneg.mpr ha.le)
      _ = (a * b)⁻¹ := by simp [u, mul_comm]
  have hs := summable_of_sum_range_le (fun n => sq_nonneg ((b + a * ((n : ℝ) + 1))⁻¹))
    hpartial
  exact ⟨hs, hs.tsum_le_of_sum_range_le hpartial⟩

theorem reciprocalSquare_integer_lattice_bounds
    (a : ℝ) (ha : 0 < a) :
    Summable (fun j : ℤ => (1 + a * |(j : ℝ)|)⁻¹ ^ 2) ∧
      (∑' j : ℤ, (1 + a * |(j : ℝ)|)⁻¹ ^ 2) ≤ 1 + 2 / a ∧
      ∀ J : ℕ,
        (∑' j : ℤ, if (J : ℝ) < |(j : ℝ)|
          then (1 + a * |(j : ℝ)|)⁻¹ ^ 2 else 0) ≤
            2 / (a * (1 + a * (J : ℝ))) := by
  let f : ℤ → ℝ := fun j => (1 + a * |(j : ℝ)|)⁻¹ ^ 2
  let P : ℝ := ∑' n : ℕ, (1 + a * ((n : ℝ) + 1))⁻¹ ^ 2
  have habs (n : ℕ) : |(n : ℝ) + 1| = (n : ℝ) + 1 := abs_of_nonneg (by positivity)
  have hp := reciprocalSquare_nat_tail a 1 ha zero_lt_one
  have hpos : HasSum (fun n : ℕ => f (n + 1)) P := by
    simpa only [f, P, Int.cast_add, Int.cast_natCast, Int.cast_one, habs] using hp.1.hasSum
  have hs := hpos.of_add_one_of_neg_add_one (f := f)
    (hpos.congr_fun fun n => by simp only [f, Int.cast_neg, abs_neg])
  refine ⟨hs.summable, ?_, ?_⟩
  · change (∑' j : ℤ, f j) ≤ _
    rw [hs.tsum_eq]
    simp only [f, Int.cast_zero, abs_zero, mul_zero, add_zero, inv_one, one_pow]
    rw [div_eq_mul_inv]
    linarith [show P ≤ a⁻¹ by simpa only [mul_one] using hp.2]
  · intro J
    let b : ℝ := 1 + a * (J : ℝ)
    let v : ℕ → ℝ := fun n =>
      if J ≤ n then (1 + a * ((n : ℝ) + 1))⁻¹ ^ 2 else 0
    let Q : ℝ := ∑' n : ℕ, (b + a * ((n : ℝ) + 1))⁻¹ ^ 2
    have htail := reciprocalSquare_nat_tail a b ha (by dsimp [b]; positivity)
    have hshift : HasSum (fun n : ℕ => v (n + J)) Q := by
      refine htail.1.hasSum.congr_fun fun n => ?_
      dsimp only [v]
      rw [ite_eq_left (Nat.le_add_left J n)]
      congr 2
      push_cast
      dsimp only [b]
      ring
    have hprefix : ∑ n ∈ Finset.range J, v n = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      simp [v, Nat.not_le.mpr (Finset.mem_range.mp hn)]
    have hv : HasSum v Q := by
      simpa only [hprefix, zero_add] using hshift.sum_range_add
    let g : ℤ → ℝ := fun j =>
      if (J : ℝ) < |(j : ℝ)| then f j else 0
    have hgpos : HasSum (fun n : ℕ => g (n + 1)) Q := by
      refine hv.congr_fun fun n => ?_
      have hcond : ((J : ℝ) < (n : ℝ) + 1) ↔ J ≤ n := by
        exact_mod_cast Nat.lt_succ_iff
      simp only [g, f, v, Int.cast_add, Int.cast_natCast, Int.cast_one, habs, hcond]
    have hgsum := hgpos.of_add_one_of_neg_add_one (f := g)
      (hgpos.congr_fun fun n => by simp only [g, f, Int.cast_neg, abs_neg])
    change (∑' j : ℤ, g j) ≤ _
    rw [hgsum.tsum_eq, show g 0 = 0 by simp [g]]
    simpa only [Q, b, zero_add, add_zero, div_eq_mul_inv, two_mul] using
      add_le_add htail.2 htail.2
end

-- PrimeGaps186.lean 71193 .. 71969
/--
Representatives `0 ≤ b < G` of residue classes coprime to `G`; the set is empty for `G = 0`.
-/
def primitiveResidues (G : ℕ) : Finset ℕ :=
  (Finset.range G).filter (fun b => Nat.Coprime b G)

/--
The mass of the finitely supported complex sequence `f` on `n ≡ a` modulo `r`, restricted to
integers coprime to `q`.
-/
noncomputable def coprimeProgressionMass
    (f : ℕ →₀ ℂ) (q r a : ℕ) : ℂ :=
  ∑ n ∈ f.support,
    if n % r = a % r ∧ Nat.Coprime n q then f n else 0

/--
The mass of `f` on the intersection of the congruences `n ≡ a` modulo `r` and `n ≡ b` modulo
`q`, without a separate coprimality restriction.
-/
noncomputable def mixedProgressionMass
    (f : ℕ →₀ ℂ) (q r a b : ℕ) : ℂ :=
  ∑ n ∈ f.support,
    if n % r = a % r ∧ n % q = b % q then f n else 0

/--
The difference of mixed progression masses for residue classes `b₁` and `b₂` modulo `q`, keeping
the class `a` modulo `r` fixed.
-/
noncomputable def deltaZero
    (f : ℕ →₀ ℂ) (q r a b₁ b₂ : ℕ) : ℂ :=
  mixedProgressionMass f q r a b₁ -
    mixedProgressionMass f q r a b₂

/--
The mass in the class `a` modulo `q * r` minus the average, over reduced classes modulo `q`, of
the `q`-coprime mass in the class `a` modulo `r`.
-/
noncomputable def dispersionTerm
    (f : ℕ →₀ ℂ) (q r a : ℕ) : ℂ :=
  progressionMass f (q * r) a -
    coprimeProgressionMass f q r a / (q.totient : ℂ)

/--
The difference between the `q`-coprime progression average modulo `r` and the global
reduced-residue average modulo `q * r`. Together with the dispersion term, it recovers the full
progression discrepancy.
-/
noncomputable def meanTerm
    (f : ℕ →₀ ℂ) (q r a : ℕ) : ℂ :=
  coprimeProgressionMass f q r a / (q.totient : ℂ) -
    reducedMass f (q * r) / ((q * r).totient : ℂ)

theorem primitiveResidues_card (q : ℕ) :
    (primitiveResidues q).card = q.totient := by
  simpa [primitiveResidues, Nat.coprime_comm] using (Nat.totient_eq_card_coprime q).symm

theorem sum_units_eq_primitiveResidues {q : ℕ} [NeZero q] (F : ℕ → ℂ) :
    (∑ u : (ZMod q)ˣ, F (u : ZMod q).val) =
      ∑ b ∈ primitiveResidues q, F b := by
  classical
  refine Finset.sum_bij (fun u _ => (u : ZMod q).val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u _
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩
  · intro u _ v _ huv
    exact Units.ext (ZMod.val_injective q huv)
  · intro b hb
    obtain ⟨hbq, hcop⟩ := Finset.mem_filter.mp hb
    refine ⟨ZMod.unitOfCoprime b hcop, Finset.mem_univ _, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (Finset.mem_range.mp hbq)]

theorem average_surjective_monoidHom {A B : Type*}
    [Group A] [Group B] [Fintype A] [Fintype B]
    (φ : A →* B) (hφ : Function.Surjective φ) (F : B → ℂ) :
    (∑ a, F (φ a)) / (Fintype.card A : ℂ) =
      (∑ b, F b) / (Fintype.card B : ℂ) := by
  classical
  let k := (Finset.univ.filter (fun a => φ a = 1)).card
  have hfiber (b : B) : (Finset.univ.filter (fun a => φ a = b)).card = k :=
    MonoidHom.card_fiber_eq_of_mem_range φ (hφ b) (hφ 1)
  have hsum (H : B → ℂ) : (∑ a, H (φ a)) = (k : ℂ) * ∑ b, H b := by
    rw [← Finset.sum_fiberwise' Finset.univ φ H]
    simp_rw [Finset.sum_const, hfiber, nsmul_eq_mul]
    rw [Finset.mul_sum]
  have hcard : (Fintype.card A : ℂ) = (k : ℂ) * (Fintype.card B : ℂ) := by
    simpa using hsum (fun _ => 1)
  apply (div_eq_div_iff
    (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := A)))
    (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := B)))).mpr
  rw [hsum, hcard]
  ring

theorem average_primitiveResidues_mod
    {G q : ℕ} (hG : 0 < G) (hqG : q ∣ G) (F : ℕ → ℂ) :
    (∑ b ∈ primitiveResidues G, F (b % q)) / (G.totient : ℂ) =
      (∑ b ∈ primitiveResidues q, F b) / (q.totient : ℂ) := by
  let : NeZero G := ⟨hG.ne'⟩
  let : NeZero q := ⟨(Nat.pos_of_dvd_of_pos hqG hG).ne'⟩
  have h := average_surjective_monoidHom (ZMod.unitsMap hqG)
    (ZMod.unitsMap_surjective hqG) (fun u => F (u : ZMod q).val)
  simpa only [ZMod.unitsMap_val, ZMod.cast_eq_val, ZMod.val_natCast,
    sum_units_eq_primitiveResidues (q := G) (fun b => F (b % q)),
    sum_units_eq_primitiveResidues (q := q) F, ZMod.card_units_eq_totient] using h

theorem fullDiscrepancy_eq_dispersion_add_mean
    (f : ℕ →₀ ℂ) (q r a : ℕ) :
    fullDiscrepancy f (q * r) a =
      dispersionTerm f q r a + meanTerm f q r a := by
  unfold fullDiscrepancy dispersionTerm meanTerm
  ring

theorem mixedProgressionMass_diag (f : ℕ →₀ ℂ)
    {q r : ℕ} (hqr : Nat.Coprime q r) (a : ℕ) :
    mixedProgressionMass f q r a a = progressionMass f (q * r) a := by
  unfold mixedProgressionMass progressionMass
  apply Finset.sum_congr rfl
  intro n _
  have hiff : (n % r = a % r ∧ n % q = a % q) ↔
      n % (q * r) = a % (q * r) := by
    change (Nat.ModEq r n a ∧ Nat.ModEq q n a) ↔ Nat.ModEq (q * r) n a
    rw [and_comm]
    exact Nat.modEq_and_modEq_iff_modEq_mul hqr
  simp only [hiff]

theorem sum_reduced_indicator {q : ℕ} (hq : 0 < q) (n : ℕ) (v : ℂ) :
    (∑ b ∈ primitiveResidues q, if n % q = b % q then v else 0) =
      if Nat.Coprime n q then v else 0 := by
  classical
  have hmem : n % q ∈ primitiveResidues q ↔ Nat.Coprime n q := by
    simp only [primitiveResidues, Finset.mem_filter, Finset.mem_range,
      Nat.mod_lt n hq, true_and, ZMod.coprime_mod_iff_coprime]
  calc
    _ = ∑ b ∈ primitiveResidues q, if n % q = b then v else 0 := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)]
    _ = if n % q ∈ primitiveResidues q then v else 0 :=
      Finset.sum_ite_eq _ _ (fun _ => v)
    _ = _ := by simp only [hmem]

theorem sum_reduced_mixedProgressionMass (f : ℕ →₀ ℂ)
    {q : ℕ} (hq : 0 < q) (r a : ℕ) :
    (∑ b ∈ primitiveResidues q, mixedProgressionMass f q r a b) =
      coprimeProgressionMass f q r a := by
  classical
  unfold mixedProgressionMass coprimeProgressionMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hr : n % r = a % r
  · simpa only [hr, true_and] using sum_reduced_indicator hq n (f n)
  · simp only [hr, false_and, ite_false, Finset.sum_const_zero]

theorem dispersionTerm_eq_global_average
    (f : ℕ →₀ ℂ) {G q r : ℕ}
    (hG : 0 < G) (hqr : Nat.Coprime q r) (hqG : q ∣ G) (a : ℕ) :
    dispersionTerm f q r a =
      (∑ b ∈ primitiveResidues G, deltaZero f q r a a b) /
        (G.totient : ℂ) := by
  have hq := Nat.pos_of_dvd_of_pos hqG hG
  have hphi : (G.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hG).ne'
  have havg : (∑ b ∈ primitiveResidues G, mixedProgressionMass f q r a b) /
      (G.totient : ℂ) = coprimeProgressionMass f q r a / (q.totient : ℂ) := by
    convert average_primitiveResidues_mod hG hqG (mixedProgressionMass f q r a) using 1
    · simp [mixedProgressionMass]
    · rw [sum_reduced_mixedProgressionMass f hq r a]
  calc
    dispersionTerm f q r a = mixedProgressionMass f q r a a -
        (∑ b ∈ primitiveResidues G, mixedProgressionMass f q r a b) /
          (G.totient : ℂ) := by
      rw [mixedProgressionMass_diag f hqr, havg]
      rfl
    _ = _ := by
      simp only [deltaZero, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, primitiveResidues_card, sub_div]
      field_simp [hphi]

theorem sum_norm_dispersion_le_global_average
    (f : ℕ →₀ ℂ) {G : ℕ} (hG : 0 < G)
    (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, Nat.Coprime p.1 p.2 ∧ p.1 ∣ G) (a : ℕ) :
    (∑ p ∈ S, ‖dispersionTerm f p.1 p.2 a‖) ≤
      (∑ b ∈ primitiveResidues G,
        ∑ p ∈ S, ‖deltaZero f p.1 p.2 a a b‖) /
          (G.totient : ℝ) := by
  calc
    _ ≤ ∑ p ∈ S,
        (∑ b ∈ primitiveResidues G, ‖deltaZero f p.1 p.2 a a b‖) /
          (G.totient : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [dispersionTerm_eq_global_average f hG (hS p hp).1 (hS p hp).2 a,
        norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_div, Finset.sum_comm]

/--
Multiplicative convolution of finitely supported complex sequences on `ℕ`, obtained from
multiplication in the monoid algebra. The coefficient at `k` sums `α(m) β(n)` over `m * n = k`.
-/
noncomputable def finiteConvolution (α β : ℕ →₀ ℂ) : ℕ →₀ ℂ :=
  ((MonoidAlgebra.ofCoeff α : MonoidAlgebra ℂ ℕ) *
    (MonoidAlgebra.ofCoeff β : MonoidAlgebra ℂ ℕ)).coeff

/--
The complex-valued indicator that `m` and `n` are both coprime to `q * r` and their product lies
in class `a` modulo `r` and class `b` modulo `q`.
-/
noncomputable def unitMixedKernel (q r a b m n : ℕ) : ℂ :=
  if Nat.Coprime m (q * r) ∧ Nat.Coprime n (q * r) ∧
      (m * n) % r = a % r ∧ (m * n) % q = b % q then 1 else 0

/--
The difference of the two unit-restricted product-congruence indicators for classes `b₁` and
`b₂` modulo `q`, at fixed class `a` modulo `r`.
-/
noncomputable def unitDeltaKernel (q r a b₁ b₂ m n : ℕ) : ℂ :=
  unitMixedKernel q r a b₁ m n - unitMixedKernel q r a b₂ m n

/--
For fixed `r` and `m`, the coefficient-weighted sum over pairs `(q, r) ∈ S` and `n` in the
support of `β` of the unit-restricted congruence difference between `b₁` and `b₂`.
-/
noncomputable def phaseResponse (S : Finset (ℕ × ℕ)) (β : ℕ →₀ ℂ)
    (c : ℕ × ℕ → ℂ) (r a b₁ b₂ m : ℕ) : ℂ :=
  ∑ p ∈ S.filter (fun p => p.2 = r),
    c p * ∑ n ∈ β.support, β n * unitDeltaKernel p.1 r a b₁ b₂ m n

/--
The sum of squared phase-response norms over `m ∈ sm` and second coordinates `r` occurring in
`S`, weighted by `w(m)`. Nonnegativity requires a corresponding assumption on the weights.
-/
noncomputable def dispersionEnergy (sm : Finset ℕ) (w : ℕ → ℝ)
    (S : Finset (ℕ × ℕ)) (β : ℕ →₀ ℂ) (c : ℕ × ℕ → ℂ)
    (a b₁ b₂ : ℕ) : ℝ :=
  ∑ r ∈ S.image Prod.snd, ∑ m ∈ sm,
    w m * ‖phaseResponse S β c r a b₁ b₂ m‖ ^ 2

/--
The elements `m ∈ sm` for which both product-congruence systems hold: `(m, n₁)` at moduli `(q₁,
r)` and `(m, n₂)` at `(q₂, r)`. Each system also requires both factors to be coprime to its
product modulus.
-/
def mixedFiber (sm : Finset ℕ) (q₁ q₂ r a b₁ b₂ n₁ n₂ : ℕ) : Finset ℕ :=
  sm.filter (fun m =>
    Nat.Coprime m (q₁ * r) ∧ Nat.Coprime n₁ (q₁ * r) ∧
    Nat.Coprime m (q₂ * r) ∧ Nat.Coprime n₂ (q₂ * r) ∧
    (m * n₁) % r = a % r ∧ (m * n₁) % q₁ = b₁ % q₁ ∧
    (m * n₂) % r = a % r ∧ (m * n₂) % q₂ = b₂ % q₂)

/--
The sum of real weights `w(m)` over the simultaneous unit-restricted product-congruence fiber
for `(n₁, q₁, b₁)` and `(n₂, q₂, b₂)`.
-/
noncomputable def mixedFiberMass (sm : Finset ℕ) (w : ℕ → ℝ)
    (q₁ q₂ r a b₁ b₂ n₁ n₂ : ℕ) : ℝ :=
  ∑ m ∈ mixedFiber sm q₁ q₂ r a b₁ b₂ n₁ n₂, w m

/--
The conjugate-paired correlation obtained by summing mixed-fiber masses over pairs of moduli
with a common second coordinate and pairs of coefficients of `β`. The first factors are
unstarred and the second factors are conjugated.
-/
noncomputable def mixedCorrelation (sm : Finset ℕ) (w : ℕ → ℝ)
    (S : Finset (ℕ × ℕ)) (β : ℕ →₀ ℂ) (c : ℕ × ℕ → ℂ)
    (a b₁ b₂ : ℕ) : ℂ :=
  ∑ r ∈ S.image Prod.snd,
    ∑ p₁ ∈ S.filter (fun p => p.2 = r),
      ∑ p₂ ∈ S.filter (fun p => p.2 = r),
        c p₁ * star (c p₂) *
          ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
            β n₁ * star (β n₂) *
              (mixedFiberMass sm w p₁.1 p₂.1 r a b₁ b₂ n₁ n₂ : ℂ)

theorem finiteConvolution_pairing (α β : ℕ →₀ ℂ) (K : ℕ → ℂ) :
    (∑ t ∈ (finiteConvolution α β).support, finiteConvolution α β t * K t) =
      ∑ m ∈ α.support, ∑ n ∈ β.support, α m * β n * K (m * n) := by
  change MonoidAlgebra.liftNC (AddMonoidHom.id ℂ) K
    ((MonoidAlgebra.ofCoeff α : MonoidAlgebra ℂ ℕ) * MonoidAlgebra.ofCoeff β) = _
  simp_rw [MonoidAlgebra.mul_def, map_finsuppSum, MonoidAlgebra.liftNC_single,
    AddMonoidHom.id_apply, Finsupp.sum]

theorem mixedProgressionMass_finiteConvolution_eq_unitKernel
    (α β : ℕ →₀ ℂ) (q r a b : ℕ)
    (ha : Nat.Coprime a r) (hb : Nat.Coprime b q) :
    mixedProgressionMass (finiteConvolution α β) q r a b =
      ∑ m ∈ α.support, α m *
        ∑ n ∈ β.support, β n * unitMixedKernel q r a b m n := by
  have hkernel (m n : ℕ) :
      (if (m * n) % r = a % r ∧ (m * n) % q = b % q then (1 : ℂ) else 0) =
        unitMixedKernel q r a b m n := by
    unfold unitMixedKernel
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨hr, hq⟩
      have hp : Nat.Coprime (m * n) (q * r) :=
        Nat.Coprime.mul_right
          ((show Nat.ModEq q (m * n) b from hq).gcd_eq.trans hb)
          ((show Nat.ModEq r (m * n) a from hr).gcd_eq.trans ha)
      exact ⟨hp.coprime_mul_right, hp.coprime_mul_left, hr, hq⟩
    · exact fun h => h.2.2
  simpa only [mixedProgressionMass, hkernel, Finset.mul_sum, mul_assoc,
    mul_ite, mul_one, mul_zero] using
    finiteConvolution_pairing α β
      (fun t => if t % r = a % r ∧ t % q = b % q then (1 : ℂ) else 0)

theorem deltaZero_finiteConvolution_eq_unitKernel
    (α β : ℕ →₀ ℂ) (q r a b₁ b₂ : ℕ)
    (ha : Nat.Coprime a r) (hb₁ : Nat.Coprime b₁ q)
    (hb₂ : Nat.Coprime b₂ q) :
    deltaZero (finiteConvolution α β) q r a b₁ b₂ =
      ∑ m ∈ α.support, α m *
        ∑ n ∈ β.support, β n * unitDeltaKernel q r a b₁ b₂ m n := by
  rw [deltaZero, mixedProgressionMass_finiteConvolution_eq_unitKernel α β q r a b₁ ha hb₁,
    mixedProgressionMass_finiteConvolution_eq_unitKernel α β q r a b₂ ha hb₂]
  simp only [unitDeltaKernel, mul_sub, Finset.sum_sub_distrib]

theorem exists_phases_deltaZero_mass_sq_le
    (α β : ℕ →₀ ℂ) (sm : Finset ℕ) (w : ℕ → ℝ)
    (hsm : α.support ⊆ sm) (hw₀ : ∀ m ∈ sm, 0 ≤ w m)
    (hw₁ : ∀ m ∈ α.support, 1 ≤ w m)
    (G : ℕ) (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, p.1 * p.2 ∣ G)
    (a b₁ b₂ : ℕ) (ha : Nat.Coprime a G)
    (hb₁ : Nat.Coprime b₁ G) (hb₂ : Nat.Coprime b₂ G) :
    ∃ c : ℕ × ℕ → ℂ,
      (∀ p ∈ S, ‖c p‖ = 1) ∧
      ((∑ p ∈ S, ‖deltaZero (finiteConvolution α β) p.1 p.2 a b₁ b₂‖ : ℝ) : ℂ) =
        (∑ r ∈ S.image Prod.snd, ∑ m ∈ α.support,
          α m * phaseResponse S β c r a b₁ b₂ m) ∧
      (∑ p ∈ S, ‖deltaZero (finiteConvolution α β) p.1 p.2 a b₁ b₂‖) ^ 2 ≤
        (((S.image Prod.snd).card : ℝ) * ∑ m ∈ α.support, ‖α m‖ ^ 2) *
          dispersionEnergy sm w S β c a b₁ b₂ := by
  choose c hc using fun p : ℕ × ℕ => Complex.exists_norm_eq_mul_self
    (deltaZero (finiteConvolution α β) p.1 p.2 a b₁ b₂)
  let R := S.image Prod.snd
  have hlinear :
      ((∑ p ∈ S, ‖deltaZero (finiteConvolution α β) p.1 p.2 a b₁ b₂‖ : ℝ) : ℂ) =
        ∑ r ∈ R, ∑ m ∈ α.support, α m * phaseResponse S β c r a b₁ b₂ m := by
    calc
      _ = ∑ p ∈ S, c p * deltaZero (finiteConvolution α β) p.1 p.2 a b₁ b₂ := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun p _ => (hc p).2
      _ = ∑ r ∈ R, ∑ p ∈ S.filter (fun p => p.2 = r),
          c p * deltaZero (finiteConvolution α β) p.1 p.2 a b₁ b₂ :=
        (Finset.sum_fiberwise_of_maps_to (s := S) (t := R) (g := Prod.snd)
          (fun _ => Finset.mem_image_of_mem Prod.snd) _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r _
        calc
          _ = ∑ p ∈ S.filter (fun p => p.2 = r), ∑ m ∈ α.support,
              α m * (c p * ∑ n ∈ β.support, β n * unitDeltaKernel p.1 r a b₁ b₂ m n) := by
            apply Finset.sum_congr rfl
            intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hpS, hpr⟩
            have hpG := hS p hpS
            rw [deltaZero_finiteConvolution_eq_unitKernel α β p.1 p.2 a b₁ b₂
              (ha.of_dvd_right hpG).coprime_mul_left_right
              (hb₁.of_dvd_right hpG).coprime_mul_right_right
              (hb₂.of_dvd_right hpG).coprime_mul_right_right, hpr, Finset.mul_sum]
            simp only [mul_left_comm]
          _ = _ := by
            rw [Finset.sum_comm]
            simp only [phaseResponse, Finset.mul_sum]
  refine ⟨c, fun p _ => (hc p).1, hlinear, ?_⟩
  have hmass : 0 ≤ ∑ p ∈ S,
      ‖deltaZero (finiteConvolution α β) p.1 p.2 a b₁ b₂‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R ×ˢ α.support)
    (fun p => ‖α p.2‖) (fun p => ‖phaseResponse S β c p.1 a b₁ b₂ p.2‖)
  simp only [Finset.sum_product, Finset.sum_const, nsmul_eq_mul] at hcs
  calc
    _ ≤ (∑ r ∈ R, ∑ m ∈ α.support,
        ‖α m‖ * ‖phaseResponse S β c r a b₁ b₂ m‖) ^ 2 := by
      apply pow_le_pow_left₀ hmass
      calc
        _ = ‖∑ r ∈ R, ∑ m ∈ α.support,
            α m * phaseResponse S β c r a b₁ b₂ m‖ := by
          rw [← hlinear, Complex.norm_of_nonneg hmass]
        _ ≤ _ := norm_sum_le_of_le R fun r _ => by
          simpa only [norm_mul] using
            norm_sum_le α.support (fun m => α m * phaseResponse S β c r a b₁ b₂ m)
    _ ≤ _ := by
      refine hcs.trans (mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
      apply Finset.sum_le_sum
      intro r _
      calc
        _ ≤ ∑ m ∈ α.support, w m * ‖phaseResponse S β c r a b₁ b₂ m‖ ^ 2 :=
          Finset.sum_le_sum fun m hm => le_mul_of_one_le_left (sq_nonneg _) (hw₁ m hm)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsm
          (fun m hm _ => mul_nonneg (hw₀ m hm) (sq_nonneg _))

theorem dispersionEnergy_eq_four_mixedCorrelations
    (sm : Finset ℕ) (w : ℕ → ℝ) (S : Finset (ℕ × ℕ))
    (β : ℕ →₀ ℂ) (c : ℕ × ℕ → ℂ) (a b₁ b₂ : ℕ) :
    dispersionEnergy sm w S β c a b₁ b₂ =
      (mixedCorrelation sm w S β c a b₁ b₁ -
        mixedCorrelation sm w S β c a b₁ b₂ -
        mixedCorrelation sm w S β c a b₂ b₁ +
        mixedCorrelation sm w S β c a b₂ b₂).re := by
  let A (b r m : ℕ) : ℂ :=
    ∑ p ∈ S.filter (fun p => p.2 = r),
      c p * ∑ n ∈ β.support, β n * unitMixedKernel p.1 r a b m n
  have hcorr (x y : ℕ) :
      mixedCorrelation sm w S β c a x y =
        ∑ r ∈ S.image Prod.snd, ∑ m ∈ sm,
          (w m : ℂ) * (A x r m * star (A y r m)) := by
    unfold mixedCorrelation mixedFiberMass mixedFiber
    simp_rw [Complex.ofReal_sum, Finset.sum_filter (s := sm), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    simp_rw [Finset.sum_comm (t := sm)]
    apply Finset.sum_congr rfl
    intro m _
    simp only [A, star_sum, star_mul']
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p₂ _
    rw [mul_mul_mul_comm (c p₁) _ (star (c p₂)) _, Finset.sum_mul_sum]
    simp only [Finset.mul_sum, unitMixedKernel]
    apply Finset.sum_congr rfl
    intro n₁ _
    apply Finset.sum_congr rfl
    intro n₂ _
    split_ifs <;> simp_all
    ac_rfl
  simp_rw [hcorr]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  simp only [dispersionEnergy, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro m _
  simp only [phaseResponse, unitDeltaKernel, mul_sub, Finset.sum_sub_distrib]
  calc
    w m * ‖A b₁ r m - A b₂ r m‖ ^ 2 =
        ((w m : ℂ) * ((A b₁ r m - A b₂ r m) *
          star (A b₁ r m - A b₂ r m))).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    _ = _ := by
      congr 1
      rw [star_sub]
      ring

theorem mixedFiber_eq_empty_of_incompatible
    (sm : Finset ℕ) (q₁ q₂ r a b₁ b₂ n₁ n₂ : ℕ)
    (hbad : ¬Nat.ModEq r n₁ n₂ ∨
      ¬Nat.ModEq (Nat.gcd q₁ q₂) (b₁ * n₂) (b₂ * n₁)) :
    mixedFiber sm q₁ q₂ r a b₁ b₂ n₁ n₂ = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro m hm
  rcases Finset.mem_filter.mp hm with ⟨_, hm₁, _, _, _, hr₁, hq₁, hr₂, hq₂⟩
  rcases hbad with hbad | hbad
  · exact hbad (Nat.ModEq.cancel_left_of_coprime
      hm₁.coprime_mul_left_right.symm (hr₁.trans hr₂.symm))
  · apply hbad
    calc
      b₁ * n₂ ≡ (m * n₁) * n₂ [MOD Nat.gcd q₁ q₂] :=
        (Nat.ModEq.of_dvd (Nat.gcd_dvd_left q₁ q₂) hq₁).symm.mul_right n₂
      _ = (m * n₂) * n₁ := by ac_rfl
      _ ≡ b₂ * n₁ [MOD Nat.gcd q₁ q₂] :=
        (Nat.ModEq.of_dvd (Nat.gcd_dvd_right q₁ q₂) hq₂).mul_right n₁

theorem fiberCRT_coprime_lcm {a b c : ℕ}
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) :
    Nat.Coprime a (Nat.lcm b c) :=
  (hab.mul_right hac).of_dvd_right (Nat.lcm_dvd_mul b c)

theorem fiberCRT_inverseResidue_spec {q n b : ℕ} [NeZero q]
    (hn : Nat.Coprime n q) :
    Nat.ModEq q ((((b : ZMod q) * (n : ZMod q)⁻¹).val) * n) b := by
  apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc,
    ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime n q).mpr hn), mul_one]

theorem fiberCRT_coprime_of_mul_modEq {q m n b : ℕ}
    (h : Nat.ModEq q (m * n) b) (hb : Nat.Coprime b q) : Nat.Coprime m q :=
  (show Nat.Coprime (m * n) q from h.gcd_eq.trans hb).coprime_mul_right

theorem mixedFiber_progression_residue_exists_unique
    (q₁ q₂ r a b₁ b₂ n₁ n₂ : ℕ) [NeZero q₁] [NeZero q₂] [NeZero r]
    (hqr₁ : Nat.Coprime q₁ r) (hqr₂ : Nat.Coprime q₂ r)
    (ha : Nat.Coprime a r) (hb₁ : Nat.Coprime b₁ q₁)
    (hb₂ : Nat.Coprime b₂ q₂)
    (hn₁ : Nat.Coprime n₁ (q₁ * r)) (hn₂ : Nat.Coprime n₂ (q₂ * r))
    (hnr : Nat.ModEq r n₁ n₂)
    (hcompat : Nat.ModEq (Nat.gcd q₁ q₂) (b₁ * n₂) (b₂ * n₁)) :
    ∃! c : ℕ, c < r * Nat.lcm q₁ q₂ ∧ Nat.Coprime c (r * Nat.lcm q₁ q₂) ∧
      Nat.ModEq r (c * n₁) a ∧ Nat.ModEq q₁ (c * n₁) b₁ ∧
      Nat.ModEq r (c * n₂) a ∧ Nat.ModEq q₂ (c * n₂) b₂ := by
  have hn₁q : Nat.Coprime n₁ q₁ := hn₁.coprime_mul_right_right
  have hn₁r : Nat.Coprime n₁ r := hn₁.coprime_mul_left_right
  have hn₂q : Nat.Coprime n₂ q₂ := hn₂.coprime_mul_right_right
  let c₁ := ((b₁ : ZMod q₁) * (n₁ : ZMod q₁)⁻¹).val
  let c₂ := ((b₂ : ZMod q₂) * (n₂ : ZMod q₂)⁻¹).val
  let cᵣ := ((a : ZMod r) * (n₁ : ZMod r)⁻¹).val
  have hc₁ : Nat.ModEq q₁ (c₁ * n₁) b₁ :=
    fiberCRT_inverseResidue_spec (b := b₁) hn₁q
  have hc₂ : Nat.ModEq q₂ (c₂ * n₂) b₂ :=
    fiberCRT_inverseResidue_spec (b := b₂) hn₂q
  have hcᵣ : Nat.ModEq r (cᵣ * n₁) a :=
    fiberCRT_inverseResidue_spec (b := a) hn₁r
  have hcg : Nat.ModEq (Nat.gcd q₁ q₂) c₁ c₂ := by
    have hcross : Nat.ModEq (Nat.gcd q₁ q₂)
        ((c₁ * n₁) * n₂) ((c₂ * n₂) * n₁) :=
      ((hc₁.of_dvd (Nat.gcd_dvd_left q₁ q₂)).mul_right n₂).trans
        (hcompat.trans (((hc₂.of_dvd (Nat.gcd_dvd_right q₁ q₂)).mul_right n₁).symm))
    have hng : Nat.Coprime (n₁ * n₂) (Nat.gcd q₁ q₂) :=
      (hn₁q.of_dvd_right (Nat.gcd_dvd_left q₁ q₂)).mul_left
        (hn₂q.of_dvd_right (Nat.gcd_dvd_right q₁ q₂))
    apply Nat.ModEq.cancel_right_of_coprime hng.symm
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hcross
  let t := Nat.chineseRemainder' hcg
  have hrl : Nat.Coprime r (Nat.lcm q₁ q₂) :=
    fiberCRT_coprime_lcm hqr₁.symm hqr₂.symm
  let z := Nat.chineseRemainder hrl cᵣ (t : ℕ)
  have hzlt : (z : ℕ) < r * Nat.lcm q₁ q₂ :=
    Nat.chineseRemainder_lt_mul hrl cᵣ (t : ℕ) (NeZero.ne r)
      (Nat.lcm_ne_zero (NeZero.ne q₁) (NeZero.ne q₂))
  have hzr : Nat.ModEq r ((z : ℕ) * n₁) a :=
    (z.property.1.mul_right n₁).trans hcᵣ
  have hz₁ : Nat.ModEq q₁ ((z : ℕ) * n₁) b₁ :=
    (((z.property.2.of_dvd (Nat.dvd_lcm_left q₁ q₂)).trans t.property.1).mul_right n₁).trans hc₁
  have hz₂ : Nat.ModEq q₂ ((z : ℕ) * n₂) b₂ :=
    (((z.property.2.of_dvd (Nat.dvd_lcm_right q₁ q₂)).trans t.property.2).mul_right n₂).trans hc₂
  have hzrn₂ : Nat.ModEq r ((z : ℕ) * n₂) a :=
    (hnr.symm.mul_left (z : ℕ)).trans hzr
  have hzcop : Nat.Coprime (z : ℕ) (r * Nat.lcm q₁ q₂) :=
    (fiberCRT_coprime_of_mul_modEq hzr ha).mul_right
      (fiberCRT_coprime_lcm (fiberCRT_coprime_of_mul_modEq hz₁ hb₁)
        (fiberCRT_coprime_of_mul_modEq hz₂ hb₂))
  refine ⟨(z : ℕ), ⟨hzlt, hzcop, hzr, hz₁, hzrn₂, hz₂⟩, ?_⟩
  intro d hd
  obtain ⟨hdlt, _, hdr, hd₁, _, hd₂⟩ := hd
  have hdrz : Nat.ModEq r d (z : ℕ) :=
    Nat.ModEq.cancel_right_of_coprime hn₁r.symm (hdr.trans hzr.symm)
  have hd₁z : Nat.ModEq q₁ d (z : ℕ) :=
    Nat.ModEq.cancel_right_of_coprime hn₁q.symm (hd₁.trans hz₁.symm)
  have hd₂z : Nat.ModEq q₂ d (z : ℕ) :=
    Nat.ModEq.cancel_right_of_coprime hn₂q.symm (hd₂.trans hz₂.symm)
  exact ((Nat.modEq_and_modEq_iff_modEq_mul hrl).mp
    ⟨hdrz, Nat.mod_lcm hd₁z hd₂z⟩).eq_of_lt_of_lt hdlt hzlt

theorem mixedFiber_badGuard_zero
    (sm : Finset ℕ) (w : ℕ → ℝ)
    (q₁ q₂ r a b₁ b₂ n₁ n₂ : ℕ)
    (hbad : ¬ (Nat.Coprime n₁ (q₁ * r) ∧
      Nat.Coprime n₂ (q₂ * r) ∧ Nat.ModEq r n₁ n₂ ∧
      Nat.ModEq (Nat.gcd q₁ q₂) (b₁ * n₂) (b₂ * n₁))) :
    mixedFiber sm q₁ q₂ r a b₁ b₂ n₁ n₂ = ∅ ∧
      mixedFiberMass sm w q₁ q₂ r a b₁ b₂ n₁ n₂ = 0 := by
  have he : mixedFiber sm q₁ q₂ r a b₁ b₂ n₁ n₂ = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro m _ hm
    rcases hm with ⟨hm₁, hn₁, _, hn₂, hr₁, hq₁, hr₂, hq₂⟩
    have hr : Nat.ModEq r n₁ n₂ :=
      Nat.ModEq.cancel_left_of_coprime hm₁.coprime_mul_left_right.symm (hr₁.trans hr₂.symm)
    have hq₁' : Nat.ModEq (Nat.gcd q₁ q₂) (m * n₁) b₁ :=
      (show Nat.ModEq q₁ (m * n₁) b₁ from hq₁).of_dvd (Nat.gcd_dvd_left q₁ q₂)
    have hq₂' : Nat.ModEq (Nat.gcd q₁ q₂) (m * n₂) b₂ :=
      (show Nat.ModEq q₂ (m * n₂) b₂ from hq₂).of_dvd (Nat.gcd_dvd_right q₁ q₂)
    have hq : Nat.ModEq (Nat.gcd q₁ q₂) (b₁ * n₂) (b₂ * n₁) := by
      calc
        b₁ * n₂ ≡ (m * n₁) * n₂ [MOD Nat.gcd q₁ q₂] := hq₁'.symm.mul_right n₂
        _ = (m * n₂) * n₁ := by ac_rfl
        _ ≡ b₂ * n₁ [MOD Nat.gcd q₁ q₂] := hq₂'.mul_right n₁
    exact hbad ⟨hn₁, hn₂, hr, hq⟩
  exact ⟨he, by simp [mixedFiberMass, he]⟩

theorem mixedFiberMass_progression_fourier
    (sm : Finset ℕ) (w : ℕ → ℝ)
    (q₁ q₂ r a b₁ b₂ n₁ n₂ : ℕ) [NeZero q₁] [NeZero q₂] [NeZero r]
    (hqr₁ : Nat.Coprime q₁ r) (hqr₂ : Nat.Coprime q₂ r)
    (ha : Nat.Coprime a r) (hb₁ : Nat.Coprime b₁ q₁)
    (hb₂ : Nat.Coprime b₂ q₂)
    (hn₁ : Nat.Coprime n₁ (q₁ * r)) (hn₂ : Nat.Coprime n₂ (q₂ * r))
    (hnr : Nat.ModEq r n₁ n₂) (c : ℕ)
    (hcr : Nat.ModEq r (c * n₁) a)
    (hc₁ : Nat.ModEq q₁ (c * n₁) b₁)
    (hc₂ : Nat.ModEq q₂ (c * n₂) b₂) :
    let Q : ℕ := r * Nat.lcm q₁ q₂
    let _ : NeZero Q := ⟨Nat.mul_ne_zero (NeZero.ne r)
      (Nat.lcm_ne_zero (NeZero.ne q₁) (NeZero.ne q₂))⟩
    let W : ZMod Q → ℂ := fun h =>
      ∑ m ∈ sm, (w m : ℂ) * ZMod.stdAddChar (-((m : ZMod Q) * h))
    (mixedFiber sm q₁ q₂ r a b₁ b₂ n₁ n₂ =
      sm.filter (fun m => Nat.ModEq Q m c)) ∧
    ((mixedFiberMass sm w q₁ q₂ r a b₁ b₂ n₁ n₂ : ℂ) =
      ((Q : ℂ)⁻¹ * ∑ h : ZMod Q,
        W h * ZMod.stdAddChar ((c : ZMod Q) * h))) ∧
    ((mixedFiberMass sm w q₁ q₂ r a b₁ b₂ n₁ n₂ : ℂ) =
      (((Nat.gcd q₁ q₂ : ℂ) / ((r * q₁ * q₂ : ℕ) : ℂ)) *
        (∑ m ∈ sm, (w m : ℂ)) +
      (Q : ℂ)⁻¹ * ∑ h ∈ (Finset.univ : Finset (ZMod Q)).erase 0,
        W h * ZMod.stdAddChar ((c : ZMod Q) * h))) := by
  dsimp only
  let Q : ℕ := r * Nat.lcm q₁ q₂
  let _ : NeZero Q := ⟨Nat.mul_ne_zero (NeZero.ne r)
    (Nat.lcm_ne_zero (NeZero.ne q₁) (NeZero.ne q₂))⟩
  let W : ZMod Q → ℂ := fun h =>
    ∑ m ∈ sm, (w m : ℂ) * ZMod.stdAddChar (-((m : ZMod Q) * h))
  have hcop : Nat.Coprime r (Nat.lcm q₁ q₂) :=
    fiberCRT_coprime_lcm hqr₁.symm hqr₂.symm
  have hn₁r : Nat.Coprime n₁ r := hn₁.coprime_mul_left_right
  have hn₁q : Nat.Coprime n₁ q₁ := hn₁.coprime_mul_right_right
  have hn₂q : Nat.Coprime n₂ q₂ := hn₂.coprime_mul_right_right
  have hfilter : mixedFiber sm q₁ q₂ r a b₁ b₂ n₁ n₂ =
      sm.filter (fun m => Nat.ModEq Q m c) := by
    ext m
    simp only [mixedFiber, Finset.mem_filter]
    constructor
    · rintro ⟨hm, _, _, _, _, hmr, hmq₁, _, hmq₂⟩
      refine ⟨hm, (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ?_⟩
      refine ⟨Nat.ModEq.cancel_right_of_coprime hn₁r.symm (hmr.trans hcr.symm), ?_⟩
      exact Nat.mod_lcm
        (Nat.ModEq.cancel_right_of_coprime hn₁q.symm (hmq₁.trans hc₁.symm))
        (Nat.ModEq.cancel_right_of_coprime hn₂q.symm (hmq₂.trans hc₂.symm))
    · rintro ⟨hm, hmc⟩
      have hmr : Nat.ModEq r m c := hmc.of_dvd (dvd_mul_right r (Nat.lcm q₁ q₂))
      have hmq₁ : Nat.ModEq q₁ m c := hmc.of_dvd
        ((Nat.dvd_lcm_left q₁ q₂).trans (dvd_mul_left (Nat.lcm q₁ q₂) r))
      have hmq₂ : Nat.ModEq q₂ m c := hmc.of_dvd
        ((Nat.dvd_lcm_right q₁ q₂).trans (dvd_mul_left (Nat.lcm q₁ q₂) r))
      have hr₁ : Nat.ModEq r (m * n₁) a := (hmr.mul_right n₁).trans hcr
      have hq₁ : Nat.ModEq q₁ (m * n₁) b₁ := (hmq₁.mul_right n₁).trans hc₁
      have hr₂ : Nat.ModEq r (m * n₂) a := (hnr.symm.mul_left m).trans hr₁
      have hq₂ : Nat.ModEq q₂ (m * n₂) b₂ := (hmq₂.mul_right n₂).trans hc₂
      have hmr' : Nat.Coprime m r := fiberCRT_coprime_of_mul_modEq hr₁ ha
      have hmq₁' : Nat.Coprime m q₁ := fiberCRT_coprime_of_mul_modEq hq₁ hb₁
      have hmq₂' : Nat.Coprime m q₂ := fiberCRT_coprime_of_mul_modEq hq₂ hb₂
      exact ⟨hm, hmq₁'.mul_right hmr', hn₁, hmq₂'.mul_right hmr', hn₂,
        hr₁, hq₁, hr₂, hq₂⟩
  have hQ : (Q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have horth (m : ℕ) :
      (∑ h : ZMod Q, ZMod.stdAddChar (-((m : ZMod Q) * h)) *
        ZMod.stdAddChar ((c : ZMod Q) * h)) =
      if Nat.ModEq Q m c then (Q : ℂ) else 0 := by
    have heq : (c : ZMod Q) - (m : ZMod Q) = 0 ↔ Nat.ModEq Q m c := by
      rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff]
      exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩
    calc
      _ = ∑ h : ZMod Q,
          ZMod.stdAddChar (h * ((c : ZMod Q) - (m : ZMod Q))) := by
        apply Finset.sum_congr rfl
        intro h _
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      _ = _ := by
        rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar Q)]
        simp only [ZMod.card, heq, Nat.cast_ite, Nat.cast_zero]
  have hsum :
      (∑ h : ZMod Q, W h * ZMod.stdAddChar ((c : ZMod Q) * h)) =
      (Q : ℂ) * ∑ m ∈ sm.filter (fun m => Nat.ModEq Q m c), (w m : ℂ) := by
    simp only [W, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      (∑ m ∈ sm, ∑ h : ZMod Q, (w m : ℂ) *
        ZMod.stdAddChar (-((m : ZMod Q) * h)) *
        ZMod.stdAddChar ((c : ZMod Q) * h)) =
          ∑ m ∈ sm, (w m : ℂ) * (if Nat.ModEq Q m c then (Q : ℂ) else 0) := by
        apply Finset.sum_congr rfl
        intro m _
        simp only [mul_assoc]
        rw [← Finset.mul_sum, horth]
      _ = _ := by
        rw [Finset.sum_filter, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        by_cases hm : Nat.ModEq Q m c <;> simp [hm, mul_comm]
  have hfourier : (mixedFiberMass sm w q₁ q₂ r a b₁ b₂ n₁ n₂ : ℂ) =
      (Q : ℂ)⁻¹ * ∑ h : ZMod Q,
        W h * ZMod.stdAddChar ((c : ZMod Q) * h) := by
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ hQ, one_mul]
    simp only [mixedFiberMass, hfilter, Complex.ofReal_sum]
  have hzero : W 0 * ZMod.stdAddChar ((c : ZMod Q) * 0) =
      ∑ m ∈ sm, (w m : ℂ) := by simp [W]
  have hden : ((r * q₁ * q₂ : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne r) (NeZero.ne q₁))
      (NeZero.ne q₂)
  have hmul : (Nat.gcd q₁ q₂ : ℂ) * (Q : ℂ) = ((r * q₁ * q₂ : ℕ) : ℂ) := by
    have hn : Nat.gcd q₁ q₂ * Q = r * q₁ * q₂ := by
      dsimp [Q]
      calc
        Nat.gcd q₁ q₂ * (r * Nat.lcm q₁ q₂) =
            r * (Nat.gcd q₁ q₂ * Nat.lcm q₁ q₂) := by ring
        _ = r * q₁ * q₂ := by rw [Nat.gcd_mul_lcm]; ring
    exact_mod_cast hn
  have hinv : (Q : ℂ)⁻¹ =
      (Nat.gcd q₁ q₂ : ℂ) / ((r * q₁ * q₂ : ℕ) : ℂ) := by
    rw [← hmul, div_mul_eq_div_div,
      div_self (left_ne_zero_of_mul (hmul.trans_ne hden)), one_div]
  refine ⟨hfilter, hfourier, ?_⟩
  change (mixedFiberMass sm w q₁ q₂ r a b₁ b₂ n₁ n₂ : ℂ) =
    (Nat.gcd q₁ q₂ : ℂ) / ((r * q₁ * q₂ : ℕ) : ℂ) *
      (∑ m ∈ sm, (w m : ℂ)) +
    (Q : ℂ)⁻¹ * ∑ h ∈ (Finset.univ : Finset (ZMod Q)).erase 0,
      W h * ZMod.stdAddChar ((c : ZMod Q) * h)
  rw [hfourier, ← Finset.add_sum_erase (Finset.univ : Finset (ZMod Q))
    (fun h => W h * ZMod.stdAddChar ((c : ZMod Q) * h)) (Finset.mem_univ 0)]
  simp only [hzero, mul_add, hinv]

theorem finiteFamily_integer_representative_spec
    (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2) :
    let D : ℕ := ∏ p ∈ S, p.1 * p.2
    let ρ : ℤ → ℕ := fun z => (z % (D : ℤ)).toNat
    0 < D ∧ (∀ z : ℤ, ρ z < D) ∧
    (∀ d : ℕ, d ∣ D →
      (∀ z : ℤ,
        Int.ModEq (d : ℤ) (ρ z : ℤ) z ∧
        (ρ z : ZMod d) = (z : ZMod d) ∧
        Nat.gcd (ρ z) d = Int.gcd z (d : ℤ)) ∧
      (∀ a b₁ b₂ : ℤ,
        Nat.Coprime (ρ a * ρ b₁ * ρ b₂) d ↔
          Int.gcd (a * b₁ * b₂) (d : ℤ) = 1) ∧
      (∀ (b₁ b₂ : ℤ) (n₁ n₂ : ℕ),
        Nat.ModEq d (ρ b₁ * n₂) (ρ b₂ * n₁) ↔
          Int.ModEq (d : ℤ) (b₁ * (n₂ : ℤ)) (b₂ * (n₁ : ℤ)))) := by
  intro D ρ
  have hD : 0 < D := Finset.prod_pos fun p hp =>
    Nat.mul_pos (hS p hp).1 (hS p hp).2
  have hDz : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
  have hrho (z : ℤ) : (ρ z : ℤ) = z % (D : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg z hDz.ne')
  have hlt (z : ℤ) : ρ z < D :=
    (Int.toNat_lt' hD).mpr (Int.emod_lt_of_pos z hDz)
  have hcong (d : ℕ) (hd : d ∣ D) (z : ℤ) :
      Int.ModEq (d : ℤ) (ρ z : ℤ) z := by
    apply Int.ModEq.of_dvd (show (d : ℤ) ∣ (D : ℤ) by exact_mod_cast hd)
    rw [hrho]
    exact Int.mod_modEq z (D : ℤ)
  have hgcd (d : ℕ) (u v : ℤ) (huv : Int.ModEq (d : ℤ) u v) :
      Int.gcd u (d : ℤ) = Int.gcd v (d : ℤ) := by
    rw [← Int.gcd_emod u (d : ℤ), huv, Int.gcd_emod]
  refine ⟨hD, hlt, ?_⟩
  intro d hd
  refine ⟨?_, ?_, ?_⟩
  · intro z
    have hz := hcong d hd z
    refine ⟨hz, ?_, ?_⟩
    · simpa only [Int.cast_natCast] using
        (ZMod.intCast_eq_intCast_iff (ρ z : ℤ) z d).mpr hz
    · rw [← Int.gcd_natCast_natCast (ρ z) d]
      exact hgcd d (ρ z : ℤ) z hz
  · intro a b₁ b₂
    have hp : Int.ModEq (d : ℤ)
        ((ρ a : ℤ) * (ρ b₁ : ℤ) * (ρ b₂ : ℤ)) (a * b₁ * b₂) :=
      ((hcong d hd a).mul (hcong d hd b₁)).mul (hcong d hd b₂)
    have he : Nat.gcd (ρ a * ρ b₁ * ρ b₂) d =
        Int.gcd (a * b₁ * b₂) (d : ℤ) := by
      rw [← Int.gcd_natCast_natCast (ρ a * ρ b₁ * ρ b₂) d]
      apply hgcd
      simpa only [Nat.cast_mul] using hp
    change Nat.gcd (ρ a * ρ b₁ * ρ b₂) d = 1 ↔ _
    rw [he]
  · intro b₁ b₂ n₁ n₂
    have h₁ : Int.ModEq (d : ℤ) ((ρ b₁ : ℤ) * (n₂ : ℤ)) (b₁ * (n₂ : ℤ)) :=
      (hcong d hd b₁).mul_right (n₂ : ℤ)
    have h₂ : Int.ModEq (d : ℤ) ((ρ b₂ : ℤ) * (n₁ : ℤ)) (b₂ * (n₁ : ℤ)) :=
      (hcong d hd b₂).mul_right (n₁ : ℤ)
    constructor
    · intro h
      have hh : Int.ModEq (d : ℤ) ((ρ b₁ : ℤ) * (n₂ : ℤ))
          ((ρ b₂ : ℤ) * (n₁ : ℤ)) := by
        simpa only [Nat.cast_mul] using (Int.natCast_modEq_iff.mpr h)
      exact h₁.symm.trans (hh.trans h₂)
    · intro h
      apply Int.natCast_modEq_iff.mp
      simpa only [Nat.cast_mul] using h₁.trans (h.trans h₂.symm)

-- PrimeGaps186.lean 72874 .. 72934
theorem natCast_add_one_le_geometric {b : ℝ} (hb : 1 < b) (k : ℕ) :
    (k : ℝ) + 1 ≤ (1 + (b - 1)⁻¹) * b ^ k := by
  calc
    (k : ℝ) + 1 ≤ b ^ k / (b - 1) + b ^ k :=
      add_le_add (Nat.cast_le_pow_div_sub hb k) (one_le_pow₀ hb.le)
    _ = _ := by ring

theorem exists_card_divisors_bound {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 →
      (n.divisors.card : ℝ) ≤ C * Real.rpow (n : ℝ) epsilon := by
  classical
  let eta : ℝ := epsilon / 2
  have heta : 0 < eta := by dsimp [eta]; positivity
  let b : ℝ := Real.rpow 2 eta
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) heta
  let c : ℝ := 1 + (b - 1)⁻¹
  have hc : 1 ≤ c := by
    dsimp [c]
    exact le_add_of_nonneg_right (inv_nonneg.mpr (sub_nonneg.mpr hb.le))
  obtain ⟨C, hC, hCbound⟩ :=
    exists_primeFactors_power_bound hc heta
  refine ⟨C, hC, ?_⟩
  intro n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hprime (p : ℕ) (hp : p ∈ n.primeFactors) (k : ℕ) :
      (k : ℝ) + 1 ≤ c * Real.rpow ((p : ℝ) ^ k) eta := by
    have hp2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hb_le : b ≤ Real.rpow (p : ℝ) eta :=
      Real.rpow_le_rpow (by norm_num) hp2 heta.le
    calc
      (k : ℝ) + 1 ≤ c * b ^ k := natCast_add_one_le_geometric hb k
      _ ≤ c * (Real.rpow (p : ℝ) eta) ^ k := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb_le k)
          (zero_le_one.trans hc)
      _ = _ := by
        simp only [Real.rpow_eq_pow]
        rw [Real.rpow_pow_comm (Nat.cast_nonneg p)]
  have hprod : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  calc
    (n.divisors.card : ℝ) =
        ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      exact_mod_cast Nat.card_divisors hn
    _ ≤ ∏ p ∈ n.primeFactors,
        c * Real.rpow ((p : ℝ) ^ n.factorization p) eta := by
      apply Finset.prod_le_prod₀ (fun p _ => by positivity)
      intro p hp
      exact hprime p hp _
    _ = c ^ n.primeFactors.card * Real.rpow (n : ℝ) eta := by
      simp only [Real.rpow_eq_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_const,
        Real.finsetProd_rpow _ _ (fun p _ => pow_nonneg (Nat.cast_nonneg p) _), hprod]
    _ ≤ (C * Real.rpow (n : ℝ) eta) * Real.rpow (n : ℝ) eta :=
      mul_le_mul_of_nonneg_right (hCbound n hn) (Real.rpow_nonneg hn0.le _)
    _ = C * Real.rpow (n : ℝ) epsilon := by
      simp only [Real.rpow_eq_pow]
      rw [mul_assoc, ← Real.rpow_add hn0]
      congr 2
      dsimp [eta]
      ring

-- PrimeGaps186.lean 72936 .. 72959
theorem exists_divisorPower_bound (D : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 →
      (n.divisors.card : ℝ) ^ D ≤ C * Real.rpow (n : ℝ) epsilon := by
  let eta : ℝ := epsilon / ((D : ℝ) + 1)
  have hden : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have heta : 0 < eta := div_pos hepsilon hden
  obtain ⟨C, hC, hbound⟩ := exists_card_divisors_bound heta
  refine ⟨C ^ D, pow_pos hC _, ?_⟩
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hexp : eta * (D : ℝ) ≤ epsilon := by
    have heq : eta * ((D : ℝ) + 1) = epsilon := by
      dsimp [eta]
      exact div_mul_cancel₀ _ hden.ne'
    nlinarith
  calc
    (n.divisors.card : ℝ) ^ D ≤ (C * Real.rpow (n : ℝ) eta) ^ D :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hbound n hn) D
    _ = C ^ D * Real.rpow (n : ℝ) (eta * (D : ℝ)) := by
      simp only [Real.rpow_eq_pow]
      rw [mul_pow, Real.rpow_mul_natCast (by positivity)]
    _ ≤ C ^ D * Real.rpow (n : ℝ) epsilon :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 hexp) (pow_nonneg hC.le _)

-- PrimeGaps186.lean 73447 .. 73582
open Classical in
theorem mixedFiberMass_diagonal_divisor_majorant
    (sm : Finset ℕ) (w : ℕ → ℝ) (β : ℕ →₀ ℂ)
    (M N d : ℕ) (B W : ℝ) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (hsm : sm ⊆ Finset.Icc 1 M)
    (hβsupport : β.support ⊆ Finset.Icc 1 N)
    (hβ : ∀ n ∈ β.support,
      ‖β n‖ ≤ B * ((Nat.divisors n).card : ℝ) ^ d)
    (hw : ∀ m ∈ sm, |w m| ≤ W)
    (q₁ q₂ r a b₁ b₂ : ℕ) :
    ‖∑ n ∈ β.support,
        β n * star (β n) * (mixedFiberMass sm w q₁ q₂ r a b₁ b₂ n n : ℂ)‖ ≤
      B ^ 2 * W *
        ∑ s ∈ Finset.Icc 1 (M * N),
          if Nat.Coprime s (q₁ * r) ∧ Nat.Coprime s (q₂ * r) ∧
              s % r = a % r ∧ s % q₁ = b₁ % q₁ ∧ s % q₂ = b₂ % q₂
          then ((Nat.divisors s).card : ℝ) ^ (2 * d + 1) else 0 := by
  let D : Finset (Σ _ : ℕ, ℕ) :=
    β.support.sigma fun n => mixedFiber sm q₁ q₂ r a b₁ b₂ n n
  let T : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.Icc 1 (M * N)).sigma Nat.divisors
  let e : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun z => ⟨z.2 * z.1, z.1⟩
  let g : (Σ _ : ℕ, ℕ) → ℝ := fun z =>
    if Nat.Coprime z.1 (q₁ * r) ∧ Nat.Coprime z.1 (q₂ * r) ∧
        z.1 % r = a % r ∧ z.1 % q₁ = b₁ % q₁ ∧ z.1 % q₂ = b₂ % q₂
    then ((Nat.divisors z.1).card : ℝ) ^ (2 * d) else 0
  have hbounds (z : Σ _ : ℕ, ℕ) (hz : z ∈ D) :
      1 ≤ z.1 ∧ z.1 ≤ N ∧ 1 ≤ z.2 ∧ z.2 ≤ M := by
    have hn := Finset.mem_Icc.mp (hβsupport (Finset.mem_sigma.mp hz).1)
    have hm := Finset.mem_Icc.mp
      (hsm (Finset.mem_filter.mp (Finset.mem_sigma.mp hz).2).1)
    exact ⟨hn.1, hn.2, hm.1, hm.2⟩
  have he : Set.InjOn e D := by
    intro z hz z' _ h
    have hn : z.1 = z'.1 := congrArg (fun v : Σ _ : ℕ, ℕ => v.2) h
    have hp : z.2 * z.1 = z'.2 * z'.1 := congrArg Sigma.fst h
    have hm : z.2 = z'.2 :=
      Nat.mul_right_cancel (hbounds z hz).1 (by simpa only [← hn] using hp)
    exact Sigma.ext hn (heq_of_eq hm)
  have heT : D.image e ⊆ T := by
    apply Finset.image_subset_iff.mpr
    intro z hz
    rcases hbounds z hz with ⟨hn, hnN, hm, hmM⟩
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hm hn, Nat.mul_le_mul hmM hnN⟩,
        Nat.mem_divisors.mpr ⟨Nat.dvd_mul_left _ _, (Nat.mul_pos hm hn).ne'⟩⟩
  have hmajor (z : Σ _ : ℕ, ℕ) (hz : z ∈ D) :
      ((Nat.divisors z.1).card : ℝ) ^ (2 * d) ≤ g (e z) := by
    rcases (Finset.mem_filter.mp (Finset.mem_sigma.mp hz).2).2 with
      ⟨h₁, h₂, h₃, h₄, hr, hq₁, _, hq₂⟩
    have hmask : Nat.Coprime (z.2 * z.1) (q₁ * r) ∧
        Nat.Coprime (z.2 * z.1) (q₂ * r) ∧
        (z.2 * z.1) % r = a % r ∧ (z.2 * z.1) % q₁ = b₁ % q₁ ∧
        (z.2 * z.1) % q₂ = b₂ % q₂ :=
      ⟨h₁.mul_left h₂, h₃.mul_left h₄, hr, hq₁, hq₂⟩
    dsimp only [g, e]
    rw [ite_eq_left hmask]
    exact_mod_cast Nat.pow_le_pow_left
      (Finset.card_le_card (Nat.divisors_subset_of_dvd
        (Nat.mul_pos (hbounds z hz).2.2.1 (hbounds z hz).1).ne'
        (Nat.dvd_mul_left z.1 z.2))) (2 * d)
  have hsum : (∑ z ∈ D, ((Nat.divisors z.1).card : ℝ) ^ (2 * d)) ≤
      ∑ z ∈ T, g z := by
    apply Finset.sum_le_sum_of_injOn e he heT hmajor
    intro z _ _
    dsimp only [g]
    split_ifs <;> positivity
  have htarget : (∑ z ∈ T, g z) =
      ∑ s ∈ Finset.Icc 1 (M * N),
        if Nat.Coprime s (q₁ * r) ∧ Nat.Coprime s (q₂ * r) ∧
            s % r = a % r ∧ s % q₁ = b₁ % q₁ ∧ s % q₂ = b₂ % q₂
        then ((Nat.divisors s).card : ℝ) ^ (2 * d + 1) else 0 := by
    simp only [T, Finset.sum_sigma, g, Finset.sum_const, nsmul_eq_mul,
      mul_ite_zero, pow_succ']
  have hcoef (n : ℕ) (hn : n ∈ β.support) :
      ‖β n‖ ^ 2 ≤ B ^ 2 * ((Nat.divisors n).card : ℝ) ^ (2 * d) := by
    simpa only [mul_pow, ← pow_mul'] using
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (pow_nonneg (Nat.cast_nonneg _) _))).2
        (hβ n hn)
  calc
    ‖∑ n ∈ β.support,
        β n * star (β n) * (mixedFiberMass sm w q₁ q₂ r a b₁ b₂ n n : ℂ)‖ ≤
        ∑ n ∈ β.support, ∑ m ∈ mixedFiber sm q₁ q₂ r a b₁ b₂ n n,
          B ^ 2 * W * ((Nat.divisors n).card : ℝ) ^ (2 * d) := by
      apply norm_sum_le_of_le
      intro n hn
      rw [mixedFiberMass, Complex.ofReal_sum, Finset.mul_sum]
      apply norm_sum_le_of_le
      intro m hm
      calc
        ‖β n * star (β n) * (w m : ℂ)‖ = ‖β n‖ ^ 2 * |w m| := by
          simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, pow_two]
        _ ≤ (B ^ 2 * ((Nat.divisors n).card : ℝ) ^ (2 * d)) * W :=
          mul_le_mul (hcoef n hn) (hw m (Finset.mem_filter.mp hm).1) (abs_nonneg _)
            (mul_nonneg (sq_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
        _ = B ^ 2 * W * ((Nat.divisors n).card : ℝ) ^ (2 * d) := by ring
    _ = B ^ 2 * W * ∑ z ∈ D, ((Nat.divisors z.1).card : ℝ) ^ (2 * d) := by
      simp only [D, Finset.sum_sigma, Finset.mul_sum]
    _ ≤ B ^ 2 * W * ∑ z ∈ T, g z :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg (sq_nonneg _) hW)
    _ = _ := by rw [htarget]

open Classical in
theorem diagonal_product_indicator_card_le
    (X q₁ q₂ r a b₁ b₂ : ℕ)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hr : 0 < r)
    (hcop₁ : Nat.Coprime q₁ r) (hcop₂ : Nat.Coprime q₂ r) :
    (((Finset.Icc 1 X).filter (fun s =>
      Nat.Coprime s (q₁ * r) ∧ Nat.Coprime s (q₂ * r) ∧
        s % r = a % r ∧ s % q₁ = b₁ % q₁ ∧ s % q₂ = b₂ % q₂)).card : ℝ) ≤
      (X : ℝ) / ((r * Nat.lcm q₁ q₂ : ℕ) : ℝ) + 1 := by
  let P := r * Nat.lcm q₁ q₂
  let T := (Finset.Icc 1 X).filter (fun s =>
    Nat.Coprime s (q₁ * r) ∧ Nat.Coprime s (q₂ * r) ∧
      s % r = a % r ∧ s % q₁ = b₁ % q₁ ∧ s % q₂ = b₂ % q₂)
  have hcop : Nat.Coprime r (Nat.lcm q₁ q₂) :=
    (hcop₁.symm.mul_right hcop₂.symm).of_dvd_right (Nat.lcm_dvd_mul q₁ q₂)
  have hcard : T.card ≤ X / P + 1 := by
    rw [← Finset.card_range (X / P + 1)]
    apply Finset.card_le_card_of_injOn (fun s : ℕ => s / P)
    · intro s hs
      exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul
        ((Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2.trans_lt
          (Nat.lt_mul_div_succ X (Nat.mul_pos hr (Nat.lcm_pos hq₁ hq₂)))))
    · intro s hs t ht he
      apply Nat.ext_div_modEq he
      have hs' := (Finset.mem_filter.mp hs).2
      have ht' := (Finset.mem_filter.mp ht).2
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
        ⟨hs'.2.2.1.trans ht'.2.2.1.symm,
          Nat.mod_lcm (hs'.2.2.2.1.trans ht'.2.2.2.1.symm)
            (hs'.2.2.2.2.trans ht'.2.2.2.2.symm)⟩
  change (T.card : ℝ) ≤ (X : ℝ) / (P : ℝ) + 1
  calc
    _ ≤ ((X / P : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    _ ≤ _ := add_le_add_left Nat.cast_div_le 1

-- PrimeGaps186.lean 75885 .. 76150
theorem affine_congruence_card_le
    (q L : ℕ) (hq : 0 < q) (a c : ℤ) (hc : IsCoprime c (q : ℤ)) :
    (((Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
      (fun ℓ => Int.ModEq (q : ℤ) (a + c * ℓ) 0)).card : ℝ) ≤
      2 * (1 + (L : ℝ) / (q : ℝ)) := by
  let S := (Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
    (fun ℓ => Int.ModEq (q : ℤ) (a + c * ℓ) 0)
  change (S.card : ℝ) ≤ _
  by_cases hS : S.Nonempty
  · obtain ⟨ℓ₀, hℓ₀⟩ := hS
    have hsub : S ⊆ (Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
        (fun ℓ => Int.ModEq (q : ℤ) ℓ ℓ₀) := by
      intro ℓ hℓ
      have hm := (Finset.mem_filter.mp hℓ).2
      have hm₀ := (Finset.mem_filter.mp hℓ₀).2
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hℓ).1, ?_⟩
      have hd := (hm.trans hm₀.symm).dvd
      have heq : a + c * ℓ₀ - (a + c * ℓ) = c * (ℓ₀ - ℓ) := by ring
      rw [heq] at hd
      exact Int.modEq_iff_dvd.mpr (hc.symm.dvd_of_dvd_mul_left hd)
    have hcount := interval_modEq_card_le (-(L : ℤ)) (2 * L + 1) q hq ℓ₀
    have hend : -(L : ℤ) + ((2 * L + 1 : ℕ) : ℤ) = (L : ℤ) + 1 := by omega
    rw [hend, Finset.Ico_add_one_right_eq_Icc] at hcount
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hi : (1 : ℝ) / q ≤ 1 := (div_le_one hqR).mpr hq1
    calc
      (S.card : ℝ) ≤
          (((Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
            (fun ℓ => Int.ModEq (q : ℤ) ℓ ℓ₀)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      _ ≤ ((2 * L + 1 : ℕ) : ℝ) / q + 1 := hcount
      _ = 2 * ((L : ℝ) / q) + ((1 : ℝ) / q + 1) := by push_cast; ring
      _ ≤ 2 * (1 + (L : ℝ) / q) := by linarith
  · have hzero : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    rw [hzero, Finset.card_empty, Nat.cast_zero]
    positivity

theorem primitive_shifted_coefficient_moment_le
    (β : ℤ →₀ ℂ) (q L : ℕ) (hq : 0 < q)
    (b₁ b₂ r : ℤ) (hprim : Int.gcd (b₁ * b₂ * r) (q : ℤ) = 1)
    (C : ℤ → ℤ → ℝ)
    (hC0 : ∀ n ℓ, 0 ≤ C n ℓ)
    (hC1 : ∀ n ℓ, C n ℓ ≤
      if Int.ModEq (q : ℤ) (b₁ * (n + ℓ * r)) (b₂ * n) then 1 else 0) :
    (∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      ∑ n ∈ β.support.filter (fun n => n + ℓ * r ∈ β.support),
        ‖β n‖ * ‖β (n + ℓ * r)‖ * C n ℓ) ≤
      2 * (1 + (L : ℝ) / (q : ℝ)) * ∑ n ∈ β.support, ‖β n‖ ^ 2 := by
  let I := Finset.Icc (-(L : ℤ)) (L : ℤ)
  let B : ℝ := 2 * (1 + (L : ℝ) / q)
  let E : ℝ := ∑ n ∈ β.support, ‖β n‖ ^ 2
  have hp : IsCoprime (b₁ * b₂ * r) (q : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr hprim
  have hb₁ : IsCoprime (b₁ * r) (q : ℤ) :=
    hp.of_mul_left_left.of_mul_left_left.mul_left hp.of_mul_left_right
  have hb₂ : IsCoprime (b₂ * r) (q : ℤ) :=
    hp.of_mul_left_left.of_mul_left_right.mul_left hp.of_mul_left_right
  have hmod (n ℓ : ℤ) :
      Int.ModEq (q : ℤ) (b₁ * (n + ℓ * r)) (b₂ * n) ↔
        Int.ModEq (q : ℤ) ((b₁ - b₂) * n + (b₁ * r) * ℓ) 0 := by
    rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
    have heq : b₂ * n - b₁ * (n + ℓ * r) =
        0 - ((b₁ - b₂) * n + (b₁ * r) * ℓ) := by ring
    rw [heq]
  have hbound (c : ℤ) (hc : IsCoprime c (q : ℤ)) :
      (∑ ℓ ∈ I, ∑ n ∈ β.support,
        if Int.ModEq (q : ℤ) ((b₁ - b₂) * n + c * ℓ) 0
        then ‖β n‖ ^ 2 else 0) ≤ B * E := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ n ∈ β.support,
          (((I.filter (fun ℓ =>
            Int.ModEq (q : ℤ) ((b₁ - b₂) * n + c * ℓ) 0)).card : ℝ) *
              ‖β n‖ ^ 2) := by
        apply Finset.sum_congr rfl
        intro n _
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ β.support, B * ‖β n‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro n _
        exact mul_le_mul_of_nonneg_right
          (affine_congruence_card_le q L hq ((b₁ - b₂) * n) c hc) (sq_nonneg _)
      _ = B * E := (Finset.mul_sum _ _ _).symm
  have hfirst :
      (∑ ℓ ∈ I,
        ∑ n ∈ β.support.filter (fun n => n + ℓ * r ∈ β.support),
          if Int.ModEq (q : ℤ) (b₁ * (n + ℓ * r)) (b₂ * n)
          then ‖β n‖ ^ 2 else 0) ≤ B * E := by
    calc
      _ ≤ ∑ ℓ ∈ I, ∑ n ∈ β.support,
          if Int.ModEq (q : ℤ) (b₁ * (n + ℓ * r)) (b₂ * n)
          then ‖β n‖ ^ 2 else 0 := by
        apply Finset.sum_le_sum
        intro ℓ _
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro n _ _
        split_ifs <;> positivity
      _ = ∑ ℓ ∈ I, ∑ n ∈ β.support,
          if Int.ModEq (q : ℤ) ((b₁ - b₂) * n + (b₁ * r) * ℓ) 0
          then ‖β n‖ ^ 2 else 0 := by simp_rw [hmod]
      _ ≤ B * E := hbound (b₁ * r) hb₁
  have hshift (ℓ : ℤ) :
      (∑ n ∈ β.support.filter (fun n => n + ℓ * r ∈ β.support),
        if Int.ModEq (q : ℤ) (b₁ * (n + ℓ * r)) (b₂ * n)
        then ‖β (n + ℓ * r)‖ ^ 2 else 0) =
      ∑ m ∈ β.support.filter (fun m => m - ℓ * r ∈ β.support),
        if Int.ModEq (q : ℤ) ((b₁ - b₂) * m + (b₂ * r) * ℓ) 0
        then ‖β m‖ ^ 2 else 0 := by
    refine Finset.sum_equiv (Equiv.addRight (ℓ * r)) ?_ ?_
    · intro n
      simp only [Equiv.coe_addRight, Finset.mem_filter, add_sub_cancel_right, and_comm]
    · intro n _
      have heq : (b₁ - b₂) * (n + ℓ * r) + (b₂ * r) * ℓ =
          (b₁ - b₂) * n + (b₁ * r) * ℓ := by ring
      simp only [Equiv.coe_addRight, heq, hmod]
  have hsecond :
      (∑ ℓ ∈ I,
        ∑ n ∈ β.support.filter (fun n => n + ℓ * r ∈ β.support),
          if Int.ModEq (q : ℤ) (b₁ * (n + ℓ * r)) (b₂ * n)
          then ‖β (n + ℓ * r)‖ ^ 2 else 0) ≤ B * E := by
    simp_rw [hshift]
    calc
      _ ≤ ∑ ℓ ∈ I, ∑ m ∈ β.support,
          if Int.ModEq (q : ℤ) ((b₁ - b₂) * m + (b₂ * r) * ℓ) 0
          then ‖β m‖ ^ 2 else 0 := by
        apply Finset.sum_le_sum
        intro ℓ _
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro m _ _
        split_ifs <;> positivity
      _ ≤ B * E := hbound (b₂ * r) hb₂
  have hterm (n ℓ : ℤ) :
      2 * (‖β n‖ * ‖β (n + ℓ * r)‖ * C n ℓ) ≤
        (if Int.ModEq (q : ℤ) (b₁ * (n + ℓ * r)) (b₂ * n)
          then ‖β n‖ ^ 2 else 0) +
        (if Int.ModEq (q : ℤ) (b₁ * (n + ℓ * r)) (b₂ * n)
          then ‖β (n + ℓ * r)‖ ^ 2 else 0) := by
    by_cases hm : Int.ModEq (q : ℤ) (b₁ * (n + ℓ * r)) (b₂ * n)
    · have hC : C n ℓ ≤ 1 := by simpa only [hm, ite_true] using hC1 n ℓ
      have hmul := mul_le_mul_of_nonneg_left hC
        (mul_nonneg (norm_nonneg (β n)) (norm_nonneg (β (n + ℓ * r))))
      simp only [hm, ite_true]
      nlinarith [two_mul_le_add_sq ‖β n‖ ‖β (n + ℓ * r)‖]
    · have hC : C n ℓ = 0 := le_antisymm
        (by simpa only [hm, ite_false] using hC1 n ℓ) (hC0 n ℓ)
      simp only [hm, ite_false, hC, mul_zero, add_zero, le_refl]
  have htotal := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ I) =>
    Finset.sum_le_sum fun n
        (_ : n ∈ β.support.filter (fun n => n + ℓ * r ∈ β.support)) =>
      hterm n ℓ
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at htotal
  change _ ≤ B * E
  linarith

theorem harmonic_shift_factor_sum_le
    (D Q : ℕ) (hD : 2 ≤ D) (L : ℝ) (hL : 0 ≤ L) :
    (∑ q ∈ Finset.Icc D Q,
      (q : ℝ)⁻¹ * (1 + L / (q : ℝ))) ≤
      1 + Real.log (Q : ℝ) + L / ((D - 1 : ℕ) : ℝ) := by
  have hharm : (∑ q ∈ Finset.Icc D Q, (q : ℝ)⁻¹) ≤
      1 + Real.log (Q : ℝ) := by
    calc
      _ ≤ ∑ q ∈ Finset.Icc 1 Q, (q : ℝ)⁻¹ := by
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_left (by omega : 1 ≤ D))
          (fun q _ _ => inv_nonneg.mpr (Nat.cast_nonneg q))
      _ ≤ 1 + Real.log (Q : ℝ) := by
        simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
          Rat.cast_natCast] using harmonic_le_one_add_log Q
  have htail : (∑ q ∈ Finset.Icc D Q, ((q : ℝ) ^ 2)⁻¹) ≤
      ((D - 1 : ℕ) : ℝ)⁻¹ := by
    by_cases hDQ : D ≤ Q
    · simpa only [← Finset.Icc_add_one_left_eq_Ioc,
        Nat.sub_add_cancel (by omega : 1 ≤ D)] using
          (sum_Ioc_inv_sq_le_sub (α := ℝ)
            (k := D - 1) (n := Q) (by omega) (by omega)).trans
              (sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg Q)))
    · rw [Finset.Icc_eq_empty_of_lt (Nat.lt_of_not_ge hDQ), Finset.sum_empty]
      exact inv_nonneg.mpr (Nat.cast_nonneg (D - 1))
  calc
    _ = (∑ q ∈ Finset.Icc D Q, (q : ℝ)⁻¹) +
        L * (∑ q ∈ Finset.Icc D Q, ((q : ℝ) ^ 2)⁻¹) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q _
      simp only [div_eq_mul_inv, ← inv_pow]
      ring
    _ ≤ (1 + Real.log (Q : ℝ)) + L * ((D - 1 : ℕ) : ℝ)⁻¹ :=
      add_le_add hharm (mul_le_mul_of_nonneg_left htail hL)
    _ = _ := by rw [div_eq_mul_inv]

theorem initial_zero_frequency_uniform_log_saving
    (A C ε K η : ℝ) (hε : 0 < ε) (hK : 0 ≤ K) (hη : 0 < η) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ N R : ℝ,
      0 < N → 0 ≤ R → R ≤ K * x ^ (-2 * ε) * N →
      (Real.log x) ^ C *
          (R / N + (Real.exp ((Real.log x) ^ (1 / 3 : ℝ)))⁻¹) ≤
        η * (Real.log x) ^ (-A) := by
  have htwoε : 0 < 2 * ε := by positivity
  have hpoly : Filter.Tendsto
      (fun x : ℝ => (Real.log x) ^ (A + C) / x ^ (2 * ε))
      Filter.atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (A + C) htwoε).tendsto_div_nhds_zero
  have hpolyK : Filter.Tendsto
      (fun x : ℝ => (Real.log x) ^ (A + C) * (K * x ^ (-2 * ε)))
      Filter.atTop (𝓝 0) := by
    have hscaled : Filter.Tendsto
        (fun x : ℝ => K * ((Real.log x) ^ (A + C) / x ^ (2 * ε)))
        Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using hpoly.const_mul K
    refine Filter.Tendsto.congr' ?_ hscaled
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    rw [show -2 * ε = -(2 * ε) by ring, Real.rpow_neg hx.le (2 * ε),
      div_eq_mul_inv]
    ring
  have hroot : Filter.Tendsto
      (fun x : ℝ => (Real.log x) ^ (1 / 3 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      Real.tendsto_log_atTop
  have hexpBase :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (3 * (A + C)) 1 zero_lt_one).comp hroot
  have hexp : Filter.Tendsto
      (fun x : ℝ => (Real.log x) ^ (A + C) *
        (Real.exp ((Real.log x) ^ (1 / 3 : ℝ)))⁻¹)
      Filter.atTop (𝓝 0) := by
    refine Filter.Tendsto.congr' ?_ hexpBase
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul (Real.log_pos hx).le,
      show (1 / 3 : ℝ) * (3 * (A + C)) = A + C by ring]
    simp only [neg_one_mul, Real.exp_neg]
  have henv : Filter.Tendsto
      (fun x : ℝ => (Real.log x) ^ (A + C) *
        (K * x ^ (-2 * ε) + (Real.exp ((Real.log x) ^ (1 / 3 : ℝ)))⁻¹))
      Filter.atTop (𝓝 0) := by
    simpa only [mul_add, zero_add] using hpolyK.add hexp
  filter_upwards [henv.eventually_le_const hη,
    Filter.eventually_gt_atTop (1 : ℝ)] with x hsmallx hx
  intro N R hN _ hRange
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hratio : R / N ≤ K * x ^ (-2 * ε) :=
    (div_le_iff₀ hN).mpr hRange
  have hbudget0 : 0 ≤ K * x ^ (-2 * ε) +
      (Real.exp ((Real.log x) ^ (1 / 3 : ℝ)))⁻¹ :=
    add_nonneg
      (mul_nonneg hK (Real.rpow_nonneg (zero_lt_one.trans hx).le _))
      (inv_nonneg.mpr (Real.exp_pos _).le)
  calc
    (Real.log x) ^ C *
        (R / N + (Real.exp ((Real.log x) ^ (1 / 3 : ℝ)))⁻¹) ≤
        (Real.log x) ^ C *
          (K * x ^ (-2 * ε) + (Real.exp ((Real.log x) ^ (1 / 3 : ℝ)))⁻¹) := by
      simpa only [mul_comm] using
        mul_le_mul (add_le_add hratio le_rfl)
          (le_refl ((Real.log x) ^ C))
          (Real.rpow_nonneg hlog.le C) hbudget0
    _ = ((Real.log x) ^ (A + C) *
          (K * x ^ (-2 * ε) + (Real.exp ((Real.log x) ^ (1 / 3 : ℝ)))⁻¹)) *
        (Real.log x) ^ (-A) := by
      rw [mul_right_comm, ← Real.rpow_add hlog,
        show A + C + -A = C by ring]
    _ ≤ η * (Real.log x) ^ (-A) :=
      mul_le_mul_of_nonneg_right hsmallx (Real.rpow_nonneg hlog.le _)

-- PrimeGaps186.lean 76194 .. 76310
/--
The frequency-`h` contribution obtained by multiplying the negative-frequency transform of `w`
on `sm` by the positive-frequency character sum over the mixed fiber. The normalization is `1 /
Q`, where `Q = r * lcm q₁ q₂`; the value is zero when `Q = 0`.
-/
noncomputable def mixedFiberFourierCoefficient (sm : Finset ℕ) (w : ℕ → ℝ)
    (q₁ q₂ r a b₁ b₂ n₁ n₂ h : ℕ) : ℂ :=
  let Q : ℕ := r * Nat.lcm q₁ q₂
  if hQ : Q = 0 then 0 else
    let _ : NeZero Q := ⟨hQ⟩
    (Q : ℂ)⁻¹ *
      (∑ m ∈ sm, (w m : ℂ) *
        ZMod.stdAddChar (-((m : ZMod Q) * (h : ZMod Q)))) *
      ∑ t ∈ mixedFiber (Finset.range Q) q₁ q₂ r a b₁ b₂ n₁ n₂,
        ZMod.stdAddChar ((t : ZMod Q) * (h : ZMod Q))

/--
The zero-frequency contribution from distinct support indices of `β` and pairs of moduli with a
common second component and nontrivial gcd of their first components. The coefficient weights
are `c p₁ * star (c p₂)` and `β n₁ * star (β n₂)`.
-/
noncomputable def noncoprimeOffDiagonalZeroMode (sm : Finset ℕ) (w : ℕ → ℝ)
    (S : Finset (ℕ × ℕ)) (β : ℕ →₀ ℂ) (c : ℕ × ℕ → ℂ)
    (a b₁ b₂ : ℕ) : ℂ :=
  ∑ r ∈ S.image Prod.snd,
    ∑ p₁ ∈ S.filter (fun p => p.2 = r),
      ∑ p₂ ∈ S.filter (fun p => p.2 = r ∧ 1 < Nat.gcd p₁.1 p.1),
        c p₁ * star (c p₂) *
          ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support.filter (fun n₂ => n₁ ≠ n₂),
            β n₁ * star (β n₂) *
              mixedFiberFourierCoefficient sm w p₁.1 p₂.1 r a b₁ b₂ n₁ n₂ 0

theorem sum_zmod_eq_sum_range_natCast (Q : ℕ) [NeZero Q] (f : ZMod Q → ℂ) :
    (∑ h : ZMod Q, f h) = ∑ h ∈ Finset.range Q, f (h : ZMod Q) := by
  classical
  cases Q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ Q =>
      have hsum := Fin.sum_univ_eq_sum_range (fun h : ℕ => f (h : ZMod (Q + 1))) (Q + 1)
      change (∑ h : ZMod (Q + 1), f (h.val : ZMod (Q + 1))) = _ at hsum
      simpa only [ZMod.natCast_zmod_val] using hsum

theorem mixedFiberFourierCoefficient_zero_and_sum
    (sm : Finset ℕ) (w : ℕ → ℝ)
    (q₁ q₂ r a b₁ b₂ n₁ n₂ : ℕ)
    [NeZero q₁] [NeZero q₂] [NeZero r]
    (hqr₁ : Nat.Coprime q₁ r) (hqr₂ : Nat.Coprime q₂ r)
    (ha : Nat.Coprime a r) (hb₁ : Nat.Coprime b₁ q₁)
    (hb₂ : Nat.Coprime b₂ q₂) :
    (mixedFiberFourierCoefficient sm w q₁ q₂ r a b₁ b₂ n₁ n₂ 0 =
      if Nat.Coprime n₁ (q₁ * r) ∧ Nat.Coprime n₂ (q₂ * r) ∧
          Nat.ModEq r n₁ n₂ ∧
          Nat.ModEq (Nat.gcd q₁ q₂) (b₁ * n₂) (b₂ * n₁)
      then (∑ m ∈ sm, (w m : ℂ)) / ((r * Nat.lcm q₁ q₂ : ℕ) : ℂ)
      else 0) ∧
    ((mixedFiberMass sm w q₁ q₂ r a b₁ b₂ n₁ n₂ : ℂ) =
      ∑ h ∈ Finset.range (r * Nat.lcm q₁ q₂),
        mixedFiberFourierCoefficient sm w q₁ q₂ r a b₁ b₂ n₁ n₂ h) := by
  classical
  let Q : ℕ := r * Nat.lcm q₁ q₂
  have hQ : Q ≠ 0 := Nat.mul_ne_zero (NeZero.ne r)
    (Nat.lcm_ne_zero (NeZero.ne q₁) (NeZero.ne q₂))
  let _ : NeZero Q := ⟨hQ⟩
  by_cases hg : Nat.Coprime n₁ (q₁ * r) ∧ Nat.Coprime n₂ (q₂ * r) ∧
      Nat.ModEq r n₁ n₂ ∧
      Nat.ModEq (Nat.gcd q₁ q₂) (b₁ * n₂) (b₂ * n₁)
  · have hn₁ := hg.1
    have hn₂ := hg.2.1
    have hnr := hg.2.2.1
    have hcompat := hg.2.2.2
    obtain ⟨t, ⟨ht, _, hcr, hc₁, _, hc₂⟩, _⟩ :=
      mixedFiber_progression_residue_exists_unique q₁ q₂ r a b₁ b₂ n₁ n₂
        hqr₁ hqr₂ ha hb₁ hb₂ hn₁ hn₂ hnr hcompat
    have hsingle : mixedFiber (Finset.range Q) q₁ q₂ r a b₁ b₂ n₁ n₂ = {t} := by
      rw [(mixedFiberMass_progression_fourier (Finset.range Q) w q₁ q₂ r a b₁ b₂
        n₁ n₂ hqr₁ hqr₂ ha hb₁ hb₂ hn₁ hn₂ hnr t hcr hc₁ hc₂).1]
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hm, hmt⟩
        exact hmt.eq_of_lt_of_lt hm ht
      · rintro rfl
        exact ⟨ht, rfl⟩
    have hcoef (h : ℕ) :
        mixedFiberFourierCoefficient sm w q₁ q₂ r a b₁ b₂ n₁ n₂ h =
          (Q : ℂ)⁻¹ *
            (∑ m ∈ sm, (w m : ℂ) *
              ZMod.stdAddChar (-((m : ZMod Q) * (h : ZMod Q)))) *
            ZMod.stdAddChar ((t : ZMod Q) * (h : ZMod Q)) := by
      dsimp only [Q] at hQ hsingle ⊢
      simp only [mixedFiberFourierCoefficient, dite_eq_right hQ, hsingle,
        Finset.sum_singleton]
    refine ⟨?_, ?_⟩
    · rw [ite_eq_left hg, hcoef]
      simp [Q, div_eq_mul_inv, mul_comm]
    · have hf := (mixedFiberMass_progression_fourier sm w q₁ q₂ r a b₁ b₂
          n₁ n₂ hqr₁ hqr₂ ha hb₁ hb₂ hn₁ hn₂ hnr t hcr hc₁ hc₂).2.1
      change (mixedFiberMass sm w q₁ q₂ r a b₁ b₂ n₁ n₂ : ℂ) =
        (Q : ℂ)⁻¹ * ∑ h : ZMod Q,
          (∑ m ∈ sm, (w m : ℂ) * ZMod.stdAddChar (-((m : ZMod Q) * h))) *
            ZMod.stdAddChar ((t : ZMod Q) * h) at hf
      rw [hf, sum_zmod_eq_sum_range_natCast, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      rw [hcoef]
      simp only [mul_assoc]
  · have he := (mixedFiber_badGuard_zero (Finset.range Q) w
        q₁ q₂ r a b₁ b₂ n₁ n₂ hg).1
    have hz (h : ℕ) :
        mixedFiberFourierCoefficient sm w q₁ q₂ r a b₁ b₂ n₁ n₂ h = 0 := by
      dsimp only [Q] at hQ he ⊢
      simp only [mixedFiberFourierCoefficient, dite_eq_right hQ, he, Finset.sum_empty,
        mul_zero]
    refine ⟨?_, ?_⟩
    · simp only [hz, ite_eq_right hg]
    · rw [(mixedFiber_badGuard_zero sm w q₁ q₂ r a b₁ b₂ n₁ n₂ hg).2]
      simp only [Complex.ofReal_zero, hz, Finset.sum_const_zero]

-- PrimeGaps186.lean 76422 .. 77147
theorem congruence_pair_moment_le_l2
    (β : ℕ →₀ ℂ) (A N R r g b₁ b₂ : ℕ)
    (hR : 0 < R) (hRr : R ≤ r) (hg : 0 < g)
    (hβ : β.support ⊆ Finset.Icc A (A + N))
    (hprim : Nat.Coprime (b₁ * b₂ * r) g) :
    (∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
      if Nat.ModEq r n₁ n₂ ∧ Nat.ModEq g (b₁ * n₂) (b₂ * n₁)
      then ‖β n₁‖ * ‖β n₂‖ else 0) ≤
      2 * (1 + ((N / R : ℕ) : ℝ) / (g : ℝ)) *
        ∑ n ∈ β.support, ‖β n‖ ^ 2 := by
  classical
  let γ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
  let I := Finset.Icc (-((N / R : ℕ) : ℤ)) ((N / R : ℕ) : ℤ)
  let S := (γ.support ×ˢ γ.support).filter fun p =>
    Int.ModEq (r : ℤ) p.1 p.2 ∧
      Int.ModEq (g : ℤ) ((b₁ : ℤ) * p.2) ((b₂ : ℤ) * p.1)
  let e : ℤ × ℤ → ℤ × ℤ := fun p => ((p.2 - p.1) / (r : ℤ), p.1)
  let T := (I ×ˢ γ.support).filter fun p =>
    p.2 + p.1 * (r : ℤ) ∈ γ.support
  let C : ℤ → ℤ → ℝ := fun n ℓ =>
    if Int.ModEq (g : ℤ) ((b₁ : ℤ) * (n + ℓ * (r : ℤ))) ((b₂ : ℤ) * n)
    then 1 else 0
  have hsupport (n : ℤ) (hn : n ∈ γ.support) :
      (A : ℤ) ≤ n ∧ n ≤ (A : ℤ) + (N : ℤ) := by
    change n ∈ β.support.map (Nat.castEmbedding : ℕ ↪ ℤ) at hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hn
    have hm' := Finset.mem_Icc.mp (hβ hm)
    simp only [Nat.castEmbedding_apply]
    constructor
    · exact_mod_cast hm'.1
    · exact_mod_cast hm'.2
  have hshift (p : ℤ × ℤ) (hp : p ∈ S) :
      p.1 + (e p).1 * (r : ℤ) = p.2 := by
    have hd : (r : ℤ) ∣ p.2 - p.1 := (Finset.mem_filter.mp hp).2.1.dvd
    dsimp [e]
    rw [Int.ediv_mul_cancel hd]
    ring
  have hradius (p : ℤ × ℤ) (hp : p ∈ S) : (e p).1 ∈ I := by
    have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hn₁ := hsupport p.1 hp'.1
    have hn₂ := hsupport p.2 hp'.2
    have hdiff : |p.2 - p.1| ≤ (N : ℤ) :=
      abs_le.mpr ⟨by omega, by omega⟩
    have hdiffNat : (p.2 - p.1).natAbs ≤ N := by
      have hcast : ((p.2 - p.1).natAbs : ℤ) ≤ (N : ℤ) := by
        simpa only [Int.natCast_natAbs] using hdiff
      exact_mod_cast hcast
    have hmul : (e p).1 * (r : ℤ) = p.2 - p.1 := by
      have hs := hshift p hp
      omega
    have hmulNat : (e p).1.natAbs * r ≤ N := by
      have heq := congrArg Int.natAbs hmul
      rw [Int.natAbs_mul, Int.natAbs_natCast] at heq
      rw [heq]
      exact hdiffNat
    have hL : (e p).1.natAbs ≤ N / R :=
      (Nat.le_div_iff_mul_le hR).mpr
        ((Nat.mul_le_mul_left (e p).1.natAbs hRr).trans hmulNat)
    have habs : |(e p).1| ≤ ((N / R : ℕ) : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hL
    exact Finset.mem_Icc.mpr (abs_le.mp habs)
  have hsum :
      (∑ p ∈ S, ‖γ p.1‖ * ‖γ p.2‖) ≤
        ∑ p ∈ T,
          ‖γ p.2‖ * ‖γ (p.2 + p.1 * (r : ℤ))‖ * C p.2 p.1 := by
    refine Finset.sum_le_sum_of_injOn e ?_ ?_ ?_ ?_
    · intro p hp q hq heq
      have hn : p.1 = q.1 := congrArg Prod.snd heq
      have hℓ : (e p).1 = (e q).1 := congrArg Prod.fst heq
      refine Prod.ext hn ?_
      calc
        p.2 = p.1 + (e p).1 * (r : ℤ) := (hshift p hp).symm
        _ = q.1 + (e q).1 * (r : ℤ) := by rw [hn, hℓ]
        _ = q.2 := hshift q hq
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hradius p hp, hp'.1⟩, ?_⟩
      change p.1 + (e p).1 * (r : ℤ) ∈ γ.support
      rw [hshift p hp]
      exact hp'.2
    · intro p hp
      have hm := (Finset.mem_filter.mp hp).2.2
      change ‖γ p.1‖ * ‖γ p.2‖ ≤
        ‖γ p.1‖ * ‖γ (p.1 + (e p).1 * (r : ℤ))‖ * C p.1 (e p).1
      dsimp [C]
      rw [hshift p hp]
      simp only [hm, ite_true, mul_one, le_refl]
    · intro p _ _
      dsimp [C]
      split_ifs <;> positivity
  have hprimZ : Int.gcd ((b₁ : ℤ) * (b₂ : ℤ) * (r : ℤ)) (g : ℤ) = 1 := by
    simpa only [← Nat.cast_mul, Int.gcd_natCast_natCast] using hprim.gcd_eq_one
  have hmoment := primitive_shifted_coefficient_moment_le γ g (N / R) hg
    (b₁ : ℤ) (b₂ : ℤ) (r : ℤ) hprimZ C
    (by intro n ℓ; dsimp [C]; split_ifs <;> norm_num)
    (by intro n ℓ; exact le_rfl)
  calc
    (∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
        if Nat.ModEq r n₁ n₂ ∧ Nat.ModEq g (b₁ * n₂) (b₂ * n₁)
        then ‖β n₁‖ * ‖β n₂‖ else 0) =
        ∑ p ∈ S, ‖γ p.1‖ * ‖γ p.2‖ := by
      simp only [S, Finset.sum_filter, Finset.sum_product, γ,
        Finsupp.support_embDomain, Finset.sum_map, Finsupp.embDomain_apply_self]
      simp only [Nat.castEmbedding_apply, ← Nat.cast_mul, Int.natCast_modEq_iff]
    _ ≤ ∑ p ∈ T,
        ‖γ p.2‖ * ‖γ (p.2 + p.1 * (r : ℤ))‖ * C p.2 p.1 := hsum
    _ = ∑ ℓ ∈ I,
        ∑ n ∈ γ.support.filter (fun n => n + ℓ * (r : ℤ) ∈ γ.support),
          ‖γ n‖ * ‖γ (n + ℓ * (r : ℤ))‖ * C n ℓ := by
      simp only [T, Finset.sum_filter, Finset.sum_product]
    _ ≤ 2 * (1 + ((N / R : ℕ) : ℝ) / (g : ℝ)) *
        ∑ n ∈ γ.support, ‖γ n‖ ^ 2 := hmoment
    _ = 2 * (1 + ((N / R : ℕ) : ℝ) / (g : ℝ)) *
        ∑ n ∈ β.support, ‖β n‖ ^ 2 := by
      simp only [γ, Finsupp.support_embDomain, Finset.sum_map,
        Finsupp.embDomain_apply_self]

theorem mixedFiberFourierCoefficient_offDiagonal_zero_norm_le
    (sm : Finset ℕ) (w : ℕ → ℝ) (β : ℕ →₀ ℂ)
    (A N R q₁ q₂ r a b₁ b₂ : ℕ) (hR : 0 < R) (hRr : R ≤ r)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hqr₁ : Nat.Coprime q₁ r) (hqr₂ : Nat.Coprime q₂ r)
    (ha : Nat.Coprime a r) (hb₁ : Nat.Coprime b₁ q₁) (hb₂ : Nat.Coprime b₂ q₂)
    (hβ : β.support ⊆ Finset.Icc A (A + N)) :
    ‖∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support.filter (fun n₂ => n₁ ≠ n₂),
      β n₁ * star (β n₂) *
        mixedFiberFourierCoefficient sm w q₁ q₂ r a b₁ b₂ n₁ n₂ 0‖ ≤
      (2 * |∑ m ∈ sm, w m| * (∑ n ∈ β.support, ‖β n‖ ^ 2)) *
        (r : ℝ)⁻¹ * (Nat.lcm q₁ q₂ : ℝ)⁻¹ *
          (1 + ((N / R : ℕ) : ℝ) / (Nat.gcd q₁ q₂ : ℝ)) := by
  classical
  have hr : 0 < r := hR.trans_le hRr
  let : NeZero q₁ := ⟨hq₁.ne'⟩
  let : NeZero q₂ := ⟨hq₂.ne'⟩
  let : NeZero r := ⟨hr.ne'⟩
  let W : ℝ := |∑ m ∈ sm, w m|
  let V : ℕ → ℕ → ℝ := fun n₁ n₂ =>
    if Nat.ModEq r n₁ n₂ ∧
      Nat.ModEq (Nat.gcd q₁ q₂) (b₁ * n₂) (b₂ * n₁)
    then ‖β n₁‖ * ‖β n₂‖ else 0
  have hV (n₁ n₂ : ℕ) : 0 ≤ V n₁ n₂ := by
    dsimp [V]
    split_ifs <;> positivity
  have hW : 0 ≤ W := abs_nonneg _
  have hterm (n₁ n₂ : ℕ) :
      ‖β n₁ * star (β n₂) *
          mixedFiberFourierCoefficient sm w q₁ q₂ r a b₁ b₂ n₁ n₂ 0‖ ≤
        W * ((r * Nat.lcm q₁ q₂ : ℕ) : ℝ)⁻¹ * V n₁ n₂ := by
    rw [(mixedFiberFourierCoefficient_zero_and_sum sm w q₁ q₂ r a b₁ b₂ n₁ n₂
      hqr₁ hqr₂ ha hb₁ hb₂).1]
    split_ifs with hg
    · have hp := hg.2.2
      simp only [V, hp, norm_mul, norm_star, norm_div,
        ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast]
      dsimp [W]
      rw [div_eq_mul_inv]
      exact le_of_eq (by ring)
    · simp only [mul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg hW (inv_nonneg.mpr (Nat.cast_nonneg _))) (hV _ _)
  have hprim : Nat.Coprime (b₁ * b₂ * r) (Nat.gcd q₁ q₂) :=
    ((Nat.Coprime.of_dvd_right (Nat.gcd_dvd_left q₁ q₂) hb₁).mul_left
      (Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right q₁ q₂) hb₂)).mul_left
        (Nat.Coprime.of_dvd_right (Nat.gcd_dvd_left q₁ q₂) hqr₁.symm)
  have hmoment := congruence_pair_moment_le_l2 β A N R r (Nat.gcd q₁ q₂) b₁ b₂
    hR hRr (Nat.gcd_pos_of_pos_left q₂ hq₁) hβ hprim
  calc
    _ ≤ ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support.filter (fun n₂ => n₁ ≠ n₂),
        ‖β n₁ * star (β n₂) *
          mixedFiberFourierCoefficient sm w q₁ q₂ r a b₁ b₂ n₁ n₂ 0‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support.filter (fun n₂ => n₁ ≠ n₂),
        W * ((r * Nat.lcm q₁ q₂ : ℕ) : ℝ)⁻¹ * V n₁ n₂ :=
      Finset.sum_le_sum fun n₁ _ => Finset.sum_le_sum fun n₂ _ => hterm n₁ n₂
    _ ≤ ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
        W * ((r * Nat.lcm q₁ q₂ : ℕ) : ℝ)⁻¹ * V n₁ n₂ := by
      apply Finset.sum_le_sum
      intro n₁ _
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun n₂ _ _ => mul_nonneg
          (mul_nonneg hW (inv_nonneg.mpr (Nat.cast_nonneg _))) (hV n₁ n₂))
    _ = W * ((r * Nat.lcm q₁ q₂ : ℕ) : ℝ)⁻¹ *
        (∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support, V n₁ n₂) := by
      simp only [Finset.mul_sum]
    _ ≤ W * ((r * Nat.lcm q₁ q₂ : ℕ) : ℝ)⁻¹ *
        (2 * (1 + ((N / R : ℕ) : ℝ) / (Nat.gcd q₁ q₂ : ℝ)) *
          ∑ n ∈ β.support, ‖β n‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hmoment
        (mul_nonneg hW (inv_nonneg.mpr (Nat.cast_nonneg _)))
    _ = _ := by
      dsimp [W]
      rw [Nat.cast_mul, mul_inv_rev]
      ring

theorem rough_moduli_noncoprime_lcm_sum_le
    (T : Finset (ℕ × ℕ)) (r Q D : ℕ) (L : ℝ) (hL : 0 ≤ L)
    (hD : 2 ≤ D)
    (hT : ∀ p ∈ T, 1 ≤ p.1 ∧ p.1 ≤ Q ∧ p.2 = r)
    (hrough : ∀ p ∈ T, ∀ t : ℕ, Nat.Prime t → t ∣ p.1 → D ≤ t) :
    (∑ p₁ ∈ T, ∑ p₂ ∈ T.filter (fun p₂ => 1 < Nat.gcd p₁.1 p₂.1),
      (Nat.lcm p₁.1 p₂.1 : ℝ)⁻¹ *
        (1 + L / (Nat.gcd p₁.1 p₂.1 : ℝ))) ≤
      (1 + Real.log (Q : ℝ)) ^ 2 *
        (1 + Real.log (Q : ℝ) + L / ((D - 1 : ℕ) : ℝ)) := by
  classical
  let U := (T ×ˢ T).filter (fun z => 1 < Nat.gcd z.1.1 z.2.1)
  let J := Finset.Icc D Q ×ˢ (Finset.Icc 1 Q ×ˢ Finset.Icc 1 Q)
  let e : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ × ℕ := fun z =>
    (Nat.gcd z.1.1 z.2.1,
      z.1.1 / Nat.gcd z.1.1 z.2.1, z.2.1 / Nat.gcd z.1.1 z.2.1)
  let F : ℕ × ℕ × ℕ → ℝ := fun z =>
    (z.1 : ℝ)⁻¹ * (1 + L / (z.1 : ℝ)) *
      (z.2.1 : ℝ)⁻¹ * (z.2.2 : ℝ)⁻¹
  have heinj : Set.InjOn e U := by
    intro x hx y hy he
    have hxT := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
    have hyT := Finset.mem_product.mp (Finset.mem_filter.mp hy).1
    have hg := congrArg Prod.fst he
    have hu := congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) he
    have hv := congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) he
    have hq₁ : x.1.1 = y.1.1 := by
      calc
        _ = Nat.gcd x.1.1 x.2.1 * (x.1.1 / Nat.gcd x.1.1 x.2.1) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
        _ = Nat.gcd y.1.1 y.2.1 * (y.1.1 / Nat.gcd y.1.1 y.2.1) :=
          congrArg₂ Nat.mul hg hu
        _ = _ := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hq₂ : x.2.1 = y.2.1 := by
      calc
        _ = Nat.gcd x.1.1 x.2.1 * (x.2.1 / Nat.gcd x.1.1 x.2.1) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
        _ = Nat.gcd y.1.1 y.2.1 * (y.2.1 / Nat.gcd y.1.1 y.2.1) :=
          congrArg₂ Nat.mul hg hv
        _ = _ := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    exact Prod.ext
      (Prod.ext hq₁ ((hT _ hxT.1).2.2.trans (hT _ hyT.1).2.2.symm))
      (Prod.ext hq₂ ((hT _ hxT.2).2.2.trans (hT _ hyT.2).2.2.symm))
  have hemem : U.image e ⊆ J := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hxT := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
    have hg1 := (Finset.mem_filter.mp hx).2
    have hq₁ := hT _ hxT.1
    have hq₂ := hT _ hxT.2
    have hg : 0 < Nat.gcd x.1.1 x.2.1 := by omega
    have hmin := Nat.minFac_prime (by omega : Nat.gcd x.1.1 x.2.1 ≠ 1)
    have hDg : D ≤ Nat.gcd x.1.1 x.2.1 :=
      (hrough x.1 hxT.1 _ hmin
        ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _))).trans
          (Nat.le_of_dvd hg (Nat.minFac_dvd _))
    dsimp [J, e]
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hDg, ?_⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
        Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩⟩
    · exact (Nat.gcd_le_left _ (by omega)).trans hq₁.2.1
    · exact Nat.div_gcd_pos_of_pos_left _ (by omega)
    · exact (Nat.div_le_self _ _).trans hq₁.2.1
    · exact Nat.div_gcd_pos_of_pos_right _ (by omega)
    · exact (Nat.div_le_self _ _).trans hq₂.2.1
  have heweight (x : (ℕ × ℕ) × (ℕ × ℕ)) :
      (Nat.lcm x.1.1 x.2.1 : ℝ)⁻¹ *
        (1 + L / (Nat.gcd x.1.1 x.2.1 : ℝ)) = F (e x) := by
    have heq : Nat.lcm x.1.1 x.2.1 = Nat.gcd x.1.1 x.2.1 *
        (x.1.1 / Nat.gcd x.1.1 x.2.1) * (x.2.1 / Nat.gcd x.1.1 x.2.1) := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), Nat.lcm_eq_mul_div,
        Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]
    dsimp [F, e]
    rw [heq]
    push_cast
    simp only [mul_inv_rev]
    ring
  have hF (z : ℕ × ℕ × ℕ) : 0 ≤ F z := by
    dsimp [F]
    positivity
  have hrect :
      (∑ p₁ ∈ T, ∑ p₂ ∈ T.filter (fun p₂ => 1 < Nat.gcd p₁.1 p₂.1),
        (Nat.lcm p₁.1 p₂.1 : ℝ)⁻¹ *
          (1 + L / (Nat.gcd p₁.1 p₂.1 : ℝ))) ≤ ∑ z ∈ J, F z := by
    calc
      _ = ∑ z ∈ U, (Nat.lcm z.1.1 z.2.1 : ℝ)⁻¹ *
          (1 + L / (Nat.gcd z.1.1 z.2.1 : ℝ)) := by
        simp only [U, Finset.sum_filter, Finset.sum_product]
      _ ≤ ∑ z ∈ J, F z := Finset.sum_le_sum_of_injOn e heinj hemem
        (fun x _ => le_of_eq (heweight x)) (fun z _ _ => hF z)
  let H : ℝ := ∑ u ∈ Finset.Icc 1 Q, (u : ℝ)⁻¹
  let G : ℝ := ∑ g ∈ Finset.Icc D Q, (g : ℝ)⁻¹ * (1 + L / (g : ℝ))
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => by positivity
  have hH : H ≤ 1 + Real.log (Q : ℝ) := by
    simpa only [H, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast] using harmonic_le_one_add_log Q
  have hG : G ≤ 1 + Real.log (Q : ℝ) + L / ((D - 1 : ℕ) : ℝ) :=
    harmonic_shift_factor_sum_le D Q hD L hL
  have hsep : (∑ z ∈ J, F z) = H ^ 2 * G := by
    calc
      _ = ∑ g ∈ Finset.Icc D Q, ∑ u ∈ Finset.Icc 1 Q, ∑ v ∈ Finset.Icc 1 Q,
          (g : ℝ)⁻¹ * (1 + L / (g : ℝ)) * (u : ℝ)⁻¹ * (v : ℝ)⁻¹ := by
        simp only [J, F, Finset.sum_product]
      _ = ∑ g ∈ Finset.Icc D Q,
          (g : ℝ)⁻¹ * (1 + L / (g : ℝ)) * H * H := by
        apply Finset.sum_congr rfl
        intro g _
        calc
          _ = ∑ u ∈ Finset.Icc 1 Q,
              ((g : ℝ)⁻¹ * (1 + L / (g : ℝ)) * (u : ℝ)⁻¹) * H := by
            apply Finset.sum_congr rfl
            intro u _
            exact (Finset.mul_sum _ _ _).symm
          _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = G * H * H := by rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ = _ := by ring
  calc
    _ ≤ ∑ z ∈ J, F z := hrect
    _ = H ^ 2 * G := hsep
    _ ≤ (1 + Real.log (Q : ℝ)) ^ 2 *
        (1 + Real.log (Q : ℝ) + L / ((D - 1 : ℕ) : ℝ)) :=
      mul_le_mul (pow_le_pow_left₀ hH0 hH 2) hG hG0 (sq_nonneg _)

theorem sum_inv_le_two_of_subset_dyadic_Icc
    (I : Finset ℕ) (R : ℕ) (hR : 0 < R)
    (hI : I ⊆ Finset.Icc R (2 * R)) :
    (∑ r ∈ I, (r : ℝ)⁻¹) ≤ 2 := by
  have hRreal : (0 : ℝ) < R := by exact_mod_cast hR
  calc
    _ ≤ ∑ r ∈ Finset.Icc R (2 * R), (r : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hI
        (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ ∑ _r ∈ Finset.Icc R (2 * R), (R : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro r hr
      simpa only [one_div] using one_div_le_one_div_of_le hRreal
        (by exact_mod_cast (Finset.mem_Icc.mp hr).1)
    _ = ((R + 1 : ℕ) : ℝ) * (R : ℝ)⁻¹ := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
        show 2 * R + 1 - R = R + 1 by omega]
    _ ≤ 2 := by
      rw [← div_eq_mul_inv]
      apply (div_le_iff₀ hRreal).2
      have : (1 : ℝ) ≤ R := by exact_mod_cast hR
      push_cast
      linarith

theorem noncoprimeOffDiagonalZeroMode_norm_le
    (sm : Finset ℕ) (w : ℕ → ℝ) (S : Finset (ℕ × ℕ))
    (β : ℕ →₀ ℂ) (c : ℕ × ℕ → ℂ) (a b₁ b₂ : ℕ)
    (A N R Q D : ℕ) (hR : 0 < R) (hQ : 0 < Q) (hD : 2 ≤ D)
    (hβ : β.support ⊆ Finset.Icc A (A + N))
    (hc : ∀ p ∈ S, ‖c p‖ ≤ 1)
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ Q ∧ R ≤ p.2 ∧ p.2 ≤ 2 * R ∧
      Nat.Coprime p.1 p.2)
    (hprim : ∀ p ∈ S, Nat.Coprime (a * b₁ * b₂) (p.1 * p.2))
    (hrough : ∀ p ∈ S, ∀ t : ℕ, Nat.Prime t → t ∣ p.1 → D ≤ t) :
    ‖noncoprimeOffDiagonalZeroMode sm w S β c a b₁ b₂‖ ≤
      4 * |∑ m ∈ sm, w m| * (∑ n ∈ β.support, ‖β n‖ ^ 2) *
        (1 + Real.log (Q : ℝ)) ^ 2 *
        (1 + Real.log (Q : ℝ) + ((N / R : ℕ) : ℝ) / ((D - 1 : ℕ) : ℝ)) := by
  classical
  let E : ℝ := ∑ n ∈ β.support, ‖β n‖ ^ 2
  let W : ℝ := |∑ m ∈ sm, w m|
  let K : ℝ := 2 * W * E
  let B : ℝ := (1 + Real.log (Q : ℝ)) ^ 2 *
    (1 + Real.log (Q : ℝ) + ((N / R : ℕ) : ℝ) / ((D - 1 : ℕ) : ℝ))
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW : 0 ≤ W := abs_nonneg _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hlog : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpair (r : ℕ) (p₁ : ℕ × ℕ)
      (hp₁ : p₁ ∈ S.filter (fun p => p.2 = r)) (p₂ : ℕ × ℕ)
      (hp₂ : p₂ ∈ S.filter (fun p => p.2 = r ∧ 1 < Nat.gcd p₁.1 p.1)) :
      ‖c p₁ * star (c p₂) *
          ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support.filter (fun n₂ => n₁ ≠ n₂),
            β n₁ * star (β n₂) *
              mixedFiberFourierCoefficient sm w p₁.1 p₂.1 r a b₁ b₂ n₁ n₂ 0‖ ≤
        K * (r : ℝ)⁻¹ * (Nat.lcm p₁.1 p₂.1 : ℝ)⁻¹ *
          (1 + ((N / R : ℕ) : ℝ) / (Nat.gcd p₁.1 p₂.1 : ℝ)) := by
    have hp₁S := (Finset.mem_filter.mp hp₁).1
    have hp₂S := (Finset.mem_filter.mp hp₂).1
    have hp₁r := (Finset.mem_filter.mp hp₁).2
    have hp₂r := (Finset.mem_filter.mp hp₂).2.1
    have hs₁ := hS p₁ hp₁S
    have hs₂ := hS p₂ hp₂S
    have hq₁ : 0 < p₁.1 := hs₁.1
    have hq₂ : 0 < p₂.1 := hs₂.1
    have hRr : R ≤ r := hp₁r ▸ hs₁.2.2.1
    have hqr₁ : Nat.Coprime p₁.1 r := hp₁r ▸ hs₁.2.2.2.2
    have hqr₂ : Nat.Coprime p₂.1 r := hp₂r ▸ hs₂.2.2.2.2
    have ha : Nat.Coprime a r := by
      have h := (hprim p₁ hp₁S).coprime_mul_right.coprime_mul_right
      exact hp₁r ▸ h.coprime_mul_left_right
    have hb₁ : Nat.Coprime b₁ p₁.1 :=
      (hprim p₁ hp₁S).coprime_mul_right.coprime_mul_left.coprime_mul_right_right
    have hb₂ : Nat.Coprime b₂ p₂.1 :=
      (hprim p₂ hp₂S).coprime_mul_left.coprime_mul_right_right
    have hcprod : ‖c p₁ * star (c p₂)‖ ≤ 1 := by
      rw [norm_mul, norm_star]
      simpa using mul_le_mul (hc p₁ hp₁S) (hc p₂ hp₂S)
        (norm_nonneg _) zero_le_one
    calc
      _ ≤ ‖∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support.filter (fun n₂ => n₁ ≠ n₂),
          β n₁ * star (β n₂) *
            mixedFiberFourierCoefficient sm w p₁.1 p₂.1 r a b₁ b₂ n₁ n₂ 0‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hcprod
      _ ≤ _ := mixedFiberFourierCoefficient_offDiagonal_zero_norm_le sm w β A N R
        p₁.1 p₂.1 r a b₁ b₂
        hR hRr hq₁ hq₂ hqr₁ hqr₂ ha hb₁ hb₂ hβ
  have hblock (r : ℕ) :
      (∑ p₁ ∈ S.filter (fun p => p.2 = r),
        ∑ p₂ ∈ S.filter (fun p => p.2 = r ∧ 1 < Nat.gcd p₁.1 p.1),
          (Nat.lcm p₁.1 p₂.1 : ℝ)⁻¹ *
            (1 + ((N / R : ℕ) : ℝ) / (Nat.gcd p₁.1 p₂.1 : ℝ))) ≤ B := by
    have h := rough_moduli_noncoprime_lcm_sum_le (S.filter (fun p => p.2 = r)) r Q D
      ((N / R : ℕ) : ℝ) (Nat.cast_nonneg _) hD
      (fun p hp => ⟨(hS p (Finset.mem_filter.mp hp).1).1,
        (hS p (Finset.mem_filter.mp hp).1).2.1, (Finset.mem_filter.mp hp).2⟩)
      (fun p hp => hrough p (Finset.mem_filter.mp hp).1)
    simpa only [Finset.filter_filter, B] using h
  have hrange : S.image Prod.snd ⊆ Finset.Icc R (2 * R) := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_Icc.mpr ⟨(hS p hp).2.2.1, (hS p hp).2.2.2.1⟩
  have hrsum := sum_inv_le_two_of_subset_dyadic_Icc (S.image Prod.snd) R hR hrange
  calc
    ‖noncoprimeOffDiagonalZeroMode sm w S β c a b₁ b₂‖ ≤
        ∑ r ∈ S.image Prod.snd,
          ∑ p₁ ∈ S.filter (fun p => p.2 = r),
            ∑ p₂ ∈ S.filter (fun p => p.2 = r ∧ 1 < Nat.gcd p₁.1 p.1),
              ‖c p₁ * star (c p₂) *
                ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support.filter (fun n₂ => n₁ ≠ n₂),
                  β n₁ * star (β n₂) *
                    mixedFiberFourierCoefficient sm w p₁.1 p₂.1 r a b₁ b₂ n₁ n₂ 0‖ := by
      unfold noncoprimeOffDiagonalZeroMode
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ r ∈ S.image Prod.snd,
        ∑ p₁ ∈ S.filter (fun p => p.2 = r),
          ∑ p₂ ∈ S.filter (fun p => p.2 = r ∧ 1 < Nat.gcd p₁.1 p.1),
            K * (r : ℝ)⁻¹ * (Nat.lcm p₁.1 p₂.1 : ℝ)⁻¹ *
              (1 + ((N / R : ℕ) : ℝ) / (Nat.gcd p₁.1 p₂.1 : ℝ)) :=
      Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun p₁ hp₁ =>
        Finset.sum_le_sum fun p₂ hp₂ => hpair r p₁ hp₁ p₂ hp₂
    _ = ∑ r ∈ S.image Prod.snd, K * (r : ℝ)⁻¹ *
        (∑ p₁ ∈ S.filter (fun p => p.2 = r),
          ∑ p₂ ∈ S.filter (fun p => p.2 = r ∧ 1 < Nat.gcd p₁.1 p.1),
            (Nat.lcm p₁.1 p₂.1 : ℝ)⁻¹ *
              (1 + ((N / R : ℕ) : ℝ) / (Nat.gcd p₁.1 p₂.1 : ℝ))) := by
      simp only [Finset.mul_sum, mul_assoc]
    _ ≤ ∑ r ∈ S.image Prod.snd, K * (r : ℝ)⁻¹ * B :=
      Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hblock r)
        (mul_nonneg hK (inv_nonneg.mpr (Nat.cast_nonneg r)))
    _ = K * B * (∑ r ∈ S.image Prod.snd, (r : ℝ)⁻¹) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ ≤ K * B * 2 := mul_le_mul_of_nonneg_left hrsum (mul_nonneg hK hB)
    _ = _ := by dsimp [K, B, E, W]; ring

theorem sum_norm_sq_le_of_divisor_power_bound (β : ℕ →₀ ℂ) (N k : ℕ) (B H : ℝ)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hβ : β.support ⊆ Finset.Icc 1 N)
    (henv : ∀ n ∈ β.support,
      ‖β n‖ ≤ B * ((Nat.divisors n).card : ℝ) ^ k * H) :
    (∑ n ∈ β.support, ‖β n‖ ^ 2) ≤
      B ^ 2 * H ^ 2 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (2 ^ (2 * k) - 1) := by
  have hBH : 0 ≤ B ^ 2 * H ^ 2 := mul_nonneg (sq_nonneg B) (sq_nonneg H)
  calc
    _ ≤ ∑ n ∈ β.support,
        B ^ 2 * H ^ 2 * ((Nat.divisors n).card : ℝ) ^ (2 * k) := by
      apply Finset.sum_le_sum
      intro n hn
      calc
        ‖β n‖ ^ 2 ≤ (B * ((Nat.divisors n).card : ℝ) ^ k * H) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (mul_nonneg
            (mul_nonneg hB (pow_nonneg (Nat.cast_nonneg _) _)) hH)).2 (henv n hn)
        _ = _ := by
          rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm k 2]
          ring
    _ = B ^ 2 * H ^ 2 *
        ∑ n ∈ β.support, ((Nat.divisors n).card : ℝ) ^ (2 * k) := by
      rw [Finset.mul_sum]
    _ ≤ B ^ 2 * H ^ 2 *
        ∑ n ∈ Finset.Icc 1 N, ((Nat.divisors n).card : ℝ) ^ (2 * k) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hβ fun n _ _ =>
          pow_nonneg (Nat.cast_nonneg _) _) hBH
    _ ≤ B ^ 2 * H ^ 2 *
        ((N : ℝ) * (1 + Real.log (N : ℝ)) ^ (2 ^ (2 * k) - 1)) :=
      mul_le_mul_of_nonneg_left
        (sum_card_divisors_pow_le_mul_log_pow (2 * k) N) hBH
    _ = _ := by ring

theorem zero_mode_scale_factorization (W B u ℓ e N R T : ℝ) (d : ℕ)
    (hN : N ≠ 0) (hR : R ≠ 0) :
    4 * W * (B ^ 2 * e ^ 2 * N * (u * ℓ) ^ d) * (u * ℓ) ^ 2 *
        (2 * (u * ℓ) * (1 + (N / R) * T)) =
      (8 * B ^ 2 * u ^ (d + 3)) * (W * N ^ 2 / R) *
        (e ^ 2 * ℓ ^ (d + 3)) * (R / N + T) := by
  simp only [mul_pow, pow_succ, pow_zero]
  field_simp [hR, hN]
  ring

theorem noncoprimeOffDiagonalZeroMode_uniform_log_saving
    (A E κ ε K B η : ℝ) (k : ℕ)
    (hκ : 0 ≤ κ) (hε : 0 < ε) (hK : 0 ≤ K) (hB : 0 ≤ B) (hη : 0 < η) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (sm : Finset ℕ) (w : ℕ → ℝ) (S : Finset (ℕ × ℕ))
        (β : ℕ →₀ ℂ) (c : ℕ × ℕ → ℂ) (N R Q a b₁ b₂ : ℕ),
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
        ‖noncoprimeOffDiagonalZeroMode sm w S β c a b₁ b₂‖ ≤
          η * (|∑ m ∈ sm, w m| * (N : ℝ) ^ 2 / (R : ℝ)) *
            (Real.log x) ^ (-A) := by
  let d : ℕ := 2 ^ (2 * k) - 1
  let C : ℝ := 2 * E + ((d + 3 : ℕ) : ℝ)
  let H : ℝ := 8 * B ^ 2 * (κ + 1) ^ (d + 3)
  have hκ1 : 1 ≤ κ + 1 := by linarith only [hκ]
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hη' : 0 < η / (H + 1) := div_pos hη (by linarith only [hH])
  have hsmall := initial_zero_frequency_uniform_log_saving A C ε K
    (η / (H + 1)) hε hK hη'
  have hDlim : Filter.Tendsto
      (fun x : ℝ => Real.exp ((Real.log x) ^ (1 / 3 : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        Real.tendsto_log_atTop)
  filter_upwards [hsmall, Filter.eventually_ge_atTop (Real.exp 1),
    hDlim.eventually (Filter.eventually_ge_atTop (2 : ℝ))] with x hxsmall hxlarge hxD
  intro sm w S β c N R Q a b₁ b₂ hN hR hQ hβ hcoeff hc hS hprim hrough hNx hQx hRN
  let ℓ : ℝ := Real.log x
  let D₀ : ℝ := Real.exp (ℓ ^ (1 / 3 : ℝ))
  let D : ℕ := ⌊D₀⌋₊ + 1
  let V : ℝ := (κ + 1) * ℓ
  let W : ℝ := |∑ m ∈ sm, w m|
  let Z : ℝ := W * (N : ℝ) ^ 2 / (R : ℝ)
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxlarge
  have hℓ : 1 ≤ ℓ := by
    simpa only [ℓ, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxlarge
  have hℓpos : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hD₀ : 2 ≤ D₀ := hxD
  have hD₀pos : 0 < D₀ := Real.exp_pos _
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hW : 0 ≤ W := abs_nonneg _
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hV : 1 ≤ V := one_le_mul_of_one_le_of_one_le hκ1 hℓ
  have hV0 : 0 ≤ V := zero_le_one.trans hV
  have hHN0 : 0 ≤ 1 + Real.log (N : ℝ) := by
    have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith only [Real.log_nonneg hn1]
  have hHQ0 : 0 ≤ 1 + Real.log (Q : ℝ) := by
    have hq1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    linarith only [Real.log_nonneg hq1]
  have hHN : 1 + Real.log (N : ℝ) ≤ V := by
    have hnlog := Real.log_le_log hNr hNx
    rw [Real.log_rpow hxpos κ] at hnlog
    change 1 + Real.log (N : ℝ) ≤ (κ + 1) * ℓ
    change Real.log (N : ℝ) ≤ κ * ℓ at hnlog
    nlinarith only [hnlog, hℓ]
  have hHQ : 1 + Real.log (Q : ℝ) ≤ V := by
    have hqlog := Real.log_le_log hQr hQx
    rw [Real.log_rpow hxpos κ] at hqlog
    change 1 + Real.log (Q : ℝ) ≤ (κ + 1) * ℓ
    change Real.log (Q : ℝ) ≤ κ * ℓ at hqlog
    nlinarith only [hqlog, hℓ]
  have hfloor1 : 1 ≤ ⌊D₀⌋₊ := (Nat.one_le_floor_iff D₀).2 (by linarith only [hD₀])
  have hD : 2 ≤ D := by dsimp [D]; omega
  have hDen : (0 : ℝ) < ((D - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < D - 1 by omega)
  have hroughD : ∀ p ∈ S, ∀ t : ℕ, Nat.Prime t → t ∣ p.1 → D ≤ t := by
    intro p hp t ht htp
    exact Nat.succ_le_of_lt ((Nat.floor_lt hD₀pos.le).2 (hrough p hp t ht htp))
  have hcut : (((D - 1 : ℕ) : ℝ))⁻¹ ≤ 2 * D₀⁻¹ := by
    have hf : D₀ < (((D - 1 : ℕ) : ℝ)) + 1 := by
      simpa [D] using Nat.lt_floor_add_one D₀
    have hh : D₀ ≤ 2 * (((D - 1 : ℕ) : ℝ)) := by linarith only [hf, hD₀]
    have hd : (1 : ℝ) / (((D - 1 : ℕ) : ℝ)) ≤ 2 / D₀ :=
      (div_le_div_iff₀ hDen hD₀pos).2 (by simpa using hh)
    simpa only [one_div, div_eq_mul_inv, one_mul] using hd
  have hLD : ((N / R : ℕ) : ℝ) / ((D - 1 : ℕ) : ℝ) ≤
      2 * ((N : ℝ) / (R : ℝ)) * D₀⁻¹ := by
    calc
      _ = ((N / R : ℕ) : ℝ) * (((D - 1 : ℕ) : ℝ))⁻¹ := div_eq_mul_inv _ _
      _ ≤ ((N : ℝ) / (R : ℝ)) * (2 * D₀⁻¹) :=
        mul_le_mul Nat.cast_div_le hcut (inv_nonneg.mpr hDen.le)
          (div_nonneg hNr.le hRr.le)
      _ = _ := by ring
  have hβ0 : β.support ⊆ Finset.Icc 0 (0 + N) := by
    intro n hn
    have hn' := Finset.mem_Icc.mp (hβ hn)
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le n, by simpa using hn'.2⟩
  have henergy := sum_norm_sq_le_of_divisor_power_bound β N k B (ℓ ^ E) hB
    (Real.rpow_nonneg hℓpos.le E) hβ hcoeff
  have henergyV : (∑ n ∈ β.support, ‖β n‖ ^ 2) ≤
      B ^ 2 * (ℓ ^ E) ^ 2 * (N : ℝ) * V ^ d := by
    exact henergy.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hHN0 hHN d) (by positivity))
  have hHQsq : (1 + Real.log (Q : ℝ)) ^ 2 ≤ V ^ 2 :=
    pow_le_pow_left₀ hHQ0 hHQ 2
  have hsecond :
      1 + Real.log (Q : ℝ) + ((N / R : ℕ) : ℝ) / ((D - 1 : ℕ) : ℝ) ≤
        V + 2 * ((N : ℝ) / (R : ℝ)) * D₀⁻¹ := add_le_add hHQ hLD
  have hbig : ‖noncoprimeOffDiagonalZeroMode sm w S β c a b₁ b₂‖ ≤
      4 * W * (B ^ 2 * (ℓ ^ E) ^ 2 * (N : ℝ) * V ^ d) * V ^ 2 *
        (V + 2 * ((N : ℝ) / (R : ℝ)) * D₀⁻¹) := by
    refine (noncoprimeOffDiagonalZeroMode_norm_le sm w S β c a b₁ b₂
      0 N R Q D hR hQ hD hβ0 hc hS hprim hroughD).trans ?_
    exact mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left henergyV (by positivity))
        hHQsq (sq_nonneg _) (by positivity))
      hsecond (by positivity) (by positivity)
  have hsecond' : V + 2 * ((N : ℝ) / (R : ℝ)) * D₀⁻¹ ≤
      2 * V * (1 + ((N : ℝ) / (R : ℝ)) * D₀⁻¹) := by
    have hz : 0 ≤ ((N : ℝ) / (R : ℝ)) * D₀⁻¹ := by positivity
    nlinarith only [hV, hz, mul_nonneg (sub_nonneg.mpr hV) hz]
  have hpow : ℓ ^ C = (ℓ ^ E) ^ 2 * ℓ ^ (d + 3) := by
    dsimp [C]
    have hEpow : ℓ ^ (2 * E) = (ℓ ^ E) ^ 2 := by
      simpa only [Nat.cast_ofNat, mul_comm E (2 : ℝ)] using
        Real.rpow_mul_natCast hℓpos.le E 2
    rw [Real.rpow_add hℓpos, Real.rpow_natCast, hEpow]
  have hfactor :
      4 * W * (B ^ 2 * (ℓ ^ E) ^ 2 * (N : ℝ) * V ^ d) * V ^ 2 *
          (2 * V * (1 + ((N : ℝ) / (R : ℝ)) * D₀⁻¹)) =
        H * Z * ℓ ^ C * ((R : ℝ) / (N : ℝ) + D₀⁻¹) := by
    rw [hpow]
    exact zero_mode_scale_factorization W B (κ + 1) ℓ (ℓ ^ E) (N : ℝ) (R : ℝ)
      D₀⁻¹ d hNr.ne' hRr.ne'
  have hscaled : ‖noncoprimeOffDiagonalZeroMode sm w S β c a b₁ b₂‖ ≤
      H * Z * ℓ ^ C * ((R : ℝ) / (N : ℝ) + D₀⁻¹) := by
    rw [← hfactor]
    exact hbig.trans (mul_le_mul_of_nonneg_left hsecond' (by positivity))
  have hsave := hxsmall (N : ℝ) (R : ℝ) hNr hRr.le hRN
  have hηbound : H * (η / (H + 1)) ≤ η := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < H + 1 by linarith only [hH])).2
    nlinarith only [hη]
  calc
    _ ≤ H * Z * ℓ ^ C * ((R : ℝ) / (N : ℝ) + D₀⁻¹) := hscaled
    _ = (H * Z) * (ℓ ^ C * ((R : ℝ) / (N : ℝ) + D₀⁻¹)) := by ring
    _ ≤ (H * Z) * ((η / (H + 1)) * ℓ ^ (-A)) :=
      mul_le_mul_of_nonneg_left hsave (mul_nonneg hH hZ)
    _ = (H * (η / (H + 1))) * Z * ℓ ^ (-A) := by ring
    _ ≤ η * Z * ℓ ^ (-A) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hηbound hZ)
        (Real.rpow_nonneg hℓpos.le (-A))

theorem noncoprimeOffDiagonalZeroMode_four_sign_uniform_log_saving
    (A E κ ε K B η : ℝ) (k : ℕ)
    (hκ : 0 ≤ κ) (hε : 0 < ε) (hK : 0 ≤ K) (hB : 0 ≤ B) (hη : 0 < η) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (sm : Finset ℕ) (w : ℕ → ℝ) (S : Finset (ℕ × ℕ))
        (β : ℕ →₀ ℂ) (c : ℕ × ℕ → ℂ) (N R Q a b₁ b₂ : ℕ),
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
        ‖noncoprimeOffDiagonalZeroMode sm w S β c a b₁ b₁ -
            noncoprimeOffDiagonalZeroMode sm w S β c a b₁ b₂ -
            noncoprimeOffDiagonalZeroMode sm w S β c a b₂ b₁ +
            noncoprimeOffDiagonalZeroMode sm w S β c a b₂ b₂‖ ≤
          η * (|∑ m ∈ sm, w m| * (N : ℝ) ^ 2 / (R : ℝ)) *
            (Real.log x) ^ (-A) := by
  have hη₄ : 0 < η / 4 := by positivity
  filter_upwards [noncoprimeOffDiagonalZeroMode_uniform_log_saving
    A E κ ε K B (η / 4) k hκ hε hK hB hη₄] with x hx
  intro sm w S β c N R Q a b₁ b₂ hN hR hQ hβ hcoeff hc hS hprim hrough hNx hQx hRN
  have hclasses (p : ℕ × ℕ) (hp : p ∈ S) :
      Nat.Coprime a (p.1 * p.2) ∧ Nat.Coprime b₁ (p.1 * p.2) ∧
        Nat.Coprime b₂ (p.1 * p.2) :=
    ⟨(hprim p hp).coprime_mul_right.coprime_mul_right,
      (hprim p hp).coprime_mul_right.coprime_mul_left,
      (hprim p hp).coprime_mul_left⟩
  have hprim₁₁ : ∀ p ∈ S, Nat.Coprime (a * b₁ * b₁) (p.1 * p.2) := by
    intro p hp
    obtain ⟨ha, hb₁, _⟩ := hclasses p hp
    exact (ha.mul_left hb₁).mul_left hb₁
  have hprim₂₁ : ∀ p ∈ S, Nat.Coprime (a * b₂ * b₁) (p.1 * p.2) := by
    intro p hp
    obtain ⟨ha, hb₁, hb₂⟩ := hclasses p hp
    exact (ha.mul_left hb₂).mul_left hb₁
  have hprim₂₂ : ∀ p ∈ S, Nat.Coprime (a * b₂ * b₂) (p.1 * p.2) := by
    intro p hp
    obtain ⟨ha, _, hb₂⟩ := hclasses p hp
    exact (ha.mul_left hb₂).mul_left hb₂
  let V : ℝ := (η / 4) * (|∑ m ∈ sm, w m| * (N : ℝ) ^ 2 / (R : ℝ)) *
    (Real.log x) ^ (-A)
  have h₁₁ : ‖noncoprimeOffDiagonalZeroMode sm w S β c a b₁ b₁‖ ≤ V :=
    hx sm w S β c N R Q a b₁ b₁ hN hR hQ hβ hcoeff hc hS hprim₁₁
      hrough hNx hQx hRN
  have h₁₂ : ‖noncoprimeOffDiagonalZeroMode sm w S β c a b₁ b₂‖ ≤ V :=
    hx sm w S β c N R Q a b₁ b₂ hN hR hQ hβ hcoeff hc hS hprim
      hrough hNx hQx hRN
  have h₂₁ : ‖noncoprimeOffDiagonalZeroMode sm w S β c a b₂ b₁‖ ≤ V :=
    hx sm w S β c N R Q a b₂ b₁ hN hR hQ hβ hcoeff hc hS hprim₂₁
      hrough hNx hQx hRN
  have h₂₂ : ‖noncoprimeOffDiagonalZeroMode sm w S β c a b₂ b₂‖ ≤ V :=
    hx sm w S β c N R Q a b₂ b₂ hN hR hQ hβ hcoeff hc hS hprim₂₂
      hrough hNx hQx hRN
  calc
    _ ≤ V + V + V + V :=
      norm_add_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le h₁₁ h₁₂) h₂₁) h₂₂
    _ = _ := by dsimp only [V]; ring

-- PrimeGaps186.lean 77234 .. 77369
/--
The zero-frequency contribution from distinct support indices of `β`, summed over all pairs in
`S` with the same second component. Both the modulus coefficients and sequence coefficients
enter as conjugate products.
-/
noncomputable def offDiagonalZeroMode (sm : Finset ℕ) (w : ℕ → ℝ)
    (S : Finset (ℕ × ℕ)) (β : ℕ →₀ ℂ) (c : ℕ × ℕ → ℂ)
    (a b₁ b₂ : ℕ) : ℂ :=
  ∑ r ∈ S.image Prod.snd,
    ∑ p₁ ∈ S.filter (fun p => p.2 = r),
      ∑ p₂ ∈ S.filter (fun p => p.2 = r),
        c p₁ * star (c p₂) *
          ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support.filter (fun n₂ => n₁ ≠ n₂),
            β n₁ * star (β n₂) *
              mixedFiberFourierCoefficient sm w p₁.1 p₂.1 r a b₁ b₂ n₁ n₂ 0

theorem mixedFiberFourierCoefficient_zero_of_coprime
    (sm : Finset ℕ) (w : ℕ → ℝ)
    (q₁ q₂ r a b₁ b₂ n₁ n₂ : ℕ)
    [NeZero q₁] [NeZero q₂] [NeZero r]
    (hq : Nat.Coprime q₁ q₂)
    (hqr₁ : Nat.Coprime q₁ r) (hqr₂ : Nat.Coprime q₂ r)
    (ha : Nat.Coprime a r) (hb₁ : Nat.Coprime b₁ q₁)
    (hb₂ : Nat.Coprime b₂ q₂) :
    mixedFiberFourierCoefficient sm w q₁ q₂ r a b₁ b₂ n₁ n₂ 0 =
      if Nat.Coprime n₁ (q₁ * r) ∧ Nat.Coprime n₂ (q₂ * r) ∧
          Nat.ModEq r n₁ n₂
      then (∑ m ∈ sm, (w m : ℂ)) / ((r * q₁ * q₂ : ℕ) : ℂ)
      else 0 := by
  simpa [hq.gcd_eq_one, Nat.modEq_one, hq.lcm_eq_mul, Nat.mul_assoc] using
    (mixedFiberFourierCoefficient_zero_and_sum sm w q₁ q₂ r a b₁ b₂ n₁ n₂
      hqr₁ hqr₂ ha hb₁ hb₂).1

theorem coprimeOffDiagonalZeroMode_independent_and_four_sign_zero
    (sm : Finset ℕ) (w : ℕ → ℝ) (S : Finset (ℕ × ℕ))
    (β : ℕ →₀ ℂ) (c : ℕ × ℕ → ℂ) (a b₁ b₂ : ℕ)
    (hS : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2)
    (hprim : ∀ p ∈ S, Nat.Coprime (a * b₁ * b₂) (p.1 * p.2)) :
    let Z : ℕ → ℕ → ℂ := fun u v =>
      ∑ r ∈ S.image Prod.snd,
        ∑ p₁ ∈ S.filter (fun p => p.2 = r),
          ∑ p₂ ∈ S.filter (fun p => p.2 = r ∧ Nat.gcd p₁.1 p.1 = 1),
            c p₁ * star (c p₂) *
              ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support.filter (fun n₂ => n₁ ≠ n₂),
                β n₁ * star (β n₂) *
                  mixedFiberFourierCoefficient sm w p₁.1 p₂.1 r a u v n₁ n₂ 0
    let X : ℂ :=
      ∑ r ∈ S.image Prod.snd,
        ∑ p₁ ∈ S.filter (fun p => p.2 = r),
          ∑ p₂ ∈ S.filter (fun p => p.2 = r ∧ Nat.gcd p₁.1 p.1 = 1),
            c p₁ * star (c p₂) *
              ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support.filter (fun n₂ => n₁ ≠ n₂),
                β n₁ * star (β n₂) *
                  (if Nat.Coprime n₁ (p₁.1 * r) ∧
                      Nat.Coprime n₂ (p₂.1 * r) ∧ Nat.ModEq r n₁ n₂
                    then (∑ m ∈ sm, (w m : ℂ)) / ((r * p₁.1 * p₂.1 : ℕ) : ℂ)
                    else 0)
    (∀ u v : ℕ,
      (∀ p ∈ S, Nat.Coprime (a * u * v) (p.1 * p.2)) → Z u v = X) ∧
      (Z b₁ b₁ - Z b₁ b₂ - Z b₂ b₁ + Z b₂ b₂ = 0) := by
  intro Z X
  have hind (u v : ℕ)
      (huv : ∀ p ∈ S, Nat.Coprime (a * u * v) (p.1 * p.2)) : Z u v = X := by
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro p₁ hp₁
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁S, hp₁r⟩
    apply Finset.sum_congr rfl
    intro p₂ hp₂
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂S, hp₂r, hg⟩
    have h₁ := hS p₁ hp₁S
    have h₂ := hS p₂ hp₂S
    have hprim₁ := huv p₁ hp₁S
    have hprim₂ := huv p₂ hp₂S
    rw [hp₁r] at h₁ hprim₁
    rw [hp₂r] at h₂ hprim₂
    have := NeZero.of_pos h₁.1
    have := NeZero.of_pos h₂.1
    have := NeZero.of_pos h₁.2.1
    simp_rw [mixedFiberFourierCoefficient_zero_of_coprime sm w p₁.1 p₂.1 r a u v _ _
      hg h₁.2.2 h₂.2.2
      hprim₁.coprime_mul_right.coprime_mul_right.coprime_mul_left_right
      hprim₁.coprime_mul_right.coprime_mul_left.coprime_mul_right_right
      hprim₂.coprime_mul_left.coprime_mul_right_right]
  refine ⟨hind, ?_⟩
  simp [hind b₁ b₁ (fun p hp =>
      let h := hprim p hp
      h.coprime_mul_right.mul_left h.coprime_mul_right.coprime_mul_left),
    hind b₁ b₂ hprim,
    hind b₂ b₁ (fun p hp => by
      simpa only [Nat.mul_right_comm] using hprim p hp),
    hind b₂ b₂ (fun p hp =>
      let h := hprim p hp
      (h.coprime_mul_right.coprime_mul_right.mul_left h.coprime_mul_left).mul_left
        h.coprime_mul_left)]

theorem offDiagonalZeroMode_four_sign_eq_noncoprime
    (sm : Finset ℕ) (w : ℕ → ℝ) (S : Finset (ℕ × ℕ))
    (β : ℕ →₀ ℂ) (c : ℕ × ℕ → ℂ) (a b₁ b₂ : ℕ)
    (hS : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2)
    (hprim : ∀ p ∈ S, Nat.Coprime (a * b₁ * b₂) (p.1 * p.2)) :
    offDiagonalZeroMode sm w S β c a b₁ b₁ -
        offDiagonalZeroMode sm w S β c a b₁ b₂ -
        offDiagonalZeroMode sm w S β c a b₂ b₁ +
        offDiagonalZeroMode sm w S β c a b₂ b₂ =
      noncoprimeOffDiagonalZeroMode sm w S β c a b₁ b₁ -
        noncoprimeOffDiagonalZeroMode sm w S β c a b₁ b₂ -
        noncoprimeOffDiagonalZeroMode sm w S β c a b₂ b₁ +
        noncoprimeOffDiagonalZeroMode sm w S β c a b₂ b₂ := by
  let Z : ℕ → ℕ → ℂ := fun u v =>
    ∑ r ∈ S.image Prod.snd,
      ∑ p₁ ∈ S.filter (fun p => p.2 = r),
        ∑ p₂ ∈ S.filter (fun p => p.2 = r ∧ Nat.gcd p₁.1 p.1 = 1),
          c p₁ * star (c p₂) *
            ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support.filter (fun n₂ => n₁ ≠ n₂),
              β n₁ * star (β n₂) *
                mixedFiberFourierCoefficient sm w p₁.1 p₂.1 r a u v n₁ n₂ 0
  have hsplit (u v : ℕ) :
      offDiagonalZeroMode sm w S β c a u v =
        Z u v + noncoprimeOffDiagonalZeroMode sm w S β c a u v := by
    unfold offDiagonalZeroMode noncoprimeOffDiagonalZeroMode
    dsimp only [Z]
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro p₁ hp₁
    rw [← Finset.sum_filter_add_sum_filter_not
      (S.filter (fun p => p.2 = r)) (fun p => Nat.gcd p₁.1 p.1 = 1)]
    simp [Finset.filter_filter, Nat.one_lt_iff_ne_zero_and_ne_one,
      Nat.ne_of_gt (hS p₁ (Finset.mem_filter.mp hp₁).1).1]
  simp only [hsplit]
  linear_combination
    (coprimeOffDiagonalZeroMode_independent_and_four_sign_zero
      sm w S β c a b₁ b₂ hS hprim).2

-- PrimeGaps186.lean 79134 .. 79350
open Classical in
theorem diagonal_product_indicator_family_sum_le
    (S : Finset (ℕ × ℕ)) (X U V a b₁ b₂ : ℕ)
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ U ∧ 1 ≤ p.2 ∧ p.2 ≤ V)
    (hcop : ∀ p ∈ S, Nat.Coprime p.1 p.2) :
    (∑ r ∈ S.image Prod.snd,
      ∑ p₁ ∈ S.filter (fun p => p.2 = r),
        ∑ p₂ ∈ S.filter (fun p => p.2 = r),
          (((Finset.Icc 1 X).filter (fun s =>
            Nat.Coprime s (p₁.1 * r) ∧ Nat.Coprime s (p₂.1 * r) ∧
              s % r = a % r ∧ s % p₁.1 = b₁ % p₁.1 ∧
                s % p₂.1 = b₂ % p₂.1)).card : ℝ)) ≤
      (X : ℝ) * (1 + Real.log (V : ℝ)) *
        (1 + Real.log (U : ℝ)) ^ 2 * (2 + Real.log (U : ℝ)) +
          (V : ℝ) * (U : ℝ) ^ 2 := by
  let I := S.image Prod.snd
  let H : ℝ := 1 + Real.log (U : ℝ)
  let K : ℝ := H ^ 2 * (H + 1)
  let C : ℕ → (ℕ × ℕ) → (ℕ × ℕ) → ℝ := fun r p₁ p₂ =>
    (((Finset.Icc 1 X).filter (fun s =>
      Nat.Coprime s (p₁.1 * r) ∧ Nat.Coprime s (p₂.1 * r) ∧
        s % r = a % r ∧ s % p₁.1 = b₁ % p₁.1 ∧
          s % p₂.1 = b₂ % p₂.1)).card : ℝ)
  have hharm (n : ℕ) : (∑ q ∈ Finset.Icc 1 n, (q : ℝ)⁻¹) ≤
      1 + Real.log (n : ℝ) := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast] using harmonic_le_one_add_log n
  have hI : I ⊆ Finset.Icc 1 V :=
    Finset.image_subset_iff.mpr fun p hp =>
      Finset.mem_Icc.mpr ⟨(hS p hp).2.2.1, (hS p hp).2.2.2⟩
  have hIcard : I.card ≤ V := by
    simpa using Finset.card_le_card hI
  have hIinv : (∑ r ∈ I, (r : ℝ)⁻¹) ≤ 1 + Real.log (V : ℝ) := by
    calc
      _ ≤ ∑ r ∈ Finset.Icc 1 V, (r : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hI
          (fun _ _ _ => by positivity)
      _ ≤ _ := hharm V
  have hfiber (r : ℕ) (hr : r ∈ I) :
      (∑ p₁ ∈ S.filter (fun p => p.2 = r),
        ∑ p₂ ∈ S.filter (fun p => p.2 = r), C r p₁ p₂) ≤
          (X : ℝ) / (r : ℝ) * K + (U : ℝ) ^ 2 := by
    let T := S.filter (fun p => p.2 = r)
    have hT : ∀ p ∈ T, 1 ≤ p.1 ∧ p.1 ≤ U ∧ p.2 = r := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact ⟨(hS p hp'.1).1, (hS p hp'.1).2.1, hp'.2⟩
    have hTcop (p : ℕ × ℕ) (hp : p ∈ T) : Nat.Coprime p.1 r := by
      simpa only [(hT p hp).2.2] using hcop p (Finset.mem_filter.mp hp).1
    have hinj : Set.InjOn Prod.fst (T : Set (ℕ × ℕ)) := by
      intro p hp q hq he
      exact Prod.ext he ((hT p hp).2.2.trans (hT q hq).2.2.symm)
    have himage : T.image Prod.fst ⊆ Finset.Icc 1 U :=
      Finset.image_subset_iff.mpr fun p hp =>
        Finset.mem_Icc.mpr ⟨(hT p hp).1, (hT p hp).2.1⟩
    have hcardT : T.card ≤ U := by
      simpa [Finset.card_image_of_injOn hinj] using Finset.card_le_card himage
    have hTsum : (∑ p ∈ T, (p.1 : ℝ)⁻¹) ≤ H := by
      calc
        _ ≤ ∑ q ∈ Finset.Icc 1 U, (q : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_injOn Prod.fst hinj himage
            (fun _ _ => le_rfl) (fun _ _ _ => by positivity)
        _ ≤ _ := hharm U
    have hpair : (∑ p₁ ∈ T, ∑ p₂ ∈ T, (Nat.lcm p₁.1 p₂.1 : ℝ)⁻¹) ≤ K := by
      calc
        _ ≤ ∑ p₁ ∈ T, ∑ p₂ ∈ T,
            ((p₁.1 : ℝ)⁻¹ * (p₂.1 : ℝ)⁻¹ +
              if 1 < Nat.gcd p₁.1 p₂.1 then (Nat.lcm p₁.1 p₂.1 : ℝ)⁻¹ else 0) := by
          apply Finset.sum_le_sum
          intro p₁ hp₁
          apply Finset.sum_le_sum
          intro p₂ _
          by_cases hg : 1 < Nat.gcd p₁.1 p₂.1
          · rw [ite_eq_left hg]
            exact le_add_of_nonneg_left (by positivity)
          · have hcopair : Nat.Coprime p₁.1 p₂.1 :=
              (Nat.le_of_not_gt hg).antisymm (Nat.gcd_pos_of_pos_left _ (hT p₁ hp₁).1)
            simp [hg, hcopair.lcm_eq_mul, mul_comm]
        _ = (∑ p ∈ T, (p.1 : ℝ)⁻¹) ^ 2 +
            ∑ p₁ ∈ T, ∑ p₂ ∈ T.filter (fun p₂ => 1 < Nat.gcd p₁.1 p₂.1),
              (Nat.lcm p₁.1 p₂.1 : ℝ)⁻¹ := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_filter, pow_two,
            Finset.sum_mul_sum]
        _ ≤ H ^ 2 + H ^ 2 * H :=
          add_le_add (pow_le_pow_left₀ (by positivity) hTsum 2) (by
            simpa only [H, zero_div, add_zero, mul_one] using
              rough_moduli_noncoprime_lcm_sum_le T r U 2 0 le_rfl le_rfl hT
                (fun _ _ _ ht _ => ht.two_le))
        _ = K := by dsimp [K]; ring
    change (∑ p₁ ∈ T, ∑ p₂ ∈ T, C r p₁ p₂) ≤ _
    calc
      _ ≤ ∑ p₁ ∈ T, ∑ p₂ ∈ T,
          ((X : ℝ) / (r : ℝ) * (Nat.lcm p₁.1 p₂.1 : ℝ)⁻¹ + 1) := by
        apply Finset.sum_le_sum
        intro p₁ hp₁
        apply Finset.sum_le_sum
        intro p₂ hp₂
        calc
          C r p₁ p₂ ≤ (X : ℝ) / ((r * Nat.lcm p₁.1 p₂.1 : ℕ) : ℝ) + 1 :=
            diagonal_product_indicator_card_le X p₁.1 p₂.1 r a b₁ b₂
              (hT p₁ hp₁).1 (hT p₂ hp₂).1 (Finset.mem_Icc.mp (hI hr)).1
              (hTcop p₁ hp₁) (hTcop p₂ hp₂)
          _ = _ := by rw [Nat.cast_mul, div_mul_eq_div_mul_one_div, one_div]
      _ = (X : ℝ) / (r : ℝ) *
          (∑ p₁ ∈ T, ∑ p₂ ∈ T, (Nat.lcm p₁.1 p₂.1 : ℝ)⁻¹) +
            (T.card : ℝ) ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          nsmul_eq_mul, mul_one]
        ring
      _ ≤ (X : ℝ) / (r : ℝ) * K + (U : ℝ) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hpair (by positivity))
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hcardT) 2)
  change (∑ r ∈ I, ∑ p₁ ∈ S.filter (fun p => p.2 = r),
    ∑ p₂ ∈ S.filter (fun p => p.2 = r), C r p₁ p₂) ≤ _
  calc
    _ ≤ ∑ r ∈ I, ((X : ℝ) / (r : ℝ) * K + (U : ℝ) ^ 2) :=
      Finset.sum_le_sum hfiber
    _ = (X : ℝ) * K * (∑ r ∈ I, (r : ℝ)⁻¹) +
        (I.card : ℝ) * (U : ℝ) ^ 2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    _ ≤ (X : ℝ) * K * (1 + Real.log (V : ℝ)) +
        (V : ℝ) * (U : ℝ) ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hIinv (by dsimp [K, H]; positivity))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hIcard) (sq_nonneg _))
    _ = _ := by dsimp [K, H]; ring

open Classical in
theorem mixedFiberMass_diagonal_family_subpower_majorant
    (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Finset (ℕ × ℕ)) (sm : Finset ℕ) (w : ℕ → ℝ)
        (β : ℕ →₀ ℂ) (c : ℕ × ℕ → ℂ)
        (M N U V : ℕ) (B W : ℝ),
        0 ≤ B → 0 ≤ W →
        sm ⊆ Finset.Icc 1 M → β.support ⊆ Finset.Icc 1 N →
        (∀ n ∈ β.support, ‖β n‖ ≤ B * (n.divisors.card : ℝ) ^ d) →
        (∀ m ∈ sm, |w m| ≤ W) → (∀ p ∈ S, ‖c p‖ ≤ 1) →
        (∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ U ∧ 1 ≤ p.2 ∧ p.2 ≤ V) →
        (∀ p ∈ S, Nat.Coprime p.1 p.2) →
        ∀ a b₁ b₂ : ℕ,
          (∑ r ∈ S.image Prod.snd,
            ∑ p₁ ∈ S.filter (fun p => p.2 = r),
              ∑ p₂ ∈ S.filter (fun p => p.2 = r),
                ‖c p₁ * star (c p₂) *
                  (∑ n ∈ β.support, β n * star (β n) *
                    (mixedFiberMass sm w p₁.1 p₂.1 r a b₁ b₂ n n : ℂ))‖) ≤
            C * B ^ 2 * W * ((M * N : ℕ) : ℝ) ^ ρ *
              (((M * N : ℕ) : ℝ) * (1 + Real.log (V : ℝ)) *
                (1 + Real.log (U : ℝ)) ^ 2 * (2 + Real.log (U : ℝ)) +
                (V : ℝ) * (U : ℝ) ^ 2) := by
  obtain ⟨C, hC, hdiv⟩ := exists_divisorPower_bound (2 * d + 1) hρ
  refine ⟨C, hC, ?_⟩
  intro S sm w β c M N U V B W hB hW hsm hsupport hβ hw hc hS hcop a b₁ b₂
  let X : ℕ := M * N
  let count : ℕ → (ℕ × ℕ) → (ℕ × ℕ) → ℝ := fun r p₁ p₂ =>
    (((Finset.Icc 1 X).filter (fun s =>
      Nat.Coprime s (p₁.1 * r) ∧ Nat.Coprime s (p₂.1 * r) ∧
        s % r = a % r ∧ s % p₁.1 = b₁ % p₁.1 ∧ s % p₂.1 = b₂ % p₂.1)).card : ℝ)
  let K : ℝ := C * B ^ 2 * W * (X : ℝ) ^ ρ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpair (r : ℕ) (p₁ p₂ : ℕ × ℕ) (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) :
      ‖c p₁ * star (c p₂) *
        (∑ n ∈ β.support, β n * star (β n) *
          (mixedFiberMass sm w p₁.1 p₂.1 r a b₁ b₂ n n : ℂ))‖ ≤ K * count r p₁ p₂ := by
    have hcoef : ‖c p₁ * star (c p₂)‖ ≤ 1 := by
      rw [norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hc p₁ hp₁)).trans (hc p₂ hp₂)
    have hsum :
        (∑ s ∈ Finset.Icc 1 X,
          if Nat.Coprime s (p₁.1 * r) ∧ Nat.Coprime s (p₂.1 * r) ∧
              s % r = a % r ∧ s % p₁.1 = b₁ % p₁.1 ∧ s % p₂.1 = b₂ % p₂.1
          then (s.divisors.card : ℝ) ^ (2 * d + 1) else 0) ≤
          (C * (X : ℝ) ^ ρ) * count r p₁ p₂ := by
      rw [← Finset.sum_filter]
      refine (Finset.sum_le_card_nsmul _ _ (C * (X : ℝ) ^ ρ) ?_).trans_eq ?_
      · intro s hs
        have hsI := Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
        exact (hdiv s (Nat.ne_of_gt hsI.1)).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg s)
              (Nat.cast_le.mpr hsI.2) hρ.le) hC.le)
      · simp only [nsmul_eq_mul, count, mul_comm]
    calc
      _ = ‖c p₁ * star (c p₂)‖ *
          ‖∑ n ∈ β.support, β n * star (β n) *
            (mixedFiberMass sm w p₁.1 p₂.1 r a b₁ b₂ n n : ℂ)‖ := norm_mul _ _
      _ ≤ ‖∑ n ∈ β.support, β n * star (β n) *
          (mixedFiberMass sm w p₁.1 p₂.1 r a b₁ b₂ n n : ℂ)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hcoef
      _ ≤ B ^ 2 * W * ∑ s ∈ Finset.Icc 1 X,
          if Nat.Coprime s (p₁.1 * r) ∧ Nat.Coprime s (p₂.1 * r) ∧
              s % r = a % r ∧ s % p₁.1 = b₁ % p₁.1 ∧ s % p₂.1 = b₂ % p₂.1
          then (s.divisors.card : ℝ) ^ (2 * d + 1) else 0 :=
        mixedFiberMass_diagonal_divisor_majorant
          sm w β M N d B W hB hW hsm hsupport hβ hw p₁.1 p₂.1 r a b₁ b₂
      _ ≤ B ^ 2 * W * ((C * (X : ℝ) ^ ρ) * count r p₁ p₂) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg (sq_nonneg B) hW)
      _ = K * count r p₁ p₂ := by dsimp [K]; ring
  calc
    _ ≤ ∑ r ∈ S.image Prod.snd,
        ∑ p₁ ∈ S.filter (fun p => p.2 = r),
          ∑ p₂ ∈ S.filter (fun p => p.2 = r), K * count r p₁ p₂ :=
      Finset.sum_le_sum fun r _ =>
        Finset.sum_le_sum fun p₁ hp₁ =>
          Finset.sum_le_sum fun p₂ hp₂ =>
            hpair r p₁ p₂ (Finset.mem_filter.mp hp₁).1 (Finset.mem_filter.mp hp₂).1
    _ = K * (∑ r ∈ S.image Prod.snd,
        ∑ p₁ ∈ S.filter (fun p => p.2 = r),
          ∑ p₂ ∈ S.filter (fun p => p.2 = r), count r p₁ p₂) := by
      simp only [Finset.mul_sum]
    _ ≤ K * ((X : ℝ) * (1 + Real.log (V : ℝ)) *
        (1 + Real.log (U : ℝ)) ^ 2 * (2 + Real.log (U : ℝ)) +
          (V : ℝ) * (U : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left
        (diagonal_product_indicator_family_sum_le S X U V a b₁ b₂ hS hcop) hK

-- PrimeGaps186.lean 80004 .. 80013
theorem norm_convolution_le_sum
    {R : Type*} [SeminormedRing R]
    (f g : ArithmeticFunction R) (F G : ℕ → ℝ)
    (hf : ∀ n, ‖f n‖ ≤ F n)
    (hg : ∀ n, ‖g n‖ ≤ G n) (n : ℕ) :
    ‖(f * g) n‖ ≤
      ∑ p ∈ n.divisorsAntidiagonal, F p.1 * G p.2 := by
  rw [ArithmeticFunction.mul_apply]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun p _ => norm_mul_le_of_le (hf p.1) (hg p.2))

-- PrimeGaps186.lean 80027 .. 80057
theorem convolution_growth_bound {R : Type*} [SeminormedRing R]
    (f g : ArithmeticFunction R)
    {C D L : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (a b e fexp : ℕ)
    (hf : ∀ n, ‖f n‖ ≤ C * (n.divisors.card : ℝ) ^ a * L ^ e)
    (hg : ∀ n, ‖g n‖ ≤ D * (n.divisors.card : ℝ) ^ b * L ^ fexp)
    (n : ℕ) :
    ‖(f * g) n‖ ≤
      C * D * (n.divisors.card : ℝ) ^ (a + b + 1) * L ^ (e + fexp) := by
  calc
    ‖(f * g) n‖ ≤ ∑ p ∈ n.divisorsAntidiagonal,
        (C * (p.1.divisors.card : ℝ) ^ a * L ^ e) *
          (D * (p.2.divisors.card : ℝ) ^ b * L ^ fexp) :=
      norm_convolution_le_sum f g
        (fun d ↦ C * (d.divisors.card : ℝ) ^ a * L ^ e)
        (fun d ↦ D * (d.divisors.card : ℝ) ^ b * L ^ fexp) hf hg n
    _ ≤ ∑ _p ∈ n.divisorsAntidiagonal,
        C * D * (n.divisors.card : ℝ) ^ (a + b) * L ^ (e + fexp) := by
      apply Finset.sum_le_sum
      intro p hp
      have hn := (Nat.mem_divisorsAntidiagonal.mp hp).2
      have hleft := Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hp)
      have hright := Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hp)
      calc
        _ ≤ (C * (n.divisors.card : ℝ) ^ a * L ^ e) *
            (D * (n.divisors.card : ℝ) ^ b * L ^ fexp) := by gcongr
        _ = _ := by rw [pow_add, pow_add]; ring
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← Nat.map_div_right_divisors,
        Finset.card_map, pow_succ]
      ring

-- PrimeGaps186.lean 86655 .. 86693
theorem finiteConvolution_filter_coprime
    (α β : ℕ →₀ ℂ) (h : ℕ) :
    (finiteConvolution α β).filter (fun n : ℕ => Nat.Coprime n h) =
      finiteConvolution
        (α.filter (fun n : ℕ => Nat.Coprime n h))
        (β.filter (fun n : ℕ => Nat.Coprime n h)) := by
  apply Finsupp.ext
  intro k
  simp only [finiteConvolution, Finsupp.filter_apply, MonoidAlgebra.coeff_mul,
    Finsupp.sum, Finsupp.support_filter, Finset.sum_filter,
    Finset.ite_sum_zero]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  by_cases hprod : m * n = k
  · subst k
    simp only [Nat.coprime_mul_iff_left]
    simp +contextual [Nat.Coprime, ite_and]
  · simp [hprod]

theorem meanTerm_eq_fullDiscrepancy_filter_coprime
    (f : ℕ →₀ ℂ) (q r a : ℕ) (hqr : Nat.Coprime q r) :
    meanTerm f q r a =
      fullDiscrepancy (f.filter (fun n : ℕ => Nat.Coprime n q)) r a /
        (q.totient : ℂ) := by
  have hprogress :
      progressionMass (f.filter (fun n : ℕ => Nat.Coprime n q)) r a =
        coprimeProgressionMass f q r a := by
    simp +contextual [progressionMass, coprimeProgressionMass, Finsupp.filter_apply,
      Finset.sum_filter, Nat.Coprime, ← ite_and, and_comm]
  have hreduced :
      reducedMass (f.filter (fun n : ℕ => Nat.Coprime n q)) r =
        reducedMass f (q * r) := by
    simp only [reducedMass, Finsupp.support_filter, Finsupp.filter_apply,
      Finset.sum_filter, Nat.coprime_mul_iff_right]
    simp +contextual [Nat.Coprime, ite_and]
  rw [meanTerm, fullDiscrepancy, hprogress, hreduced, Nat.totient_mul hqr,
    Nat.cast_mul, sub_div, div_right_comm, div_div]

-- PrimeGaps186.lean 94160 .. 94259
open Classical in
theorem opening_gcd_average (G : Finset ℕ) (Q L : ℕ)
    (hG : ∀ g ∈ G, 0 < g ∧ g ≤ Q) :
    (∑ g ∈ G, ∑ ℓ ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ)).erase 0,
      (Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ)) ≤
      2 * (L : ℝ) * (harmonic Q : ℝ) ^ 2 := by
  have hwindow :
      (Finset.Icc (-(L : ℤ)) (L : ℤ)).erase 0 =
        Finset.Icc (1 : ℤ) (L : ℤ) ∪ Finset.Icc (-(L : ℤ)) (-1) := by
    ext ℓ
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisjoint : Disjoint (Finset.Icc (1 : ℤ) (L : ℤ))
      (Finset.Icc (-(L : ℤ)) (-1)) := by
    rw [Finset.disjoint_left]
    intro ℓ hpos hneg
    simp only [Finset.mem_Icc] at hpos hneg
    omega
  have hSigned (g : ℕ) :
      (∑ ℓ ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ)).erase 0,
        (Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ)) =
        2 * ((∑ h ∈ Finset.Icc 1 L, (Nat.gcd g h : ℝ)) / (g : ℝ)) := by
    have hpos :
        (∑ h ∈ Finset.Icc 1 L, (Nat.gcd g h : ℝ) / (g : ℝ)) =
          ∑ ℓ ∈ Finset.Icc (1 : ℤ) (L : ℤ),
            (Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ) := by
      refine Finset.sum_bij (fun h _ => (h : ℤ)) ?_ ?_ ?_ ?_
      · intro h hh
        exact Finset.mem_Icc.mpr
          ⟨by exact_mod_cast (Finset.mem_Icc.mp hh).1,
            by exact_mod_cast (Finset.mem_Icc.mp hh).2⟩
      · intro h₁ _ h₂ _ he
        exact_mod_cast he
      · intro ℓ hℓ
        have hℓbounds := Finset.mem_Icc.mp hℓ
        have hℓcast : (ℓ.toNat : ℤ) = ℓ :=
          Int.toNat_of_nonneg (by omega)
        refine ⟨ℓ.toNat, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hℓcast⟩ <;> omega
      · intro h _
        simp only [Int.gcd_natCast_natCast]
    have hneg :
        (∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (-1),
          (Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ)) =
          ∑ ℓ ∈ Finset.Icc (1 : ℤ) (L : ℤ),
            (Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ) := by
      refine Finset.sum_bij (fun ℓ _ => -ℓ) ?_ ?_ ?_ ?_
      · intro ℓ hℓ
        simp only [Finset.mem_Icc] at hℓ ⊢
        omega
      · intro ℓ₁ _ ℓ₂ _ he
        exact neg_injective he
      · intro ℓ hℓ
        refine ⟨-ℓ, ?_, neg_neg ℓ⟩
        simp only [Finset.mem_Icc] at hℓ ⊢
        omega
      · intro ℓ _
        simp only [Int.gcd_neg]
    rw [hwindow, Finset.sum_union hdisjoint, hneg]
    simp_rw [← hpos, ← Finset.sum_div]
    ring
  have hsubset : G ⊆ Finset.Icc 1 Q := by
    intro g hg
    exact Finset.mem_Icc.mpr (hG g hg)
  calc
    _ ≤ ∑ g ∈ G, 2 * (L : ℝ) * ((g.divisors.card : ℝ) / (g : ℝ)) := by
      apply Finset.sum_le_sum
      intro g hg
      rw [hSigned]
      calc
        _ ≤ 2 * (((L : ℝ) * (g.divisors.card : ℝ)) / (g : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right
              (reciprocal_differencing_gcd_sums g L (hG g hg).1).1
              (Nat.cast_nonneg g)) (by norm_num)
        _ = _ := by ring
    _ ≤ ∑ g ∈ Finset.Icc 1 Q,
        2 * (L : ℝ) * ((g.divisors.card : ℝ) / (g : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)
    _ = 2 * (L : ℝ) *
        ∑ g ∈ Finset.Icc 1 Q, (g.divisors.card : ℝ) / (g : ℝ) := by
      rw [Finset.mul_sum]
    _ ≤ 2 * (L : ℝ) *
        ∑ g ∈ Finset.Icc 1 Q,
          (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 2) g : ℝ) /
            (g : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro g hg
      have hcard : g.divisors.card ≤
          ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 2) g := by
        simpa only [pow_one] using
          card_divisors_pow_le_zeta_pow 1 g
            (Finset.mem_Icc.mp hg).1
      have hcardReal : (g.divisors.card : ℝ) ≤
          (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 2) g : ℝ) := by
        exact_mod_cast hcard
      exact div_le_div_of_nonneg_right hcardReal (Nat.cast_nonneg g)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_zeta_pow_div_le_harmonic_pow 2 Q)
      (by positivity)

-- PrimeGaps186.lean 103395 .. 103576
open Classical in
theorem weighted_shortInterval_fullDiscrepancy_bound
    (Y K k X Q J r : ℕ) (hY : 2 ≤ Y) (hX : X ≤ Y ^ K) (hQ : 1 ≤ Q)
    (L : ℝ) (hL : 0 ≤ L)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 Q)
    (a : ℕ → ℕ) (ha : ∀ q ∈ S, Nat.Coprime (a q) q)
    (lo hi : Fin r → ℕ)
    (hinterval : ∀ i, 1 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ X + 1)
    (u : ℕ →₀ ℂ)
    (hsupport : ∀ n ∈ u.support, ∃ i, lo i ≤ n ∧ n < hi i)
    (henvelope : ∀ n ∈ u.support,
      ‖u n‖ ≤ L * (n.divisors.card : ℝ) ^ k) :
    (∑ q ∈ S, (q.divisors.card : ℝ) ^ J *
      ‖fullDiscrepancy u q (a q)‖) ≤
      (2 : ℝ) ^ (K * k + 1) * L *
        ((∑ i : Fin r, ((hi i - lo i : ℕ) : ℝ)) +
          (r : ℝ) * (Y ^ 2 : ℕ) * (Q + 1 : ℕ)) *
        (1 + Real.log (Y ^ 2 : ℕ)) ^ (2 ^ (K * k)) *
        (1 + Real.log (Q : ℝ)) ^ (2 ^ (J + 1)) := by
  have hmoment (e Z : ℕ) (hZ : 1 ≤ Z) :
      (∑ d ∈ Finset.Icc 1 Z, (d.divisors.card : ℝ) ^ e) ≤
        (Z : ℝ) * (1 + Real.log (Z : ℝ)) ^ (2 ^ e) := by
    refine (sum_card_divisors_pow_le_mul_log_pow e Z).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg Z)
    apply pow_le_pow_right₀
    · exact le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hZ))
    · exact Nat.sub_le _ _
  let Z := Y ^ 2
  let R := (2 : ℝ) ^ (K * k) * (1 + Real.log (Z : ℝ)) ^ (2 ^ (K * k))
  let H : ℝ := ∑ i : Fin r, ((hi i - lo i : ℕ) : ℝ)
  let W := (1 + Real.log (Q : ℝ)) ^ (2 ^ (J + 1))
  have hZ : 1 ≤ Z := one_le_pow₀ (by omega : 1 ≤ Y)
  have hZlog : 1 ≤ 1 + Real.log (Z : ℝ) :=
    le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hZ))
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hQlog : 1 ≤ 1 + Real.log (Q : ℝ) :=
    le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hQ))
  have hW : 0 ≤ W := pow_nonneg (zero_le_one.trans hQlog) _
  have hcover (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) :
      (∑ n ∈ u.support, w n) ≤ ∑ i : Fin r, ∑ n ∈ Finset.Ico (lo i) (hi i), w n := by
    calc
      _ ≤ ∑ n ∈ u.support, ∑ i : Fin r,
          if n ∈ Finset.Ico (lo i) (hi i) then w n else 0 := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨i, hni⟩ := hsupport n hn
        calc
          w n = (if n ∈ Finset.Ico (lo i) (hi i) then w n else 0) := by
            rw [ite_eq_left (Finset.mem_Ico.mpr hni)]
          _ ≤ _ := Finset.single_le_sum
            (f := fun j : Fin r => if n ∈ Finset.Ico (lo j) (hi j) then w n else 0)
            (fun j _ => by split_ifs <;> first | exact hw n | exact le_rfl)
            (Finset.mem_univ i)
      _ = ∑ i : Fin r, ∑ n ∈ u.support.filter (fun n => n ∈ Finset.Ico (lo i) (hi i)),
          w n := by rw [Finset.sum_comm]; simp only [Finset.sum_filter]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun n hn => (Finset.mem_filter.mp hn).2) (fun n _ _ => hw n)
  have hprogress (q v : ℕ) (hq : 0 < q) (hv : Nat.Coprime v q) :
      (∑ n ∈ u.support, if n % q = v % q then (n.divisors.card : ℝ) ^ k else 0) ≤
        R * (H / q + (r : ℝ) * Z) := by
    calc
      _ ≤ ∑ i : Fin r, ∑ n ∈ Finset.Ico (lo i) (hi i),
          if n % q = v % q then (n.divisors.card : ℝ) ^ k else 0 :=
        hcover _ (fun n => by split_ifs <;> positivity)
      _ = ∑ i : Fin r, ∑ n ∈ (Finset.Ico (lo i) (hi i)).filter
          (fun n => n % q = v % q), (n.divisors.card : ℝ) ^ k := by
        simp only [Finset.sum_filter]
      _ ≤ ∑ i : Fin r, R * (((hi i - lo i : ℕ) : ℝ) / q + Z) := by
        apply Finset.sum_le_sum
        intro i _
        exact sum_Ico_card_divisors_pow_modEq_le Y K k X hY hX
          (lo i) (hi i) q v (hinterval i).1 (hinterval i).2.1
          (hinterval i).2.2 hq hv
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_div]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hall : (∑ n ∈ u.support, (n.divisors.card : ℝ) ^ k) ≤
      R * (H + (r : ℝ) * Z) := by
    simpa only [Nat.mod_one, ite_true, Nat.cast_one, div_one] using
      hprogress 1 0 (by decide) (by decide)
  have hnormmask (p : ℕ → Prop) [DecidablePred p] :
      ‖∑ n ∈ u.support, if p n then u n else 0‖ ≤
        L * ∑ n ∈ u.support, if p n then (n.divisors.card : ℝ) ^ k else 0 := by
    rw [Finset.mul_sum]
    apply norm_sum_le_of_le
    intro n hn
    by_cases hp : p n
    · simpa only [ite_eq_left hp] using henvelope n hn
    · simp only [ite_eq_right hp, norm_zero, mul_zero, le_refl]
  have hpoint (q : ℕ) (hqS : q ∈ S) :
      ‖fullDiscrepancy u q (a q)‖ ≤
        L * R * (H / q + (r : ℝ) * Z + (H + (r : ℝ) * Z) / q.totient) := by
    have hq : 0 < q := (Finset.mem_Icc.mp (hS hqS)).1
    have hfirst : ‖progressionMass u q (a q)‖ ≤
        L * R * (H / q + (r : ℝ) * Z) :=
      (hnormmask (fun n => n % q = a q % q)).trans
        (by simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left (hprogress q (a q) hq (ha q hqS)) hL)
    have hsecond : ‖reducedMass u q‖ ≤
        L * R * (H + (r : ℝ) * Z) := by
      refine (hnormmask (fun n => Nat.Coprime n q)).trans ?_
      calc
        _ ≤ L * ∑ n ∈ u.support, (n.divisors.card : ℝ) ^ k := by
          apply mul_le_mul_of_nonneg_left _ hL
          apply Finset.sum_le_sum
          intro n _
          split_ifs <;> first | exact le_rfl | positivity
        _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hall hL
    rw [fullDiscrepancy]
    calc
      _ ≤ L * R * (H / q + (r : ℝ) * Z) +
          (L * R * (H + (r : ℝ) * Z)) / q.totient := norm_sub_le_of_le hfirst (by
        rw [norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right hsecond (Nat.cast_nonneg _))
      _ = _ := by ring
  have hJlog : (1 + Real.log (Q : ℝ)) ^ (2 ^ J) ≤ W :=
    pow_le_pow_right₀ hQlog (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (Nat.le_succ J))
  have hSrec (e : ℕ) :
      (∑ q ∈ S, (q.divisors.card : ℝ) ^ e / q) ≤
        (1 + Real.log (Q : ℝ)) ^ (2 ^ e) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hS (fun q _ _ => by positivity)).trans
      (sum_card_divisors_pow_div_le_log_pow e Q)
  have hrecJ : (∑ q ∈ S, (q.divisors.card : ℝ) ^ J / q) ≤ W :=
    (hSrec J).trans hJlog
  have hsumJ : (∑ q ∈ S, (q.divisors.card : ℝ) ^ J) ≤ (Q : ℝ) * W := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hS (fun q _ _ => by positivity)).trans ?_
    exact (hmoment J Q hQ).trans (mul_le_mul_of_nonneg_left hJlog (Nat.cast_nonneg Q))
  have htotJ : (∑ q ∈ S, (q.divisors.card : ℝ) ^ J / q.totient) ≤ W := by
    calc
      _ ≤ ∑ q ∈ S, (q.divisors.card : ℝ) ^ (J + 1) / q := by
        apply Finset.sum_le_sum
        intro q hqS
        have hq : (0 : ℝ) < q := by exact_mod_cast (Finset.mem_Icc.mp (hS hqS)).1
        calc
          _ = ((q.divisors.card : ℝ) ^ J / q) * ((q : ℝ) / q.totient) :=
            (div_mul_div_cancel₀ hq.ne').symm
          _ ≤ ((q.divisors.card : ℝ) ^ J / q) * (q.divisors.card : ℝ) :=
            mul_le_mul_of_nonneg_left (div_totient_le_card_divisors q) (by positivity)
          _ = _ := by rw [pow_succ]; ring
      _ ≤ W := hSrec (J + 1)
  calc
    _ ≤ ∑ q ∈ S, (q.divisors.card : ℝ) ^ J *
        (L * R * (H / q + (r : ℝ) * Z + (H + (r : ℝ) * Z) / q.totient)) := by
      apply Finset.sum_le_sum
      intro q hq
      exact mul_le_mul_of_nonneg_left (hpoint q hq) (by positivity)
    _ = L * R * ∑ q ∈ S,
        (H * ((q.divisors.card : ℝ) ^ J / q) +
          (r : ℝ) * Z * (q.divisors.card : ℝ) ^ J +
          (H + (r : ℝ) * Z) * ((q.divisors.card : ℝ) ^ J / q.totient)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ = L * R *
        (H * (∑ q ∈ S, (q.divisors.card : ℝ) ^ J / q) +
          (r : ℝ) * Z * (∑ q ∈ S, (q.divisors.card : ℝ) ^ J) +
          (H + (r : ℝ) * Z) * (∑ q ∈ S, (q.divisors.card : ℝ) ^ J / q.totient)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ L * R * (H * W + (r : ℝ) * Z * ((Q : ℝ) * W) +
        (H + (r : ℝ) * Z) * W) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hL hR)
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hrecJ hH)
          (mul_le_mul_of_nonneg_left hsumJ (by positivity)))
        (mul_le_mul_of_nonneg_left htotJ (by positivity))
    _ = L * R * (2 * H + (r : ℝ) * Z * ((Q : ℝ) + 1)) * W := by ring
    _ ≤ L * R * (2 * (H + (r : ℝ) * Z * ((Q : ℝ) + 1))) * W := by
      apply mul_le_mul_of_nonneg_right _ hW
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hL hR)
      have hz : 0 ≤ (r : ℝ) * Z * ((Q : ℝ) + 1) := by positivity
      linarith
    _ = _ := by
      rw [pow_succ (2 : ℝ) (K * k)]
      dsimp only [R, H, W, Z]
      push_cast
      ring

-- PrimeGaps186.lean 103825 .. 104051
theorem exceptional_smallPrimePart_fullDiscrepancy_log_saving
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (k J : ℕ) (E Cscale : ℝ) (hCscale : 1 ≤ Cscale)
    (A : ℝ) (hA : 0 < A) :
    ∃ K X₀ : ℝ, 0 < K ∧ Real.exp 1 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
      ∀ L : ℝ, 0 ≤ L →
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 ⌊x ^ θ⌋₊ →
      ∀ a : ℕ → ℕ, (∀ q ∈ S, Nat.Coprime (a q) q) →
      ∀ u : ℕ →₀ ℂ,
        (∀ n ∈ u.support, 0 < n ∧ (n : ℝ) ≤ Cscale * x) →
        (∀ n ∈ u.support,
          ‖u n‖ ≤ L * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ E) →
        (∑ q ∈ S.filter (fun q : ℕ =>
            Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) <
              (smallPrimePart
                ⌊Real.exp ((Real.log x) ^ (1 / 3 : ℝ))⌋₊ q : ℝ)),
          (q.divisors.card : ℝ) ^ J *
            ‖fullDiscrepancy u q (a q)‖) ≤
              K * L * x / (Real.log x) ^ A := by
  classical
  obtain ⟨P, Kraw, hKraw, hprogression⟩ :=
    long_progression_card_divisors_pow_bound θ hθ0 hθ1 k Cscale hCscale
  let R : ℕ := 2 ^ (J + 2)
  let T : ℝ := E + (P : ℝ) + (R : ℝ)
  let K : ℝ := (2 : ℝ) ^ (R + 1) * Kraw
  have hK : 0 < K := by dsimp only [K]; positivity
  have hdecay : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 1 ≤ x ∧
      (Real.log x) ^ (T + A) *
        Real.exp (-(Real.log 2 * (Real.log x) ^ (1 / 3 : ℝ))) ≤ 1 := by
    have hroot : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ (1 / 3 : ℝ))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        Real.tendsto_log_atTop
    have hlim :=
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 * (T + A))
        (Real.log 2) (Real.log_pos (by norm_num : (1 : ℝ) < 2))).comp hroot
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1),
      hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))]
      with x hx hsmall
    have hxpos : 0 < x := (Real.exp_pos 1).trans_le hx
    have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hx
    have hrootpow : ((Real.log x) ^ (1 / 3 : ℝ)) ^ (3 * (T + A)) =
        (Real.log x) ^ (T + A) := by
      rw [← Real.rpow_mul (zero_le_one.trans hlog1)]
      congr 1
      ring
    refine ⟨hx, ?_⟩
    simpa only [Function.comp_apply, hrootpow, neg_mul] using hsmall
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hdecay
  refine ⟨K, X₀, hK, (hX₀ X₀ le_rfl).1, ?_⟩
  intro x hx L hL S hS a ha u hsupport henvelope
  obtain ⟨hxexp, hsmall⟩ := hX₀ x hx
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxexp
  have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hxexp
  have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxexp
  have hlogpos : 0 < Real.log x := zero_lt_one.trans_le hlog1
  have hLA : 0 < (Real.log x) ^ A :=
    zero_lt_one.trans_le (Real.one_le_rpow hlog1 hA.le)
  let Q : ℕ := ⌊x ^ θ⌋₊
  let B : ℝ := L * (Real.log x) ^ E
  let F : ℝ := B * Kraw * x * (Real.log x) ^ P
  let V : Finset ℕ := S.filter (fun q : ℕ =>
    Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) <
      (smallPrimePart
        ⌊Real.exp ((Real.log x) ^ (1 / 3 : ℝ))⌋₊ q : ℝ))
  have hB : 0 ≤ B := mul_nonneg hL (Real.rpow_nonneg hlogpos.le E)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hqone : (1 : ℝ) ≤ x ^ θ := Real.one_le_rpow hx1 hθ0.le
  have hQ1 : 1 ≤ Q := (Nat.one_le_floor_iff _).mpr hqone
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr (zero_lt_one.trans_le hQ1)
  have hQbound : (Q : ℝ) ≤ x ^ θ := Nat.floor_le (Real.rpow_nonneg hxpos.le θ)
  have hQx : (Q : ℝ) ≤ x := hQbound.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx1 hθ1.le)
  have hlogQ0 : 0 ≤ 1 + Real.log (Q : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hQ1))
  have hlogQ : 1 + Real.log (Q : ℝ) ≤ 2 * Real.log x := by
    have h := Real.log_le_log hQpos hQx
    linarith only [h, hlog1]
  have hsupportIcc : u.support ⊆ Finset.Icc 1 ⌈Cscale * x⌉₊ := by
    intro n hn
    obtain ⟨hnpos, hnupper⟩ := hsupport n hn
    refine Finset.mem_Icc.mpr ⟨hnpos, ?_⟩
    exact_mod_cast hnupper.trans (Nat.le_ceil (Cscale * x))
  have hprogress (q v : ℕ) (hq : 0 < q) (hqx : (q : ℝ) ≤ x ^ θ)
      (hv : Nat.Coprime v q) :
      (∑ n ∈ u.support, if n % q = v % q then (n.divisors.card : ℝ) ^ k else 0) ≤
        Kraw * x / q * (Real.log x) ^ P := by
    calc
      _ = ∑ n ∈ u.support.filter (fun n => n % q = v % q),
          (n.divisors.card : ℝ) ^ k := by rw [Finset.sum_filter]
      _ ≤ ∑ n ∈ (Finset.Icc 1 ⌈Cscale * x⌉₊).filter
          (fun n => n % q = v % q), (n.divisors.card : ℝ) ^ k := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          exact Finset.mem_filter.mpr
            ⟨hsupportIcc (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩
        · intro n _ _
          positivity
      _ ≤ _ := hprogression x hxexp q v hq hqx hv
  have hall : (∑ n ∈ u.support, (n.divisors.card : ℝ) ^ k) ≤
      Kraw * x * (Real.log x) ^ P := by
    simpa only [Nat.mod_one, ite_true, Nat.cast_one, div_one] using
      hprogress 1 0 (by decide) (by simpa only [Nat.cast_one] using hqone) (by decide)
  have hnormmask (p : ℕ → Prop) [DecidablePred p] :
      ‖∑ n ∈ u.support, if p n then u n else 0‖ ≤
        B * ∑ n ∈ u.support, if p n then (n.divisors.card : ℝ) ^ k else 0 := by
    rw [Finset.mul_sum]
    apply norm_sum_le_of_le
    intro n hn
    by_cases hp : p n
    · simpa only [ite_eq_left hp, B, mul_assoc, mul_left_comm, mul_comm] using
        henvelope n hn
    · simp only [ite_eq_right hp, norm_zero, mul_zero, le_refl]
  have hpoint (q : ℕ) (hqS : q ∈ S) :
      ‖fullDiscrepancy u q (a q)‖ ≤
        2 * F * (q.divisors.card : ℝ) / q := by
    have hq : 0 < q := (Finset.mem_Icc.mp (hS hqS)).1
    have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hqx : (q : ℝ) ≤ x ^ θ :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp (hS hqS)).2).trans hQbound
    have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
    have hφq : (q.totient : ℝ) ≤ q := Nat.cast_le.mpr (Nat.totient_le q)
    have hfirst : ‖progressionMass u q (a q)‖ ≤ F / q := by
      calc
        _ ≤ B * ∑ n ∈ u.support,
            if n % q = a q % q then (n.divisors.card : ℝ) ^ k else 0 :=
          hnormmask (fun n => n % q = a q % q)
        _ ≤ B * (Kraw * x / q * (Real.log x) ^ P) :=
          mul_le_mul_of_nonneg_left (hprogress q (a q) hq hqx (ha q hqS)) hB
        _ = F / q := by dsimp only [F]; ring
    have hsecond : ‖reducedMass u q‖ ≤ F := by
      calc
        _ ≤ B * ∑ n ∈ u.support,
            if Nat.Coprime n q then (n.divisors.card : ℝ) ^ k else 0 :=
          hnormmask (fun n => Nat.Coprime n q)
        _ ≤ B * ∑ n ∈ u.support, (n.divisors.card : ℝ) ^ k := by
          apply mul_le_mul_of_nonneg_left _ hB
          apply Finset.sum_le_sum
          intro n _
          split_ifs <;> first | exact le_rfl | positivity
        _ ≤ B * (Kraw * x * (Real.log x) ^ P) :=
          mul_le_mul_of_nonneg_left hall hB
        _ = F := by dsimp only [F]; ring
    rw [fullDiscrepancy]
    calc
      _ ≤ F / q + F / q.totient := norm_sub_le_of_le hfirst (by
        rw [norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right hsecond hφ.le)
      _ ≤ F / q.totient + F / q.totient :=
        add_le_add (div_le_div_of_nonneg_left hF hφ hφq) le_rfl
      _ = (2 * F / q) * ((q : ℝ) / q.totient) := by
        rw [div_mul_div_cancel₀ hqr.ne']
        ring
      _ ≤ (2 * F / q) * (q.divisors.card : ℝ) :=
        mul_le_mul_of_nonneg_left (div_totient_le_card_divisors q) (by positivity)
      _ = _ := by ring
  have hVsubset : V ⊆ (Finset.Icc 1 Q).filter (fun q : ℕ =>
      Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) <
        (smallPrimePart
          ⌊Real.exp ((Real.log x) ^ (1 / 3 : ℝ))⌋₊ q : ℝ)) := by
    intro q hq
    exact Finset.mem_filter.mpr
      ⟨hS (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
  have htail : (∑ q ∈ V, (q.divisors.card : ℝ) ^ (J + 1) / q) ≤
      Real.exp (-(Real.log 2 * (Real.log x) ^ (1 / 3 : ℝ))) *
        (1 + Real.log (Q : ℝ)) ^ R := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hVsubset
      (fun q _ _ => by positivity)).trans ?_
    simpa only [R, Nat.add_assoc] using
      exceptional_smallPrimePart_reciprocal_moment_bound x hxexp (J + 1) Q
  have hlogpower : (Real.log x) ^ T =
      (Real.log x) ^ E * (Real.log x) ^ P * (Real.log x) ^ R := by
    dsimp only [T]
    rw [Real.rpow_add hlogpos, Real.rpow_add hlogpos,
      Real.rpow_natCast, Real.rpow_natCast]
  have hscaled : (∑ q ∈ V, (q.divisors.card : ℝ) ^ J *
      ‖fullDiscrepancy u q (a q)‖) ≤
        K * L * x * (Real.log x) ^ T *
          Real.exp (-(Real.log 2 * (Real.log x) ^ (1 / 3 : ℝ))) := by
    calc
      _ ≤ ∑ q ∈ V, (q.divisors.card : ℝ) ^ J *
          (2 * F * (q.divisors.card : ℝ) / q) := by
        apply Finset.sum_le_sum
        intro q hq
        exact mul_le_mul_of_nonneg_left
          (hpoint q (Finset.mem_filter.mp hq).1) (by positivity)
      _ = 2 * F * ∑ q ∈ V, (q.divisors.card : ℝ) ^ (J + 1) / q := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        rw [pow_succ]
        ring
      _ ≤ 2 * F *
          (Real.exp (-(Real.log 2 * (Real.log x) ^ (1 / 3 : ℝ))) *
            (1 + Real.log (Q : ℝ)) ^ R) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ 2 * F *
          (Real.exp (-(Real.log 2 * (Real.log x) ^ (1 / 3 : ℝ))) *
            (2 * Real.log x) ^ R) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hlogQ0 hlogQ R) (Real.exp_pos _).le
      _ = _ := by
        rw [hlogpower, mul_pow]
        dsimp only [F, B, K]
        rw [pow_succ (2 : ℝ) R]
        ring
  have habsorb : (Real.log x) ^ T *
      Real.exp (-(Real.log 2 * (Real.log x) ^ (1 / 3 : ℝ))) ≤
        1 / (Real.log x) ^ A := by
    apply (le_div_iff₀ hLA).mpr
    calc
      _ = (Real.log x) ^ (T + A) *
          Real.exp (-(Real.log 2 * (Real.log x) ^ (1 / 3 : ℝ))) := by
        rw [Real.rpow_add hlogpos T A]
        ring
      _ ≤ 1 := hsmall
  calc
    _ ≤ K * L * x * (Real.log x) ^ T *
        Real.exp (-(Real.log 2 * (Real.log x) ^ (1 / 3 : ℝ))) := hscaled
    _ = K * L * x * ((Real.log x) ^ T *
        Real.exp (-(Real.log 2 * (Real.log x) ^ (1 / 3 : ℝ)))) := by ring
    _ ≤ K * L * x * (1 / (Real.log x) ^ A) :=
      mul_le_mul_of_nonneg_left habsorb (by positivity)
    _ = K * L * x / (Real.log x) ^ A := by ring

-- PrimeGaps186.lean 109367 .. 109505
open Classical in
theorem weighted_fullDiscrepancy_positiveSupport_log_growth
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (k J : ℕ) (E Cscale : ℝ) (hCscale : 1 ≤ Cscale) :
    ∃ P : ℕ, ∃ K : ℝ, 0 < K ∧
      ∀ x : ℝ, Real.exp 1 ≤ x →
      ∀ L : ℝ, 0 ≤ L →
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 ⌊x ^ θ⌋₊ →
      ∀ a : ℕ → ℕ, (∀ q ∈ S, Nat.Coprime (a q) q) →
      ∀ u : ℕ →₀ ℂ,
        (∀ n ∈ u.support, 0 < n ∧ (n : ℝ) ≤ Cscale * x) →
        (∀ n ∈ u.support,
          ‖u n‖ ≤ L * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ E) →
        (∑ q ∈ S, (q.divisors.card : ℝ) ^ J *
          ‖fullDiscrepancy u q (a q)‖) ≤
            K * L * x * (Real.log x) ^ P := by
  obtain ⟨κ, hκ⟩ := exists_nat_gt (max (3 : ℝ) (2 / (1 - θ)))
  have hκpos : (0 : ℝ) < κ := lt_of_lt_of_le (by positivity) hκ.le
  let α : ℝ := 2 / (κ : ℝ)
  let γ : ℝ := θ + α
  have hαpos : 0 < α := div_pos (by norm_num) hκpos
  have hαgap : α < 1 - θ :=
    (div_lt_comm₀ hκpos (sub_pos.mpr hθ1)).mpr ((le_max_right _ _).trans_lt hκ)
  have hα1 : α ≤ 1 := hαgap.le.trans (sub_le_self 1 hθ0.le)
  have hγ1 : γ < 1 := lt_sub_iff_add_lt'.mp hαgap
  let e : ℕ := ⌈E⌉₊
  let R : ℕ := 2 ^ (κ * k)
  let T : ℕ := 2 ^ (J + 1)
  let P : ℕ := e + R + T
  let cY : ℝ := 32 * Cscale
  have hcY1 : 1 ≤ cY := by dsimp only [cY]; linarith only [hCscale]
  have hcYpos : 0 < cY := zero_lt_one.trans_le hcY1
  have hlogcY : 0 ≤ Real.log cY := Real.log_nonneg hcY1
  let dY : ℝ := 2 + Real.log cY
  have hdYpos : 0 < dY := add_pos_of_pos_of_nonneg (by norm_num) hlogcY
  let F : ℝ := 2 ^ (κ * k + 1) * dY ^ R * 2 ^ T
  refine ⟨P, 66 * Cscale * F, by dsimp only [F]; positivity, ?_⟩
  intro x hx L hL S hS a ha u hsupport henvelope
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx
  have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hx
  have hlogE : (Real.log x) ^ E ≤ (Real.log x) ^ e := by
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le hlog1 (Nat.le_ceil E)
  let X : ℕ := ⌈Cscale * x⌉₊
  let t : ℝ := (X : ℝ) ^ (1 / (κ : ℝ))
  let Y : ℕ := 2 + ⌈t⌉₊
  let Q : ℕ := ⌊x ^ θ⌋₊
  have hCx1 : 1 ≤ Cscale * x := one_le_mul_of_one_le_of_one_le hCscale hx1
  have hX1r : (1 : ℝ) ≤ X := hCx1.trans (Nat.le_ceil _)
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hXupper : (X : ℝ) ≤ 2 * Cscale * x := by
    simpa only [X, mul_assoc] using
      (Nat.ceil_le_two_mul (a := Cscale * x) (by linarith only [hCx1]))
  have ht1 : 1 ≤ t := Real.one_le_rpow hX1r (by positivity)
  have hY : 2 ≤ Y := by dsimp only [Y]; omega
  have htY : t ≤ (Y : ℝ) := by
    simpa only [Y, Nat.cast_add, Nat.cast_ofNat] using
      (Nat.le_ceil t).trans (le_add_of_nonneg_left zero_le_two)
  have hYupper : (Y : ℝ) ≤ 4 * t := by
    have h := Nat.ceil_le_two_mul (a := t) (by linarith only [ht1])
    simp only [Y, Nat.cast_add, Nat.cast_ofNat]
    linarith only [h, ht1]
  have ht2 : t ^ 2 = (X : ℝ) ^ α := by
    simpa only [t, α, Nat.cast_ofNat, one_div_mul_eq_div] using
      (Real.rpow_mul_natCast hX0 (1 / (κ : ℝ)) 2).symm
  have hXscale : X ≤ Y ^ κ := by
    simpa only [Real.rpow_natCast, ← Nat.cast_pow, Nat.cast_le] using
      (Real.rpow_inv_le_iff_of_pos hX0 (Nat.cast_nonneg Y) hκpos).mp
        (by simpa only [t, one_div] using htY)
  have hCpow : (2 * Cscale) ^ α ≤ 2 * Cscale := Real.rpow_le_self_of_one_le
    (show (1 : ℝ) ≤ 2 * Cscale by linarith only [hCscale]) hα1
  have hY2 : ((Y ^ 2 : ℕ) : ℝ) ≤ 32 * Cscale * x ^ α := by
    calc
      _ = (Y : ℝ) ^ 2 := by simp only [Nat.cast_pow]
      _ ≤ (4 * t) ^ 2 := by gcongr
      _ = 16 * (X : ℝ) ^ α := by norm_num [mul_pow, ht2]
      _ ≤ 16 * (2 * Cscale * x) ^ α := by gcongr
      _ = 16 * (2 * Cscale) ^ α * x ^ α := by
        rw [Real.mul_rpow (by positivity) hxpos.le, mul_assoc]
      _ ≤ 16 * (2 * Cscale) * x ^ α := by gcongr
      _ = _ := by ring
  have hxθ1 : 1 ≤ x ^ θ := Real.one_le_rpow hx1 hθ0.le
  have hQ : 1 ≤ Q := (Nat.one_le_floor_iff _).mpr hxθ1
  have hQupper : (Q : ℝ) ≤ x ^ θ := Nat.floor_le (Real.rpow_nonneg hxpos.le _)
  have hQadd : ((Q + 1 : ℕ) : ℝ) ≤ 2 * x ^ θ := by
    simp only [Nat.cast_add, Nat.cast_one]
    linarith only [hQupper, hxθ1]
  have hxγ : x ^ γ ≤ x := Real.rpow_le_self_of_one_le hx1 hγ1.le
  have hsize : (X : ℝ) + ((Y ^ 2 : ℕ) : ℝ) * (Q + 1 : ℕ) ≤
      66 * Cscale * x := by
    calc
      _ ≤ 2 * Cscale * x + (32 * Cscale * x ^ α) * (2 * x ^ θ) := by gcongr
      _ = 2 * Cscale * x + 64 * Cscale * x ^ γ := by
        dsimp only [γ]; rw [Real.rpow_add hxpos]; ring
      _ ≤ 2 * Cscale * x + 64 * Cscale * x := by gcongr
      _ = _ := by ring
  have hxα : x ^ α ≤ x := Real.rpow_le_self_of_one_le hx1 hα1
  have hxθ : x ^ θ ≤ x := Real.rpow_le_self_of_one_le hx1 hθ1.le
  have hYsmall : ((Y ^ 2 : ℕ) : ℝ) ≤ cY * x :=
    hY2.trans (mul_le_mul_of_nonneg_left hxα hcYpos.le)
  have hlogY : 1 + Real.log (Y ^ 2 : ℕ) ≤ dY * Real.log x := by
    have h := Real.log_le_log (by positivity) hYsmall
    rw [Real.log_mul hcYpos.ne' hxpos.ne'] at h
    dsimp only [dY]
    nlinarith only [h, hlog1, hlogcY,
      mul_nonneg hlogcY (sub_nonneg.mpr hlog1)]
  have hlogQ : 1 + Real.log (Q : ℝ) ≤ 2 * Real.log x := by
    have h := Real.log_le_log (by positivity) (hQupper.trans hxθ)
    linarith only [h, hlog1]
  let lo : Fin 1 → ℕ := fun _ => 1
  let hi : Fin 1 → ℕ := fun _ => X + 1
  have hinterval (i : Fin 1) : 1 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ X + 1 :=
    ⟨le_rfl, Nat.le_add_left 1 X, le_rfl⟩
  have hcover : ∀ n ∈ u.support, ∃ i : Fin 1, lo i ≤ n ∧ n < hi i := by
    intro n hn
    exact ⟨0, (hsupport n hn).1, Nat.lt_succ_of_le
      (Nat.cast_le.mp ((hsupport n hn).2.trans (Nat.le_ceil (Cscale * x))))⟩
  have henv : ∀ n ∈ u.support,
      ‖u n‖ ≤ (L * (Real.log x) ^ e) * (n.divisors.card : ℝ) ^ k := by
    intro n hn
    calc
      _ ≤ L * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ e :=
        (henvelope n hn).trans (by gcongr)
      _ = _ := by ring
  have hraw := weighted_shortInterval_fullDiscrepancy_bound Y κ k X Q J 1
    hY hXscale hQ (L * (Real.log x) ^ e) (by positivity)
    S hS a ha lo hi hinterval u hcover henv
  calc
    _ ≤ (2 : ℝ) ^ (κ * k + 1) * (L * (Real.log x) ^ e) *
        (((X : ℝ) + ((Y ^ 2 : ℕ) : ℝ) * (Q + 1 : ℕ)) *
          ((1 + Real.log (Y ^ 2 : ℕ)) ^ R * (1 + Real.log (Q : ℝ)) ^ T)) := by
      simpa [lo, hi, R, T, mul_assoc] using hraw
    _ ≤ (2 : ℝ) ^ (κ * k + 1) * (L * (Real.log x) ^ e) *
        ((66 * Cscale * x) * ((dY * Real.log x) ^ R * (2 * Real.log x) ^ T)) := by
      gcongr
    _ = (66 * Cscale * F) * L * x * (Real.log x) ^ P := by
      simp only [F, P, pow_add, mul_pow]
      ring

-- PrimeGaps186.lean 116008 .. 116084
theorem finiteConvolution_support_and_divisor_bound
    (α β : ℕ →₀ ℂ) (x M N c C W : ℝ) (k : ℕ)
    (hx : 1 ≤ x) (hM : 0 < M) (hN : 0 < N) (hc : 0 < c)
    (hC : 1 ≤ C) (hW : 0 ≤ W) (hMN : M * N ≤ C * x)
    (hαsupport : ∀ m ∈ α.support, c * M ≤ (m : ℝ) ∧ (m : ℝ) ≤ C * M)
    (hβsupport : ∀ n ∈ β.support, c * N ≤ (n : ℝ) ∧ (n : ℝ) ≤ C * N)
    (hαbound : ∀ n ∈ α.support,
      ‖α n‖ ≤ W * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ k)
    (hβbound : ∀ n ∈ β.support,
      ‖β n‖ ≤ W * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ k) :
    (∀ n ∈ (finiteConvolution α β).support, 0 < n ∧ (n : ℝ) ≤ C ^ 3 * x) ∧
      ∀ n : ℕ, ‖finiteConvolution α β n‖ ≤
        W ^ 2 * (n.divisors.card : ℝ) ^ (2 * k + 1) * (Real.log x) ^ (2 * k) := by
  classical
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hαpos (m : ℕ) (hm : m ∈ α.support) : 0 < m := by
    exact_mod_cast (mul_pos hc hM).trans_le (hαsupport m hm).1
  have hβpos (n : ℕ) (hn : n ∈ β.support) : 0 < n := by
    exact_mod_cast (mul_pos hc hN).trans_le (hβsupport n hn).1
  have hsupport : ∀ n ∈ (finiteConvolution α β).support,
      0 < n ∧ (n : ℝ) ≤ C ^ 3 * x := by
    intro n hn
    have hprod := MonoidAlgebra.support_coeff_mul_subset
      (MonoidAlgebra.ofCoeff α : MonoidAlgebra ℂ ℕ)
      (MonoidAlgebra.ofCoeff β : MonoidAlgebra ℂ ℕ) hn
    obtain ⟨m, hm, l, hl, rfl⟩ := Finset.mem_mul.mp hprod
    refine ⟨Nat.mul_pos (hαpos m hm) (hβpos l hl), ?_⟩
    calc
      ((m * l : ℕ) : ℝ) = (m : ℝ) * (l : ℝ) := by rw [Nat.cast_mul]
      _ ≤ (C * M) * (C * N) :=
        mul_le_mul (hαsupport m hm).2 (hβsupport l hl).2
          (Nat.cast_nonneg l) (mul_nonneg hC0 hM.le)
      _ = C ^ 2 * (M * N) := by ring
      _ ≤ C ^ 2 * (C * x) := mul_le_mul_of_nonneg_left hMN (sq_nonneg C)
      _ = C ^ 3 * x := by ring
  have hαzero : α 0 = 0 := Finsupp.notMem_support_iff.mp (by
    intro h
    exact (Nat.lt_irrefl 0) (hαpos 0 h))
  have hβzero : β 0 = 0 := Finsupp.notMem_support_iff.mp (by
    intro h
    exact (Nat.lt_irrefl 0) (hβpos 0 h))
  let f : ArithmeticFunction ℂ := ⟨α, hαzero⟩
  let g : ArithmeticFunction ℂ := ⟨β, hβzero⟩
  have heq (n : ℕ) : finiteConvolution α β n = (f * g) n := by
    by_cases hn : n = 0
    · subst n
      have hzero : finiteConvolution α β 0 = 0 := Finsupp.notMem_support_iff.mp (by
        intro h
        exact (Nat.lt_irrefl 0) (hsupport 0 h).1)
      simpa only [ArithmeticFunction.map_zero] using hzero
    · have h := MonoidAlgebra.coeff_mul_antidiag
        (MonoidAlgebra.ofCoeff α : MonoidAlgebra ℂ ℕ)
        (MonoidAlgebra.ofCoeff β : MonoidAlgebra ℂ ℕ)
        n n.divisorsAntidiagonal (fun {p} => by
          rw [Nat.mem_divisorsAntidiagonal]
          exact and_iff_left hn)
      rw [ArithmeticFunction.mul_apply]
      exact h
  have hf (n : ℕ) : ‖f n‖ ≤
      W * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ k := by
    change ‖α n‖ ≤ _
    by_cases hn : n ∈ α.support
    · exact hαbound n hn
    · rw [Finsupp.notMem_support_iff.mp hn, norm_zero]
      positivity
  have hg (n : ℕ) : ‖g n‖ ≤
      W * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ k := by
    change ‖β n‖ ≤ _
    by_cases hn : n ∈ β.support
    · exact hβbound n hn
    · rw [Finsupp.notMem_support_iff.mp hn, norm_zero]
      positivity
  refine ⟨hsupport, fun n => ?_⟩
  rw [heq]
  simpa only [pow_two, two_mul] using
    convolution_growth_bound f g hW hW hlog k k k k hf hg n
end PrimeGap186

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
import Target168PreUXBoxes
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

/-! ## Endpoint adapters -/

namespace PrimeGap186

section
open scoped ContDiff
set_option maxHeartbeats 8000000
-- PrimeGaps186.lean 102374-102727. 12445 already in joined 186 projection.
theorem squarefree_or_integer_interval_discrepancy_le
    (H N V : ℝ) (hH : 0 < H) (hN : 0 < N) (hV : 0 ≤ V)
    (L R : ℕ) (hR : (R : ℝ) ≤ H * N)
    (ψ : ℝ → ℂ) (hψ : ContDiff ℝ 1 ψ)
    (hψbound : ∀ u ∈ Set.Icc (0 : ℝ) H,
      ‖ψ u‖ ≤ V ∧ ‖deriv ψ u‖ ≤ V)
    (squarefree : Bool)
    (q r a : ℕ) (hq : 0 < q) (hr : 0 < r) (ha : Nat.Coprime a q) :
    let f : ℕ →₀ ℂ :=
      ∑ n ∈ Finset.Icc (max 1 L) R,
        Finsupp.single n
          (((if squarefree then |(ArithmeticFunction.moebius n : ℝ)| else 1 : ℝ) : ℂ) *
            ψ ((n : ℝ) / N))
    ‖fullDiscrepancy
        (f.filter (fun n => Nat.Coprime n r)) q a‖ ≤
      4 * (1 + H) * V * (r.divisors.card : ℝ) *
        (if squarefree then Real.sqrt (R : ℝ) else 1)
:= by
  classical
  let hq0 : NeZero q := ⟨hq.ne'⟩
  let c : ℕ → ℂ := fun n =>
    ((if squarefree then |(ArithmeticFunction.moebius n : ℝ)| else 1 : ℝ) : ℂ)
  let S : Finset ℕ := if squarefree then Finset.Icc 1 R.sqrt else {1}
  let w : ℕ → ℂ := fun d => if squarefree then (ArithmeticFunction.moebius d : ℂ) else 1
  have hmuNorm (d : ℕ) : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 :=
    mod_cast ArithmeticFunction.abs_moebius_le_one
  have hwNorm (d : ℕ) : ‖w d‖ ≤ 1 := by
    clear * - squarefree w hmuNorm d
    cases squarefree <;> simp_all [w]
  have hSpos (d : ℕ) (hd : d ∈ S) : 0 < d := by
    clear * - squarefree S d hd
    cases squarefree <;> simp_all [S, Nat.lt_iff_add_one_le]
  have hScard : (S.card : ℝ) ≤
      (if squarefree then Real.sqrt (R : ℝ) else 1) := by
    cases squarefree with
    | false => simp [S]
    | true => simpa [S] using Real.nat_sqrt_le_real_sqrt (a := R)
  have hmuSum (m : ℕ) :
      (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ)) =
        if m = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.one_apply, ← ArithmeticFunction.coe_moebius_mul_coe_zeta]
    simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply]
  have hbase (n : ℕ) (hn : 0 < n) (hnR : n ≤ R) :
      c n = ∑ d ∈ S, if d ^ 2 ∣ n then w d else 0 := by
    clear * - squarefree c S w R n hn hnR hmuSum
    cases squarefree with
    | false =>
        simp only [c, S, w, Bool.false_eq_true, ite_false, Finset.sum_singleton]
        norm_num
    | true =>
        have hroot : Nat.floorRoot 2 n = 1 ↔ Squarefree n := by
          rw [← Nat.isUnit_iff]
          constructor
          · intro h d hd
            exact isUnit_of_dvd_unit
              (Nat.pow_dvd_iff_dvd_floorRoot.mp (by simpa [pow_two] using hd)) h
          · intro hs
            exact hs _ (by
              simpa [pow_two] using Nat.floorRoot_pow_dvd (n := 2) (a := n))
        have hset : (Finset.Icc 1 R.sqrt).filter (fun d => d ^ 2 ∣ n) =
            (Nat.floorRoot 2 n).divisors := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
          constructor
          · intro hd
            exact ⟨Nat.pow_dvd_iff_dvd_floorRoot.mp hd.2,
              Nat.floorRoot_ne_zero.mpr ⟨two_ne_zero, hn.ne'⟩⟩
          · intro hd
            have hdn := Nat.pow_dvd_iff_dvd_floorRoot.mpr hd.1
            exact ⟨⟨Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hd.2),
              Nat.le_sqrt'.mpr ((Nat.le_of_dvd hn hdn).trans hnR)⟩, hdn⟩
        have habs : |(ArithmeticFunction.moebius n : ℝ)| =
            if Squarefree n then 1 else 0 := mod_cast ArithmeticFunction.abs_moebius
        simp only [c, S, w, ↓reduceIte, ← Finset.sum_filter, hset, hmuSum, hroot,
          habs]
        split_ifs <;> simp
  have hmask (n : ℕ) :
      (∑ e ∈ r.divisors, if e ∣ n then (ArithmeticFunction.moebius e : ℂ) else 0) =
        if Nat.Coprime n r then 1 else 0 := by
    clear * - r hr n hmuSum
    have hset : r.divisors.filter (fun e => e ∣ n) = (Nat.gcd n r).divisors := by
      rw [← Nat.divisors_filter_dvd_of_dvd hr.ne' (Nat.gcd_dvd_right n r)]
      exact Finset.filter_congr fun e he => by
        rw [Nat.dvd_gcd_iff, and_iff_left (Nat.dvd_of_mem_divisors he)]
    rw [← Finset.sum_filter, hset, hmuSum]
  let C₀ : ℕ → ℕ → ℂ := fun T b =>
    ∑ n ∈ Finset.range T, if n % q = b % q then 1 else 0
  let C₁ : ℕ → ℕ → ℂ := fun T b =>
    ∑ n ∈ Finset.Icc 1 T, if n % q = b % q then 1 else 0
  have hcount (T b : ℕ) :
      C₀ T b = ((T / q : ℕ) : ℂ) + (if b % q < T % q then 1 else 0) := by
    clear * - q hq C₀ T b
    have hc := Nat.count_modEq_card T hq b
    rw [Nat.count_eq_card_filter_range] at hc
    dsimp only [C₀]
    rw [Finset.sum_boole]
    calc
      _ = ((T / q + (if b % q < T % q then 1 else 0) : ℕ) : ℂ) :=
        Nat.cast_inj.mpr ((congrArg Finset.card
          (@Finset.filter_congr_decidable ℕ (Finset.range T)
            (fun n => n % q = b % q) _ _)).trans hc)
      _ = _ := by simp
  have hcountPair (T b b' : ℕ) : ‖C₀ T b - C₀ T b'‖ ≤ 1 := by
    clear * - C₀ hcount q T b b'
    rw [hcount, hcount, add_sub_add_left_eq_sub]
    split_ifs <;> norm_num
  have hpositive (T b : ℕ) :
      C₁ T b = C₀ (T + 1) b - (if 0 % q = b % q then 1 else 0) := by
    clear * - C₀ C₁ q T b
    dsimp only [C₁, C₀]
    rw [Finset.sum_range_eq_add_Ico (n := T + 1) _ (Nat.succ_pos T),
      Finset.Ico_add_one_right_eq_Icc, add_sub_cancel_left]
  have hpositivePair (T b b' : ℕ) : ‖C₁ T b - C₁ T b'‖ ≤ 2 := by
    clear * - C₀ C₁ q T b b' hpositive hcountPair
    rw [hpositive, hpositive, sub_sub_sub_comm]
    refine (norm_sub_le_of_le (hcountPair _ _ _) ?_).trans_eq one_add_one_eq_two
    split_ifs <;> norm_num
  let D : ℕ → ℕ → ℕ → ℂ := fun T m b =>
    ∑ n ∈ Finset.Icc 1 T, if m ∣ n ∧ n % q = b % q then 1 else 0
  have hmultiple (T m : ℕ) (hm : 0 < m) (f : ℕ → ℂ) :
      (∑ n ∈ (Finset.Icc 1 T).filter (fun n => m ∣ n), f n) =
        ∑ j ∈ Finset.Icc 1 (T / m), f (m * j) := by
    clear * - T m hm f
    refine Finset.sum_nbij' (· / m) (m * ·) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      exact Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hm,
          Nat.div_le_div_right hn.1.2⟩
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hm hj.1,
          by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hm).mp hj.2⟩,
          Nat.dvd_mul_right m j⟩
    · intro n hn
      exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
    · intro j hj
      exact Nat.mul_div_cancel_left j hm
    · intro n hn
      rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2]
  have hDpair (T m b b' : ℕ) (hm : 0 < m)
      (hb : Nat.Coprime b q) (hb' : Nat.Coprime b' q) :
      ‖D T m b - D T m b'‖ ≤ 2 := by
    clear * - D C₁ q hq hq0 T m b b' hm hb hb' hmultiple hpositivePair
    by_cases hmq : Nat.Coprime m q
    · have htransport (v : ℕ) :
          D T m v = C₁ (T / m) (((m : ZMod q)⁻¹ * (v : ZMod q)).val) := by
        have hres (j : ℕ) : (m * j) % q = v % q ↔
            j % q = (((m : ZMod q)⁻¹ * (v : ZMod q)).val) % q := by
          rw [← ZMod.natCast_eq_natCast_iff', ← ZMod.natCast_eq_natCast_iff',
            ZMod.natCast_zmod_val, Nat.cast_mul]
          simpa only [← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime] using
            (Units.eq_inv_mul_iff_mul_eq (ZMod.unitOfCoprime m hmq)
              (a := (j : ZMod q)) (c := (v : ZMod q))).symm
        calc
          _ = ∑ n ∈ (Finset.Icc 1 T).filter (fun n => m ∣ n),
              if n % q = v % q then (1 : ℂ) else 0 := by
            simp only [D, Finset.sum_filter, ite_and]
          _ = ∑ j ∈ Finset.Icc 1 (T / m),
              if (m * j) % q = v % q then (1 : ℂ) else 0 := hmultiple _ _ hm _
          _ = _ := by simp [C₁, hres]
      rw [htransport, htransport]
      exact hpositivePair _ _ _
    · have hzero (v : ℕ) (hv : Nat.Coprime v q) : D T m v = 0 :=
        Finset.sum_eq_zero fun n _ => ite_eq_right fun h => hmq (Nat.Coprime.of_dvd_left h.1
          ((show Nat.ModEq q n v from h.2).gcd_eq.trans hv))
      norm_num [hzero b hb, hzero b' hb']
  let v : ℕ → ℂ := fun n => if Nat.Coprime n r then c n else 0
  let P : ℕ → ℕ → ℂ := fun T b =>
    ∑ n ∈ Finset.Icc 1 T, if n % q = b % q then v n else 0
  have hPexpand (T b : ℕ) (hTR : T ≤ R) :
      P T b = ∑ d ∈ S, ∑ e ∈ r.divisors,
        (w d * (ArithmeticFunction.moebius e : ℂ)) * D T (Nat.lcm (d ^ 2) e) b := by
    clear * - T b hTR P v c S w r q hbase hmask D
    calc
      _ = ∑ n ∈ Finset.Icc 1 T, ∑ d ∈ S, ∑ e ∈ r.divisors,
          if d ^ 2 ∣ n ∧ e ∣ n ∧ n % q = b % q then
            w d * (ArithmeticFunction.moebius e : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn' := Finset.mem_Icc.mp hn
        have hfactor : (if n % q = b % q then v n else 0) =
            (∑ d ∈ S, if d ^ 2 ∣ n then w d else 0) *
              (∑ e ∈ r.divisors, if e ∣ n then (ArithmeticFunction.moebius e : ℂ) else 0) *
                (if n % q = b % q then 1 else 0) := by
          rw [← hbase n hn'.1 (hn'.2.trans hTR), hmask]
          simp only [v, mul_boole]
        rw [hfactor, Finset.sum_mul_sum]
        simp_rw [Finset.sum_mul, ite_zero_mul_ite_zero, mul_one, and_assoc]
      _ = _ := by
        rw [← Finset.sum_comm_cycle]
        simp_rw [D, Finset.mul_sum, Nat.lcm_dvd_iff, and_assoc, mul_boole]
  have hPpair (T b b' : ℕ) (hTR : T ≤ R)
      (hb : Nat.Coprime b q) (hb' : Nat.Coprime b' q) :
      ‖P T b - P T b'‖ ≤ 2 * (S.card : ℝ) * (r.divisors.card : ℝ) := by
    clear * - T b b' hTR hb hb' P S r q hPexpand w hDpair hSpos hwNorm hmuNorm
    rw [hPexpand T b hTR, hPexpand T b' hTR]
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    calc
      _ ≤ ∑ _d ∈ S, ∑ _e ∈ r.divisors, (2 : ℝ) := by
        apply norm_sum_le_of_le
        intro d hd
        apply norm_sum_le_of_le
        intro e he
        simpa using norm_mul_le_of_le
          (norm_mul_le_of_le (hwNorm d) (hmuNorm e))
          (hDpair T _ b b'
            (Nat.lcm_pos (pow_pos (hSpos d hd) 2) (Nat.pos_of_mem_divisors he)) hb hb')
      _ = _ := by simp; ring
  clear hmuNorm hwNorm hSpos hmuSum hbase hmask hcount hcountPair hpositive
    hpositivePair hmultiple hDpair hPexpand C₀ C₁ D w
  let Q : Finset ℕ := (Finset.range q).filter (fun b => Nat.Coprime b q)
  have hQcard : Q.card = q.totient := by
    simpa [Q, Nat.coprime_comm] using (Nat.totient_eq_card_coprime q).symm
  have hQnonempty : Q.Nonempty := by
    rwa [← Finset.card_pos, hQcard, Nat.totient_pos]
  have haverage (n : ℕ) (z : ℂ) :
      (∑ b ∈ Q, if n % q = b % q then z else 0) =
        if Nat.Coprime n q then z else 0 := by
    clear * - Q q hq n z
    calc
      _ = ∑ b ∈ Q, if n % q = b then z else 0 := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)]
      _ = if n % q ∈ Q then z else 0 := Finset.sum_ite_eq _ _ (fun _ => z)
      _ = _ := by simp [Q, Nat.mod_lt n hq]
  have hreduced (T : ℕ) :
      (∑ b ∈ Q, P T b) =
        ∑ n ∈ Finset.Icc 1 T, if Nat.Coprime n q then v n else 0 := by
    clear * - P Q q v T haverage
    dsimp only [P]
    rw [Finset.sum_comm]
    simp [haverage]
  let B : ℝ := 2 * (r.divisors.card : ℝ) *
    (if squarefree then Real.sqrt (R : ℝ) else 1)
  have hB : 0 ≤ B := by
    clear * - B r R squarefree
    positivity
  have hcenter (T : ℕ) (hTR : T ≤ R) :
      ‖P T a -
          (∑ n ∈ Finset.Icc 1 T, if Nat.Coprime n q then v n else 0) /
            (q.totient : ℂ)‖ ≤ B := by
    clear * - P Q q r R S squarefree B T hTR ha hQnonempty hQcard hreduced hPpair hScard
    rw [← hreduced T, ← hQcard, ← Finset.expect_eq_sum_div_card Q (P T),
      ← Finset.expect_const hQnonempty (P T a), ← Finset.expect_sub_distrib]
    refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
    refine (Finset.expect_le hQnonempty (fun b hb =>
      hPpair T a b hTR ha (Finset.mem_filter.mp hb).2)).trans ?_
    dsimp only [B]
    rw [mul_right_comm]
    gcongr
  clear hPpair hScard hQcard hQnonempty haverage hreduced Q S
  let z : ℕ → ℂ := fun n => if 0 < n then
    (if n % q = a % q then v n else 0) -
      (if Nat.Coprime n q then v n else 0) / (q.totient : ℂ) else 0
  have hprefix (T : ℕ) (hTR : T ≤ R) :
      ‖∑ n ∈ Finset.range (T + 1), z n‖ ≤ B := by
    clear * - T hTR z P q v hcenter B
    refine le_of_eq_of_le ?_ (hcenter T hTR)
    congr 1
    rw [Finset.sum_range_eq_add_Ico (n := T + 1) z (Nat.succ_pos T),
      Finset.Ico_add_one_right_eq_Icc, show z 0 = 0 by simp [z], zero_add]
    dsimp only [P]
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_Icc.mp hn).1
  clear hcenter P
  have hsample (i : ℕ) (hi : i ≤ R) : (i : ℝ) / N ∈ Set.Icc (0 : ℝ) H :=
    ⟨by positivity, (div_le_iff₀ hN).2 ((Nat.mono_cast hi).trans hR)⟩
  have hweighted (K : ℕ) (hK : K ≤ R + 1) :
      ‖∑ n ∈ Finset.range K, ψ ((n : ℝ) / N) * z n‖ ≤ B * ((1 + H) * V) := by
    clear * - K hK R N H V ψ z B hB hH hN hV hψ hψbound hsample hprefix
    cases K with
    | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
        positivity
    | succ K =>
        have hKR : K ≤ R := by omega
        have hraw (j : ℕ) (hj : j ≤ K + 1) : ‖∑ n ∈ Finset.range j, z n‖ ≤ B := by
          cases j with
          | zero => simpa using hB
          | succ j => exact hprefix j (by omega)
        have hstep (i : ℕ) (hi : i ∈ Finset.range K) :
            ‖ψ (((i + 1 : ℕ) : ℝ) / N) - ψ ((i : ℝ) / N)‖ ≤ V / N := by
          have hiK := Finset.mem_range.mp hi
          refine (Convex.norm_image_sub_le_of_norm_deriv_le
            (fun t _ => hψ.differentiable_one t)
            (fun t ht => (hψbound t ht).2) (convex_Icc 0 H)
            (hsample i (by omega)) (hsample (i + 1) (by omega))).trans_eq ?_
          simp [div_eq_mul_inv, add_mul, abs_of_pos hN]
        have hvariation :
            (∑ i ∈ Finset.range K,
              ‖ψ (((i + 1 : ℕ) : ℝ) / N) - ψ ((i : ℝ) / N)‖) ≤ H * V := by
          calc
            _ ≤ ∑ _i ∈ Finset.range K, V / N := Finset.sum_le_sum hstep
            _ = V * ((K : ℝ) / N) := by simp; ring
            _ ≤ H * V := by
              simpa [mul_comm] using mul_le_mul_of_nonneg_left (hsample K hKR).2 hV
        calc
          _ ≤ B * (‖ψ ((K : ℝ) / N)‖ +
              ∑ i ∈ Finset.range K,
                ‖ψ (((i + 1 : ℕ) : ℝ) / N) - ψ ((i : ℝ) / N)‖) := by
            simpa using
              norm_sum_range_smul_le_of_partial_sum_bound
                (fun n : ℕ => ψ ((n : ℝ) / N)) z (K + 1) B hraw
          _ ≤ B * ((1 + H) * V) := by
            simpa [one_add_mul] using mul_le_mul_of_nonneg_left
              (add_le_add (hψbound _ (hsample K hKR)).1 hvariation) hB
  clear hprefix hsample
  have hinterval :
      ‖∑ n ∈ Finset.Icc (max 1 L) R, ψ ((n : ℝ) / N) * z n‖ ≤
        2 * B * ((1 + H) * V) := by
    clear * - L R N H V ψ z B hB hH hV hweighted
    by_cases hLR : max 1 L ≤ R
    · calc
        _ = ‖(∑ n ∈ Finset.range (R + 1), ψ ((n : ℝ) / N) * z n) -
            ∑ n ∈ Finset.range (max 1 L), ψ ((n : ℝ) / N) * z n‖ := by
          congr 1
          rw [← Finset.Ico_add_one_right_eq_Icc]
          exact Finset.sum_Ico_eq_sub _ (hLR.trans (Nat.le_succ R))
        _ ≤ 2 * B * ((1 + H) * V) := by
          simpa [two_mul, add_mul] using norm_sub_le_of_le
            (hweighted (R + 1) le_rfl) (hweighted (max 1 L) (hLR.trans (Nat.le_succ R)))
    · rw [Finset.Icc_eq_empty_of_lt (lt_of_not_ge hLR), Finset.sum_empty, norm_zero]
      positivity
  clear hweighted
  let f : ℕ →₀ ℂ := ∑ n ∈ Finset.Icc (max 1 L) R,
    Finsupp.single n (c n * ψ ((n : ℝ) / N))
  have hMass (pred : ℕ → Prop) [DecidablePred pred] :
      (f.filter (fun n => Nat.Coprime n r)).sum (fun n t => if pred n then t else 0) =
        ∑ n ∈ Finset.Icc (max 1 L) R,
          ψ ((n : ℝ) / N) * (if pred n then v n else 0) := by
    rw [Finsupp.sum_filter_index, Finsupp.support_filter, Finset.sum_filter]
    change f.sum (fun n t => if Nat.Coprime n r then if pred n then t else 0 else 0) = _
    dsimp only [f]
    rw [← Finsupp.indicator_eq_sum_single,
      Finsupp.sum_indicator_index _ (by simp)]
    simp only [v, mul_ite_zero, ← ite_and]
    simp only [and_comm, mul_comm]
  change ‖fullDiscrepancy
    (f.filter (fun n => Nat.Coprime n r)) q a‖ ≤ _
  calc
    _ = ‖∑ n ∈ Finset.Icc (max 1 L) R, ψ ((n : ℝ) / N) * z n‖ := by
      congr 1
      change
        (f.filter (fun n => Nat.Coprime n r)).sum
            (fun n t => if n % q = a % q then t else 0) -
          (f.filter (fun n => Nat.Coprime n r)).sum
              (fun n t => if Nat.Coprime n q then t else 0) / (q.totient : ℂ) = _
      rw [hMass, hMass, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      simp only [z, ite_eq_left
        (Nat.lt_of_succ_le ((le_max_left 1 L).trans (Finset.mem_Icc.mp hn).1))]
      ring
    _ ≤ _ := hinterval.trans_eq (by dsimp only [B]; ring)
#print axioms norm_sum_range_smul_le_of_partial_sum_bound
#print axioms squarefree_or_integer_interval_discrepancy_le
end
end PrimeGap186

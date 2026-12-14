import Target168ExtR5

/-!
# R5, second part: the exact second moment and the unconditional small-prime range

Two finite identities and the resulting unconditional bound:

* `sum_sq_unnormalizedKloosterman2_complex` and
  `sum_norm_sq_unnormalizedKloosterman2`: the exact second moment
  `∑_{s ∈ 𝔽_p^*} |Kl₂(s)|² = p² - p - 1`.
* `rank_four_of_le_eighteen`: for `5 ≤ p ≤ 18`, i.e. for
  `p ∈ {5, 7, 11, 13, 17}`, the rank-four bound holds unconditionally, because
  the correlation form gives `|Kl₄(c)| ≤ ∑_s |Kl₂(s)|·|Kl₂(c/s)| ≤ p² - p - 1`
  and `(p²-p-1)² ≤ 16p³` on that range.

Consequently the external Deligne–Katz input is only needed for `p ≥ 19`
(`all_rank_four_of_deligne_katz_nineteen`).
-/

noncomputable section

open Finset PrimeGap182Audit
open PrimeGap37.PeriodFront PrimeGap37.PeriodFront.Window PrimeGap37.ExtW4
open scoped BigOperators

namespace PrimeGap37.ExtR5

/-- Exact second moment of the classical rank-two Kloosterman sum, in `ℂ`. -/
theorem sum_sq_unnormalizedKloosterman2_complex (p : ℕ) [Fact p.Prime] :
    (∑ s : (ZMod p)ˣ, PrimeGap186.unnormalizedKloosterman2 p (s : ZMod p) *
      PrimeGap186.unnormalizedKloosterman2 p (s : ZMod p)) =
      (p : ℂ) ^ 2 - (p : ℂ) - 1 := by
  have hexpand (s : (ZMod p)ˣ) :
      PrimeGap186.unnormalizedKloosterman2 p (s : ZMod p) *
        PrimeGap186.unnormalizedKloosterman2 p (s : ZMod p) =
      ∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ,
        ZMod.stdAddChar ((u : ZMod p) + (s : ZMod p) / (u : ZMod p)) *
          ZMod.stdAddChar ((v : ZMod p) + (s : ZMod p) / (v : ZMod p)) := by
    unfold PrimeGap186.unnormalizedKloosterman2
    exact Finset.sum_mul_sum _ _ _ _
  have hinner (u v : (ZMod p)ˣ) :
      (∑ s : (ZMod p)ˣ,
        ZMod.stdAddChar ((u : ZMod p) + (s : ZMod p) / (u : ZMod p)) *
          ZMod.stdAddChar ((v : ZMod p) + (s : ZMod p) / (v : ZMod p))) =
      ZMod.stdAddChar ((u : ZMod p) + (v : ZMod p)) *
        (if (u : ZMod p) + (v : ZMod p) = 0 then (p : ℂ) - 1 else -1) := by
    simp_rw [← AddChar.map_add_eq_mul]
    have hsplit :
        (∑ s : (ZMod p)ˣ, ZMod.stdAddChar (((u : ZMod p) + (s : ZMod p) / (u : ZMod p)) +
          ((v : ZMod p) + (s : ZMod p) / (v : ZMod p)))) =
        ZMod.stdAddChar ((u : ZMod p) + (v : ZMod p)) *
          ∑ s : (ZMod p)ˣ,
            ZMod.stdAddChar ((s : ZMod p) / (u : ZMod p) + (s : ZMod p) / (v : ZMod p)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    have hkl :
        (∑ s : (ZMod p)ˣ,
          ZMod.stdAddChar ((s : ZMod p) / (u : ZMod p) + (s : ZMod p) / (v : ZMod p))) =
        if (u : ZMod p) + (v : ZMod p) = 0 then (p : ℂ) - 1 else -1 := by
      rw [← PrimeGap186.stdAddChar_sum_units p ((u : ZMod p) + (v : ZMod p))]
      symm
      refine Fintype.sum_equiv (Equiv.mulLeft (u * v)) _ _ ?_
      intro s
      simp only [Equiv.coe_mulLeft, Units.val_mul]
      congr 1
      have hu : (u : ZMod p) ≠ 0 := u.ne_zero
      have hv : (v : ZMod p) ≠ 0 := v.ne_zero
      field_simp
      ring
    rw [hsplit, hkl]
  have h1 : (∑ s : (ZMod p)ˣ, PrimeGap186.unnormalizedKloosterman2 p (s : ZMod p) *
        PrimeGap186.unnormalizedKloosterman2 p (s : ZMod p)) =
      ∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ,
        ZMod.stdAddChar ((u : ZMod p) + (v : ZMod p)) *
          (if (u : ZMod p) + (v : ZMod p) = 0 then (p : ℂ) - 1 else -1) := by
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => hinner u v
  have hsplit2 (u v : (ZMod p)ˣ) :
      ZMod.stdAddChar ((u : ZMod p) + (v : ZMod p)) *
        (if (u : ZMod p) + (v : ZMod p) = 0 then (p : ℂ) - 1 else -1) =
      -ZMod.stdAddChar ((u : ZMod p) + (v : ZMod p)) +
        (if (u : ZMod p) + (v : ZMod p) = 0 then (p : ℂ) else 0) := by
    by_cases h : (u : ZMod p) + (v : ZMod p) = 0
    · rw [ite_eq_left h, ite_eq_left h]
      have h1' : ZMod.stdAddChar ((u : ZMod p) + (v : ZMod p)) = 1 := by
        rw [h, AddChar.map_zero_eq_one]
      rw [h1']
      ring
    · rw [ite_eq_right h, ite_eq_right h]
      ring
  have hA : (∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ,
      ZMod.stdAddChar ((u : ZMod p) + (v : ZMod p))) = 1 := by
    simp_rw [AddChar.map_add_eq_mul]
    rw [← Finset.sum_mul_sum]
    have hs : (∑ u : (ZMod p)ˣ, ZMod.stdAddChar (u : ZMod p)) = -1 := by
      simpa using PrimeGap186.stdAddChar_sum_units p 1
    simp only [hs]
    ring
  have hB : (∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ,
      if (u : ZMod p) + (v : ZMod p) = 0 then (p : ℂ) else 0) =
      (p : ℂ) * ((p : ℂ) - 1) := by
    have hinner' (u : (ZMod p)ˣ) :
        (∑ v : (ZMod p)ˣ, if (u : ZMod p) + (v : ZMod p) = 0 then (p : ℂ) else 0) =
          (p : ℂ) := by
      have hiff (v : (ZMod p)ˣ) : ((u : ZMod p) + (v : ZMod p) = 0) ↔ (v = -u) := by
        constructor
        · intro h
          have h' : (v : ZMod p) = -(u : ZMod p) := eq_neg_of_add_eq_zero_right h
          exact Units.ext (by simpa using h')
        · intro h
          subst h
          simp
      simp_rw [hiff]
      simp
    simp_rw [hinner']
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_units, ZMod.card,
      Nat.cast_sub (Fact.out : p.Prime).one_lt.le]
    ring
  have h3 : (∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ,
      (-ZMod.stdAddChar ((u : ZMod p) + (v : ZMod p)) +
        (if (u : ZMod p) + (v : ZMod p) = 0 then (p : ℂ) else 0))) =
      -(∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ, ZMod.stdAddChar ((u : ZMod p) + (v : ZMod p))) +
        (∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ,
          if (u : ZMod p) + (v : ZMod p) = 0 then (p : ℂ) else 0) := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have h2 : (∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ,
      ZMod.stdAddChar ((u : ZMod p) + (v : ZMod p)) *
        (if (u : ZMod p) + (v : ZMod p) = 0 then (p : ℂ) - 1 else -1)) =
      (p : ℂ) ^ 2 - (p : ℂ) - 1 := by
    simp_rw [hsplit2]
    rw [h3, hA, hB]
    ring
  exact h1.trans h2

/-- Exact second moment of the classical rank-two Kloosterman sum:
`∑_{s ∈ 𝔽_p^*} |Kl₂(s)|² = p² - p - 1`. -/
theorem sum_norm_sq_unnormalizedKloosterman2 (p : ℕ) [Fact p.Prime] :
    (∑ s : (ZMod p)ˣ, ‖PrimeGap186.unnormalizedKloosterman2 p (s : ZMod p)‖ ^ 2) =
      (p : ℝ) ^ 2 - (p : ℝ) - 1 := by
  have hC := sum_sq_unnormalizedKloosterman2_complex p
  have hcast :
      (((∑ s : (ZMod p)ˣ, ‖PrimeGap186.unnormalizedKloosterman2 p (s : ZMod p)‖ ^ 2) : ℝ) : ℂ) =
        (((p : ℝ) ^ 2 - (p : ℝ) - 1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hcongr :
        (∑ s : (ZMod p)ˣ,
          ((‖PrimeGap186.unnormalizedKloosterman2 p (s : ZMod p)‖ ^ 2 : ℝ) : ℂ)) =
        ∑ s : (ZMod p)ˣ, PrimeGap186.unnormalizedKloosterman2 p (s : ZMod p) *
          PrimeGap186.unnormalizedKloosterman2 p (s : ZMod p) := by
      apply Finset.sum_congr rfl
      intro s _
      have hconj : (starRingEnd ℂ) (PrimeGap186.unnormalizedKloosterman2 p (s : ZMod p)) =
          PrimeGap186.unnormalizedKloosterman2 p (s : ZMod p) := by
        simpa [Complex.star_def] using PrimeGap186.unnormalizedKloosterman2_star p (s : ZMod p)
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hconj]
    rw [hcongr, hC]
    push_cast
    ring
  exact Complex.ofReal_injective hcast

/-- For `5 ≤ p ≤ 18` the rank-four bound holds unconditionally. -/
theorem rank_four_of_le_eighteen {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hp18 : p ≤ 18)
    (c : ZMod p) (hc : c ≠ 0) :
    ‖incidenceKloosterman4Raw c‖ ≤ 4 * (p : ℝ) * Real.sqrt p := by
  have hcorr := incidenceKloosterman4Raw_eq_kloosterman2_correlation p c
  have h2 : (∑ s : (ZMod p)ˣ,
      ‖PrimeGap186.unnormalizedKloosterman2 p (c / (s : ZMod p))‖ ^ 2) =
      (p : ℝ) ^ 2 - (p : ℝ) - 1 := by
    let k : (ZMod p)ˣ := Units.mk0 c hc
    let e : (ZMod p)ˣ ≃ (ZMod p)ˣ := (Equiv.inv ((ZMod p)ˣ)).trans (Equiv.mulLeft k)
    have he (s : (ZMod p)ˣ) : e s = k * s⁻¹ := rfl
    have hval (s : (ZMod p)ˣ) : ((e s : (ZMod p)ˣ) : ZMod p) = c / (s : ZMod p) := by
      rw [he s, Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]
      rw [show (k : ZMod p) = c from Units.val_mk0 hc]
    rw [← sum_norm_sq_unnormalizedKloosterman2 p]
    refine Fintype.sum_equiv e _ _ ?_
    intro s
    rw [hval s]
  rw [hcorr]
  calc ‖∑ s : (ZMod p)ˣ, PrimeGap186.unnormalizedKloosterman2 p (s : ZMod p) *
          PrimeGap186.unnormalizedKloosterman2 p (c / (s : ZMod p))‖
      ≤ ∑ s : (ZMod p)ˣ, ‖PrimeGap186.unnormalizedKloosterman2 p (s : ZMod p) *
          PrimeGap186.unnormalizedKloosterman2 p (c / (s : ZMod p))‖ := norm_sum_le _ _
    _ = ∑ s : (ZMod p)ˣ, ‖PrimeGap186.unnormalizedKloosterman2 p (s : ZMod p)‖ *
          ‖PrimeGap186.unnormalizedKloosterman2 p (c / (s : ZMod p))‖ := by
        simp_rw [norm_mul]
    _ ≤ ∑ s : (ZMod p)ˣ,
          (‖PrimeGap186.unnormalizedKloosterman2 p (s : ZMod p)‖ ^ 2 +
            ‖PrimeGap186.unnormalizedKloosterman2 p (c / (s : ZMod p))‖ ^ 2) / 2 := by
        apply Finset.sum_le_sum
        intro s _
        have hsq : 0 ≤ (‖PrimeGap186.unnormalizedKloosterman2 p (s : ZMod p)‖ -
            ‖PrimeGap186.unnormalizedKloosterman2 p (c / (s : ZMod p))‖) ^ 2 := sq_nonneg _
        nlinarith
    _ = ((∑ s : (ZMod p)ˣ, ‖PrimeGap186.unnormalizedKloosterman2 p (s : ZMod p)‖ ^ 2) +
          (∑ s : (ZMod p)ˣ,
            ‖PrimeGap186.unnormalizedKloosterman2 p (c / (s : ZMod p))‖ ^ 2)) / 2 := by
        simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    _ = (p : ℝ) ^ 2 - (p : ℝ) - 1 := by
        rw [sum_norm_sq_unnormalizedKloosterman2 p, h2]
        ring
    _ ≤ 4 * (p : ℝ) * Real.sqrt p := by
        have hp5' : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
        have hp18' : (p : ℝ) ≤ 18 := by exact_mod_cast hp18
        have hp0 : (0 : ℝ) ≤ (p : ℝ) := by linarith
        have hid : 16 * (p : ℝ) ^ 3 - ((p : ℝ) ^ 2 - (p : ℝ) - 1) ^ 2 =
            (p : ℝ) ^ 3 * (18 - (p : ℝ)) + ((p : ℝ) ^ 2 - 2 * (p : ℝ) - 1) := by ring
        have hfac1 : (0 : ℝ) ≤ (p : ℝ) ^ 3 * (18 - (p : ℝ)) :=
          mul_nonneg (pow_nonneg hp0 3) (by linarith)
        have hfac2 : (0 : ℝ) ≤ (p : ℝ) ^ 2 - 2 * (p : ℝ) - 1 := by
          have hrew : (p : ℝ) ^ 2 - 2 * (p : ℝ) - 1 = ((p : ℝ) - 3) * ((p : ℝ) + 1) + 2 := by ring
          have hnn : (0 : ℝ) ≤ ((p : ℝ) - 3) * ((p : ℝ) + 1) :=
            mul_nonneg (by linarith) (by linarith)
          linarith
        have hsq : ((p : ℝ) ^ 2 - (p : ℝ) - 1) ^ 2 ≤ 16 * (p : ℝ) ^ 3 := by linarith
        have hnonneg : (0 : ℝ) ≤ (p : ℝ) ^ 2 - (p : ℝ) - 1 := by
          have hrew : (p : ℝ) ^ 2 - (p : ℝ) - 1 = ((p : ℝ) - 2) * ((p : ℝ) + 1) + 1 := by ring
          have hnn : (0 : ℝ) ≤ ((p : ℝ) - 2) * ((p : ℝ) + 1) :=
            mul_nonneg (by linarith) (by linarith)
          linarith
        have hle : (p : ℝ) ^ 2 - (p : ℝ) - 1 ≤ Real.sqrt (16 * (p : ℝ) ^ 3) :=
          Real.le_sqrt_of_sq_le hsq
        have hsqrt : Real.sqrt (16 * (p : ℝ) ^ 3) = 4 * (p : ℝ) * Real.sqrt p := by
          have h3 : 16 * (p : ℝ) ^ 3 = (4 * (p : ℝ)) ^ 2 * (p : ℝ) := by ring
          rw [h3, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        linarith

/-- `R5` on `5 ≤ p ≤ 18`, unconditionally. -/
theorem normalized_four_le_four_of_le_eighteen {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hp18 : p ≤ 18) (c : ZMod p) (hc : c ≠ 0) : ‖normalized_four c‖ ≤ 4 :=
  (rank_four_normalization c hc).mpr (rank_four_of_le_eighteen hp5 hp18 c hc)

private theorem all_rank_four_of_le_eighteen_and
    (hK : ∀ p : ℕ, ∀ [Fact p.Prime], 19 ≤ p → ∀ c : ZMod p, c ≠ 0 → ‖normalized_four c‖ ≤ 4) :
    AllIncidenceRankFourBounds := by
  apply all_rank_four_of_odd_normalized
  intro p _ hp c hc
  by_cases h19 : 19 ≤ p
  · exact hK p h19 c hc
  · by_cases h5 : 5 ≤ p
    · exact normalized_four_le_four_of_le_eighteen h5 (by omega) c hc
    · have hcases : p = 3 ∨ p = 4 := by omega
      rcases hcases with h3 | h4
      · subst h3
        exact (rank_four_normalization c hc).mpr (rank_four_three c hc)
      · subst h4
        have hbad : Nat.Prime 4 := Fact.out
        norm_num at hbad

/-- The complete 182 input from `R5` restricted to `p ≥ 19`. -/
theorem all_rank_four_of_nineteen_normalized
    (hK : ∀ p : ℕ, ∀ [Fact p.Prime], 19 ≤ p → ∀ c : ZMod p, c ≠ 0 → ‖normalized_four c‖ ≤ 4) :
    AllIncidenceRankFourBounds :=
  all_rank_four_of_le_eighteen_and hK

/-- `R5` from the cited Deligne–Katz input restricted to `p ≥ 19`. -/
theorem R5_of_deligne_katz_nineteen (hDK : DeligneKatzRankFour 19) :
    ∀ p : ℕ, ∀ [Fact p.Prime], 5 ≤ p → ∀ c : ZMod p, c ≠ 0 → ‖normalized_four c‖ ≤ 4 := by
  intro p _ hp c hc
  by_cases h19 : 19 ≤ p
  · exact normalized_four_le_four_of_deligne_katz hDK p h19 c hc
  · exact normalized_four_le_four_of_le_eighteen hp (by omega) c hc

/-- The complete 182 input from the cited Deligne–Katz input restricted to `p ≥ 19`. -/
theorem all_rank_four_of_deligne_katz_nineteen (hDK : DeligneKatzRankFour 19) :
    AllIncidenceRankFourBounds :=
  all_rank_four_of_le_eighteen_and (normalized_four_le_four_of_deligne_katz hDK)

/-- The complete 182 input from the correlation form of the external input,
restricted to `p ≥ 19`. -/
theorem all_rank_four_of_kloosterman2_correlation_nineteen
    (hK : ∀ p : ℕ, ∀ [Fact p.Prime], 19 ≤ p → ∀ c : ZMod p, c ≠ 0 →
      ‖∑ s : (ZMod p)ˣ, PrimeGap186.unnormalizedKloosterman2 p (s : ZMod p) *
        PrimeGap186.unnormalizedKloosterman2 p (c / (s : ZMod p))‖ ≤
        4 * (p : ℝ) * Real.sqrt p) :
    AllIncidenceRankFourBounds := by
  apply all_rank_four_of_le_eighteen_and
  intro p _ hp c hc
  rw [rank_four_normalization c hc, incidenceKloosterman4Raw_eq_kloosterman2_correlation p c]
  exact hK p hp c hc

#print axioms sum_sq_unnormalizedKloosterman2_complex
#print axioms sum_norm_sq_unnormalizedKloosterman2
#print axioms rank_four_of_le_eighteen
#print axioms normalized_four_le_four_of_le_eighteen
#print axioms all_rank_four_of_nineteen_normalized
#print axioms R5_of_deligne_katz_nineteen
#print axioms all_rank_four_of_deligne_katz_nineteen
#print axioms all_rank_four_of_kloosterman2_correlation_nineteen

end PrimeGap37.ExtR5

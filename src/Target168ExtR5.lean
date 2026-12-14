import Target168ExtW4
import Target168ExtR5Upstream

/-!
# R5: the rank-four Deligne–Katz input, translated and plugged in

`R5` is the statement

```
∀ p : ℕ, ∀ [Fact p.Prime], 5 ≤ p → ∀ c : ZMod p, c ≠ 0 →
  ‖PrimeGap37.PeriodFront.Window.normalized_four c‖ ≤ 4
```

Polymath8a (6.10) defines the `m`-th hyper-Kloosterman sum
`Kl_m(x; k) = q^{-(m-1)/2} ∑_{y₁⋯y_m = x} ψ(y₁+⋯+y_m)` over a finite
extension `k/𝔽_p`, and Remark 6.10 (Deligne; Katz, *Gauss Sums, Kloosterman
Sums, and Monodromy Groups*, Theorem 4.1.1) gives `|Kl_m(x; k)| ≤ m` for
`x ≠ 0`.  For `m = 4` and `k = 𝔽_p` this is `|Kl₄(c; 𝔽_p)| ≤ 4`, i.e. exactly
`‖normalized_four c‖ ≤ 4`.

That deep geometric input is kept here as the explicit hypothesis
`DeligneKatzRankFour`; it is not proved in Lean and it is not an axiom of this
development.  Everything below is proved:

* `kl4` is the object of Polymath8a (6.10) for `m = 4`, with an arbitrary
  additive character; `kl4_stdAddChar` identifies it with the existing
  `normalized_four`.
* `incidenceKloosterman4Raw_eq_kloosterman2_correlation`: the four-variable
  product-constraint sum is the correlation of two classical rank-two
  Kloosterman sums `Kl₂(s)·Kl₂(c/s)` over `𝔽_p^*`.
* `all_rank_four_of_deligne_katz` and
  `all_rank_four_of_kloosterman2_correlation` plug the two equivalent forms of
  the external input into package W4's `all_rank_four_of_five_normalized` and
  hence into `PrimeGap182Audit.AllIncidenceRankFourBounds`.
-/

noncomputable section

open Finset PrimeGap182Audit
open PrimeGap37.PeriodFront PrimeGap37.PeriodFront.Window PrimeGap37.ExtW4
open scoped BigOperators

namespace PrimeGap37.ExtR5

/-- `Kl₄(c; 𝔽_p)` of Polymath8a (6.10) with `m = 4` and `k = 𝔽_p`, for an
arbitrary additive character `ψ` of `𝔽_p`.  The normalization is
`q^{-(m-1)/2} = p^{-3/2}`. -/
def kl4 (p : ℕ) [Fact p.Prime] (ψ : AddChar (ZMod p) ℂ) (c : ZMod p) : ℂ :=
  (∑ u : ZMod p, ∑ v : ZMod p, ∑ w : ZMod p, ∑ t : ZMod p,
    if u * v * w * t = c then ψ (u + v + w + t) else 0) /
    ((p : ℂ) * (Real.sqrt p : ℂ))

/-- The existing 182 object is the specialization of the literature object to the
standard additive character. -/
theorem kl4_stdAddChar (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    kl4 p ZMod.stdAddChar c = normalized_four c := rfl

/-- The cited external input: Deligne–Katz for the fourth hyper-Kloosterman sum,
Polymath8a Proposition 6.9 and Remark 6.10 with `m = 4`, `k = 𝔽_p`.  The bound
`|Kl₄(x; k)| ≤ 4` holds for every nontrivial additive character `ψ` of `𝔽_p` and
every `x ≠ 0`; only `p ≥ p₀` is requested.  This is a hypothesis, not a theorem
of this development. -/
def DeligneKatzRankFour (p₀ : ℕ) : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], p₀ ≤ p →
    ∀ ψ : AddChar (ZMod p) ℂ, ψ ≠ 1 → ∀ c : ZMod p, c ≠ 0 → ‖kl4 p ψ c‖ ≤ 4

/-- Specialization to the standard character: the literature bound implies `R5`
on the requested range. -/
theorem normalized_four_le_four_of_deligne_katz {p₀ : ℕ} (hDK : DeligneKatzRankFour p₀) :
    ∀ p : ℕ, ∀ [Fact p.Prime], p₀ ≤ p → ∀ c : ZMod p, c ≠ 0 → ‖normalized_four c‖ ≤ 4 := by
  intro p _ hp c hc
  exact hDK p hp ZMod.stdAddChar (std_nontrivial p) c hc

/-- `R5` itself, from the cited input. -/
theorem R5_of_deligne_katz (hDK : DeligneKatzRankFour 5) :
    ∀ p : ℕ, ∀ [Fact p.Prime], 5 ≤ p → ∀ c : ZMod p, c ≠ 0 → ‖normalized_four c‖ ≤ 4 :=
  normalized_four_le_four_of_deligne_katz hDK

/-- The complete 182 input, from the cited input, through package W4. -/
theorem all_rank_four_of_deligne_katz (hDK : DeligneKatzRankFour 5) :
    AllIncidenceRankFourBounds :=
  all_rank_four_of_five_normalized (R5_of_deligne_katz hDK)

/-- The four-variable product-constraint sum is the correlation of two classical
rank-two Kloosterman sums over `𝔽_p^*`: for every `c`,
`Kl₄(c) = ∑_{s ∈ 𝔽_p^*} Kl₂(s)·Kl₂(c/s)`. -/
theorem incidenceKloosterman4Raw_eq_kloosterman2_correlation (p : ℕ) [Fact p.Prime]
    (c : ZMod p) :
    incidenceKloosterman4Raw c =
      ∑ s : (ZMod p)ˣ, PrimeGap186.unnormalizedKloosterman2 p (s : ZMod p) *
        PrimeGap186.unnormalizedKloosterman2 p (c / (s : ZMod p)) := by
  have hinner (u v : (ZMod p)ˣ) :
      (∑ w : (ZMod p)ˣ, ZMod.stdAddChar ((u : ZMod p) + (v : ZMod p) + (w : ZMod p) +
        c / ((u : ZMod p) * (v : ZMod p) * (w : ZMod p)))) =
      ZMod.stdAddChar ((u : ZMod p) + (v : ZMod p)) *
        PrimeGap186.unnormalizedKloosterman2 p (c / ((u : ZMod p) * (v : ZMod p))) := by
    unfold PrimeGap186.unnormalizedKloosterman2
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [← AddChar.map_add_eq_mul]
    congr 1
    rw [div_div]
    ring
  have hgroup :
      (∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ,
        ZMod.stdAddChar ((u : ZMod p) + (v : ZMod p)) *
          PrimeGap186.unnormalizedKloosterman2 p (c / ((u : ZMod p) * (v : ZMod p)))) =
      ∑ s : (ZMod p)ˣ, PrimeGap186.unnormalizedKloosterman2 p (s : ZMod p) *
        PrimeGap186.unnormalizedKloosterman2 p (c / (s : ZMod p)) := by
    have hfix (u : (ZMod p)ˣ) :
        (∑ v : (ZMod p)ˣ, ZMod.stdAddChar ((u : ZMod p) + (v : ZMod p)) *
          PrimeGap186.unnormalizedKloosterman2 p (c / ((u : ZMod p) * (v : ZMod p)))) =
        ∑ s : (ZMod p)ˣ, ZMod.stdAddChar ((u : ZMod p) + (s : ZMod p) / (u : ZMod p)) *
          PrimeGap186.unnormalizedKloosterman2 p (c / (s : ZMod p)) := by
      refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ ?_
      intro v
      simp only [Equiv.coe_mulLeft, Units.val_mul]
      have hdiv : ((u : ZMod p) * (v : ZMod p)) / (u : ZMod p) = (v : ZMod p) := by
        rw [div_eq_iff u.ne_zero]
        ring
      rw [hdiv]
    simp_rw [hfix]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.sum_mul]
    rfl
  unfold incidenceKloosterman4Raw
  simp_rw [hinner]
  exact hgroup

/-- The same external input, stated in terms of the classical rank-two Kloosterman
sum of PrimeGaps186: the correlation `∑_{s ∈ 𝔽_p^*} Kl₂(s)·Kl₂(c/s)` is bounded by
`4p√p`. -/
theorem all_rank_four_of_kloosterman2_correlation
    (hK : ∀ p : ℕ, ∀ [Fact p.Prime], 5 ≤ p → ∀ c : ZMod p, c ≠ 0 →
      ‖∑ s : (ZMod p)ˣ, PrimeGap186.unnormalizedKloosterman2 p (s : ZMod p) *
        PrimeGap186.unnormalizedKloosterman2 p (c / (s : ZMod p))‖ ≤
        4 * (p : ℝ) * Real.sqrt p) :
    AllIncidenceRankFourBounds := by
  apply all_rank_four_of_five_normalized
  intro p _ hp c hc
  rw [rank_four_normalization c hc, incidenceKloosterman4Raw_eq_kloosterman2_correlation p c]
  exact hK p hp c hc

#print axioms kl4_stdAddChar
#print axioms normalized_four_le_four_of_deligne_katz
#print axioms R5_of_deligne_katz
#print axioms all_rank_four_of_deligne_katz
#print axioms incidenceKloosterman4Raw_eq_kloosterman2_correlation
#print axioms all_rank_four_of_kloosterman2_correlation

end PrimeGap37.ExtR5

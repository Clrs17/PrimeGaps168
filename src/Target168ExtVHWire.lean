import Target168ExtVInitial
import Target168ExtHGlobal

/-! `research/dhl37/target168_rough_initial.md` §2 — the downstream wiring of the
chain of package V that consumed the interface `ExtV.UnitMean`.

Package VH imports **both** `Target168ExtVInitial` (package V) and
`Target168ExtHGlobal` (package H).  `Target168ExtHUnitMean` already imports
`Target168ExtVInitial`, so V can never import H; this module is the place where
the two sides meet, and no file of V, of H or of Y is modified.

The only statement of V that depends on `ExtV.UnitMean` is
`ExtV.unit_mean_at_q` (`Target168ExtVInitial.lean` L242 ff.).  `ExtV.UnitMean`
as literally stated is refuted by the kernel in package H
(`ExtH.not_unitMean : 0 < Bw → ¬ ExtV.UnitMean 1 ε C Bw`): the object
`ExtV.unitAverage` carries the Poisson factor `N/q³` while the claimed bound
carries `N/Q³` with no relation between `q` and `Q`, and its constant `C` is
`q`-independent while the divisor power `τ(q)³` of the actual estimate is not.

The corrected chain is therefore:

* `unit_mean_at_q_atQ` — the statement of `ExtV.unit_mean_at_q` with
  `ExtH.UnitMeanAtQ` in place of `ExtV.UnitMean`, with `Q ≤ q`, `Squarefree q`,
  `Function.Injective χ` and the explicit divisor power `τ(q)³` of the cited
  paragraph `≪ x^{o(1)} N L₁L₂L₃/(Q³φ(q)) ≪ x^{3ε/2+o(1)}/φ(q)`;
* `unit_mean_at_q_holds` — the same estimate with no interface hypothesis at
  all, obtained from `ExtH.viaAtQ` applied to `ExtH.unitMeanAtQ_holds`;
* `dyadic_total_vh` — the dyadic sum of `ExtH.dyadic_total`, which is the
  corrected chain summed over one genuine dyadic box;
* `unit_mean_chain` — both ends of the corrected chain in one statement, for
  the final assembly.

All of them are about the actual objects `ExtV.unitAverage`, `ExtH.masked` and
`ExtH.tau`; no weight, measure or error function is introduced here. -/

noncomputable section
namespace PrimeGap37.ExtVH
open PrimeGap37.ExtV (unitAverage)

/-! ### The corrected form of `ExtV.unit_mean_at_q` -/

/-- `target168_rough_initial.md` §2, second `≪`, in the corrected interface:
for the actual object `ExtV.unitAverage`, the interface
`ExtH.UnitMeanAtQ x ε C Bw` gives
`unitAverage … ≤ C·τ(q)³·Bw³·x^{3ε/2}/φ(q)`.

Compared with `ExtV.unit_mean_at_q` the hypothesis `ExtV.UnitMean x ε C Bw` is
replaced by `ExtH.UnitMeanAtQ x ε C Bw`, the relation `Q ≤ q` used by the cited
paragraph is stated, `q` is squarefree, `χ` is injective, and the `q`-dependent
divisor power `τ(q)³` is explicit.  The arithmetic
`N·L₁L₂L₃/Q³ = x^{3ε/2}` is the one of `ExtV.unit_mean_scale` and
`ExtV.rpow_three`, i.e. exactly the arithmetic `ExtV.unit_mean_at_q` performs. -/
theorem unit_mean_at_q_atQ {x ε C Bw : ℝ} (hx : 0 < x)
    (h : PrimeGap37.ExtH.UnitMeanAtQ x ε C Bw)
    (q : ℕ) [NeZero q] (hq : Squarefree q) (χ : AddChar (ZMod q) ℂ)
    (hc : Function.Injective χ) (ψ₁ ψ₂ ψ₃ : ℝ → ℂ) {Q N₁ N₂ N₃ : ℝ}
    (hQ : 0 < Q) (hQq : Q ≤ (q : ℝ)) (h1 : 0 < N₁) (h2 : 0 < N₂) (h3 : 0 < N₃)
    (hw₁ : ∀ t, ‖ψ₁ t‖ ≤ Bw) (hw₂ : ∀ t, ‖ψ₂ t‖ ≤ Bw) (hw₃ : ∀ t, ‖ψ₃ t‖ ≤ Bw) :
    unitAverage q χ ψ₁ ψ₂ ψ₃ N₁ N₂ N₃ (x ^ (ε / 2) * Q / N₁) (x ^ (ε / 2) * Q / N₂)
        (x ^ (ε / 2) * Q / N₃) (N₁ * N₂ * N₃) ≤
      C * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 * x ^ (3 * ε / 2) / (Nat.totient q : ℝ) := by
  have hb := h.bound q χ ψ₁ ψ₂ ψ₃ Q N₁ N₂ N₃ hQ hQq hq hc h1 h2 h3 hw₁ hw₂ hw₃
  have hs := PrimeGap37.ExtV.unit_mean_scale (t := x ^ (ε / 2)) hQ.ne' h1.ne' h2.ne' h3.ne'
  have hr := PrimeGap37.ExtV.rpow_three (ε := ε) hx
  have key : C * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 * (N₁ * N₂ * N₃) *
      (x ^ (ε / 2) * Q / N₁) * (x ^ (ε / 2) * Q / N₂) * (x ^ (ε / 2) * Q / N₃) /
      (Q ^ 3 * (Nat.totient q : ℝ)) =
      C * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 * x ^ (3 * ε / 2) / (Nat.totient q : ℝ) := by
    rw [← div_div]
    have hnum : C * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 * (N₁ * N₂ * N₃) *
        (x ^ (ε / 2) * Q / N₁) * (x ^ (ε / 2) * Q / N₂) * (x ^ (ε / 2) * Q / N₃) / Q ^ 3 =
        C * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 * x ^ (3 * ε / 2) := by
      calc C * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 * (N₁ * N₂ * N₃) *
            (x ^ (ε / 2) * Q / N₁) * (x ^ (ε / 2) * Q / N₂) * (x ^ (ε / 2) * Q / N₃) / Q ^ 3
          = C * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 *
              ((N₁ * N₂ * N₃) * (x ^ (ε / 2) * Q / N₁) * (x ^ (ε / 2) * Q / N₂) *
                (x ^ (ε / 2) * Q / N₃) / Q ^ 3) := by ring
        _ = C * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 * x ^ (3 * ε / 2) := by rw [hs, hr]
    rw [hnum]
  exact hb.trans_eq key

/-- `target168_rough_initial.md` §2 with the interface discharged: for every
`x > 0`, every squarefree modulus `q`, every injective additive character and
every triple of free-axis multipliers bounded by `Bw`,
`unitAverage … ≤ 8·τ(q)³·Bw³·x^{3ε/2}/φ(q)`.
This is `ExtH.viaAtQ` applied to `ExtH.unitMeanAtQ_holds`; it is the corrected
replacement of the unusable call of `ExtV.unit_mean_at_q`. -/
theorem unit_mean_at_q_holds {x ε Bw : ℝ} (hx : 0 < x)
    (q : ℕ) [NeZero q] (hq : Squarefree q) (χ : AddChar (ZMod q) ℂ)
    (hc : Function.Injective χ) (ψ₁ ψ₂ ψ₃ : ℝ → ℂ) {Q N₁ N₂ N₃ : ℝ}
    (hQ : 0 < Q) (hQq : Q ≤ (q : ℝ)) (h1 : 0 < N₁) (h2 : 0 < N₂) (h3 : 0 < N₃)
    (hw₁ : ∀ t, ‖ψ₁ t‖ ≤ Bw) (hw₂ : ∀ t, ‖ψ₂ t‖ ≤ Bw) (hw₃ : ∀ t, ‖ψ₃ t‖ ≤ Bw) :
    unitAverage q χ ψ₁ ψ₂ ψ₃ N₁ N₂ N₃ (x ^ (ε / 2) * Q / N₁) (x ^ (ε / 2) * Q / N₂)
        (x ^ (ε / 2) * Q / N₃) (N₁ * N₂ * N₃) ≤
      8 * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 * x ^ (3 * ε / 2) / (Nat.totient q : ℝ) :=
  PrimeGap37.ExtH.viaAtQ hx (PrimeGap37.ExtH.unitMeanAtQ_holds hx) q hq χ hc ψ₁ ψ₂ ψ₃
    hQ hQq h1 h2 h3 hw₁ hw₂ hw₃

/-! ### The corrected chain, summed over one genuine dyadic box -/

/-- The dyadic sum at the end of the corrected chain, as delivered by
`ExtH.dyadic_total`: for every `δ > 0` and every fixed `d, e`, there is `C > 0`
such that on any finite dyadic box of squarefree moduli `Q ≤ q ≤ 2Q` and short
factors `m ≤ 2M` the masked unit average is at most `C·B·Bw³·M·x^{3ε/2+δ}`.
The statement is the one of `ExtH.dyadic_total`, restated here so that the
downstream assembly imports a single module of package VH. -/
theorem dyadic_total_vh {δ : ℝ} (hδ : 0 < δ) (d e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x ε Q M N₁ N₂ N₃ Bw B : ℝ)
      (qs ms : Finset ℕ+) (ψ₁ ψ₂ ψ₃ : PrimeGap37.ExtH.Axis) (W : ℕ+ → ℕ+ → ℂ),
    1 ≤ x → 0 < Q → 0 < M → 0 < N₁ → 0 < N₂ → 0 < N₃ → 0 ≤ Bw → 0 ≤ B →
    (∀ q ∈ qs, Q ≤ (q.val : ℝ) ∧ (q.val : ℝ) ≤ 2 * Q ∧ (q.val : ℝ) ≤ x ^ (2 : ℝ) ∧
      Squarefree q.val) →
    (∀ m ∈ ms, (m.val : ℝ) ≤ 2 * M ∧ (m.val : ℝ) ≤ x ^ (2 : ℝ)) →
    (∀ q ∈ qs, ∀ m ∈ ms, ∀ t, ‖ψ₁ q m t‖ ≤ Bw ∧ ‖ψ₂ q m t‖ ≤ Bw ∧ ‖ψ₃ q m t‖ ≤ Bw) →
    (∀ q ∈ qs, ∀ m ∈ ms, m.val.Coprime q.val →
      ‖W q m‖ ≤ B * PrimeGap37.ExtH.tau q ^ d * PrimeGap37.ExtH.tau m ^ e) →
    (∑ q ∈ qs, ∑ m ∈ ms,
      PrimeGap37.ExtH.masked x ε Q N₁ N₂ N₃ ψ₁ ψ₂ ψ₃ W q m) ≤
      C * B * Bw ^ 3 * M * x ^ (3 * ε / 2 + δ) :=
  PrimeGap37.ExtH.dyadic_total hδ d e

/-- Both ends of the corrected chain in one statement: the per-modulus estimate
of `unit_mean_at_q_holds` for the actual `ExtV.unitAverage`, and the dyadic sum
of `dyadic_total_vh` for the actual `ExtH.masked`. -/
theorem unit_mean_chain {δ : ℝ} (hδ : 0 < δ) (d e : ℕ) {x ε Bw : ℝ} (hx : 0 < x)
    (q : ℕ) [NeZero q] (hq : Squarefree q) (χ : AddChar (ZMod q) ℂ)
    (hc : Function.Injective χ) (ψ₁ ψ₂ ψ₃ : ℝ → ℂ) {Q N₁ N₂ N₃ : ℝ}
    (hQ : 0 < Q) (hQq : Q ≤ (q : ℝ)) (h1 : 0 < N₁) (h2 : 0 < N₂) (h3 : 0 < N₃)
    (hw₁ : ∀ t, ‖ψ₁ t‖ ≤ Bw) (hw₂ : ∀ t, ‖ψ₂ t‖ ≤ Bw) (hw₃ : ∀ t, ‖ψ₃ t‖ ≤ Bw) :
    unitAverage q χ ψ₁ ψ₂ ψ₃ N₁ N₂ N₃ (x ^ (ε / 2) * Q / N₁) (x ^ (ε / 2) * Q / N₂)
        (x ^ (ε / 2) * Q / N₃) (N₁ * N₂ * N₃) ≤
      8 * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 * x ^ (3 * ε / 2) / (Nat.totient q : ℝ) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (x' ε' Q' M N₁' N₂' N₃' Bw' B : ℝ)
      (qs ms : Finset ℕ+) (ψ₁' ψ₂' ψ₃' : PrimeGap37.ExtH.Axis) (W : ℕ+ → ℕ+ → ℂ),
    1 ≤ x' → 0 < Q' → 0 < M → 0 < N₁' → 0 < N₂' → 0 < N₃' → 0 ≤ Bw' → 0 ≤ B →
    (∀ q' ∈ qs, Q' ≤ (q'.val : ℝ) ∧ (q'.val : ℝ) ≤ 2 * Q' ∧ (q'.val : ℝ) ≤ x' ^ (2 : ℝ) ∧
      Squarefree q'.val) →
    (∀ m ∈ ms, (m.val : ℝ) ≤ 2 * M ∧ (m.val : ℝ) ≤ x' ^ (2 : ℝ)) →
    (∀ q' ∈ qs, ∀ m ∈ ms, ∀ t,
      ‖ψ₁' q' m t‖ ≤ Bw' ∧ ‖ψ₂' q' m t‖ ≤ Bw' ∧ ‖ψ₃' q' m t‖ ≤ Bw') →
    (∀ q' ∈ qs, ∀ m ∈ ms, m.val.Coprime q'.val →
      ‖W q' m‖ ≤ B * PrimeGap37.ExtH.tau q' ^ d * PrimeGap37.ExtH.tau m ^ e) →
    (∑ q' ∈ qs, ∑ m ∈ ms,
      PrimeGap37.ExtH.masked x' ε' Q' N₁' N₂' N₃' ψ₁' ψ₂' ψ₃' W q' m) ≤
      C * B * Bw' ^ 3 * M * x' ^ (3 * ε' / 2 + δ)) :=
  ⟨unit_mean_at_q_holds hx q hq χ hc ψ₁ ψ₂ ψ₃ hQ hQq h1 h2 h3 hw₁ hw₂ hw₃,
   dyadic_total_vh hδ d e⟩

/-! ### Why the chain of V had to be corrected -/

/-- The interface `ExtV.UnitMean` of package V is not satisfiable: for `x = 1`
and every `Bw > 0` it is false, for every `ε` and every constant `C`.
This is the kernel refutation `ExtH.not_unitMean` of package H, restated here so
that the diagnostic and the corrected chain live in the same module. -/
theorem unitMean_refuted {ε C Bw : ℝ} (hBw : 0 < Bw) :
    ¬ PrimeGap37.ExtV.UnitMean 1 ε C Bw :=
  PrimeGap37.ExtH.not_unitMean hBw

end PrimeGap37.ExtVH
end

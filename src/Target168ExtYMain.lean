import Target168ExtYMerged

/-!
# The handoff proposition of package Y

This is the exact statement handed to R, for every legal test of
`RoughChoice.Distribution`, every detector `i` and every fixed rectangle `j,k`:

* `W = Mass.W GateAuditFrozen.H x`, the original root `x` and the window
  `I_i(x)` are the ones of the entry `PrimeGap37.RoughCost.conditional_values`;
* `𝒮_jk = live i j k x (W H x)` is the family of supports produced by the two
  actual nonzero coefficients, a nonzero amplitude and `compatible`;
* `Q(S) = level S = W·∏_{p∈S} p`;
* `D_T(ω,S) = delta T (root x) ω S` is the difference of the coherent unit
  class and of the unit average `1_{(m,Q(S))=1}/φ(Q(S))` against the original
  `GateAuditCenter.label`, on the original shifted interval;
* the constant and the threshold depend only on the fixed test and rectangle,
  not on `ω` and not on a single `Q`; the sum is taken for one fixed `ω` first.

The only remaining input is the per-box decomposition with its per-box
distribution estimates, `BoxFamily`, which is the content of packages P, Q, X
(finite identities of the columns) and U, S, V (the three estimates of §5).
-/
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace PrimeGap37.ExtY
open PrimeGap37.Helmert
open Box (Owner)
open Local (Index)
open GateAuditCenter (Test label)
open GateAuditFrozen (H)
open RoughChoice (root)

 
theorem handoff_distribution
    (hY : ∀ (T : Test) (i : Owner) (j k : ℕ), Legal T j k → BoxFamily T i j k) :
    ∀ (T : Test) (i : Owner) (j k : ℕ), Legal T j k →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ ω : Colour x (Mass.W H x) i,
        ∑ S ∈ live i j k x (Mass.W H x),
          ((level S).divisors.card : ℝ)^7 * |delta T (root x) ω S| ≤
            C * x / (Real.log x)^39 :=
  fun T i j k hl => uniform39_of_boxes T i j k (hY T i j k hl)

/-- The same statement in the form consumed by package R. -/
theorem yInput_of_boxes
    (hY : ∀ (T : Test) (i : Owner) (j k : ℕ), Legal T j k → BoxFamily T i j k) :
    YInput :=
  fun T i j k hl => uniform39_of_boxes T i j k (hY T i j k hl)

end PrimeGap37.ExtY
end

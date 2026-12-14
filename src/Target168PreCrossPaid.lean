import Target168PreSignedPaid
import Target168PreCrossDebit
/-! Net price for the full first-crossing decomposition. Only the high
moduli of the boxes and the original signed 'others' column remain. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert ExtY UnifiedError GateAuditFrozen RoughChoice
open GateAuditCenter (Test)
open Helmert.Box (Owner)
open PreUX (allKeys vals edge band others free groupedDiff repeated)
variable {T : Test} {i : Owner} {x j k R : ℕ}
set_option maxHeartbeats 1800000

open PreUX (resolution)
theorem crossing_part (hl : Legal T j k) (i : Owner) (b e : ℕ) (K : ℝ)
    (hk : 0 < K) (he : degree 4 b 39 ≤ e) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ProgressionMoment x 4 b K →
    ∀ (ω : Colour x (Mass.W H x) i) (a : ℕ), Projects (root x) ω a →
    weighted T j k (root x) ω ≤
      C*x/(Real.log x)^39 + crossingCost T i x (resolution e x) a (aboveB1 i j k x) +
      ∑ q ∈ moduli i j k x, weight q * |discrepancy (interval i x) (others T x) q a| := by
  obtain ⟨D,hD,hB⟩ := crossing_low hl i e
  refine ⟨D+5,by positivity,?_⟩
  filter_upwards [hB,residual_paid hl i b 39 e K hk he,eventually_ge_atTop 32768] with x hB hR hx
  intro hM ω rep ha
  let B := allKeys T i x (resolution e x)
  let f := vals T x (resolution e x)
  let U := Icc 1 (3*x)
  let Z := residual T i x B f
  have split : ∀ n, original T i x n = (∑ w : B, f w.val n) + Z n := by
    intro n
    rw [sum_coe_sort B (fun w => f w n),original_split hl hx]
    unfold Z residual
    ring
  have hs : interval i x ⊆ U := in_outer (by omega)
  have hL : weighted T j k (root x) ω ≤ crossingCost T i x (resolution e x) rep (moduli i j k x) +
      ∑ q ∈ moduli i j k x, weight q * |discrepancy U Z q rep| := by
    rw [weighted_eq_image (Mass.W_positive H x) ha]
    unfold crossingCost
    rw [sum_comm,← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    rw [← zero_extension T i hs,discrepancy_decomposition U _ (fun w : B => f w.val) Z split,
      ← mul_sum,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [sum_coe_sort B (fun w => discrepancy U (f w) q rep)]
    exact abs_sum_le_sum_abs _ _
  rw [split_crossing] at hL
  refine (hL.trans (add_le_add (add_le_add (hB ω rep ha) le_rfl) (hR hM ω rep ha))).trans_eq ?_
  ring

#print axioms crossing_part

end PrimeGap37.PreX
end

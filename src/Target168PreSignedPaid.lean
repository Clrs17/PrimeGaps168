import Target168PreSigned
import Target168PreUXPaid
import Target168PreUXResolution
import Target168PreUXHead
/-! Actual head and common resolution. There are exactly five charges,
paid once for the entire family, independently of precision e. -/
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

open PreUX (resolution head cutoff target)
theorem residual_paid (hl : Legal T j k) (i : Owner) (b A e : ℕ) (K : ℝ)
    (hk : 0 < K) (he : degree 4 b A ≤ e) :
    ∀ᶠ x : ℕ in atTop, ProgressionMoment x 4 b K →
    ∀ (ω : Colour x (Mass.W H x) i) (a : ℕ), Projects (root x) ω a →
    (∑ q ∈ moduli i j k x, weight q * |discrepancy (Icc 1 (3*x))
      (residual T i x (allKeys T i x (resolution e x)) (vals T x (resolution e x))) q a|) ≤
    (∑ q ∈ moduli i j k x, weight q * |discrepancy (interval i x) (others T x) q a|) +
      5*((x:ℝ)/(Real.log x)^A) := by
  filter_upwards [free_paid T i j k hl A,repeated_paid T i j k hl A,
    PreUX.stopped_paid T i j k hl 1 b A K hk,PreUX.spill_paid T i j k hl 1 b A K hk,
    PreUX.actual_head hl,PreUX.panel_size hl i e,eventually_ge_atTop 32768,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop 1)] with x hf hr hg hw hh hN hx hL
  intro hP ω a ha
  have hs : interval i x ⊆ Icc 1 (3*x) := in_outer (by omega)
  have hR : 4 ≤ resolution e x := (show 4 ≤ 12 by decide).trans hN.1
  have hR' : Real.log x^(degree 4 b A+2) ≤ resolution e x :=
    (pow_le_pow_right₀ hL (Nat.add_le_add_right he 2)).trans (PreUX.resolution_ge e x)
  have hF : ∀ d ∈ Icc 1 (3*x), |head T x d| ≤ divisorWeight 1 (Real.log x) d :=
    fun d hd => hh d (mem_Icc.mp hd).1
  have hZ := PreUX.cutoff_range hl (x:=x) (by omega)
  have hG := hg hP _ (cutoff T x) (target T x) _ (head T x) hR hR' hZ.1 hZ.2.1 hs hF ω a ha
  have hW := hw hP hL _ hR' _ hF (cutoff T x) (target T x)
  have hB := add_le_add (add_le_add (add_le_add (add_le_add (le_refl
    (∑ q ∈ moduli i j k x, weight q * |discrepancy (interval i x) (others T x) q a|))
      (hf ω a ha)) (hr ω a ha _ hs)) hG) (hW false ω a ha)
  refine le_trans ?_ ((add_le_add hB (hW true ω a ha)).trans_eq (by ring))
  simp only [← sum_add_distrib,← mul_add]
  exact sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
    (signed_price (i:=i) hl hx hR q a) (by unfold weight; positivity)

#print axioms residual_paid

end PrimeGap37.PreX
end

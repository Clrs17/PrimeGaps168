import Target168PreThreeLow
import Target168PreThreeSide
import Target168PreRowsCube
/-! Original tricolour smooth window. Peel the last smooth axis only
for the low-modulus BV bound, before taking any absolute values. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreThree
open PreUX ExtU PreDirect PreU
open PeriodFront.Outer (shortSW supported)
set_option maxHeartbeats 2100000
variable {X R u v w n i j k : ℕ}

open Helmert GateAuditFrozen RoughChoice
open GateAuditCenter (Test)
open UnifiedError (discrepancy)

theorem low_cube (r e κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (T : Test) (i : Box.Owner) (j k : ℕ), ExtY.Legal T j k →
    ∀ ω : ExtY.Colour X (Mass.W H X) i, ∀ a, ExtY.Projects (root X) ω a →
    ∀ (R u v w : ℕ) (D : Finset ShortTag) (c : ℝ),
      32 ≤ R → (R:ℝ) ≤ Real.log X^e → |c| ≤ Real.log X^r →
      (X:ℝ)^(0.125:ℝ) ≤ center R w → center R w ≤ (X:ℝ)^(0.5:ℝ) →
      (∀ z ∈ D, ∀ p ∈ z.1, p.Prime) →
      (∀ z ∈ D, 0 < shortN z ∧ liveLabel X R u v w (shortN z)) →
      (∑ q ∈ lowModuli i j k X, PreX.weight q *
        |discrepancy (Icc 1 (3*X)) (signedCube R u v w D c) q a|) ≤
        C*X/(Real.log X)^(39+κ) := by
  obtain ⟨C,hC,h⟩ := low_separated (Or.inl (low_uniform e ((r+3)+1+1))) κ
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hlog.eventually (eventually_ge_atTop 1)] with X hp hl
  intro T i j k hT ω a ha R u v w D c hR hc hc' hw hw' hpr hf
  have hr : 1 ≤ R := by omega
  have hwgt : bounded X (r+3) (fibreWeight D c) := by
    intro d hd
    have ht : 1 ≤ tau d := PreX.tau_one hd
    refine (fibre_bound D c hd hpr).trans ?_
    rw [mul_comm]
    exact mul_le_mul (pow_le_pow_right₀ ht (by omega))
      (hc'.trans (pow_le_pow_right₀ hl (by omega))) (abs_nonneg _)
      (pow_nonneg (zero_le_one.trans ht) _)
  have hgeo : ∀ d, 0 < d → fibreWeight D c d ≠ 0 → liveLabel X R u v w d := by
    intro d _ hh
    unfold fibreWeight at hh
    obtain ⟨z,hz,_⟩ := exists_ne_zero_of_sum_ne_zero hh
    rw [← (mem_filter.mp hz).2]
    exact (hf z (mem_filter.mp hz).1).2
  let s : LowKey := ⟨R,w,twoAxis R u v (fibreWeight D c)⟩
  have hs : LowKey.Live e (r+3+1+1) X s :=
    ⟨hR,hc,hw,hw',((hwgt.axis hl hr u).axis hl hr v),fun _ _ h => two_sides hR hgeo h⟩
  refine hp T i j k hT ω a ha s hs _ _ ?_
  rw [signedCube_conv hr u v w D c (fun z hz => (hf z hz).1)]
  exact clip_conv _ _ (two_window hR hgeo)

#print axioms low_cube
end PrimeGap37.PreThree
end

import Target168PreThreeBV
import Target168PreThreeAbove
import Target168PreThreeLayers
import Target168PreThreeScale
import Target168PreThreeCaps
import Target168PreThreeFibre
import Target168PreRowsProfile
import Target168PreRowsSYLabels
/-! Three unhit axes on the original mesh, frozen scalar c, all
Möbius signs. The enlarged window is charged separately at the two
endpoints. Only the stated primitive estimates are external. -/
open Finset Filter
open scoped Classical FourierTransform SchwartzMap
noncomputable section
namespace PrimeGap37.PreThree
open PreTV PreX PreDiv
set_option maxHeartbeats 2800000

open ExtT Helmert GateAuditFrozen RoughChoice PreU
open GateAuditCenter (Test)
open RoughSchedule (read)
open PrePoisson UnifiedError
open ExtV PreMoving PreSecond PreRegular PreShared
open RoughInner (wt)
variable {X j k : ℕ} {T : Test}

theorem full_payment (hl : ExtY.Legal T j k) (i : Box.Owner)
    (hr : (actualRow T).1 ≤ 534000) (r e κ : ℕ)
    {K : ℝ} (hK : 0 ≤ K) (hw : PreFlat.WeilTwo) (hf : PreFlat.FKM K)
    {ρ : Triple → ℂ} (hρ : Removed ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ (ω : ExtY.Colour X (Mass.W H X) i) (a : ℕ),
    ExtY.Projects (root X) ω a →
    ∀ (R u v w : ℕ) (D : Finset ShortTag) (c : ℝ),
      32 ≤ R → (R:ℝ) ≤ (Real.log X)^e → |c| ≤ (Real.log X)^r →
      (X:ℝ)^(0.125:ℝ) ≤ center R w → center R w ≤ (X:ℝ)^(0.5:ℝ) →
      D.Nonempty → (∀ z ∈ D, ∀ p ∈ z.1, p.Prime) →
      (∀ z ∈ D, 0 < shortN z ∧ liveLabel X R u v w (shortN z) ∧
        wt X (shortN z) ≤ read (actualRow T).2.2.1+micro) →
      (∀ m : ℝ, 0 ≤ m → m ≤ read (actualRow T).2.2.1+micro →
        SYPrimitive X 2 2 ((X:ℝ)^m) (litLoss X) (shortLabels D).card ∧
        ∀ d : ℕ, 0 < d → d ≤ X →
          SY828 (Icc 1 ⌊2*(X:ℝ)^m⌋₊) ((X:ℝ)^m) d (litLoss X)) →
      (∀ t : Triple, P t ≤ X^3 → PreSecond.CRT t a) →
      (∑ q ∈ moduli i j k X, weight q * |discrepancy (Icc 1 (3*X)) (signedCube R u v w D c) q a|) ≤
        C*X/(Real.log X)^(39+κ) := by
  obtain ⟨C,hC,hlo⟩ := low_cube r e κ
  refine ⟨C+102045,by positivity,?_⟩
  filter_upwards [hlo,above_payment hl i hr r e (39+κ) hK hw hf hρ] with X low high
  intro ω a ha R u v w D c hR hR' hc hl' hu' hD hprime hd hsy hcrt
  refine (high ω a ha R u v w D c hR hR' hc hD hprime hd hsy hcrt).trans ?_
  have hu := low T i j k hl ω a ha R u v w D c hR hR' hc hl' hu' hprime
    (fun z hz => ⟨(hd z hz).1,(hd z hz).2.1⟩)
  exact (add_le_add hu le_rfl).trans_eq (by rw [add_mul,add_div,mul_div_assoc 102045])

#print axioms full_payment
end PrimeGap37.PreThree
end

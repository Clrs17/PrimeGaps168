import Target168PreThreeFull
import Target168PreThreeGuard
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

open PreUX

theorem kept_payment (hl : ExtY.Legal T j k) (i : Box.Owner)
    (hr : (actualRow T).1 ≤ 534000) (e κ : ℕ)
    {K : ℝ} (hK : 0 ≤ K) (hw : PreFlat.WeilTwo) (hf : PreFlat.FKM K)
    {ρ : Triple → ℂ} (hρ : Removed ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ (ω : ExtY.Colour X (Mass.W H X) i) (a : ℕ),
    ExtY.Projects (root X) ω a →
    ∀ A R : ℕ, 44 ≤ A → 32 ≤ R → (R:ℝ) ≤ (Real.log X)^e →
    ∀ s ∈ activeTriples T i X A, ∀ b : Coords,
      (kept T i X A R s b).Nonempty → longPairs T X R b →
      (∀ m : ℝ, 0 ≤ m → m ≤ read (actualRow T).2.2.1+micro →
        SYPrimitive X 2 2 ((X:ℝ)^m) (litLoss X) (shortLabels (kept T i X A R s b)).card ∧
        ∀ d : ℕ, 0 < d → d ≤ X →
          SY828 (Icc 1 ⌊2*(X:ℝ)^m⌋₊) ((X:ℝ)^m) d (litLoss X)) →
      (∀ t : Triple, P t ≤ X^3 → PreSecond.CRT t a) →
      (∑ q ∈ moduli i j k X, weight q * |discrepancy (Icc 1 (3*X))
        (signedCube R b.1 b.2.1 b.2.2 (kept T i X A R s b) (triCoeff T i X A s)) q a|) ≤
        C*X/(Real.log X)^(39+κ) := by
  obtain ⟨C,hC,h⟩ := full_payment hl i hr 1 e κ hK hw hf hρ
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨C,hC,?_⟩
  filter_upwards [h,kept_centers hl (height_cap hl hr) i,triCoeff_bound hl i,
    hlog.eventually (eventually_ge_atTop (triCap T)),eventually_ge_atTop 168,
    power_log (by norm_num [PreUX.epsilon] : (0:ℝ) < PreUX.epsilon) 4 (by norm_num) 0]
    with X pay cen hc hX hx h4
  intro ω a ha A R hA hR hR' s hs b hb hp hsy hcrt
  have hr' : 1 ≤ R := by omega
  obtain ⟨_,_,hw₁,hw₂⟩ := cen A R hA hr' s hs b hb
  rw [Real.rpow_zero,pow_zero,mul_one,mul_one] at h4
  exact pay ω a ha R _ _ _ _ _ hR hR' (by rw [pow_one];exact (hc A s).trans hX)
    hw₁ hw₂ hb (fun _ hy => (kept_data hx hy).1) (fun _ hy =>
      ⟨(kept_data hx hy).2.1,(kept_data hx hy).2.2,kept_short hl hx hA hr' hs h4 hp hy⟩)
    hsy hcrt

#print axioms kept_payment
end PrimeGap37.PreThree
end

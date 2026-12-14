import Target168PreHighOriginal
import Target168PreHighProfile
import Target168PreRowsCRT
/-! Actual three-smooth box with fixed published local inputs.
Cutoff and analytic Poisson identity are supplied here. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT Helmert GateAuditFrozen RoughChoice PreU
open GateAuditCenter (Test)
open RoughSchedule (read)
open GateAuditOrdinary (physical)
variable {X j k q a : ℕ} {T : Test} {i : Box.Owner} {l m : ℝ}

open PrePoisson UnifiedError
open ExtV PreMoving PreSecond PreRegular PreShared
open scoped FourierTransform SchwartzMap
theorem physical_payment (hl : ExtY.Legal T j k) (i : Box.Owner)
    (hr : (actualRow T).1 ≤ 534000) (e r A J : ℕ) (hj : 10000000000 ≤ J)
    {C : ℝ} (hc : 0 < C)
    {K : ℝ} (hK : 0 ≤ K) (hw : PreFlat.WeilTwo) (hf : PreFlat.FKM K)
    {ρ : Triple → ℂ} (hρ : Removed ρ) :
    ∀ᶠ X : ℕ in atTop, ∀ (ω : ExtY.Colour X (Mass.W H X) i) (a : ℕ),
    ExtY.Projects (root X) ω a →
    ∀ (l m : ℝ) (Q S : Finset ℕ) (f : ℕ → ℝ) (ms : Finset ℕ+) (α : ℕ+ → ℂ)
      (x y z : FreeAxis) (Bw B : ℝ),
      Q.Nonempty → Q ⊆ middleModuli i j k X l →
      0.499986 ≤ l → 0 ≤ m → m ≤ read (actualRow T).2.2.1+micro →
      (∀ n ∈ ms, ∀ u ∈ x.I, ∀ v ∈ y.I, ∀ w ∈ z.I, n.val*(u*v*w) ∈ S) →
      (∀ n ∈ S, (f n:ℂ) = ordered ms α x y z n) →
      (∀ b ∈ ({x,y,z} : Finset FreeAxis),
        1 ≤ b.N ∧ b.sup ≤ (X:ℝ)^2 ∧ seminorm b.F J ≤ X) →
      (∑ n ∈ ms, ‖α n‖) ≤ (X:ℝ)^3 →
      1 ≤ Bw → 0 ≤ B → B*Bw^3 ≤ (Real.log X)^r →
      (∀ n ∈ ms, (n.val:ℝ) ≤ 2*(X:ℝ)^m ∧ n.val ≤ X^2) →
      (∀ t, ‖x.ft t‖ ≤ Bw ∧ ‖y.ft t‖ ≤ Bw ∧ ‖z.ft t‖ ≤ Bw) →
      (∀ n ∈ ms, ‖α n‖ ≤ B * ExtH.tau n ^ e) →
      (X:ℝ) ≤ C*(X:ℝ)^m*(x.N*y.N*z.N) →
      SYPrimitive X 2 2 ((X:ℝ)^m) (litLoss X) ms.card →
      (∀ d : ℕ, 0 < d → d ≤ X → SY828 (labels ms) ((X:ℝ)^m) d (litLoss X)) →
      (∀ Z : Physical, Z.x = X → (∃ q ∈ positives Q, q.val = Z.Q) → Profile Z m x y z) →
      (∀ t : Triple, P t ≤ X^3 → PreSecond.CRT t a) →
      (∑ q ∈ Q, weight q * |discrepancy S f q a|) ≤ 3*((X:ℝ)/(Real.log X)^A) := by
  obtain ⟨φ,hφ⟩ := cutoff_exists hc
  filter_upwards [smooth_payment hl i hr e r A J hj hc hφ hK hw hf hρ,smooth_envelope]
    with X hF hS
  intro ω a ha l m Q S f ms α x y z Bw B hne hq hlo hm hu hs hfe hc' hw' hBw hb hB hn ht hα
    hN hprim hsel hsb hP
  refine hF ω a ha l m Q S f ms α x y z Bw B hne hq hlo hm hu hs hfe hc' hw' hBw hb hB hn ht hα
    hN hprim hsel (fun Z hx hz => hS hx (hsb Z hx hz)) ?_
  exact fun t ht Y hY => poisson_of_crt t a (hP t ht) hY φ hφ.compact hφ.real

#print axioms physical_payment

end PrimeGap37.PreDiv
end


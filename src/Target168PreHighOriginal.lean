import Target168PreHighLivePrice
import Target168PreHighBox
import Target168PreHighPaid
import Target168PreHighLog
import Target168PreFree
/-! One physical three-smooth box of the actual separated family.
Keep the complex sum inside each occupied half-octave. -/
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
theorem smooth_payment (hl : ExtY.Legal T j k) (i : Box.Owner)
    (hr : (actualRow T).1 ≤ 534000) (e r A J : ℕ) (hj : 10000000000 ≤ J)
    {C : ℝ} (hc : 0 < C) {φ : 𝓢(ℝ,ℂ)} (hφ : Cutoff C φ)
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
      (∀ Z : Physical, Z.x = X → (∃ q ∈ positives Q, q.val = Z.Q) → SmoothBand Z m x y z) →
      (∀ t : Triple, P t ≤ X^3 → ∀ Y : ℝ, 0 < Y →
        Poisson t a (weights φ Y) (stretchedFT φ Y)) →
      (∑ q ∈ Q, weight q * |discrepancy S f q a|) ≤ 3*((X:ℝ)/(Real.log X)^A) := by
  filter_upwards [physical_three hl i hr e r A J hj,
    price_slice hc hφ e r hK hw hf,high_paid A (half_pos saving_pos)]
    with X hbox hpr hp
  intro ω a ha l m Q S f ms α x y z Bw B hne hq hlo hm hu hs hfe hc' hw' hBw hb hB hn ht hα
    hN hprim hsel hsb hP
  have hwn := zero_le_one.trans hBw
  obtain ⟨G,hg,hp',ht',hbound⟩ := hbox ω a ha l m Q S f ms α x y z Bw B
    hne hq hlo hm hu hs hfe hc' hw' hwn hb hB hn ht hα
  have hshape := RoughSchedule.sixth_shape (actualRow T) (actualRow_spec hl).1 hr
  have hb' : B ≤ (Real.log X)^r :=
    (le_mul_of_one_le_right hb (one_le_pow₀ hBw)).trans hB
  have hcα : ∀ n ∈ ms, ‖α n‖ ≤ (Real.log X)^r * ExtH.tau n ^ e := fun n h =>
    (hα _ h).trans (mul_le_mul_of_nonneg_right hb' (pow_nonneg (Nat.cast_nonneg _) _))
  have hslices := hpr G hρ (fun q h => (hp' q h).2) hg hshape hm hu hN hn hcα hprim hsel hsb
  have hall := hp G a ms α x y z (hc' x (by simp)).1 (hc' y (by simp)).1
    (hc' z (by simp)).1 (fun t h w _ => hslices t (ht' t h) (hP t (ht' t h)) w)
  rw [← G.cell_sum] at hbound
  exact hbound.trans ((add_le_add hall le_rfl).trans_eq (by ring))

#print axioms smooth_payment

end PrimeGap37.PreDiv
end


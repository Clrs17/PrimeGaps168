import Target168PreHighTsum
import Target168PreHighPaid
/-! Both Fourier reductions on original coefficients, for each
occupied slice. The reference Q is itself an original physical modulus. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT PreCenter
variable {X : ℕ} {H u s l m : ℝ} {t : Triple} {S : Finset ℕ} {R : ℕ → Finset ℕ}


open MeasureTheory PrePoisson PreMoving PreSecond ExtVRows
open scoped FourierTransform SchwartzMap
open SwitchLocal (tone phase tone_integrable tone_integral phase_norm)

open PreRows PreRegular PreShared ExtV RoughContinuous
variable {Q : Finset ℕ+} {x y z : FreeAxis}

theorem price_slice {C : ℝ} (hc : 0 < C) {φ : 𝓢(ℝ,ℂ)} (hφ : Cutoff C φ)
    (e r : ℕ) {B : ℝ} (hb : 0 ≤ B) (hw : PreFlat.WeilTwo) (hf : PreFlat.FKM B) :
    ∀ᶠ X : ℕ in atTop,
    ∀ {H u s l m : ℝ} {Q : Finset ℕ+} {a : ℕ} {ρ : Triple → ℂ}
      {ms : Finset ℕ+} {α : ℕ+ → ℂ} {x y z : FreeAxis},
      ∀ G : Family X H u s l m Q, Removed ρ → (∀ q ∈ Q, a.Coprime q.val) →
      MicroGap H l → Shape H u s → 0 ≤ m → m ≤ u+micro →
      (X:ℝ) ≤ C*(X:ℝ)^m*(x.N*y.N*z.N) →
      (∀ n ∈ ms, (n.val:ℝ) ≤ 2*(X:ℝ)^m ∧ n.val ≤ X^2) →
      (∀ n ∈ ms, ‖α n‖ ≤ (Real.log X)^r * ExtH.tau n ^ e) →
      SYPrimitive X 2 2 ((X:ℝ)^m) (litLoss X) ms.card →
      (∀ y : ℕ, 0 < y → y ≤ X → SY828 (labels ms) ((X:ℝ)^m) y (litLoss X)) →
      (∀ Z : Physical, Z.x = X → (∃ q ∈ Q, q.val = Z.Q) → SmoothBand Z m x y z) →
      ∀ t : Triple, P t ≤ X^3 →
      (∀ Y : ℝ, 0 < Y → Poisson t a (weights φ Y) (stretchedFT φ Y)) →
      ∀ w : ℕ × ℕ, (G.slice x y z t w).Nonempty →
        ‖G.piece a ms α x y z t w‖ ≤ (X:ℝ)^(1-saving/2) * fee t := by
  filter_upwards [first_bound hc,price_T hc hφ e r hb hw hf] with X hF hT
  intro H u s l m Q a ρ ms α x y z G hρ ha hg hsh hm hu hN hn hα hprim hsel hS t ht hP w hne
  obtain ⟨Z,hx,hz,hpay⟩ := hT (G.linked hne) hg hsh hm hu ht hn hα hprim hsel
  obtain ⟨p,_,hq⟩ := G.observed hz
  have hs := hS Z hx ⟨p.1.val,p.1.property,hq⟩
  have hm1 : m ≤ 1 := by unfold micro at hu; linarith only [hu,hsh.short]
  refine hF G ms α x y z hρ ha hne hx hz hm1 ht hN hs (by unfold fee; positivity) ?_
  exact hpay a (fun _ _ _ hv => G.active_units ha hv) (hP _ (hb_pos _ _ _))

#print axioms price_slice

end PrimeGap37.PreDiv
end


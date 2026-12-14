import Target168PreHighWaveBound
import Target168PreHighFlux
/-! SY (moving_row_dispersion_bounds), first reduction, with an
explicit Fourier envelope for the physical long windows. -/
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

variable {Z : Physical} {Q : Finset ℕ+} {x y z : FreeAxis}
def SmoothBand (Z : Physical) (m : ℝ) (x y z : FreeAxis) : Prop :=
  ∃ (φ : Fourier → 𝓢(ℝ,ℂ)) (κ : ℝ → ℝ), Interpolates Z x y z φ ∧
    Integrable κ ∧ (∀ ξ, 0 ≤ κ ξ) ∧ (∫ ξ, κ ξ) ≤ 1 ∧
    ∀ h ξ, ‖(𝓕 (φ h)) ξ‖ ≤ (Z.x:ℝ)^(eps/4) * front Z m * κ ξ

theorem angled_cap :
    ∀ᶠ X : ℕ in atTop, ∀ {H u s l m : ℝ} {S : Finset ℕ} {R : ℕ → Finset ℕ}
    {t : Triple}, Linked X H u s l m t S R →
    ∀ (a : ℕ) (ms : Finset ℕ+) (α : ℕ+ → ℂ) (x y z : FreeAxis) (Z : Physical) (ξ : ℝ),
    ∀ v ∈ S, ∀ r ∈ R v,
    ‖angled t Z (Family.original X a ms α x y z) ξ r v‖ ≤ (X:ℝ)^eps := by
  filter_upwards [Family.phase_weight_cap eps_pos] with X hc
  intro H u s l m S R t F a ms α x y z Z ξ v hv r hr
  have hn := (F.witness _ hv _ hr).facts
  let n : ℕ+ := ⟨b t*v*r, Nat.mul_pos (Nat.mul_pos (b_pos t) hn.1) hn.2.1⟩
  rw [angled,norm_mul,phase_norm,one_mul]
  change ‖Family.original X a ms α x y z n.val‖ ≤ _
  rw [Family.original_pos]
  exact hc n (F.home _ hv _ hr) _

theorem first_bound {C : ℝ} (hc : 0 < C) :
    ∀ᶠ X : ℕ in atTop,
    ∀ {H u s l m : ℝ} {Q : Finset ℕ+} {ρ : Triple → ℂ}
      {t : Triple} {w : ℕ × ℕ} {Z : Physical} {a : ℕ} {K : ℝ}
      (G : Family X H u s l m Q) (ms : Finset ℕ+) (α : ℕ+ → ℂ) (x y z : FreeAxis),
      let S := G.ss (G.slice x y z t w)
      let R := G.rr (G.slice x y z t w)
      Removed ρ → (∀ q ∈ Q, a.Coprime q.val) → (G.slice x y z t w).Nonempty →
      Z.x = X → Minimum Z t S R → m ≤ 1 → P t ≤ X^3 →
      (X:ℝ) ≤ C*(X:ℝ)^m*(x.N*y.N*z.N) → SmoothBand Z m x y z →
      0 ≤ K → (∀ β : ℕ → ℕ → ℂ, (∀ v ∈ S, ∀ d ∈ R v, ‖β d v‖ ≤ (X:ℝ)^eps) →
        (X:ℝ)^(eps/2)*outer Z m t *
          Tsum t a S R (labels ms) (coeff α) β (C*commonHb Z m t) ≤ K) →
      ‖G.piece a ms α x y z t w‖ ≤ K := by
  filter_upwards [band_bound,angled_cap,
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C))] with X hB hA hh
  intro H u s l m Q ρ t w Z a K G ms α x y z S R hρ ha hn hx hz hm ht hN hF hK hb
  obtain ⟨p,hp,_,he⟩ := G.common_cut hz hx hc hN
  obtain ⟨φ,κ,hφ,hi,hk,h1,h2⟩ := hF
  have F := G.linked hn
  obtain ⟨v,hv,r,hr,hq⟩ := hz.occurs
  subst X
  have hb' := volume_cap Z t hh (hq.le.trans (F.home _ hv _ hr)) hm
  rw [G.band_exact hρ ha hp ms α rfl hz hφ]
  exact hB rfl hρ ht hb' (fun _ h => (mem_filter.mp h).2.1) he hi hk h1
    (fun h _ => h2 h) hK (fun ξ => hb _ (hA F a ms α x y z Z ξ))

#print axioms angled_cap
#print axioms first_bound

end PrimeGap37.PreDiv
end

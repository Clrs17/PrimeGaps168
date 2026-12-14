import Target168PreHighWave
/-! Integration of a uniform second moment estimate with a single
frequency envelope, keeping every signed short and modulus coefficient. -/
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

def front (Z : Physical) (m : ℝ) := (Z.Q:ℝ)/H0 Z.x Z.q m

theorem band_bound :
    ∀ᶠ X : ℕ in atTop, ∀ {L m K : ℝ} {D : Finset Fourier} {t : Triple}
      {Z : Physical} {S : Finset ℕ} {R : ℕ → Finset ℕ} {ρ : Triple → ℂ}
      {φ : Fourier → 𝓢(ℝ,ℂ)} {κ : ℝ → ℝ} {a : ℕ} {I : Finset ℕ} {α w : ℕ → ℂ},
      Z.x = X → Removed ρ → P t ≤ X^3 → L ≤ (X:ℝ)^11 →
      (∀ h ∈ D, divides t h) → (∀ h ∈ D, ell t h ∈ ExtH.freqBox L) →
      Integrable κ → (∀ ξ, 0 ≤ κ ξ) → (∫ ξ, κ ξ) ≤ 1 →
      (∀ h ∈ D, ∀ ξ, ‖(𝓕 (φ h)) ξ‖ ≤ (X:ℝ)^(eps/4) * front Z m * κ ξ) →
      0 ≤ K → (∀ ξ, (X:ℝ)^(eps/2)*outer Z m t *
        Tsum t a S R I α (angled t Z w ξ) L ≤ K) →
      ‖ρ t * ∫ ξ, band D φ Z t S R a I α w ξ‖ ≤ K := by
  filter_upwards [group_products] with X hg
  intro L m K D t Z S R ρ φ κ a I α w hx hρ ht hL hd hm hκ hn h1 hφ hk hb
  subst X
  rw [← integral_const_mul]
  have hf : 0 ≤ front Z m := by unfold front H0; positivity
  refine le_trans (norm_integral_le_of_norm_le (g := fun ξ => κ ξ * K) (hκ.mul_const K) ?_) ?_
  · apply Eventually.of_forall
    intro ξ
    have hξ := hn ξ
    let F := freq t S R a I α (angled t Z w ξ)
    have he : ‖band D φ Z t S R a I α w ξ‖ ≤
        (Z.x:ℝ)^(eps/4) * front Z m * κ ξ *
        ((Z.x:ℝ)^(eps/4) * Tsum t a S R I α (angled t Z w ξ) L) := by
      refine (norm_sum_le _ _).trans ?_
      refine le_trans (b:=∑ h ∈ D, (Z.x:ℝ)^(eps/4)*front Z m*κ ξ*‖F (ell t h)‖) ?_ ?_
      · refine sum_le_sum fun h hh => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hφ h hh ξ) (norm_nonneg _)
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hg ht hL hd hm F) (by positivity)
    rw [norm_mul]
    refine (mul_le_mul (hρ.size t) he (norm_nonneg _) (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hb ξ) hξ)
    unfold outer front
    rw [show eps/2 = eps/4 + eps/4 by ring,Real.rpow_add (base_pos Z)]
    ring
  rw [integral_mul_const]
  exact mul_le_of_le_one_left hk h1

#print axioms band_bound

end PrimeGap37.PreDiv
end


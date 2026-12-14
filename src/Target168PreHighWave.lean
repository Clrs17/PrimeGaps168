import Target168PreHighAggregate
import Target168PreHighRemoved
import Target168SwitchFourier
/-! The same real Fourier variable is used in each modulus coefficient
for all product frequencies. Reuse the verified Schwartz inversion. -/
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

def angled (t : Triple) (Z : Physical) (w : ℕ → ℂ) (ξ : ℝ) (r v : ℕ) : ℂ :=
  phase ((((b t*v*r:ℕ):ℝ)/Z.Q) * ξ) * w (b t*v*r)

def freq (t : Triple) (S : Finset ℕ) (R : ℕ → Finset ℕ) (a : ℕ) (I : Finset ℕ)
    (α : ℕ → ℂ) (β : ℕ → ℕ → ℂ) (k : ℤ) : ℂ :=
  ∑ v ∈ S, ∑ r ∈ R v, β r v * line t a I α r v k

def band (D : Finset Fourier) (φ : Fourier → 𝓢(ℝ,ℂ)) (Z : Physical) (t : Triple)
    (S : Finset ℕ) (R : ℕ → Finset ℕ) (a : ℕ) (I : Finset ℕ)
    (α w : ℕ → ℂ) (ξ : ℝ) : ℂ :=
  ∑ h ∈ D, (𝓕 (φ h)) ξ * freq t S R a I α (angled t Z w ξ) (ell t h)

theorem band_invert (D : Finset Fourier) (φ : Fourier → 𝓢(ℝ,ℂ)) (Z : Physical)
    (t : Triple) (S : Finset ℕ) (R : ℕ → Finset ℕ) (a : ℕ) (I : Finset ℕ)
    (α w : ℕ → ℂ) :
    (∑ h ∈ D, ∑ v ∈ S, ∑ r ∈ R v,
      φ h (((b t*v*r:ℕ):ℝ)/Z.Q) * (w (b t*v*r) * line t a I α r v (ell t h))) =
      ∫ ξ, band D φ Z t S R a I α w ξ := by
  let g (h : Fourier) (v r : ℕ) (ξ : ℝ) :=
    tone (φ h) (((b t*v*r:ℕ):ℝ)/Z.Q) ξ * (w (b t*v*r)*line t a I α r v (ell t h))
  have hg (h : Fourier) (v r : ℕ) : Integrable (g h v r) :=
    (tone_integrable _ _).mul_const _
  calc
    _ = ∑ h ∈ D, ∑ v ∈ S, ∑ r ∈ R v, ∫ ξ, g h v r ξ := by
      simp only [g,integral_mul_const,tone_integral]
    _ = ∫ ξ, ∑ h ∈ D, ∑ v ∈ S, ∑ r ∈ R v, g h v r ξ := by
      have hi (h : Fourier) (v : ℕ) : Integrable (fun ξ => ∑ r ∈ R v, g h v r ξ) :=
        integrable_finsetSum _ fun r _ => hg h v r
      rw [integral_finsetSum D (fun h _ => integrable_finsetSum S (fun v _ => hi h v))]
      refine sum_congr rfl fun h _ => ?_
      rw [integral_finsetSum S (fun v _ => hi h v)]
      refine sum_congr rfl fun v _ => ?_
      rw [integral_finsetSum (R v) (fun r _ => hg h v r)]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with ξ
      refine sum_congr rfl fun h _ => ?_
      simp only [g,tone,freq,angled,mul_sum]
      refine sum_congr rfl fun v _ => sum_congr rfl fun r _ => ?_
      ring

#print axioms band_invert

end PrimeGap37.PreDiv
end


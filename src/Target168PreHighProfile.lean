import Target168PreHighFirst
import Target168PreHighDecay
/-! A common L¹ envelope from physical smooth extension seminorms.
The Fourier loss is uniform in all three initial coordinates. -/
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

def Profile (Z : Physical) (m : ℝ) (x y z : FreeAxis) : Prop :=
  ∃ φ, Interpolates Z x y z φ ∧
    ∀ h, loss3 (φ h) ≤ (Z.x:ℝ)^(eps/8) * front Z m

theorem smooth_envelope :
    ∀ᶠ X : ℕ in atTop, ∀ {Z : Physical} {x y z : FreeAxis} {m : ℝ},
    Z.x = X → Profile Z m x y z → SmoothBand Z m x y z := by
  let W := fun t : ℝ => (1 + |t|)^(-3:ℝ)
  have hi : Integrable W := by
    simpa only [W,Real.norm_eq_abs] using (integrable_one_add_norm (E:=ℝ) (μ:=volume)
      (r:=3) (by norm_num))
  have hn (t : ℝ) : 0 ≤ W t := by unfold W; positivity
  have he : 0 < eps/8 := div_pos eps_pos (by norm_num)
  filter_upwards [power_log he (∫ t, W t) (integral_nonneg hn) 0] with X hh
  intro Z x y z m hx hp
  subst X
  have hx := base_pos Z
  obtain ⟨φ,hφ,hg⟩ := hp
  simp only [pow_zero,Real.rpow_zero,mul_one] at hh
  refine ⟨φ,fun ξ => W ξ / (Z.x:ℝ)^(eps/8),hφ,hi.div_const _,fun ξ =>
    div_nonneg (hn ξ) (by positivity),?_,?_⟩
  · rw [integral_div]
    exact (div_le_one (by positivity)).mpr hh
  intro h ξ
  refine ((decay3 _ _).trans (mul_le_mul_of_nonneg_right (hg h) (hn ξ))).trans_eq ?_
  rw [show eps/4 = eps/8 + eps/8 by ring,Real.rpow_add hx]
  unfold W
  field_simp

#print axioms smooth_envelope

end PrimeGap37.PreDiv
end


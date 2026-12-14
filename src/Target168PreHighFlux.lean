import Target168PreHighForward
import Target168PreHighWave
/-! With Z.Q the actual least modulus of the cell, q/Z.Q lies
in [1,2]. Use only this part of the smooth extension. -/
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

def shapeAt (x y z : FreeAxis) (h : Fourier) (d : ℝ) : ℂ :=
  ((x.N*y.N*z.N:ℝ):ℂ)/(d:ℂ)^2 *
    (x.ft ((h.h₁:ℝ)*x.N/d) * y.ft ((h.h₂:ℝ)*y.N/d) * z.ft ((h.h₃:ℝ)*z.N/d))

def Interpolates (Z : Physical) (x y z : FreeAxis) (φ : Fourier → 𝓢(ℝ,ℂ)) :=
  ∀ (h : Fourier) (d : ℝ), 1 ≤ d → d ≤ 2 → φ h d = shapeAt x y z h (d*Z.Q)

theorem exact_scale (F : Linked Z.x H u s l m t S R) (hz : Minimum Z t S R)
    {φ : Fourier → 𝓢(ℝ,ℂ)} (hw : Interpolates Z x y z φ)
    (h : Fourier) {v r : ℕ} (hv : v ∈ S) (hr : r ∈ R v) :
    scalar x y z h (b t*v*r) = φ h (((b t*v*r:ℕ):ℝ)/Z.Q) := by
  have hq : (0:ℝ) < Z.Q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero Z.squarefree.ne_zero)
  have hu := minimum_range F hz hv hr
  rw [show (Z.x:ℝ)^Z.q = Z.Q from index_rpow Z (Nat.pos_of_ne_zero Z.squarefree.ne_zero)] at hu
  rw [hw _ _ ((one_le_div hq).mpr hu.1) ((div_le_iff₀ hq).mpr hu.2),
    div_mul_cancel₀ _ hq.ne']
  unfold scalar shapeAt ExtV.axisWeight
  push_cast
  rfl

namespace Family
variable (G : Family X H u s l m Q) {w : ℕ × ℕ} {p₀ : Q × Fourier}
theorem band_exact {ρ : Triple → ℂ} (hρ : Removed ρ) {a : ℕ} (ha : ∀ q ∈ Q, a.Coprime q.val)
    (hp₀ : p₀ ∈ G.slice x y z t w) (ms : Finset ℕ+) (α : ℕ+ → ℂ)
    (hx : Z.x = X) (hz : Minimum Z t (G.ss (G.slice x y z t w)) (G.rr (G.slice x y z t w)))
    {φ : Fourier → 𝓢(ℝ,ℂ)} (hw : Interpolates Z x y z φ) :
    G.piece a ms α x y z t w = ρ t *
      ∫ ξ, PreDiv.band (window X p₀.1.val x y z t) φ Z t
        (G.ss (G.slice x y z t w)) (G.rr (G.slice x y z t w))
        a (labels ms) (coeff α) (original X a ms α x y z) ξ := by
  subst X
  rw [G.forward hρ ha hp₀,← band_invert]
  congr 1
  refine sum_congr rfl fun h _ => sum_congr rfl fun v hv => sum_congr rfl fun r hr => ?_
  rw [exact_scale (G.linked ⟨_,hp₀⟩) hz hw _ hv hr]

#print axioms exact_scale
#print axioms band_exact
end Family

end PrimeGap37.PreDiv
end


import Target168PreHighWave
/-! The fixed compact cutoff in 182 (square) and SY 10:1020.
The common period occurs inside the transform as c / period,
and outside the transform with exponent −1. -/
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


open scoped ContDiff
def weights (φ : 𝓢(ℝ,ℂ)) (Y : ℝ) (k : ℤ) := (φ ((k:ℝ)/Y)).re

structure Cutoff (C : ℝ) (φ : 𝓢(ℝ,ℂ)) : Prop where
  compact : HasCompactSupport φ
  real : ∀ x, ((φ x).re:ℂ) = φ x
  positive : ∀ x, 0 ≤ (φ x).re
  one : ∀ x : ℝ, |x| ≤ C → (φ x).re = 1
  zero : ∀ x : ℝ, 2*C ≤ |x| → (φ x).re = 0

theorem cutoff_exists {C : ℝ} (hc : 0 < C) : ∃ φ, Cutoff C φ := by
  let f : ContDiffBump (0:ℝ) := ⟨C,2*C,hc,by linarith⟩
  let g : ℝ → ℂ := fun t => (f t:ℂ)
  have hg : HasCompactSupport g := f.hasCompactSupport.comp_left Complex.ofReal_zero
  have hh : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp f.contDiff
  refine ⟨hg.toSchwartzMap hh,hg,fun _ => rfl,fun _ => f.nonneg,?_,?_⟩
  · intro x hx
    exact f.one_of_mem_closedBall (by
      simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hx)
  intro x hx
  exact f.zero_of_le_dist (by simpa only [dist_zero_right,Real.norm_eq_abs] using hx)

theorem cutoff_box {C Y : ℝ} {φ : 𝓢(ℝ,ℂ)} (hφ : Cutoff C φ) (hy : 0 < Y) :
    (Function.support (weights φ Y)).Finite ∧ (∀ k, 0 ≤ weights φ Y k) ∧
    ∀ k ∈ ExtH.freqBox (C*Y), 1 ≤ weights φ Y k := by
  refine ⟨?_,fun _ => hφ.positive _,?_⟩
  · apply (insert 0 (ExtH.freqBox (2*C*Y))).finite_toSet.subset
    intro k hk
    by_cases h : k = 0
    · exact mem_insert.mpr (.inl h)
    apply mem_insert.mpr
    right
    refine ExtH.mem_freqBox.mpr ⟨h,?_⟩
    rw [Int.cast_abs]
    by_contra! he
    exact hk (hφ.zero _ (by rw [abs_div,abs_of_pos hy]; exact (le_div_iff₀ hy).mpr he.le))
  intro k hk
  have h := (ExtH.mem_freqBox.mp hk).2
  rw [Int.cast_abs] at h
  exact (hφ.one _ (by rw [abs_div,abs_of_pos hy];exact (div_le_iff₀ hy).mpr h)).ge

#print axioms cutoff_exists
#print axioms cutoff_box

end PrimeGap37.PreDiv
end


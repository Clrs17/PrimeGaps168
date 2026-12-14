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


def loss3 (φ : 𝓢(ℝ,ℂ)) :=
  8*(SchwartzMap.seminorm ℝ 0 0 (𝓕 φ) + SchwartzMap.seminorm ℝ 3 0 (𝓕 φ))

theorem decay3 (φ : 𝓢(ℝ,ℂ)) (x : ℝ) :
    ‖(𝓕 φ) x‖ ≤ loss3 φ * (1 + |x|)^(-3:ℝ) := by
  have h₀ : ‖(𝓕 φ) x‖ ≤ SchwartzMap.seminorm ℝ 0 0 (𝓕 φ) := by
    have ht := (𝓕 φ).le_seminorm' ℝ 0 0 x
    rw [pow_zero,one_mul,iteratedDeriv_zero] at ht
    exact ht
  have h₃ : |x|^3 * ‖(𝓕 φ) x‖ ≤ SchwartzMap.seminorm ℝ 3 0 (𝓕 φ) := by
    simpa only [iteratedDeriv_zero,Real.norm_eq_abs] using (𝓕 φ).le_seminorm' ℝ 3 0 x
  have hp : (1+|x|)^3 ≤ 8*(1+|x|^3) := by
    rcases le_total |x| 1 with h|h
    · have h1 : 1+|x| ≤ 2 := by linarith
      nlinarith [pow_le_pow_left₀ (by positivity) h1 3,pow_nonneg (abs_nonneg x) 3]
    have h1 : 1+|x| ≤ 2*|x| := by linarith
    linarith [pow_le_pow_left₀ (by positivity) h1 3]
  rw [Real.rpow_neg (by positivity),Real.rpow_ofNat,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (add_le_add h₀ h₃) (by norm_num : (0:ℝ) ≤ 8)))

def stretchedFT (φ : 𝓢(ℝ,ℂ)) (Y ξ : ℝ) := (Y:ℂ) * (𝓕 φ) (ξ*Y)

theorem scaled_decay (φ : 𝓢(ℝ,ℂ)) {Y D B : ℝ} (hY : 0 < Y) (hD : 0 ≤ D)
    (hB : loss3 φ ≤ B) (c : ℤ) :
    ‖stretchedFT φ Y ((c:ℝ)/D)‖ / D ≤ B*poissonWeight (c.natAbs:ℝ) (D/Y) := by
  by_cases hd : D = 0
  · simp [hd,poissonWeight]
  have hd' := hD.lt_of_ne (Ne.symm hd)
  rw [stretchedFT,norm_mul,Complex.norm_real,Real.norm_of_nonneg hY.le]
  have h := (decay3 φ ((c:ℝ)/D*Y)).trans
    (mul_le_mul_of_nonneg_right hB (by positivity))
  rw [abs_mul,abs_div,abs_of_pos hd',abs_of_pos hY] at h
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hY.le) hD).trans_eq ?_
  rw [poissonWeight,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,
    show |(c:ℝ)|/(D/Y) = |(c:ℝ)|/D*Y by field_simp]
  field_simp

#print axioms decay3
#print axioms scaled_decay

end PrimeGap37.PreDiv
end

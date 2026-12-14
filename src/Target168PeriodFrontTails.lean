import Mathlib

/-! target168_periodfront_bilinear.md §§4, 10. Uniform Poisson cutoff
with an explicit Schwartz seminorm and absolutely summable tails. -/
noncomputable section
open scoped SchwartzMap FourierTransform
namespace PrimeGap37.PeriodFront.Window

def tailCap (F : 𝓢(ℝ,ℂ)) (J : ℕ) (Λ R : ℝ) :=
  SchwartzMap.seminorm ℝ (J+2) 0 (𝓕 F) * Λ^2/R^J

def truncError (F : 𝓢(ℝ,ℂ)) (Λ R : ℝ) (k : ℤ) :=
  if R*Λ < |(k:ℝ)| then ‖(𝓕 F) ((k:ℝ)/Λ)‖ else 0

theorem cap_nn (F : 𝓢(ℝ,ℂ)) (J : ℕ) (Λ : ℝ) {R : ℝ} (hr : 0<R) :
    0 ≤ tailCap F J Λ R :=
  div_nonneg (mul_nonneg (apply_nonneg _ _) (sq_nonneg _)) (by positivity)

theorem truncError_mono (F : 𝓢(ℝ,ℂ)) (J : ℕ) {Λ R : ℝ} (hl : 0<Λ) (hr : 0<R)
    (k : ℤ) :
    truncError F Λ R k ≤ tailCap F J Λ R * (1/(k:ℝ)^2) := by
  unfold truncError
  split
  next hk =>
    have hy : R ≤ |(k:ℝ)/Λ| := by
      rw [abs_div,abs_of_pos hl]
      exact (le_div_iff₀ hl).mpr hk.le
    have hz : (k:ℝ)≠0 := abs_pos.mp ((mul_pos hr hl).trans hk)
    have h0 : R^J * |(k:ℝ)/Λ|^2 * ‖(𝓕 F) ((k:ℝ)/Λ)‖ ≤
        SchwartzMap.seminorm ℝ (J+2) 0 (𝓕 F) := by
      refine le_trans ?_ (show |(k:ℝ)/Λ|^(J+2) * ‖(𝓕 F) ((k:ℝ)/Λ)‖ ≤ _ by
        simpa only [iteratedDeriv_zero] using (𝓕 F).le_seminorm' ℝ (J+2) 0 ((k:ℝ)/Λ))
      rw [pow_add]
      gcongr
    rw [sq_abs,div_pow] at h0
    unfold tailCap
    have hk2 : 0<(k:ℝ)^2 := sq_pos_of_ne_zero hz
    field_simp at h0 ⊢
    apply (le_div_iff₀ hk2).mpr
    linarith only [h0]
  next =>
    exact mul_nonneg (cap_nn F J Λ hr) (by positivity)

theorem tail_price (F : 𝓢(ℝ,ℂ)) (J : ℕ) {Λ R : ℝ} (hl : 0<Λ) (hr : 0<R) :
    Summable (truncError F Λ R) ∧
    ∑' k : ℤ, truncError F Λ R k ≤
      tailCap F J Λ R * ∑' k : ℤ, 1/(k:ℝ)^2 := by
  have hs := Real.summable_one_div_int_pow.mpr (by decide : 1<(2:ℕ))
  have hz (k : ℤ) : 0 ≤ truncError F Λ R k := by
    unfold truncError
    split <;> positivity
  have hu := hs.mul_left (tailCap F J Λ R)
  have ht := Summable.of_nonneg_of_le hz (truncError_mono F J hl hr) hu
  exact ⟨ht,(ht.tsum_le_tsum (truncError_mono F J hl hr) hu).trans_eq
    (hs.tsum_mul_left _)⟩

theorem tail_of_level (F : 𝓢(ℝ,ℂ)) (J : ℕ) {q : ℕ} [NeZero q] {N R : ℝ}
    (hn : 0<N) (hr : 0<R) :
    (∑' k : ℤ, if R*(q/N) < |(k:ℝ)| then ‖(𝓕 F) ((k:ℝ)*N/q)‖ else 0) ≤
      tailCap F J (q/N) R * ∑' k : ℤ, 1/(k:ℝ)^2 := by
  have hq : (0:ℝ)<q := Nat.cast_pos.mpr (NeZero.pos q)
  simpa only [truncError,div_div_eq_mul_div] using
    (tail_price F J (div_pos hq hn) hr).2

#print axioms cap_nn
#print axioms truncError_mono
#print axioms tail_price
#print axioms tail_of_level
end PrimeGap37.PeriodFront.Window



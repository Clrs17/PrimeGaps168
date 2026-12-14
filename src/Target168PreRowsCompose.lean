import Target168PreRowsJet
/-! Third-order chain rule at the signed argument λ/d. All powers of the
frequency appear as |λ/d|^j in the j-th Fourier derivative seminorm. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical SchwartzMap ContDiff FourierTransform
namespace PrimeGap37.PreProfile
open PreDiv PrePoisson ExtT ExtV ExtVRows PreTV
set_option maxHeartbeats 3000000


variable {D B d : ℝ} {f : ℝ → ℝ} {g : 𝓢(ℝ,ℂ)}

theorem one_term (hD : 1 ≤ D)
    (hh : ∀ j : ℕ, j ≤ 3 → SchwartzMap.seminorm ℝ j j g ≤ B)
    (k : ℕ) (hk : k ≤ 3) {w : ℝ} (hw : ‖w‖ ≤ (D * |f d|)^k) :
    ‖w • iteratedDeriv k g (f d)‖ ≤ D^3 * B := by
  have h := (g.le_seminorm' ℝ k k (f d)).trans (hh k hk)
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul (pow_le_pow_right₀ hD hk) h
    (mul_nonneg (by positivity) (norm_nonneg _)) (by positivity)

theorem chain_bound (hD : 1 ≤ D) (hB : 0 ≤ B)
    (hh : ∀ j : ℕ, j ≤ 3 → SchwartzMap.seminorm ℝ j j g ≤ B)
    (hf : ContDiff ℝ ∞ f)
    (h : ∀ j : ℕ, j ≤ 3 → ‖iteratedDeriv j f d‖ ≤ D * |f d|) :
    Jet (g ∘ f) d (5*D^3*B) := by
  have h1 := h 1 (by norm_num)
  rw [iteratedDeriv_one] at h1
  have h2 := h 2 (by norm_num)
  have h3 := h 3 le_rfl
  have hs : ContDiffAt ℝ 3 f d := hf.contDiffAt.of_le (by simp)
  have hg : ContDiffAt ℝ 3 g (f d) := (g.smooth ⊤).contDiffAt.of_le (by simp)
  have hb (j : ℕ) (hj : j ≤ 3) (w : ℝ) (hw : ‖w‖ ≤ (D*|f d|)^j) :=
    one_term (f:=f) (d:=d) hD hh j hj hw
  have ho : 0 ≤ D^3*B := by positivity
  refine ⟨(g.smooth ⊤).comp hf,by positivity,?_⟩
  intro j hj
  interval_cases j
  · have h₀ := (g.le_seminorm' ℝ 0 0 (f d)).trans (hh 0 (by norm_num))
    rw [pow_zero,one_mul,iteratedDeriv_zero] at h₀
    rw [iteratedDeriv_zero,Function.comp_apply]
    have hu := mul_le_mul_of_nonneg_right (one_le_pow₀ hD (n:=3)) hB
    linarith
  · rw [iteratedDeriv_one,deriv.scomp d (hg.differentiableAt (by norm_num))
      (hs.differentiableAt (by norm_num))]
    have he := hb 1 (by norm_num) (deriv f d) (by rw [pow_one]; exact h1)
    rw [iteratedDeriv_one] at he
    linarith
  · rw [iteratedDeriv_scomp_two (hg.of_le (by norm_num)) (hs.of_le (by norm_num))]
    apply (norm_add_le _ _).trans
    have ha := hb 2 (by norm_num) (deriv f d ^ 2) (by rw [norm_pow];gcongr)
    have he := hb 1 (by norm_num) (iteratedDeriv 2 f d) (by rw [pow_one];exact h2)
    rw [iteratedDeriv_one] at he
    linarith
  · rw [iteratedDeriv_scomp_three hg hs]
    apply (norm_add_le _ _).trans
    refine le_trans (add_le_add (norm_add_le _ _) (le_refl _)) ?_
    have ha := hb 3 le_rfl (deriv f d ^ 3) (by rw [norm_pow];gcongr)
    have hb' := hb 2 (by norm_num) (iteratedDeriv 2 f d * deriv f d) (by
      rw [norm_mul,sq];exact mul_le_mul h2 h1 (norm_nonneg _) (by positivity))
    rw [mul_smul] at hb'
    have hm := (norm_nsmul_le (n:=3)).trans
      (mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg _))
    norm_num only [Nat.cast_ofNat] at hm
    have he := hb 1 (by norm_num) (iteratedDeriv 3 f d) (by rw [pow_one];exact h3)
    rw [iteratedDeriv_one] at he
    linarith

end PrimeGap37.PreProfile
end

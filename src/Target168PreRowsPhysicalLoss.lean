import Target168PreRowsCutoff
/-! The loss3 seminorm of HighDecay from compact physical derivative bounds
through order 3. This is the same integration by parts as rough_initial §3,
to order three to match the chosen common integrable envelope. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical SchwartzMap ContDiff FourierTransform
namespace PrimeGap37.PreProfile
open PreDiv PrePoisson ExtT ExtV ExtVRows PreTV
set_option maxHeartbeats 3000000


def normFee : ℝ := 32*(1+((2*Real.pi)^3)⁻¹)
theorem normFee_pos : 0 < normFee := by unfold normFee; positivity

theorem phys_integral (f : 𝓢(ℝ,ℂ)) (h : Function.support f ⊆ annulus)
    {j : ℕ} {K : ℝ} (hb : ∀ d ∈ annulus, ‖iteratedDeriv j f d‖ ≤ K) :
    Integrable (iteratedDeriv j f) ∧ ∫ t, ‖iteratedDeriv j f t‖ ≤ 2*K := by
  have hs (d : ℝ) (hd : d ∉ annulus) : iteratedDeriv j f d = 0 := by
    have hz : (⇑f) =ᶠ[nhds d] (fun _ => (0:ℂ)) := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hd] with t ht
      exact Classical.byContradiction fun hn => ht (h hn)
    rw [hz.iteratedDeriv_eq]
    simp
  have hi : Integrable (annulus.indicator (fun _ => K)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have he (d : ℝ) : ‖iteratedDeriv j f d‖ ≤ annulus.indicator (fun _ => K) d := by
    by_cases hd : d ∈ annulus
    · rw [Set.indicator_of_mem hd]
      exact hb d hd
    rw [Set.indicator_of_notMem hd,hs d hd,norm_zero]
  have hd : Continuous (iteratedDeriv j f) :=
    (f.smooth ⊤).continuous_iteratedDeriv j (by simp)
  have hint : Integrable (iteratedDeriv j f) := hi.mono' hd.aestronglyMeasurable (Eventually.of_forall he)
  refine ⟨hint,(integral_mono hint.norm hi he).trans_eq ?_⟩
  rw [annulus,integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc_of_le (by norm_num),
    smul_eq_mul]
  ring

theorem physical_loss (f : 𝓢(ℝ,ℂ)) (h : Function.support f ⊆ annulus)
    {K : ℝ} (hk : 0 ≤ K) (hb : ∀ d ∈ annulus, ∀ j : ℕ, j ≤ 3 → ‖iteratedDeriv j f d‖ ≤ K) :
    loss3 f ≤ normFee*K := by
  have hi (j : ℕ) (hj : j ≤ 3) := phys_integral f h (j:=j) (fun d hd => hb d hd j hj)
  have h₀ := (hi 0 (by norm_num)).2
  rw [iteratedDeriv_zero] at h₀
  have h₃ := (hi 3 le_rfl).2
  let M := 2*K+((2*Real.pi)^3)⁻¹*(2*K)
  have hp : 0 ≤ M := by unfold M; positivity
  have he (t : ℝ) : (1+|t|^3)*‖(𝓕 f) t‖ ≤ M := by
    have ht := Real.one_add_pow_mul_norm_fourier_le (n:=3) (f.smooth 3)
      (fun j hj => (hi j hj).1) t
    rw [SchwartzMap.fourier_coe]
    exact ht.trans (add_le_add h₀ (mul_le_mul_of_nonneg_left h₃ (by positivity)))
  have h1 : SchwartzMap.seminorm ℝ 0 0 (𝓕 f) ≤ M := by
    apply SchwartzMap.seminorm_le_bound' ℝ 0 0 _ hp
    intro t
    rw [iteratedDeriv_zero,pow_zero]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)).trans (he t)
  have h2 : SchwartzMap.seminorm ℝ 3 0 (𝓕 f) ≤ M := by
    apply SchwartzMap.seminorm_le_bound' ℝ 3 0 _ hp
    intro t
    rw [iteratedDeriv_zero]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)).trans (he t)
  exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num : (0:ℝ) ≤ 8)).trans_eq
    (by unfold normFee M;ring)

end PrimeGap37.PreProfile
end

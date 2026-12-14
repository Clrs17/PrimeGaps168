import Target168PreRowsCutoff
/-! Fixed third order product costs, independent of labels and frequencies.
Use the binomial derivative formula at each physical point. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical SchwartzMap ContDiff FourierTransform
namespace PrimeGap37.PreProfile
open PreDiv PrePoisson ExtT ExtV ExtVRows PreTV
set_option maxHeartbeats 3000000


def cap {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : 𝓢(ℝ,F)) :=
  ∑ j ∈ range 4, SchwartzMap.seminorm ℝ 0 j f

theorem cap_nn {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : 𝓢(ℝ,F)) :
    0 ≤ cap f := sum_nonneg fun _ _ => apply_nonneg _ _

theorem cap_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : 𝓢(ℝ,F))
    (d : ℝ) (j : ℕ) (hj : j ≤ 3) : ‖iteratedDeriv j f d‖ ≤ cap f := by
  have h := f.le_seminorm' ℝ 0 j d
  rw [pow_zero,one_mul] at h
  exact h.trans (single_le_sum (f:=fun k => SchwartzMap.seminorm ℝ 0 k f)
    (fun _ _ => apply_nonneg _ _) (mem_range.mpr (by omega : j < 4)))

structure Jet (f : ℝ → ℂ) (d K : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  nn : 0 ≤ K
  bound : ∀ j : ℕ, j ≤ 3 → ‖iteratedDeriv j f d‖ ≤ K

theorem Jet.scale {g : ℝ → ℂ} {d L : ℝ} (h : Jet g d L) (z : ℂ) :
    Jet (fun t => z*g t) d (‖z‖*L) := by
  refine ⟨contDiff_const.mul h.smooth,mul_nonneg (norm_nonneg _) h.nn,?_⟩
  intro j hj
  rw [iteratedDeriv_const_mul_field,norm_mul]
  exact mul_le_mul_of_nonneg_left (h.bound j hj) (norm_nonneg _)

theorem Jet.mul {f g : ℝ → ℂ} {d K L : ℝ} (hf : Jet f d K) (hg : Jet g d L) :
    Jet (f*g) d (8*K*L) := by
  refine ⟨hf.smooth.mul hg.smooth,
    mul_nonneg (mul_nonneg (by norm_num) hf.nn) hg.nn,?_⟩
  intro j hj
  have h₁ : ContDiffAt ℝ j f d := hf.smooth.contDiffAt.of_le (by simp)
  have h₂ : ContDiffAt ℝ j g d := hg.smooth.contDiffAt.of_le (by simp)
  rw [iteratedDeriv_mul h₁ h₂]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (j+1), (j.choose i:ℝ)*K*L := by
      refine sum_le_sum fun i hi => ?_
      have h := mem_range.mp hi
      rw [norm_mul,norm_mul,Complex.norm_natCast]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hf.bound i (by omega)) (Nat.cast_nonneg _))
        (hg.bound _ (by omega)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hf.nn)
    _ ≤ 8*K*L := by
      rw [← sum_mul,← sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
      apply mul_le_mul_of_nonneg_right _ hg.nn
      apply mul_le_mul_of_nonneg_right _ hf.nn
      exact_mod_cast (pow_le_pow_right₀ (by norm_num : (1:ℕ) ≤ 2) hj)

end PrimeGap37.PreProfile
end

import Target168PreHighProfile
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
/-! target168_rough_initial §3. Construct a single annular cutoff on [1,2].
The reciprocal has a smooth extension off the support of the multiplier.
This extension changes no row or Fourier coefficient. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical SchwartzMap ContDiff FourierTransform
namespace PrimeGap37.PreProfile
open PreDiv PrePoisson ExtT ExtV ExtVRows PreTV
set_option maxHeartbeats 3000000


def annulus := Set.Icc (1/2:ℝ) (5/2)

structure Cutoff where
  R : 𝓢(ℝ,ℝ)
  A : 𝓢(ℝ,ℂ)
  inv : ∀ d ∈ annulus, R d = d⁻¹
  val : ∀ d : ℝ, 1 ≤ d → d ≤ 2 → A d = ((d:ℂ)^2)⁻¹
  supp : Function.support A ⊆ annulus

theorem cutoff_exists : Nonempty Cutoff := by
  let b : ContDiffBump (3/2:ℝ) := ⟨1,5/4,by norm_num,by norm_num⟩
  let f : ℝ → ℝ := fun d => b d * d⁻¹
  have hc : HasCompactSupport f := b.hasCompactSupport.mul_right
  have hs : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro d
    by_cases h : d = 0
    · subst d
      have he : f =ᶠ[nhds 0] (fun _ => 0) := by
        filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ)<1/4)] with x hx
        have ho : b x = 0 := by
          by_contra hn
          have hm : x ∈ Function.support b := hn
          rw [b.support_eq,Real.ball_eq_Ioo] at hm
          change 3/2-(5/4:ℝ) < x ∧ x < 3/2+5/4 at hm
          linarith [hm.1]
        exact mul_eq_zero_of_left ho _
      exact contDiffAt_const.congr_of_eventuallyEq he
    exact b.contDiff.contDiffAt.mul (contDiffAt_id.inv h)
  let R := hc.toSchwartzMap hs
  have hi (d : ℝ) (hd : d ∈ annulus) : R d = d⁻¹ := by
    have hb : b d = 1 := by
      apply b.one_of_mem_closedBall
      rw [Real.closedBall_eq_Icc]
      change 3/2-(1:ℝ) ≤ d ∧ d ≤ 3/2+1
      constructor <;> linarith [hd.1,hd.2]
    exact show b d * d⁻¹ = d⁻¹ by rw [hb,one_mul]
  let a : ContDiffBump (3/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let g : ℝ → ℂ := fun d => (a d:ℂ)*(R d:ℂ)^2
  have hgc : HasCompactSupport g :=
    (a.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have hgs : ContDiff ℝ ∞ g :=
    (Complex.ofRealCLM.contDiff.comp a.contDiff).mul
      ((Complex.ofRealCLM.contDiff.comp (R.smooth ⊤)).pow 2)
  refine ⟨R,hgc.toSchwartzMap hgs,hi,?_,?_⟩
  · intro d h h'
    have ha : a d = 1 := by
      apply a.one_of_mem_closedBall
      rw [Real.closedBall_eq_Icc]
      change 3/2-(1/2:ℝ) ≤ d ∧ d ≤ 3/2+1/2
      constructor <;> linarith
    have hd : d ∈ annulus := ⟨by linarith,by linarith⟩
    change (a d:ℂ)*(R d:ℂ)^2 = _
    rw [ha,hi d hd,Complex.ofReal_one,one_mul,Complex.ofReal_inv,inv_pow]
  · intro d hd
    have hh : d ∈ Function.support a := by
      change (a d:ℂ)*(R d:ℂ)^2 ≠ 0 at hd
      exact fun h => hd (by rw [h,Complex.ofReal_zero,zero_mul])
    rw [a.support_eq,Real.ball_eq_Ioo] at hh
    change 3/2-(1:ℝ) < d ∧ d < 3/2+1 at hh
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩

end PrimeGap37.PreProfile
end

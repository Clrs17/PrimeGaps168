import Target168PreHighBudget
import Target168PreHighLabels
/-! Substitute the actual clipped short labels for both moving rows.
The only analytic parameters here are the fixed FKM constant and the
two uniform x^o(1) losses of the cited physical estimates. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open PreMoving PreRegular PreShared PrePoisson
variable {X : ℕ} {m L B P₁ Q₁ : ℝ} {ms : Finset ℕ+} {α : ℕ+ → ℂ}

open ExtT ExtV RoughContinuous
def litLoss (X : ℕ) := (X:ℝ)^(eps/100)

theorem move_ready (e r : ℕ) (hb : 0 ≤ B) (hw : PreFlat.WeilTwo)
    (hf : PreFlat.FKM B) :
    ∀ᶠ X : ℕ in atTop, ∀ {H u s l m : ℝ} {ms : Finset ℕ+} {α : ℕ+ → ℂ},
      MicroGap H l → Shape H u s → 0 ≤ m → m ≤ u+micro →
      (∀ n ∈ ms, (n.val:ℝ) ≤ 2*(X:ℝ)^m ∧ n.val ≤ X^2) →
      (∀ n ∈ ms, ‖α n‖ ≤ (Real.log X)^r * ExtH.tau n ^ e) →
      SYPrimitive X 2 2 ((X:ℝ)^m) (litLoss X) ms.card →
      (∀ a : ℕ, 0 < a → a ≤ X → SY828 (labels ms) ((X:ℝ)^m) a (litLoss X)) →
      Literature X m (coeff α) (labelAt ms) (litLoss X) B (litLoss X) (litLoss X) ∧
      Common X H u s l m (litLoss X) B (litLoss X) (litLoss X) eps ∧
      (∀ n ∈ labels ms, ‖coeff α n‖ ≤ (X:ℝ)^eps) ∧ l+0.000004 ≤ 1 := by
  have hep := eps_pos
  filter_upwards [coefficient_cap e r (show 0 < eps/100 by positivity),
    uniform_tail hb hep,eventually_gt_atTop 1] with X hL hc hx
  intro H u s l m ms α hg hs hm hu hI hα hp hq
  have hl : 0 ≤ litLoss X := by unfold litLoss; positivity
  have he : ∀ n ∈ ms, ‖α n‖ ≤ litLoss X := hL ms α _ le_rfl (fun n hn => (hI n hn).2) hα
  have hm1 : m ≤ 1 := by unfold micro at hu; linarith only [hu,hs.short]
  have hh : l+0.000004 ≤ 1 := by linarith only [hg.nonneg,hs.height]
  refine ⟨original_literature hI he hb hl hl hw hf hp hq,
    ⟨hg,hm,hu,hm1,hs,hep,eps_small,hc,le_rfl,le_rfl,le_rfl⟩,?_,hh⟩
  exact short_coeff fun n hn => (he n hn).trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hx.le : (1:ℝ) ≤ X) (by linarith : eps/100 ≤ eps))

#print axioms move_ready

end PrimeGap37.PreDiv
end


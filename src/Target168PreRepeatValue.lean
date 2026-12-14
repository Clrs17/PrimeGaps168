import Target168PreFreeCoeff
/-! Actual P/Q repeated correction. Keep both signed P columns until
the convolution identity supplies the uniform head bound. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 1600000

open PreUX (conv repeated singleSum pPhi head p_single q_single)
theorem actual_single (T : GateAuditCenter.Test) {x u v : ℕ} (hl : ExtY.Legal T u v) (hx : 1 < x) :
    ∃ F : ℕ → ℝ, (∀ y, |F y| ≤ 1) ∧
      ∀ m, singleSum T x m = conv (head T x) F m := by
  have h (S : GateAuditCenter.Test) (hs : ExtP.SupportedTest S)
      (he : head S = PreUX.pHead S) : ∀ m, singleSum S x m = conv (head S x) (pPhi x) m := by
    intro m
    rw [p_single S hs hx,PreUX.pMain,← PreUX.conv_add,he]
    rfl
  have hp : ∀ y, |pPhi x y| ≤ 1 := by intro y; unfold pPhi; split <;> norm_num
  cases T with
  | inner j k => exact ⟨_,hp,h (.inner j k) ⟨hl.2.2.1,hl.2.2.2.1⟩ rfl⟩
  | last j => exact ⟨_,hp,h (.last j) hl.2.2.2 rfl⟩
  | single k =>
    cases k with
    | zero => exact ⟨_,hp,h _ (by trivial) rfl⟩
    | succ k =>
      exact ⟨ExtQ.phi (k+1) x,fun y => by unfold ExtQ.phi; split <;> norm_num,
        fun m => q_single k hx⟩

theorem repeated_bound (T : GateAuditCenter.Test) {x u v : ℕ} (hl : ExtY.Legal T u v) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ d, |head T x d| ≤ C) (hx : 1 < x) (n : ℕ) :
    |repeated T x n| ≤ tau n*C := by
  obtain ⟨F,hF,he⟩ := actual_single T hl hx
  rw [repeated,he]
  split
  · rw [abs_zero]; unfold tau; positivity
  exact PreUX.bound_by_card _ _ fun d _ => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hF _)).trans (h d)

#print axioms actual_single
#print axioms repeated_bound

end PrimeGap37.PreX
end

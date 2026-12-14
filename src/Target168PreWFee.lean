import Target168PreWOmega
import Target168PreWMask
/-! 80:1670, insert the concrete product in PinchingMultiplier
at every polynomial-size squarefree e. -/
open Finset
noncomputable section
namespace PrimeGap37.PreW

theorem pinching_cost {R ε : ℝ} (hr : 0 < R) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 1 ≤ x → ∀ e : ℕ, Squarefree e →
      (e:ℝ) ≤ x^R → ExtSixthMean.PinchingMultiplier e x ε C (multiplier e) := by
  obtain ⟨C,hc,h⟩ := omega_cost (by norm_num : 1 ≤ (9:ℝ)^6) hr he
  refine ⟨C,hc,?_⟩
  intro x hx e hs hp
  have h1 : 1 ≤ e := Nat.pos_of_ne_zero hs.ne_zero
  refine ⟨prod_nonneg (fun p _ => by unfold cost; positivity),by exact_mod_cast h1,
    zero_lt_one.trans_le hx,hc.le,?_⟩
  exact (multiplier_bound hs).trans
    ((mul_le_mul_of_nonneg_right (h x hx e hs hp) (by positivity)).trans_eq (by ring))

#print axioms pinching_cost
end PrimeGap37.PreW
end

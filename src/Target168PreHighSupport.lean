import Target168PreFull
import Target168PreHighTotal
/-! Actual signed frequency support from the three independent axes.
The exponent 9 is only used for a uniform subpower divisor bound. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open PrePoisson ExtH
def supportedAt (X : ℕ) (q : ℕ+) (x y z : FreeAxis) (h : Fourier) : Prop :=
  h.h₁ ∈ freqBox (x.len q (trunc X)) ∧ h.h₂ ∈ freqBox (y.len q (trunc X)) ∧
  h.h₃ ∈ freqBox (z.len q (trunc X))

theorem axis_size {X : ℕ} {q : ℕ+} {x : FreeAxis} {h : ℤ}
    (hx : 1 < X) (hq : q.val ≤ X^2) (hn : 1 ≤ x.N)
    (hh : h ∈ freqBox (x.len q (trunc X))) : part q.val h.natAbs ≤ X^3 := by
  obtain ⟨h0,hu⟩ := mem_freqBox.mp hh
  refine (Nat.le_of_dvd (Int.natAbs_pos.mpr h0) (part_dvd _ _)).trans ?_
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx.le
  have ht : trunc X ≤ X := (Real.rpow_le_rpow_of_exponent_le hx'
    (by norm_num : ((1/100000000:ℝ)/2) ≤ 1)).trans_eq (Real.rpow_one _)
  have hq' : scale q ≤ (X:ℝ)^2 := (in_band q).1.trans (by exact_mod_cast hq)
  have ht0 : 0 ≤ trunc X := by unfold trunc; positivity
  have bound := hu.trans ((div_le_self (mul_nonneg ht0
    (show 0 ≤ scale q by unfold scale; positivity)) hn).trans
    (mul_le_mul ht hq' (by unfold scale; positivity) (by positivity)))
  rw [show (X:ℝ)*X^2 = (X:ℝ)^3 by ring] at bound
  have h' : (h.natAbs:ℝ) ≤ (X:ℝ)^3 := by simpa using bound
  exact_mod_cast h'

theorem supported_sum {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (x y z : FreeAxis) (T : Finset Triple),
    1 ≤ x.N → 1 ≤ y.N → 1 ≤ z.N →
    (∀ t ∈ T, ∃ (M : ExtT.Physical) (h : Fourier) (q : ℕ+),
      M.Q = q.val ∧ q.val ≤ X^2 ∧ supportedAt X q x y z h ∧ triple M h = t) →
    ∑ t ∈ T, fee t ≤ (X:ℝ)^ε := by
  filter_upwards [fee_uniform 9 he,eventually_gt_atTop 1] with X hX hx
  intro x y z T hx' hy hz ht
  apply hX
  intro t h
  obtain ⟨M,f,q,hq,hq',⟨h1,h2,h3⟩,rfl⟩ := ht t h
  change part M.Q f.h₁.natAbs * part M.Q f.h₂.natAbs * part M.Q f.h₃.natAbs ≤ _
  rw [hq,show X^9 = X^3*X^3*X^3 by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul (axis_size hx hq' hx' h1)
    (axis_size hx hq' hy h2)) (axis_size hx hq' hz h3)

#print axioms axis_size
#print axioms supported_sum

end PrimeGap37.PreDiv
end


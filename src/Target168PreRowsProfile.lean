import Target168PreRowsProfileCost
/-! Supply the upstream HighProfile hypothesis directly from the physical
three lengths and the finite list of weighted Fourier derivatives. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical SchwartzMap ContDiff FourierTransform
namespace PrimeGap37.PreProfile
open PreDiv PrePoisson ExtT ExtV ExtVRows PreTV
set_option maxHeartbeats 3000000


theorem front_eq (Z : Physical) (m : ℝ) :
    front Z m = (Z.x:ℝ)^(1-m)/(Z.Q:ℝ)^2 := by
  have hx := base_pos Z
  have hp : 0 < Z.Q := Nat.pos_of_ne_zero Z.squarefree.ne_zero
  have hq : (Z.x:ℝ)^Z.q = Z.Q := index_rpow Z hp
  have he : H0 Z.x Z.q m = (Z.Q:ℝ)^3/(Z.x:ℝ)^(1-m) := by
    rw [H0,show 3*Z.q+m-1 = Z.q*(3:ℕ)-(1-m) by push_cast;ring,
      Real.rpow_sub hx,Real.rpow_mul_natCast hx.le,hq]
  rw [front,he]
  field_simp

theorem profile (B : ℕ) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ X : ℕ in atTop, ∀ {Z : Physical} {m : ℝ} {x y z : FreeAxis},
      Z.x = X → x.N*y.N*z.N ≤ C * (X:ℝ)^(1-m) →
      (∀ w ∈ ({x,y,z} : Finset FreeAxis), ∀ j : ℕ, j ≤ 3 →
        SchwartzMap.seminorm ℝ j j (𝓕 w.F) ≤ (Real.log X)^B) →
      Profile Z m x y z := by
  obtain ⟨w⟩ := cutoff_exists
  have he : 0 < eps/8 := div_pos eps_pos (by norm_num)
  have hf := fee_nn w
  filter_upwards [PreX.power_log he (fee w*C) (mul_nonneg hf hC.le) (B*3)] with X ha
  intro Z m x y z hX hN hs
  subst X
  let L := (Real.log Z.x)^B
  have hx := base_gt_one Z
  have hL : 0 ≤ L := pow_nonneg (Real.log_nonneg hx.le) _
  have ht : fee w * C * L^3 ≤ (Z.x:ℝ)^(eps/8) := by
    rw [Real.rpow_zero,mul_one] at ha
    have hlog : Real.log Z.x ≤ PreX.logCap Z.x := le_add_of_nonneg_left zero_le_one
    unfold L
    rw [← pow_mul]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hx.le) hlog _)
      (mul_nonneg hf hC.le)).trans ha
  have hb : mass Z x y z ≤ C * front Z m := by
    rw [mass,front_eq,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hN (sq_nonneg _)
  have hK : 0 ≤ front Z m := by rw [front_eq]; positivity
  choose φ hφ hcost using fun h : Fourier =>
    extension_fee w Z x y z h hL hL hL (hs x (by simp)) (hs y (by simp)) (hs z (by simp))
  refine ⟨φ,hφ,fun h => (hcost h).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hb
    (show 0 ≤ fee w * L * L * L by positivity)).trans
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right ht hK))

end PrimeGap37.PreProfile
end

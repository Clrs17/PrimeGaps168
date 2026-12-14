import Target168PreThreeSize
import Target168PreThreeFine
/-! Physical scale comparison at the actual largest short label.
The comparison constant 16 accounts for all three long axes and the
factor 2 allowed in the original integer window. -/
noncomputable section
open Finset Filter
open scoped Classical ContDiff SchwartzMap
namespace PrimeGap37.PreThree
set_option maxHeartbeats 1800000
variable {X R j n : ℕ}

open PrePoisson
open scoped FourierTransform

variable {i k u v w : ℕ}

open RoughInner (wt)

theorem true_scales (hR : 1 ≤ R) (h : liveLabel X R i j k n) :
    (X:ℝ) ≤ 8*n*(center R i*center R j*center R k) ∧
    (n:ℝ)*(center R i*center R j*center R k) ≤ 16*X ∧ n ≤ 2*X := by
  obtain ⟨u,v,w,hu,hv,hw,h₁,h₂⟩ := h
  have ht := zero_lt_one.trans (theta_range hR).1
  have hci : 0 < center R i := pow_pos ht _
  have hcj : 0 < center R j := pow_pos ht _
  have hck : 0 < center R k := pow_pos ht _
  have he : (X:ℝ) ≤ n*((u:ℝ)*v*w) := by exact_mod_cast h₁
  have hf : (n:ℝ)*(u*v*w) ≤ 2*X := by exact_mod_cast h₂
  obtain ⟨ha,ha'⟩ := sample_size hR hu
  obtain ⟨hb,hb'⟩ := sample_size hR hv
  obtain ⟨hc,hc'⟩ := sample_size hR hw
  refine ⟨he.trans ?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul ha' hb' (by positivity) (by positivity)) hc' (by positivity)
      (by positivity)) (Nat.cast_nonneg n)).trans_eq (by ring)
  · have hz := mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul ha hb (by positivity) (by positivity)) hc (by positivity)
      (by positivity)) (Nat.cast_nonneg n)
    linarith
  have h0 := Nat.mul_pos (Nat.mul_pos (sample_pos hR hu) (sample_pos hR hv)) (sample_pos hR hw)
  exact (Nat.le_mul_of_pos_right n h0).trans h₂

theorem actual_M (hX : 2 ≤ X) (hR : 1 ≤ R) (D : Finset ℕ+) (hD : D.Nonempty)
    {u : ℝ} (hD' : ∀ n ∈ D, liveLabel X R i j k n.val ∧ wt X n.val ≤ u) :
    ∃ m : ℝ, 0 ≤ m ∧ m ≤ u ∧
      (∀ n ∈ D, (n.val:ℝ) ≤ 2*(X:ℝ)^m ∧ n.val ≤ X^2) ∧
      (X:ℝ) ≤ 8*(X:ℝ)^m*(center R i*center R j*center R k) ∧
      center R i*center R j*center R k ≤ 16*(X:ℝ)^(1-m) := by
  obtain ⟨p,hp,hmax⟩ := D.exists_max_image (fun n => n.val) hD
  have hx : (1:ℝ) < X := by exact_mod_cast (show 1 < X from hX)
  have hx0 := zero_lt_one.trans hx
  have hc : (0:ℝ) < p.val := Nat.cast_pos.mpr p.property
  have hs : (X:ℝ)^(wt X p.val) = p.val :=
    Real.rpow_logb (zero_lt_one.trans hx) hx.ne' hc
  obtain ⟨h₁,h₂,_⟩ := true_scales hR (hD' _ hp).1
  refine ⟨wt X p.val,div_nonneg (Real.log_natCast_nonneg _) (Real.log_pos hx).le,(hD' _ hp).2,
    ?_,by rwa [hs],?_⟩
  · intro n hn
    rw [hs]
    refine ⟨(Nat.cast_le.mpr (hmax n hn)).trans (by linarith),
      (true_scales hR (hD' _ hn).1).2.2.trans ?_⟩
    rw [sq]
    exact Nat.mul_le_mul_right _ hX
  rw [Real.rpow_sub hx0,Real.rpow_one,hs,← mul_div_assoc,le_div_iff₀ hc,mul_comm]
  exact h₂

#print axioms true_scales
#print axioms actual_M
end PrimeGap37.PreThree
end

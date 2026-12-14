import Target168PreHighLosses
import Target168PreThreeSize
import Target168PreRowsCurve
/-! Physical size and transform bounds on the same three smooth axes. -/
open Finset Filter
open scoped Classical FourierTransform SchwartzMap
noncomputable section
namespace PrimeGap37.PreThree
open PrePoisson
set_option maxHeartbeats 2000000
variable {X R i j k n : ℕ}

theorem full_l1 (r : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ (ms : Finset ℕ+) (α : ℕ+ → ℂ) (B : ℝ),
      B ≤ (Real.log X)^r → (∀ n ∈ ms, n.val ≤ X^2) →
      (∀ n ∈ ms, ‖α n‖ ≤ B * ExtH.tau n ^ 3) →
      (∑ n ∈ ms, ‖α n‖) ≤ (X:ℝ)^3 := by
  filter_upwards [PreDiv.coefficient_cap 3 r zero_lt_one] with X h
  intro ms α B hb hn ha
  have ht : ms.card ≤ X^2 := by
    have hu := card_le_card_of_injOn (fun n : ℕ+ => n.val)
      (show ∀ n ∈ ms, n.val ∈ Icc 1 (X^2) from
        fun n h => mem_Icc.mpr ⟨n.property,hn n h⟩) (fun _ _ _ _ h => Subtype.ext h)
    rw [Nat.card_Icc] at hu
    omega
  refine (sum_le_sum (h ms α B hb hn ha)).trans ?_
  rw [Real.rpow_one,sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (Nat.cast_nonneg X)).trans_eq
    (by push_cast; ring)

theorem ft_max (a : FreeAxis) (t : ℝ) :
    ‖a.ft t‖ ≤ SchwartzMap.seminorm ℝ 0 0 (𝓕 a.F) := by
  have ht := (𝓕 a.F).le_seminorm' ℝ 0 0 t
  rw [pow_zero,one_mul,iteratedDeriv_zero] at ht
  exact ht

theorem centres (hX : 32 ≤ X) (hR : 1 ≤ R) {m : ℝ} (hm : 0 ≤ m)
    (h : center R i*center R j*center R k ≤ 16*(X:ℝ)^(1-m)) :
    ∀ b ∈ ({realAxis hR i, realAxis hR j, realAxis hR k} : Finset FreeAxis),
      1 ≤ b.N ∧ b.sup ≤ (X:ℝ)^2 := by
  have hx : (32:ℝ) ≤ X := by exact_mod_cast hX
  have hu : ∀ t : ℕ, 1 ≤ center R t := fun t => one_le_pow₀ (theta_range hR).1.le
  have hh := h.trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ X by linarith)
      (show 1-m ≤ 1 by linarith)).trans_eq (Real.rpow_one _)) (by norm_num))
  have hv (t : ℕ) (ht : center R t ≤ center R i*center R j*center R k) :
      1 ≤ (realAxis hR t).N ∧ (realAxis hR t).sup ≤ (X:ℝ)^2 := by
    refine ⟨hu t,(axis_sup hR t).trans ?_⟩
    nlinarith [ht.trans hh]
  have hi := hu i
  have hj := hu j
  have hk := hu k
  have hg : center R i*center R j ≤ center R i*center R j*center R k :=
    le_mul_of_one_le_right (by positivity) hk
  intro b hb
  simp only [mem_insert,mem_singleton] at hb
  rcases hb with rfl|rfl|rfl
  · exact hv _ ((le_mul_of_one_le_right (by positivity) hj).trans hg)
  · exact hv _ ((le_mul_of_one_le_left (by positivity) hi).trans hg)
  exact hv _ (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hi hj))

#print axioms full_l1
#print axioms ft_max
#print axioms centres
end PrimeGap37.PreThree
end

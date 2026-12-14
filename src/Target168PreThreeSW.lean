import Target168PreThreeDiscrete
noncomputable section
open Finset Filter PrimeGap186
open scoped Classical
namespace PrimeGap37.PreThree
open PreUX ExtU
set_option maxHeartbeats 2000000
variable {X R b j d n q r a : ℕ}

open PeriodFront.Outer (shortSW)

theorem sw_absorb (A : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ (N M t : ℝ), 0 ≤ N → (X:ℝ)^(0.05:ℝ) ≤ M → 0 ≤ t →
    8*N/M * ((X:ℝ)^(0.01:ℝ) * (12*(X:ℝ)^(0.01:ℝ)*t)) ≤
    1*t^1*N/(Real.log X)^A := by
  have h := ((isLittleO_log_rpow_rpow_atTop A (by norm_num : (0:ℝ) < 0.03)).const_mul_left
    (96:ℝ)).eventuallyLE
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_gt_atTop 1] with X he hx
  intro N M t hN hM ht
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have hp := zero_lt_one.trans hx'
  have hl := Real.log_pos hx'
  have hm : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hp _) hM
  have h0 : 96 * Real.log X ^ A ≤ (X:ℝ)^(0.03:ℝ) := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hp _)] at he
    exact (le_abs_self _).trans he
  have h1 := (mul_le_mul_of_nonneg_right h0
    (show 0 ≤ (X:ℝ)^(0.01:ℝ)*(X:ℝ)^(0.01:ℝ) by positivity))
  rw [← mul_assoc ((X:ℝ)^(0.03:ℝ)),← Real.rpow_add hp 0.03 0.01,← Real.rpow_add hp (0.03+0.01) 0.01,
      show (0.03:ℝ)+0.01+0.01 = 0.05 by norm_num] at h1
  rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_iff₀ hm]
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right (h1.trans hM)
    (mul_nonneg ht hN)).trans_eq (by ring))

theorem sw_axis (e k : ℕ) (A : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ (R j b : ℕ) (N : ℝ) (g : ℕ → ℝ),
    1 ≤ R → (R:ℝ) ≤ Real.log X ^ e → 0 ≤ N →
    (X:ℝ)^(0.05:ℝ) ≤ center R j →
    (∀ d, 0 < d → |g d| ≤ tau d^k*(Real.log X)^k) →
    (∀ n ∈ slab R X b, (n:ℝ) ≤ 4*N) →
    shortSW X N A 1 1 (side (conv g (sample R j)) R X b) := by
  filter_upwards [sw_discrete e k,sw_absorb A] with X hd hs
  intro R j b N g hR hr hN hc hg hb q r a hq hv ha
  exact (hd R j b N g hR hr hN hg hb q r a hq hv ha).trans
    (hs N _ _ hN hc (Nat.cast_nonneg _))

#print axioms sw_absorb
#print axioms sw_axis
end PrimeGap37.PreThree
end

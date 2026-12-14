import Target168PreHighLosses
/-! Combine the two disjoint pieces of the same ordered triple. The
root of the (g,e,c)-sum already includes both frequency signs. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtV PreMoving
def eps : ℝ := saving/32
theorem eps_pos : 0 < eps := div_pos saving_pos (by norm_num)
theorem eps_small : eps ≤ 1/6 := by norm_num [eps,saving,truncEps]

theorem fixed_loss {L : ℝ} (hl : 1 ≤ L) :
    L^3*(2*Real.sqrt (262144*L)) ≤ 1024*L^4 ∧
    Real.sqrt (L^3)*32*L*L ≤ 32*L^4 := by
  have hl0 := zero_lt_one.trans_le hl
  have h1 : Real.sqrt (262144*L) ≤ 512*L := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    nlinarith
  have h2 : Real.sqrt (L^3) ≤ L^2 := by
    rw [Real.sqrt_le_iff,← pow_mul]
    exact ⟨sq_nonneg _,pow_le_pow_right₀ hl (by decide)⟩
  constructor
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1
      (by norm_num : (0:ℝ) ≤ 2)) (pow_nonneg hl0.le 3)).trans_eq (by ring)
  · rw [mul_assoc _ 32,mul_assoc _ (32*L)]
    exact (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 32*L*L)).trans_eq (by ring)

theorem both_prices :
    ∀ᶠ X : ℕ in atTop, ∀ t : Triple, let L := (X:ℝ)^eps
    (X:ℝ)*L * (L^3 * (2 * Real.sqrt (262144*L) * ((X:ℝ)^(-saving)*fee t)) +
      Real.sqrt (L^3) * (32 * ((X:ℝ)^(-saving+eps)*fee t) * Real.sqrt (geoFee X))) ≤
      (X:ℝ)^(1-saving/2)*fee t := by
  have he : 1+eps*5-saving < 1-saving/2 := by unfold eps; linarith [saving_pos]
  filter_upwards [geo_sqrt eps_pos,power_log he 1056 (by norm_num) 0,
    eventually_gt_atTop 1] with X hg hp hx
  intro t L
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have h0 := zero_lt_one.trans hx'
  have hL : 1 ≤ L := Real.one_le_rpow hx'.le eps_pos.le
  have hn := zero_lt_one.trans_le hL
  have ht : 0 ≤ fee t := by unfold fee; positivity
  obtain ⟨h1,h2⟩ := fixed_loss hL
  rw [pow_zero,mul_one,Real.rpow_sub h0,Real.rpow_add h0,Real.rpow_one,
    show (X:ℝ)^(eps*5) = L^5 by
      simpa only [Nat.cast_ofNat] using Real.rpow_mul_natCast h0.le eps 5] at hp
  have h3 : Real.sqrt (L^3)*32*L*Real.sqrt (geoFee X) ≤ 32*L^4 :=
    (mul_le_mul_of_nonneg_left hg (by positivity)).trans h2
  have h := mul_le_mul_of_nonneg_left (add_le_add h1 h3)
    (show 0 ≤ (X:ℝ)*L*(X:ℝ)^(-saving)*fee t by positivity)
  rw [Real.rpow_add h0 (-saving),Real.rpow_neg h0.le]
  rw [Real.rpow_neg h0.le] at h
  change (X:ℝ)*L * (L^3 * (2 * Real.sqrt (262144*L) * (((X:ℝ)^saving)⁻¹*fee t)) +
    Real.sqrt (L^3) * (32 * (((X:ℝ)^saving)⁻¹*L*fee t) * Real.sqrt (geoFee X))) ≤ _
  refine le_trans (le_of_eq (by ring)) (h.trans ?_)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hp ht)

#print axioms eps_pos
#print axioms eps_small
#print axioms fixed_loss
#print axioms both_prices

end PrimeGap37.PreDiv
end


import Target168PreThreeLengths
import Target168PreThreeAxis
/-! Fine-grid decisions use the common real centres, never the
modulus. Pay a separate epsilon for passing from a centre pair to
the true integral axes. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreThree
open PreUX SwitchStopping
open ExtQ (factorProduct)
set_option maxHeartbeats 1500000
variable {x w d : ℕ} {a l J : ℝ}

variable {P u v n e f : ℕ}

open RoughInner (wt)
open PreX (power_log)
variable {R : ℕ} {m : ℝ}

variable {Y j k : ℕ}

theorem sample_size (hR : 1 ≤ R) (hu : sample R j u ≠ 0) :
    center R j ≤ 2*u ∧ (u:ℝ) ≤ 2*center R j := by
  have ht := theta_range hR
  have hp := zero_lt_one.trans ht.1
  have hc : 0 < center R j := pow_pos hp _
  obtain ⟨ha,hb⟩ := present hR hu
  rw [mul_comm (2:ℝ) (u:ℝ)]
  exact ⟨((div_lt_iff₀ hp).mp ha).le.trans
    (mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg _)),
    hb.le.trans (mul_le_mul_of_nonneg_right ht.2 hc.le)⟩

theorem centre_pair (hx : 1 < x) (hR : 1 ≤ R) (h4 : (4:ℝ) ≤ (x:ℝ)^epsilon)
    (hu : sample R j u ≠ 0) (hv : sample R k v ≠ 0)
    (hp : (x:ℝ)^(1-a-2*epsilon) < center R j*center R k) :
    1-a-3*epsilon < wt x u + wt x v := by
  have ht := zero_lt_one.trans (theta_range hR).1
  have hu' : 0 < u := Nat.cast_pos.mp
    ((div_pos (pow_pos ht _) ht).trans (present hR hu).1)
  have hv' : 0 < v := Nat.cast_pos.mp
    ((div_pos (pow_pos ht _) ht).trans (present hR hv).1)
  have hx' : (1:ℝ) < x := by exact_mod_cast hx
  have hx0 := zero_lt_one.trans hx'
  rw [← wt_mul x hu' hv']
  apply (Real.lt_logb_iff_rpow_lt hx' (by positivity : (0:ℝ)<(u*v:ℕ))).mpr
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (x:ℝ)^epsilon by positivity)
  rw [← Real.rpow_add hx0,show epsilon+(1-a-3*epsilon)=1-a-2*epsilon by ring,Nat.cast_mul]
  refine hp.trans_le ((mul_le_mul (sample_size hR hu).1 (sample_size hR hv).1
    (pow_pos ht _).le (by positivity)).trans ?_)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h4 (by positivity))

theorem center_large (hx : 1 < x) (hR : 1 ≤ R) (ha : a ≤ 0.43662)
    (h8 : (8:ℝ) ≤ (x:ℝ)^(0.07:ℝ))
    (hu : sample R j u ≠ 0) (hL : (x:ℝ)^(1-2*a)/4 < u) :
    (x:ℝ)^(0.05:ℝ) ≤ center R j := by
  have hx' : (1:ℝ) < x := by exact_mod_cast hx
  have h := (mul_le_mul_of_nonneg_right h8 (show 0 ≤ (x:ℝ)^(0.05:ℝ) by positivity))
  rw [← Real.rpow_add (by positivity)] at h
  have h' := h.trans (Real.rpow_le_rpow_of_exponent_le hx'.le
    (show (0.07:ℝ)+0.05 ≤ 1-2*a by linarith))
  linarith [(sample_size hR hu).2]

#print axioms sample_size
#print axioms centre_pair
#print axioms center_large
end PrimeGap37.PreThree
end

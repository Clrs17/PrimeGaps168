import Target168PreThreeProduct
import Target168PrePowerSave
/-! Physical short length of the last unhit branch. The frozen
anchor includes the distinguished product P and one whole colour.
Use the verified frozen stopping bounds without moving the gate. -/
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

theorem wt_mul (x : ℕ) {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    wt x (u*v) = wt x u + wt x v := by
  rw [wt,wt,wt,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_div]

theorem wt_quot (x : ℕ) (hu : 0 < u) (hd : d ∣ u) :
    wt x (u/d) = wt x u - wt x d := by
  have hp := Nat.pos_of_dvd_of_pos hd hu
  have hq := Nat.div_pos (Nat.le_of_dvd hu hd) hp
  rw [eq_sub_iff_add_eq,← wt_mul x hq hp,Nat.div_mul_cancel hd]

theorem rem_mass (x : ℕ) (hp : 0 < P) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hd : d ∣ u) (he : e ∣ v) (hf : f ∣ w) :
    wt x (P*d*e*f) = wt x (P*(u*v*w)) -
      (wt x (u/d) + wt x (v/e) + wt x (w/f)) := by
  have hd' := Nat.pos_of_dvd_of_pos hd hu
  have he' := Nat.pos_of_dvd_of_pos he hv
  have hf' := Nat.pos_of_dvd_of_pos hf hw
  rw [wt_quot x hu hd,wt_quot x hv he,wt_quot x hw hf,wt_mul x hp (by positivity),
    wt_mul x (mul_pos hu hv) hw,wt_mul x hu hv,wt_mul x (by positivity) hf',
    wt_mul x (by positivity) he',wt_mul x hp hd']
  ring

theorem anchor_mass (hx : 1 < x) (hR : 4 ≤ R) (hp : P ∈ Icc 1 (2*x))
    (hu : u ∈ Icc 1 (2*x)) (hw : w ∈ Icc 1 (2*x))
    (he : e ∈ parts x a l (anchor R x P u w) v) (h4 : (4:ℝ) ≤ (x:ℝ)^epsilon) :
    wt x e < a - wt x P - wt x w + epsilon := by
  have hp' : 0 < P := (mem_Icc.mp hp).1
  have hw' : 0 < w := (mem_Icc.mp hw).1
  have he' := short_pos (mem_filter.mp he).1
  have hx' : (1:ℝ) < x := by exact_mod_cast hx
  have hJ : 0 < anchor R x P u w := by
    have h₁ := (rep_bounds R hp).1
    have h₂ := (rep_bounds R hu).1
    unfold anchor
    positivity
  have hi := (lt_div_iff₀ hJ).mp (mem_filter.mp (mem_filter.mp he).1).2
  have hz := anchor_rel hR hp hw u
  rw [anchor,max_comm,← anchor] at hz
  have hk : wt x (e*(P*w)) < a+epsilon := by
    apply (Real.logb_lt_iff_lt_rpow hx' (by positivity : (0:ℝ) < (e*(P*w):ℕ))).mpr
    rw [Nat.cast_mul,Nat.cast_mul,Real.rpow_add (by positivity)]
    calc
      _ ≤ (e:ℝ)*(4*anchor R x P u w) := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = ((e:ℝ)*anchor R x P u w)*4 := by ring
      _ < (x:ℝ)^a*4 := mul_lt_mul_of_pos_right hi (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  rw [wt_mul x he' (by positivity),wt_mul x hp' hw'] at hk
  linarith

#print axioms wt_mul
#print axioms wt_quot
#print axioms rem_mass
#print axioms anchor_mass
end PrimeGap37.PreThree
end

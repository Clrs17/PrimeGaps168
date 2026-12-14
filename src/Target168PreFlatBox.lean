import Target168PreDirection
import Target168PreCenterFlat
import Target168PreHitPrice
/-! §3 rows, flat sector. Work directly with U/γ in place of D₀,
using the two divisibilities only when paying the square root. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreHit
open PreRows
variable {g e : ℕ} {V U C0 W : ℝ}
set_option maxHeartbeats 1800000

theorem z_cap (a b : Sample g e) (hg : 0 < g) (he : 0 < e)
    (h : group a = group b) (hu : 0 < U) (hw : 0 < W)
    (ha : Window V U C0 a) (hb : Window V U C0 b)
    (hw' : W ≤ (a.s.val:ℝ)*g) :
    ((z a b).natAbs:ℝ) ≤ 4*(U/gamma a b)*(U/W) := by
  have hγ := gam_pos a b
  have h0 : 0 < (gamma a b:ℝ) := by exact_mod_cast hγ
  have h1 : (gamma a b:ℝ) * A a b = a.u.val := by exact_mod_cast gam_A a b
  have h2 : (gamma a b:ℝ) * A b a = b.u.val := by exact_mod_cast gam_A' a b
  have h3 : (a.s.val:ℝ)*g * (z a b).natAbs = (num a b).natAbs := by
    rw [← det_z a b hg he h, Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul,Nat.cast_mul]
  rw [show 4*(U/gamma a b)*(U/W) = (2*U*(2*U))/gamma a b/W by ring,
    le_div_iff₀ hw,le_div_iff₀ h0,mul_comm _ W,mul_comm _ (gamma a b:ℝ)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hw' (Nat.cast_nonneg (z a b).natAbs)) h0.le) ?_
  rw [h3]
  have h4 : (num a b).natAbs ≤ max (A b a*a.v.val) (A a b*b.v.val) := by
    have h5 : num a b = ((A b a*a.v.val:ℕ):ℤ)-((A a b*b.v.val:ℕ):ℤ) := by
      simp only [num,Nat.cast_mul]
    omega
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h4) h0.le).trans ?_
  rw [Nat.cast_max,Nat.cast_mul,Nat.cast_mul,mul_max_of_nonneg _ _ h0.le,
    ← mul_assoc,← mul_assoc,h1,h2]
  exact max_le (mul_le_mul hb.u ha.v (by positivity) (by positivity))
    (mul_le_mul ha.u hb.v (by positivity) (by positivity))

theorem flat_cap (a b : Sample g e) (h : a.u.val*a.c₀.natAbs = b.u.val*b.c₀.natAbs)
    (hb : Window V U C0 b) (ha : U ≤ 2*(a.u.val:ℝ)) :
    U ≤ 4*C0*gamma a b := by
  have hd := (flat_coprime a b h).1
  have h1 : (A a b : ℝ) ≤ 2*C0 :=
    le_trans (Nat.cast_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr b.nonzero) hd)) hb.c
  have h2 : (gamma a b:ℝ) * A a b = a.u.val := by exact_mod_cast gam_A a b
  rw [← h2] at ha
  exact ha.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1
    (Nat.cast_nonneg (gamma a b))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

theorem flat_sqrt {γ : ℕ} (hp : 0 < γ) (hu : 0 < U) (hc : 0 < C0)
    (h : U ≤ 4*C0*γ) :
    U/γ * Real.sqrt γ ≤ 2*U*Real.sqrt (C0/U) := by
  have hγ : 0 < (γ:ℝ) := by exact_mod_cast hp
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hγ.le,Real.sq_sqrt (by positivity)]
  field_simp
  linarith

theorem flat_normal (V U C0 H M K T : ℝ)
    (hv : 0 < V) (hu : 0 < U) (hc : 0 < C0) (hh : 0 < H) :
    16*V*U*C0 * (2*T) * (640*K*T^2*H*U*(M+M^2*Real.sqrt (C0/U))) /
      (V*U^2*C0^2*H^2) = 20480*K*T^3 * flat M C0 U H := by
  unfold flat
  field_simp
  ring

#print axioms z_cap
#print axioms flat_cap
#print axioms flat_sqrt
#print axioms flat_normal
end PrimeGap37.PreHit
end

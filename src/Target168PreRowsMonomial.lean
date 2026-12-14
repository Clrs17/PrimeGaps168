import Target168PreRowsGlobal

/-! Exact scalar algebra of target168_periodfront_rows.md:84--95. The shell
coefficient is V U r_C / C, with C = E C₀ and E the unlogged e. The e^{-2/3}
power is kept through the equality, then weakened to the exponent in SY 80:1678. -/
noncomputable section
namespace PrimeGap37.PreRows
open ExtVRows

def sharp (V U W M E Es R D : ℝ) :=
  V^2 * U^3 * Real.sqrt W * M * R * E^(-(2:ℝ)/3) * Es^(-(5:ℝ)/6) *
    (M^2*(1+E*M^2/W)*D)^(1/6 : ℝ)

theorem cancel_C0 {C0 V U Es : ℝ} (hc : 0 < C0) (hv : 0 < V) (hes : 0 < Es) :
    Real.sqrt (V*U^2*C0/Es) * Real.sqrt (C0*V*U^2) =
      C0*V*U^2 / Real.sqrt Es := by
  rw [← Real.sqrt_mul (by positivity),
    show V*U^2*C0/Es * (C0*V*U^2) = (C0*V*U^2)^2 / Es by ring,
    Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]

theorem sixth_split {W M E Es D : ℝ} (hw : 0 < W) (hm : 0 < M)
    (he : 0 < E) (hes : 0 < Es) (hd : 0 ≤ D) :
    (sixthCap W M E Es * (M / Es) * D) ^ (1/6 : ℝ) =
      (Real.sqrt W * E^(1/3 : ℝ) * Real.sqrt M / Es^(1/3 : ℝ)) *
      (M^2*(1+E*M^2/W)*D)^(1/6 : ℝ) := by
  have h : sixthCap W M E Es * (M/Es) * D =
      (W^3*E^2*M^3 / Es^2) * (M^2*(1+E*M^2/W)*D) := by
    unfold sixthCap
    field_simp
  rw [h]
  rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul hw.le, ← Real.rpow_natCast_mul he.le,
      ← Real.rpow_natCast_mul hm.le, ← Real.rpow_natCast_mul hes.le,
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  norm_num

theorem e_powers {E Es : ℝ} (he : 0 < E) (hes : 0 < Es) :
    E^(-(2:ℝ)/3) = E^(1/3 : ℝ) / E ∧
    Es^(-(5:ℝ)/6) = 1 / (Real.sqrt Es * Es^(1/3 : ℝ)) := by
  constructor
  · rw [show -(2:ℝ)/3 = 1/3-1 by norm_num, Real.rpow_sub he, Real.rpow_one]
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_add hes, one_div, ← Real.rpow_neg hes.le]
    norm_num

theorem sharp_eq {C0 V U W M E Es D R : ℝ} (hc : 0 < C0) (hv : 0 < V) (hw : 0 < W)
    (hm : 0 < M) (he : 0 < E) (hes : 0 < Es) (hd : 0 ≤ D) :
    V * U * (R / (E*C0)) * intermediate C0 V U W M E Es D =
      sharp V U W M E Es R D := by
  rw [intermediate, mul_assoc (Real.sqrt M), cancel_C0 hc hv hes,
    sixth_split hw hm he hes hd, sharp, (e_powers he hes).1, (e_powers he hes).2]
  field_simp
  rw [Real.sq_sqrt hm.le]

theorem e_relax {E : ℝ} (he : 1 ≤ E) : E^(-(2:ℝ)/3) ≤ E^(-(1:ℝ)/2) :=
  Real.rpow_le_rpow_of_exponent_le he (by norm_num)

theorem sharp_le_moving {x v u w m a b rc z : ℝ} (hx : 0 < x) (he : 1 ≤ x^a) :
    sharp (x^v) (x^u) (x^w) (x^m) (x^a) (x^b) (x^rc) (x^z) ≤
      movingRow x v u w m a b rc z := by
  unfold sharp
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (e_relax he) (by positivity)) (by positivity)) (by positivity))
  apply le_of_eq
  rw [movingRow, ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le,
    ← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le]
  push_cast
  rw [mul_comm v 2, mul_comm u 3, mul_comm m 2,
    show a * (-1/2) = -a/2 by ring, show b * (-5/6) = -5*b/6 by ring]

end PrimeGap37.PreRows
end

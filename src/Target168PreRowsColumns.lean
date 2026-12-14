import Target168PreRowsTV

/-! Exact real-to-log conversion of the three collision-sector bounds.
See target168_periodfront_rows.md:55--75 and Song--Yue 80:1659--1666. -/
noncomputable section
namespace PrimeGap37.PreRows
open RoughPeel

def hit (M C W C0 H : ℝ) := M^2 * (1+C/W) / (C0*H^2)
def flat (M C0 U H : ℝ) := (M + M^2 * Real.sqrt (C0/U)) / (C0*H)
def regular (M C0 U W b g E δ : ℝ) :=
  g * (W / C0^2)^(1/3 : ℝ) *
  (M + M^2 * (b*g*δ*M^(-(6:ℝ)/7)/U)^(1/3 : ℝ)) * (1+C0^3*E*U/W^2)^(1/3 : ℝ)

theorem hit_columns {x : ℝ} (hx : 0 < x) (m u w c E G B d : ℝ) :
    hit (x^m) (x^c) (x^w) (x^c / x^E) (x^u / x^w) =
      x^(RoughPeel.density m u w c E G B d .hit1) + x^(RoughPeel.density m u w c E G B d .hit2) := by
  rw [hit, mul_add, mul_one, add_div]
  simp only [RoughPeel.density, ← Real.rpow_mul_natCast hx.le,
    ← Real.rpow_sub hx, ← Real.rpow_add hx]
  push_cast
  congr 2 <;> ring

theorem flat_columns {x : ℝ} (hx : 0 < x) (m u w c E G B d : ℝ) :
    flat (x^m) (x^c / x^E) (x^u) (x^u / x^w) =
      x^(RoughPeel.density m u w c E G B d .flat1) + x^(RoughPeel.density m u w c E G B d .flat2) := by
  rw [flat, add_div, Real.sqrt_eq_rpow]
  simp only [RoughPeel.density, ← Real.rpow_mul_natCast hx.le,
    ← Real.rpow_sub hx, ← Real.rpow_add hx, ← Real.rpow_mul hx.le]
  push_cast
  congr 2 <;> ring

theorem regular_split {M C0 U W b g E δ : ℝ}
    (hM : 0 < M) (hc : 0 < C0) (hu : 0 < U) (hw : 0 < W)
    (hb : 0 < b) (hg : 0 < g) (he : 0 < E) (hd : 0 < δ) :
    regular M C0 U W b g E δ ≤
      g * (W / C0^2)^(1/3 : ℝ) *
      (M + M^2 * (b*g*δ*M^(-(6:ℝ)/7)/U)^(1/3 : ℝ)) * (1+(C0^3*E*U/W^2)^(1/3 : ℝ)) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Real.one_rpow] using
    (Real.rpow_add_le_add_rpow (show 0 ≤ (1:ℝ) by norm_num)
      (show 0 ≤ C0^3*E*U/W^2 by positivity) (show (0:ℝ) ≤ 1/3 by norm_num) (by norm_num))

theorem regular_columns {x : ℝ} (hx : 0 < x) (m u w c E G B d : ℝ) :
    regular (x^m) (x^c / x^E) (x^u) (x^w) (x^B) (x^G) (x^E) (x^d) ≤
      x^(RoughPeel.density m u w c E G B d .short1) + x^(RoughPeel.density m u w c E G B d .short2) +
      (x^(RoughPeel.density m u w c E G B d .selected1) + x^(RoughPeel.density m u w c E G B d .selected2)) := by
  apply (regular_split (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)).trans_eq
  rw [mul_add _ (x^m), add_mul, mul_add _ 1, mul_add _ 1, mul_one, mul_one]
  simp only [RoughPeel.density, ← Real.rpow_mul_natCast hx.le,
    ← Real.rpow_sub hx, ← Real.rpow_add hx, ← Real.rpow_mul hx.le]
  push_cast
  congr 3 <;> ring

end PrimeGap37.PreRows
end


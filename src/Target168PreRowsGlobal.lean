import Target168PreRowsGroups

/-! target168_periodfront_rows.md:79--90. All sample counts and trace bounds
are global; each external multiplicative loss is kept in the conclusion. -/
open Finset
noncomputable section
namespace PrimeGap37.PreRows
open ExtVRows

structure Costs where
  y : ℝ
  count : ℝ
  mean : ℝ
  sixth : ℝ
  density : ℝ
  hy : 0 ≤ y
  hc : 0 ≤ count
  hm : 0 ≤ mean
  hs : 0 ≤ sixth
  hd : 0 ≤ density

def loss (K : Costs) := Real.sqrt K.y * Real.sqrt K.count *
  (K.sixth*K.mean*K.density) ^ (1/6 : ℝ)

theorem loss_nonneg (K : Costs) : 0 ≤ loss K :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (Real.rpow_nonneg (mul_nonneg (mul_nonneg K.hs K.hm) K.hd) _)

/-- SY 80:1672 with the stronger e^5 pinching cost. -/
def sixthCap (W M e es : ℝ) := (W^3*e^2*M^4 + W^2*e^3*M^6) / es

def intermediate (C0 V U W M e es D : ℝ) :=
  Real.sqrt M * Real.sqrt (V*U^2*C0/es) * Real.sqrt (C0*V*U^2) *
    (sixthCap W M e es * (M/es) * D) ^ (1/6 : ℝ)

variable {g e : ℕ} {ι : Type*} {N : ℕ} (I : Finset ι) (σ : ι → Sample g e)
  (X Y : ι → Fin N → ℂ) (L : Key → Matrix (Fin N) (Fin N) ℂ)
  (C0 H V U W M E Es D : ℝ) (K : Costs)

/-- Only the pointwise Schatten inequality concerns an individual group.
E and Es are the actual positive e,e_s in real units here, not log exponents. -/
structure Global : Prop where
  hc : 0 < C0
  hh : 0 < H
  hv : 0 < V
  hu : 0 < U
  hw : 0 < W
  hm : 0 < M
  he : 1 ≤ E
  hes : 0 < Es
  hd : 0 ≤ D
  point : Pointwise I σ X L C0 H
  rowY : ∀ i ∈ I, rowNormSq (Y i) ≤ K.y * M
  count : (I.card : ℝ) ≤ K.count * (V * U^2 * C0 / Es)
  meanBound : mean I σ X C0 H V U ≤ K.mean * (M / Es)
  sixthBound : sixth I σ L H V U ≤ K.sixth * sixthCap W M E Es
  densityBound : density I σ X C0 H V U ≤ K.density * D

theorem mixed_bound (h : Global I σ X Y L C0 H V U W M E Es D K) :
    mixed I σ X L C0 H V U ≤
      ((K.sixth*K.mean*K.density) * (sixthCap W M E Es * (M / Es) * D)) ^ (1/3 : ℝ) := by
  have hω : 0 ≤ H^2 / (V*U^2) :=
    div_nonneg (sq_nonneg _) (mul_nonneg h.hv.le (sq_nonneg _))
  have hs : 0 ≤ sixth I σ L H V U :=
    sum_nonneg (fun b hb => mul_nonneg hω (h.point.sixthNN b hb))
  have hm : 0 ≤ mean I σ X C0 H V U :=
    sum_nonneg (fun b hb => mul_nonneg hω (h.point.meanNN b hb))
  have hd : 0 ≤ density I σ X C0 H V U :=
    sum_nonneg (fun b hb => mul_nonneg hω (h.point.densityNN b hb))
  have hsm := mul_le_mul h.sixthBound h.meanBound hm (hs.trans h.sixthBound)
  apply (across_groups I σ X L C0 H V U h.hv h.hu h.point).trans
  apply Real.rpow_le_rpow (mul_nonneg (mul_nonneg hs hm) hd) _ (by norm_num)
  apply (mul_le_mul hsm h.densityBound hd ((mul_nonneg hs hm).trans hsm)).trans_eq
  ring

theorem global_intermediate (h : Global I σ X Y L C0 H V U W M E Es D K) :
    total I σ X Y L ≤ loss K * intermediate C0 V U W M E Es D := by
  have hC := h.hc
  have hV := h.hv
  have hM := h.hm
  have hE : 0 < E := zero_lt_one.trans_le h.he
  have hEs := h.hes
  have hW := h.hw
  have hD := h.hd
  have hCap : 0 ≤ sixthCap W M E Es := by unfold sixthCap; positivity
  have hconst := mul_nonneg (mul_nonneg K.hs K.hm) K.hd
  have hrhs : 0 ≤ sixthCap W M E Es * (M/Es) * D := by positivity
  have h₁ := whole_cauchy I σ X Y L C0 H V U h.hc h.hh h.hv h.hu h.rowY
  have h₂ := Real.sqrt_le_sqrt h.count
  have h₃ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (mixed_bound I σ X Y L C0 H V U W M E Es D K h)
    (show 0 ≤ C0*V*U^2 by positivity))
  apply h₁.trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg _))
    h₃ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq
  rw [Real.sqrt_mul K.hy, Real.sqrt_mul K.hc, Real.sqrt_mul (show 0 ≤ C0*V*U^2 by positivity)]
  have hp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      Real.sqrt ((a*b)^(1/3 : ℝ)) = a^(1/6 : ℝ) * b^(1/6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg ha hb), Real.mul_rpow ha hb,
      show (1/3 : ℝ) * (1/2) = 1/6 by norm_num]
  rw [hp hconst hrhs, loss, intermediate]
  ring

end PrimeGap37.PreRows
end

import Target168ExtVRowsShell

 

open Finset
noncomputable section
namespace PrimeGap37.ExtVRows

/-! ### The short rows and the shared matrix -/

/-- The short row `X^*LY` of rows §5. -/
def rowInner {N : ℕ} (L : Matrix (Fin N) (Fin N) ℂ) (X Y : Fin N → ℂ) : ℂ :=
  dotProduct (star X) (Matrix.mulVec L Y)

/-- The row `L^*X` of rows §5. -/
def starRow {N : ℕ} (L : Matrix (Fin N) (Fin N) ℂ) (X : Fin N → ℂ) : Fin N → ℂ :=
  Matrix.mulVec L.conjTranspose X

/-- The squared Euclidean norm of a row. -/
def rowNormSq {N : ℕ} (v : Fin N → ℂ) : ℝ := ∑ n, ‖v n‖ ^ 2

theorem rowNormSq_nonneg {N : ℕ} (v : Fin N → ℂ) : 0 ≤ rowNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- rows §5: `X^*LY=(L^*X)^*Y`. -/
theorem rowInner_eq {N : ℕ} (L : Matrix (Fin N) (Fin N) ℂ) (X Y : Fin N → ℂ) :
    rowInner L X Y = dotProduct (star (starRow L X)) Y := by
  unfold rowInner starRow
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec]

/-- rows §5 (80:1676): Cauchy–Schwarz on the row,
`|X^*LY|≤‖L^*X‖·‖Y‖`. -/
theorem rowInner_le {N : ℕ} (L : Matrix (Fin N) (Fin N) ℂ) (X Y : Fin N → ℂ) :
    ‖rowInner L X Y‖ ≤ Real.sqrt (rowNormSq (starRow L X)) * Real.sqrt (rowNormSq Y) := by
  rw [rowInner_eq]
  simp only [dotProduct, Pi.star_apply]
  calc ‖∑ n, star (starRow L X n) * Y n‖
      ≤ ∑ n, ‖star (starRow L X n) * Y n‖ := norm_sum_le _ _
    _ = ∑ n, ‖starRow L X n‖ * ‖Y n‖ := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [norm_mul, norm_star]
    _ ≤ Real.sqrt (∑ n, ‖starRow L X n‖ ^ 2) * Real.sqrt (∑ n, ‖Y n‖ ^ 2) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun n => ‖starRow L X n‖) (fun n => ‖Y n‖)
        have hb : 0 ≤ ∑ n, ‖starRow L X n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hnn : 0 ≤ ∑ n, ‖starRow L X n‖ * ‖Y n‖ :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
        have h1 : ∑ n, ‖starRow L X n‖ * ‖Y n‖ ≤
            Real.sqrt ((∑ n, ‖starRow L X n‖ ^ 2) * (∑ n, ‖Y n‖ ^ 2)) := by
          rw [← Real.sqrt_sq hnn]
          exact Real.sqrt_le_sqrt hcs
        rwa [Real.sqrt_mul hb] at h1

/-- rows §5: Cauchy–Schwarz over the samples,
`Σ_σ√(a_σ)≤√(#S)·√(Σ_σ a_σ)`. -/
theorem sum_sqrt_le {ι : Type*} (S : Finset ι) (a : ι → ℝ) (ha : ∀ σ ∈ S, 0 ≤ a σ) :
    ∑ σ ∈ S, Real.sqrt (a σ) ≤ Real.sqrt (S.card : ℝ) * Real.sqrt (∑ σ ∈ S, a σ) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ : ι => (1 : ℝ)) (fun σ => Real.sqrt (a σ))
  have h1 : (∑ σ ∈ S, Real.sqrt (a σ)) ^ 2 ≤ (S.card : ℝ) * ∑ σ ∈ S, a σ := by
    calc (∑ σ ∈ S, Real.sqrt (a σ)) ^ 2
        = (∑ σ ∈ S, (1 : ℝ) * Real.sqrt (a σ)) ^ 2 := by simp
      _ ≤ (∑ _σ ∈ S, (1 : ℝ) ^ 2) * (∑ σ ∈ S, Real.sqrt (a σ) ^ 2) := hcs
      _ = (S.card : ℝ) * ∑ σ ∈ S, a σ := by
          congr 1
          · simp
          · exact Finset.sum_congr rfl fun σ hσ => Real.sq_sqrt (ha σ hσ)
  have hnn : 0 ≤ ∑ σ ∈ S, Real.sqrt (a σ) :=
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have h2 : ∑ σ ∈ S, Real.sqrt (a σ) ≤ Real.sqrt ((S.card : ℝ) * ∑ σ ∈ S, a σ) := by
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_mul (Nat.cast_nonneg _)] at h2

theorem rowNormSq_eq {N : ℕ} (v : Fin N → ℂ) : rowNormSq v = (dotProduct (star v) v).re := by
  simp only [rowNormSq, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  change ‖v n‖ ^ 2 = ((starRingEnd ℂ) (v n) * v n).re
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-! ### The density matrix and the identity of rows §5 -/

/-- The Gram matrix `Σ_σ X_σX_σ^*`. -/
def gram {ι : Type*} {N : ℕ} (S : Finset ι) (X : ι → Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ σ ∈ S, Matrix.vecMulVec (X σ) (star (X σ))

/-- The density matrix `F=(C_0H^2)^{-1}ΣXX^*` of rows §3–5. -/
def densityMat {ι : Type*} {N : ℕ} (S : Finset ι) (X : ι → Fin N → ℂ) (C0 H : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((1 / (C0 * H ^ 2) : ℝ) : ℂ) • gram S X

theorem trace_vecMulVec_mul {N : ℕ} (v w : Fin N → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.vecMulVec v w * M).trace = dotProduct w (Matrix.mulVec M v) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec,
    Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- rows §5: the identity `Σ_σ‖L^*X_σ‖²=C_0VU²∫tr(FLL^*)`, where the integral
is the counting weight `H^2/(VU^2)` of §3 and the two `H^2` cancel. -/
theorem sum_starRow_normSq_eq {ι : Type*} {N : ℕ} (S : Finset ι) (X : ι → Fin N → ℂ)
    (L : Matrix (Fin N) (Fin N) ℂ) (C0 H V U : ℝ) (hC0 : C0 * H ^ 2 ≠ 0)
    (hVU : V * U ^ 2 ≠ 0) :
    ∑ σ ∈ S, rowNormSq (starRow L (X σ)) =
      C0 * V * U ^ 2 * (H ^ 2 / (V * U ^ 2) * ((densityMat S X C0 H * L * L.conjTranspose).trace).re) := by
  have h2 : ∀ σ, dotProduct (star (starRow L (X σ))) (starRow L (X σ)) =
      dotProduct (star (X σ)) (Matrix.mulVec (L * L.conjTranspose) (X σ)) := by
    intro σ
    unfold starRow
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_mulVec]
  have h3 : ∑ σ ∈ S, dotProduct (star (X σ)) (Matrix.mulVec (L * L.conjTranspose) (X σ)) =
      (gram S X * (L * L.conjTranspose)).trace := by
    unfold gram
    rw [Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact (trace_vecMulVec_mul (X σ) (star (X σ)) (L * L.conjTranspose)).symm
  have h1 : ∑ σ ∈ S, rowNormSq (starRow L (X σ)) = (gram S X * (L * L.conjTranspose)).trace.re := by
    calc ∑ σ ∈ S, rowNormSq (starRow L (X σ))
        = ∑ σ ∈ S, (dotProduct (star (starRow L (X σ))) (starRow L (X σ))).re :=
          Finset.sum_congr rfl fun σ _ => rowNormSq_eq (starRow L (X σ))
      _ = ∑ σ ∈ S, (dotProduct (star (X σ)) (Matrix.mulVec (L * L.conjTranspose) (X σ))).re := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [h2 σ]
      _ = (gram S X * (L * L.conjTranspose)).trace.re := by
          rw [← Complex.re_sum, h3]
  have h4 : ((densityMat S X C0 H * L * L.conjTranspose).trace).re =
      (1 / (C0 * H ^ 2)) * (gram S X * (L * L.conjTranspose)).trace.re := by
    unfold densityMat
    rw [Matrix.mul_assoc, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [h1, h4]
  have hscalar : C0 * V * U ^ 2 * (H ^ 2 / (V * U ^ 2) * ((1 / (C0 * H ^ 2)) *
      (gram S X * (L * L.conjTranspose)).trace.re)) = (gram S X * (L * L.conjTranspose)).trace.re := by
    have : C0 * V * U ^ 2 * (H ^ 2 / (V * U ^ 2) * ((1 / (C0 * H ^ 2)) *
        (gram S X * (L * L.conjTranspose)).trace.re)) =
        (C0 * V * U ^ 2 * (H ^ 2 / (V * U ^ 2)) * (1 / (C0 * H ^ 2))) *
          (gram S X * (L * L.conjTranspose)).trace.re := by ring
    rw [this]
    have hsc : C0 * V * U ^ 2 * (H ^ 2 / (V * U ^ 2)) * (1 / (C0 * H ^ 2)) = 1 := by
      calc C0 * V * U ^ 2 * (H ^ 2 / (V * U ^ 2)) * (1 / (C0 * H ^ 2))
          = (V * U ^ 2) * (C0 * H ^ 2) / ((V * U ^ 2) * (C0 * H ^ 2)) := by ring
        _ = 1 := div_self (mul_ne_zero hVU hC0)
    rw [hsc, one_mul]
  exact hscalar.symm

/-! ### The counting-weight traces -/

/-- `∫tr(F)` with the counting weight `H^2/(VU^2)` of rows §3. -/
def meanTrace {ι : Type*} {N : ℕ} (S : Finset ι) (X : ι → Fin N → ℂ) (C0 H V U : ℝ) : ℝ :=
  H ^ 2 / (V * U ^ 2) * (densityMat S X C0 H).trace.re

/-- `∫tr(F^2)=d_e`, the density of rows §3–5. -/
def densityTrace {ι : Type*} {N : ℕ} (S : Finset ι) (X : ι → Fin N → ℂ) (C0 H V U : ℝ) : ℝ :=
  H ^ 2 / (V * U ^ 2) * ((densityMat S X C0 H) ^ 2).trace.re

/-- `∫tr((LL^*)^3)`, the shared sixth trace of rows §5. -/
def sixthTrace {N : ℕ} (L : Matrix (Fin N) (Fin N) ℂ) (H V U : ℝ) : ℝ :=
  H ^ 2 / (V * U ^ 2) * ((L * L.conjTranspose) ^ 3).trace.re

/-- `∫tr(FLL^*)` of rows §5. -/
def mixedTrace {ι : Type*} {N : ℕ} (S : Finset ι) (X : ι → Fin N → ℂ)
    (L : Matrix (Fin N) (Fin N) ℂ) (C0 H V U : ℝ) : ℝ :=
  H ^ 2 / (V * U ^ 2) * ((densityMat S X C0 H * L * L.conjTranspose).trace).re

/-- The interpolation half of 80:1674, in eigenvalue form: for nonnegative
`λ_i`, `Σλ_i^{3/2}≤(Σλ_i)^{1/2}(Σλ_i^2)^{1/2}`.  This is the part of the cited
interpolation that is proved here; the Schatten Hölder step
`tr[AB]≤‖A‖_{3/2}‖B‖_3` is the hypothesis `MovingRowEstimate.schatten`. -/
theorem sum_rpow_three_halves_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ (3 / 2 : ℝ) ≤ Real.sqrt (∑ i ∈ s, f i) * Real.sqrt (∑ i ∈ s, f i ^ 2) := by
  have hrew : ∀ i ∈ s, f i ^ (3 / 2 : ℝ) = Real.sqrt (f i) * f i := by
    intro i hi
    rw [Real.sqrt_eq_rpow]
    rcases eq_or_lt_of_le (hf i hi) with h0 | hpos
    · rw [← h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), zero_mul]
    · calc f i ^ (3 / 2 : ℝ)
          = f i ^ (1 / 2 + 1 : ℝ) := by congr 1; ring
        _ = f i ^ (1 / 2 : ℝ) * f i ^ (1 : ℝ) := Real.rpow_add hpos _ _
        _ = f i ^ (1 / 2 : ℝ) * f i := by rw [Real.rpow_one]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (f i)) (fun i => f i)
  have h1 : (∑ i ∈ s, Real.sqrt (f i) * f i) ^ 2 ≤
      (∑ i ∈ s, Real.sqrt (f i) ^ 2) * (∑ i ∈ s, f i ^ 2) := hcs
  have h2 : ∑ i ∈ s, Real.sqrt (f i) ^ 2 = ∑ i ∈ s, f i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hf i hi)
  rw [h2] at h1
  have hnn : 0 ≤ ∑ i ∈ s, Real.sqrt (f i) * f i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (Real.sqrt_nonneg _) (hf i hi)
  have h3 : ∑ i ∈ s, Real.sqrt (f i) * f i ≤
      Real.sqrt ((∑ i ∈ s, f i) * (∑ i ∈ s, f i ^ 2)) := by
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt h1
  rw [Real.sqrt_mul (Finset.sum_nonneg fun i hi => hf i hi)] at h3
  rwa [Finset.sum_congr rfl hrew]

/-- Lifting a trace inequality to the counting-weight integrals: with the
weight `w=H^2/(VU^2)`, `w·a≤(w·b·w·c·w·e)^{1/3}` follows from
`a≤(b·c·e)^{1/3}`. -/
theorem weight_interp {w a b c e : ℝ} (hw : 0 ≤ w) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (h : a ≤ (b * c * e) ^ (1 / 3 : ℝ)) :
    w * a ≤ (w * b * (w * c) * (w * e)) ^ (1 / 3 : ℝ) := by
  have h2 : w = (w ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw]
    norm_num
  have h3 : (w ^ (3 : ℕ)) ^ (1 / 3 : ℝ) * (b * c * e) ^ (1 / 3 : ℝ) =
      (w * b * (w * c) * (w * e)) ^ (1 / 3 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; ring
  calc w * a ≤ w * (b * c * e) ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left h hw
    _ = (w ^ (3 : ℕ)) ^ (1 / 3 : ℝ) * (b * c * e) ^ (1 / 3 : ℝ) := by rw [← h2]
    _ = (w * b * (w * c) * (w * e)) ^ (1 / 3 : ℝ) := h3

/-! ### The cited estimates of one group, as explicit hypotheses -/

/-- The estimates of rows §5 for one group, in the exact form in which the
cited results are used.  Each field is an **authorised external input**:

* `rowY` — rows §2: `‖Y‖²≪M x^{o(1)}` on the actual short rows;
* `count` — rows §5: at most `O(VU²C_0/e_s)` real samples;
* `mean` — 80:1672: `∫tr[F]≪Mx^{o(1)}/e_s`;
* `sixth` — 80:1672 with the primitive sixth trace of 80:1529 and the
  `e^5x^{o(1)}` pinching cost of 80:1668–1671:
  `∫tr[(LL^*)³]≪(W³e²M⁴+W²e³M⁶)x^{o(1)}/e_s`;
* `schatten` — 80:1672–1675: the Schatten interpolation
  `tr[FLL^*]≤[tr[(LL^*)³]tr[F]tr[F²]]^{1/3}` (Schatten Hölder and
  interpolation of `‖F‖_{3/2}`), for the actual `F` and `L`;
* the three nonnegativity fields are the positivity of the traces of the
  positive semidefinite matrices `F`, `F²` and `(LL^*)³`.

The fixed `x^{o(1)}` constants are absorbed by `η` in
`Target168ExtVRowsShell.row_contribution_le`; here they are taken to be one. -/
structure MovingRowEstimate {ι : Type*} {N : ℕ} (S : Finset ι) (X Y : ι → Fin N → ℂ)
    (L : Matrix (Fin N) (Fin N) ℂ) (C0 H V U W M e es : ℝ) : Prop where
  hV : 0 < V
  hU : 0 < U
  hC0 : 0 < C0
  hH : 0 < H
  hes : 0 < es
  hM : 0 ≤ M
  hW : 0 ≤ W
  he : 0 ≤ e
  rowY : ∀ σ ∈ S, rowNormSq (Y σ) ≤ M
  count : (S.card : ℝ) ≤ V * U ^ 2 * C0 / es
  mean : meanTrace S X C0 H V U ≤ M / es
  sixth : sixthTrace L H V U ≤ (W ^ 3 * e ^ 2 * M ^ 4 + W ^ 2 * e ^ 3 * M ^ 6) / es
  schatten : ((densityMat S X C0 H * L * L.conjTranspose).trace).re ≤
    (((L * L.conjTranspose) ^ 3).trace.re * (densityMat S X C0 H).trace.re *
      ((densityMat S X C0 H) ^ 2).trace.re) ^ (1 / 3 : ℝ)
  meanNonneg : 0 ≤ (densityMat S X C0 H).trace.re
  sixthNonneg : 0 ≤ ((L * L.conjTranspose) ^ 3).trace.re
  densityNonneg : 0 ≤ ((densityMat S X C0 H) ^ 2).trace.re

/-- rows §5 (80:1672–1676): the displayed intermediate bound for the samples of
one group. -/
theorem moving_row_intermediate {ι : Type*} {N : ℕ} (S : Finset ι) (X Y : ι → Fin N → ℂ)
    (L : Matrix (Fin N) (Fin N) ℂ) (C0 H V U W M e es : ℝ)
    (h : MovingRowEstimate S X Y L C0 H V U W M e es) :
    ∑ σ ∈ S, ‖rowInner L (X σ) (Y σ)‖ ≤
      Real.sqrt M * Real.sqrt (V * U ^ 2 * C0 / es) * Real.sqrt (C0 * V * U ^ 2) *
        ((W ^ 3 * e ^ 2 * M ^ 4 + W ^ 2 * e ^ 3 * M ^ 6) / es * (M / es) *
          densityTrace S X C0 H V U) ^ (1 / 6 : ℝ) := by
  set A := (W ^ 3 * e ^ 2 * M ^ 4 + W ^ 2 * e ^ 3 * M ^ 6) / es * (M / es) *
    densityTrace S X C0 H V U
  set T := sixthTrace L H V U * meanTrace S X C0 H V U * densityTrace S X C0 H V U
  have hV := h.hV
  have hU := h.hU
  have hC0 := h.hC0
  have hH := h.hH
  have hW := h.hW
  have he := h.he
  have hVU : 0 < V * U ^ 2 := mul_pos hV (sq_pos_of_pos hU)
  have hw : 0 ≤ H ^ 2 / (V * U ^ 2) := by positivity
  have hmix : mixedTrace S X L C0 H V U ≤ T ^ (1 / 3 : ℝ) :=
    weight_interp hw h.sixthNonneg h.meanNonneg h.densityNonneg h.schatten
  have h6n : 0 ≤ sixthTrace L H V U := mul_nonneg hw h.sixthNonneg
  have hmn : 0 ≤ meanTrace S X C0 H V U := mul_nonneg hw h.meanNonneg
  have hdn : 0 ≤ densityTrace S X C0 H V U := mul_nonneg hw h.densityNonneg
  have hA0 : 0 ≤ (W ^ 3 * e ^ 2 * M ^ 4 + W ^ 2 * e ^ 3 * M ^ 6) / es := by
    refine div_nonneg ?_ h.hes.le
    have h1 : 0 ≤ W ^ 3 * e ^ 2 * M ^ 4 := by positivity
    have h2 : 0 ≤ W ^ 2 * e ^ 3 * M ^ 6 := by positivity
    linarith
  have hB0 : 0 ≤ M / es := div_nonneg h.hM h.hes.le
  have hprod : T ≤ A :=
    mul_le_mul (mul_le_mul h.sixth h.mean hmn hA0) (le_refl _) hdn (mul_nonneg hA0 hB0)
  have hsub : T ^ (1 / 6 : ℝ) ≤ A ^ (1 / 6 : ℝ) :=
    Real.rpow_le_rpow (mul_nonneg (mul_nonneg h6n hmn) hdn) hprod (by norm_num)
  have hid : ∑ σ ∈ S, rowNormSq (starRow L (X σ)) =
      C0 * V * U ^ 2 * mixedTrace S X L C0 H V U :=
    sum_starRow_normSq_eq S X L C0 H V U
      (ne_of_gt (mul_pos h.hC0 (sq_pos_of_pos h.hH)))
      (ne_of_gt (mul_pos h.hV (sq_pos_of_pos h.hU)))
  have hpos : 0 ≤ C0 * V * U ^ 2 := by positivity
  have hstep : Real.sqrt (C0 * V * U ^ 2 * mixedTrace S X L C0 H V U) ≤
      Real.sqrt (C0 * V * U ^ 2) * T ^ (1 / 6 : ℝ) := by
    calc Real.sqrt (C0 * V * U ^ 2 * mixedTrace S X L C0 H V U)
        ≤ Real.sqrt (C0 * V * U ^ 2 * T ^ (1 / 3 : ℝ)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hmix hpos)
      _ = Real.sqrt (C0 * V * U ^ 2) * Real.sqrt (T ^ (1 / 3 : ℝ)) := by
          rw [Real.sqrt_mul hpos]
      _ = Real.sqrt (C0 * V * U ^ 2) * T ^ (1 / 6 : ℝ) := by
          rw [sqrt_rpow (mul_nonneg (mul_nonneg h6n hmn) hdn)]
          congr 1; congr 1; ring
  have hsum : ∑ σ ∈ S, ‖rowInner L (X σ) (Y σ)‖ ≤
      Real.sqrt M * (Real.sqrt (S.card : ℝ) *
        Real.sqrt (∑ σ ∈ S, rowNormSq (starRow L (X σ)))) := by
    calc ∑ σ ∈ S, ‖rowInner L (X σ) (Y σ)‖
        ≤ ∑ σ ∈ S, Real.sqrt (rowNormSq (starRow L (X σ))) * Real.sqrt (rowNormSq (Y σ)) :=
          Finset.sum_le_sum fun σ _ => rowInner_le L (X σ) (Y σ)
      _ ≤ ∑ σ ∈ S, Real.sqrt (rowNormSq (starRow L (X σ))) * Real.sqrt M := by
          refine Finset.sum_le_sum fun σ hσ => ?_
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h.rowY σ hσ)) (Real.sqrt_nonneg _)
      _ = Real.sqrt M * ∑ σ ∈ S, Real.sqrt (rowNormSq (starRow L (X σ))) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ Real.sqrt M * (Real.sqrt (S.card : ℝ) *
            Real.sqrt (∑ σ ∈ S, rowNormSq (starRow L (X σ)))) :=
          mul_le_mul_of_nonneg_left
            (sum_sqrt_le S _ fun σ _ => rowNormSq_nonneg (starRow L (X σ))) (Real.sqrt_nonneg M)
  have hcard : Real.sqrt (S.card : ℝ) ≤ Real.sqrt (V * U ^ 2 * C0 / es) :=
    Real.sqrt_le_sqrt h.count
  calc ∑ σ ∈ S, ‖rowInner L (X σ) (Y σ)‖
      ≤ Real.sqrt M * (Real.sqrt (S.card : ℝ) *
          Real.sqrt (∑ σ ∈ S, rowNormSq (starRow L (X σ)))) := hsum
    _ = Real.sqrt M * (Real.sqrt (S.card : ℝ) *
          Real.sqrt (C0 * V * U ^ 2 * mixedTrace S X L C0 H V U)) := by rw [hid]
    _ ≤ Real.sqrt M * (Real.sqrt (S.card : ℝ) *
          (Real.sqrt (C0 * V * U ^ 2) * T ^ (1 / 6 : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hstep (Real.sqrt_nonneg _)) (Real.sqrt_nonneg M)
    _ ≤ Real.sqrt M * (Real.sqrt (V * U ^ 2 * C0 / es) *
          (Real.sqrt (C0 * V * U ^ 2) * A ^ (1 / 6 : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hcard (mul_le_mul_of_nonneg_left hsub (Real.sqrt_nonneg _))
            (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by positivity) _))
            (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg M)
    _ = Real.sqrt M * Real.sqrt (V * U ^ 2 * C0 / es) * Real.sqrt (C0 * V * U ^ 2) *
          A ^ (1 / 6 : ℝ) := by ring

#print axioms rowInner_eq
#print axioms rowInner_le
#print axioms sum_sqrt_le
#print axioms rowNormSq_eq
#print axioms trace_vecMulVec_mul
#print axioms sum_starRow_normSq_eq
#print axioms sum_rpow_three_halves_le
#print axioms weight_interp
#print axioms moving_row_intermediate
end PrimeGap37.ExtVRows
end

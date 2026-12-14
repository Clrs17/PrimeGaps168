import Mathlib
import Target168SwitchFiveGeometry

 

noncomputable section

open MeasureTheory Set
open scoped Pointwise
open PrimeGap37.SwitchFive

namespace PrimeGap37.SwitchFiveIntegral

 

 
def fiveDensity (t : Fin 5 → ℝ) : ℝ := (∏ i : Fin 5, t i)⁻¹

 
def posOrthant : Set (Fin 5 → ℝ) := {t | ∀ i, 0 < t i}

theorem convex_posOrthant : Convex ℝ posOrthant := by
  intro x hx y hy a b ha hb hab i
  have hxi : 0 < x i := hx i
  have hyi : 0 < y i := hy i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with ha0 | ha'
  · have hb' : b = 1 := by linarith
    rw [← ha0, hb', zero_mul, one_mul, zero_add]
    exact hyi
  · have h1 : 0 ≤ b * y i := mul_nonneg hb hyi.le
    have h2 : 0 < a * x i := mul_pos ha' hxi
    linarith

theorem fiveDensity_pos (t : Fin 5 → ℝ) (ht : ∀ i, 0 < t i) : 0 < fiveDensity t := by
  unfold fiveDensity
  exact inv_pos.mpr (Finset.prod_pos fun i _ => ht i)

 
theorem log_fiveDensity_eq (t : Fin 5 → ℝ) (ht : ∀ i, 0 < t i) :
    Real.log (fiveDensity t) = -∑ i : Fin 5, Real.log (t i) := by
  unfold fiveDensity
  rw [Real.log_inv, Real.log_prod fun i _ => (ht i).ne']

 
theorem log_combo_le {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : a * Real.log x + b * Real.log y ≤ Real.log (a * x + b * y) := by
  rcases eq_or_lt_of_le ha with ha0 | ha'
  · have hb' : b = 1 := by linarith
    rw [← ha0, hb']
    simp only [zero_mul, one_mul, zero_add, le_rfl]
  · rcases eq_or_lt_of_le hb with hb0 | hb'
    · have ha'' : a = 1 := by linarith
      rw [← hb0, ha'']
      simp only [one_mul, zero_mul, add_zero, le_rfl]
    · by_cases hxy : x = y
      · subst hxy
        simp only [← add_mul, hab, one_mul, le_rfl]
      · have h := strictConcaveOn_log_Ioi.2 hx hy hxy ha' hb' hab
        simp only [smul_eq_mul] at h
        exact h.le

 
theorem convexOn_neg_log_coord (i : Fin 5) :
    ConvexOn ℝ posOrthant (fun t => -Real.log (t i)) := by
  refine ⟨convex_posOrthant, fun x hx y hy a b ha hb hab => ?_⟩
  have hlog := log_combo_le (hx i) (hy i) ha hb hab
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hlog ⊢
  linarith

 
theorem convexOn_log_fiveDensity :
    ConvexOn ℝ posOrthant (fun t => Real.log (fiveDensity t)) := by
  have hsum : ConvexOn ℝ posOrthant (fun t => -∑ i : Fin 5, Real.log (t i)) := by
    refine ⟨convex_posOrthant, fun x hx y hy a b ha hb hab => ?_⟩
    have hcoord : ∀ i : Fin 5, a * Real.log (x i) + b * Real.log (y i) ≤
        Real.log (a * x i + b * y i) := fun i => log_combo_le (hx i) (hy i) ha hb hab
    have hsum' : a * (∑ i, Real.log (x i)) + b * (∑ i, Real.log (y i)) ≤
        ∑ i, Real.log (a * x i + b * y i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => hcoord i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_neg]
    linarith
  refine hsum.congr ?_
  intro t ht
  exact (log_fiveDensity_eq t ht).symm

 
theorem convexOn_fiveDensity : ConvexOn ℝ posOrthant fiveDensity := by
  refine ⟨convex_posOrthant, fun x hx y hy a b ha hb hab => ?_⟩
  have hz : ∀ i, 0 < (a • x + b • y) i := convex_posOrthant hx hy ha hb hab
  have hlog := convexOn_log_fiveDensity.2 hx hy ha hb hab
  have hfx : 0 < fiveDensity x := fiveDensity_pos x hx
  have hfy : 0 < fiveDensity y := fiveDensity_pos y hy
  have hfz : 0 < fiveDensity (a • x + b • y) := fiveDensity_pos _ hz
  have h1 : fiveDensity (a • x + b • y) ≤
      Real.exp (a * Real.log (fiveDensity x) + b * Real.log (fiveDensity y)) := by
    rw [← Real.log_le_log_iff hfz
      (Real.exp_pos (a * Real.log (fiveDensity x) + b * Real.log (fiveDensity y))), Real.log_exp]
    exact hlog
  have h2 : Real.exp (a * Real.log (fiveDensity x) + b * Real.log (fiveDensity y)) =
      (fiveDensity x) ^ a * (fiveDensity y) ^ b := by
    rw [Real.exp_add]
    have e1 : Real.exp (a * Real.log (fiveDensity x)) = (fiveDensity x) ^ a := by
      rw [mul_comm, Real.rpow_def_of_pos hfx]
    have e2 : Real.exp (b * Real.log (fiveDensity y)) = (fiveDensity y) ^ b := by
      rw [mul_comm, Real.rpow_def_of_pos hfy]
    rw [e1, e2]
  have h3 : (fiveDensity x) ^ a * (fiveDensity y) ^ b ≤
      a * fiveDensity x + b * fiveDensity y :=
    Real.geom_mean_le_arith_mean2_weighted ha hb hfx.le hfy.le hab
  simp only [smul_eq_mul]
  linarith

 

 
def gapClosedSet (a : ℝ) : Set (Fin 4 → ℝ) := {d | GapClosed a d}

 
def gapOpenSet (a : ℝ) : Set (Fin 4 → ℝ) := {d | GapRegion a d}

theorem convex_gapClosedSet (a : ℝ) : Convex ℝ (gapClosedSet a) := by
  intro x hx y hy c d hc hd hcd
  have hx1 : ∀ j, 0 ≤ x j := hx.1
  have hy1 : ∀ j, 0 ≤ y j := hy.1
  have hx2 : gapLinear x ≤ 5 * a - 2 := hx.2
  have hy2 : gapLinear y ≤ 5 * a - 2 := hy.2
  refine ⟨fun j => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hc (hx1 j)) (mul_nonneg hd (hy1 j))
  · have hL : gapLinear (c • x + d • y) = c * gapLinear x + d * gapLinear y := by
      simp only [gapLinear, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hL]
    have h1 : c * gapLinear x ≤ c * (5 * a - 2) := mul_le_mul_of_nonneg_left hx2 hc
    have h2 : d * gapLinear y ≤ d * (5 * a - 2) := mul_le_mul_of_nonneg_left hy2 hd
    have h3 : c * (5 * a - 2) + d * (5 * a - 2) = 5 * a - 2 := by
      linear_combination (5 * a - 2) * hcd
    linarith

 
theorem gapToTimes_combo {c d : ℝ} (hcd : c + d = 1) (x y : Fin 4 → ℝ) :
    gapToTimes (c • x + d • y) = c • gapToTimes x + d • gapToTimes y := by
  ext i
  fin_cases i <;> simp [gapToTimes, cumGap] <;> linear_combination -(1 / 5) * hcd

 
theorem gapToTimes_pos {a : ℝ} (ha : 0 < 1 - 2 * a) {d : Fin 4 → ℝ} (hd : GapClosed a d)
    (i : Fin 5) : 0 < gapToTimes d i := by
  have h := times_ge a (gapToTimes d) ((fiveClosed_gapToTimes a d).mpr hd) i
  linarith

 
theorem convexOn_fiveDensity_gap {a : ℝ} (ha : 0 < 1 - 2 * a) :
    ConvexOn ℝ (gapClosedSet a) (fun d => fiveDensity (gapToTimes d)) := by
  refine ⟨convex_gapClosedSet a, fun x hx y hy c d hc hd hcd => ?_⟩
  have hconv := convexOn_fiveDensity.2 (gapToTimes_pos ha hx) (gapToTimes_pos ha hy) hc hd hcd
  change fiveDensity (gapToTimes (c • x + d • y)) ≤
    c • fiveDensity (gapToTimes x) + d • fiveDensity (gapToTimes y)
  rw [gapToTimes_combo hcd x y]
  exact hconv

 

 
theorem fiveDensity_le_bary {a : ℝ} (ha : 0 < 5 * a - 2) (ha' : 0 < 1 - 2 * a)
    {d : Fin 4 → ℝ} (hd : GapClosed a d) :
    fiveDensity (gapToTimes d) ≤
      ∑ i : Fin 5, bary a d i * fiveDensity (gapToTimes (vertex a i)) := by
  have hconv := (convexOn_fiveDensity_gap ha').map_sum_le
    (t := Finset.univ) (w := bary a d) (p := vertex a)
    (fun i _ => bary_nonneg a ha d hd i) (bary_sum a ha.ne' d)
    (fun i _ => vertex_mem a ha i)
  have hdecomp : ∑ i : Fin 5, bary a d i • vertex a i = d := by
    ext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact bary_decomp a ha.ne' d j
  rw [hdecomp] at hconv
  simpa only [smul_eq_mul] using hconv

 

theorem volume_translate {n : ℕ} (b : Fin n → ℝ) (s : Set (Fin n → ℝ)) :
    volume ((fun x => b + x) '' s) = volume s := by
  have h : (fun x => b + x) '' s = (fun x => (-b) + x) ⁻¹' s := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hy
      exact ⟨-b + y, hy, by abel⟩
  rw [h]
  exact measure_preimage_add volume (-b) s

 
theorem volume_affine_image {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (s : Set (Fin n → ℝ)) :
    volume ((fun x => b + Matrix.mulVec M x) '' s) = ENNReal.ofReal |M.det| * volume s := by
  have himg : (fun x => b + Matrix.mulVec M x) '' s =
      (fun y => b + y) '' ((fun x => Matrix.mulVec M x) '' s) := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Matrix.mulVec M x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [himg, volume_translate]
  have hlin : (fun x : Fin n → ℝ => Matrix.mulVec M x) = (Matrix.toLin' M) := rfl
  rw [hlin, volume.addHaar_image_linearMap, LinearMap.det_toLin']

 
theorem volume_null_of_subset_translate_ker {n : ℕ} (c : Fin n → ℝ)
    (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hne : LinearMap.ker L ≠ ⊤) {s : Set (Fin n → ℝ)}
    (hs : s ⊆ (fun x => c + x) '' (LinearMap.ker L : Set (Fin n → ℝ))) : volume s = 0 := by
  have hker : volume ((fun x => c + x) '' (LinearMap.ker L : Set (Fin n → ℝ))) = 0 := by
    rw [volume_translate]
    exact Measure.addHaar_submodule volume (LinearMap.ker L) hne
  exact measure_mono_null hs hker

 
theorem setIntegral_affine {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0)
    (b : Fin n → ℝ) (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) (f : (Fin n → ℝ) → ℝ) :
    (∫ y in (fun x => b + Matrix.mulVec M x) '' S, f y) =
      |M.det| * ∫ x in S, f (b + Matrix.mulVec M x) := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := (Matrix.toLin' M).toContinuousLinearMap
  have hderiv (x : Fin n → ℝ) (_hx : x ∈ S) :
      HasFDerivWithinAt (fun x => b + Matrix.mulVec M x) L S x :=
    (L.hasFDerivAt.const_add b).hasFDerivWithinAt
  have hinj : Set.InjOn (fun x => b + Matrix.mulVec M x) S := by
    intro x _ y _ hxy
    exact Matrix.mulVec_injective_of_det_ne_zero hM (add_left_cancel hxy)
  have hh := integral_image_eq_integral_abs_det_fderiv_smul
    (volume : Measure (Fin n → ℝ)) hS hderiv hinj f
  have hd : L.det = M.det := by
    change LinearMap.det (Matrix.toLin' M) = M.det
    exact LinearMap.det_toLin' M
  simpa only [hd, smul_eq_mul, integral_const_mul] using hh

 
theorem setIntegral_affine_measurePreserving {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : |M.det| = 1) (b : Fin n → ℝ) (S : Set (Fin n → ℝ)) (hS : MeasurableSet S)
    (f : (Fin n → ℝ) → ℝ) :
    (∫ y in (fun x => b + Matrix.mulVec M x) '' S, f y) = ∫ x in S, f (b + Matrix.mulVec M x) := by
  have hne : M.det ≠ 0 := by
    intro h
    rw [h, abs_zero] at hM
    norm_num at hM
  rw [setIntegral_affine M hne b S hS f, hM, one_mul]

 

 
def simplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

 
def sliceSet (n : ℕ) : Set (ℝ × (Fin n → ℝ)) :=
  {p | 0 ≤ p.1 ∧ (∀ j, 0 ≤ p.2 j) ∧ p.1 + ∑ j, p.2 j ≤ 1}

theorem measurableSet_simplex (n : ℕ) : MeasurableSet (simplex n) := by
  have h : simplex n = {x | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i ≤ 1} := by
    ext x
    simp [simplex]
  rw [h]
  refine MeasurableSet.inter ?_ ?_
  · have h2 : {x : Fin n → ℝ | ∀ i, 0 ≤ x i} = ⋂ i, {x | 0 ≤ x i} := by ext x; simp
    rw [h2]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  · exact measurableSet_le
      (continuous_finsetSum _ fun i _ => continuous_apply i).measurable measurable_const

theorem isClosed_simplex (n : ℕ) : IsClosed (simplex n) := by
  have h : simplex n = {x | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i ≤ 1} := by
    ext x
    simp [simplex]
  rw [h]
  refine IsClosed.inter ?_ ?_
  · have h2 : {x : Fin n → ℝ | ∀ i, 0 ≤ x i} = ⋂ i, {x | 0 ≤ x i} := by ext x; simp
    rw [h2]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  · exact isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const

theorem isCompact_simplex (n : ℕ) : IsCompact (simplex n) := by
  have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_simplex n) ?_
  intro x hx
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
  intro i
  refine ⟨hx.1 i, ?_⟩
  have hle : x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
  linarith [hx.2]

theorem measurableSet_sliceSet (n : ℕ) : MeasurableSet (sliceSet n) := by
  have h : sliceSet n = {p | 0 ≤ p.1} ∩ ({p | ∀ j, 0 ≤ p.2 j} ∩ {p | p.1 + ∑ j, p.2 j ≤ 1}) := by
    ext p
    simp [sliceSet]
  rw [h]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact measurableSet_le measurable_const measurable_fst
  · have h2 : {p : ℝ × (Fin n → ℝ) | ∀ j, 0 ≤ p.2 j} = ⋂ j, {p | 0 ≤ p.2 j} := by ext p; simp
    rw [h2]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le measurable_const ((measurable_pi_apply j).comp measurable_snd)
  · exact measurableSet_le (measurable_fst.add (continuous_finsetSum _ fun j _ =>
      (continuous_apply j).comp continuous_snd).measurable) measurable_const

theorem image_simplex (n : ℕ) :
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 '' simplex (n + 1) =
      sliceSet n := by
  ext ⟨t, y⟩
  simp only [Set.mem_image, simplex, sliceSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, hx⟩
    have ht : t = x 0 := (congr_arg Prod.fst hx).symm
    have hy : ∀ j : Fin n, y j = x j.succ := by
      intro j
      have h3 : x ((0 : Fin (n + 1)).succAbove j) = y j := congr_fun (congr_arg Prod.snd hx) j
      rw [Fin.zero_succAbove] at h3
      exact h3.symm
    refine ⟨?_, ?_, ?_⟩
    · rw [ht]; exact hx0 0
    · intro j; rw [hy j]; exact hx0 j.succ
    · rw [ht]
      simp_rw [hy]
      have hsum : ∑ i : Fin (n + 1), x i = x 0 + ∑ j : Fin n, x j.succ := Fin.sum_univ_succ x
      linarith
  · rintro ⟨ht0, hy0, hty⟩
    refine ⟨Fin.cons t y, ⟨?_, ?_⟩, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa [Fin.cons_zero] using ht0
      · intro j
        simpa [Fin.cons_succ] using hy0 j
    · have hsum : ∑ i : Fin (n + 1), Fin.cons (α := fun _ : Fin (n + 1) => ℝ) t y i =
          Fin.cons (α := fun _ : Fin (n + 1) => ℝ) t y 0 +
            ∑ j : Fin n, Fin.cons (α := fun _ : Fin (n + 1) => ℝ) t y j.succ :=
        Fin.sum_univ_succ (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) t y)
      simp only [Fin.cons_zero, Fin.cons_succ] at hsum
      linarith
    · refine Prod.ext ?_ ?_
      · change Fin.cons (α := fun _ : Fin (n + 1) => ℝ) t y 0 = t
        exact Fin.cons_zero (α := fun _ : Fin (n + 1) => ℝ) t y
      · ext j
        change Fin.cons (α := fun _ : Fin (n + 1) => ℝ) t y ((0 : Fin (n + 1)).succAbove j) = y j
        rw [Fin.zero_succAbove]
        exact Fin.cons_succ (α := fun _ : Fin (n + 1) => ℝ) t y j

theorem preimage_mk_sliceSet (n : ℕ) (t : ℝ) :
    Prod.mk t ⁻¹' sliceSet n =
      {y : Fin n → ℝ | 0 ≤ t ∧ (∀ j, 0 ≤ y j) ∧ ∑ j, y j ≤ 1 - t} := by
  ext y
  simp only [sliceSet, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    have h5 : t + ∑ j, y j ≤ 1 := h3
    have h6 : t + ∑ j, y j - t ≤ 1 - t := sub_le_sub_right h5 t
    rwa [add_sub_cancel_left] at h6
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    have h5 : ∑ j, y j ≤ 1 - t := h3
    calc t + ∑ j, y j ≤ t + (1 - t) := by linarith [h5]
      _ = 1 := by ring

theorem preimage_mk_sliceSet_eq_smul (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Prod.mk t ⁻¹' sliceSet n = (1 - t) • simplex n := by
  have hc : 0 ≤ 1 - t := by linarith
  rw [preimage_mk_sliceSet]
  ext y
  have hmem : y ∈ (1 - t) • simplex n ↔ ∃ w ∈ simplex n, (1 - t) • w = y :=
    Set.mem_image (fun w : Fin n → ℝ => (1 - t) • w) (simplex n) y
  simp only [Set.mem_ofPred_eq, hmem]
  constructor
  · rintro ⟨_, hy0, hy1⟩
    rcases eq_or_lt_of_le hc with hc0 | hcpos
    · have hyz : y = 0 := by
        ext j
        have hsum : ∑ i, y i = 0 :=
          le_antisymm (by linarith) (Finset.sum_nonneg fun i _ => hy0 i)
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hy0 i)).mp hsum j (Finset.mem_univ j)
      refine ⟨0, ⟨fun _ => le_rfl, by simp⟩, ?_⟩
      rw [hyz, ← hc0]
      simp
    · refine ⟨(1 - t)⁻¹ • y, ⟨fun j => ?_, ?_⟩, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr hcpos.le) (hy0 j)
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        calc (1 - t)⁻¹ * ∑ j, y j ≤ (1 - t)⁻¹ * (1 - t) :=
              mul_le_mul_of_nonneg_left hy1 (inv_nonneg.mpr hcpos.le)
          _ = 1 := inv_mul_cancel₀ hcpos.ne'
      · ext j
        simp only [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hcpos.ne']
  · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
    refine ⟨ht0, fun j => ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg hc (hw0 j)
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      calc (1 - t) * ∑ i, w i ≤ (1 - t) * 1 := by gcongr
        _ = 1 - t := mul_one _

theorem volume_sliceSet (n : ℕ) :
    volume (sliceSet n) = volume (simplex n) * ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
  rw [show (volume : Measure (ℝ × (Fin n → ℝ))) = volume.prod volume from rfl,
    Measure.prod_apply (measurableSet_sliceSet n)]
  have hfib : ∀ t : ℝ, volume (Prod.mk t ⁻¹' sliceSet n) =
      (Set.Icc (0 : ℝ) 1).indicator
        (fun t => volume (simplex n) * ENNReal.ofReal ((1 - t) ^ n)) t := by
    intro t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · have habs : |(1 - t) ^ n| = (1 - t) ^ n := by
        rw [abs_pow, abs_of_nonneg (by linarith [ht.2])]
      rw [Set.indicator_of_mem ht, preimage_mk_sliceSet_eq_smul n ht.1 ht.2,
        Measure.addHaar_smul, Module.finrank_fin_fun, habs, mul_comm]
    · rw [Set.indicator_of_notMem ht]
      have hemp : Prod.mk t ⁻¹' sliceSet n = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro y hy
        have hy' : 0 ≤ t ∧ (∀ j, 0 ≤ y j) ∧ t + ∑ j, y j ≤ 1 := by simpa [sliceSet] using hy
        have hsum : 0 ≤ ∑ j, y j := Finset.sum_nonneg fun j _ => hy'.2.1 j
        have hbad : t < 0 ∨ 1 < t := by
          rcases not_and_or.mp ht with h | h
          · exact Or.inl (not_le.mp h)
          · exact Or.inr (not_le.mp h)
        rcases hbad with h | h
        · linarith [hy'.1, h]
        · linarith [hy'.2.2, hsum, h]
      rw [hemp, measure_empty]
  simp_rw [hfib]
  rw [lintegral_indicator measurableSet_Icc]
  have hmeas : Measurable (fun t : ℝ => ENNReal.ofReal ((1 - t) ^ n)) := by fun_prop
  change ∫⁻ t in Set.Icc (0 : ℝ) 1, volume (simplex n) * ENNReal.ofReal ((1 - t) ^ n) = _
  rw [lintegral_const_mul (volume (simplex n)) hmeas]
  have hfi : Integrable (fun t : ℝ => (1 - t) ^ n) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ((continuous_pow n).comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
      isCompact_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun t => (1 - t) ^ n := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact pow_nonneg (by linarith [ht.2]) n
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hnn]
  have hval : ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) ^ n = 1 / ((n : ℝ) + 1) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_comp_sub_left (fun t => t ^ n) 1, integral_pow]
    rw [sub_zero, sub_self, one_pow, zero_pow (Nat.succ_ne_zero n)]
    ring
  rw [hval]

theorem volume_simplex_zero : volume (simplex 0) = 1 := by
  have h : simplex 0 = Set.univ := by
    ext x
    simp [simplex]
  have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ (fun _ => Set.univ) := by
    ext x
    simp
  rw [h, show (volume : Measure (Fin 0 → ℝ)) = Measure.pi (fun _ => (volume : Measure ℝ)) from rfl,
    huniv, Measure.pi_pi]
  simp

 
theorem volume_simplex (n : ℕ) : volume (simplex n) = ENNReal.ofReal (1 / (n.factorial : ℝ)) := by
  induction n with
  | zero =>
    rw [volume_simplex_zero]
    simp
  | succ n ih =>
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have himg : volume (simplex (n + 1)) = volume (sliceSet n) := by
      rw [← image_simplex n, MeasurableEquiv.image_eq_preimage_symm,
        hmp.symm.measure_preimage (measurableSet_simplex (n + 1)).nullMeasurableSet]
    rw [himg, volume_sliceSet, ih, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    rw [div_mul_div_comm]
    ring

 

 
def gapScale (a : ℝ) : Fin 4 → ℝ := fun j =>
  if j.val = 0 then (5 * a - 2) / 2
  else if j.val = 1 then (5 * a - 2) / 4
  else if j.val = 2 then (5 * a - 2) / 6
  else (5 * a - 2) / 3

 
def diagMat (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal (gapScale a)

theorem diagMat_det (a : ℝ) : (diagMat a).det = ∏ j : Fin 4, gapScale a j :=
  Matrix.det_diagonal

theorem diagMat_mulVec (a : ℝ) (x : Fin 4 → ℝ) (j : Fin 4) :
    (Matrix.mulVec (diagMat a) x) j = gapScale a j * x j := by
  simp only [diagMat, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    have hjk : j ≠ k := hk.symm
    simp [hjk]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem gapScale_zero (a : ℝ) : gapScale a 0 = (5 * a - 2) / 2 := by simp [gapScale]
theorem gapScale_one (a : ℝ) : gapScale a 1 = (5 * a - 2) / 4 := by simp [gapScale]
theorem gapScale_two (a : ℝ) : gapScale a 2 = (5 * a - 2) / 6 := by simp [gapScale]
theorem gapScale_three (a : ℝ) : gapScale a 3 = (5 * a - 2) / 3 := by simp [gapScale]

theorem prod_gapScale (a : ℝ) :
    ∏ j : Fin 4, gapScale a j = (5 * a - 2) ^ 4 / (2 * 4 * 6 * 3) := by
  rw [Fin.prod_univ_four, gapScale_zero, gapScale_one, gapScale_two, gapScale_three]
  ring

theorem gapLinear_diagMat (a : ℝ) (x : Fin 4 → ℝ) :
    gapLinear (Matrix.mulVec (diagMat a) x) = (5 * a - 2) * ∑ j : Fin 4, x j := by
  simp only [gapLinear, diagMat_mulVec, Fin.sum_univ_four,
    gapScale_zero, gapScale_one, gapScale_two, gapScale_three]
  ring

theorem sum_div_gapScale {a : ℝ} (ha : 5 * a - 2 ≠ 0) (d : Fin 4 → ℝ) :
    ∑ j : Fin 4, d j / gapScale a j = gapLinear d / (5 * a - 2) := by
  simp only [Fin.sum_univ_four, gapLinear, gapScale_zero, gapScale_one, gapScale_two,
    gapScale_three]
  field_simp

theorem isClosed_gapClosedSet (a : ℝ) : IsClosed (gapClosedSet a) := by
  have h : gapClosedSet a = {d | ∀ j, 0 ≤ d j} ∩ {d | gapLinear d ≤ 5 * a - 2} := by
    ext d
    simp [gapClosedSet, GapClosed]
  rw [h]
  refine IsClosed.inter ?_ ?_
  · have h2 : {d : Fin 4 → ℝ | ∀ j, 0 ≤ d j} = ⋂ j, {d | 0 ≤ d j} := by ext d; simp
    rw [h2]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  · have hcont : Continuous gapLinear := by
      unfold gapLinear
      continuity
    exact isClosed_le hcont continuous_const

theorem measurableSet_gapClosedSet (a : ℝ) : MeasurableSet (gapClosedSet a) :=
  (isClosed_gapClosedSet a).measurableSet

theorem isCompact_gapClosedSet {a : ℝ} (ha : 0 < 5 * a - 2) : IsCompact (gapClosedSet a) := by
  let M : Fin 4 → ℝ := fun _ => (5 * a - 2) / 2 + 1
  have hbox : IsCompact (Set.pi Set.univ (fun j : Fin 4 => Set.Icc (0 : ℝ) (M j))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_gapClosedSet a) ?_
  intro d hd
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
  intro j
  refine ⟨hd.1 j, ?_⟩
  change d j ≤ (5 * a - 2) / 2 + 1
  have hlin : gapLinear d ≤ 5 * a - 2 := hd.2
  have hd0 : 0 ≤ d 0 := hd.1 0
  have hd1 : 0 ≤ d 1 := hd.1 1
  have hd2 : 0 ≤ d 2 := hd.1 2
  have hd3 : 0 ≤ d 3 := hd.1 3
  simp only [gapLinear] at hlin
  fin_cases j <;> dsimp <;> linarith

 
theorem gapClosedSet_eq_image {a : ℝ} (ha : 0 < 5 * a - 2) :
    gapClosedSet a = (fun x => Matrix.mulVec (diagMat a) x) '' simplex 4 := by
  ext d
  simp only [gapClosedSet, GapClosed, simplex, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hd0, hlin⟩
    refine ⟨fun j => d j / gapScale a j, ⟨?_, ?_⟩, ?_⟩
    · intro j
      have hs : 0 < gapScale a j := by
        fin_cases j <;> simp [gapScale] <;> linarith
      exact div_nonneg (hd0 j) hs.le
    · rw [sum_div_gapScale ha.ne' d]
      exact (div_le_one ha).mpr hlin
    · ext j
      rw [diagMat_mulVec]
      have hs : gapScale a j ≠ 0 := by
        fin_cases j <;> simp [gapScale] <;> linarith
      field_simp
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    refine ⟨fun j => ?_, ?_⟩
    · rw [diagMat_mulVec]
      have hs : 0 ≤ gapScale a j := by
        fin_cases j <;> simp [gapScale] <;> linarith
      exact mul_nonneg hs (hx0 j)
    · rw [gapLinear_diagMat]
      have : (5 * a - 2) * ∑ j, x j ≤ (5 * a - 2) * 1 :=
        mul_le_mul_of_nonneg_left hx1 ha.le
      linarith

 
theorem volume_gapClosedSet {a : ℝ} (ha : 0 < 5 * a - 2) :
    volume (gapClosedSet a) = ENNReal.ofReal ((5 * a - 2) ^ 4 / (24 * 2 * 4 * 6 * 3)) := by
  rw [gapClosedSet_eq_image ha]
  have hlin : (fun x : Fin 4 → ℝ => Matrix.mulVec (diagMat a) x) = (Matrix.toLin' (diagMat a)) := rfl
  rw [hlin, volume.addHaar_image_linearMap, LinearMap.det_toLin', diagMat_det,
    prod_gapScale a, volume_simplex 4]
  have habs : |(5 * a - 2) ^ 4 / (2 * 4 * 6 * 3)| = (5 * a - 2) ^ 4 / (2 * 4 * 6 * 3) := by
    apply abs_of_nonneg
    positivity
  rw [habs, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

 
def gapToTimes4 (d : Fin 4 → ℝ) : Fin 4 → ℝ := fun i => gapToTimes d i.castSucc

 
def fiveClosed4 (a : ℝ) : Set (Fin 4 → ℝ) := gapToTimes4 '' gapClosedSet a

 
def fiveOpen4 (a : ℝ) : Set (Fin 4 → ℝ) := gapToTimes4 '' gapOpenSet a

 
def fiveTimesOf (x : Fin 4 → ℝ) : Fin 5 → ℝ := Fin.snoc x (1 - ∑ i : Fin 4, x i)

theorem fiveTimesOf_gapToTimes4 (d : Fin 4 → ℝ) : fiveTimesOf (gapToTimes4 d) = gapToTimes d := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp only [fiveTimesOf, gapToTimes4, Fin.snoc_last]
    have h : ∑ j : Fin 5, gapToTimes d j = 1 := gapToTimes_sum d
    rw [Fin.sum_univ_castSucc] at h
    linarith
  · intro j
    simp only [fiveTimesOf, gapToTimes4, Fin.snoc_castSucc]

 
def fiveVolume (a : ℝ) : ℝ := (5 * a - 2) ^ 4 / (5 * 24 * 2 * 4 * 6 * 3)

theorem fiveClosed4_eq_image (a : ℝ) :
    fiveClosed4 a = (fun x => (fun _ : Fin 4 => (1 / 5 : ℝ)) + Matrix.mulVec gapMat x) ''
      gapClosedSet a := by
  ext y
  constructor
  · intro hy
    obtain ⟨d, hd, rfl⟩ := hy
    refine ⟨d, hd, ?_⟩
    ext i
    exact (gapToTimes_eq_mat d i).symm
  · rintro ⟨d, hd, rfl⟩
    refine ⟨d, hd, ?_⟩
    ext i
    exact gapToTimes_eq_mat d i

theorem fiveOpen4_eq_image (a : ℝ) :
    fiveOpen4 a = (fun x => (fun _ : Fin 4 => (1 / 5 : ℝ)) + Matrix.mulVec gapMat x) ''
      gapOpenSet a := by
  ext y
  constructor
  · intro hy
    obtain ⟨d, hd, rfl⟩ := hy
    refine ⟨d, hd, ?_⟩
    ext i
    exact (gapToTimes_eq_mat d i).symm
  · rintro ⟨d, hd, rfl⟩
    refine ⟨d, hd, ?_⟩
    ext i
    exact gapToTimes_eq_mat d i

theorem volume_fiveClosed4 {a : ℝ} (ha : 0 < 5 * a - 2) :
    volume (fiveClosed4 a) = ENNReal.ofReal (fiveVolume a) := by
  rw [fiveClosed4_eq_image a, volume_affine_image, gapMat_det, volume_gapClosedSet ha]
  have habs : |(1 : ℝ) / 5| = 1 / 5 := by norm_num
  rw [habs, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold fiveVolume
  ring

theorem volume_gapClosedSet_toReal {a : ℝ} (ha : 0 < 5 * a - 2) :
    (volume (gapClosedSet a)).toReal = 5 * fiveVolume a := by
  rw [volume_gapClosedSet ha, ENNReal.toReal_ofReal (by positivity)]
  unfold fiveVolume
  ring

 

 
def stdBary (x : Fin 4 → ℝ) (i : Fin 5) : ℝ :=
  if i.val = 0 then 1 - ∑ j : Fin 4, x j
  else if i.val = 1 then x 0
  else if i.val = 2 then x 1
  else if i.val = 3 then x 2
  else x 3

theorem stdBary_zero (x : Fin 4 → ℝ) : stdBary x 0 = 1 - ∑ j : Fin 4, x j := by simp [stdBary]
theorem stdBary_one (x : Fin 4 → ℝ) : stdBary x 1 = x 0 := by simp [stdBary]
theorem stdBary_two (x : Fin 4 → ℝ) : stdBary x 2 = x 1 := by simp [stdBary]
theorem stdBary_three (x : Fin 4 → ℝ) : stdBary x 3 = x 2 := by simp [stdBary]
theorem stdBary_four (x : Fin 4 → ℝ) : stdBary x 4 = x 3 := by simp [stdBary]

theorem stdBary_sum (x : Fin 4 → ℝ) : ∑ i : Fin 5, stdBary x i = 1 := by
  rw [Fin.sum_univ_five, stdBary_zero, stdBary_one, stdBary_two, stdBary_three, stdBary_four]
  simp only [Fin.sum_univ_four]
  ring

theorem stdBary_succ (j : Fin 4) (y : Fin 4 → ℝ) : stdBary y j.succ = y j := by
  fin_cases j <;> simp [stdBary]

theorem continuous_stdBary (i : Fin 5) : Continuous (fun x : Fin 4 → ℝ => stdBary x i) := by
  fin_cases i <;> simp only [stdBary] <;> continuity

theorem integrableOn_stdBary (i : Fin 5) : IntegrableOn (fun x => stdBary x i) (simplex 4) volume :=
  (continuous_stdBary i).continuousOn.integrableOn_compact (isCompact_simplex 4)

 
def barySwapMat (j : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i k => if i = j then -1 else if i = k then 1 else 0

def barySwapB (j : Fin 4) : Fin 4 → ℝ := fun i => if i = j then 1 else 0

 
def barySwap (j : Fin 4) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => if i = j then 1 - ∑ k : Fin 4, x k else x i

theorem sum_ite_eq_fin {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    ∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * x k = x i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    have hik : i ≠ k := hk.symm
    simp [hik]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem barySwap_eq_affine (j : Fin 4) (x : Fin 4 → ℝ) :
    barySwap j x = barySwapB j + Matrix.mulVec (barySwapMat j) x := by
  ext i
  simp only [barySwap, barySwapB, barySwapMat, Pi.add_apply, Matrix.mulVec, dotProduct]
  by_cases h : i = j
  · subst h
    simp only [ite_true, neg_one_mul, Finset.sum_neg_distrib]
    ring
  · simp only [h, ↓reduceIte]
    have hs : ∑ k : Fin 4, (if i = k then (1 : ℝ) else 0) * x k = x i := sum_ite_eq_fin i x
    rw [hs]
    ring

theorem barySwapMat_det (j : Fin 4) : (barySwapMat j).det = -1 := by
  fin_cases j <;>
    (rw [Matrix.det_succ_row_zero];
     simp [Fin.sum_univ_four, Matrix.det_fin_three, barySwapMat, Fin.succAbove])

theorem barySwap_sum (j : Fin 4) (x : Fin 4 → ℝ) :
    ∑ i : Fin 4, barySwap j x i = 1 - x j := by
  have h : ∑ i : Fin 4, barySwap j x i =
      barySwap j x j + ∑ i ∈ Finset.univ.erase j, barySwap j x i :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  rw [h]
  have hj : barySwap j x j = 1 - ∑ k : Fin 4, x k := by simp [barySwap]
  have hrest : ∑ i ∈ Finset.univ.erase j, barySwap j x i = ∑ i ∈ Finset.univ.erase j, x i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    simp [barySwap, hij]
  have herase : ∑ i ∈ Finset.univ.erase j, x i = (∑ i, x i) - x j := by
    have := Finset.sum_erase_add (Finset.univ : Finset (Fin 4)) x (Finset.mem_univ j)
    linarith
  rw [hj, hrest, herase]
  ring

theorem barySwap_mem (j : Fin 4) {x : Fin 4 → ℝ} (hx : x ∈ simplex 4) :
    barySwap j x ∈ simplex 4 := by
  refine ⟨fun i => ?_, ?_⟩
  · by_cases hij : i = j
    · simp only [barySwap, hij, ↓reduceIte]
      linarith [hx.2]
    · simp only [barySwap, hij, ↓reduceIte]
      exact hx.1 i
  · rw [barySwap_sum]
    linarith [hx.1 j]

theorem barySwap_apply (j : Fin 4) (x : Fin 4 → ℝ) (i : Fin 4) :
    barySwap j x i = if i = j then 1 - ∑ k : Fin 4, x k else x i := rfl

theorem barySwap_invol (j : Fin 4) (x : Fin 4 → ℝ) : barySwap j (barySwap j x) = x := by
  ext i
  rw [barySwap_apply]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
    rw [barySwap_sum]
    ring
  · simp only [hij, ↓reduceIte]
    rw [barySwap_apply]
    simp only [hij, ↓reduceIte]

theorem barySwap_image (j : Fin 4) : barySwap j '' simplex 4 = simplex 4 := by
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact barySwap_mem j hx
  · intro hy
    refine ⟨barySwap j y, barySwap_mem j hy, barySwap_invol j y⟩

theorem stdBary_barySwap_succ (j : Fin 4) (x : Fin 4 → ℝ) :
    stdBary (barySwap j x) j.succ = stdBary x 0 := by
  rw [stdBary_succ, stdBary_zero]
  simp [barySwap]

theorem stdBary_barySwap_zero (j : Fin 4) (x : Fin 4 → ℝ) :
    stdBary (barySwap j x) 0 = stdBary x j.succ := by
  rw [stdBary_zero, barySwap_sum, stdBary_succ]
  ring

theorem integral_stdBary_succ (j : Fin 4) :
    (∫ x in simplex 4, stdBary x j.succ) = ∫ x in simplex 4, stdBary x 0 := by
  have hmp : |(barySwapMat j).det| = 1 := by
    rw [barySwapMat_det]
    norm_num
  have haff : barySwap j = fun x => barySwapB j + Matrix.mulVec (barySwapMat j) x :=
    funext (barySwap_eq_affine j)
  calc (∫ x in simplex 4, stdBary x j.succ)
      = ∫ x in barySwap j '' simplex 4, stdBary x j.succ := by rw [barySwap_image j]
    _ = ∫ x in simplex 4, stdBary (barySwapB j + Matrix.mulVec (barySwapMat j) x) j.succ := by
        rw [haff, setIntegral_affine_measurePreserving (barySwapMat j) hmp (barySwapB j)
          (simplex 4) (measurableSet_simplex 4) (fun x => stdBary x j.succ)]
    _ = ∫ x in simplex 4, stdBary (barySwap j x) j.succ :=
        setIntegral_congr_fun (measurableSet_simplex 4) fun x _ => by
          rw [← barySwap_eq_affine j x]
    _ = ∫ x in simplex 4, stdBary x 0 :=
        setIntegral_congr_fun (measurableSet_simplex 4) fun x _ => stdBary_barySwap_succ j x

theorem integral_stdBary_eq (i : Fin 5) :
    (∫ x in simplex 4, stdBary x i) = 1 / 120 := by
  have hall : ∀ j : Fin 4, (∫ x in simplex 4, stdBary x j.succ) = ∫ x in simplex 4, stdBary x 0 :=
    integral_stdBary_succ
  have h1 : (∫ x in simplex 4, stdBary x 1) = ∫ x in simplex 4, stdBary x 0 := hall 0
  have h2 : (∫ x in simplex 4, stdBary x 2) = ∫ x in simplex 4, stdBary x 0 := hall 1
  have h3 : (∫ x in simplex 4, stdBary x 3) = ∫ x in simplex 4, stdBary x 0 := hall 2
  have h4 : (∫ x in simplex 4, stdBary x 4) = ∫ x in simplex 4, stdBary x 0 := hall 3
  have hsum : (∑ k : Fin 5, ∫ x in simplex 4, stdBary x k) = 1 / 24 := by
    have hint : (∑ k : Fin 5, ∫ x in simplex 4, stdBary x k) =
        ∫ x in simplex 4, ∑ k : Fin 5, stdBary x k :=
      (integral_finsetSum Finset.univ (fun k _ => integrableOn_stdBary k)).symm
    rw [hint]
    simp_rw [stdBary_sum]
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, volume_simplex 4]
    have h24 : (0 : ℝ) ≤ 1 / (Nat.factorial 4 : ℝ) := by norm_num
    rw [ENNReal.toReal_ofReal h24]
    norm_num
  rw [Fin.sum_univ_five] at hsum
  have hI0 : (∫ x in simplex 4, stdBary x 0) = 1 / 120 := by linarith
  have hI1 : (∫ x in simplex 4, stdBary x 1) = 1 / 120 := by linarith
  have hI2 : (∫ x in simplex 4, stdBary x 2) = 1 / 120 := by linarith
  have hI3 : (∫ x in simplex 4, stdBary x 3) = 1 / 120 := by linarith
  have hI4 : (∫ x in simplex 4, stdBary x 4) = 1 / 120 := by linarith
  fin_cases i
  · exact hI0
  · exact hI1
  · exact hI2
  · exact hI3
  · exact hI4

theorem continuous_bary (a : ℝ) (i : Fin 5) : Continuous (fun d : Fin 4 → ℝ => bary a d i) := by
  fin_cases i <;> simp only [bary, gapLinear] <;> continuity

theorem integrableOn_bary {a : ℝ} (ha : 0 < 5 * a - 2) (i : Fin 5) :
    IntegrableOn (fun d => bary a d i) (gapClosedSet a) volume :=
  (continuous_bary a i).continuousOn.integrableOn_compact (isCompact_gapClosedSet ha)

theorem bary_diagMat {a : ℝ} (ha : 5 * a - 2 ≠ 0) (x : Fin 4 → ℝ) (i : Fin 5) :
    bary a (Matrix.mulVec (diagMat a) x) i = stdBary x i := by
  fin_cases i <;>
    simp [bary, stdBary, diagMat_mulVec, gapLinear_diagMat, gapScale] <;>
    field_simp

 
theorem integral_bary_gap {a : ℝ} (ha : 0 < 5 * a - 2) (i : Fin 5) :
    (∫ d in gapClosedSet a, bary a d i) = fiveVolume a := by
  rw [gapClosedSet_eq_image ha]
  have hne : (diagMat a).det ≠ 0 := by
    rw [diagMat_det, prod_gapScale a]
    have : (5 * a - 2) ^ 4 / (2 * 4 * 6 * 3) ≠ 0 := by positivity
    exact this
  have haff : (fun x : Fin 4 → ℝ => Matrix.mulVec (diagMat a) x) =
      (fun x => (0 : Fin 4 → ℝ) + Matrix.mulVec (diagMat a) x) := by
    ext x i
    simp
  rw [haff, setIntegral_affine (diagMat a) hne 0 (simplex 4) (measurableSet_simplex 4)
    (fun d => bary a d i)]
  have hcongr : (∫ x in simplex 4, bary a ((0 : Fin 4 → ℝ) + Matrix.mulVec (diagMat a) x) i) =
      ∫ x in simplex 4, stdBary x i :=
    setIntegral_congr_fun (measurableSet_simplex 4) fun x _ => by
      simp only [zero_add]
      exact bary_diagMat ha.ne' x i
  rw [hcongr, integral_stdBary_eq i, diagMat_det, prod_gapScale a]
  have habs : |(5 * a - 2) ^ 4 / (2 * 4 * 6 * 3)| = (5 * a - 2) ^ 4 / (2 * 4 * 6 * 3) := by
    apply abs_of_nonneg
    positivity
  rw [habs]
  unfold fiveVolume
  ring

 
theorem integral_bary_original {a : ℝ} (ha : 0 < 5 * a - 2) (i : Fin 5) :
    (∫ d in gapClosedSet a, bary a d i * |gapMat.det|) = fiveVolume a / 5 := by
  rw [integral_mul_const, integral_bary_gap ha i, gapMat_det_abs]
  ring

 

theorem continuous_gapToTimes (i : Fin 5) : Continuous (fun d : Fin 4 → ℝ => gapToTimes d i) := by
  fin_cases i <;> simp only [gapToTimes, cumGap] <;> continuity

theorem continuousOn_fiveDensity_gap {a : ℝ} (ha : 0 < 1 - 2 * a) :
    ContinuousOn (fun d => fiveDensity (gapToTimes d)) (gapClosedSet a) := by
  intro d hd
  have hcont : Continuous (fun d : Fin 4 → ℝ => ∏ i : Fin 5, gapToTimes d i) :=
    continuous_finsetProd _ fun i _ => continuous_gapToTimes i
  have hne : (∏ i : Fin 5, gapToTimes d i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (gapToTimes_pos ha hd i).ne'
  exact (hcont.continuousAt.inv₀ hne).continuousWithinAt

theorem integrableOn_fiveDensity_gap {a : ℝ} (ha : 0 < 5 * a - 2) (ha' : 0 < 1 - 2 * a) :
    IntegrableOn (fun d => fiveDensity (gapToTimes d)) (gapClosedSet a) volume :=
  (continuousOn_fiveDensity_gap ha').integrableOn_compact (isCompact_gapClosedSet ha)

 
def fiveMass (a : ℝ) : ℝ := ∫ x in fiveClosed4 a, fiveDensity (fiveTimesOf x)

 
def fiveMassOpen (a : ℝ) : ℝ := ∫ x in fiveOpen4 a, fiveDensity (fiveTimesOf x)

theorem fiveMass_eq_gap {a : ℝ} (_ha : 0 < 5 * a - 2) :
    fiveMass a = |gapMat.det| * ∫ d in gapClosedSet a, fiveDensity (gapToTimes d) := by
  unfold fiveMass
  have hne : gapMat.det ≠ 0 := by rw [gapMat_det]; norm_num
  rw [fiveClosed4_eq_image a,
    setIntegral_affine gapMat hne (fun _ : Fin 4 => (1 / 5 : ℝ)) (gapClosedSet a)
      (measurableSet_gapClosedSet a) (fun x => fiveDensity (fiveTimesOf x))]
  congr 1
  have hcongr : (∫ d in gapClosedSet a,
      fiveDensity (fiveTimesOf ((fun _ : Fin 4 => (1 / 5 : ℝ)) + Matrix.mulVec gapMat d))) =
      ∫ d in gapClosedSet a, fiveDensity (gapToTimes d) :=
    setIntegral_congr_fun (measurableSet_gapClosedSet a) fun d _ => by
      have h4 : (fun _ : Fin 4 => (1 / 5 : ℝ)) + Matrix.mulVec gapMat d = gapToTimes4 d := by
        ext i
        exact (gapToTimes_eq_mat d i).symm
      rw [h4, fiveTimesOf_gapToTimes4]
  exact hcongr

 
theorem fiveMass_le {a : ℝ} (ha : 0 < 5 * a - 2) (ha' : 0 < 1 - 2 * a) :
    fiveMass a ≤ fiveVolume a * (∑ i : Fin 5, fiveDensity (gapToTimes (vertex a i))) / 5 := by
  have hint1 : IntegrableOn (fun d => fiveDensity (gapToTimes d)) (gapClosedSet a) volume :=
    integrableOn_fiveDensity_gap ha ha'
  have hcont2 : Continuous (fun d : Fin 4 → ℝ =>
      ∑ i : Fin 5, bary a d i * fiveDensity (gapToTimes (vertex a i))) :=
    continuous_finsetSum _ fun i _ => (continuous_bary a i).mul continuous_const
  have hint2 : IntegrableOn (fun d => ∑ i : Fin 5, bary a d i * fiveDensity (gapToTimes (vertex a i)))
      (gapClosedSet a) volume :=
    hcont2.continuousOn.integrableOn_compact (isCompact_gapClosedSet ha)
  have hmono : (∫ d in gapClosedSet a, fiveDensity (gapToTimes d)) ≤
      ∫ d in gapClosedSet a, ∑ i : Fin 5, bary a d i * fiveDensity (gapToTimes (vertex a i)) := by
    refine integral_mono_ae hint1 hint2 ?_
    filter_upwards [ae_restrict_mem (measurableSet_gapClosedSet a)] with d hd
    exact fiveDensity_le_bary ha ha' hd
  have h2 : (∫ d in gapClosedSet a, ∑ i : Fin 5, bary a d i * fiveDensity (gapToTimes (vertex a i))) =
      (∑ i : Fin 5, fiveDensity (gapToTimes (vertex a i))) * fiveVolume a := by
    have hint3 : (∫ d in gapClosedSet a,
        ∑ i : Fin 5, bary a d i * fiveDensity (gapToTimes (vertex a i))) =
        ∑ i : Fin 5, ∫ d in gapClosedSet a, bary a d i * fiveDensity (gapToTimes (vertex a i)) :=
      integral_finsetSum Finset.univ
        (f := fun i d => bary a d i * fiveDensity (gapToTimes (vertex a i)))
        (fun i _ => (integrableOn_bary ha i).mul_const _)
    rw [hint3]
    have h4 : (∑ i : Fin 5, ∫ d in gapClosedSet a, bary a d i * fiveDensity (gapToTimes (vertex a i))) =
        ∑ i : Fin 5, fiveDensity (gapToTimes (vertex a i)) * fiveVolume a := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_mul_const, integral_bary_gap ha i]
      ring
    rw [h4, ← Finset.sum_mul]
  calc fiveMass a
      = |gapMat.det| * ∫ d in gapClosedSet a, fiveDensity (gapToTimes d) := fiveMass_eq_gap ha
    _ ≤ |gapMat.det| * ∫ d in gapClosedSet a,
          ∑ i : Fin 5, bary a d i * fiveDensity (gapToTimes (vertex a i)) :=
        mul_le_mul_of_nonneg_left hmono (abs_nonneg _)
    _ = |gapMat.det| * ((∑ i : Fin 5, fiveDensity (gapToTimes (vertex a i))) * fiveVolume a) := by
        rw [h2]
    _ = fiveVolume a * (∑ i : Fin 5, fiveDensity (gapToTimes (vertex a i))) / 5 := by
        rw [gapMat_det_abs]
        ring

 

def gapLinearLM : (Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun := gapLinear
  map_add' x y := by
    change gapLinear (x + y) = gapLinear x + gapLinear y
    simp only [gapLinear, Pi.add_apply]
    ring
  map_smul' c x := by
    change gapLinear (c • x) = c * gapLinear x
    simp only [gapLinear, Pi.smul_apply, smul_eq_mul]
    ring

theorem gapLinearLM_apply (d : Fin 4 → ℝ) : gapLinearLM d = gapLinear d := rfl

theorem gapLinearLM_ker_ne_top : LinearMap.ker gapLinearLM ≠ ⊤ := by
  intro h
  have hmem : (Pi.single (0 : Fin 4) (1 : ℝ)) ∈ LinearMap.ker gapLinearLM := by
    rw [h]; trivial
  have hval : gapLinearLM (Pi.single (0 : Fin 4) (1 : ℝ)) = 0 := hmem
  change gapLinear (Pi.single (0 : Fin 4) (1 : ℝ)) = 0 at hval
  simp [gapLinear] at hval

theorem volume_gapLinear_eq_zero (a : ℝ) :
    volume {d : Fin 4 → ℝ | gapLinear d = 5 * a - 2} = 0 := by
  let c : Fin 4 → ℝ := Pi.single 0 ((5 * a - 2) / 2)
  have hc : gapLinear c = 5 * a - 2 := by
    simp [gapLinear, c]
    ring
  refine volume_null_of_subset_translate_ker c gapLinearLM gapLinearLM_ker_ne_top ?_
  intro d hd
  have hd' : gapLinear d = 5 * a - 2 := hd
  refine ⟨d - c, ?_, by abel⟩
  have hk : gapLinearLM (d - c) = 0 := by
    rw [map_sub, gapLinearLM_apply, gapLinearLM_apply, hd', hc, sub_self]
  exact hk

 
theorem gapOpenSet_ae_eq_gapClosedSet (a : ℝ) :
    gapOpenSet a =ᵐ[volume] gapClosedSet a := by
  rw [MeasureTheory.ae_eq_set]
  refine ⟨?_, ?_⟩
  · refine measure_mono_null ?_ measure_empty
    intro d hd
    have hd1 : GapRegion a d := hd.1
    have hd2 : d ∉ gapClosedSet a := hd.2
    exact hd2 ⟨hd1.1, hd1.2.le⟩
  · refine measure_mono_null ?_ (volume_gapLinear_eq_zero a)
    intro d hd
    have hd1 : GapClosed a d := hd.1
    have hd2 : d ∉ gapOpenSet a := hd.2
    have hn : ¬ GapRegion a d := fun h => hd2 h
    have hlt : ¬ gapLinear d < 5 * a - 2 := fun h => hn ⟨hd1.1, h⟩
    exact le_antisymm hd1.2 (not_lt.mp hlt)

theorem fiveOpen4_ae_eq_fiveClosed4 (a : ℝ) :
    fiveOpen4 a =ᵐ[volume] fiveClosed4 a := by
  rw [MeasureTheory.ae_eq_set]
  have hnull : volume (gapClosedSet a \ gapOpenSet a) = 0 :=
    (MeasureTheory.ae_eq_set.mp (gapOpenSet_ae_eq_gapClosedSet a)).2
  refine ⟨?_, ?_⟩
  · refine measure_mono_null ?_ measure_empty
    intro y hy
    have hy1 : y ∈ fiveOpen4 a := hy.1
    have hy2 : y ∉ fiveClosed4 a := hy.2
    obtain ⟨d, hd, rfl⟩ := hy1
    exact hy2 ⟨d, ⟨hd.1, hd.2.le⟩, rfl⟩
  · have hsub : fiveClosed4 a \ fiveOpen4 a ⊆
        (fun x => (fun _ : Fin 4 => (1 / 5 : ℝ)) + Matrix.mulVec gapMat x) ''
          (gapClosedSet a \ gapOpenSet a) := by
      intro y hy
      rw [fiveClosed4_eq_image a, fiveOpen4_eq_image a] at hy
      obtain ⟨d, hd, rfl⟩ := hy.1
      refine ⟨d, ⟨hd, fun hdopen => hy.2 ⟨d, hdopen, rfl⟩⟩, rfl⟩
    have hvol : volume ((fun x => (fun _ : Fin 4 => (1 / 5 : ℝ)) + Matrix.mulVec gapMat x) ''
        (gapClosedSet a \ gapOpenSet a)) = 0 := by
      rw [volume_affine_image, hnull, mul_zero]
    exact measure_mono_null hsub hvol

 
theorem fiveMassOpen_eq {a : ℝ} (_ha : 0 < 5 * a - 2) : fiveMassOpen a = fiveMass a := by
  unfold fiveMassOpen fiveMass
  exact setIntegral_congr_set (fiveOpen4_ae_eq_fiveClosed4 a)

theorem fiveMassOpen_le {a : ℝ} (ha : 0 < 5 * a - 2) (ha' : 0 < 1 - 2 * a) :
    fiveMassOpen a ≤ fiveVolume a * (∑ i : Fin 5, fiveDensity (gapToTimes (vertex a i))) / 5 := by
  rw [fiveMassOpen_eq ha]
  exact fiveMass_le ha ha'

 

 
theorem fiveVolume_a₁ : fiveVolume a₁ = 85683 / 640000000000000 := by
  unfold fiveVolume a₁
  norm_num

 
theorem fiveVolume_a₂ : fiveVolume a₂ = 1 / 1132462080 := by
  unfold fiveVolume a₂
  norm_num

theorem fiveMass_le_a₁ :
    fiveMass a₁ ≤ fiveVolume a₁ * (∑ i : Fin 5, fiveDensity (gapToTimes (vertex a₁ i))) / 5 :=
  fiveMass_le params.1 params.2.2.1

theorem fiveMass_le_a₂ :
    fiveMass a₂ ≤ fiveVolume a₂ * (∑ i : Fin 5, fiveDensity (gapToTimes (vertex a₂ i))) / 5 :=
  fiveMass_le params.2.1 params.2.2.2

theorem fiveMassOpen_le_a₁ :
    fiveMassOpen a₁ ≤ fiveVolume a₁ * (∑ i : Fin 5, fiveDensity (gapToTimes (vertex a₁ i))) / 5 :=
  fiveMassOpen_le params.1 params.2.2.1

theorem fiveMassOpen_le_a₂ :
    fiveMassOpen a₂ ≤ fiveVolume a₂ * (∑ i : Fin 5, fiveDensity (gapToTimes (vertex a₂ i))) / 5 :=
  fiveMassOpen_le params.2.1 params.2.2.2

#print axioms convexOn_log_fiveDensity
#print axioms convexOn_fiveDensity
#print axioms convexOn_fiveDensity_gap
#print axioms fiveDensity_le_bary
#print axioms volume_simplex
#print axioms volume_gapClosedSet
#print axioms volume_fiveClosed4
#print axioms integral_stdBary_eq
#print axioms integral_bary_gap
#print axioms integral_bary_original
#print axioms fiveMass_eq_gap
#print axioms fiveMass_le
#print axioms gapOpenSet_ae_eq_gapClosedSet
#print axioms fiveMassOpen_eq
#print axioms fiveVolume_a₁
#print axioms fiveVolume_a₂
#print axioms fiveMass_le_a₁
#print axioms fiveMass_le_a₂
#print axioms fiveMassOpen_le_a₁
#print axioms fiveMassOpen_le_a₂

end PrimeGap37.SwitchFiveIntegral

import Target168GateAuditMoments
section


/-! target168_gateaudit_price.md §5. Affine changes for the actual
N-point simplices, including the zero determinant case. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)

abbrev vertices (n : ℕ) := Fin (n+1) → cube (n+1)
def normalized (z : vertices n) := ∀ i, (∑ j, z i j) = 1
def origin (z : vertices n) : cube n := fun j => z (Fin.last n) j.castSucc
def frame (z : vertices n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun j i => z i.castSucc j.castSucc - origin z j)
def chart (z : vertices n) (y : cube n) : cube n :=
  fun j => average (finish y) z j.castSucc
def shell (z : vertices n) := chart z '' standard n
def jac (z : vertices n) := |(frame z).det|

theorem average_unit {z : vertices n} (hz : normalized z) (y : cube n) :
    (∑ i, average (finish y) z i) = 1 := by
  unfold normalized at hz
  unfold average
  rw [sum_comm]
  simp_rw [←mul_sum,hz,mul_one,finish_sum]

theorem finish_chart {z : vertices n} (hz : normalized z) (y : cube n) :
    finish (chart z y) = average (finish y) z :=
  finish_completion (average_unit hz y) (fun _ => rfl)

theorem chart_affine (z : vertices n) : chart z = fun y => origin z + (frame z).mulVec y := by
  funext y j
  rw [chart,average,Fin.sum_univ_castSucc,Pi.add_apply,Matrix.mulVec_apply_eq_sum]
  simp only [finish,append,residual,Fin.snoc_last,Fin.snoc_castSucc,frame,Matrix.of_apply,
    sub_mul,sum_sub_distrib,←mul_sum,origin]
  have he (i : Fin n) : z i.castSucc j.castSucc * y i = y i * z i.castSucc j.castSucc := mul_comm _ _
  simp_rw [he]
  ring

theorem chart_cont (z : vertices n) : Continuous (chart z) := by
  unfold chart average
  apply continuous_pi
  intro j
  exact continuous_finsetSum _ (fun i _ =>
    ((continuous_apply i).comp (finish_cont n)).mul continuous_const)

theorem shell_compact (z : vertices n) : IsCompact (shell z) :=
  (isCompact_simplex n).image (chart_cont z)

theorem shell_volume (z : vertices n) :
    volume (shell z) = ENNReal.ofReal (jac z) * volume (standard n) := by
  rw [shell,chart_affine]
  exact SwitchFiveIntegral.volume_affine_image _ _ _

theorem shell_real (z : vertices n) : volume.real (shell z) = jac z * normVol n := by
  rw [measureReal_def,shell_volume,volume_simplex,ENNReal.toReal_mul,normVol,
    ENNReal.toReal_ofReal (by exact abs_nonneg _),ENNReal.toReal_ofReal (by positivity)]

theorem shell_integral (z : vertices n) (F : cube n → ℝ) :
    (∫ y in shell z, F y) = jac z * (∫ x in standard n, F (chart z x)) := by
  by_cases hd : (frame z).det = 0
  · have hc : jac z = 0 := by rw [jac,hd,abs_zero]
    have he : volume (shell z) = 0 := by rw [shell_volume,hc,ENNReal.ofReal_zero,zero_mul]
    rw [Measure.restrict_eq_zero.mpr he,integral_zero_measure,hc,zero_mul]
  rw [shell,chart_affine]
  exact setIntegral_affine (frame z) hd (origin z) (standard n) (measurableSet_simplex n) F

theorem standard_real (n : ℕ) : volume.real (standard n) = normVol n := by
  rw [measureReal_def,volume_simplex,normVol,ENNReal.toReal_ofReal (by positivity)]

#print axioms average_unit
#print axioms finish_chart
#print axioms chart_affine
#print axioms chart_cont
#print axioms shell_compact
#print axioms shell_volume
#print axioms shell_real
#print axioms shell_integral
#print axioms standard_real
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §5. The actual diagonal density is
unchanged by extension by zero. One-sided union bounds do not require
disjointness of the cells. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)

open GateAuditSel (q_pos)
variable {k : ℕ}

def densityKK (k : ℕ) (y : cube n) := charge (.inner k k) (finish y) / (∏ i, finish y i)
def sheet (k : ℕ) (D : Set (cube n)) := ∫ y in D, densityKK k y
def FiniteKK (k n : ℕ) : Prop := Integrable (densityKK (n:=n) k)

theorem kk_support {y : cube n} (h : densityKK k y ≠ 0) :
    markA k (finish y) ≠ 0 ∧ support k (finish y) := by
  have hm : markA k (finish y) ≠ 0 := by
    intro he
    exact h (by rw [densityKK,charge_exact,he]; simp)
  exact ⟨hm,by by_contra hn; exact hm (by simp [markA,hn])⟩

theorem kk_large {y : cube n} (h : densityKK k y ≠ 0) (i : Fin (n+1)) :
    eta < finish y i := lt_of_not_ge (fun hi => (kk_support h).1 (mark_below k i hi))

theorem kk_region {y : cube n} (h : densityKK k y ≠ 0) : y ∈ region n := by
  refine ⟨fun j => ?_,?_⟩
  · simpa only [finish,append,Fin.snoc_castSucc] using (kk_large h j.castSucc).le
  simpa only [finish,append,Fin.snoc_last] using (kk_large h (Fin.last n)).le

theorem kk_standard {y : cube n} (h : densityKK k y ≠ 0) : y ∈ standard n :=
  mem_standard.mpr (fun i => (eta_pos.trans (kk_large h i)).le)

theorem kk_nonneg (k : ℕ) (y : cube n) : 0 ≤ densityKK k y := by
  by_cases h : densityKK k y = 0
  · exact h.ge
  rw [densityKK,charge_exact]
  exact div_nonneg (div_nonneg (sq_nonneg _) (q_pos _).le)
    (Finset.prod_nonneg (fun i _ => (eta_pos.trans (kk_large h i)).le))

theorem sheet_nonneg (k : ℕ) (D : Set (cube n)) : 0 ≤ sheet k D :=
  integral_nonneg (kk_nonneg k)

theorem value_sheet (k n : ℕ) :
    value n (.inner k k) = sheet k (standard n) / (n+1).factorial := by
  unfold value sheet
  change (∫ y in region n, densityKK k y) / _ = _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y h => by by_contra he; exact h (kk_region he)),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y h => by by_contra he; exact h (kk_standard he))]

theorem value_of_not_finite (h : ¬FiniteKK k n) : value n (.inner k k) = 0 := by
  rw [value_sheet,sheet,setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y h => by by_contra he; exact h (kk_standard he)),integral_undef h,zero_div]

theorem finite_cover {α : Type} {D : Set (cube n)} (hD : MeasurableSet D)
    (hi : FiniteKK k n) (S : Finset α) (P : α → Set (cube n))
    (hP : ∀ i ∈ S, MeasurableSet (P i))
    (hc : ∀ y ∈ D, densityKK k y ≠ 0 → ∃ i ∈ S, y ∈ P i) :
    sheet k D ≤ ∑ i ∈ S, sheet k (P i) := by
  have h (i : α) (h : i ∈ S) :
      Integrable ((P i).indicator (densityKK k)) := Integrable.indicator hi (hP i h)
  have hs := integral_finsetSum S h
  have he : (∫ y, ∑ i ∈ S, (P i).indicator (densityKK k) y) =
      ∑ i ∈ S, sheet k (P i) := hs.trans (sum_congr rfl fun i h => integral_indicator (hP i h))
  rw [←he,sheet,←integral_indicator hD]
  refine integral_mono (Integrable.indicator hi hD) (integrable_finsetSum _ h) (fun y => ?_)
  have hn (i : α) (_ : i ∈ S) : 0 ≤ (P i).indicator (densityKK k) y := by
    by_cases he : y ∈ P i
    · rw [Set.indicator_of_mem he]
      exact kk_nonneg _ _
    rw [Set.indicator_of_notMem he]
  by_cases hd : y ∈ D
  · rw [Set.indicator_of_mem hd]
    by_cases hz : densityKK k y = 0
    · rw [hz]
      exact sum_nonneg hn
    obtain ⟨i,hi',hy⟩ := hc y hd hz
    simpa only [Set.indicator_of_mem hy] using single_le_sum hn hi'
  rw [Set.indicator_of_notMem hd]
  exact sum_nonneg hn

#print axioms kk_support
#print axioms kk_large
#print axioms kk_region
#print axioms kk_standard
#print axioms kk_nonneg
#print axioms sheet_nonneg
#print axioms value_sheet
#print axioms value_of_not_finite
#print axioms finite_cover
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §5. Actual branch masks and the two
legal vertex choices of original low_8 and high_6 certificates. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)

open GateAuditSel (q q_pos)
variable {k : ℕ} {z : vertices n} {h w : cube (n+1)} {D : Set (cube n)}

def tracks (k : ℕ) (D : Set (cube n)) (z : vertices n) (h : cube (n+1)) : Prop :=
  ∀ y ∈ standard n, chart z y ∈ D → densityKK k (chart z y) ≠ 0 →
    markA k (finish (chart z y)) = height h y

def chord (z : vertices n) (v : cube (n+1)) : cube (n+1) :=
  fun i => ((∏ j, z i j) * q (v i))⁻¹
def uniformChord (z : vertices n) : cube (n+1) :=
  fun i => ((∏ j, z i j) * 0.004)⁻¹

def legalChord (z : vertices n) (w : cube (n+1)) : Prop :=
  w = uniformChord z ∨ ∃ (v : cube (n+1)) (c : ℝ),
    0 < c ∧ 0.004 ≤ 0.996*c^2 ∧ (∀ i, c ≤ v i) ∧
    (∀ i, v i ≤ vbar (z i)) ∧ w = chord z v

theorem chord_pos (hz : ∀ i j, 0 < z i j) (hw : legalChord z w) (i : Fin (n+1)) :
    0 < w i := by
  have hp : 0 < ∏ j, z i j := Finset.prod_pos (fun j _ => hz i j)
  rcases hw with rfl | ⟨v,_,_,_,_,_,rfl⟩
  · exact inv_pos.mpr (mul_pos hp (by norm_num))
  exact inv_pos.mpr (mul_pos hp (q_pos _))

theorem real_chord (hk : k < 18) (hN : normalized z) (hz : ∀ i j, 0 < z i j)
    (hw : legalChord z w) {y : cube n} (hy : y ∈ standard n) :
    densityKK k (chart z y) ≤ (markA k (finish (chart z y)))^2 * height w y := by
  rw [densityKK,finish_chart hN]
  rcases hw with rfl | ⟨v,c,hc,h₂,hv,hb,rfl⟩
  · exact basic_vertex k (mem_standard.mp hy) (finish_sum _) hz
  exact true_vertex hk (mem_standard.mp hy) (finish_sum _) hz hc h₂ hv hb

theorem true_ticket (hk : k < 18) (hN : normalized z) (hz : ∀ i j, 0 < z i j)
    (hw : legalChord z w) (hD : MeasurableSet D) (hh : tracks k D z h) :
    sheet k (shell z ∩ D) ≤ jac z * (normVol n * cubicCost h w) := by
  rw [sheet,←setIntegral_indicator hD,shell_integral,←cubic_moment_comm]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine integral_mono_of_nonneg
    (.of_forall (fun y => ?_)) (standard_int (((height_cont h).pow 2).mul (height_cont w))) ?_
  · change 0 ≤ D.indicator (densityKK k) (chart z y)
    by_cases hd : chart z y ∈ D
    · rw [Set.indicator_of_mem hd]
      exact kk_nonneg _ _
    rw [Set.indicator_of_notMem hd]
  filter_upwards [ae_restrict_mem (measurableSet_simplex n)] with y hy
  have hn : 0 ≤ height h y ^ 2 * height w y := mul_nonneg (sq_nonneg _)
    (sum_nonneg fun i _ => mul_nonneg (mem_standard.mp hy i) (chord_pos hz hw i).le)
  by_cases hd : chart z y ∈ D
  · rw [Set.indicator_of_mem hd]
    by_cases ha : densityKK k (chart z y) = 0
    · exact ha.le.trans hn
    rw [←hh y hy hd ha]
    exact real_chord hk hN hz hw hy
  rw [Set.indicator_of_notMem hd]
  exact hn

#print axioms chord_pos
#print axioms real_chord
#print axioms true_ticket
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §5. The full determinant used by the
rational parent certificates and the exact determinant at a midpoint. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)

open Matrix
variable {z : vertices n} {i j : Fin (n+1)}
def fullMatrix (z : vertices n) := Matrix.of z

theorem full_determinant (hn : normalized z) : (fullMatrix z).det = (frame z).det := by
  let c : cube (n+1) := fun i => if i = Fin.last n then 0 else -1
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    Matrix.of (fun i j => z i j + c i * z (Fin.last n) j)
  have he : B.det = (fullMatrix z).det :=
    det_eq_of_forall_row_eq_smul_add_const c (Fin.last n) (by simp [c]) (fun _ _ => rfl)
  have hsum (i : Fin (n+1)) : (∑ j, B i j) = 1 + c i := by
    unfold normalized at hn
    simp only [B,of_apply,sum_add_distrib,←Finset.mul_sum,hn,mul_one]
  have h0 : ∀ i ≠ Fin.last n, (∑ j, B i j) = 0 := by
    intro i hi
    rw [hsum,show c i = -1 from ite_eq_right hi]
    norm_num
  have hs : B.submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
      (frame z).transpose := by
    ext i j
    simp only [submatrix_apply,Fin.succAbove_last_apply,B,of_apply,c,
      ite_eq_right (Fin.castSucc_ne_last _),transpose_apply,frame,origin]
    ring
  rw [←he,det_eq_sum_row_mul_submatrix_succAbove_succAbove_det B (Fin.last n) (Fin.last n) h0,
    hsum,hs,det_transpose]
  simp [c,pow_add,←mul_pow]

theorem jac_full (hn : normalized z) : jac z = |(fullMatrix z).det| := by
  rw [full_determinant hn,jac]

def halfRows (z : vertices n) (i j : Fin (n+1)) : vertices n :=
  (fullMatrix z).updateRow i ((1/2:ℝ) • ((fullMatrix z) i + (fullMatrix z) j))

theorem halfRows_at (z : vertices n) (i j a b : Fin (n+1)) :
    halfRows z i j a b = if a = i then (z i b + z j b)/2 else z a b := by
  simp only [halfRows,updateRow_apply,fullMatrix,of_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  split <;> ring

theorem halfRows_unit (hn : normalized z) (i j : Fin (n+1)) :
    normalized (halfRows z i j) := by
  intro r
  by_cases h : r = i
  · simp_rw [halfRows_at,ite_eq_left h]
    rw [←sum_div,sum_add_distrib,hn i,hn j]
    norm_num
  simp_rw [halfRows_at,ite_eq_right h]
  exact hn _

theorem halfRows_pos (hp : ∀ i j, 0 < z i j) (i j a b : Fin (n+1)) :
    0 < halfRows z i j a b := by
  rw [halfRows_at]
  split
  · exact half_pos (add_pos (hp _ _) (hp _ _))
  exact hp _ _

theorem jac_half (hn : normalized z) (hi : i ≠ j) : jac (halfRows z i j) = jac z / 2 := by
  rw [jac_full (halfRows_unit hn i j),jac_full hn]
  change |((fullMatrix z).updateRow i ((1/2:ℝ) • ((fullMatrix z) i + (fullMatrix z) j))).det| = _
  rw [det_updateRow_smul,det_updateRow_add_self _ hi,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  ring

#print axioms full_determinant
#print axioms jac_full
#print axioms halfRows_at
#print axioms halfRows_unit
#print axioms halfRows_pos
#print axioms jac_half
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §5. Barycentric midpoint transfer.
The complementary two branches cover the parent including their tie. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)

variable {i j : Fin (n+1)} {w : cube (n+1)}

def withHalf (h : cube (n+1)) (i j : Fin (n+1)) : cube (n+1) :=
  fun a => if a = i then (h i + h j)/2 else h a
def flow (i j : Fin (n+1)) (r : ℝ) (w : cube (n+1)) : cube (n+1) :=
  fun a => w a + (if a = j then r else 0) - (if a = i then r else 0)
def contract (i j : Fin (n+1)) (w : cube (n+1)) := flow i j (w i/2) w
def firstN (w : cube (n+1)) : cube n := fun a => w a.castSucc

theorem finish_firstN (he : ∑ i, w i = 1) : finish (firstN w) = w :=
  finish_completion he (fun _ => rfl)

theorem standard_bary (he : ∑ i, w i = 1) (h : ∀ i, 0 ≤ w i) :
    firstN w ∈ standard n := mem_standard.mpr (by rw [finish_firstN he]; exact h)

theorem flow_sum (i j : Fin (n+1)) (r : ℝ) (w : cube (n+1)) :
    (∑ a, flow i j r w a) = ∑ a, w a := by
  simp [flow,sum_sub_distrib,sum_add_distrib]

theorem contract_sum (i j : Fin (n+1)) (w : cube (n+1)) :
    (∑ a, contract i j w a) = ∑ a, w a := flow_sum _ _ _ _

theorem contract_nonneg (i j : Fin (n+1)) (hw : ∀ a, 0 ≤ w a) (a : Fin (n+1)) :
    0 ≤ contract i j w a := by
  have hp : 0 ≤ if a = j then w i / 2 else 0 := by split; exact div_nonneg (hw _) (by norm_num); exact le_rfl
  rw [contract,flow]
  by_cases ha : a = i
  · rw [ite_eq_left ha]
    linarith [hw i,show w a = w i from congrArg w ha]
  rw [ite_eq_right ha,sub_zero]
  exact add_nonneg (hw a) hp

theorem flow_nonneg (hw : ∀ a, 0 ≤ w a) (hle : w i ≤ w j) (a : Fin (n+1)) :
    0 ≤ flow j i (w i) w a := by
  have hp : 0 ≤ if a = i then w i else 0 := by split; exact hw _; exact le_rfl
  rw [flow]
  by_cases ha : a = j
  · rw [ite_eq_left ha]
    linarith [show w a = w j from congrArg w ha]
  rw [ite_eq_right ha,sub_zero]
  exact add_nonneg (hw a) hp

theorem contract_flow (hi : i ≠ j) (w : cube (n+1)) :
    contract i j (flow j i (w i) w) = w := by
  have h : flow j i (w i) w i / 2 = w i := by rw [flow,ite_eq_left rfl,ite_eq_right hi]; ring
  unfold contract
  rw [h]
  funext a
  simp only [flow]
  ring

theorem flow_mul (i j : Fin (n+1)) (r : ℝ) (w h : cube (n+1)) :
    (∑ a, flow i j r w a * h a) = (∑ a, w a * h a) + r * h j - r * h i := by
  simp [flow,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,ite_mul]

theorem contract_mul (i j : Fin (n+1)) (w h : cube (n+1)) :
    (∑ a, w a * withHalf h i j a) = ∑ a, contract i j w a * h a := by
  have e (a : Fin (n+1)) : w a * withHalf h i j a = w a * h a +
      (if a = i then w i / 2 * h j - w i / 2 * h i else 0) := by
    by_cases ha : a = i
    · subst a
      rw [withHalf,ite_eq_left rfl,ite_eq_left rfl]
      ring
    rw [withHalf,ite_eq_right ha,ite_eq_right ha,add_zero]
  simp only [contract,flow_mul,e,sum_add_distrib]
  simp only [sum_ite_eq',mem_univ,ite_true]
  ring

#print axioms finish_firstN
#print axioms standard_bary
#print axioms flow_sum
#print axioms contract_sum
#print axioms contract_nonneg
#print axioms flow_nonneg
#print axioms contract_flow
#print axioms flow_mul
#print axioms contract_mul
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §5. The affine height is inherited by
both children on the original branch, with no claim beyond its support. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)

variable {i j : Fin (n+1)} {k : ℕ} {z : vertices n} {h : cube (n+1)}
  {D : Set (cube n)}

def back (i j : Fin (n+1)) (x : cube n) := firstN (contract i j (finish x))

theorem back_finish (i j : Fin (n+1)) (x : cube n) :
    finish (back i j x) = contract i j (finish x) :=
  finish_firstN ((contract_sum _ _ _).trans (finish_sum _))

theorem back_standard (i j : Fin (n+1)) {x : cube n} (hx : x ∈ standard n) :
    back i j x ∈ standard n :=
  standard_bary ((contract_sum _ _ _).trans (finish_sum _))
    (contract_nonneg _ _ (mem_standard.mp hx))

theorem height_half (h : cube (n+1)) (i j : Fin (n+1)) (x : cube n) :
    height (withHalf h i j) x = height h (back i j x) := by
  rw [height,height,back_finish,contract_mul]

theorem average_half (z : vertices n) (i j : Fin (n+1)) (w : cube (n+1)) :
    average w (halfRows z i j) = average (contract i j w) z := by
  funext a
  simpa only [average,halfRows_at,withHalf] using contract_mul i j w (fun r => z r a)

theorem chart_half (z : vertices n) (i j : Fin (n+1)) (x : cube n) :
    chart (halfRows z i j) x = chart z (back i j x) := by
  funext a
  simp only [chart,back_finish,average_half]

theorem tracks_half (hh : tracks k D z h) (i j : Fin (n+1)) :
    tracks k D (halfRows z i j) (withHalf h i j) := by
  intro x hx hd hk
  rw [chart_half] at hd hk ⊢
  rw [height_half]
  exact hh _ (back_standard i j hx) hd hk

theorem in_half_shell {x : cube n} (hx : x ∈ standard n) (hi : i ≠ j)
    (hle : finish x i ≤ finish x j) :
    chart z x ∈ shell (halfRows z i j) := by
  let w := flow j i (finish x i) (finish x)
  have hw : ∑ a, w a = 1 := (flow_sum _ _ _ _).trans (finish_sum x)
  refine ⟨firstN w,standard_bary hw (flow_nonneg (mem_standard.mp hx) hle),?_⟩
  funext a
  simp only [chart,finish_firstN hw,average_half]
  unfold w
  rw [contract_flow hi]

theorem shell_halves (hi : i ≠ j) :
    shell z ⊆ shell (halfRows z i j) ∪ shell (halfRows z j i) := by
  rintro _ ⟨x,hx,rfl⟩
  rcases le_total (finish x i) (finish x j) with he | he
  · exact Or.inl (in_half_shell hx hi he)
  exact Or.inr (in_half_shell hx hi.symm he)

theorem sheet_halves (hi : i ≠ j) (hD : MeasurableSet D) (hf : FiniteKK k n) :
    sheet k (shell z ∩ D) ≤
      sheet k (shell (halfRows z i j) ∩ D) + sheet k (shell (halfRows z j i) ∩ D) := by
  let P : Bool → Set (cube n) := fun b =>
    (if b then shell (halfRows z j i) else shell (halfRows z i j)) ∩ D
  have hm (b : Bool) (_ : b ∈ univ) : MeasurableSet (P b) := by
    unfold P
    split <;> exact (shell_compact _).measurableSet.inter hD
  have hc : ∀ y ∈ shell z ∩ D, densityKK k y ≠ 0 → ∃ b ∈ univ, y ∈ P b := by
    intro y hy _
    rcases shell_halves hi hy.1 with he | he
    · exact ⟨false,mem_univ _,he,hy.2⟩
    exact ⟨true,mem_univ _,he,hy.2⟩
  simpa [Fintype.sum_bool,P,add_comm] using
    finite_cover ((shell_compact z).measurableSet.inter hD) hf univ P hm hc

#print axioms back_finish
#print axioms back_standard
#print axioms height_half
#print axioms average_half
#print axioms chart_half
#print axioms tracks_half
#print axioms in_half_shell
#print axioms shell_halves
#print axioms sheet_halves
end
end PrimeGap37.GateAuditSpectrum

end

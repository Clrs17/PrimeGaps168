import Target168GateAuditVertices
import Target168SwitchFiveIntegral
section



/-! target168_gateaudit_price.md §4. True sections of every barycentric
coordinate, including the final coordinate. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)

abbrev standard (m : ℕ) := SwitchFiveIntegral.simplex m

theorem mem_standard {y : cube n} :
    y ∈ standard n ↔ ∀ i, 0 ≤ finish y i := by
  constructor
  · intro h i
    cases i using Fin.lastCases with
    | last => simpa only [finish,append,Fin.snoc_last,residual] using sub_nonneg.mpr h.2
    | cast j => simpa only [finish,append,Fin.snoc_castSucc] using h.1 j
  · intro h
    exact ⟨fun j => by simpa only [finish,append,Fin.snoc_castSucc] using h j.castSucc,
      sub_nonneg.mp (by simpa only [finish,append,Fin.snoc_last,residual] using h (Fin.last n))⟩

theorem standard_le_one {y : cube n} (hy : y ∈ standard n) (i : Fin (n+1)) :
    finish y i ≤ 1 := by
  simpa only [finish_sum] using
    (single_le_sum (s:=univ) (f:=finish y) (fun j _ => mem_standard.mp hy j) (mem_univ i))

theorem finish_completion {y : cube n} {z : cube (n+1)}
    (hz : ∑ i, z i = 1) (h : ∀ i : Fin n, y i = z i.castSucc) :
    finish y = z := by
  funext i
  cases i using Fin.lastCases with
  | cast j => simpa only [finish,append,Fin.snoc_castSucc] using h j
  | last =>
    rw [Fin.sum_univ_castSucc] at hz
    simp only [finish,append,Fin.snoc_last,residual,h]
    linarith

def pivot (i : Fin (n+1)) (t : ℝ) : cube n :=
  fun j => if j.castSucc = i then t else 0

def compress (i : Fin (n+1)) (t : ℝ) (y : cube n) : cube n :=
  pivot i t + (1-t) • y

theorem finish_compress (i : Fin (n+1)) (t : ℝ) (y : cube n) (j : Fin (n+1)) :
    finish (compress i t y) j = (if j = i then t else 0) + (1-t)*finish y j := by
  let z : cube (n+1) := fun a => (if a = i then t else 0) + (1-t)*finish y a
  suffices finish (compress i t y) = z from congrFun this j
  apply finish_completion
  · simp [z,sum_add_distrib,←mul_sum,finish_sum]
  intro a
  simp only [compress,pivot,z,Pi.add_apply,Pi.smul_apply,smul_eq_mul,finish,append,Fin.snoc_castSucc]

theorem section_image (i : Fin (n+1)) {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) :
    standard n ∩ {x | t ≤ finish x i} = compress i t '' standard n := by
  have hp := sub_pos.mpr hu
  ext y
  constructor
  · rintro ⟨hy,hi⟩
    change t ≤ finish y i at hi
    let z := (1-t)⁻¹ • (y - pivot i t)
    have eh : compress i t z = y := by
      unfold compress z
      rw [smul_inv_smul₀ hp.ne',add_comm,sub_add_cancel]
    refine ⟨z,mem_standard.mpr (fun j => ?_),eh⟩
    have hv := finish_compress i t z j
    rw [eh] at hv
    by_cases he : j = i
    · subst j
      rw [ite_eq_left rfl] at hv
      exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (1-t)*finish z i) hp
    rw [ite_eq_right he,zero_add] at hv
    exact nonneg_of_mul_nonneg_right (hv ▸ mem_standard.mp hy j) hp
  · rintro ⟨z,hz,rfl⟩
    have hn (j : Fin (n+1)) := mul_nonneg hp.le (mem_standard.mp hz j)
    refine ⟨mem_standard.mpr (fun j => ?_),?_⟩
    · rw [finish_compress]
      exact add_nonneg (by split <;> first | exact ht | exact le_rfl) (hn j)
    change t ≤ finish (compress i t z) i
    rw [finish_compress,ite_eq_left rfl]
    exact le_add_of_nonneg_right (hn i)

theorem integral_section (i : Fin (n+1)) {t : ℝ} (ht : 0 ≤ t) (hu : t < 1)
    (F : cube n → ℝ) :
    (∫ x in standard n ∩ {x | t ≤ finish x i}, F x) =
    (1-t)^n * ∫ x in standard n, F (compress i t x) := by
  rw [section_image i ht hu]
  let M : Matrix (Fin n) (Fin n) ℝ := (1-t) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hd : M.det = (1-t)^n := by simp [M]
  have hp : 0 < (1-t)^n := pow_pos (sub_pos.mpr hu) _
  have he (x : cube n) : pivot i t + M.mulVec x = compress i t x := by
    simp [M,Matrix.smul_mulVec,compress]
  simpa only [hd,abs_of_pos hp,he] using setIntegral_affine M (by rw [hd]; exact hp.ne')
    (pivot i t) (standard n) (measurableSet_simplex n) F

#print axioms mem_standard
#print axioms standard_le_one
#print axioms finish_completion
#print axioms finish_compress
#print axioms section_image
#print axioms integral_section
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §4. Layer integration for the same
barycentric coordinates. Boundary t=1 is removed only after Fubini. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)

def subgraph (i : Fin (n+1)) (F : cube n → ℝ) (y : cube n) (t : ℝ) : ℝ :=
  if t ≤ finish y i then F y else 0

theorem subgraph_integrable (i : Fin (n+1)) {F : cube n → ℝ} (hF : Continuous F) :
    Integrable (Function.uncurry (subgraph i F))
      ((volume.restrict (standard n)).prod (volume.restrict (Set.Icc (0:ℝ) 1))) := by
  let E : Set (cube n × ℝ) := {z | z.2 ≤ finish z.1 i}
  have hE : MeasurableSet E := measurableSet_le measurable_snd
    ((measurable_pi_apply i).comp ((finish_cont n).measurable.comp measurable_fst))
  have h : Function.uncurry (subgraph i F) =
      E.indicator (fun z => F z.1) := by
    funext z
    simp only [E,Set.indicator,Set.mem_ofPred_eq,Function.uncurry,subgraph]
  rw [h,Measure.prod_restrict]
  exact ((hF.comp continuous_fst).continuousOn.integrableOn_compact
    ((isCompact_simplex n).prod isCompact_Icc)).indicator hE

theorem subgraph_vertical (i : Fin (n+1)) (F : cube n → ℝ) {y : cube n}
    (hy : y ∈ standard n) :
    (∫ t in Set.Icc (0:ℝ) 1, subgraph i F y t) = finish y i * F y := by
  have h : subgraph i F y = (Set.Iic (finish y i)).indicator (fun _ => F y) := by
    funext t
    simp only [subgraph,Set.indicator,Set.mem_Iic]
  have hI : Set.Icc (0:ℝ) 1 ∩ Set.Iic (finish y i) = Set.Icc 0 (finish y i) := by
    ext t
    simp only [Set.mem_inter_iff,Set.mem_Icc,Set.mem_Iic]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans (standard_le_one hy i)⟩,h.2⟩⟩
  rw [h,setIntegral_indicator measurableSet_Iic,hI,setIntegral_const,
    Real.volume_real_Icc_of_le (mem_standard.mp hy i),sub_zero,smul_eq_mul]

theorem subgraph_horizontal (i : Fin (n+1)) (F : cube n → ℝ) {t : ℝ}
    (ht : t ∈ Set.Ico (0:ℝ) 1) :
    (∫ y in standard n, subgraph i F y t) =
    (1-t)^n * ∫ y in standard n, F (compress i t y) := by
  have h : (fun y => subgraph i F y t) =
      {y | t ≤ finish y i}.indicator F := by
    funext y
    simp only [subgraph,Set.indicator,Set.mem_ofPred_eq]
  have hm : MeasurableSet {y | t ≤ finish y i} := measurableSet_le measurable_const
    ((measurable_pi_apply i).comp (finish_cont n).measurable)
  rw [h,setIntegral_indicator hm,integral_section i ht.1 ht.2]

theorem layer_formula (i : Fin (n+1)) {F : cube n → ℝ} (hF : Continuous F) :
    (∫ y in standard n, finish y i * F y) =
    ∫ t in Set.Icc (0:ℝ) 1, (1-t)^n * ∫ y in standard n, F (compress i t y) := by
  calc
    _ = ∫ y in standard n, ∫ t in Set.Icc (0:ℝ) 1, subgraph i F y t :=
      setIntegral_congr_fun (measurableSet_simplex n)
        (fun _ h => (subgraph_vertical i F h).symm)
    _ = ∫ t in Set.Icc (0:ℝ) 1, ∫ y in standard n, subgraph i F y t :=
      integral_integral_swap (subgraph_integrable i hF)
    _ = _ := by
      rw [integral_Icc_eq_integral_Ico,integral_Icc_eq_integral_Ico]
      exact setIntegral_congr_fun measurableSet_Ico (fun _ h => subgraph_horizontal i F h)

#print axioms subgraph_integrable
#print axioms subgraph_vertical
#print axioms subgraph_horizontal
#print axioms layer_formula
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §4. The three one-variable integrals
actually required by the rough-spectrum upper certificate. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)

def axes (n : ℕ) : ℝ := (n:ℝ) + 1
def normVol (n : ℕ) : ℝ := 1 / (n.factorial:ℝ)

theorem axes_pos (n : ℕ) : 0 < axes n := by unfold axes; positivity

theorem axes_succ (n : ℕ) : axes (n+1) = axes n + 1 := by simp [axes]

theorem normVol_pos (n : ℕ) : 0 < normVol n := by unfold normVol; positivity

theorem constant_standard (n : ℕ) (a : ℝ) :
    (∫ _ in standard n, a) = normVol n * a := by
  rw [setIntegral_const,smul_eq_mul,measureReal_def,volume_simplex,normVol,
    ENNReal.toReal_ofReal (by positivity)]

theorem onUnit {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (volume.restrict (Set.Icc (0:ℝ) 1)) :=
  hf.continuousOn.integrableOn_compact isCompact_Icc

theorem beta_zero (m : ℕ) :
    (∫ t in Set.Icc (0:ℝ) 1, (1-t)^m) = 1 / axes m := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_comp_sub_left (fun t => t^m) 1,integral_pow,
    sub_zero,sub_self,one_pow,zero_pow (Nat.succ_ne_zero m),sub_zero,axes]

theorem beta_one (m : ℕ) :
    (∫ t in Set.Icc (0:ℝ) 1, (1-t)^m * t) = 1 / (axes m * (axes m + 1)) := by
  have h (t : ℝ) : (1-t)^m * t = (1-t)^m - (1-t)^(m+1) := by rw [pow_succ]; ring
  simp_rw [h]
  rw [integral_sub (onUnit (by fun_prop)) (onUnit (by fun_prop)),beta_zero,beta_zero,axes_succ]
  have hp := axes_pos m
  field_simp
  ring

theorem beta_two (m : ℕ) :
    (∫ t in Set.Icc (0:ℝ) 1, (1-t)^m * t^2) =
    2 / (axes m * (axes m + 1) * (axes m + 2)) := by
  have h (t : ℝ) : (1-t)^m * t^2 = (1-t)^m*t - (1-t)^(m+1)*t := by rw [pow_succ]; ring
  simp_rw [h]
  rw [integral_sub (onUnit (by fun_prop)) (onUnit (by fun_prop)),beta_one,beta_one,axes_succ,
    show axes m + 1 + 1 = axes m + 2 by ring]
  have hp := axes_pos m
  field_simp
  ring

#print axioms axes_pos
#print axioms axes_succ
#print axioms normVol_pos
#print axioms constant_standard
#print axioms onUnit
#print axioms beta_zero
#print axioms beta_one
#print axioms beta_two
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §4. Actual interpolation on the
standard simplex, its first moment and the section formula. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)

def height (h : cube (n+1)) (y : cube n) : ℝ := ∑ i, finish y i * h i

theorem height_cont (h : cube (n+1)) : Continuous (height h) :=
  continuous_finsetSum _ fun i _ => ((continuous_apply i).comp (finish_cont n)).mul continuous_const

theorem standard_int {F : cube n → ℝ} (hF : Continuous F) :
    Integrable F (volume.restrict (standard n)) :=
  hF.continuousOn.integrableOn_compact (isCompact_simplex n)

theorem height_compress (h : cube (n+1)) (i : Fin (n+1)) (t : ℝ) (y : cube n) :
    height h (compress i t y) = (1-t)*height h y + t*h i := by
  simp only [height,finish_compress,add_mul,mul_assoc,sum_add_distrib,←mul_sum]
  rw [add_comm]
  congr 1
  simp [ite_mul]

theorem height_to_sum (h : cube (n+1)) {F : cube n → ℝ} (hF : Continuous F) :
    (∫ y in standard n, height h y * F y) =
    ∑ i, h i * ∫ y in standard n, finish y i * F y := by
  have he (y : cube n) : height h y * F y = ∑ i, h i * (finish y i * F y) := by
    rw [height,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [integral_finsetSum (f:=fun i y => h i * (finish y i * F y)) _
    (fun i _ => standard_int
      (continuous_const.mul (((continuous_apply i).comp (finish_cont n)).mul hF)))]
  simp_rw [integral_const_mul]

theorem coord_mean (i : Fin (n+1)) :
    (∫ y in standard n, finish y i) = normVol n / axes n := by
  have h := layer_formula i (F:=fun _ => 1) continuous_const
  simp only [mul_one,constant_standard] at h
  rw [h,integral_mul_const,beta_zero]
  ring

theorem height_mean (h : cube (n+1)) :
    (∫ y in standard n, height h y) = normVol n * (∑ i, h i) / axes n := by
  have e := height_to_sum h (F:=fun _ => 1) continuous_const
  simp only [mul_one,coord_mean,←sum_mul] at e
  rw [e]
  ring

theorem linear_section (h : cube (n+1)) (i : Fin (n+1)) (t : ℝ) :
    (1-t)^n * (∫ y in standard n, height h (compress i t y)) =
      (1-t)^(n+1) * (∫ y in standard n, height h y) +
      (1-t)^n * t * (normVol n * h i) := by
  simp_rw [height_compress]
  rw [integral_add (standard_int (F:=fun y => (1-t)*height h y) (continuous_const.mul (height_cont h)))
    (standard_int continuous_const),integral_const_mul,constant_standard,pow_succ]
  ring

#print axioms height_cont
#print axioms standard_int
#print axioms height_compress
#print axioms height_to_sum
#print axioms coord_mean
#print axioms height_mean
#print axioms linear_section
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §4. Exact degree two and the
compressed quadratic coordinate. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)

theorem coord_height (h : cube (n+1)) (i : Fin (n+1)) :
    (∫ y in standard n, finish y i * height h y) =
    normVol n / (axes n * (axes n+1)) * ((∑ j, h j) + h i) := by
  rw [layer_formula i (height_cont h)]
  simp_rw [linear_section]
  rw [integral_add (onUnit (by fun_prop)) (onUnit (by fun_prop)),
    integral_mul_const,integral_mul_const,beta_zero,beta_one,axes_succ,height_mean]
  have hp := axes_pos n
  field_simp

theorem second_height (h : cube (n+1)) :
    (∫ y in standard n, (height h y)^2) =
    normVol n / (axes n * (axes n+1)) * ((∑ i, h i)^2 + ∑ i, h i^2) := by
  simp_rw [sq,height_to_sum h (height_cont h),coord_height]
  set C := normVol n / (axes n * (axes n+1))
  have e (i : Fin (n+1)) : h i * (C * ((∑ j, h j) + h i)) =
      C * (h i * (∑ j, h j) + h i * h i) := by ring
  simp_rw [e,←mul_sum,sum_add_distrib,←sum_mul]

theorem square_section (h : cube (n+1)) (i : Fin (n+1)) (t : ℝ) :
    (1-t)^n * (∫ y in standard n, height h (compress i t y)^2) =
      (1-t)^(n+2) * (∫ y in standard n, height h y ^ 2) +
      (1-t)^(n+1)*t * (2 * h i * (∫ y in standard n, height h y)) +
      (1-t)^n * t^2 * (normVol n * h i^2) := by
  have e (y : cube n) : height h (compress i t y)^2 =
      (1-t)^2 * height h y ^ 2 + (2 * (1-t)*t*h i)*height h y + (t*h i)^2 := by
    rw [height_compress]
    ring
  have hf := standard_int (F:=fun y => (1-t)^2 * height h y ^ 2)
    (continuous_const.mul ((height_cont h).pow 2))
  have hg := standard_int (F:=fun y => (2 * (1-t)*t*h i)*height h y)
    (continuous_const.mul (height_cont h))
  simp_rw [e]
  rw [integral_add (f:=fun y => (1-t)^2 * height h y ^ 2 + (2 * (1-t)*t*h i)*height h y)
      (hf.add hg) (standard_int continuous_const),
    integral_add hf hg,integral_const_mul,integral_const_mul,constant_standard,
    pow_add (1-t) n 2,pow_succ (1-t) n]
  ring

#print axioms coord_height
#print axioms second_height
#print axioms square_section
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §4. Uniform third moments, before
the affine change of variables for the original simplex rows. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)

theorem coord_square (h : cube (n+1)) (i : Fin (n+1)) :
    (∫ y in standard n, finish y i * height h y ^ 2) =
    normVol n / (axes n * (axes n+1) * (axes n+2)) *
      (((∑ j, h j)^2 + ∑ j, h j^2) + 2 * (∑ j, h j) * h i + 2 * h i^2) := by
  rw [layer_formula i (F:=fun y => height h y ^ 2) ((height_cont h).pow 2)]
  simp_rw [square_section]
  rw [integral_add (onUnit (by fun_prop)) (onUnit (by fun_prop)),
    integral_add (onUnit (by fun_prop)) (onUnit (by fun_prop)),
    integral_mul_const,integral_mul_const,integral_mul_const,beta_zero,beta_one,beta_two,
    show axes (n+2) = axes n+2 by simp [axes]; ring,axes_succ,
    show axes n + 1 + 1 = axes n + 2 by ring,second_height,height_mean]
  have hp := axes_pos n
  field_simp

def cubicCost (h w : cube (n+1)) : ℝ :=
  (((∑ i, h i)^2 + ∑ i, h i^2) * (∑ i, w i) +
    2 * (∑ i, h i) * (∑ i, w i*h i) + 2 * (∑ i, w i*h i^2)) /
    (axes n * (axes n+1) * (axes n+2))

theorem cubic_moment (h w : cube (n+1)) :
    (∫ y in standard n, height w y * height h y ^ 2) = normVol n * cubicCost h w := by
  rw [height_to_sum w (F:=fun y => height h y ^ 2) ((height_cont h).pow 2)]
  simp only [coord_square,cubicCost]
  set C := normVol n / (axes n * (axes n+1) * (axes n+2))
  set B := (∑ i, h i)^2 + ∑ i, h i^2
  have e (i : Fin (n+1)) : w i * (C * (B + 2 * (∑ j, h j) * h i + 2 * h i^2)) =
      C * (B * w i + 2 * (∑ j, h j) * (w i * h i) + 2 * (w i * h i^2)) := by ring
  simp_rw [e,←mul_sum,sum_add_distrib,←mul_sum]
  unfold C
  ring

theorem cubic_moment_comm (h w : cube (n+1)) :
    (∫ y in standard n, height h y ^ 2 * height w y) = normVol n * cubicCost h w := by
  simpa only [mul_comm (height w _)] using cubic_moment h w

#print axioms coord_square
#print axioms cubic_moment
#print axioms cubic_moment_comm
end
end PrimeGap37.GateAuditSpectrum

end

import Target168HelmCertReplayDominance

section


/-! target168_helmcert_smalltail.md §5 and target168_rough_tiny.py.
The exact continuous curve for beta = 14, with the transition determined
by log 14. The multiplier is on the residual mass only. -/
open MeasureTheory Real
open scoped ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section

def curve (b t : ℝ) := Real.exp ((-14/b)*t)
def ceiling (b t : ℝ) := max (curve b t) (1/14)
def stop (b : ℝ) := Real.log 14*b/14
def primitive (b t : ℝ) := b*(1-curve b (min t (stop b)))/14 + (t-min t (stop b))/14
def decay (b t : ℝ) := ENNReal.ofReal (curve b t)
def margin (b t : ℝ) :=
  decay b t + price b * ∫⁻ r in Set.Ico 0 (t-b), decay b r ∂volume
variable {b B t : ℝ}

theorem curve_pos (b t : ℝ) : 0 < curve b t := Real.exp_pos _
theorem curve_cont (b : ℝ) : Continuous (curve b) :=
  (continuous_const.mul continuous_id).rexp
theorem ceiling_cont (b : ℝ) : Continuous (ceiling b) :=
  (curve_cont b).max continuous_const
theorem ceiling_pos (b t : ℝ) : 0 < ceiling b t :=
  lt_of_lt_of_le (curve_pos b t) (le_max_left _ _)
theorem decay_meas (b : ℝ) : Measurable (decay b) :=
  (curve_cont b).measurable.ennreal_ofReal

theorem curve_mono (hb : 0 < b) (hB : b ≤ B) (ht : 0 ≤ t) : curve b t ≤ curve B t := by
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ ht
  rw [div_le_div_iff₀ hb (hb.trans_le hB)]
  linarith

theorem stop_pos (hb : 0 < b) : 0 < stop b :=
  div_pos (mul_pos (Real.log_pos (by norm_num)) hb) (by norm_num)

theorem curve_stop (hb : 0 < b) : curve b (stop b) = 1/14 := by
  rw [curve,stop,show (-14/b)*(Real.log 14*b/14) = -Real.log 14 by field_simp,
    Real.exp_neg,Real.exp_log (by norm_num),one_div]

theorem before_stop (hb : 0 < b) (ht : t ≤ stop b) : ceiling b t = curve b t := by
  refine max_eq_left ?_
  rw [←curve_stop hb]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left ht (div_nonpos_of_nonpos_of_nonneg (by norm_num) hb.le))

theorem after_stop (hb : 0 < b) (ht : stop b ≤ t) : ceiling b t = 1/14 := by
  refine max_eq_right ?_
  rw [←curve_stop hb]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left ht (div_nonpos_of_nonpos_of_nonneg (by norm_num) hb.le))

theorem curve_shift (hb : 0 < b) (t : ℝ) : curve b t ≤ curve b (t-b)/14 := by
  have he : Real.exp (-14) ≤ 1/14 := by
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [Real.add_one_le_exp 14])
  have hd : curve b t = curve b (t-b) * Real.exp (-14) := by
    rw [curve,curve,←Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hd,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left he (curve_pos _ _).le

theorem curve_integral (hb : 0 < b) (ht : 0 ≤ t) :
    (∫ r in Set.Ico (0:ℝ) t, curve b r ∂volume) = b * (1-curve b t)/14 := by
  have he := intervalIntegral.mul_integral_comp_mul_left
    (f:=Real.exp) (a:=0) (b:=t) (-14/b)
  rw [mul_zero,integral_exp,Real.exp_zero] at he
  rw [integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le ht]
  unfold curve
  apply mul_left_cancel₀ (show -14/b ≠ 0 by positivity)
  rw [he]
  field_simp
  ring

theorem decay_integral (hb : 0 < b) (ht : 0 ≤ t) :
    (∫⁻ r in Set.Ico (0:ℝ) t, decay b r ∂volume) =
      ENNReal.ofReal (b * (1-curve b t)/14) := by
  rw [←curve_integral hb ht]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((curve_cont b).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
    (ae_of_all _ fun x => (curve_pos b x).le)).symm

theorem margin_le (hb : 0 < b) (hB : b ≤ B) (ht : 0 ≤ t) :
    margin b t ≤ ENNReal.ofReal (ceiling B t) := by
  rcases le_or_gt t b with he|he
  · rw [margin,Set.Ico_eq_empty (sub_nonpos.mpr he).not_gt,setLIntegral_empty,mul_zero,add_zero]
    exact ENNReal.ofReal_le_ofReal ((curve_mono hb hB ht).trans (le_max_left _ _))
  have hv : curve b (t-b) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hb.le) (sub_nonneg.mpr he.le))
  have hp : 0 ≤ b*(1-curve b (t-b))/14 := by
    have hh := sub_nonneg.mpr hv
    positivity
  rw [margin,decay_integral hb (sub_nonneg.mpr he.le),price,decay,
    ←ENNReal.ofReal_mul (one_div_pos.mpr hb).le,
    ←ENNReal.ofReal_add (curve_pos b t).le (mul_nonneg (one_div_pos.mpr hb).le hp)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (le_max_right _ _)
  rw [show 1/b * (b*(1-curve b (t-b))/14) = (1-curve b (t-b))/14 by field_simp]
  linarith only [curve_shift hb t]

#print axioms curve_pos
#print axioms curve_cont
#print axioms ceiling_cont
#print axioms ceiling_pos
#print axioms decay_meas
#print axioms curve_mono
#print axioms stop_pos
#print axioms curve_stop
#print axioms before_stop
#print axioms after_stop
#print axioms curve_shift
#print axioms curve_integral
#print axioms decay_integral
#print axioms margin_le
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_rough_tiny.py, function primitive. Exact integral on the
original half-open interval, including any cell crossing the transition. -/
open MeasureTheory
open scoped ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
variable {b t x y : ℝ}

theorem curve_split (b : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) :
    (∫ r in Set.Ico (0:ℝ) x, ceiling b r ∂volume) +
    (∫ r in Set.Ico x y, ceiling b r ∂volume) =
      ∫ r in Set.Ico (0:ℝ) y, ceiling b r ∂volume := by
  have hd : Disjoint (Set.Ico (0:ℝ) x) (Set.Ico x y) :=
    Set.disjoint_left.mpr fun _ hu hv => hu.2.not_ge hv.1
  have hi (l u : ℝ) : IntegrableOn (ceiling b) (Set.Ico l u) volume :=
    (ceiling_cont b).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  rw [←setIntegral_union hd measurableSet_Ico (hi _ _) (hi _ _),
    Set.Ico_union_Ico_eq_Ico hx hy]

theorem first_primitive (hb : 0 < b) (ht : 0 ≤ t) (hu : t ≤ stop b) :
    (∫ r in Set.Ico (0:ℝ) t, ceiling b r ∂volume) = b*(1-curve b t)/14 := by
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ico ?_) (curve_integral hb ht)
  exact fun _ hr => before_stop hb (hr.2.le.trans hu)

theorem last_primitive (hb : 0 < b) (ht : stop b ≤ t) :
    (∫ r in Set.Ico (stop b) t, ceiling b r ∂volume) = (t-stop b)/14 := by
  have he : Set.EqOn (ceiling b) (fun _ => (1:ℝ)/14) (Set.Ico (stop b) t) :=
    fun _ hr => after_stop hb hr.1
  rw [setIntegral_congr_fun measurableSet_Ico he,setIntegral_const,
    Real.volume_real_Ico_of_le ht,smul_eq_mul,mul_one_div]

theorem primitive_eq (hb : 0 < b) (ht : 0 ≤ t) :
    (∫ r in Set.Ico (0:ℝ) t, ceiling b r ∂volume) = primitive b t := by
  rcases le_total t (stop b) with hu|hu
  · rw [primitive,min_eq_left hu,sub_self,zero_div,add_zero,first_primitive hb ht hu]
  rw [primitive,min_eq_right hu,←curve_split b (stop_pos hb).le hu,
    first_primitive hb (stop_pos hb).le le_rfl,last_primitive hb hu]

def charge (b : ℝ) (j : ℕ) :=
  primitive b (((j:ℝ)+1)*step) - primitive b ((j:ℝ)*step)

theorem charge_eq (hb : 0 < b) (j : ℕ) :
    (∫ r in cell j, ceiling b r ∂volume) = charge b j := by
  have hh : 0 < step := by norm_num [step]
  have hx : 0 ≤ (j:ℝ)*step := by positivity
  have hy : (j:ℝ)*step ≤ ((j:ℝ)+1)*step := by rw [add_mul,one_mul]; linarith
  have he := curve_split b hx hy
  rw [primitive_eq hb hx,primitive_eq hb (hx.trans hy)] at he
  exact eq_sub_of_add_eq' he

theorem charge_nn (hb : 0 < b) (j : ℕ) : 0 ≤ charge b j := by
  rw [←charge_eq hb j]
  exact integral_nonneg fun _ => (ceiling_pos _ _).le

theorem charge_integral (hb : 0 < b) (j : ℕ) :
    (∫⁻ t in cell j, ENNReal.ofReal (ceiling b t) ∂volume) = ENNReal.ofReal (charge b j) := by
  rw [←charge_eq hb j]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((ceiling_cont b).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
    (ae_of_all _ fun t => (ceiling_pos b t).le)).symm

#print axioms curve_split
#print axioms first_primitive
#print axioms last_primitive
#print axioms primitive_eq
#print axioms charge_eq
#print axioms charge_nn
#print axioms charge_integral
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_helmcert_smalltail.md §5. A general nonnegative test
of the physical total t can be multiplied by exp(-14 L_b/b). Its
integral is bounded by the verified one-dimensional marginal. -/
open MeasureTheory
open scoped ENNReal Classical
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
def tilted (b : ℝ) (g : ℝ → ℝ≥0∞) : Response :=
  fun z => g (z.1+z.2) * decay b z.1
variable {b B c : ℝ} {g : ℝ → ℝ≥0∞}

theorem tilted_meas (b : ℝ) (hg : Measurable g) : Measurable (tilted b g) :=
  (hg.comp (measurable_fst.add measurable_snd)).mul ((decay_meas b).comp measurable_fst)

theorem weighted_inner (b t : ℝ) :
    (∫⁻ r in Set.Ici (0:ℝ), (Set.Ioi (r+b)).indicator g t * decay b r ∂volume) =
    g t * ∫⁻ r in Set.Ico (0:ℝ) (t-b), decay b r ∂volume := by
  have he (r : ℝ) : (Set.Ioi (r+b)).indicator g t * decay b r =
      (Set.Iio (t-b)).indicator (fun v => g t * decay b v) r := by
    by_cases h : r < t-b
    · rw [Set.indicator_of_mem (show t ∈ Set.Ioi (r+b) from (lt_sub_iff_add_lt.mp h)),
        Set.indicator_of_mem (show r ∈ Set.Iio (t-b) from h)]
    rw [Set.indicator_of_notMem (show t ∉ Set.Ioi (r+b) from
      fun he => h (lt_sub_iff_add_lt.mpr he)),
      Set.indicator_of_notMem (show r ∉ Set.Iio (t-b) from h),zero_mul]
  simp_rw [he]
  rw [lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    Set.inter_comm,Set.Ici_inter_Iio,lintegral_const_mul _ (decay_meas b)]

theorem weighted_shift (b r : ℝ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ u in Set.Ioi b, tilted b g (r,u) ∂volume) =
      ∫⁻ t, (Set.Ioi (r+b)).indicator g t * decay b r ∂volume := by
  have hd : decay b r ≠ ∞ := ENNReal.ofReal_ne_top
  simp only [tilted]
  rw [lintegral_mul_const' _ _ hd,lintegral_mul_const' _ _ hd,shift_Ioi,
    lintegral_indicator measurableSet_Ioi]

theorem weighted_triangle (hb : 0 < b) (hg : Measurable g) :
    (∫⁻ r in Set.Ici (0:ℝ), ∫⁻ u in Set.Ioi b, tilted b g (r,u) ∂volume ∂volume) =
    ∫⁻ t in Set.Ici (0:ℝ), g t * (∫⁻ r in Set.Ico (0:ℝ) (t-b), decay b r ∂volume) ∂volume := by
  simp_rw [weighted_shift]
  have hm := (triangle_meas b hg).mul ((decay_meas b).comp measurable_fst)
  rw [lintegral_lintegral_swap
    (f:=fun r t => (Set.Ioi (r+b)).indicator g t * decay b r) hm.aemeasurable,
    ←lintegral_indicator measurableSet_Ici]
  apply lintegral_congr
  intro t
  rw [weighted_inner]
  by_cases ht : t ∈ Set.Ici (0:ℝ)
  · rw [Set.indicator_of_mem ht]
  rw [Set.indicator_of_notMem ht,Set.Ico_eq_empty
    (sub_nonpos.mpr ((not_le.mp ht).trans hb).le).not_gt,setLIntegral_empty,mul_zero]

theorem major_tilted (hb : 0 < b) (hg : Measurable g) :
    (∫⁻ r in Set.Ici (0:ℝ), major b (tilted b g) r ∂volume) =
      ∫⁻ t in Set.Ici (0:ℝ), g t * margin b t ∂volume := by
  have he (r : ℝ) : tilted b g (r,0) = g r * decay b r := by simp [tilted]
  have hp : price b ≠ ∞ := ENNReal.ofReal_ne_top
  have hd (r : ℝ) : g r * margin b r = g r * decay b r +
      price b * (g r * ∫⁻ s in Set.Ico 0 (r-b), decay b s ∂volume) := by
    rw [margin,mul_add,mul_left_comm (g r) (price b)]
  simp_rw [major,he,hd]
  rw [lintegral_add_left (f:=fun r => g r * decay b r) (hg.mul (decay_meas b)),lintegral_add_left (f:=fun r => g r * decay b r) (hg.mul (decay_meas b)),
    lintegral_const_mul' _ _ hp,lintegral_const_mul' _ _ hp,weighted_triangle hb hg]

theorem upper_tilted (hb : 0 < b) (hc : b ≤ c) (hB : b ≤ B) (hg : Measurable g) :
    (∫⁻ X, g (length X) * decay b (small b X) ∂law c) ≤
      ∫⁻ t in Set.Ici (0:ℝ), g t * ENNReal.ofReal (ceiling B t) ∂volume := by
  have he := simple_major hb hc (tilted_meas b hg)
  rw [major_tilted hb hg] at he
  have h (X : Insertion.Config) :
      tilted b g (pair b X) = g (length X) * decay b (small b X) := by
    simp only [tilted,pair,pair_sum]
  simp_rw [h] at he
  exact he.trans (setLIntegral_mono ((hg.mul (ceiling_cont B).measurable.ennreal_ofReal))
    (fun _ ht => mul_le_mul' le_rfl (margin_le hb hB ht)))

theorem actual_cell_le (hb : 0 < b) (hc : b ≤ c) (hB : b ≤ B) (j : ℕ) :
    (∫⁻ X, probe j (14/b) (read b X) ∂law c) ≤ ENNReal.ofReal (charge B j) := by
  let g := (cell j).indicator (1 : ℝ → ℝ≥0∞)
  have hm : MeasurableSet (cell j) := measurableSet_Ico
  have hg : Measurable g := measurable_const.indicator hm
  have hw (t : ℝ) : g t * ENNReal.ofReal (ceiling B t) =
      (cell j).indicator (fun w => ENNReal.ofReal (ceiling B w)) t := by
    by_cases h : t ∈ cell j <;> simp [g,h]
  have hh (X : Insertion.Config) :
      probe j (14/b) (read b X) = g (length X) * decay b (small b X) := by
    by_cases h : length X ∈ cell j
    · rw [read,probe_on _ _ _ _ h]
      simp [tilt,decay,g,h,curve,neg_div]
    rw [read,probe_off _ _ _ _ h]
    simp [g,h]
  simp_rw [hh]
  refine (upper_tilted hb hc hB hg).trans ?_
  simp_rw [hw]
  refine le_trans (setLIntegral_le_lintegral _ _) ?_
  rw [lintegral_indicator hm,charge_integral (hb.trans_le hB)]

#print axioms tilted_meas
#print axioms weighted_inner
#print axioms weighted_shift
#print axioms weighted_triangle
#print axioms major_tilted
#print axioms upper_tilted
#print axioms actual_cell_le
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_rough_base.md §1 and target168_helmcert_smalltail.md §6.
Compute the original Dickman primitive only in the range reached by
the new 1422 physical cells. -/
open MeasureTheory PrimeGap186
open scoped ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
def W (c t : ℝ) := if t ≤ c then t else 2*t-c-t*Real.log (t/c)
variable {c z t : ℝ}

theorem initial_approx {x : ℝ} (hx : x ≤ 1) : dickmanApproximation 1 x = 1 := by
  change 1 - (∫ v in (1:ℝ)..max 1 x, dickmanApproximation 0 (v-1) / max 1 v) = 1
  rw [max_eq_left hx,intervalIntegral.integral_same,sub_zero]

theorem dickman_log (hl : 1 < z) (hu : z ≤ 2) : dickmanRho z = 1-Real.log z := by
  have hn : ⌈z⌉₊ = 2 := (Nat.ceil_eq_iff (by decide : 2 ≠ 0)).mpr
    ⟨by simpa using hl,by simpa using hu⟩
  rw [dickmanRho,ite_eq_right (not_lt.mpr (zero_le_one.trans hl.le)),hn]
  change 1 - (∫ v in (1:ℝ)..max 1 z, dickmanApproximation 1 (v-1) / max 1 v) = _
  rw [max_eq_right hl.le]
  have he : (∫ v in (1:ℝ)..z, dickmanApproximation 1 (v-1) / max 1 v) =
      ∫ v in (1:ℝ)..z, 1 / v := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le hl.le] at hv
    dsimp only
    rw [initial_approx (by linarith only [hv.2,hu] : v-1 ≤ 1),max_eq_right hv.1]
  rw [he,integral_one_div_of_pos zero_lt_one (zero_lt_one.trans hl),
    div_one]

theorem dickman_int {x y : ℝ} (hx : 0 ≤ x) :
    IntegrableOn dickmanRho (Set.Ico x y) volume := by
  have he : ContinuousOn dickmanRho (Set.Icc x y) :=
    dickmanRho_analytic.2.2.1.mono fun _ h => hx.trans h.1
  exact he.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

theorem dickman_one (hl : 0 ≤ z) (hu : z ≤ 1) :
    (∫ v in Set.Ico (0:ℝ) z, dickmanRho v ∂volume) = z := by
  have he : Set.EqOn dickmanRho (fun _ => (1:ℝ)) (Set.Ico 0 z) :=
    fun v hv => dickmanRho_analytic.2.1 v ⟨hv.1,hv.2.le.trans hu⟩
  rw [setIntegral_congr_fun measurableSet_Ico he,setIntegral_const,
    Real.volume_real_Ico_of_le hl,smul_eq_mul,mul_one,sub_zero]

theorem dickman_two (hl : 1 < z) (hu : z ≤ 2) :
    (∫ v in Set.Ico (0:ℝ) z, dickmanRho v ∂volume) = 2*z-1-z*Real.log z := by
  have h₀ := sub_nonneg.mpr hl.le
  have h₁ : z-1 ≤ z := sub_le_self _ zero_le_one
  have hr := dickmanRho_analytic.2.2.2.2.2.2.2 z (zero_le_one.trans hl.le)
  rw [max_eq_right h₀] at hr
  have hd : Disjoint (Set.Ico 0 (z-1)) (Set.Ico (z-1) z) :=
    Set.disjoint_left.mpr fun _ hu hv => hu.2.not_ge hv.1
  rw [←Set.Ico_union_Ico_eq_Ico h₀ h₁,
    setIntegral_union hd measurableSet_Ico (dickman_int le_rfl) (dickman_int h₀),
    dickman_one h₀ (by linarith only [hu])]
  have hw : (∫ v in Set.Ico (z-1) z, dickmanRho v ∂volume) = z*dickmanRho z := by
    rw [integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le h₁]
    exact hr.symm
  rw [hw,dickman_log hl hu]
  ring

theorem W_eq (hc : 0 < c) (ht : 0 ≤ t) (hu : t ≤ 2*c) :
    (∫ v in Set.Ico (0:ℝ) t, dickmanRho (v/c) ∂volume) = W c t := by
  have hz := div_nonneg ht hc.le
  rw [integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_div dickmanRho hc.ne',zero_div,
    intervalIntegral.integral_of_le hz,←integral_Ico_eq_integral_Ioc,smul_eq_mul,W]
  by_cases h : t ≤ c
  · rw [ite_eq_left h,dickman_one hz ((div_le_one hc).mpr h),mul_div_cancel₀ _ hc.ne']
  rw [ite_eq_right h,dickman_two ((one_lt_div hc).mpr (not_le.mp h)) ((div_le_iff₀ hc).mpr hu)]
  field_simp

#print axioms initial_approx
#print axioms dickman_log
#print axioms dickman_int
#print axioms dickman_one
#print axioms dickman_two
#print axioms W_eq
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_rough_base.md §1. Physical one-mark cap, true cell
measure for the 1422 supported labels, and a uniform unweighted bound
on the exact same sample. -/
open MeasureTheory PrimeGap186
open scoped ENNReal Classical
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
open Insertion (Config)
def cap : ℝ := 0.1499
def mass (j : ℕ) :=
  (W cap (((j:ℝ)+1)*step) - W cap ((j:ℝ)*step))/step
def boxAt (j : ℕ) : Set Config := length ⁻¹' cell j
theorem cap_pos : 0 < cap := by norm_num [cap]
theorem step_pos : 0 < step := by norm_num [step]
theorem cell_meas (j : ℕ) : MeasurableSet (cell j) := measurableSet_Ico
theorem boxAt_meas (j : ℕ) : MeasurableSet (boxAt j) :=
  (cell_meas j).preimage length_meas
theorem cell_nonneg (j : ℕ) : cell j ⊆ Set.Ici (0:ℝ) := fun _ h =>
  le_trans (mul_nonneg (Nat.cast_nonneg _) step_pos.le) h.1

theorem cell_volume (j : ℕ) : volume (cell j) = ENNReal.ofReal step := by
  rw [cell,Real.volume_Ico]
  exact congrArg ENNReal.ofReal (by ring)

theorem cap_cell (j : ℕ) : law cap (boxAt j) = ∫⁻ t in cell j, profile cap t ∂volume := by
  rw [boxAt,←Measure.map_apply length_meas (cell_meas j),cap_mass cap_pos,
    withDensity_apply _ (cell_meas j),Measure.restrict_restrict_of_subset (cell_nonneg j)]

theorem unweighted_le (j : ℕ) : law cap (boxAt j) ≤ ENNReal.ofReal step := by
  rw [cap_cell]
  have he : (∫⁻ _ in cell j, (1:ℝ≥0∞) ∂volume) = ENNReal.ofReal step := by
    rw [setLIntegral_const,one_mul,cell_volume]
  exact (lintegral_mono (g:=fun _ => 1) (fun r => profile_le cap r)).trans_eq he

theorem scaled_int {x y : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun t => dickmanRho (t/cap)) (Set.Ico x y) volume := by
  have he : ContinuousOn (fun t => dickmanRho (t/cap)) (Set.Icc x y) :=
    dickmanRho_analytic.2.2.1.comp (continuous_id.div_const _).continuousOn
      (fun _ ht => div_nonneg (hx.trans ht.1) cap_pos.le)
  exact he.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

theorem scaled_interval {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hu : y ≤ 2*cap) :
    (∫ v in Set.Ico x y, dickmanRho (v/cap) ∂volume) = W cap y-W cap x := by
  have hd : Disjoint (Set.Ico (0:ℝ) x) (Set.Ico x y) :=
    Set.disjoint_left.mpr fun _ hu hv => hu.2.not_ge hv.1
  have he := W_eq cap_pos (hx.trans hy) hu
  rw [←Set.Ico_union_Ico_eq_Ico hx hy,
    setIntegral_union hd measurableSet_Ico (scaled_int le_rfl) (scaled_int hx),
    W_eq cap_pos hx (hy.trans hu)] at he
  exact eq_sub_of_add_eq' he

theorem mass_exact {j : ℕ} (hj : j ≤ 1421) :
    (law cap).real (boxAt j) = step*mass j := by
  have hx := mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) step_pos.le
  have hy : (j:ℝ)*step ≤ ((j:ℝ)+1)*step := by rw [add_mul,one_mul]; exact le_add_of_nonneg_right step_pos.le
  have hu : ((j:ℝ)+1)*step ≤ 2*cap := by
    have h : (j:ℝ) ≤ 1421 := by exact_mod_cast hj
    norm_num [step,cap]
    linarith
  have he := ofReal_integral_eq_lintegral_ofReal
    (scaled_int (y:=((j:ℝ)+1)*step) hx)
    (ae_of_all _ fun t => (dickmanRho_analytic.2.2.2.2.2.1 (t/cap)).1)
  have hn := integral_nonneg (μ:=volume.restrict (cell j))
    (f:=fun t => dickmanRho (t/cap)) fun t => (dickmanRho_analytic.2.2.2.2.2.1 _).1
  rw [Measure.real,cap_cell]
  unfold cell profile
  unfold cell at hn
  rw [←he,ENNReal.toReal_ofReal hn,scaled_interval hx hy hu,mass,mul_div_cancel₀ _ step_pos.ne']

theorem mass_bounds {j : ℕ} (hj : j ≤ 1421) : 0 ≤ mass j ∧ mass j ≤ 1 := by
  have he := mass_exact hj
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (unweighted_le j)
  rw [ENNReal.toReal_ofReal step_pos.le] at hh
  change (law cap).real (boxAt j) ≤ step at hh
  rw [he] at hh
  have hz : 0 ≤ step*mass j := by rw [←he]; exact measureReal_nonneg
  exact ⟨nonneg_of_mul_nonneg_right hz step_pos,
    (mul_le_mul_iff_right₀ step_pos).mp (by simpa using hh)⟩

#print axioms cap_pos
#print axioms step_pos
#print axioms cell_meas
#print axioms boxAt_meas
#print axioms cell_nonneg
#print axioms cell_volume
#print axioms cap_cell
#print axioms unweighted_le
#print axioms scaled_int
#print axioms scaled_interval
#print axioms mass_exact
#print axioms mass_bounds
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_helmcert_smalltail.md §7. Product evaluation under the
original physical fragment laws, with one omitted exponential multiplier.
The induction on n is used exactly at the 37 physical positions. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
open Insertion (Config)
def fieldLaw (n : ℕ) : Measure (Fin n → Config) := Measure.pi fun _ => law cap
instance (n : ℕ) : IsFiniteMeasure (fieldLaw n) := by unfold fieldLaw; infer_instance
theorem integral_product (n : ℕ) (f : Fin n → Config → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ U, ∏ i, f i (U i) ∂fieldLaw n) = ∏ i, ∫⁻ X, f i X ∂law cap := by
  induction n with
  | zero => simp [fieldLaw,Measure.pi_empty_univ]
  | succ n ih =>
    let rest : (Fin n → Config) → ℝ≥0∞ := fun U => ∏ i : Fin n, f i.succ (U i)
    have hm : Measurable rest :=
      Finset.measurable_fun_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    let g : Config × (Fin n → Config) → ℝ≥0∞ := fun z => f 0 z.1 * rest z.2
    have hg : Measurable g := ((hf 0).comp measurable_fst).mul (hm.comp measurable_snd)
    have he := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n+1) => law cap) 0).lintegral_comp hg
    rw [lintegral_prod g hg.aemeasurable] at he
    refine Eq.trans (Eq.trans ?_ he) ?_
    · apply lintegral_congr
      intro U
      rw [Fin.prod_univ_succ]
      rfl
    have hw (X : Config) :
        (∫⁻ U, g (X,U) ∂fieldLaw n) = f 0 X * ∫⁻ U, rest U ∂fieldLaw n :=
      lintegral_const_mul (f 0 X) hm
    change (∫⁻ X, ∫⁻ U, g (X,U) ∂fieldLaw n ∂law cap) = _
    simp_rw [hw]
    rw [lintegral_mul_const _ (hf 0),Fin.prod_univ_succ]
    exact congrArg (fun x => (∫⁻ X, f 0 X ∂law cap) * x)
      (ih (fun i => f i.succ) (fun i => hf i.succ))

def plain (j : ℕ) := (boxAt j).indicator (1 : Config → ℝ≥0∞)
def penalized (j : ℕ) (b : ℝ) := probe j (14/b) ∘ read b

theorem plain_meas (j : ℕ) : Measurable (plain j) :=
  measurable_const.indicator (boxAt_meas j)
theorem penalized_meas (j : ℕ) (b : ℝ) : Measurable (penalized j b) :=
  (probe_meas _ _).comp (read_meas _)
theorem plain_value {j : ℕ} {X : Config} (hx : X ∈ boxAt j) : plain j X = 1 :=
  Set.indicator_of_mem hx _
theorem penalized_value {j : ℕ} {X : Config} (hx : X ∈ boxAt j) (b : ℝ) :
    penalized j b X = decay b (small b X) := by
  rw [penalized,Function.comp_apply,read,probe_on _ _ _ _ hx]
  simp [tilt,decay,curve,neg_div]

theorem plain_integral (j : ℕ) :
    (∫⁻ X, plain j X ∂law cap) ≤ ENNReal.ofReal step :=
  (lintegral_indicator_one (boxAt_meas j)).trans_le (unweighted_le j)

theorem penalized_integral {b B : ℝ} (hb : 0 < b) (hc : b ≤ cap)
    (hB : b ≤ B) (j : ℕ) :
    (∫⁻ X, penalized j b X ∂law cap) ≤ ENNReal.ofReal (charge B j) :=
  actual_cell_le hb hc hB j

#print axioms integral_product
#print axioms plain_meas
#print axioms penalized_meas
#print axioms plain_value
#print axioms penalized_value
#print axioms plain_integral
#print axioms penalized_integral
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_rough_tail.md §§1,3. Forty-five actual lower gates in
three blocks. A failure uses only the 36 retained physical positions. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
open Insertion (Config)
open Box (Owner)
open Sample (Field)

abbrev Gate := Fin 45
abbrev CellVector := Owner → ℕ
def tiny (l : Gate) : ℝ := 0.009 * (5/6:ℝ)^(l.val+1)
def block (l : Gate) : ℝ :=
  if l = 0 then 3/400 else if l = 1 then 1/160 else 1/192
def retained (l : Gate) (i : Owner) (U : Field) :=
  ∑ a ∈ univ.erase i, small (tiny l) (U a)
def shelf (x : CellVector) : Set Field := Set.pi Set.univ fun i => boxAt (x i)
def failed (x : CellVector) (l : Gate) (i : Owner) : Set Field :=
  shelf x ∩ {U | retained l i U < 1.8 * tiny l}
def fixedFactor : ℝ≥0∞ := ENNReal.ofReal (Real.exp 25.2)
def readOne (x : CellVector) (l : Gate) (i a : Owner) :=
  if a = i then plain (x a) else penalized (x a) (tiny l)

theorem tiny_pos (l : Gate) : 0 < tiny l := by unfold tiny; positivity
theorem block_le (l : Gate) : block l ≤ cap := by
  unfold block
  split_ifs <;> norm_num [cap]
theorem tiny_block (l : Gate) : tiny l ≤ block l := by
  by_cases h₀ : l = 0
  · subst l
    norm_num [tiny,block]
  by_cases h₁ : l = 1
  · subst l
    norm_num [tiny,block]
  rw [block,ite_eq_right h₀,ite_eq_right h₁]
  have hn : l.val ≠ 0 := fun h => h₀ (Fin.ext h)
  have hh : l.val ≠ 1 := fun h => h₁ (Fin.ext h)
  have he : 3 ≤ l.val+1 := by omega
  have hp : (5/6:ℝ)^(l.val+1) ≤ (5/6:ℝ)^3 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) he
  exact (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 0.009)).trans (by norm_num)

theorem tiny_cap (l : Gate) : tiny l ≤ cap := (tiny_block l).trans (block_le l)
theorem block_pos (l : Gate) : 0 < block l := (tiny_pos l).trans_le (tiny_block l)
theorem shelf_meas (x : CellVector) : MeasurableSet (shelf x) :=
  MeasurableSet.univ_pi fun _ => boxAt_meas _
theorem retained_meas (l : Gate) (i : Owner) : Measurable (retained l i) :=
  Finset.measurable_fun_sum _ fun a _ => (small_meas _).comp (measurable_pi_apply a)
theorem failed_meas (x : CellVector) (l : Gate) (i : Owner) :
    MeasurableSet (failed x l i) :=
  (shelf_meas x).inter (measurableSet_lt (retained_meas _ _) measurable_const)
theorem readOne_meas (x : CellVector) (l : Gate) (i a : Owner) :
    Measurable (readOne x l i a) := by
  unfold readOne
  split
  · exact plain_meas _
  exact penalized_meas _ _

theorem failure_cost (l : Gate) (i : Owner) (U : Field)
    (hf : retained l i U < 1.8*tiny l) :
    1 ≤ fixedFactor * ∏ a ∈ univ.erase i, decay (tiny l) (small (tiny l) (U a)) := by
  let g (a : Owner) := (-14/tiny l)*small (tiny l) (U a)
  have hg : 0 ≤ 25.2 + ∑ a ∈ univ.erase i, g a := by
    unfold g
    rw [←mul_sum,←retained]
    have hs := tiny_pos l
    have hw := mul_lt_mul_of_neg_left hf
      (div_neg_of_neg_of_pos (by norm_num : (-14:ℝ) < 0) hs)
    rw [show -14/tiny l * (1.8*tiny l) = -25.2 by field_simp; ring] at hw
    linarith only [hw]
  have h := ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr hg)
  rw [ENNReal.ofReal_one,Real.exp_add,Real.exp_sum,ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)] at h
  exact h

theorem readOne_cover (x : CellVector) (l : Gate) (i : Owner) (U : Field) :
    (failed x l i).indicator (1 : Field → ℝ≥0∞) U ≤
      fixedFactor * ∏ a : Owner, readOne x l i a (U a) := by
  by_cases hf : U ∈ failed x l i
  · rw [Set.indicator_of_mem hf,Pi.one_apply,
      ←mul_prod_erase _ _ (mem_univ i),readOne,ite_eq_left rfl,
      plain_value (hf.1 i (Set.mem_univ _)),one_mul]
    refine (failure_cost l i U hf.2).trans_eq (congrArg (fun z => fixedFactor*z) ?_)
    refine prod_congr rfl fun a ha => ?_
    rw [readOne,ite_eq_right (mem_erase.mp ha).1]
    exact (penalized_value (hf.1 a (Set.mem_univ _)) (tiny l)).symm
  rw [Set.indicator_of_notMem hf]
  exact zero_le

#print axioms tiny_pos
#print axioms block_le
#print axioms tiny_block
#print axioms tiny_cap
#print axioms block_pos
#print axioms shelf_meas
#print axioms retained_meas
#print axioms failed_meas
#print axioms readOne_meas
#print axioms failure_cost
#print axioms readOne_cover
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_rough_tail.md §3. Positive product expansion, including
the entire singleton layer of the epsilon correction. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
open Insertion (Config)
open Box (Owner)
open Sample (Field)
def epsilon : ℝ≥0∞ := ENNReal.ofReal (1/500)
def paid (B : ℝ) (x : CellVector) (a : Owner) := ENNReal.ofReal (charge B (x a))
def estimate (B : ℝ) (x : CellVector) :=
  ∏ a : Owner, (epsilon * ENNReal.ofReal step + paid B x a)
def failedAny (x : CellVector) (i : Owner) := ⋃ l : Gate, failed x l i

theorem factor_product (x : CellVector) (l : Gate) (i : Owner) :
    (∏ a, ∫⁻ X, readOne x l i a X ∂law cap) ≤
      ENNReal.ofReal step * ∏ a ∈ univ.erase i, paid (block l) x a := by
  rw [←mul_prod_erase _ _ (mem_univ i)]
  refine mul_le_mul' ?_ (Finset.prod_le_prod fun a ha => ?_)
  · rw [readOne,ite_eq_left rfl]
    exact plain_integral _
  rw [readOne,ite_eq_right (mem_erase.mp ha).1]
  exact penalized_integral (tiny_pos l) (tiny_cap l) (tiny_block l) _

theorem failed_bound (x : CellVector) (l : Gate) (i : Owner) :
    fieldLaw 37 (failed x l i) ≤ fixedFactor *
      (ENNReal.ofReal step * ∏ a ∈ univ.erase i, paid (block l) x a) := by
  rw [←lintegral_indicator_one (failed_meas x l i)]
  refine le_trans (lintegral_mono (readOne_cover x l i)) ?_
  rw [lintegral_const_mul' _ _ (show fixedFactor ≠ ∞ from ENNReal.ofReal_ne_top),
    integral_product 37 _ (readOne_meas x l i)]
  exact mul_le_mul' le_rfl (factor_product x l i)

theorem singletons (B : ℝ) (x : CellVector) :
    epsilon * ∑ i : Owner, (ENNReal.ofReal step * ∏ a ∈ univ.erase i, paid B x a) ≤
      estimate B x := by
  let f : Owner → Finset Owner := fun i => {i}
  have hi : Function.Injective f := by
    intro i j he
    simpa [f] using he
  have hs : univ.image f ⊆ (univ : Finset Owner).powerset := fun s _ =>
    mem_powerset.mpr (subset_univ s)
  rw [mul_sum,estimate,prod_add]
  refine sum_le_sum_of_injOn f hi.injOn hs (fun i _ => ?_) (fun _ _ _ => zero_le)
  simp only [f,prod_singleton,sdiff_singleton_eq_erase,mul_assoc]
  exact le_rfl

theorem failed_sum (x : CellVector) (l : Gate) :
    epsilon * ∑ i : Owner, fieldLaw 37 (failed x l i) ≤ fixedFactor * estimate (block l) x := by
  refine le_trans (mul_le_mul' le_rfl (sum_le_sum fun i _ => failed_bound x l i)) ?_
  rw [←mul_sum,mul_left_comm epsilon]
  exact mul_le_mul' le_rfl (singletons (block l) x)

theorem union_bound (x : CellVector) (i : Owner) :
    fieldLaw 37 (failedAny x i) ≤ ∑ l : Gate, fieldLaw 37 (failed x l i) := by
  simpa only [failedAny,tsum_fintype] using
    (measure_iUnion_le (μ:=fieldLaw 37) (fun l => failed x l i))

theorem all_gates (x : CellVector) :
    epsilon * ∑ i : Owner, fieldLaw 37 (failedAny x i) ≤
      fixedFactor * ∑ l : Gate, estimate (block l) x := by
  refine le_trans (mul_le_mul' le_rfl (sum_le_sum fun i _ => union_bound x i)) ?_
  rw [sum_comm,mul_sum,mul_sum]
  exact sum_le_sum fun l _ => failed_sum x l

#print axioms factor_product
#print axioms failed_bound
#print axioms singletons
#print axioms failed_sum
#print axioms union_bound
#print axioms all_gates
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_rough_tiny.py block values (1,1), (2,2), (3,45).
After division by h^37 the product uses (v_j+1/500), with v_j
the actual integral difference divided by h. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
open Box (Owner)
def axis (B : ℝ) (j : ℕ) := charge B j / step + 1/500
def batch (B : ℝ) (x : CellVector) := ∏ i : Owner, axis B (x i)
def grouped (x : CellVector) :=
  batch (3/400) x + batch (1/160) x + 43*batch (1/192) x
def measured (x : CellVector) :=
  ∑ i : Owner, (fieldLaw 37).real (failedAny x i)

theorem axis_nonneg {B : ℝ} (hB : 0 < B) (j : ℕ) : 0 ≤ axis B j :=
  add_nonneg (div_nonneg (charge_nn hB j) step_pos.le) (by norm_num)
theorem batch_nonneg {B : ℝ} (hB : 0 < B) (x : CellVector) : 0 ≤ batch B x :=
  prod_nonneg fun _ _ => axis_nonneg hB _

theorem estimate_eq {B : ℝ} (hB : 0 < B) (x : CellVector) :
    estimate B x = ENNReal.ofReal (step^37 * batch B x) := by
  have he (i : Owner) : epsilon * ENNReal.ofReal step + paid B x i =
      ENNReal.ofReal (step * axis B (x i)) := by
    rw [epsilon,paid,←ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/500),
      ←ENNReal.ofReal_add (mul_nonneg (by norm_num) step_pos.le) (charge_nn hB _)]
    simp only [axis,mul_add,mul_div_cancel₀ _ step_pos.ne']
    congr 1
    ring
  simp_rw [estimate,he]
  rw [←ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg step_pos.le
    (axis_nonneg hB (x i))),prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rfl

theorem batch_groups (x : CellVector) :
    (∑ l : Gate, batch (block l) x) = grouped x := by
  let t := (univ : Finset Gate).erase 0
  have ht : (1 : Gate) ∈ t := mem_erase.mpr ⟨by decide,mem_univ _⟩
  have he (l : Gate) (hl : l ∈ t.erase 1) : batch (block l) x = batch (1/192) x := by
    have h₁ := (mem_erase.mp hl).1
    have h₀ := (mem_erase.mp (mem_erase.mp hl).2).1
    rw [block,ite_eq_right h₀,ite_eq_right h₁]
  have hcard : (t.erase 1).card = 43 := by
    rw [card_erase_of_mem ht,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  rw [←sum_erase_add _ _ (mem_univ (0 : Gate)),←sum_erase_add t _ ht,
    sum_congr (s₁:=t.erase 1) rfl he,sum_const,hcard,nsmul_eq_mul,
    show block 0 = 3/400 from rfl,show block 1 = 1/160 from rfl,grouped]
  ring

theorem measured_cast (x : CellVector) :
    ENNReal.ofReal (measured x) = ∑ i : Owner, fieldLaw 37 (failedAny x i) := by
  rw [measured,ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)]
  exact sum_congr rfl fun _ _ => ENNReal.ofReal_toReal (measure_ne_top _ _)

theorem normalized_gates (x : CellVector) :
    measured x / step^37 ≤ Real.exp 25.2 / (1/500) * grouped x := by
  have h := all_gates x
  have hn (l : Gate) (_ : l ∈ univ) : 0 ≤ step^37 * batch (block l) x :=
    mul_nonneg (pow_nonneg step_pos.le _) (batch_nonneg (block_pos l) _)
  have hg : 0 ≤ grouped x := by
    rw [←batch_groups]
    exact sum_nonneg fun l _ => batch_nonneg (block_pos l) _
  simp_rw [fun l => estimate_eq (block_pos l) x] at h
  rw [←measured_cast,epsilon,fixedFactor,←ENNReal.ofReal_sum_of_nonneg hn,←mul_sum,
    batch_groups,←ENNReal.ofReal_mul (Real.exp_pos _).le,
    ←ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/500)] at h
  have hh := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.exp_pos _).le (mul_nonneg (pow_nonneg step_pos.le _) hg))).mp h
  rw [div_le_iff₀ (pow_pos step_pos _)]
  linarith only [hh]

#print axioms axis_nonneg
#print axioms batch_nonneg
#print axioms estimate_eq
#print axioms batch_groups
#print axioms measured_cast
#print axioms normalized_gates
end
end PrimeGap37.Helmert.SmallTail

end

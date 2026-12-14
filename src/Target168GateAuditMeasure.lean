import Target168GateAuditPnt
section


/-! target168_gateaudit_spectrum.md §1.  Prime band [x^.089,x²).
The harmonic sum is 186:36770 at the constant test 1. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}

def eta : ℝ := 0.089
def delta : ℝ := 0.0445

theorem eta_pos : 0 < eta := by norm_num [eta]
theorem eta_lt : eta < 2 := by norm_num [eta]
theorem delta_pos : 0 < delta := by norm_num [delta]
theorem delta_twice : delta+delta = eta := by norm_num [delta,eta]

def band (x a b : ℝ) : Finset ℕ :=
  (Nat.primesBelow (Nat.ceil (x ^ b))).filter (fun p : ℕ => x ^ a ≤ (p : ℝ))
def primes (x : ℝ) : Finset ℕ := band x eta 2
def atom (x : ℝ) (p : ℕ) : FiniteMeasure ℝ :=
  ⟨Measure.dirac (Real.logb x (p : ℝ)),by infer_instance⟩
def single (x : ℝ) : FiniteMeasure ℝ :=
  ∑ p ∈ primes x, ((p : ℝ)⁻¹).toNNReal • atom x p

theorem mem_band (hx : 1 < x) (a b : ℝ) (p : ℕ) :
    p ∈ band x a b ↔ p.Prime ∧ Real.logb x (p:ℝ) ∈ Set.Ico a b := by
  rw [band,Finset.mem_filter,Nat.mem_primesBelow,Nat.lt_ceil]
  by_cases hp : p.Prime
  · have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
    rw [Set.mem_Ico,Real.le_logb_iff_rpow_le hx hp',Real.logb_lt_iff_lt_rpow hx hp']
    tauto
  tauto

theorem integral_single (x : ℝ) (f : ℝ → ℝ) :
    (∫ t, f t ∂(single x : Measure ℝ)) =
      ∑ p ∈ primes x, (p : ℝ)⁻¹ * f (Real.logb x (p : ℝ)) := by
  rw [single,FiniteMeasure.toMeasure_sum,integral_finsetSum_measure]
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    change (∫ t, f t ∂(((p : ℝ)⁻¹).toNNReal • Measure.dirac (Real.logb x (p : ℝ)))) = _
    rw [integral_smul_nnreal_measure,integral_dirac,NNReal.smul_def,
      Real.coe_toNNReal _ (by positivity),smul_eq_mul]
  intro p _
  change Integrable f (((p : ℝ)⁻¹).toNNReal • Measure.dirac (Real.logb x (p : ℝ)))
  exact (integrable_dirac (by finiteness)).smul_measure_nnreal

theorem single_real (x : ℝ) (s : Set ℝ) (hs : MeasurableSet s) :
    (single x : Measure ℝ).real s =
      ∑ p ∈ (primes x).filter (fun p : ℕ => Real.logb x (p:ℝ) ∈ s), (p : ℝ)⁻¹ := by
  rw [←integral_indicator_one hs,integral_single,Finset.sum_filter]
  simp only [Set.indicator_apply,Pi.one_apply,mul_ite,mul_one,mul_zero]

theorem clip (hx : 1 < x) (a b : ℝ) :
    (primes x).filter (fun p : ℕ => Real.logb x (p:ℝ) ∈ Set.Ico a b) =
      band x (a ⊔ eta) (b ⊓ 2) := by
  ext p
  rw [Finset.mem_filter,primes,mem_band hx,mem_band hx,←Set.Ico_inter_Ico,Set.mem_inter_iff]
  tauto

theorem band_limit (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun x : ℝ => ∑ p ∈ band x a b, (p:ℝ)⁻¹) atTop
      (𝓝 (∫ t in Set.Ico a b, t⁻¹)) := by
  have h := PrimeGap186.prime_band_logarithmic_weight_tendsto a b ha hab
    (fun _ => 1) (fun _ => 0) (by intro t _; exact hasDerivAt_const t (1 : ℝ))
      continuousOn_const
  rw [integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le hab]
  simpa only [one_div,band] using h

theorem clip_limit (a b : ℝ) :
    Tendsto (fun x : ℝ => (single x : Measure ℝ).real (Set.Ico a b)) atTop
      (𝓝 (∫ t in Set.Ico a b ∩ Set.Ico eta 2, t⁻¹)) := by
  rw [Set.Ico_inter_Ico]
  have h : Tendsto (fun x : ℝ => ∑ p ∈ band x (a ⊔ eta) (b ⊓ 2), (p:ℝ)⁻¹) atTop
      (𝓝 (∫ t in Set.Ico (a ⊔ eta) (b ⊓ 2), t⁻¹)) := by
    by_cases hab : a ⊔ eta ≤ b ⊓ 2
    · exact band_limit _ _ (eta_pos.trans_le le_sup_right) hab
    have he : Set.Ico (a ⊔ eta) (b ⊓ 2) = ∅ := Set.Ico_eq_empty_iff.mpr (not_lt.mpr (le_of_not_ge hab))
    rw [he,setIntegral_empty]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have hp : band x (a ⊔ eta) (b ⊓ 2) = ∅ := by
      ext p
      simp only [mem_band hx,he,Set.notMem_empty,and_false,Finset.notMem_empty]
    rw [hp,Finset.sum_empty]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  rw [single_real _ _ measurableSet_Ico]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  rw [←clip hx a b]
  ext p
  simp only [Finset.mem_filter]

#print axioms eta_pos
#print axioms eta_lt
#print axioms delta_pos
#print axioms delta_twice
#print axioms mem_band
#print axioms integral_single
#print axioms single_real
#print axioms clip
#print axioms band_limit
#print axioms clip_limit
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_spectrum.md §1. The reciprocal density on [.089,2)
and portmanteau as in 186:140765–140960. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}

theorem inv_band : Integrable (fun t : ℝ => t⁻¹) (volume.restrict (Set.Ico eta 2)) := by
  rw [restrict_Ico_eq_restrict_Icc]
  exact (continuousOn_id.inv₀ (fun _ h => (eta_pos.trans_le h.1).ne')).integrableOn_compact
    isCompact_Icc

def axis : FiniteMeasure ℝ :=
  ⟨(volume.restrict (Set.Ico eta 2)).withDensity (fun t : ℝ => ENNReal.ofReal (t⁻¹)),
    isFiniteMeasure_withDensity_ofReal inv_band.2⟩

theorem axis_real (s : Set ℝ) (hs : MeasurableSet s) :
    (axis : Measure ℝ).real s = ∫ t in s ∩ Set.Ico eta 2, t⁻¹ := by
  rw [←setIntegral_one_eq_measureReal]
  change (∫ _t in s, (1:ℝ) ∂(volume.restrict (Set.Ico eta 2)).withDensity
    (fun t : ℝ => ENNReal.ofReal (t⁻¹))) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
    (.of_forall (by intro t; exact ENNReal.ofReal_lt_top)) _ hs,Measure.restrict_restrict hs]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (hs.inter measurableSet_Ico)] with t ht
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (eta_pos.le.trans ht.2.1)),smul_eq_mul,mul_one]

theorem axis_mass : (axis.mass : ℝ) = Real.log (2/eta) := by
  rw [FiniteMeasure.mass,←FiniteMeasure.measureReal_eq_coe_coeFn,axis_real _ MeasurableSet.univ,
    Set.univ_inter,integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le eta_lt.le]
  exact integral_inv_of_pos eta_pos (by norm_num)

theorem axis_positive : axis.mass ≠ 0 := by
  apply ne_of_gt
  apply NNReal.coe_pos.mp
  rw [axis_mass]
  exact Real.log_pos ((lt_div_iff₀ eta_pos).mpr (by simpa using eta_lt))

theorem single_mass (x : ℝ) : ((single x).mass : ℝ) = ∑ p ∈ primes x, (p:ℝ)⁻¹ := by
  rw [FiniteMeasure.mass,←FiniteMeasure.measureReal_eq_coe_coeFn,
    single_real _ _ MeasurableSet.univ]
  simp

theorem mass_limit :
    Tendsto (fun x : ℝ => (single x).mass) atTop (𝓝 axis.mass) := by
  apply NNReal.tendsto_coe.mp
  have h := band_limit eta 2 eta_pos eta_lt.le
  rw [integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le eta_lt.le,
    integral_inv_of_pos eta_pos (by norm_num)] at h
  simpa only [single_mass,axis_mass,primes] using h

theorem ico_limit (a b : ℝ) :
    Tendsto (fun x : ℝ => (single x) (Set.Ico a b)) atTop (𝓝 (axis (Set.Ico a b))) := by
  apply NNReal.tendsto_coe.mp
  have h := clip_limit a b
  rw [←axis_real _ measurableSet_Ico] at h
  simpa only [FiniteMeasure.measureReal_eq_coe_coeFn] using h

theorem normalized_limit :
    Tendsto (fun x : ℝ => (single x).normalize) atTop (𝓝 axis.normalize) := by
  have hn := (FiniteMeasure.mass_nonzero_iff axis).mp axis_positive
  have ev := (mass_limit.eventually_ne axis_positive).mono fun x h =>
    (FiniteMeasure.mass_nonzero_iff (single x)).mp h
  let S : Set (Set ℝ) := {s | ∃ a b : ℝ, Set.Ico a b = s}
  have spi : IsPiSystem S := by
    rintro _ ⟨a,b,rfl⟩ _ ⟨d,e,rfl⟩ _
    exact ⟨_,_,Set.Ico_inter_Ico.symm⟩
  apply spi.tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨a,b,rfl⟩
    exact measurableSet_Ico
  · intro u hu t ht
    obtain ⟨r,hr,hru⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds ht)
    refine ⟨Set.Ico (t-r) (t+r),⟨_,_,rfl⟩,Ico_mem_nhds_iff.mpr ⟨by linarith,by linarith⟩,?_⟩
    rw [Real.closedBall_eq_Icc] at hru
    exact Set.Ico_subset_Icc_self.trans hru
  rintro _ ⟨a,b,rfl⟩
  have h := (mass_limit.inv₀ axis_positive).mul (ico_limit a b)
  rw [←FiniteMeasure.normalize_eq_of_nonzero axis hn] at h
  refine h.congr' ?_
  filter_upwards [ev] with x hx
  exact ((single x).normalize_eq_of_nonzero hx _).symm

theorem single_limit : Tendsto single atTop (𝓝 axis) :=
  FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass
    normalized_limit mass_limit

#print axioms inv_band
#print axioms axis_real
#print axioms axis_mass
#print axioms axis_positive
#print axioms single_mass
#print axioms mass_limit
#print axioms ico_limit
#print axioms normalized_limit
#print axioms single_limit
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_spectrum.md §1. Identify the product measure by
testing measurable rectangles. Its absolute continuity will let us
ignore the actual finite list of cut hyperplanes. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}

abbrev cube (n : ℕ) := Fin n → ℝ
abbrev multi (n : ℕ) : Measure (cube n) := Measure.pi (fun _ : Fin n => (axis : Measure ℝ))
def box (n : ℕ) : Set (cube n) := Set.univ.pi (fun _ => Set.Ico eta 2)
def density (t : cube n) : ℝ := ∏ i, (t i)⁻¹

theorem meas_box (n : ℕ) : MeasurableSet (box n) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

theorem density_nonneg {t : cube n} (ht : t ∈ box n) : 0 ≤ density t :=
  Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (eta_pos.le.trans (ht i (Set.mem_univ i)).1))

theorem int_density (n : ℕ) : Integrable density (volume.restrict (box n)) := by
  rw [box,volume_pi,Measure.restrict_pi_pi]
  exact Integrable.fintype_prod (f := fun (_ : Fin n) (t : ℝ) => t⁻¹) (fun _ => inv_band)

def reciprocal (n : ℕ) : FiniteMeasure (cube n) :=
  ⟨(volume.restrict (box n)).withDensity (fun t => ENNReal.ofReal (density t)),
    isFiniteMeasure_withDensity_ofReal (int_density n).2⟩

theorem reciprocal_integral (g : cube n → ℝ) (s : Set (cube n)) (hs : MeasurableSet s) :
    (∫ t in s, g t ∂(reciprocal n : Measure (cube n))) =
      ∫ t in s ∩ box n, density t * g t := by
  change (∫ t in s, g t ∂(volume.restrict (box n)).withDensity
    (fun t => ENNReal.ofReal (density t))) = _
  have hm : Measurable (fun t : cube n => ENNReal.ofReal (density t)) := by
    unfold density
    fun_prop
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hm
    (.of_forall (by intro t; exact ENNReal.ofReal_lt_top)) g hs,Measure.restrict_restrict hs]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (hs.inter (meas_box n))] with t ht
  rw [ENNReal.toReal_ofReal (density_nonneg ht.2),smul_eq_mul]

theorem reciprocal_real (s : Set (cube n)) (hs : MeasurableSet s) :
    (reciprocal n : Measure (cube n)).real s = ∫ t in s ∩ box n, density t := by
  rw [←setIntegral_one_eq_measureReal,reciprocal_integral _ _ hs]
  simp

theorem multi_eq (n : ℕ) : multi n = (reciprocal n : Measure (cube n)) := by
  apply Measure.pi_eq
  intro s hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top (fun _ _ => measure_ne_top _ _))).mp
  rw [ENNReal.toReal_prod]
  change (reciprocal n : Measure (cube n)).real (Set.univ.pi s) =
    ∏ i, (axis : Measure ℝ).real (s i)
  rw [reciprocal_real _ (MeasurableSet.univ_pi hs)]
  simp_rw [axis_real _ (hs _)]
  rw [box,←Set.pi_inter_distrib,volume_pi,Measure.restrict_pi_pi]
  exact integral_fin_nat_prod_eq_prod (fun (_ : Fin n) (r : ℝ) => r⁻¹)

theorem multi_abs (n : ℕ) : multi n ≪ volume := by
  rw [multi_eq]
  exact (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict

theorem multi_integral (g : cube n → ℝ) :
    (∫ t, g t ∂multi n) = ∫ t in box n, density t * g t := by
  rw [multi_eq]
  simpa only [setIntegral_univ,Set.univ_inter] using
    reciprocal_integral g Set.univ MeasurableSet.univ

#print axioms meas_box
#print axioms density_nonneg
#print axioms int_density
#print axioms reciprocal_integral
#print axioms reciprocal_real
#print axioms multi_eq
#print axioms multi_abs
#print axioms multi_integral
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_spectrum.md §1. Same normalization as the actual
ordered prefix and the exact 186 product integral. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}

abbrev listN (n : ℕ) := Fin n → ℕ
def tuples (n : ℕ) (x : ℝ) : Finset (listN n) :=
  Fintype.piFinset (fun _ : Fin n => primes x)
def logs (x : ℝ) (p : listN n) : cube n := fun i => Real.logb x (p i:ℝ)
def d (p : listN n) : ℕ := ∏ i, p i
def residual (t : cube n) : ℝ := 1 - ∑ i, t i
def append (t : cube n) (u : ℝ) : cube (n+1) := Fin.snoc t u
def finish (t : cube n) : cube (n+1) := append t (residual t)

theorem mass_normal (μ : FiniteMeasure ℝ) :
    μ.mass • (μ.normalize : Measure ℝ) = (μ : Measure ℝ) := by
  have h := congrArg (fun ν : FiniteMeasure ℝ => (ν : Measure ℝ))
    μ.self_eq_mass_smul_normalize
  simpa only [FiniteMeasure.toMeasure_smul,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure] using h.symm

theorem single_dirac (x : ℝ) :
    (single x : Measure ℝ) = ∑ p ∈ primes x,
      ((p:ℝ)⁻¹).toNNReal • Measure.dirac (Real.logb x (p:ℝ)) := by
  rw [single,FiniteMeasure.toMeasure_sum]
  exact Finset.sum_congr rfl (fun p _ => by rw [FiniteMeasure.toMeasure_smul]; rfl)

theorem prefix_integral (x : ℝ) (F : cube n → ℝ) (hF : Measurable F) :
    (∫ t, F t ∂Measure.pi (fun _ : Fin n => (single x : Measure ℝ))) =
      ∑ p ∈ tuples n x, (d p:ℝ)⁻¹ * F (logs x p) := by
  simp_rw [single_dirac]
  have h := PrimeGap186.integral_mix_pi n (primes x) (fun p => ((p:ℝ)⁻¹).toNNReal)
    (fun p => Real.logb x (p:ℝ)) F hF.stronglyMeasurable
  simpa only [tuples,d,Real.coe_toNNReal _ (inv_nonneg.mpr (Nat.cast_nonneg _)),
    Finset.prod_inv_distrib,Nat.cast_prod] using! h

theorem prefixes (F : cube n → ℝ) (hF : Measurable F)
    (hb : Bornology.IsBounded (Set.range F))
    (hc : ∀ᵐ t ∂multi n, ContinuousAt F t) :
    Tendsto (fun x : ℝ => ∑ p ∈ tuples n x, (d p:ℝ)⁻¹ * F (logs x p))
      atTop (𝓝 (∫ t, F t ∂multi n)) := by
  have h := PrimeGap186.tendsto_integral_pi_smul n (fun x => (single x).normalize)
    axis.normalize (fun x => (single x).mass) axis.mass axis_positive
    normalized_limit mass_limit F hF hb (by simp_rw [mass_normal]; exact hc)
  simp_rw [mass_normal,prefix_integral _ _ hF] at h
  exact h

theorem reciprocal_mass (n : ℕ) :
    Tendsto (fun x : ℝ => ∑ p ∈ tuples n x, (d p:ℝ)⁻¹) atTop
      (𝓝 ((multi n).real Set.univ)) := by
  have h := prefixes (n:=n) (fun _ => 1) measurable_const
    (by simp) (.of_forall fun _ => continuousAt_const)
  simpa only [mul_one,integral_const,smul_eq_mul] using h

theorem tuple_entries (hx : 1 < x) {p : listN n} (hp : p ∈ tuples n x) (i : Fin n) :
    (p i).Prime ∧ logs x p i ∈ Set.Ico eta 2 :=
  (mem_band hx _ _ _).mp (Fintype.mem_piFinset.mp hp i)

theorem d_pos (hx : 1 < x) {p : listN n} (hp : p ∈ tuples n x) : 0 < (d p:ℝ) :=
  Nat.cast_pos.mpr (Finset.prod_pos (fun i _ => (tuple_entries hx hp i).1.pos))

theorem residual_eq (hx : 1 < x) {p : listN n} (hp : p ∈ tuples n x) :
    residual (logs x p) = 1 - Real.logb x (d p:ℝ) := by
  rw [d,Nat.cast_prod,Real.logb_prod]
  · rfl
  exact fun i _ => (Nat.cast_pos.mpr (tuple_entries hx hp i).1.pos : (0:ℝ) < p i).ne'

#print axioms PrimeGap186.tendsto_integral_pi_smul
#print axioms PrimeGap186.integral_mix_pi
#print axioms PrimeGap186.tendsto_integral_of_weak_convergence

#print axioms mass_normal
#print axioms single_dirac
#print axioms prefix_integral
#print axioms prefixes
#print axioms reciprocal_mass
#print axioms tuple_entries
#print axioms d_pos
#print axioms residual_eq
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_spectrum.md §§2–3. 186:139188–139232 with
Fin 4, Fin 5, Fin.last 4 changed to Fin n, Fin (n+1), Fin.last n. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}

theorem affine_hyperplane_null (c : Fin n → ℝ) (d : ℝ)
    (hc : ∃ i, c i ≠ 0) : volume {t : Fin n → ℝ | (∑ i, c i * t i) = d} = 0 := by
  classical
  let s : AffineSubspace ℝ (Fin n → ℝ) :=
    (affineSpan ℝ ({d} : Set ℝ)).comap (dotProductBilin ℝ ℝ c).toAffineMap
  have hneq : s ≠ ⊤ := by
    intro hs
    have he (t : Fin n → ℝ) : (∑ i, c i * t i) = d := by
      simpa [s, dotProduct] using
        (hs.symm ▸ AffineSubspace.mem_top ℝ (Fin n → ℝ) t : t ∈ s)
    have hd : d = 0 := by
      simpa only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, eq_comm] using
        he (0 : Fin n → ℝ)
    obtain ⟨i, hi⟩ := hc
    have hz := he (Pi.single i 1)
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hd] at hz
    exact hi hz
  simpa [s, Set.preimage, dotProduct] using Measure.addHaar_affineSubspace volume s hneq

theorem snoc_affine_boundary_null (e : Fin (n+1) → ℝ) (d : ℝ)
    (he : ∃ i j, e i ≠ e j) :
    volume {t : Fin n → ℝ | (∑ i, e i * (Fin.snoc t (1 - ∑ k, t k) : Fin (n+1) → ℝ) i) = d} = 0 := by
  classical
  have he' : ∃ i : Fin n, e (Fin.castSucc i) ≠ e (Fin.last n) := by
    by_contra h
    simp only [not_exists, not_not] at h
    obtain ⟨i, j, hij⟩ := he
    have hc (k : Fin (n+1)) : e k = e (Fin.last n) := by
      refine Fin.lastCases ?_ (fun k' => ?_) k
      · rfl
      · exact h k'
    exact hij ((hc i).trans (hc j).symm)
  apply Eq.trans _ (affine_hyperplane_null (fun i => e (Fin.castSucc i) - e (Fin.last n))
    (d - e (Fin.last n)) (by obtain ⟨i, hi⟩ := he'; exact ⟨i, sub_ne_zero.mpr hi⟩))
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq]
  rw [Fin.sum_univ_castSucc (fun i : Fin (n+1) => e i * (Fin.snoc t (1 - ∑ k, t k) : Fin (n+1) → ℝ) i)]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hdist : (∑ i : Fin n, (e i.castSucc - e (Fin.last n)) * t i) =
      (∑ i : Fin n, e i.castSucc * t i) - e (Fin.last n) * (∑ i : Fin n, t i) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hdist]
  constructor <;> intro h <;> linarith


theorem residual_ne (n : ℕ) (hn : 0 < n) (b : ℝ) :
    ∀ᵐ t ∂multi n, residual t ≠ b := by
  have h := affine_hyperplane_null (fun _ : Fin n => (1:ℝ)) (1-b)
    ⟨⟨0,hn⟩,one_ne_zero⟩
  simp only [one_mul] at h
  apply ae_iff.mpr
  apply multi_abs n
  apply measure_mono_null _ h
  intro t ht
  simp only [Set.mem_ofPred_eq,not_not,residual] at ht ⊢
  linarith

theorem finish_sum (t : cube n) : (∑ i, finish t i) = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [finish,append,Fin.snoc_castSucc,Fin.snoc_last,residual]
  ring

theorem ae_affine (e : cube (n+1)) (b : ℝ) (he : ∃ i j, e i ≠ e j) :
    ∀ᵐ t ∂multi n, (∑ i, e i * finish t i) ≠ b := by
  apply ae_iff.mpr
  simp only [not_not]
  exact multi_abs n (snoc_affine_boundary_null e b he)

theorem ae_injective (n : ℕ) : ∀ᵐ t ∂multi n, Function.Injective (finish t) := by
  have h (i j : Fin (n+1)) : ∀ᵐ t ∂multi n, finish t i = finish t j → i = j := by
    by_cases hij : i = j
    · exact .of_forall fun _ _ => hij
    let e : cube (n+1) := Pi.single i 1 - Pi.single j 1
    have he : e i ≠ e j := by norm_num [e,hij,Ne.symm hij]
    filter_upwards [ae_affine e 0 ⟨i,j,he⟩] with t ht
    intro ht'
    exfalso
    apply ht
    simp only [e,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,Pi.single_apply,
      ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,
      ↓reduceIte,ht',sub_self]
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (h i))] with t ht
  exact fun i j => ht i j

theorem ae_subset (D : Finset (Fin (n+1))) (b : ℝ) (h0 : 0 < b) (h1 : b < 1) :
    ∀ᵐ t ∂multi n, (∑ i ∈ D, finish t i) ≠ b := by
  by_cases hE : D = ∅
  · exact .of_forall fun _ => by simpa only [hE,Finset.sum_empty] using h0.ne
  by_cases hU : D = Finset.univ
  · exact .of_forall fun t => by simpa only [hU,finish_sum] using h1.ne'
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hE
  have hj : ∃ j, j ∉ D := by
    by_contra! hall
    exact hU (Finset.eq_univ_of_forall hall)
  obtain ⟨j,hj⟩ := hj
  let e : cube (n+1) := fun k => if k ∈ D then 1 else 0
  have he : e i ≠ e j := by simp [e,hi,hj]
  filter_upwards [ae_affine e b ⟨i,j,he⟩] with t ht
  simpa [e,ite_mul,←Finset.sum_filter] using ht

#print axioms affine_hyperplane_null
#print axioms snoc_affine_boundary_null
#print axioms residual_ne
#print axioms finish_sum
#print axioms ae_affine
#print axioms ae_injective
#print axioms ae_subset
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_spectrum.md §2. Fixed prefix cutoff and
push-forward to the simplex. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}

abbrev Probe (n : ℕ) := BoundedContinuousFunction (cube (n+1)) ℝ
def tail (t : cube n) : ℝ := if delta ≤ residual t then (residual t)⁻¹ else 0

theorem residual_cont (n : ℕ) : Continuous (residual (n:=n)) := by
  unfold residual
  fun_prop

theorem finish_cont (n : ℕ) : Continuous (finish (n:=n)) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [finish,append,Fin.snoc_last] using residual_cont n
  simpa only [finish,append,Fin.snoc_castSucc] using
    (continuous_apply j : Continuous (fun t : cube n => t j))

theorem tail_meas (n : ℕ) : Measurable (tail (n:=n)) :=
  Measurable.ite (measurableSet_le measurable_const (residual_cont n).measurable)
    (residual_cont n).measurable.inv measurable_const

theorem tail_nonneg (t : cube n) : 0 ≤ tail t := by
  unfold tail
  split_ifs with ht
  · exact inv_nonneg.mpr (delta_pos.le.trans ht)
  exact le_rfl

theorem tail_norm (t : cube n) : ‖tail t‖ ≤ delta⁻¹ := by
  rw [Real.norm_of_nonneg (tail_nonneg t)]
  unfold tail
  split_ifs with ht
  · simpa only [one_div] using one_div_le_one_div_of_le delta_pos ht
  exact inv_nonneg.mpr delta_pos.le

theorem tail_ae (n : ℕ) (hn : 0 < n) : ∀ᵐ t ∂multi n, ContinuousAt tail t := by
  filter_upwards [residual_ne n hn delta] with t h
  rcases lt_or_gt_of_ne h with ht|ht
  · apply (show ContinuousAt (fun _ : cube n => (0:ℝ)) t from continuousAt_const).congr
    filter_upwards [(residual_cont n).continuousAt.eventually (gt_mem_nhds ht)] with y hy
    rw [tail,ite_eq_right (not_le.mpr hy)]
  apply ((residual_cont n).continuousAt.inv₀ (delta_pos.trans ht).ne').congr
  filter_upwards [(residual_cont n).continuousAt.eventually (lt_mem_nhds ht)] with y hy
  rw [tail,ite_eq_left (le_of_lt hy),Pi.inv_apply]

theorem tail_integrable (n : ℕ) : Integrable tail (multi n) :=
  Integrable.of_bound (tail_meas n).aestronglyMeasurable delta⁻¹ (.of_forall tail_norm)

def pre (n : ℕ) : FiniteMeasure (cube n) :=
  ⟨(multi n).withDensity (fun t => ENNReal.ofReal (tail t)),
    isFiniteMeasure_withDensity_ofReal (tail_integrable n).2⟩
def simplex (n : ℕ) : FiniteMeasure (cube (n+1)) := (pre n).map finish

theorem simplex_integral (g : cube (n+1) → ℝ) (hg : Measurable g) :
    (∫ z, g z ∂(simplex n : Measure (cube (n+1)))) =
      ∫ t, tail t * g (finish t) ∂multi n := by
  rw [simplex,FiniteMeasure.toMeasure_map,integral_map (finish_cont n).measurable.aemeasurable
    hg.aestronglyMeasurable]
  change (∫ t, g (finish t) ∂(multi n).withDensity (fun t => ENNReal.ofReal (tail t))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (tail_meas n).ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (tail_nonneg _),smul_eq_mul]

theorem simplex_ae {P : cube (n+1) → Prop} (hP : MeasurableSet {z | P z})
    (ha : ∀ᵐ t ∂multi n, P (finish t)) :
    ∀ᵐ z ∂(simplex n : Measure (cube (n+1))), P z := by
  rw [simplex,FiniteMeasure.toMeasure_map,ae_map_iff
    (finish_cont n).measurable.aemeasurable hP]
  apply ae_iff.mpr
  exact withDensity_absolutelyContinuous _ _ (ae_iff.mp ha)

def projected (x : ℝ) (g : Probe n) : ℝ :=
  ∑ p ∈ tuples n x, (d p:ℝ)⁻¹ * (tail (logs x p) * g (finish (logs x p)))

theorem projected_limit (hn : 0 < n) (g : Probe n) :
    Tendsto (fun x => projected x g) atTop
      (𝓝 (∫ z, g z ∂(simplex n : Measure (cube (n+1))))) := by
  rw [simplex_integral _ g.continuous.measurable]
  have hc := g.continuous.comp (finish_cont n)
  apply prefixes _ ((tail_meas n).mul hc.measurable)
  · apply isBounded_iff_forall_norm_le.mpr
    refine ⟨delta⁻¹ * ‖g‖,?_⟩
    rintro _ ⟨t,rfl⟩
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (tail_norm t) (g.norm_coe_le_norm _) (norm_nonneg _)
      (inv_nonneg.mpr delta_pos.le)
  filter_upwards [tail_ae n hn] with t ht
  exact ht.mul hc.continuousAt

#print axioms residual_cont
#print axioms finish_cont
#print axioms tail_meas
#print axioms tail_nonneg
#print axioms tail_norm
#print axioms tail_ae
#print axioms tail_integrable
#print axioms simplex_integral
#print axioms simplex_ae
#print axioms projected_limit
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_spectrum.md §2. Use the exact last-prime term of
186 with p=d, u=1, v=2 and eta=delta. The closed endpoint error is
charged to d^(-1), never to the cardinality of the prefix box. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}

def closed (x y : ℝ) : Finset ℕ :=
  (Finset.Icc (Nat.ceil (x/y)) (Nat.floor (2*x/y))).filter Nat.Prime
def finals (x : ℝ) (p : listN n) : Finset ℕ :=
  if delta ≤ residual (logs x p) then closed x (d p) else ∅
def endMass (x : ℝ) (p : listN n) : ℝ :=
  Real.log x / x * ((finals x p).card : ℝ)
def expectation (x : ℝ) (p : listN n) : ℝ := (d p:ℝ)⁻¹ * tail (logs x p)
def cost (K x : ℝ) : ℝ := (K / delta^2) / Real.log x + Real.log x / x ^ delta

theorem cost_zero (K : ℝ) : Tendsto (cost K) atTop (𝓝 0) := by
  have h := (Real.tendsto_log_atTop.const_div_atTop (K / delta^2)).add
    (isLittleO_log_rpow_atTop delta_pos).tendsto_div_nhds_zero
  simpa only [zero_add] using! h

theorem cost_nonneg {K : ℝ} (hK : 0 < K) (hx : 1 < x) : 0 ≤ cost K x := by
  have hx' := zero_lt_one.trans hx
  have hlo := Real.log_pos hx
  unfold cost
  positivity

theorem endMass_nonneg (hx : 1 < x) (p : listN n) : 0 ≤ endMass x p :=
  mul_nonneg (div_nonneg (Real.log_nonneg hx.le) (zero_lt_one.trans hx).le) (Nat.cast_nonneg _)

theorem d_upper (hx : 1 < x) {p : listN n} (hp : p ∈ tuples n x)
    (hr : delta ≤ residual (logs x p)) : (d p:ℝ) ≤ x ^ (1-delta) := by
  rw [←Real.logb_le_iff_le_rpow hx (d_pos hx hp)]
  rw [residual_eq hx hp] at hr
  linarith

theorem closed_cost (K : ℝ) (hx : 1 < x) {y : ℝ} (hy : 0 < y)
    (hu : y ≤ x ^ (1-delta)) :
    K / (y * delta ^ 2 * Real.log x) + Real.log x / x ≤ y⁻¹ * cost K x := by
  have hx' := zero_lt_one.trans hx
  have hr : 0 < x ^ delta := Real.rpow_pos_of_pos hx' _
  have h : y * x ^ delta ≤ x := by
    calc
      _ ≤ x ^ (1-delta) * x ^ delta := mul_le_mul_of_nonneg_right hu hr.le
      _ = x := by rw [←Real.rpow_add hx',sub_add_cancel,Real.rpow_one]
  have hh := div_le_div_of_nonneg_left (Real.log_nonneg hx.le) (mul_pos hy hr) h
  refine (add_le_add le_rfl hh).trans_eq ?_
  unfold cost
  ring

theorem uniform_error (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop, ∀ p ∈ tuples n x,
      |endMass x p - expectation x p| ≤ (d p:ℝ)⁻¹ * cost K x := by
  obtain ⟨K,Y,hK,_,hc⟩ := GateAuditPnt.exists_closed_final_prime_uniform
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop delta_pos).eventually_ge_atTop Y] with x hx hY
  intro p hp
  have hd := d_pos hx hp
  by_cases hr : delta ≤ residual (logs x p)
  · have hu := d_upper hx hp hr
    have h := hc delta x (d p) 1 2 delta_pos hx hY hd hu le_rfl (by norm_num) le_rfl
    rw [one_mul,show (2:ℝ)-1 = 1 by norm_num,one_mul,mul_inv] at h
    rw [endMass,finals,ite_eq_left hr,expectation,tail,ite_eq_left hr,residual_eq hx hp]
    exact h.trans (closed_cost K hx hd hu)
  simp only [endMass,finals,ite_eq_right hr,Finset.card_empty,Nat.cast_zero,mul_zero,
    expectation,tail,sub_zero,abs_zero]
  exact mul_nonneg (inv_nonneg.mpr hd.le) (cost_nonneg hK hx)

#print axioms cost_zero
#print axioms cost_nonneg
#print axioms endMass_nonneg
#print axioms d_upper
#print axioms closed_cost
#print axioms uniform_error
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_spectrum.md §2. Sum the reciprocal prefix
error, including the bound for the whole ordered count. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}

def settled (x : ℝ) (g : Probe n) : ℝ :=
  ∑ p ∈ tuples n x, endMass x p * g (finish (logs x p))

theorem settlement_zero (g : Probe n) :
    Tendsto (fun x : ℝ => settled x g - projected x g) atTop (𝓝 0) := by
  obtain ⟨K,_,hK⟩ := uniform_error n
  have hb := ((reciprocal_mass n).mul (cost_zero K)).mul_const ‖g‖
  rw [mul_zero,zero_mul] at hb
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ => abs_nonneg _) _ hb
  filter_upwards [hK] with x hx
  rw [settled,projected,←Finset.sum_sub_distrib,Finset.sum_mul,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p hp => ?_))
  rw [←mul_assoc,←sub_mul,abs_mul]
  exact mul_le_mul (hx p hp) (g.norm_coe_le_norm _) (abs_nonneg _)
    ((abs_nonneg _).trans (hx p hp))

theorem settled_limit (hn : 0 < n) (g : Probe n) :
    Tendsto (fun x : ℝ => settled x g) atTop
      (𝓝 (∫ z, g z ∂(simplex n : Measure (cube (n+1))))) := by
  simpa only [sub_add_cancel,zero_add] using (settlement_zero g).add (projected_limit hn g)

theorem endMass_limit (hn : 0 < n) :
    Tendsto (fun x : ℝ => ∑ p ∈ tuples n x, endMass x p) atTop
      (𝓝 ((simplex n : Measure (cube (n+1))).real Set.univ)) := by
  simpa only [settled,BoundedContinuousFunction.coe_one,Pi.one_apply,mul_one,
    integral_const,smul_eq_mul] using settled_limit hn (1 : Probe n)

theorem endMass_bounded (hn : 0 < n) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ x : ℝ in atTop, ∑ p ∈ tuples n x, endMass x p ≤ M := by
  refine ⟨(simplex n : Measure (cube (n+1))).real Set.univ + 1,by positivity,?_⟩
  exact (endMass_limit hn).eventually_le_const (lt_add_one _)

#print axioms settlement_zero
#print axioms settled_limit
#print axioms endMass_limit
#print axioms endMass_bounded
end
end PrimeGap37.GateAuditSpectrum

end

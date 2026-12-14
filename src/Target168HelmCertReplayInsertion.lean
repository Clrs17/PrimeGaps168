import Target168HelmCertReplayFinite

section


/-! target168_helmcert_audit.md §19.1. Replacing just one coordinate
of the original independent dyadic layers preserves their joint law.
An inserted weighted atom commutes with summation of the layers. -/
open MeasureTheory Finset PrimeGap186
open scoped ENNReal Classical
namespace PrimeGap37.Helmert.Insertion
noncomputable section
abbrev Layers := ℤ → Config
def law (ζ : ℝ) (k : ℤ) : Measure Config := finitePoissonLaw (cappedDyadicIntensity ζ k)
def process (ζ : ℝ) : Measure Layers := Measure.infinitePi (law ζ)
instance one_prob (ζ : ℝ) (k : ℤ) : IsProbabilityMeasure (law ζ k) :=
  finitePoissonLaw_isProbabilityMeasure _
instance process_prob (ζ : ℝ) : IsProbabilityMeasure (process ζ) := by
  unfold process
  infer_instance
variable {I : Type} [DecidableEq I]
def replace (k : I) (a : (I → Config) × Config) : I → Config := Function.update a.1 k a.2

theorem replace_meas (k : I) : Measurable (replace k) := measurable_update'

private theorem inside {s : Finset I} {k : I} (h : k ∈ s) (t : I → Set Config) :
    replace k ⁻¹' Set.pi (s : Set I) t =
      Set.pi ((s.erase k) : Set I) t ×ˢ t k := by
  ext a
  constructor
  · intro ha
    refine ⟨fun j hj => ?_,?_⟩
    · obtain ⟨hne,hj⟩ := mem_erase.mp hj
      simpa only [replace,Function.update_of_ne hne] using ha j hj
    simpa only [replace,Function.update_self] using ha k h
  intro ha j hj
  by_cases h' : j = k
  · subst j
    simpa only [replace,Function.update_self] using ha.2
  simpa only [replace,Function.update_of_ne h'] using ha.1 j (mem_erase.mpr ⟨h',hj⟩)

private theorem outside {s : Finset I} {k : I} (h : k ∉ s) (t : I → Set Config) :
    replace k ⁻¹' Set.pi (s : Set I) t =
      Set.pi (s : Set I) t ×ˢ (Set.univ : Set Config) := by
  ext a
  have he (j : I) (hj : j ∈ (s : Set I)) : j ≠ k := fun e => h (e ▸ hj)
  constructor
  · intro ha
    refine ⟨fun j hj => ?_,Set.mem_univ _⟩
    simpa only [replace,Function.update_of_ne (he j hj)] using ha j hj
  intro ha j hj
  simpa only [replace,Function.update_of_ne (he j hj)] using ha.1 j hj

theorem resample (ν : I → Measure Config) [∀ k, IsProbabilityMeasure (ν k)] (k : I) :
    MeasurePreserving (replace k) ((Measure.infinitePi ν).prod (ν k)) (Measure.infinitePi ν) := by
  refine ⟨replace_meas _,Measure.eq_infinitePi ν ?_⟩
  intro s t ht
  rw [Measure.map_apply (replace_meas _) (MeasurableSet.pi (Set.to_countable _)
    (fun j _ => ht j))]
  by_cases hk : k ∈ s
  · rw [inside hk,Measure.prod_prod,Measure.infinitePi_pi _ (fun i _ => ht i),
      prod_erase_mul _ _ hk]
  rw [outside hk,Measure.prod_prod,Measure.infinitePi_pi _ (fun i _ => ht i),
    measure_univ,mul_one]

theorem preserving (ζ : ℝ) (k : ℤ) :
    MeasurePreserving (replace k) ((process ζ).prod (law ζ k)) (process ζ) :=
  resample (law ζ) k

def full (ω : Layers) := Measure.sum (fun k : ℤ => (ω k : Measure ℝ))

theorem configured {ω : Layers} (h : IsFiniteMeasure (full ω)) :
    (finiteFragments ω : Measure ℝ) = full ω := by
  unfold finiteFragments
  erw [dite_eq_left h]
  rfl

theorem full_added (ω : Layers) (k : ℤ) (c : Config) (u : ℝ) :
    full (Function.update ω k (added c u)) =
      full (Function.update ω k c) + ENNReal.ofReal u • Measure.dirac u := by
  ext s hs
  unfold full
  rw [Measure.sum_apply _ hs,Measure.add_apply,Measure.sum_apply _ hs]
  conv_lhs => rw [ENNReal.tsum_eq_add_tsum_ite k]
  conv_rhs => lhs; rw [ENNReal.tsum_eq_add_tsum_ite k]
  simp only [Function.update_self,added_coe,Measure.add_apply]
  rw [add_right_comm]
  congr 2
  apply tsum_congr
  intro j
  by_cases he : j = k <;> simp [he]

theorem configure_added (ω : Layers) (k : ℤ) (c : Config) (u : ℝ)
    (h : IsFiniteMeasure (full (Function.update ω k c))) :
    finiteFragments (Function.update ω k (added c u)) =
      added (finiteFragments (Function.update ω k c)) u := by
  have h' : IsFiniteMeasure (full (Function.update ω k (added c u))) := by
    rw [full_added,←point_coe]
    infer_instance
  apply Subtype.ext
  exact (configured h').trans ((full_added ω k c u).trans
    ((congrArg (fun a : Measure ℝ => a + ENNReal.ofReal u • Measure.dirac u)
      (configured h).symm).trans (added_coe _ u).symm))

#print axioms replace_meas
#print axioms resample
#print axioms preserving
#print axioms configured
#print axioms full_added
#print axioms configure_added
end
end PrimeGap37.Helmert.Insertion

end

section


/-! target168_helmcert_audit.md §19.1. Insert into a true dyadic
layer while retaining dependence on all other coordinates. -/
open MeasureTheory Finset PrimeGap186
open scoped ENNReal Classical
namespace PrimeGap37.Helmert.Insertion
noncomputable section
variable {f : Test}

def readLayer (f : Test) (k : ℤ) (ω : Layers) :=
  ∫⁻ u, f (finiteFragments ω,u) ∂(ω k : Measure ℝ)

theorem read_meas (hf : Measurable f) (k : ℤ) : Measurable (readLayer f k) :=
  mark_meas (measurable_pi_apply k)
    (hf.comp ((measurable_finiteFragments.comp measurable_fst).prodMk measurable_snd))

theorem fold (ζ : ℝ) (k : ℤ) {g : Layers → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ ω, ∫⁻ c, g (Function.update ω k c) ∂law ζ k ∂process ζ) =
    ∫⁻ ω, g ω ∂process ζ := by
  have he := (preserving ζ k).lintegral_comp hg
  erw [lintegral_prod _ (hg.comp (replace_meas k)).aemeasurable] at he
  exact he

theorem all_finite (ζ : ℝ) : ∀ᵐ ω ∂process ζ, IsFiniteMeasure (full ω) :=
  ae_isFiniteMeasure_fragment_sum ζ

theorem replace_finite (ζ : ℝ) (k : ℤ) :
    ∀ᵐ ω ∂process ζ, ∀ᵐ c ∂law ζ k, IsFiniteMeasure (full (Function.update ω k c)) :=
  Measure.ae_ae_of_ae_prod ((preserving ζ k).quasiMeasurePreserving.ae (all_finite ζ))

def withLayer (f : Test) (ω : Layers) (k : ℤ) : Test :=
  fun z => f (finiteFragments (Function.update ω k z.1),z.2)

theorem with_meas (hf : Measurable f) (ω : Layers) (k : ℤ) :
    Measurable (withLayer f ω k) :=
  hf.comp ((measurable_finiteFragments.comp ((measurable_update ω).comp
    measurable_fst)).prodMk measurable_snd)

theorem layer_read (f : Test) (ω : Layers) (k : ℤ) (c : Config) :
    readLayer f k (Function.update ω k c) = weighted (withLayer f ω k) c := by
  rw [readLayer,Function.update_self]
  rfl

theorem layer_arrive (f : Test) (ω : Layers) (k : ℤ) (c : Config) (μ : Measure ℝ)
    (h : IsFiniteMeasure (full (Function.update ω k c))) :
    arrive (withLayer f ω k) μ c =
    arrive f μ (finiteFragments (Function.update ω k c)) := by
  unfold arrive withLayer
  apply lintegral_congr
  intro u
  rw [configure_added ω k c u h]

theorem in_layer (ζ : ℝ) (k : ℤ) (hf : Measurable f) :
    (∫⁻ ω, readLayer f k ω ∂process ζ) =
    ∫⁻ ω, arrive f (cappedDyadicIntensity ζ k : Measure ℝ) (finiteFragments ω) ∂process ζ := by
  erw [←fold ζ k (read_meas hf k),←fold ζ k
    ((arrive_meas hf (cappedDyadicIntensity ζ k : Measure ℝ)).comp measurable_finiteFragments)]
  apply lintegral_congr_ae
  filter_upwards [replace_finite ζ k] with ω hω
  simp_rw [layer_read]
  change (∫⁻ c, weighted (withLayer f ω k) c ∂finitePoissonLaw (cappedDyadicIntensity ζ k)) = _
  rw [finite_insert _ (with_meas hf ω k)]
  apply lintegral_congr_ae
  filter_upwards [hω] with c hc
  exact layer_arrive f ω k c _ hc

#print axioms read_meas
#print axioms fold
#print axioms all_finite
#print axioms replace_finite
#print axioms with_meas
#print axioms layer_read
#print axioms layer_arrive
#print axioms in_layer
end
end PrimeGap37.Helmert.Insertion

end

section


/-! target168_helmcert_audit.md §19.1. Sum nonnegative dyadic layers.
No boundedness assumption is placed on the configuration test. -/
open MeasureTheory PrimeGap186
open scoped ENNReal Classical
namespace PrimeGap37.Helmert.Insertion
noncomputable section
variable {f : Test}

def fresh (ζ : ℝ) (f : Test) (c : Config) :=
  ∫⁻ u in Set.Ioc (0:ℝ) ζ, f (added c u,u) ∂volume

theorem fresh_meas (ζ : ℝ) (hf : Measurable f) : Measurable (fresh ζ f) :=
  Measurable.lintegral_prod_right'
    (hf.comp ((added_meas measurable_fst measurable_snd).prodMk measurable_snd))

theorem read_sum (ζ : ℝ) (f : Test) :
    ∀ᵐ ω ∂process ζ, weighted f (finiteFragments ω) = ∑' k : ℤ, readLayer f k ω := by
  filter_upwards [all_finite ζ] with ω hω
  rw [weighted,configured hω,full,lintegral_sum_measure]
  rfl

theorem arrive_sum (ζ : ℝ) (hf : Measurable f) (c : Config) :
    (∑' k : ℤ, arrive f (cappedDyadicIntensity ζ k : Measure ℝ) c) = fresh ζ f c := by
  unfold arrive fresh
  have hm : Measurable (fun u => f (added c u,u)) :=
    hf.comp ((added_meas measurable_const measurable_id).prodMk measurable_id)
  rw [←lintegral_sum_measure,sum_cappedDyadicIntensity,
    lintegral_withDensity_eq_lintegral_mul _
      (f:=fun u : ℝ => ENNReal.ofReal (1/u))
      (g:=fun u : ℝ => ENNReal.ofReal u * f (added c u,u)) (by fun_prop)
      (measurable_id.ennreal_ofReal.mul hm)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have h := hu.1
  change ENNReal.ofReal (1/u) * (ENNReal.ofReal u * f (added c u,u)) = f (added c u,u)
  rw [←mul_assoc,←ENNReal.ofReal_mul (one_div_pos.mpr h).le,
    one_div_mul_cancel h.ne',ENNReal.ofReal_one,one_mul]

theorem weighted_insert (ζ : ℝ) (hf : Measurable f) :
    (∫⁻ c, weighted f c ∂fragmentLaw ζ) = ∫⁻ c, fresh ζ f c ∂fragmentLaw ζ := by
  rw [fragmentLaw,lintegral_map (weighted_meas hf) measurable_finiteFragments,
    lintegral_map (fresh_meas ζ hf) measurable_finiteFragments]
  change (∫⁻ ω, weighted f (finiteFragments ω) ∂process ζ) =
    ∫⁻ ω, fresh ζ f (finiteFragments ω) ∂process ζ
  rw [lintegral_congr_ae (read_sum ζ f),lintegral_tsum (fun k => (read_meas hf k).aemeasurable)]
  simp_rw [in_layer ζ _ hf]
  rw [←lintegral_tsum (f:=fun (k : ℤ) (ω : Layers) =>
    arrive f (cappedDyadicIntensity ζ k : Measure ℝ) (finiteFragments ω))
    (fun k => ((arrive_meas hf _).comp measurable_finiteFragments).aemeasurable)]
  exact lintegral_congr fun ω => arrive_sum ζ hf (finiteFragments ω)

#print axioms PrimeGap186.sum_cappedDyadicIntensity
#print axioms PrimeGap186.ae_isFiniteMeasure_fragment_sum
#print axioms fresh_meas
#print axioms read_sum
#print axioms arrive_sum
#print axioms weighted_insert
end
end PrimeGap37.Helmert.Insertion

end

section


/-! target168_helmcert_audit.md §19.2. Remove one occurrence only.
The weight in 186 is u at each atom, with possible multiplicity. -/
open MeasureTheory ProbabilityTheory PrimeGap186
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.Insertion
noncomputable section
variable {f : Test}

def excess (c : Config) (u : ℝ) := (c : Measure ℝ) {u} - ENNReal.ofReal u
def residual (c : Config) (u : ℝ) : Config :=
  ⟨(c : Measure ℝ).restrict {u}ᶜ + excess c u • Measure.dirac u, by
    have he : excess c u < ∞ := lt_of_le_of_lt tsub_le_self (measure_lt_top _ _)
    exact ⟨by simpa [Measure.add_apply,Measure.smul_apply] using
      ENNReal.add_lt_top.mpr ⟨measure_lt_top ((c : Measure ℝ).restrict {u}ᶜ) Set.univ,he⟩⟩⟩

theorem residual_coe (c : Config) (u : ℝ) :
    (residual c u : Measure ℝ) = (c : Measure ℝ).restrict {u}ᶜ + excess c u • Measure.dirac u :=
  rfl

private theorem read_variable {s : Set ((Config × ℝ) × ℝ)} (hs : MeasurableSet s) :
    Measurable (fun a : Config × ℝ => (a.1 : Measure ℝ) (Prod.mk a ⁻¹' s)) := by
  let K : Kernel (Config × ℝ) ℝ :=
    ⟨fun a => (a.1 : Measure ℝ),measurable_subtype_coe.comp measurable_fst⟩
  exact Kernel.measurable_kernel_prodMk_left_of_finite (κ:=K) hs (fun a =>
    (inferInstance : IsFiniteMeasure (a.1 : Measure ℝ)))

theorem residual_meas : Measurable (fun a : Config × ℝ => residual a.1 a.2) := by
  have hh : MeasurableSet {b : (Config × ℝ) × ℝ | b.2 = b.1.2} :=
    measurableSet_eq_fun measurable_snd measurable_fst.snd
  have hm : Measurable (fun a : Config × ℝ => excess a.1 a.2) :=
    (read_variable hh).sub measurable_snd.ennreal_ofReal
  have hμ : Measurable (fun a : Config × ℝ => (residual a.1 a.2 : Measure ℝ)) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hv : Measurable (fun a : Config × ℝ => (a.1 : Measure ℝ) (s ∩ {a.2}ᶜ)) :=
      read_variable ((hs.preimage measurable_snd).inter hh.compl)
    simp only [residual_coe,Measure.add_apply,Measure.restrict_apply hs,
      Measure.smul_apply,smul_eq_mul]
    exact hv.add (hm.mul ((Measure.measurable_coe hs).comp
      (Measure.measurable_dirac.comp measurable_snd)))
  exact hμ.subtype_mk

theorem residual_added (c : Config) (u : ℝ) : residual (added c u) u = c := by
  apply Subtype.ext
  change (residual (added c u) u : Measure ℝ) = (c : Measure ℝ)
  have he : excess (added c u) u = (c : Measure ℝ) {u} := by
    rw [excess,added_coe,Measure.add_apply,Measure.smul_apply,smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_singleton u),mul_one,
      ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  rw [residual_coe,he,added_coe,Measure.restrict_add,Measure.restrict_smul,
    restrict_dirac,ite_eq_right (by simp),smul_zero,add_zero,
    ←Measure.restrict_singleton,Measure.restrict_compl_add_restrict (measurableSet_singleton u)]

def deweighted (f : Test) : Test :=
  fun z => ENNReal.ofReal (1/z.2) * f (residual z.1 z.2,z.2)

theorem deweighted_meas (hf : Measurable f) : Measurable (deweighted f) :=
  (measurable_const.div measurable_snd).ennreal_ofReal.mul
    (hf.comp (residual_meas.prodMk measurable_snd))

theorem occurrence_insert (ζ : ℝ) (hf : Measurable f) :
    (∫⁻ c, ∫⁻ u, ENNReal.ofReal (1/u) * f (residual c u,u)
      ∂(c : Measure ℝ) ∂fragmentLaw ζ) =
      ∫⁻ c, ∫⁻ u in Set.Ioc (0:ℝ) ζ, ENNReal.ofReal (1/u) * f (c,u)
        ∂volume ∂fragmentLaw ζ := by
  refine Eq.trans (weighted_insert ζ (deweighted_meas hf)) ?_
  simp only [fresh,deweighted,residual_added]

#print axioms residual_coe
#print axioms residual_meas
#print axioms residual_added
#print axioms deweighted_meas
#print axioms occurrence_insert
end
end PrimeGap37.Helmert.Insertion

end

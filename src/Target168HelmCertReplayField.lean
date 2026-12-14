import Target168HelmCertReplayInsertion

section


/-! target168_helmcert_audit.md §20. Occurrence insertion on one chosen
axis of the original scaled 37-axis field. -/
open MeasureTheory PrimeGap186
open scoped ENNReal Classical
namespace PrimeGap37.Helmert.Insertion
noncomputable section
open Sample (Field)
open Box (Owner)
open Mass (cap)
open PrimeGap37.Helmert.Partition (physicalLaw)
abbrev FieldTest := Field × ℝ → ℝ≥0∞
def rise (U : Field) (a : Owner) (u : ℝ) : Field := Function.update U a (added (U a) u)
def drop (U : Field) (a : Owner) (u : ℝ) : Field := Function.update U a (residual (U a) u)
def charged (a : Owner) (g : FieldTest) (U : Field) :=
  ∫⁻ u, g (U,u) ∂(U a : Measure ℝ)
def afterRise (a : Owner) (g : FieldTest) (U : Field) :=
  ∫⁻ u in Set.Ioc (0:ℝ) cap, g (rise U a u,u) ∂volume
variable {g : FieldTest}

theorem rise_meas {A : Type} [MeasurableSpace A] {U : A → Field} {u : A → ℝ}
    (a : Owner) (hU : Measurable U) (hu : Measurable u) :
    Measurable (fun z => rise (U z) a (u z)) :=
  (measurable_update' (a:=a)).comp (hU.prodMk
    (added_meas ((measurable_pi_apply a).comp hU) hu))

attribute [local irreducible] residual

theorem drop_meas (a : Owner) : Measurable (fun z : Field × ℝ => drop z.1 a z.2) := by
  have hm : Measurable (fun z : Field × ℝ => residual (z.1 a) z.2) :=
    residual_meas.comp (f:=fun z : Field × ℝ => (z.1 a,z.2))
      (((measurable_pi_apply a).comp measurable_fst).prodMk measurable_snd)
  exact (measurable_update' (a:=a)).comp (measurable_fst.prodMk hm)

theorem drop_rise (U : Field) (a : Owner) (u : ℝ) : drop (rise U a u) a u = U := by
  simp [drop,rise,residual_added]

theorem charged_meas (a : Owner) (hg : Measurable g) : Measurable (charged a g) :=
  mark_meas (measurable_pi_apply a) hg

theorem afterRise_meas (a : Owner) (hg : Measurable g) : Measurable (afterRise a g) :=
  Measurable.lintegral_prod_right'
    (hg.comp ((rise_meas a measurable_fst measurable_snd).prodMk measurable_snd))

theorem owner_preserving (a : Owner) :
    MeasurePreserving (replace a) (Sample.law.prod (fragmentLaw cap)) Sample.law := by
  let : IsProbabilityMeasure (fragmentLaw cap) := fragmentLaw_isProbabilityMeasure cap
  simpa only [Sample.law,Measure.infinitePi_eq_pi] using
    (resample (fun _ : Owner => fragmentLaw cap) a)

theorem owner_fold (a : Owner) {h : Field → ℝ≥0∞} (hh : Measurable h) :
    (∫⁻ U, ∫⁻ c, h (Function.update U a c) ∂fragmentLaw cap ∂physicalLaw) =
    ∫⁻ U, h U ∂physicalLaw := by
  let : IsProbabilityMeasure (fragmentLaw cap) := fragmentLaw_isProbabilityMeasure cap
  have he := (owner_preserving a).lintegral_comp hh
  erw [lintegral_prod _ (hh.comp (replace_meas a)).aemeasurable] at he
  rw [Partition.physical_law,lintegral_smul_measure,lintegral_smul_measure]
  exact congrArg (fun x : ℝ≥0∞ => Mass.scale^37 • x) he

def ownerTest (U : Field) (a : Owner) (g : FieldTest) : Test :=
  fun z => g (Function.update U a z.1,z.2)

theorem owner_test_meas (U : Field) (a : Owner) (hg : Measurable g) :
    Measurable (ownerTest U a g) :=
  hg.comp (((measurable_update U).comp measurable_fst).prodMk measurable_snd)

theorem owner_weighted (a : Owner) (hg : Measurable g) :
    (∫⁻ U, charged a g U ∂physicalLaw) = ∫⁻ U, afterRise a g U ∂physicalLaw := by
  rw [←owner_fold a (charged_meas a hg),←owner_fold a (afterRise_meas a hg)]
  apply lintegral_congr
  intro U
  have he := weighted_insert cap (owner_test_meas U a hg)
  simpa only [charged,afterRise,weighted,fresh,ownerTest,rise,
    Function.update_self,Function.update_idem] using he

theorem owner_insert (a : Owner) (hg : Measurable g) :
    (∫⁻ U, ∫⁻ u, ENNReal.ofReal (1/u) * g (U,u) ∂(U a : Measure ℝ) ∂physicalLaw) =
      ∫⁻ U, ∫⁻ u in Set.Ioc (0:ℝ) cap, ENNReal.ofReal (1/u) * g (rise U a u,u)
        ∂volume ∂physicalLaw :=
  owner_weighted a (g:=fun z => ENNReal.ofReal (1/z.2) * g z)
    ((measurable_const.div measurable_snd).ennreal_ofReal.mul hg)

#print axioms rise_meas
#print axioms drop_meas
#print axioms drop_rise
#print axioms charged_meas
#print axioms afterRise_meas
#print axioms owner_preserving
#print axioms owner_fold
#print axioms owner_test_meas
#print axioms owner_weighted
#print axioms owner_insert
end
end PrimeGap37.Helmert.Insertion

end

section


/-! target168_helmcert_audit.md §20.1. The inverse image of the true
physical cell after insertion has measure at most h^37. -/
open MeasureTheory PrimeGap186 Finset
open scoped ENNReal Classical
namespace PrimeGap37.Helmert.Insertion
noncomputable section
open Box (Owner)
open Extra (Wide)
open Sample (Field)
open Mass (scale cap)
open Bridge (h h_pos H)
open RealCell (cell Slot)
open PrimeGap37.Helmert.Partition (values physicalLaw)
open Receipt (event)

def window (j : Slot) (s : ℝ) : Set Config := {c | (c.mass : ℝ) + s ∈ cell j}
def moved (x : Wide) (s : Owner → ℝ) : Set Field := Set.pi Set.univ fun i => window (x i) (s i)
def steps (a b : Owner) (u v : ℝ) (j : Owner) :=
  (if j = b then v else 0) + (if j = a then u else 0)

theorem window_bound (j : Slot) {s : ℝ} (hs : 0 ≤ s) :
    (scale • fragmentLaw cap) (window j s) ≤ ENNReal.ofReal h := by
  let A := Set.Ico ((j.val:ℝ)*h-s) (((j.val:ℝ)+1)*h-s)
  let T := Set.Ico (0:ℝ) cap
  have hA : MeasurableSet A := measurableSet_Ico
  have hT : MeasurableSet T := measurableSet_Ico
  have he : window j s = (fun c : Config => (c.mass : ℝ)) ⁻¹' (A ∩ T) := by
    ext c
    change (c.mass:ℝ) + s ∈ cell j ↔ (c.mass:ℝ) ∈ A ∩ T
    have h₀ := c.mass.coe_nonneg
    have hh : (c.mass:ℝ) + s ∈ cell j ↔ (c.mass:ℝ) ∈ A := by
      simp only [cell,A,Set.mem_Ico]
      constructor <;> intro h₁ <;> obtain ⟨hl,hu⟩ := h₁ <;> constructor <;> linarith
    exact ⟨fun hj => ⟨hh.mp hj,h₀,lt_of_le_of_lt (le_add_of_nonneg_right hs)
      (Receipt.cell_sub j hj).2⟩,fun hh' => hh.mpr hh'.1⟩
  have hm := congrArg (fun μ : Measure ℝ => μ A) Mass.ev_volume
  change ((Mass.nu.map Mass.ev).restrict T) A = (volume.restrict T) A at hm
  rw [Measure.restrict_apply hA,Measure.restrict_apply hA,Mass.ev_push,Measure.smul_apply,
    Measure.map_apply Partition.axisMass_meas (hA.inter hT)] at hm
  rw [he,Measure.smul_apply,hm]
  refine le_trans (measure_mono Set.inter_subset_left) ?_
  unfold A
  rw [Real.volume_Ico]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

theorem moved_bound (x : Wide) {s : Owner → ℝ} (hs : ∀ i, 0 ≤ s i) :
    physicalLaw (moved x s) ≤ ENNReal.ofReal h ^ 37 := by
  let : IsProbabilityMeasure (fragmentLaw cap) := fragmentLaw_isProbabilityMeasure cap
  let : IsFiniteMeasure (scale • fragmentLaw cap) :=
    (fragmentLaw cap).smul_finite (show scale ≠ ∞ from ENNReal.ofReal_ne_top)
  rw [moved,physicalLaw,Measure.pi_pi]
  refine le_trans (Finset.prod_le_prod fun i _ => window_bound (x i) (hs i)) ?_
  simp

theorem added_mass (c : Config) {u : ℝ} (hu : 0 ≤ u) :
    ((added c u).mass:ℝ) = (c.mass:ℝ) + u := by
  change (added c u : Measure ℝ).real Set.univ = (c : Measure ℝ).real Set.univ + u
  rw [Measure.real,Measure.real,added_coe,Measure.add_apply,Measure.smul_apply,
    smul_eq_mul,measure_univ (μ:=Measure.dirac u),mul_one,ENNReal.toReal_add (measure_ne_top _ _)
      ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hu]

theorem rise_mass (U : Field) (a : Owner) {u : ℝ} (hu : 0 ≤ u) (j : Owner) :
    values (rise U a u) j = values U j + (if j = a then u else 0) := by
  by_cases h₀ : j = a
  · subst j
    simpa [values,rise] using added_mass (U a) hu
  simp [values,rise,h₀]

theorem twice_mass (U : Field) (a b : Owner) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (j : Owner) :
    values (rise (rise U b v) a u) j = values U j + steps a b u v j := by
  rw [rise_mass _ _ hu,rise_mass _ _ hv,add_assoc,steps]

theorem twice_bound (x : Wide) (a b : Owner) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    physicalLaw {U | rise (rise U b v) a u ∈ event x} ≤ ENNReal.ofReal h ^ 37 := by
  have hs (j : Owner) : 0 ≤ steps a b u v j := by
    unfold steps
    split_ifs <;> positivity
  refine le_trans (measure_mono ?_) (moved_bound x hs)
  intro U hU i hi
  change values U i + steps a b u v i ∈ cell (x i)
  rw [←twice_mass U a b hu hv]
  exact hU i hi

theorem units (U : Field) (i : Owner) : Receipt.ownerUnits U i = values U i / h := by
  rw [Receipt.ownerUnits,←Bridge.scale_eq]
  exact mul_div_mul_left _ _ Mass.rho_positive.ne'

#print axioms window_bound
#print axioms moved_bound
#print axioms added_mass
#print axioms rise_mass
#print axioms twice_mass
#print axioms twice_bound
#print axioms units
end
end PrimeGap37.Helmert.Insertion

end

section


/-! target168_helmcert_audit.md §20.1. Membership in the actual (i-1,i]
bin in units h. The marked point is removed from the same 37-axis sample. -/
open MeasureTheory Finset
open scoped ENNReal Classical
namespace PrimeGap37.Helmert.Insertion
noncomputable section
open Box (Owner)
open Sample (Field)
open Bridge (h h_pos)
open Mass (cap)
open PrimeGap37.Helmert.Partition (physicalLaw)
abbrev Bin := Fin 4097
def band (i : Bin) := Set.Ioc (((i.val : ℝ)-1)*h) ((i.val:ℝ)*h)
def density (i : Bin) := (band i).indicator (fun u => ENNReal.ofReal (1/u))
def pick (a : Owner) (i : Bin) (g : Field → ℝ≥0∞) (U : Field) :=
  ∫⁻ u, density i u * g (drop U a u) ∂(U a : Measure ℝ)

variable {g w : Field → ℝ≥0∞}

theorem density_meas (i : Bin) : Measurable (density i) :=
  (measurable_const.div measurable_id).ennreal_ofReal.indicator measurableSet_Ioc

theorem band_units {i : Bin} {u : ℝ} :
    u ∈ band i ↔ (i.val:ℝ)-1 < u/h ∧ u/h ≤ i.val := by
  rw [lt_div_iff₀ h_pos,div_le_iff₀ h_pos]
  rfl

theorem band_size (i : Bin) : volume (band i) = ENNReal.ofReal h := by
  rw [band,Real.volume_Ioc]
  exact congrArg ENNReal.ofReal (by ring)

theorem pick_meas (a : Owner) (i : Bin) (hg : Measurable g) : Measurable (pick a i g) :=
  mark_meas (measurable_pi_apply a) (((density_meas i).comp measurable_snd).mul
    (hg.comp (drop_meas a)))

theorem transfer (a : Owner) (i : Bin) (hg : Measurable g) (hw : Measurable w) :
    (∫⁻ U, w U * pick a i g U ∂physicalLaw) =
      ∫⁻ u in Set.Ioc (0:ℝ) cap, density i u *
        (∫⁻ U, w (rise U a u) * g U ∂physicalLaw) ∂volume := by
  let f : FieldTest := fun z => w z.1 * (density i z.2 * g (drop z.1 a z.2))
  have hf : Measurable f := (hw.comp measurable_fst).mul
    (((density_meas i).comp measurable_snd).mul (hg.comp (drop_meas a)))
  have hl (U : Field) : w U * pick a i g U = charged a f U := by
    have he : Measurable (fun u => density i u * g (drop U a u)) :=
      (density_meas i).mul ((hg.comp (drop_meas a)).comp measurable_prodMk_left)
    unfold pick
    rw [←lintegral_const_mul (w U) he]
    rfl
  simp_rw [hl]
  rw [owner_weighted a hf]
  have hr (U : Field) : afterRise a f U =
      ∫⁻ u in Set.Ioc (0:ℝ) cap, density i u * (w (rise U a u) * g U) ∂volume := by
    unfold afterRise f
    simp only [drop_rise,mul_left_comm (w _) (density i _)]
  simp_rw [hr]
  have hm : Measurable (fun z : Field × ℝ =>
      density i z.2 * (w (rise z.1 a z.2) * g z.1)) :=
    ((density_meas i).comp measurable_snd).mul
      ((hw.comp (rise_meas a measurable_fst measurable_snd)).mul (hg.comp measurable_fst))
  rw [lintegral_lintegral_swap (f:=fun U u => density i u * (w (rise U a u) * g U))
    hm.aemeasurable]
  apply lintegral_congr
  intro u
  exact lintegral_const_mul _ ((hw.comp (rise_meas a measurable_id measurable_const)).mul hg)

#print axioms density_meas
#print axioms band_units
#print axioms band_size
#print axioms pick_meas
#print axioms transfer
end
end PrimeGap37.Helmert.Insertion

end

section


/-! target168_helmcert_audit.md §20.1. Ordered insertion of two
positions of the actual marked bins, including repeated owners. -/
open MeasureTheory Finset
open scoped ENNReal Classical
namespace PrimeGap37.Helmert.Insertion
noncomputable section
open Box (Owner)
open Sample (Field)
open Bridge (h h_pos)
open Mass (cap)
open Extra (Wide)
open Witness (Mark indices allowed)
open Receipt (event event_meas)
open PrimeGap37.Helmert.Partition (physicalLaw values)

def once (b : Owner) (k : Bin) := pick b k (fun _ => 1)
def twice (m : Mark) := pick m.a m.i (once m.b m.k)
def test (x : Wide) := (event x).indicator (1 : Field → ℝ≥0∞)
def observed (x : Wide) (m : Mark) (u v : ℝ) :=
  physicalLaw {U | rise (rise U m.b v) m.a u ∈ event x}

theorem once_meas (b : Owner) (k : Bin) : Measurable (once b k) :=
  pick_meas _ _ measurable_const
theorem twice_meas (m : Mark) : Measurable (twice m) :=
  pick_meas _ _ (once_meas _ _)
theorem test_meas (x : Wide) : Measurable (test x) :=
  measurable_const.indicator (event_meas x)

theorem test_integral (x : Wide) (m : Mark) (u v : ℝ) :
    (∫⁻ U, test x (rise (rise U m.b v) m.a u) * 1 ∂physicalLaw) = observed x m u v := by
  let s := {U | rise (rise U m.b v) m.a u ∈ event x}
  have hs : MeasurableSet s := (event_meas x).preimage
    (rise_meas m.a (rise_meas m.b measurable_id measurable_const) measurable_const)
  have he (U : Field) : test x (rise (rise U m.b v) m.a u) * 1 = s.indicator 1 U := by
    by_cases h : rise (rise U m.b v) m.a u ∈ event x
    · rw [test,Set.indicator_of_mem h,Set.indicator_of_mem (show U ∈ s from h),mul_one]
      rfl
    rw [test,Set.indicator_of_notMem h,Set.indicator_of_notMem (show U ∉ s from h),zero_mul]
  simp_rw [he]
  exact lintegral_indicator_one hs

theorem once_selected (x : Wide) (m : Mark) (u : ℝ) :
    (∫⁻ U, test x (rise U m.a u) * once m.b m.k U ∂physicalLaw) =
      ∫⁻ v in Set.Ioc (0:ℝ) cap, density m.k v * observed x m u v ∂volume := by
  have hm : Measurable (fun U => test x (rise U m.a u)) :=
    (test_meas x).comp (rise_meas _ measurable_id measurable_const)
  rw [once,transfer _ _ measurable_const hm]
  simp_rw [test_integral]

theorem twice_selected (x : Wide) (m : Mark) :
    (∫⁻ U in event x, twice m U ∂physicalLaw) =
      ∫⁻ u in Set.Ioc (0:ℝ) cap, density m.i u *
        (∫⁻ v in Set.Ioc (0:ℝ) cap, density m.k v * observed x m u v ∂volume) ∂volume := by
  have he (U : Field) : (event x).indicator (twice m) U = test x U * twice m U := by
    by_cases h : U ∈ event x <;> simp [test,h]
  rw [←lintegral_indicator (event_meas x)]
  simp_rw [he]
  rw [twice,transfer _ _ (once_meas _ _) (test_meas x)]
  simp_rw [once_selected]

theorem twice_allowed (x : Wide) (m : Mark) {u v : ℝ} (hu : u ∈ band m.i) (hv : v ∈ band m.k)
    {U : Field} (he : rise (rise U m.b v) m.a u ∈ event x)
    (hu₀ : 0 ≤ u) (hv₀ : 0 ≤ v) : allowed m (indices x) := by
  refine Witness.support_bin m (Receipt.cell_units he) (band_units.mp hu).1
    (band_units.mp hv).1 ?_
  have hp (i : Owner) : 0 ≤ values U i := (U i).mass.coe_nonneg
  by_cases hab : m.a = m.b
  · rw [ite_eq_left hab,units,twice_mass _ _ _ hu₀ hv₀,←add_div]
    refine div_le_div_of_nonneg_right ?_ h_pos.le
    rw [steps,ite_eq_left hab,ite_eq_left rfl,add_comm v u]
    exact le_add_of_nonneg_left (hp _)
  rw [ite_eq_right hab,units,units,twice_mass _ _ _ hu₀ hv₀,twice_mass _ _ _ hu₀ hv₀]
  simp only [steps,ite_eq_right hab,ite_eq_right (Ne.symm hab),zero_add,add_zero]
  exact ⟨div_le_div_of_nonneg_right (le_add_of_nonneg_left (hp _)) h_pos.le,
    div_le_div_of_nonneg_right (le_add_of_nonneg_left (hp _)) h_pos.le⟩

theorem observed_zero (x : Wide) (m : Mark) {u v : ℝ} (hu : u ∈ band m.i) (hv : v ∈ band m.k)
    (hu₀ : 0 ≤ u) (hv₀ : 0 ≤ v) (he : ¬ allowed m (indices x)) :
    observed x m u v = 0 := by
  have hz : {U | rise (rise U m.b v) m.a u ∈ event x} = ∅ :=
    Set.eq_empty_of_forall_notMem (fun _ h => he (twice_allowed x m hu hv h hu₀ hv₀))
  rw [observed,hz,measure_empty]

#print axioms once_meas
#print axioms twice_meas
#print axioms test_meas
#print axioms test_integral
#print axioms once_selected
#print axioms twice_selected
#print axioms twice_allowed
#print axioms observed_zero
end
end PrimeGap37.Helmert.Insertion

end

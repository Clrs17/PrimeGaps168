import Target168HelmCertReplayPartition

section


/-! target168_helmcert_audit.md §13.2. Measurability of the 103 bits,
the signed square, both envelopes, and the enumerator-free true square. -/
open MeasureTheory Filter
open scoped Classical Topology
namespace PrimeGap37.Helmert.Partition
noncomputable section
open Box (Owner)
open Bridge (Tables rho h)
open BandTest (Test Mask ok judge seed left edge cells mass projected fullSquare)
open RealCell (Totals)
variable {n : ℕ}

theorem axisMass_meas : Measurable (fun c : FiniteMeasure ℝ => (c.mass:ℝ)) :=
  ((Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe).ennreal_toReal

theorem values_meas : Measurable values :=
  Measurable.of_eval fun i => axisMass_meas.comp (measurable_pi_apply i)

theorem cells_meas : Measurable cells := by
  unfold cells
  refine Measurable.of_eval fun i => ?_
  have hm : Measurable (fun q : Totals => q i / Bridge.h) := by fun_prop
  exact hm.nat_floor

theorem mass_cont : Continuous mass := by
  unfold mass
  fun_prop

attribute [local irreducible] F3.factor F3.polynomial F3.outer BandTest.projected RealCell.lifted
theorem projected_meas :
    Measurable (fun z : (Owner → ℕ) × Mask => projected z.1 z.2) :=
  measurable_of_countable _

theorem full_meas (t : Tables) : Measurable (fun z : Totals × Mask => fullSquare t z.1 z.2) := by
  unfold fullSquare
  have hp : Measurable (fun z : Totals × Mask => projected (cells z.1) z.2) :=
    projected_meas.comp ((cells_meas.comp measurable_fst).prodMk measurable_snd)
  have hl : Measurable (fun z : Totals × Mask => RealCell.lifted t z.1) :=
    (Mass.lifted_meas t).comp measurable_fst
  exact (hp.sub hl).pow_const 2

theorem ok_meas {α : Type} [MeasurableSpace α] {s τ : α → ℝ}
    (hs : Measurable s) (ht : Measurable τ) (q : ℝ) (r : Test) :
    Measurable (fun z => ok (s z) q (τ z) r) := by
  rcases r with i|j
  · rw [show (fun z => ok (s z) q (τ z) (.inl i)) =
       (fun z => s z ≤ (F3.outer i).a ∨ q ≤ (F3.outer i).xi ∨
          τ z + (F3.outer i).penalty q ≤ (F3.outer i).A ∧
          ((F3.outer i).three → BandTest.side (F3.outer i) q ≤ (F3.outer i).C)) from rfl]
    exact (measurableSet_setOfPred.mp (measurableSet_le hs measurable_const)).or
      (measurable_const.or ((measurableSet_setOfPred.mp
        (measurableSet_le (ht.add measurable_const) measurable_const)).and measurable_const))
  · exact measurable_const

theorem judge_meas {α : Type} [MeasurableSpace α] {s : α → ℝ} {τ : α → Slots n}
    (hs : Measurable s) (ht : Measurable τ) (b : Bool) :
    Measurable (fun z => judge (s z) (τ z) b) := by
  refine Measurable.of_eval fun r => ?_
  change Measurable (fun z => ∀ j, seed ≤ left j →
      left j / 2 < τ z j → ok (s z) (edge j b) (τ z j) r)
  refine Measurable.forall fun j => ?_
  have hu := (measurable_pi_apply j).comp ht
  exact measurable_const.imp ((measurableSet_setOfPred.mp
      (measurableSet_lt measurable_const hu)).imp (ok_meas hs hu (edge j b) r))

attribute [local irreducible] BandTest.fullSquare BandTest.judge

theorem bracket_meas (t : Tables) (n : ℕ) (b : Bool) : Measurable (bracket t b (n:=n)) := by
  have hs := mass_cont.measurable.comp (totals_cont n).measurable
  have hl := judge_meas hs (suffix_cont n).measurable false
  have hu := judge_meas hs (suffix_cont n).measurable true
  unfold bracket BandTest.bracket
  exact Measurable.ite (measurableSet_eq_fun hl hu)
    ((full_meas t).comp ((totals_cont n).measurable.prodMk hl)) measurable_const

theorem bracket_bounded (t : Tables) (n : ℕ) (b : Bool) :
    Bornology.IsBounded (Set.range (bracket t b (n:=n))) := by
  apply (isCompact_Icc (a:=(0:ℝ)) (b:=BandTest.bound t)).isBounded.subset
  rintro _ ⟨Y,rfl⟩
  exact BandTest.bracket_bound t _ _ _

def exactMask (X : Sample.Field) : Mask := fun r =>
  ∀ n : ℕ, judge (mass (values X)) (suffix (bands n X)) false r
def mother (t : Tables) (X : Sample.Field) : ℝ := fullSquare t (values X) (exactMask X)

theorem exactMask_meas : Measurable exactMask := by
  refine Measurable.of_eval fun r => ?_
  unfold exactMask
  refine Measurable.forall fun n => ?_
  exact (measurable_pi_apply r).comp (judge_meas (mass_cont.measurable.comp values_meas)
      ((suffix_cont n).measurable.comp (bands_meas n)) false)

theorem mother_meas (t : Tables) : Measurable (mother t) :=
  by unfold mother; exact (full_meas t).comp (values_meas.prodMk exactMask_meas)

theorem mother_bound (t : Tables) (X : Sample.Field) :
    0 ≤ mother t X ∧ mother t X ≤ BandTest.bound t := BandTest.full_bound t _ _

#print axioms axisMass_meas
#print axioms values_meas
#print axioms cells_meas
#print axioms mass_cont
#print axioms projected_meas
#print axioms full_meas
#print axioms ok_meas
#print axioms judge_meas
#print axioms bracket_meas
#print axioms bracket_bounded
#print axioms exactMask_meas
#print axioms mother_meas
#print axioms mother_bound
end
end PrimeGap37.Helmert.Partition

end

section


/-! target168_helmcert_audit.md §§13–13.2. The enumeration-free square
on the independent fragment law equals the full finite-tail test almost
surely. Every cell and every signed cross term is retained in the limit. -/
open MeasureTheory Filter
open scoped Classical Topology
namespace PrimeGap37.Helmert.Partition
noncomputable section
open Bridge (Tables)
open BandTest (judge response passes mass fullSquare)
open Sample (World Index draw marks law)
variable {Ω : World} {S : Finset Index}

theorem draw_ae {P : Sample.Field → Prop} (h : ∀ᵐ X ∂law, P X) :
    ∀ᵐ Ω ∂Sample.raw, P (draw Ω) := by
  rw [←Sample.sample_law.2.1] at h
  exact ae_of_ae_map Sample.sample_law.1.aemeasurable h

theorem judge_on_marks (h : Sample.valid Ω S) (hs : supported (draw Ω)) (n : ℕ) (s : ℝ) (b : Bool) :
    judge s (suffix (bands n (draw Ω))) b = judge s (response (marks Ω S) n) b := by
  funext r
  apply propext
  refine forall_congr' fun j => ?_
  by_cases hj : BandTest.seed ≤ BandTest.left j
  · rw [read_suffix hs j,Sample.high_eq h hj,response]
  · exact iff_of_true (fun ht => (hj ht).elim) (fun ht => (hj ht).elim)

theorem exactMask_eq (h : Sample.valid Ω S) (hs : supported (draw Ω)) :
    exactMask (draw Ω) = passes (mass (values (draw Ω))) (marks Ω S) := by
  have hu : ∀ p ∈ marks Ω S, p ≤ 1 := fun _ hp => (Sample.mark_bounds h hp).2
  funext r
  apply propext
  unfold exactMask
  simp only [judge_on_marks h hs]
  refine ⟨fun he => ?_,fun he n => BandTest.necessary n he⟩
  by_contra hf
  obtain ⟨n,hn⟩ := (BandTest.eventually_no hu hf).exists
  exact hn (he n)

theorem mother_eq (t : Tables) (h : Sample.valid Ω S) (hs : supported (draw Ω)) :
    mother t (draw Ω) =
      fullSquare t (values (draw Ω)) (passes (mass (values (draw Ω))) (marks Ω S)) := by
  rw [mother,exactMask_eq h hs]

theorem sample_eventual (t : Tables) (b : Bool) (h : Sample.valid Ω S) (hs : supported (draw Ω))
    (hg : Sample.transverse Ω) :
    ∀ᶠ n : ℕ in atTop, bracket t b (bands n (draw Ω)) = mother t (draw Ω) := by
  have hu : ∀ p ∈ marks Ω S, p ≤ 1 := fun _ hp => (Sample.mark_bounds h hp).2
  have he := BandTest.eventual_exact t (values (draw Ω)) _ b hu
    (fun r hr p hp => Sample.clean h hg _ r hp (hr p hp))
  filter_upwards [he] with n hn
  rw [bracket,read_totals n hs,mother_eq t h hs]
  unfold BandTest.bracket at *
  simp only [judge_on_marks h hs]
  exact hn

theorem bracket_eventual (t : Tables) (b : Bool) :
    ∀ᵐ X ∂law, ∀ᶠ n : ℕ in atTop, bracket t b (bands n X) = mother t X := by
  have hm : MeasurableSet {X | ∀ᶠ n : ℕ in atTop, bracket t b (bands n X) = mother t X} := by
    simp only [eventually_atTop]
    apply measurableSet_setOfPred.mpr
    exact Measurable.exists fun k => Measurable.forall fun n =>
      measurable_const.imp (Measurable.eq ((bracket_meas t n b).comp (bands_meas n)) (mother_meas t))
  rw [←Sample.sample_law.2.1,ae_map_iff Sample.sample_law.1.aemeasurable hm]
  filter_upwards [Sample.finite_ae,draw_ae supported_ae,Sample.transverse_ae] with Ω h hs hg
  obtain ⟨S,h⟩ := h
  exact sample_eventual t b h hs hg

theorem band_integrals (t : Tables) (b : Bool) :
    Tendsto (fun n : ℕ => ∫ X, bracket t b (bands n X) ∂law)
      atTop (𝓝 (∫ X, mother t X ∂law)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => BandTest.bound t)
    (fun n => ((bracket_meas t n b).comp (bands_meas n)).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun X => ?_) ?_
  · have h := BandTest.bracket_bound t (totals (bands n X)) (suffix (bands n X)) b
    rw [Real.norm_eq_abs,bracket,abs_of_nonneg h.1]
    exact h.2
  filter_upwards [bracket_eventual t b] with X h
  exact tendsto_const_nhds.congr' (EventuallyEq.symm h)

#print axioms draw_ae
#print axioms judge_on_marks
#print axioms exactMask_eq
#print axioms mother_eq
#print axioms sample_eventual
#print axioms bracket_eventual
#print axioms band_integrals
end
end PrimeGap37.Helmert.Partition

end

section


/-! target168_helmcert_audit.md §§7.2,13.2 and 186:203855–203866.
The actual Dickman-scaled product of 37 fragment laws. -/
open Finset Filter MeasureTheory PrimeGap186
open scoped Classical Topology ENNReal
namespace PrimeGap37.Helmert.Partition
noncomputable section
open Box (Owner)
open Bridge (Tables rho)
open Sample (Field law)
open Mass (scale cap cap_positive rho_positive)

def axisLaw : Measure ℝ :=
  Measure.map (fun c : FiniteMeasure ℝ => (c.mass:ℝ)) (fragmentLaw cap)
def physicalLaw : Measure Field :=
  Measure.pi (fun _ : Owner => scale • fragmentLaw cap)
def bandLaw (n : ℕ) : Measure (Grid n) :=
  Measure.pi (fun _ : Owner => scale •
    Measure.map (fragmentBandMasses (m:=n) (cuts n)) (fragmentLaw cap))
def integral (t : Tables) : ℝ := ∫ X, mother t X ∂physicalLaw
def price (t : Tables) (n : ℕ) (b : Bool) : ℝ := ∫ Y, bracket t b Y ∂bandLaw n

theorem scale_pos : 0 < scale :=
  ENNReal.ofReal_pos.mpr (mul_pos (Real.exp_pos _) cap_positive)

instance prob_axisLaw : IsProbabilityMeasure axisLaw :=
  (Measure.isProbabilityMeasure_map_iff axisMass_meas.aemeasurable).mpr
    (fragmentLaw_isProbabilityMeasure cap)

instance null_axisLaw : NullSingletonClass axisLaw := by
  constructor
  intro x
  have h := Mass.ev_atomless x
  rw [Mass.ev_push,Measure.smul_apply,smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left scale_pos.ne'

theorem values_law :
    law.map values = Measure.pi (fun _ : Owner => axisLaw) := by
  let : IsProbabilityMeasure (fragmentLaw cap) := fragmentLaw_isProbabilityMeasure cap
  exact Measure.pi_map_pi (fun _ => axisMass_meas.aemeasurable)

theorem values_ne (i : Owner) (a : ℝ) : ∀ᵐ X ∂law, values X i ≠ a := by
  refine ae_of_ae_map (p:=fun v => v i ≠ a) values_meas.aemeasurable ?_
  rw [values_law]
  exact Measure.ae_eval_ne (fun _ : Owner => axisLaw) i _

theorem mass_ne (a : ℝ) : ∀ᵐ X ∂law, BandTest.mass (values X) ≠ a := by
  refine ae_of_ae_map (p:=fun v => BandTest.mass v ≠ a) values_meas.aemeasurable ?_
  rw [values_law]
  filter_upwards [ae_sum_add_mul_eval_ne_pi (fun _ : Owner => axisLaw) 0 0 (a/rho) le_rfl]
    with v h
  intro e
  apply h
  rw [zero_mul,add_zero,eq_div_iff rho_positive.ne',mul_comm]
  exact e

theorem physical_law : physicalLaw = scale^37 • law := by
  let : IsProbabilityMeasure (fragmentLaw cap) := fragmentLaw_isProbabilityMeasure cap
  let : IsFiniteMeasure (scale • fragmentLaw cap) :=
    (fragmentLaw cap).smul_finite (show scale ≠ ∞ from ENNReal.ofReal_ne_top)
  unfold physicalLaw law
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply,Measure.pi_pi]
  change scale^37 * (∏ i : Owner, fragmentLaw cap (s i)) =
    ∏ i : Owner, scale * fragmentLaw cap (s i)
  rw [Finset.prod_mul_distrib]
  simp only [prod_const,card_univ,Fintype.card_fin]

instance finite_physical : IsFiniteMeasure physicalLaw := by
  rw [physical_law]
  exact law.smul_finite (ENNReal.pow_ne_top (show scale ≠ ∞ from ENNReal.ofReal_ne_top))

theorem bands_law (n : ℕ) : physicalLaw.map (bands n) = bandLaw n := by
  let : IsProbabilityMeasure (fragmentLaw cap) := fragmentLaw_isProbabilityMeasure cap
  let : IsFiniteMeasure (scale • fragmentLaw cap) :=
    (fragmentLaw cap).smul_finite (show scale ≠ ∞ from ENNReal.ofReal_ne_top)
  have h := (measurable_fragmentBandMasses (m:=n) (cuts n))
  unfold bands physicalLaw bandLaw
  rw [Measure.pi_map_pi (fun _ => h.aemeasurable)]
  simp only [Measure.map_smul _ h.aemeasurable]

theorem price_eq (t : Tables) (n : ℕ) (b : Bool) :
    price t n b = (scale^37).toReal * ∫ X, bracket t b (bands n X) ∂law := by
  rw [price,←bands_law,
    integral_map (bands_meas n).aemeasurable (bracket_meas t n b).aestronglyMeasurable,
    physical_law,integral_smul_measure,smul_eq_mul]

theorem price_limit (t : Tables) (b : Bool) :
    Tendsto (fun n => price t n b) atTop (𝓝 (integral t)) := by
  simp only [price_eq,integral,physical_law,integral_smul_measure,smul_eq_mul]
  exact (band_integrals t b).const_mul _

#print axioms scale_pos
#print axioms prob_axisLaw
#print axioms null_axisLaw
#print axioms values_law
#print axioms values_ne
#print axioms mass_ne
#print axioms physical_law
#print axioms finite_physical
#print axioms bands_law
#print axioms price_eq
#print axioms price_limit
end
end PrimeGap37.Helmert.Partition

end

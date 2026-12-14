import Target168HelmCertReplayBaseline
section
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
section
open Set

namespace PrimeGap186

theorem sharp_scalar_cutoff_eq (W : ℕ) (x κ : ℝ) (hx : 1 < x) (hκ : 0 < κ) :
    (((harmonicConfigurationMass W x κ).map
      (fragmentBandMasses (![0, κ] : Fin 2 → ℝ))).map
        (fun v : Fin 1 → ℝ => v 0) : Measure ℝ).real (Set.Iic κ) =
      ∑ a ∈ Finset.Icc 1 ⌊x ^ κ⌋₊,
        if Squarefree a ∧ a.Coprime W then 1 / (a.totient : ℝ) else 0 := by
  classical
  have hcap : 1 ≤ x ^ κ := Real.one_le_rpow hx.le hκ.le
  let D := (∏ p ∈ fragmentPrimes W x κ, p).divisors
  let b := fragmentBandMasses (![0, κ] : Fin 2 → ℝ)
  have hb : Measurable b := measurable_fragmentBandMasses _
  have hset : D.filter (fun s : ℕ => Real.log s / Real.log x ≤ κ) =
      (Finset.Icc 1 ⌊x ^ κ⌋₊).filter (fun s => Squarefree s ∧ s.Coprime W) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hs, hlog⟩
      have hd := (mem_fragment_divisors_iff W x κ hcap s).mp hs
      have hs0 : 0 < (s : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd.1.ne_zero
      have hle : (s : ℝ) ≤ x ^ κ :=
        (Real.le_rpow_iff_log_le hs0 (zero_lt_one.trans hx)).mpr
          ((div_le_iff₀ (Real.log_pos hx)).mp hlog)
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr hd.1.ne_zero,
        (Nat.le_floor_iff (zero_le_one.trans hcap)).mpr hle⟩, hd.1, hd.2.1⟩
    · rintro ⟨⟨hs1, hsle⟩, hsq, hcop⟩
      have hle : (s : ℝ) ≤ x ^ κ :=
        (Nat.le_floor_iff (zero_le_one.trans hcap)).mp hsle
      have hs0 : 0 < (s : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hsq.ne_zero
      refine ⟨(mem_fragment_divisors_iff W x κ hcap s).mpr ⟨hsq, hcop, ?_⟩, ?_⟩
      · have hmax : max 1 (s.primeFactors.sup id) ≤ s :=
          max_le hs1 (Finset.sup_le fun _ hp => Nat.le_of_mem_primeFactors hp)
        exact (Nat.cast_le.mpr hmax).trans hle
      · rw [div_le_iff₀ (Real.log_pos hx)]
        exact (Real.le_rpow_iff_log_le hs0 (zero_lt_one.trans hx)).mp hle
  have heval (T : Set (FiniteMeasure ℝ)) (hT : MeasurableSet T) :
      (harmonicConfigurationMass W x κ : Measure (FiniteMeasure ℝ)).real T =
        ∑ s ∈ D, if primeLogConfiguration x s ∈ T then (s.totient : ℝ)⁻¹ else 0 := by
    unfold harmonicConfigurationMass
    rw [FiniteMeasure.toMeasure_sum, Measure.real, Measure.finsetSum_apply,
      ENNReal.toReal_sum (by intros; finiteness)]
    apply Finset.sum_congr rfl
    intro s _
    change ((((s.totient : ℝ)⁻¹).toNNReal : ℝ≥0∞) *
      Measure.dirac (primeLogConfiguration x s) T).toReal = _
    simp only [ENNReal.toReal_mul, ENNReal.coe_toReal,
      Real.coe_toNNReal _ (by positivity : 0 ≤ (s.totient : ℝ)⁻¹),
      Measure.dirac_apply' _ hT]
    by_cases hs : primeLogConfiguration x s ∈ T <;> simp [hs]
  change (((harmonicConfigurationMass W x κ).map b).map
    (fun v : Fin 1 → ℝ => v 0) : Measure ℝ).real (Set.Iic κ) = _
  rw [FiniteMeasure.toMeasure_map,
    map_measureReal_apply (measurable_pi_apply 0) measurableSet_Iic,
    FiniteMeasure.toMeasure_map,
    map_measureReal_apply hb ((measurable_pi_apply 0) measurableSet_Iic),
    heval _ (hb ((measurable_pi_apply 0) measurableSet_Iic))]
  calc
    _ = ∑ s ∈ D, if Real.log s / Real.log x ≤ κ then (s.totient : ℝ)⁻¹ else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      have hm := fragment_divisor_configuration_mass W x κ hx hκ s hs
      simp only [Set.mem_preimage, Set.mem_Iic, b, fragmentBandMasses,
        Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, hm]
    _ = _ := by
      rw [← Finset.sum_filter, hset, Finset.sum_filter]
      simp only [one_div]

theorem sharp_scalar_measure_tendsto (H : Finset ℕ) (κ : ℝ) (hκ : 0 < κ) :
    Tendsto (fun x : ℝ =>
      (((((fragmentNormalization (presievingModulus H x) x)⁻¹).toNNReal •
        (harmonicConfigurationMass (presievingModulus H x) x κ).map
          (fragmentBandMasses (![0, κ] : Fin 2 → ℝ))).map
            (fun v : Fin 1 → ℝ => v 0) : FiniteMeasure ℝ) : Measure ℝ).real (Iic κ))
      atTop (𝓝 κ) := by
  let a : Fin 2 → ℝ := ![0, κ]
  have ha : StrictMono a := by simpa [Fin.strictMono_iff_lt_succ, a] using hκ
  have hm : Measurable (fragmentBandMasses a) := measurable_fragmentBandMasses a
  let P : ProbabilityMeasure (FiniteMeasure ℝ) :=
    ⟨fragmentLaw κ, fragmentLaw_isProbabilityMeasure κ⟩
  let ν := ((Real.exp Real.eulerMascheroniConstant * κ).toNNReal •
    P.toFiniteMeasure.map (fragmentBandMasses a)).map (fun v : Fin 1 → ℝ => v 0)
  let μ (x : ℝ) :=
    (((fragmentNormalization (presievingModulus H x) x)⁻¹).toNNReal •
      (harmonicConfigurationMass (presievingModulus H x) x κ).map
        (fragmentBandMasses a)).map (fun v : Fin 1 → ℝ => v 0)
  have hw : Tendsto μ atTop (𝓝 ν) := by
    apply FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ _ (continuous_apply 0)
    simpa only [Real.rpow_one] using
      (harmonic_fragment_band_vector_tendsto H 1 κ a zero_lt_one hκ ha rfl rfl).snd_nhds
  have hν : (ν : Measure ℝ) =
      (volume.restrict (Ici (0 : ℝ))).withDensity
        (fun t => ENNReal.ofReal (dickmanRho (t / κ))) := by
    dsimp only [ν]
    rw [FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_smul,
      FiniteMeasure.toMeasure_map,
      Measure.map_smul _ (f := fun v : Fin 1 → ℝ => v 0)
        (measurable_pi_apply 0).aemeasurable,
      Measure.map_map (by fun_prop) hm]
    change ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * κ) •
      Measure.map (fun c : FiniteMeasure ℝ => ((c.restrict (Ioc (0 : ℝ) κ)).mass : ℝ))
        (fragmentLaw κ) = _
    rw [Measure.map_congr (by
      filter_upwards [ae_restrict_Ioc_fragmentLaw κ] with c hc
      rw [hc])]
    exact normalized_fragmentLaw_mass_eq_dickman κ hκ
  have hνκ : (ν : Measure ℝ) (Iic κ) = ENNReal.ofReal κ := by
    rw [hν, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    rw [Set.inter_comm, Set.Ici_inter_Iic]
    calc
      (∫⁻ t in Icc (0 : ℝ) κ,
          ENNReal.ofReal (dickmanRho (t / κ))) =
          ∫⁻ _ in Icc (0 : ℝ) κ, (1 : ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [dickmanRho_analytic.2.1 _
          ⟨div_nonneg ht.1 hκ.le, (div_le_one hκ).2 ht.2⟩]
        simp
      _ = ENNReal.ofReal κ := by simp
  have hn : ν ≠ 0 := by
    intro hn
    have h0 : (0 : ℝ≥0∞) = ENNReal.ofReal κ := by simpa [hn] using hνκ
    exact (ENNReal.ofReal_pos.mpr hκ).ne' h0.symm
  have hb : (ν : Measure ℝ) (frontier (Iic κ)) = 0 := by
    rw [hν, frontier_Iic]
    exact measure_singleton κ
  have hb' : (ν.normalize : Measure ℝ) (frontier (Iic κ)) = 0 := by
    rw [ν.toMeasure_normalize_eq_of_nonzero hn,
      Measure.coe_nnreal_smul_apply, hb, mul_zero]
  have hp := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto
    (FiniteMeasure.tendsto_normalize_of_tendsto hw hn)
    ((ProbabilityMeasure.null_iff_toMeasure_null _ _).2 hb')
  have ht' : Tendsto (fun x => μ x (Iic κ)) atTop (𝓝 (ν (Iic κ))) := by
    simpa only [← FiniteMeasure.self_eq_mass_mul_normalize] using hw.mass.mul hp
  have ht : Tendsto (fun x => (μ x : Measure ℝ).real (Iic κ)) atTop
      (𝓝 ((ν : Measure ℝ).real (Iic κ))) :=
    (NNReal.continuous_coe.tendsto (ν (Iic κ))).comp ht'
  have hr : (ν : Measure ℝ).real (Iic κ) = κ := by
    rw [measureReal_def, hνκ, ENNReal.toReal_ofReal hκ.le]
  simpa only [μ, a, hr] using ht

end PrimeGap186

theorem PrimeGap186.sharp_harmonic_normalizer_tendsto
    (H : Finset ℕ) (κ : ℝ) (hκ : 0 < κ) :
    Filter.Tendsto
      (fun x : ℝ =>
        (∑ a ∈ Finset.Icc 1 ⌊x ^ κ⌋₊,
          if Squarefree a ∧ a.Coprime (PrimeGap186.presievingModulus H x) then
            1 / (a.totient : ℝ) else 0) /
          PrimeGap186.fragmentNormalization (PrimeGap186.presievingModulus H x) x)
      Filter.atTop (𝓝 κ) := by
  classical
  have ht := PrimeGap186.sharp_scalar_measure_tendsto H κ hκ
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [FiniteMeasure.map_smul _ (f := fun v : Fin 1 → ℝ => v 0)
      (measurable_pi_apply 0).aemeasurable,
    FiniteMeasure.toMeasure_smul,
    measureReal_nnreal_smul_apply, PrimeGap186.sharp_scalar_cutoff_eq _ x κ hx hκ]
  have hB : 0 ≤ PrimeGap186.fragmentNormalization (PrimeGap186.presievingModulus H x) x :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.log_nonneg hx.le)
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hB)]
  exact (div_eq_inv_mul _ _).symm

end
end

section



/-! target168_helmcert_audit.md §7.2. The single-band realization is
used only for the added direction. Every root smaller than x is included
in the ambient prime range. The thresholds of the original F3 stay fixed. -/
open Filter MeasureTheory PrimeGap186
open scoped Topology ENNReal
namespace PrimeGap37.Helmert.Mass
noncomputable section
open Box (Owner)
open Bridge (Tables rho h)
open Harmonic (BR Bx)
abbrev Band := Fin 1 → ℝ
abbrev Data := Owner → Band
def cap : ℝ := rho⁻¹
def cuts : Fin 2 → ℝ := ![0,cap]
def ev : Band → ℝ := fun y => y 0
def scale : ℝ≥0∞ := ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * cap)
def nu : Measure Band := scale • Measure.map (fragmentBandMasses (m:=0) cuts) (fragmentLaw cap)
def R (x : ℝ) : ℝ := x ^ rho
def Q (x W : ℕ) := (∏ p ∈ fragmentPrimes W (R x) cap, p).divisors
def U (x : ℕ) (s : ℕ) : Band :=
  fragmentBandMasses (m:=0) cuts (primeLogConfiguration (R x) s)

theorem rho_positive : 0 < rho := by norm_num [rho]
theorem cap_positive : 0 < cap := inv_pos.mpr rho_positive
theorem cap_large : 5904*h < cap := by
  norm_num [Bridge.h,cap,Bridge.rho]
theorem cuts_strict : StrictMono cuts := by
  simpa [Fin.strictMono_iff_lt_succ,cuts] using cap_positive
theorem ev_meas : Measurable ev := measurable_pi_apply 0

instance : IsFiniteMeasure nu := by
  let : IsProbabilityMeasure (fragmentLaw cap) := fragmentLaw_isProbabilityMeasure cap
  exact (Measure.map (fragmentBandMasses (m:=0) cuts) (fragmentLaw cap)).smul_finite
    (show scale ≠ ∞ from ENNReal.ofReal_ne_top)

theorem ev_push :
    nu.map ev = scale • Measure.map (fun c : FiniteMeasure ℝ => (c.mass : ℝ)) (fragmentLaw cap) := by
  rw [nu,Measure.map_smul _ ev_meas.aemeasurable,Measure.map_map ev_meas (measurable_fragmentBandMasses (m:=0) cuts)]
  apply congrArg (fun μ : Measure ℝ => scale • μ)
  apply Measure.map_congr
  filter_upwards [ae_restrict_Ioc_fragmentLaw cap] with c hc
  change ((c.restrict (Set.Ioc (0:ℝ) cap)).mass : ℝ) = (c.mass : ℝ)
  rw [hc]

theorem push_ac : nu.map ev ≪ volume := by
  rw [ev_push,scale,normalized_fragmentLaw_mass_eq_dickman cap cap_positive]
  exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

theorem ev_atomless (v : ℝ) : nu.map ev {v} = 0 :=
  push_ac (measure_singleton v)

theorem ev_volume : (nu.map ev).restrict (Set.Ico 0 cap) = volume.restrict (Set.Ico 0 cap) := by
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ico' (b:=cap) (ev_atomless 0)),
      ← Measure.restrict_congr_set (Ioo_ae_eq_Ico (μ:=volume) (a:=(0:ℝ)) (b:=cap)),ev_push]
  exact fragmentLaw_mass_restrict_Ioo cap cap_positive

theorem ev_ae_ne (v : ℝ) : ∀ᵐ y ∂nu, ev y ≠ v := by
  have h := ev_atomless v
  rw [Measure.map_apply ev_meas (measurableSet_singleton _)] at h
  change nu {y | ev y = v} = 0 at h
  apply ae_iff.mpr
  simpa only [ne_eq,not_not] using h

theorem pow_cap {x : ℝ} (hx : 0 ≤ x) : (R x)^cap = x := by
  rw [R,cap,← Real.rpow_mul hx,mul_inv_cancel₀ rho_positive.ne',Real.rpow_one]

theorem R_gt {x : ℕ} (hx : 1 < x) : 1 < R x :=
  Real.one_lt_rpow (by exact_mod_cast hx) rho_positive

theorem real_normalizer (x W : ℕ) :
    fragmentNormalization W (R x) = BR x W := by
  rcases Nat.eq_zero_or_pos x with h|h
  · simp [h,fragmentNormalization,R,BR,Bx,Real.zero_rpow rho_positive.ne']
  rw [fragmentNormalization,R,Real.log_rpow (by exact_mod_cast h : (0:ℝ)<x),BR,Bx]
  ring

theorem div_mass {x W s : ℕ} (hx : 1 < x) (hs : s ∈ Q x W) :
    ev (U x s) = Real.log s / (rho*Real.log x) := by
  change (((primeLogConfiguration (R x) s).restrict (Set.Ioc 0 cap)).mass : ℝ) = _
  rw [fragment_divisor_configuration_mass W (R x) cap (R_gt hx) cap_positive s hs,
    R,Real.log_rpow (by exact_mod_cast Nat.zero_lt_of_lt hx : (0:ℝ)<x)]

#print axioms PrimeGap186.normalized_fragmentLaw_mass_eq_dickman
#print axioms PrimeGap186.fragmentLaw_mass_restrict_Ioo
#print axioms PrimeGap186.ae_restrict_Ioc_fragmentLaw
#print axioms PrimeGap186.fragment_divisor_configuration_mass
#print axioms rho_positive
#print axioms cap_positive
#print axioms cap_large
#print axioms cuts_strict
#print axioms ev_meas
#print axioms ev_push
#print axioms push_ac
#print axioms ev_atomless
#print axioms ev_volume
#print axioms ev_ae_ne
#print axioms pow_cap
#print axioms R_gt
#print axioms real_normalizer
#print axioms div_mass
end
end PrimeGap37.Helmert.Mass

end

section


/-! target168_helmcert_audit.md §7.2. The actual one-band profile is a
finite box function, bounded and continuous at almost every configuration. -/
open Filter MeasureTheory PrimeGap186
open scoped Topology
namespace PrimeGap37.Helmert.Mass
noncomputable section
open Box (Owner)
open Extra (Wide)
open Bridge (Tables correction h)
open RealCell (cell box lifted Slot Totals)
def readTotals (X : Data) : Totals := fun j => ev (X j)
def F (t : Tables) (X : Data) : ℝ := lifted t (readTotals X)
abbrev joint (n : ℕ) := Measure.pi (fun _ : Fin n => nu)

theorem lifted_meas (t : Tables) : Measurable (lifted t) := by
  change Measurable (fun q => ∑ x : Wide, (box x).indicator (fun _ => correction t x) q)
  exact Finset.measurable_fun_sum _ (fun x _ => measurable_const.indicator
    (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ico)))

theorem totals_meas : Measurable readTotals :=
  by
    apply Measurable.of_eval
    intro j
    exact ev_meas.comp (measurable_pi_apply j)

theorem read_meas {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : Y → ℝ} {g : X → Y} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => f (g x)) := hf.comp hg

theorem F_meas (t : Tables) : Measurable (F t) := read_meas (f:=lifted t) (g:=readTotals) (lifted_meas t) totals_meas

theorem F_bounded (t : Tables) : Bornology.IsBounded (Set.range (F t)) := by
  apply ((Set.finite_range (correction t)).insert 0).isBounded.subset
  rintro _ ⟨X,rfl⟩
  by_cases hX : F t X = 0
  · exact Set.mem_insert_iff.mpr (Or.inl hX)
  obtain ⟨x,hx,_⟩ := RealCell.nonzero t hX
  exact Set.mem_insert_iff.mpr (Or.inr ⟨x,(RealCell.on_box t hx).symm⟩)

theorem avoid (j : Owner) (v : ℝ) : ∀ᵐ X ∂joint 37, readTotals X j ≠ v :=
  (Measure.quasiMeasurePreserving_eval (fun _ : Owner => nu) j).ae (ev_ae_ne v)

private theorem local_lt (X : Data) (j : Owner) (a : ℝ)
    (ha : readTotals X j ≠ a) :
    ∀ᶠ Y in 𝓝 X, readTotals Y j < a ↔ readTotals X j < a := by
  have hc : Continuous (fun Y : Data => readTotals Y j) :=
    (continuous_apply (0 : Fin 1)).comp (continuous_apply j)
  rcases ha.lt_or_gt with he|he
  · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds he)] with Y hY
    exact iff_of_true hY he
  · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds he)] with Y hY
    exact iff_of_false (not_lt.mpr (le_of_lt hY)) (not_lt.mpr he.le)

theorem F_cont (t : Tables) : ∀ᵐ X ∂joint 37, ContinuousAt (F t) X := by
  have he : ∀ᵐ X ∂joint 37, ∀ (j : Owner) (k : Slot),
      readTotals X j ≠ k.val*h ∧ readTotals X j ≠ ((k.val:ℝ)+1)*h :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => (avoid j _).and (avoid j _)
  filter_upwards [he] with X hX
  have hl : ∀ᶠ Y in 𝓝 X, ∀ (j : Owner) (k : Slot),
      readTotals Y j ∈ cell k ↔ readTotals X j ∈ cell k := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    filter_upwards [local_lt X j _ (hX j k).1, local_lt X j _ (hX j k).2] with Y h₁ h₂
    simp only [cell,Set.mem_Ico,← not_lt,h₁,h₂]
  have hu : F t =ᶠ[𝓝 X] fun _ => F t X := by
    filter_upwards [hl] with Y hY
    unfold F lifted
    apply Finset.sum_congr rfl
    intro x _
    have hb : readTotals Y ∈ box x ↔ readTotals X ∈ box x := by
      exact forall_congr' fun j => forall_congr' fun _ => hY j (x j)
    by_cases h : readTotals Y ∈ box x
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (hb.mp h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hb.mpr h)]
  exact continuousAt_const.congr hu.symm

#print axioms lifted_meas
#print axioms totals_meas
#print axioms read_meas
#print axioms F_meas
#print axioms F_bounded
#print axioms avoid
#print axioms F_cont
end
end PrimeGap37.Helmert.Mass

end

section


/-! target168_helmcert_audit.md §7.2. Limit calculation for the two erased
axes. The other 36 coordinates are held fixed throughout the inner integral. -/
open Filter MeasureTheory PrimeGap186
open scoped Topology
namespace PrimeGap37.Helmert.Mass
set_option maxRecDepth 4096
noncomputable section
open Box (Owner)
open Bridge (Tables h)
open RealCell (lifted cell Totals)
abbrev Tail := Fin 36 → Band
abbrev Double := Fin 38 → Band

theorem in_cap (t : Tables) {q : Totals} (hq : lifted t q ≠ 0) (i : Owner) :
    q i ∈ Set.Ico 0 cap := by
  obtain ⟨x,hx,_⟩ := RealCell.nonzero t hq
  have hc : q i ∈ cell (x i) := hx i (Set.mem_univ i)
  have hl : (x i).val + 1 ≤ 5904 := (x i).isLt
  exact ⟨(mul_nonneg (Nat.cast_nonneg _) Bridge.h_pos.le).trans hc.1,
    hc.2.trans (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hl)
      Bridge.h_pos.le) cap_large)⟩

theorem fiber_erase (t : Tables) (q : Totals) (i : Owner) :
    ∫ z, lifted t (Function.update q i (ev z)) ∂nu = 0 := by
  let f := fun v : ℝ => lifted t (Function.update q i v)
  have hm : Measurable f := read_meas (lifted_meas t) (show Measurable (fun v : ℝ => Function.update q i v) by fun_prop)
  have he (v : ℝ) (hv : v ∉ Set.Ico 0 cap) : f v = 0 := by
    by_contra h
    exact hv (by simpa using in_cap t h i)
  change ∫ z, f (ev z) ∂nu = 0
  rw [← integral_map_of_stronglyMeasurable ev_meas hm.stronglyMeasurable,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero he,ev_volume,
    setIntegral_eq_integral_of_forall_compl_eq_zero he]
  exact RealCell.marginal t q i

theorem inserted (t : Tables) (i : Owner) (q : Tail) :
    ∫ z, F t (i.insertNth z q) ∂nu = 0 := by
  let w : Totals := i.insertNth 0 fun j => ev (q j)
  have hw (z : Band) : readTotals (i.insertNth z q) = Function.update w i (ev z) := by
    rw [show readTotals (i.insertNth z q) =
      i.insertNth (ev z) (fun j => ev (q j)) from (insertNth_comp i ev z q).symm]
    apply Fin.insertNth_eq_iff.mpr
    constructor
    · simp
    · ext j
      simp [Fin.removeNth,w]
  simp_rw [F,hw]
  exact fiber_erase t w i

def first (i : Owner) (p : Data × Band) : Data :=
  i.insertNth (p.1 (Fin.last 36)) (Fin.init p.1)
def second (i : Owner) (p : Data × Band) : Data :=
  i.insertNth p.2 (Fin.init p.1)
def pair (t : Tables) (i : Owner) (p : Data × Band) : ℝ :=
  F t (first i p) * F t (second i p)
def splitLast (v : Double) : Data × Band := (Fin.init v, v (Fin.last 37))

theorem pair_meas (t : Tables) (i : Owner) : Measurable (pair t i) :=
  (read_meas (F_meas t) (show Measurable (first i) by unfold first; fun_prop)).mul
    (read_meas (F_meas t) (show Measurable (second i) by unfold second; fun_prop))

theorem pair_integrable (t : Tables) (i : Owner) :
    Integrable (pair t i) ((joint 37).prod nu) := by
  unfold joint
  exact integrable_of_measurable_of_bounded_range _ _ (pair_meas t i)
    (isBounded_range_mul_comp (F_bounded t) (F_bounded t) (first i) (second i))

theorem double_zero (t : Tables) (i : Owner) :
    (∫ v, pair t i (splitLast v) ∂joint 38) = 0 := by
  have hp : MeasurePreserving splitLast (joint 38) ((joint 37).prod nu) :=
    measurePreserving_init_last (n:=37) nu
  rw [← integral_map_of_stronglyMeasurable hp.measurable (pair_meas t i).stronglyMeasurable,
    hp.map_eq,integral_prod _ (pair_integrable t i)]
  simp only [pair,first,second,integral_const_mul,inserted,mul_zero,integral_zero]

#print axioms in_cap
#print axioms fiber_erase
#print axioms inserted
#print axioms pair_meas
#print axioms pair_integrable
#print axioms double_zero
end
end PrimeGap37.Helmert.Mass

end

section


/-! target168_helmcert_audit.md §7.2, 186 lines 184164 and 184681.
Two independent erasures, no extra coprimality between their roots. -/
open Filter PrimeGap186
open scoped Topology
namespace PrimeGap37.Helmert.Mass
noncomputable section
open Box (Owner)
open Bridge (Tables rho)
open Harmonic (BR)
open scoped Classical

def expanded (t : Tables) (i : Owner) (x W : ℕ) : ℝ :=
  ∑ v ∈ Fintype.piFinset (fun _ : Fin 38 => Q x W),
    (∏ j, (Nat.totient (v j) : ℝ)⁻¹) *
      (if Squarefree (∏ j : Fin 37, v j.castSucc) ∧
          Squarefree ((∏ j : Fin 36, v j.castSucc.castSucc) * v (Fin.last 37)) then
        F t (fun l => U x (i.insertNth (α := fun _ => ℕ) (v (Fin.last 36).castSucc)
            (Fin.init (Fin.init v)) l)) *
        F t (fun l => U x (i.insertNth (α := fun _ => ℕ) (v (Fin.last 37))
          (Fin.init (Fin.init v)) l)) else 0)

def inner (t : Tables) (i : Owner) (x W : ℕ) (r : Fin 36 → ℕ) : ℝ :=
  ∑ a ∈ Q x W, (a.totient : ℝ)⁻¹ *
    (if Squarefree (a * ∏ j, r j) then
      F t (fun l => U x (i.insertNth (α := fun _ => ℕ) a r l)) else 0)

def squared (t : Tables) (i : Owner) (x W : ℕ) : ℝ :=
  ∑ r ∈ Fintype.piFinset (fun _ : Fin 36 => Q x W),
    (∏ j, (Nat.totient (r j) : ℝ)⁻¹) * (inner t i x W r)^2

theorem factor (t : Tables) (i : Owner) (x W : ℕ) :
    expanded t i x W = squared t i x W := by
  refine (harmonic_sum_snoc_snoc_insertNth (n:=36) (Q x W) i (U x) (F t) (F t)).trans ?_
  exact Finset.sum_congr rfl fun r _ => (mul_assoc _ _ _).trans (by rw [pow_two]; rfl)

theorem squared_zero (t : Tables) (i : Owner) (H : Finset ℕ) :
    Tendsto (fun x : ℕ => ((BR x (presievingModulus H x))^38)⁻¹ *
      squared t i x (presievingModulus H x)) atTop (𝓝 0) := by
  have hd := tendsto_double_marginal_harmonic_sum (m:=0) (n:=36)
    H rho rho_positive i cap cap_positive cuts cuts_strict rfl rfl (F t) (F t)
    (F_meas t) (F_meas t) (F_bounded t) (F_bounded t) (F_cont t) (F_cont t)
  have he := hd.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  change Tendsto (fun x : ℕ => ((fragmentNormalization (presievingModulus H x) (R x))^38)⁻¹ *
    expanded t i x (presievingModulus H x)) atTop
    (𝓝 (∫ v, pair t i (splitLast v) ∂joint 38)) at he
  simpa only [factor,real_normalizer,double_zero] using he

#print axioms PrimeGap186.harmonic_sum_snoc_snoc_insertNth
#print axioms PrimeGap186.tendsto_double_marginal_harmonic_sum
#print axioms factor
#print axioms squared_zero
end
end PrimeGap37.Helmert.Mass

end

section


/-! target168_helmcert_audit.md §7.3. Transport of arithmetic roots through
the actual 186 prime set, with zero extension only on the vanishing cells. -/
open Filter PrimeGap186 Finset
open scoped Topology
namespace PrimeGap37.Helmert.Mass
noncomputable section
open Box (Owner)
open Bridge (Tables rho)
open Harmonic (BR value permitted product ownerRoot Axis Ret Others restore erased)
open scoped Classical
variable {x W s : ℕ} {i : Owner}

theorem Q_iff (hx : 1 < x) :
    s ∈ Q x W ↔ Squarefree s ∧ Nat.Coprime s W ∧ max 1 (s.primeFactors.sup id) ≤ x := by
  have h : 1 ≤ R x ^ cap := by
    rw [pow_cap (Nat.cast_nonneg _)]
    exact_mod_cast hx.le
  rw [Q,mem_fragment_divisors_iff _ _ _ h,pow_cap (Nat.cast_nonneg _),Nat.cast_le]

theorem Q_small (hx : 1 < x) (hs : s < x) :
    s ∈ Q x W ↔ Squarefree s ∧ Nat.Coprime s W := by
  rw [Q_iff hx]
  refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2, max_le hx.le ?_⟩⟩
  refine Finset.sup_le fun p hp => ?_
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero h.1.ne_zero) (Nat.dvd_of_mem_primeFactors hp)).trans hs.le

theorem Q_bound (hx : 1 < x) (hs : s ∈ Q x W) (h : ev (U x s) < cap) : s < x := by
  have hlog : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
  have hp : (0:ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero ((Q_iff hx).mp hs).1.ne_zero
  rw [div_mass hx hs,cap,div_lt_iff₀ (mul_pos rho_positive hlog),
    ←mul_assoc,inv_mul_cancel₀ rho_positive.ne',one_mul] at h
  exact Nat.cast_lt.mp ((Real.log_lt_log_iff hp (by exact_mod_cast Nat.zero_lt_of_lt hx)).mp h)

theorem owner_inj (x : ℕ) : Function.Injective (ownerRoot (x:=x)) :=
  fun _ _ he => Fin.ext (Nat.succ.inj he)

theorem owner_exists (hs : 0 < s) (hu : s < x) : ∃ a : Axis x, ownerRoot a = s :=
  ⟨⟨s-1,by omega⟩,Nat.sub_add_cancel hs⟩

def axes (i : Owner) : Fin 36 ≃ Others i := finSuccAboveEquiv i
def names (r : Ret i x) : Fin 36 → ℕ := fun j => ownerRoot (r (axes i j))

theorem names_inj (x : ℕ) (i : Owner) : Function.Injective (@names x i) := by
  intro r s he
  funext k
  obtain ⟨j,rfl⟩ := (axes i).surjective k
  exact owner_inj x (congrFun he j)

theorem names_exists (r : Fin 36 → ℕ) (hp : ∀ j, 0 < r j) (hu : ∀ j, r j < x) :
    ∃ s : Ret i x, names s = r := by
  choose a ha using fun j => owner_exists (hp j) (hu j)
  refine ⟨fun k => a ((axes i).symm k), ?_⟩
  funext j
  simp only [names,Equiv.symm_apply_apply,ha]

theorem names_prod (r : Ret i x) :
    ∏ j, names r j = Harmonic.retProduct r :=
  (axes i).prod_comp (fun k => ownerRoot (r k))

theorem names_phi (r : Ret i x) :
    ∏ j, (Nat.totient (names r j):ℝ)⁻¹ = (Harmonic.phiRet r)⁻¹ := by
  rw [Finset.prod_inv_distrib,Harmonic.phiRet]
  exact congrArg Inv.inv ((axes i).prod_comp (fun k => (Nat.totient (ownerRoot (r k)):ℝ)))

theorem restoration (r : Ret i x) (a : Axis x) :
    i.insertNth (ownerRoot a) (names r) = fun k => ownerRoot (restore i a r k) := by
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · rw [Harmonic.restore_value]
  · funext j
    exact congrArg ownerRoot (congrFun (Harmonic.remove_restore i a r) (axes i j)).symm

theorem restore_Q (r : Ret i x) (a : Axis x) (hr : ∀ j, names r j ∈ Q x W)
    (ha : ownerRoot a ∈ Q x W) (k : Owner) : ownerRoot (restore i a r k) ∈ Q x W := by
  by_cases he : k = i
  · subst k
    rwa [Harmonic.restore_value]
  obtain ⟨j,hj⟩ := (axes i).surjective ⟨k,he⟩
  have h := hr j
  rw [names,hj] at h
  change ownerRoot (Harmonic.remove i (restore i a r) ⟨k,he⟩) ∈ _
  rwa [Harmonic.remove_restore]

theorem permitted_Q (hx : 1 < x) (u : Harmonic.Roots x) (h : permitted W u) (k : Owner) :
    ownerRoot (u k) ∈ Q x W :=
  (Q_small hx (Harmonic.owner_bound _)).mpr
    ⟨Harmonic.squarefree_axis W u h k,Nat.coprime_fintype_prod_left_iff.mp h.2 k⟩

theorem value_permitted (t : Tables) (u : Harmonic.Roots x) (h : value t W u ≠ 0) :
    permitted W u := by
  by_contra he
  exact h (by simp [value,he])

theorem retained_Q (t : Tables) (r : Ret i x) (hx : 1 < x) (h : erased t W i r ≠ 0) :
    ∀ j, names r j ∈ Q x W := by
  have hw : ∃ a : Axis x, value t W (restore i a r) ≠ 0 := by
    by_contra! h₀
    exact h (by simp [erased,h₀])
  obtain ⟨a,ha⟩ := hw
  intro j
  have hq := permitted_Q hx _ (value_permitted t _ ha) (axes i j).val
  change ownerRoot (Harmonic.remove i (restore i a r) (axes i j)) ∈ _ at hq
  rwa [Harmonic.remove_restore] at hq

theorem exact_value (t : Tables) (r : Ret i x) (a : Axis x)
    (hx : 1 < x) (hr : ∀ j, names r j ∈ Q x W) (ha : ownerRoot a ∈ Q x W) :
    value t W (restore i a r) =
      if Squarefree (ownerRoot a * ∏ j, names r j) then
        F t (fun l => U x (i.insertNth (α := fun _ => ℕ) (ownerRoot a) (names r) l))
      else 0 := by
  have hd (k : Owner) := restore_Q r a hr ha k
  have hc : Nat.Coprime (product (restore i a r)) W :=
    Nat.coprime_fintype_prod_left_iff.mpr fun k => ((Q_iff hx).mp (hd k)).2.1
  have ht : readTotals (fun k => U x (ownerRoot (restore i a r k))) =
      Harmonic.totals (restore i a r) :=
    funext fun k => div_mass hx (hd k)
  rw [restoration,names_prod,←Harmonic.restore_product,F,ht]
  unfold value
  exact if_congr (show permitted W (restore i a r) ↔ Squarefree (product (restore i a r)) from
    ⟨And.left,fun h => ⟨h,hc⟩⟩) rfl rfl

#print axioms Q_iff
#print axioms Q_small
#print axioms Q_bound
#print axioms owner_inj
#print axioms owner_exists
#print axioms names_inj
#print axioms names_exists
#print axioms names_prod
#print axioms names_phi
#print axioms restoration
#print axioms restore_Q
#print axioms permitted_Q
#print axioms value_permitted
#print axioms retained_Q
#print axioms exact_value
end
end PrimeGap37.Helmert.Mass

end

section


/-! target168_helmcert_audit.md §7.3. Exact transport, including the two
powers supplied by the erased harmonic factors. -/
open Filter PrimeGap186 Finset
open scoped Topology
namespace PrimeGap37.Helmert.Mass
noncomputable section
open Box (Owner)
open Bridge (Tables)
open Harmonic (Axis Ret BR J rawEnergy erased ownerRoot restore value phiRet)
open scoped Classical
variable {x W : ℕ} {i : Owner}

def row (t : Tables) (i : Owner) (x : ℕ) (r : Fin 36 → ℕ) (a : ℕ) : ℝ :=
  (a.totient : ℝ)⁻¹ * (if Squarefree (a * ∏ j, r j) then
    F t (fun l => U x (i.insertNth (α := fun _ => ℕ) a r l)) else 0)

theorem row_range (t : Tables) (hx : 1 < x) {r : Fin 36 → ℕ} {a : ℕ}
    (hr : ∀ j, r j ∈ Q x W) (ha : a ∈ Q x W) (h : row t i x r a ≠ 0) :
    a < x ∧ ∀ j, r j < x := by
  have hf : F t (fun l => U x (i.insertNth (α := fun _ => ℕ) a r l)) ≠ 0 := by
    intro e
    exact h (by simp [row,e])
  have h₁ (l : Owner) : ev (U x (i.insertNth (α := fun _ => ℕ) a r l)) < cap :=
    (in_cap t hf l).2
  refine ⟨Q_bound hx ha (by simpa using h₁ i), fun j =>
    Q_bound hx (hr j) (by simpa using h₁ (i.succAbove j))⟩

theorem axis_row (t : Tables) (hx : 1 < x) (r : Ret i x)
    (hr : ∀ j, names r j ∈ Q x W) (a : Axis x) (ha : ownerRoot a ∈ Q x W) :
    value t W (restore i a r) / Nat.totient (ownerRoot a) =
      row t i x (names r) (ownerRoot a) := by
  rw [exact_value t r a hx hr ha,div_eq_mul_inv,mul_comm,row]

theorem erase_row (t : Tables) (hx : 1 < x) (r : Ret i x)
    (hr : ∀ j, names r j ∈ Q x W) :
    erased t W i r = (BR x W)⁻¹ * inner t i x W (names r) := by
  unfold erased
  congr 1
  change _ = ∑ b ∈ Q x W, row t i x (names r) b
  have hm (a : Axis x)
      (h : value t W (restore i a r) / Nat.totient (ownerRoot a) ≠ 0) :
      ownerRoot a ∈ Q x W := by
    have hv : value t W (restore i a r) ≠ 0 := fun he => h (by rw [he,zero_div])
    simpa only [Harmonic.restore_value] using
      permitted_Q hx _ (value_permitted t _ hv) i
  refine sum_bij_ne_zero (fun a _ _ => ownerRoot a) (fun a _ h => hm a h)
    (fun _ _ _ _ _ _ e => owner_inj x e) ?_ (fun a _ h => axis_row t hx r hr a (hm a h))
  intro b hb hn
  obtain ⟨a,rfl⟩ := owner_exists (Nat.pos_of_ne_zero ((Q_iff hx).mp hb).1.ne_zero)
    (row_range t hx hr hb hn).1
  exact ⟨a,mem_univ a,by rwa [axis_row t hx r hr a hb],rfl⟩

theorem inner_range (t : Tables) (hx : 1 < x) {r : Fin 36 → ℕ}
    (hr : ∀ j, r j ∈ Q x W) (h : inner t i x W r ≠ 0) :
    ∃ s : Ret i x, names s = r := by
  change (∑ a ∈ Q x W, row t i x r a) ≠ 0 at h
  obtain ⟨a,ha,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact names_exists r (fun j => Nat.pos_of_ne_zero ((Q_iff hx).mp (hr j)).1.ne_zero)
    (row_range t hx hr ha hn).2

theorem exact_term (t : Tables) (hx : 1 < x) (s : Ret i x)
    (hs : ∀ j, names s j ∈ Q x W) :
    (erased t W i s)^2 / phiRet s =
      (BR x W)⁻¹^2 * ((∏ j, (Nat.totient (names s j):ℝ)⁻¹) *
        (inner t i x W (names s))^2) := by
  rw [erase_row t hx s hs,names_phi,div_eq_mul_inv,mul_pow]
  ring

theorem raw_eq (t : Tables) (hx : 1 < x) (W : ℕ) (i : Owner) :
    rawEnergy t x W i = (BR x W)⁻¹^2 * squared t i x W := by
  rw [rawEnergy,squared,mul_sum]
  have hm (s : Ret i x) (h : (erased t W i s)^2 / phiRet s ≠ 0) :
      ∀ j, names s j ∈ Q x W :=
    retained_Q t s hx (fun he => h (by simp [he]))
  refine sum_bij_ne_zero (fun s _ _ => names s)
    (fun s _ h => Fintype.mem_piFinset.mpr (hm s h))
    (fun _ _ _ _ _ _ e => names_inj x i e) ?_
    (fun s _ h => exact_term t hx s (hm s h))
  intro r hr hn
  have he : inner t i x W r ≠ 0 := fun h => hn (by simp [h])
  obtain ⟨s,rfl⟩ := inner_range t hx (Fintype.mem_piFinset.mp hr) he
  exact ⟨s,mem_univ s,by rwa [exact_term t hx s (Fintype.mem_piFinset.mp hr)],rfl⟩

theorem J_eq (t : Tables) (hx : 1 < x) (W : ℕ) (i : Owner) :
    J t x W i = ((BR x W)^38)⁻¹ * squared t i x W := by
  rw [J,raw_eq t hx,←mul_assoc,←pow_add,inv_pow]

theorem J_zero (t : Tables) (H : Finset ℕ) (i : Owner) :
    Tendsto (fun x : ℕ => J t x (presievingModulus H x) i) atTop (𝓝 0) := by
  refine (squared_zero t i H).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  exact (J_eq t hx _ i).symm

#print axioms row_range
#print axioms axis_row
#print axioms erase_row
#print axioms inner_range
#print axioms exact_term
#print axioms raw_eq
#print axioms J_eq
#print axioms J_zero
end
end PrimeGap37.Helmert.Mass

end

section



/-! target168_helmcert_audit.md §7.4. The auxiliary cutoff remains sharp.
No coefficient is changed. This file proves the diagonal limit separately
from the passage from periods to the actual interval. -/
open Filter PrimeGap186
open scoped Topology
namespace PrimeGap37.Helmert.Mass
noncomputable section
open Box (Owner)
open Bridge (Tables rho)
open Harmonic (Bx BR Pscale G J independent)
open scoped Classical

def W (H : Finset ℕ) (x : ℕ) : ℕ := presievingModulus H x
def fullMass (x w : ℕ) : ℝ := harmonicFragmentMass w x 1

theorem G_limit (H : Finset ℕ) :
    Tendsto (fun x : ℕ => G x (W H x) / Bx x (W H x)) atTop (𝓝 0.000005) := by
  have h := (sharp_harmonic_normalizer_tendsto H 0.000005 (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have he (x w : ℕ) : G x w =
      ∑ a ∈ Finset.Icc 1 ⌊(x:ℝ)^(0.000005:ℝ)⌋₊,
        if Squarefree a ∧ a.Coprime w then 1/(a.totient:ℝ) else 0 := by
    unfold G Harmonic.allowed Harmonic.cut
    exact Finset.sum_filter _ _
  simpa only [he,W,Bx,fragmentNormalization,Function.comp_def] using h

theorem W_positive (H : Finset ℕ) (x : ℕ) : 0 < W H x := presieving_pos H x

theorem mass_limit (H : Finset ℕ) :
    Tendsto (fun x : ℕ => fullMass x (W H x) / Bx x (W H x))
      atTop (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
  have h := (harmonic_fragment_normalizer_tendsto H 1 1 zero_lt_one zero_lt_one).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa only [W,Bx,fragmentNormalization,fullMass,Function.comp_def,Real.rpow_one,mul_one] using h

theorem independent_zero (t : Tables) (H : Finset ℕ) (i : Owner) :
    Tendsto (fun x : ℕ => (x:ℝ)/(W H x) * independent t x (W H x) i / Pscale x (W H x))
      atTop (𝓝 0) := by
  have h := ((G_limit H).inv₀ (by norm_num)).mul (J_zero t H i)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  rw [Harmonic.diagonal_normalized t i hx (W_positive H x),inv_div]
  rfl

def normalizedError (x w : ℕ) (C : ℝ) : ℝ :=
  rho⁻¹^36 * (Bx x w/G x w)^2 * (fullMass x w / Bx x w)^37 *
    Local.overlapError x w * (C * (fullMass x w / Bx x w) / rho)^2

theorem normalized_zero (H : Finset ℕ) (C : ℝ) :
    Tendsto (fun x : ℕ => normalizedError x (W H x) C) atTop (𝓝 0) := by
  have h := ((G_limit H).inv₀ (by norm_num)).pow 2
  have g := (((h.const_mul (rho⁻¹^36)).mul ((mass_limit H).pow 37)).mul
    (Local.overlapError_zero H)).mul ((((mass_limit H).const_mul C).div_const rho).pow 2)
  simpa only [normalizedError,W,inv_div,mul_zero,zero_mul] using g

theorem prime_remaining (t : Tables) (H : Finset ℕ) (i : Owner) (b : ℕ → ℕ)
    (hc : Tendsto (fun x : ℕ => |Harmonic.majorant t x (W H x) (b x) i -
        (x:ℝ)/(W H x) * independent t x (W H x) i| / Pscale x (W H x)) atTop (𝓝 0)) :
    Tendsto (fun x : ℕ => Harmonic.actual t x (W H x) (b x) i / Pscale x (W H x))
      atTop (𝓝 0) :=
  Harmonic.auxiliary_limit t i (W H) b (.of_forall (W_positive H))
    (G_limit H) (J_zero t H i) hc

#print axioms PrimeGap186.sharp_harmonic_normalizer_tendsto
#print axioms PrimeGap186.harmonic_fragment_normalizer_tendsto
#print axioms G_limit
#print axioms W_positive
#print axioms mass_limit
#print axioms independent_zero
#print axioms normalized_zero
#print axioms prime_remaining
end
end PrimeGap37.Helmert.Mass

end

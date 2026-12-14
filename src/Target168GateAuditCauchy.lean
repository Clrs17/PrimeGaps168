import Target168GateAuditFailures

/-! target168_gateaudit_ordinary.md §10. The axis support and the exact
Cauchy step on the actual projected mother. The retained-event dependence
is on 36 axes only. The coarser constant agrees with the main ledger. -/
open MeasureTheory PrimeGap186 Filter Finset
open scoped Classical Topology ENNReal
namespace PrimeGap37.GateAuditCauchy
open PrimeGap37.Helmert
open Box (Owner)
open Insertion (Config)
open SmallTail (law length length_meas)
open GateAuditBand (c read values)
open GateAuditLaw (Spec mother shape)
open GateAuditRead (draw axes)
open GateAuditFubini (Env parent erased extension passes)
open GateAuditFailures (parent_meas parent_bound)
noncomputable section
variable {m : ℕ}

def window : Set Config := length ⁻¹' Set.Ico 0 0.2844

theorem window_meas : MeasurableSet window := length_meas measurableSet_Ico

theorem window_mass : (law c).real window ≤ 0.2844 := by
  have ha : (law c).map length ≤ volume := by
    rw [SmallTail.cap_mass GateAuditBand.cap_pos]
    have h : SmallTail.profile c ≤ᵐ[volume.restrict (Set.Ici (0:ℝ))] 1 :=
      .of_forall fun t => ENNReal.ofReal_le_one.mpr
        (dickmanRho_analytic.2.2.2.2.2.1 (t/c)).2
    refine (withDensity_mono h).trans ?_
    rw [withDensity_one]
    exact Measure.restrict_le_self
  have hw := ha (Set.Ico 0 0.2844)
  rw [Measure.map_apply length_meas measurableSet_Ico,Real.volume_Ico,sub_zero] at hw
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hw).trans_eq
    (ENNReal.toReal_ofReal (by norm_num))

def sectionValue (s : Spec m) (i : Owner) (Y : Env) (a : Config) : ℝ :=
  parent s (extension i (Y,a))

theorem section_active (s : Spec m) (i : Owner) (Y : Env) :
    ∀ᵐ a ∂law c, sectionValue s i Y a ≠ 0 → a ∈ window := by
  have hs : ∀ᵐ a ∂law c, GateAuditRead.good a :=
    Measure.ae_smul_measure (ae_restrict_Ioc_fragmentLaw c) _
  filter_upwards [hs] with a ha
  intro hn
  let X := extension i (Y,a)
  let f : Owner → ℕ := shape id (draw s.grid X)
  have ht : (∑ k, f k) ≤ 1421 := by
    by_contra hh
    apply hn
    change mother s id (draw s.grid X) = 0
    rw [mother,ite_eq_right (fun h => hh h.1)]
  have hl : f i ≤ 1421 :=
    (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans ht
  have hk : (f i : ℝ) ≤ 1421 := by exact_mod_cast hl
  simp only [f,shape,draw,id_eq,X,extension,Fin.insertNth_apply_same,
    GateAuditRead.length_eq _ ha] at hk
  refine ⟨a.mass.coe_nonneg,?_⟩
  change length a < 0.2844
  linarith [Nat.lt_floor_add_one (5000 * length a)]

theorem section_meas (s : Spec m) (i : Owner) (Y : Env) :
    Measurable (sectionValue s i Y) := by
  have hf := (parent_meas s).comp ((GateAuditFubini.inserted i).measurable.comp
    (measurable_const (a:=Y) |>.prodMk (measurable_id (α:=Config))))
  simp only [Function.comp_def,id_eq] at hf
  unfold sectionValue
  exact hf

theorem section_integrable (s : Spec m) (i : Owner) (Y : Env) :
    Integrable (sectionValue s i Y) (law c) := by
  apply integrable_of_measurable_of_bounded_range _ _ (section_meas s i Y)
  refine (parent_bound s).subset ?_
  rintro _ ⟨a,rfl⟩
  exact ⟨extension i (Y,a),rfl⟩

theorem sq_integrable (s : Spec m) (i : Owner) (Y : Env) :
    Integrable (fun a => sectionValue s i Y a ^ 2) (law c) := by
  obtain ⟨C,_,h⟩ := (parent_bound s).exists_pos_norm_le
  refine Integrable.of_bound ((section_meas s i Y).pow_const 2).aestronglyMeasurable
    (C^2) (.of_forall fun a => ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h _ ⟨extension i (Y,a),rfl⟩) _

def second (s : Spec m) (i : Owner) (Y : Env) :=
  ∫ a, sectionValue s i Y a ^ 2 ∂law c

theorem sharp (s : Spec m) (i : Owner) (Y : Env) :
    erased s i Y ^ 2 ≤ 0.2844 * second s i Y := by
  let f := sectionValue s i Y
  let A := erased s i Y
  let L : ℝ := 0.2844
  have hf : Integrable f (law c) := section_integrable s i Y
  have hs : Integrable (fun a => f a ^ 2) (law c) := sq_integrable s i Y
  have hi : Integrable (window.indicator (fun _ => A^2)) (law c) :=
    (integrable_const _).indicator window_meas
  have hp : (fun a => 2*L*A*f a - L^2 * f a^2) ≤ᵐ[law c]
      window.indicator (fun _ => A^2) := by
    filter_upwards [section_active s i Y] with a ha
    by_cases h : a ∈ window
    · rw [Set.indicator_of_mem h]
      nlinarith [sq_nonneg (A-L*f a)]
    have hz : f a = 0 := by_contra fun hn => h (ha hn)
    simp [Set.indicator_of_notMem h,hz]
  have h := integral_mono_ae ((hf.const_mul (2*L*A)).sub (hs.const_mul (L^2))) hi hp
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hf.const_mul (2*L*A)) (hs.const_mul (L^2)),integral_const_mul,
    integral_const_mul,integral_indicator_const _ window_meas,smul_eq_mul] at h
  have he := h.trans (mul_le_mul_of_nonneg_right window_mass (sq_nonneg _))
  change 2*L*A*A-L^2*second s i Y ≤ L*A^2 at he
  change A^2 ≤ L * second s i Y
  unfold L at he ⊢
  linarith

theorem ledger (s : Spec m) (i : Owner) (Y : Env) :
    erased s i Y ^ 2 ≤ 0.2916 * second s i Y :=
  (sharp s i Y).trans (mul_le_mul_of_nonneg_right (by norm_num)
    (integral_nonneg fun _ => sq_nonneg _))

theorem lifted_sq (s : Spec m) (i : Owner) :
    Integrable (fun p : Env × Config => parent s (extension i p) ^ 2)
      ((axes 36).prod (law c)) := by
  have h36 : IsFiniteMeasure (axes 36) := by unfold axes; infer_instance
  have h := ((parent_meas s).comp (GateAuditFubini.inserted i).measurable).pow_const 2
  simp only [Function.comp_def] at h
  apply integrable_of_measurable_of_bounded_range _ _ h
  refine (GateAuditLaw.denominator_bound s).subset ?_
  rintro _ ⟨p,rfl⟩
  exact ⟨draw s.grid (extension i p),rfl⟩

theorem second_integrable (s : Spec m) (i : Owner) : Integrable (second s i) (axes 36) := by
  have h := (lifted_sq s i).integral_prod_left
  unfold second sectionValue
  exact h

theorem second_int (s : Spec m) (i : Owner) :
    (∫ Y, second s i Y ∂axes 36) = GateAuditLimit.physicalI s := by
  have h36 : IsFiniteMeasure (axes 36) := by unfold axes; infer_instance
  rw [GateAuditFubini.physicalI_eq,←(GateAuditFubini.inserted i).map_eq,
    integral_map_of_stronglyMeasurable (GateAuditFubini.inserted i).measurable
      ((parent_meas s).pow_const 2).stronglyMeasurable,
    integral_prod _ (lifted_sq s i)]
  rfl

theorem total_energy (s : Spec m) :
    (∑ i : Owner, ∫ Y, erased s i Y ^ 2 ∂axes 36) ≤
      37 * 0.2916 * GateAuditLimit.physicalI s := by
  calc
    _ ≤ ∑ _ : Owner, 0.2916 * GateAuditLimit.physicalI s := by
      refine sum_le_sum fun i _ => ?_
      rw [←second_int s i,←integral_const_mul]
      exact integral_mono (GateAuditFailures.energy s i)
        ((second_integrable s i).const_mul _) (ledger s i)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_assoc]

def failSecond (s : Spec m) :=
  ∑ i : Owner, ∫ Y, if passes s Y then 0 else second s i Y ∂axes 36

theorem failed_bound (s : Spec m) :
    GateAuditCRT.physicalFailure s ≤ 0.2916 * failSecond s := by
  rw [GateAuditFailures.physicalFailure_eq,GateAuditFailures.Jfail,failSecond,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hm := (measurableSet_setOfPred.mpr (GateAuditFailures.passes_meas s)).compl
  have h1 : Integrable (fun Y => if passes s Y then 0 else erased s i Y ^ 2) (axes 36) := by
    refine ((GateAuditFailures.energy s i).indicator hm).congr (.of_forall fun Y => ?_)
    by_cases h : passes s Y <;> simp [Set.indicator,h]
  have h2 : Integrable (fun Y => if passes s Y then 0 else second s i Y) (axes 36) := by
    refine ((second_integrable s i).indicator hm).congr (.of_forall fun Y => ?_)
    by_cases h : passes s Y <;> simp [Set.indicator,h]
  rw [←integral_const_mul]
  refine integral_mono h1 (h2.const_mul _) fun Y => ?_
  by_cases h : passes s Y
  · simp [h]
  simpa only [h,ite_false] using ledger s i Y

theorem real_failure (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => GateAuditCRT.failureTotal RoughWitness.trial x
      (Mass.W GateAuditFrozen.H x) (b x)) atTop
      (𝓝 (GateAuditCRT.cost * ((Bridge.rho^38)⁻¹ *
        GateAuditFailures.Jfail GateAuditFrozen.fixed))) := by
  rw [←GateAuditFailures.physicalFailure_eq]
  exact GateAuditCRT.failureTotal_frozen b

#print axioms lifted_sq
#print axioms second_integrable
#print axioms second_int
#print axioms total_energy
#print axioms failed_bound
#print axioms real_failure
#print axioms PrimeGap186.dickmanRho_analytic
#print axioms SmallTail.cap_mass
#print axioms window_meas
#print axioms window_mass
#print axioms section_active
#print axioms section_meas
#print axioms section_integrable
#print axioms sq_integrable
#print axioms sharp
#print axioms ledger
end
end PrimeGap37.GateAuditCauchy

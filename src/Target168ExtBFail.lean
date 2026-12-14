import Target168RoughScale

 
open MeasureTheory Finset
open scoped Classical ENNReal Topology
namespace PrimeGap37.ExtB
open PrimeGap37.Helmert
open Box (Owner)
open Insertion (Config)
open GateAuditFrozen (fixed)
open GateAuditRead (axes good)
open GateAuditFubini (Env parent erased extension passes)
open GateAuditCauchy (second)
open GateAuditFailures (Jfail)
noncomputable section

 

 
def h : ℝ := 1/5000
theorem step_eq_h : SmallTail.step = h := by norm_num [SmallTail.step, h]
 
def S : ℝ := 1458 * h
 
def b0 : ℝ := 3/400
def b1 : ℝ := 1/160
def b2 : ℝ := 1/192

 
def retain (i : Owner) (X : Owner → Config) : Env := fun j => X (i.succAbove j)

 
def cellCost (B : ℝ) (x : SmallTail.Codes 37) : ℝ :=
  (SmallGram.trialAt SmallGram.phi SmallGram.theta (SmallGram.vector x))^2 *
    SmallTail.batch B (SmallGram.vector x)

 
def cellSum (B : ℝ) : ℝ :=
  ∑ x : SmallTail.Codes 37, if SmallTail.size x ≤ 1421 then cellCost B x else 0

 
def D (B : ℝ) : ℝ := (1/37) * cellSum B

 

 
theorem low_index (l : SmallTail.Gate) : (fixed.low l).val = 45 - l.val := rfl

 
theorem retained_prefix (i : Owner) (X : Owner → Config) (l : SmallTail.Gate) :
    SmallTail.retained l i X =
      ∑ a ∈ univ.erase i, (X a : Measure ℝ).real (Set.Iic (SmallTail.tiny l)) := rfl

 
theorem retain_extension (i : Owner) (p : Env × Config) :
    retain i (extension i p) = p.1 := by
  funext j
  simp [retain, extension]

theorem retained_read (i : Owner) (X : Owner → Config) (hx : ∀ a, good (X a))
    (l : SmallTail.Gate) :
    GateAuditBand.mass univ (GateAuditLaw.below (fixed.low l))
      (GateAuditRead.draw fixed.grid (retain i X)) = SmallTail.retained l i X := by
  have hr (j : Fin 36) :
      GateAuditBand.read (GateAuditLaw.below (fixed.low l))
        (GateAuditBand.values fixed.grid (X (i.succAbove j))) =
      SmallTail.small (GateAuditLaw.tiny l) (X (i.succAbove j)) := by
    rw [GateAuditRead.prefix_eq fixed.grid (fixed.low l) (hx _)]
    rw [fixed.low_eq l]
  change (∑ j : Fin 36, GateAuditBand.read (GateAuditLaw.below (fixed.low l))
      (GateAuditBand.values fixed.grid (X (i.succAbove j)))) = SmallTail.retained l i X
  simp_rw [hr]
  unfold SmallTail.retained
  have he : GateAuditLaw.tiny l = SmallTail.tiny l := rfl
  rw [he]
  have h1 := Fin.sum_univ_succAbove
    (fun a => SmallTail.small (SmallTail.tiny l) (X a)) i
  have h2 := Finset.add_sum_erase (univ : Finset Owner)
    (fun a => SmallTail.small (SmallTail.tiny l) (X a)) (mem_univ i)
  exact add_left_cancel (h1.symm.trans h2.symm)

theorem passes_iff (i : Owner) (X : Owner → Config) (hx : ∀ a, good (X a)) :
    passes fixed (retain i X) ↔
      ∀ l : SmallTail.Gate, 1.8 * SmallTail.tiny l ≤ SmallTail.retained l i X := by
  unfold passes
  refine forall_congr' fun l => ?_
  rw [retained_read i X hx l]
  rfl

 
theorem fail_event (i : Owner) (X : Owner → Config) (hx : ∀ a, good (X a)) :
    ¬ passes fixed (retain i X) ↔
      ∃ l : SmallTail.Gate, SmallTail.retained l i X < 1.8 * SmallTail.tiny l := by
  rw [passes_iff i X hx]
  constructor
  · intro hh
    obtain ⟨l, hl⟩ := Classical.not_forall.mp hh
    exact ⟨l, not_le.mp hl⟩
  · rintro ⟨l, hl⟩ hh
    exact not_lt_of_ge (hh l) hl

 
def failSet (i : Owner) : Set (Owner → Config) := {X | ¬ passes fixed (retain i X)}

theorem retain_meas (i : Owner) : Measurable (retain i) :=
  Measurable.of_eval fun j => measurable_pi_apply (i.succAbove j)

theorem failSet_meas (i : Owner) : MeasurableSet (failSet i) := by
  have hm : Measurable (fun X => passes fixed (retain i X)) :=
    (GateAuditFailures.passes_meas fixed).comp (retain_meas i)
  exact (measurableSet_setOfPred.mpr hm).compl

 
theorem failSet_ae (i : Owner) (x : SmallTail.Codes 37) :
    failSet i ∩ SmallTail.sector (SmallGram.vector x) =ᵐ[axes 37]
      SmallTail.failedAny (SmallGram.vector x) i := by
  filter_upwards [GateAuditRead.supported 37] with X hX
  apply propext
  constructor
  · rintro ⟨hA, hs⟩
    obtain ⟨l, hl⟩ := (fail_event i X hX).mp hA
    exact Set.mem_iUnion.mpr ⟨l, ⟨hs, hl⟩⟩
  · intro hU
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hU
    exact ⟨(fail_event i X hX).mpr ⟨l, hl.2⟩, hl.1⟩

 

theorem parent_sq_integrable :
    Integrable (fun X => parent fixed X ^ 2) (axes 37) := by
  have : IsFiniteMeasure (axes 37) := by unfold axes; infer_instance
  have hm : Measurable (fun X => parent fixed X ^ 2) :=
    (GateAuditFailures.parent_meas fixed).pow_const 2
  apply PrimeGap186.integrable_of_measurable_of_bounded_range _ _ hm
  refine (GateAuditLaw.denominator_bound fixed).subset ?_
  rintro _ ⟨X, rfl⟩
  exact ⟨GateAuditRead.draw fixed.grid X, rfl⟩

theorem piece_integrable (x : SmallTail.Codes 37) (y : ℕ) :
    Integrable (SmallGram.piece x y) (axes 37) := by
  have : IsFiniteMeasure (axes 37) := by unfold axes; infer_instance
  exact (integrable_const _).indicator (SmallTail.sector_meas (SmallGram.vector x))

theorem cover_integrable : Integrable SmallGram.cover (axes 37) := by
  have hin (y : ℕ) : Integrable
      (fun X => ∑ x : SmallTail.Codes 37, SmallGram.piece x y X) (axes 37) :=
    integrable_finsetSum _ fun x _ => piece_integrable x y
  exact integrable_finsetSum (range 1422) fun y _ => hin y

 
theorem fail_integral (i : Owner) :
    (∫ Y, if passes fixed Y then 0 else second fixed i Y ∂axes 36) =
      ∫ X, if passes fixed (retain i X) then 0 else parent fixed X ^ 2 ∂axes 37 := by
  have h36 : IsFiniteMeasure (axes 36) := by unfold axes; infer_instance
  let μ := (axes 36).prod (SmallTail.law GateAuditBand.c)
  let f : Env × Config → ℝ := fun p =>
    if passes fixed p.1 then 0 else parent fixed (extension i p) ^ 2
  let g : (Owner → Config) → ℝ := fun X =>
    if passes fixed (retain i X) then 0 else parent fixed X ^ 2
  have hA' : MeasurableSet {p : Env × Config | ¬ passes fixed p.1} := by
    have hm : Measurable (fun p : Env × Config => passes fixed p.1) :=
      (GateAuditFailures.passes_meas fixed).comp measurable_fst
    exact (measurableSet_setOfPred.mpr hm).compl
  have hf : Integrable f μ := by
    refine ((GateAuditCauchy.lifted_sq fixed i).indicator hA').congr
      (.of_forall fun p => ?_)
    by_cases hp : passes fixed p.1 <;> simp [f, Set.indicator, hp]
  have hg : Measurable g := by
    refine Measurable.ite ?_ measurable_const
      ((GateAuditFailures.parent_meas fixed).pow_const 2)
    exact measurableSet_setOfPred.mpr
      ((GateAuditFailures.passes_meas fixed).comp (retain_meas i))
  have hinner (Y : Env) : (if passes fixed Y then 0 else second fixed i Y) =
      ∫ a, f (Y, a) ∂SmallTail.law GateAuditBand.c := by
    by_cases hY : passes fixed Y
    · simp [f, hY]
    · simp [f, hY, second, GateAuditCauchy.sectionValue]
  calc (∫ Y, if passes fixed Y then 0 else second fixed i Y ∂axes 36)
      = ∫ Y, ∫ a, f (Y, a) ∂SmallTail.law GateAuditBand.c ∂axes 36 :=
          integral_congr_ae (.of_forall fun Y => hinner Y)
    _ = ∫ p, f p ∂μ := (integral_prod f hf).symm
    _ = ∫ X, g X ∂axes 37 := by
          rw [← (GateAuditFubini.inserted i).map_eq,
            integral_map_of_stronglyMeasurable (GateAuditFubini.inserted i).measurable
              hg.stronglyMeasurable]
          refine integral_congr_ae (.of_forall fun p => ?_)
          simp only [g, f]
          rw [retain_extension i p]

 
theorem fail_sharp (i : Owner) :
    (∫ Y, if passes fixed Y then 0 else erased fixed i Y ^ 2 ∂axes 36) ≤
      0.2844 * ∫ Y, if passes fixed Y then 0 else second fixed i Y ∂axes 36 := by
  have hm := (measurableSet_setOfPred.mpr (GateAuditFailures.passes_meas fixed)).compl
  have h1 : Integrable (fun Y => if passes fixed Y then 0 else erased fixed i Y ^ 2)
      (axes 36) := by
    refine ((GateAuditFailures.energy fixed i).indicator hm).congr (.of_forall fun Y => ?_)
    by_cases h : passes fixed Y <;> simp [Set.indicator, h]
  have h2 : Integrable (fun Y => if passes fixed Y then 0 else second fixed i Y)
      (axes 36) := by
    refine ((GateAuditCauchy.second_integrable fixed i).indicator hm).congr
      (.of_forall fun Y => ?_)
    by_cases h : passes fixed Y <;> simp [Set.indicator, h]
  rw [← integral_const_mul]
  refine integral_mono h1 (h2.const_mul _) fun Y => ?_
  by_cases h : passes fixed Y
  · simp [h]
  simpa only [h, ite_false] using GateAuditCauchy.sharp fixed i Y

 
theorem cover_bound (i : Owner) :
    (∫ X, if passes fixed (retain i X) then 0 else parent fixed X ^ 2 ∂axes 37) ≤
      ∑ y ∈ range 1422, ∑ x : SmallTail.Codes 37,
        (if SmallTail.size x = y then
          (SmallGram.trialAt SmallGram.phi SmallGram.theta (SmallGram.vector x))^2 else 0) *
          (SmallTail.fieldLaw 37).real (SmallTail.failedAny (SmallGram.vector x) i) := by
  let c : SmallTail.Codes 37 → ℕ → ℝ := fun x y =>
    if SmallTail.size x = y then
      (SmallGram.trialAt SmallGram.phi SmallGram.theta (SmallGram.vector x))^2 else 0
  have h1 : (∫ X, if passes fixed (retain i X) then 0 else parent fixed X ^ 2 ∂axes 37) =
      ∫ X, (failSet i).indicator (fun X => parent fixed X ^ 2) X ∂axes 37 := by
    refine integral_congr_ae (.of_forall fun X => ?_)
    by_cases hX : passes fixed (retain i X) <;> simp [failSet, Set.indicator, hX]
  have hi1 : Integrable ((failSet i).indicator (fun X => parent fixed X ^ 2)) (axes 37) :=
    parent_sq_integrable.indicator (failSet_meas i)
  have hi2 : Integrable ((failSet i).indicator SmallGram.cover) (axes 37) :=
    cover_integrable.indicator (failSet_meas i)
  have hp : ((failSet i).indicator (fun X => parent fixed X ^ 2)) ≤ᵐ[axes 37]
      ((failSet i).indicator SmallGram.cover) := by
    filter_upwards [GateAuditRead.supported 37] with X hX
    by_cases hA : X ∈ failSet i
    · simp only [Set.indicator_of_mem hA]
      exact SmallGram.parent_le_cover X hX
    · simp [Set.indicator_of_notMem hA]
  have hpw (X : Owner → Config) : (failSet i).indicator SmallGram.cover X =
      ∑ y ∈ range 1422, ∑ x : SmallTail.Codes 37,
        (failSet i).indicator (SmallGram.piece x y) X := by
    by_cases hA : X ∈ failSet i
    · simp only [Set.indicator_of_mem hA, SmallGram.cover]
    · simp [Set.indicator_of_notMem hA]
  have hin (y : ℕ) : Integrable
      (fun X => ∑ x : SmallTail.Codes 37,
        (failSet i).indicator (SmallGram.piece x y) X) (axes 37) :=
    integrable_finsetSum _ fun x _ => (piece_integrable x y).indicator (failSet_meas i)
  have h3 : (∫ X, (failSet i).indicator SmallGram.cover X ∂axes 37) =
      ∑ y ∈ range 1422, ∑ x : SmallTail.Codes 37,
        ∫ X, (failSet i).indicator (SmallGram.piece x y) X ∂axes 37 := by
    calc (∫ X, (failSet i).indicator SmallGram.cover X ∂axes 37)
        = ∫ X, ∑ y ∈ range 1422, ∑ x : SmallTail.Codes 37,
            (failSet i).indicator (SmallGram.piece x y) X ∂axes 37 :=
              integral_congr_ae (.of_forall fun X => hpw X)
      _ = ∑ y ∈ range 1422, ∫ X, ∑ x : SmallTail.Codes 37,
            (failSet i).indicator (SmallGram.piece x y) X ∂axes 37 :=
            integral_finsetSum (range 1422) fun y _ => hin y
      _ = ∑ y ∈ range 1422, ∑ x : SmallTail.Codes 37,
            ∫ X, (failSet i).indicator (SmallGram.piece x y) X ∂axes 37 := by
            refine sum_congr rfl fun y _ => ?_
            exact integral_finsetSum _ fun x _ =>
              (piece_integrable x y).indicator (failSet_meas i)
  have h4 (x : SmallTail.Codes 37) (y : ℕ) :
      (∫ X, (failSet i).indicator (SmallGram.piece x y) X ∂axes 37) =
        c x y * (SmallTail.fieldLaw 37).real (SmallTail.failedAny (SmallGram.vector x) i) := by
    have hq (X : Owner → Config) :
        (failSet i).indicator (SmallGram.piece x y) X =
          c x y * ((failSet i) ∩ SmallTail.sector (SmallGram.vector x)).indicator
            (fun _ => (1 : ℝ)) X := by
      by_cases hA : X ∈ failSet i
      · rw [Set.indicator_of_mem hA]
        unfold SmallGram.piece
        by_cases hB : X ∈ SmallTail.sector (SmallGram.vector x)
        · rw [Set.indicator_of_mem hB]
          have hAB : X ∈ failSet i ∩ SmallTail.sector (SmallGram.vector x) := ⟨hA, hB⟩
          rw [Set.indicator_of_mem hAB]
          dsimp only [c]
          split_ifs <;> ring
        · rw [Set.indicator_of_notMem hB]
          have hAB : X ∉ failSet i ∩ SmallTail.sector (SmallGram.vector x) :=
            fun hq => hB hq.2
          rw [Set.indicator_of_notMem hAB]
          dsimp only [c]
          split_ifs <;> ring
      · rw [Set.indicator_of_notMem hA]
        have hAB : X ∉ failSet i ∩ SmallTail.sector (SmallGram.vector x) :=
          fun hq => hA hq.1
        rw [Set.indicator_of_notMem hAB]
        dsimp only [c]
        split_ifs <;> ring
    rw [integral_congr_ae (.of_forall fun X => hq X), integral_const_mul,
      integral_indicator_const (1 : ℝ)
        ((failSet_meas i).inter (SmallTail.sector_meas (SmallGram.vector x))),
      smul_eq_mul, mul_one, measureReal_congr (failSet_ae i x)]
    rfl
  calc (∫ X, if passes fixed (retain i X) then 0 else parent fixed X ^ 2 ∂axes 37)
      = ∫ X, (failSet i).indicator (fun X => parent fixed X ^ 2) X ∂axes 37 := h1
    _ ≤ ∫ X, (failSet i).indicator SmallGram.cover X ∂axes 37 :=
          integral_mono_ae hi1 hi2 hp
    _ = ∑ y ∈ range 1422, ∑ x : SmallTail.Codes 37,
          ∫ X, (failSet i).indicator (SmallGram.piece x y) X ∂axes 37 := h3
    _ = ∑ y ∈ range 1422, ∑ x : SmallTail.Codes 37,
          c x y * (SmallTail.fieldLaw 37).real
            (SmallTail.failedAny (SmallGram.vector x) i) := by
          refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => h4 x y

 

theorem cellSum_eq :
    (∑ y ∈ range 1422, ∑ x : SmallTail.Codes 37,
      (if SmallTail.size x = y then
        (SmallGram.trialAt SmallGram.phi SmallGram.theta (SmallGram.vector x))^2 else 0) *
        SmallTail.measured (SmallGram.vector x)) =
    ∑ x : SmallTail.Codes 37,
      if SmallTail.size x ≤ 1421 then
        (SmallGram.trialAt SmallGram.phi SmallGram.theta (SmallGram.vector x))^2 *
          SmallTail.measured (SmallGram.vector x) else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have hk : (∑ y ∈ range 1422,
      (if SmallTail.size x = y then
        (SmallGram.trialAt SmallGram.phi SmallGram.theta (SmallGram.vector x))^2 else 0) *
        SmallTail.measured (SmallGram.vector x)) =
      ∑ y ∈ range 1422,
        if SmallTail.size x = y then
          (SmallGram.trialAt SmallGram.phi SmallGram.theta (SmallGram.vector x))^2 *
            SmallTail.measured (SmallGram.vector x) else 0 := by
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  rw [hk, Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem Jfail_bound :
    Jfail fixed ≤ 0.2844 * ∑ x : SmallTail.Codes 37,
      if SmallTail.size x ≤ 1421 then
        (SmallGram.trialAt SmallGram.phi SmallGram.theta (SmallGram.vector x))^2 *
          SmallTail.measured (SmallGram.vector x) else 0 := by
  have hsum : (∑ i : Owner, ∑ y ∈ range 1422, ∑ x : SmallTail.Codes 37,
      (if SmallTail.size x = y then
        (SmallGram.trialAt SmallGram.phi SmallGram.theta (SmallGram.vector x))^2 else 0) *
        (SmallTail.fieldLaw 37).real (SmallTail.failedAny (SmallGram.vector x) i)) =
      ∑ y ∈ range 1422, ∑ x : SmallTail.Codes 37,
        (if SmallTail.size x = y then
          (SmallGram.trialAt SmallGram.phi SmallGram.theta (SmallGram.vector x))^2 else 0) *
          SmallTail.measured (SmallGram.vector x) := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum]
    rfl
  calc Jfail fixed
      = ∑ i : Owner, ∫ Y, if passes fixed Y then 0 else erased fixed i Y ^ 2 ∂axes 36 := rfl
    _ ≤ ∑ i : Owner, 0.2844 *
          ∫ Y, if passes fixed Y then 0 else second fixed i Y ∂axes 36 :=
          sum_le_sum fun i _ => fail_sharp i
    _ = 0.2844 * ∑ i : Owner,
          ∫ Y, if passes fixed Y then 0 else second fixed i Y ∂axes 36 := by
          rw [← Finset.mul_sum]
    _ = 0.2844 * ∑ i : Owner,
          ∫ X, if passes fixed (retain i X) then 0 else parent fixed X ^ 2 ∂axes 37 := by
          simp_rw [fail_integral]
    _ ≤ 0.2844 * ∑ i : Owner, ∑ y ∈ range 1422, ∑ x : SmallTail.Codes 37,
          (if SmallTail.size x = y then
            (SmallGram.trialAt SmallGram.phi SmallGram.theta (SmallGram.vector x))^2 else 0) *
            (SmallTail.fieldLaw 37).real (SmallTail.failedAny (SmallGram.vector x) i) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => cover_bound i) (by norm_num)
    _ = 0.2844 * ∑ y ∈ range 1422, ∑ x : SmallTail.Codes 37,
          (if SmallTail.size x = y then
            (SmallGram.trialAt SmallGram.phi SmallGram.theta (SmallGram.vector x))^2 else 0) *
            SmallTail.measured (SmallGram.vector x) := by rw [hsum]
    _ = 0.2844 * ∑ x : SmallTail.Codes 37,
          if SmallTail.size x ≤ 1421 then
            (SmallGram.trialAt SmallGram.phi SmallGram.theta (SmallGram.vector x))^2 *
              SmallTail.measured (SmallGram.vector x) else 0 := by rw [cellSum_eq]

theorem divisor_eq : SmallGram.divisor = 37 * SmallTail.step^37 := rfl

 
theorem fail_le_grid :
    RoughChoice.fail ≤ (0.2844 / 37) * ∑ x : SmallTail.Codes 37,
      if SmallTail.size x ≤ 1421 then
        (SmallGram.trialAt SmallGram.phi SmallGram.theta (SmallGram.vector x))^2 *
          (SmallTail.measured (SmallGram.vector x) / SmallTail.step^37) else 0 := by
  unfold RoughChoice.fail
  rw [divisor_eq]
  have h1 : (∑ x : SmallTail.Codes 37,
      if SmallTail.size x ≤ 1421 then
        (SmallGram.trialAt SmallGram.phi SmallGram.theta (SmallGram.vector x))^2 *
          SmallTail.measured (SmallGram.vector x) else 0) / SmallTail.step^37 =
      ∑ x : SmallTail.Codes 37,
        if SmallTail.size x ≤ 1421 then
          (SmallGram.trialAt SmallGram.phi SmallGram.theta (SmallGram.vector x))^2 *
            (SmallTail.measured (SmallGram.vector x) / SmallTail.step^37) else 0 := by
    rw [Finset.sum_div]
    refine sum_congr rfl fun x _ => ?_
    split_ifs
    · rw [mul_div_assoc]
    · simp
  have hd : 0 ≤ 37 * SmallTail.step^37 :=
    mul_nonneg (by norm_num) (pow_nonneg SmallTail.step_pos.le 37)
  calc Jfail fixed / (37 * SmallTail.step^37)
      ≤ 0.2844 * (∑ x : SmallTail.Codes 37,
          if SmallTail.size x ≤ 1421 then
            (SmallGram.trialAt SmallGram.phi SmallGram.theta (SmallGram.vector x))^2 *
              SmallTail.measured (SmallGram.vector x) else 0) / (37 * SmallTail.step^37) :=
          div_le_div_of_nonneg_right Jfail_bound hd
    _ = (0.2844 / 37) * ((∑ x : SmallTail.Codes 37,
          if SmallTail.size x ≤ 1421 then
            (SmallGram.trialAt SmallGram.phi SmallGram.theta (SmallGram.vector x))^2 *
              SmallTail.measured (SmallGram.vector x) else 0) / SmallTail.step^37) := by ring
    _ = (0.2844 / 37) * ∑ x : SmallTail.Codes 37,
          if SmallTail.size x ≤ 1421 then
            (SmallGram.trialAt SmallGram.phi SmallGram.theta (SmallGram.vector x))^2 *
              (SmallTail.measured (SmallGram.vector x) / SmallTail.step^37) else 0 := by
          rw [h1]

 

theorem gates_le (x : SmallTail.Codes 37) :
    SmallTail.measured (SmallGram.vector x) / SmallTail.step^37 ≤
      500 * Real.exp 25.2 * SmallTail.grouped (SmallGram.vector x) := by
  have hh := SmallTail.normalized_gates (SmallGram.vector x)
  have he : Real.exp 25.2 / (1 / 500) = 500 * Real.exp 25.2 := by ring
  rwa [he] at hh

theorem grouped_nonneg (v : SmallTail.CellVector) : 0 ≤ SmallTail.grouped v := by
  rw [← SmallTail.batch_groups v]
  exact sum_nonneg fun l _ => SmallTail.batch_nonneg (SmallTail.block_pos l) v

theorem sum_three {α : Type*} (s : Finset α) (f g k : α → ℝ) :
    (1/37) * (∑ x ∈ s, f x) + (1/37) * (∑ x ∈ s, g x) + 43 * ((1/37) * ∑ x ∈ s, k x) =
      (1/37) * ∑ x ∈ s, (f x + g x + 43 * k x) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun x _ => by ring

theorem D_grouped : D b0 + D b1 + 43 * D b2 =
    (1/37) * ∑ x : SmallTail.Codes 37,
      if SmallTail.size x ≤ 1421 then
        (SmallGram.trialAt SmallGram.phi SmallGram.theta (SmallGram.vector x))^2 *
          SmallTail.grouped (SmallGram.vector x) else 0 := by
  unfold D cellSum cellCost b0 b1 b2 SmallTail.grouped
  rw [sum_three]
  apply congrArg ((1/37) * ·)
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

theorem D_grouped_nonneg : 0 ≤ D b0 + D b1 + 43 * D b2 := by
  rw [D_grouped]
  refine mul_nonneg (by norm_num) ?_
  refine sum_nonneg fun x _ => ?_
  split_ifs
  · exact mul_nonneg (sq_nonneg _) (grouped_nonneg (SmallGram.vector x))
  · exact le_rfl

 
theorem fail_bound_sharp :
    RoughChoice.fail ≤ 500 * 0.2844 * Real.exp 25.2 * (D b0 + D b1 + 43 * D b2) := by
  have hk : (∑ x : SmallTail.Codes 37,
      if SmallTail.size x ≤ 1421 then
        (SmallGram.trialAt SmallGram.phi SmallGram.theta (SmallGram.vector x))^2 *
          (500 * Real.exp 25.2 * SmallTail.grouped (SmallGram.vector x)) else 0) =
      500 * Real.exp 25.2 * (∑ x : SmallTail.Codes 37,
        if SmallTail.size x ≤ 1421 then
          (SmallGram.trialAt SmallGram.phi SmallGram.theta (SmallGram.vector x))^2 *
            SmallTail.grouped (SmallGram.vector x) else 0) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  calc RoughChoice.fail
      ≤ (0.2844 / 37) * ∑ x : SmallTail.Codes 37,
          if SmallTail.size x ≤ 1421 then
            (SmallGram.trialAt SmallGram.phi SmallGram.theta (SmallGram.vector x))^2 *
              (SmallTail.measured (SmallGram.vector x) / SmallTail.step^37) else 0 :=
          fail_le_grid
    _ ≤ (0.2844 / 37) * ∑ x : SmallTail.Codes 37,
          if SmallTail.size x ≤ 1421 then
            (SmallGram.trialAt SmallGram.phi SmallGram.theta (SmallGram.vector x))^2 *
              (500 * Real.exp 25.2 * SmallTail.grouped (SmallGram.vector x)) else 0 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine sum_le_sum fun x _ => ?_
          split_ifs
          · exact mul_le_mul_of_nonneg_left (gates_le x) (sq_nonneg _)
          · exact le_rfl
    _ = 500 * Real.exp 25.2 * 0.2844 * ((1/37) * ∑ x : SmallTail.Codes 37,
          if SmallTail.size x ≤ 1421 then
            (SmallGram.trialAt SmallGram.phi SmallGram.theta (SmallGram.vector x))^2 *
              SmallTail.grouped (SmallGram.vector x) else 0) := by
          rw [hk]; ring
    _ = 500 * 0.2844 * Real.exp 25.2 * (D b0 + D b1 + 43 * D b2) := by
          rw [← D_grouped]; ring

 
theorem fail_bound :
    RoughChoice.fail ≤ 500 * S * Real.exp 25.2 * (D b0 + D b1 + 43 * D b2) := by
  refine fail_bound_sharp.trans ?_
  calc 500 * 0.2844 * Real.exp 25.2 * (D b0 + D b1 + 43 * D b2)
      = 0.2844 * (500 * Real.exp 25.2 * (D b0 + D b1 + 43 * D b2)) := by ring
    _ ≤ S * (500 * Real.exp 25.2 * (D b0 + D b1 + 43 * D b2)) :=
          mul_le_mul_of_nonneg_right (by norm_num [S, h])
            (mul_nonneg (by positivity) D_grouped_nonneg)
    _ = 500 * S * Real.exp 25.2 * (D b0 + D b1 + 43 * D b2) := by ring

theorem S_eq : S = 0.2916 := by norm_num [S, h]

 
theorem Jfail_physical : GateAuditCRT.physicalFailure fixed = Jfail fixed :=
  GateAuditFailures.physicalFailure_eq fixed

 
theorem physicalFailure_bound :
    GateAuditCRT.physicalFailure fixed / SmallGram.divisor ≤
      500 * S * Real.exp 25.2 * (D b0 + D b1 + 43 * D b2) := by
  rw [Jfail_physical]
  exact fail_bound

#print axioms low_index
#print axioms retained_prefix
#print axioms retain_extension
#print axioms retained_read
#print axioms passes_iff
#print axioms fail_event
#print axioms failSet_meas
#print axioms failSet_ae
#print axioms parent_sq_integrable
#print axioms piece_integrable
#print axioms cover_integrable
#print axioms fail_integral
#print axioms fail_sharp
#print axioms cover_bound
#print axioms cellSum_eq
#print axioms Jfail_bound
#print axioms fail_le_grid
#print axioms gates_le
#print axioms D_grouped
#print axioms fail_bound_sharp
#print axioms fail_bound
#print axioms Jfail_physical
#print axioms physicalFailure_bound
end
end PrimeGap37.ExtB

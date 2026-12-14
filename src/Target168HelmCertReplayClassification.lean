import Target168HelmCertReplayActivation

section


/-! target168_helmcert_audit.md §17.1. Detect a failure below a fixed
endpoint from the same 37 measures. Repeated marks are allowed. -/
open MeasureTheory Finset Filter
open scoped Topology ENNReal Classical
namespace PrimeGap37.Helmert.Receipt
noncomputable section
open Sample (Field World Index draw high marks)
open PrimeGap37.Helmert.Partition (values_meas mass_cont ok_meas)
open PrimeGap174.OuterFibre (tail)
open BandTest (seed seed_pos ok above left step)
variable {Ω : World} {S : Finset Index} {U : Field} {i : Fin 98} {p c y : ℝ} {v : List ℝ}

theorem measure_sum_meas : Measurable Sample.total := by
  unfold Sample.total
  exact Finset.measurable_fun_sum _ fun j _ =>
    measurable_subtype_coe.comp (measurable_pi_apply j)

theorem higher_meas (y : ℝ) : Measurable (fun U => high U y) :=
  measurable_const.mul ((Measure.measurable_coe measurableSet_Ioi).comp
    measure_sum_meas).ennreal_toReal

def detected (U : Field) (i : Fin 98) (c : ℝ) : Prop :=
  ∃ n : ℕ, ∃ j : Fin (n+1), seed ≤ left j ∧ high U c < high U (left j) ∧
    ¬ ok (total U) (left j) (high U (left j)) (.inl i)

theorem detected_meas (i : Fin 98) (c : ℝ) : Measurable (fun U => detected U i c) := by
  unfold detected
  refine Measurable.exists fun n => Measurable.exists fun j => ?_
  exact measurable_const.and ((measurableSet_setOfPred.mp
    (measurableSet_lt (higher_meas c) (higher_meas (left j)))).and
    (ok_meas (mass_cont.measurable.comp values_meas) (higher_meas (left j))
      (left j) (.inl i)).not)

theorem smaller_tail (hp : 0 < p) (hc : p ≤ c) (v : List ℝ) :
    above c v ≤ tail p v := by
  induction v with
  | nil => simp [above,tail]
  | cons a v ih =>
    by_cases he : c < a
    · simpa [above,tail,he,hc.trans he.le] using add_le_add_right ih a
    by_cases ha : p ≤ a
    · simpa [above,tail,he,ha] using (show above c v ≤ a + tail p v by linarith)
    simpa [above,tail,he,ha] using ih

theorem strict_tail (hp : 0 < p) (hc : p ≤ c) (hm : p ∈ v) :
    above c v < tail p v := by
  induction v with
  | nil => simp at hm
  | cons a v ih =>
    rcases List.mem_cons.mp hm with h|h
    · subst a
      simpa [above,tail,hc.not_gt] using (show above c v < p + tail p v by
        linarith [smaller_tail hp hc v])
    specialize ih h
    by_cases he : c < a
    · simpa [above,tail,he,hc.trans he.le] using add_lt_add_right ih a
    by_cases ha : p ≤ a
    · simpa [above,tail,he,ha] using (show above c v < a + tail p v by linarith)
    simpa [above,tail,he,ha] using ih

theorem from_higher (hy : 0 < y) (hc : 0 < c) (ha : above c v < above y v) :
    ∃ p ∈ v, p ≤ c ∧ y < p ∧ above y v = tail p v := by
  have hn : 0 ≤ above c v := List.sum_nonneg fun a h =>
    (hc.trans (of_decide_eq_true (List.mem_filter.mp h).2)).le
  obtain ⟨p,hp,he⟩ : ∃ p ∈ v, y < p := by
    by_contra! hb
    have hz : v.filter (fun a => decide (y < a)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a h
      simp [(hb a h).not_gt]
    have : above y v = 0 := by simp [above,hz]
    linarith
  obtain ⟨q,hq,hl,hr⟩ := BandTest.least_tail hy (BandTest.lower hy he hp)
  exact ⟨q,hq,le_of_not_gt (fun h => ha.not_ge (hr.le.trans
    (BandTest.tail_bound hc h v))),hl,hr⟩

theorem detection (hs : Sample.valid Ω S) (hc : seed ≤ c) :
    detected (draw Ω) i c ↔ ∃ p ∈ marks Ω S, p ≤ c ∧ failed (draw Ω) (marks Ω S) i p := by
  constructor
  · rintro ⟨n,j,hj,hf,he⟩
    rw [Sample.high_eq hs hc,Sample.high_eq hs hj] at hf
    rw [Sample.high_eq hs hj] at he
    obtain ⟨p,hp,hl,hu,ht⟩ := from_higher (seed_pos.trans_le hj) (seed_pos.trans_le hc) hf
    exact ⟨p,hp,hl,fun h => he (BandTest.down h hu.le ht.le)⟩
  rintro ⟨p,hp,hl,he⟩
  have h₀ := seed_pos.trans (Sample.mark_bounds hs hp).1
  have h₂ : 2*seed < p := lt_of_not_ge fun hz => he (BandTest.seed_ok _ hz)
  have ht : Tendsto (fun n : ℕ => p - step n) atTop (𝓝 p) := by
    simpa only [sub_zero] using BandTest.step_zero.const_sub p
  obtain ⟨n,hn,hf⟩ := ((BandTest.step_zero.eventually_le_const seed_pos).and
    (ht.eventually (BandTest.failed_near he))).exists
  obtain ⟨j,hj,hk⟩ := BandTest.grid_hit n h₀ (Sample.mark_bounds hs hp).2
  have ha : seed ≤ left j := by linarith
  refine ⟨n,j,ha,?_⟩
  rw [Sample.high_eq hs hc,Sample.high_eq hs ha]
  have hb := BandTest.tail_bound (seed_pos.trans_le ha) hj (marks Ω S)
  exact ⟨(strict_tail h₀ hl hp).trans_le hb,fun h => hf (BandTest.down h
    (by linarith) hb)⟩

#print axioms measure_sum_meas
#print axioms higher_meas
#print axioms detected_meas
#print axioms smaller_tail
#print axioms strict_tail
#print axioms from_higher
#print axioms detection
end
end PrimeGap37.Helmert.Receipt

end

section


/-! target168_helmcert_audit.md §17.2. Count high occurrences,
including multiplicities, from the total input measure. -/
open MeasureTheory Finset
open scoped ENNReal Classical
namespace PrimeGap37.Helmert.Receipt
noncomputable section
open Sample (Field World Index draw mark marks)
open Bridge (rho H)
open Mass (rho_positive)
open BandTest (seed seed_pos)
variable {Ω : World} {S : Finset Index} {q : ℝ}

def large (Ω : World) (S : Finset Index) : Finset Index :=
  S.filter fun j => pivot < mark Ω j
def pay : ℝ → ℝ≥0∞ :=
  (Set.Ioi (pivot/rho)).indicator (fun u => (ENNReal.ofReal u)⁻¹)
def count (U : Field) : ℝ≥0∞ :=
  ∫⁻ u in Set.Ioi (seed/rho), pay u ∂Sample.total U

theorem count_meas : Measurable count := by
  have hf : Measurable pay := by
    unfold pay
    exact Measurable.indicator (by fun_prop) measurableSet_Ioi
  have hm : Measurable (fun U => (Sample.total U).restrict (Set.Ioi (seed/rho))) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp_rw [Measure.restrict_apply hs]
    exact (Measure.measurable_coe (hs.inter measurableSet_Ioi)).comp measure_sum_meas
  exact (Measure.measurable_lintegral hf).comp hm

theorem count_eq (hs : Sample.valid Ω S) :
    count (draw Ω) = ((large Ω S).card : ℝ≥0∞) := by
  rw [count,hs.2,lintegral_finsetSum_measure,large,←Finset.sum_boole]
  refine sum_congr rfl fun j hj => ?_
  have hm : (Ω j.1).2 j.2 ∈ Set.Ioi (pivot/rho) ↔ pivot < mark Ω j := by
    rw [Set.mem_Ioi,div_lt_iff₀ rho_positive,Sample.mark,mul_comm rho]
  have hp := seed_pos.trans (hs.1 j hj).2.1
  have hq : 0 < (Ω j.1).2 j.2 := pos_of_mul_pos_right hp rho_positive.le
  rw [lintegral_smul_measure,lintegral_dirac,smul_eq_mul,pay]
  by_cases he : pivot < mark Ω j
  · rw [Set.indicator_of_mem (hm.mpr he),ite_eq_left he]
    exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
  rw [Set.indicator_of_notMem (mt hm.mp he),ite_eq_right he,mul_zero]

theorem tail_subset (hs : pivot < q) (Ω : World) (S : Finset Index) :
    tails Ω S q ⊆ large Ω S := by
  intro j hj
  obtain ⟨hm,hq⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hm,hs.trans_le hq⟩

theorem count_min (hs : Sample.valid Ω S) (hp : pivot < q) :
    ((tails Ω S q).card : ℝ≥0∞) ≤ count (draw Ω) := by
  rw [count_eq hs]
  exact_mod_cast card_le_card (tail_subset hp Ω S)

theorem exact_two (hs : Sample.valid Ω S) (hp : pivot < q)
    (ht : 2 ≤ (tails Ω S q).card) (hc : ¬ 3 ≤ count (draw Ω)) :
    (tails Ω S q).card = 2 ∧ (large Ω S).card = 2 ∧ tails Ω S q = large Ω S := by
  rw [count_eq hs] at hc
  have h₁ : (large Ω S).card < 3 := by exact_mod_cast lt_of_not_ge hc
  have h₂ := card_le_card (tail_subset hp Ω S)
  exact ⟨by omega,by omega,eq_of_subset_of_card_le (tail_subset hp Ω S) (by omega)⟩

theorem rank_small (hq : q ∈ marks Ω S) (ht : (tails Ω S q).card = 2)
    (hu : ∀ p ∈ marks Ω S, p ≤ 2952*H)
    (hr : 16384*H < 2*PrimeGap174.OuterFibre.tail q (marks Ω S) + 3*q) : 2096*H < q := by
  obtain ⟨j,hj,h⟩ := Sample.mark_mem.mp hq
  have hm : j ∈ tails Ω S q := mem_filter.mpr ⟨hj,h.ge⟩
  have he := sum_le_card_nsmul ((tails Ω S q).erase j) (mark Ω) (2952*H)
    (fun k hk => hu _ (Sample.mark_mem.mpr ⟨k,(mem_filter.mp (mem_erase.mp hk).2).1,rfl⟩))
  rw [card_erase_of_mem hm,ht,show (2:ℕ)-1=1 by rfl,one_smul] at he
  rw [tail_formula,←sum_erase_add _ _ hm,h] at hr
  linarith only [he,hr]

#print axioms count_meas
#print axioms count_eq
#print axioms tail_subset
#print axioms count_min
#print axioms exact_two
#print axioms rank_small
end
end PrimeGap37.Helmert.Receipt

end

section


/-! target168_helmcert_audit.md §17.2. First actual failing row,
then first qualifying witness interval, then the three high cases. -/
open MeasureTheory Finset
open scoped ENNReal Classical
namespace PrimeGap37.Helmert.Receipt
noncomputable section
open Sample (Field World Index draw marks)
open PrimeGap37.Helmert.Partition (exactMask exactMask_eq exactMask_meas supported)
open Bridge (H)
variable {n : ℕ} {Ω : World} {S : Finset Index} {U : Field}

def first (m : Fin (n+1) → Prop) : Fin (n+1) :=
  if h : (univ.filter m).Nonempty then (univ.filter m).min' h else 0

theorem first_spec {m : Fin (n+1) → Prop} (he : ∃ i, m i) :
    m (first m) ∧ ∀ i, m i → first m ≤ i := by
  obtain ⟨i,hi⟩ := he
  have h : (univ.filter m).Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  rw [first,dite_eq_left h]
  exact ⟨(mem_filter.mp (min'_mem _ _)).2,fun j hj => min'_le _ _ (mem_filter.mpr
    ⟨mem_univ _,hj⟩)⟩

def row (U : Field) : Fin 98 := first (n:=97) fun i => ¬ exactMask U (.inl i)

theorem row_meas : Measurable row :=
  (measurable_of_countable (fun m : BandTest.Mask => first (n:=97)
    (fun i => ¬ m (.inl i)))).comp exactMask_meas

theorem first_failed (hb : U ∈ blocked) :
    ¬ exactMask U (.inl (row U)) ∧ ∀ i < row U, exactMask U (.inl i) := by
  have hm : ∃ i : Fin 98, ¬ exactMask U (.inl i) := not_forall.mp hb.2
  obtain ⟨he,hl⟩ := first_spec (n:=97) hm
  exact ⟨he,fun i hi => Classical.byContradiction fun hn => hi.not_ge (hl i hn)⟩

theorem row_failed (hs : Sample.valid Ω S) (hu : supported (draw Ω)) (hb : draw Ω ∈ blocked) :
    ∃ q ∈ marks Ω S, failed (draw Ω) (marks Ω S) (row (draw Ω)) q := by
  have h := (first_failed hb).1
  rw [exactMask_eq hs hu] at h
  simpa only [BandTest.passes,not_forall,exists_prop,failed,total] using h

def upper (k : Fin 10) : ℝ :=
  (![32000,40000,48000,56000,64000,68000,72000,76000,80000,82790] k : ℝ)*fine
def lower (k : Fin 10) : ℝ :=
  (![2,32000,40000,48000,56000,64000,68000,72000,76000,80000] k : ℝ)*fine
def candidate (U : Field) (k : Fin 10) := detected U (row U) (upper k)
def lowId (k : Fin 10) : Fin 13 := ⟨k.val,by omega⟩

theorem upper_valid (k : Fin 10) : BandTest.seed ≤ upper k ∧ upper k ≤ pivot := by
  fin_cases k <;> norm_num [BandTest.seed,upper,pivot,fine,H]

theorem lower_boundary (k : Fin 10) : lower k = 2*fine ∨ ∃ j < k, lower k = upper j := by
  fin_cases k
  · exact Or.inl rfl
  all_goals
    right
    first
      | exact ⟨0,by decide,rfl⟩
      | exact ⟨1,by decide,rfl⟩
      | exact ⟨2,by decide,rfl⟩
      | exact ⟨3,by decide,rfl⟩
      | exact ⟨4,by decide,rfl⟩
      | exact ⟨5,by decide,rfl⟩
      | exact ⟨6,by decide,rfl⟩
      | exact ⟨7,by decide,rfl⟩
      | exact ⟨8,by decide,rfl⟩

theorem candidate_meas : Measurable candidate := by
  have h : Measurable (fun U : Field => fun i : Fin 98 => fun k : Fin 10 =>
      detected U i (upper k)) :=
    Measurable.of_eval fun i => Measurable.of_eval fun k => detected_meas i (upper k)
  exact (measurable_of_countable (fun z : (Fin 98 → Fin 10 → Prop) × Fin 98 =>
    z.1 z.2)).comp (h.prodMk row_meas)

def select (m : Fin 10 → Prop) (three small : Prop) : Fin 13 :=
  if ∃ k, m k then lowId (first (n:=9) m)
  else if three then 10 else if small then 11 else 12
def classify (U : Field) : Fin 13 :=
  select (candidate U) (3 ≤ count U) (exactMask U (.inr 0))
def group (k : Fin 13) : Set Field := blocked ∩ {U | classify U = k}

theorem classify_meas : Measurable classify := by
  have hm := measurableSet_setOfPred.mp
    (measurableSet_le (measurable_const (a:=(3:ℝ≥0∞))) count_meas)
  have hc := (measurable_pi_apply (.inr (0 : Fin 5))).comp exactMask_meas
  exact (measurable_of_countable (fun z : (Fin 10 → Prop) × Prop × Prop =>
    select z.1 z.2.1 z.2.2)).comp (candidate_meas.prodMk (hm.prodMk hc))

theorem group_meas (k : Fin 13) : MeasurableSet (group k) :=
  blocked_meas.inter (Measurable.setOf (classify_meas.eq_const k))

theorem low_class {k : Fin 10} (he : classify U = lowId k) :
    candidate U k ∧ ∀ j < k, ¬ candidate U j := by
  unfold classify select at he
  have h : ∃ j, candidate U j := by
    by_contra hn
    rw [ite_eq_right hn] at he
    split_ifs at he <;> have h := congrArg Fin.val he <;> simp [lowId] at h <;> omega
  rw [ite_eq_left h] at he
  have hj : first (n:=9) (candidate U) = k := Fin.ext (congrArg (fun x : Fin 13 => x.val) he)
  obtain ⟨ha,hb⟩ := first_spec (n:=9) h
  rw [hj] at ha hb
  exact ⟨ha,fun j hj hn => hj.not_ge (hb j hn)⟩

theorem low_witness (hs : Sample.valid Ω S) {k : Fin 10}
    (he : classify (draw Ω) = lowId k) :
    ∃ p ∈ marks Ω S, lower k < p ∧ p ≤ upper k ∧
      failed (draw Ω) (marks Ω S) (row (draw Ω)) p := by
  obtain ⟨hp,hj⟩ := low_class he
  obtain ⟨p,hm,hu,hf⟩ := (detection hs (upper_valid k).1).mp hp
  refine ⟨p,hm,?_,hu,hf⟩
  rcases lower_boundary k with h|⟨j,hl,h⟩
  · exact h.symm ▸ failed_fine hf
  rw [h]
  exact lt_of_not_ge fun hz => hj j hl ((detection hs (upper_valid j).1).mpr ⟨p,hm,hz,hf⟩)

#print axioms first_spec
#print axioms row_meas
#print axioms first_failed
#print axioms row_failed
#print axioms upper_valid
#print axioms lower_boundary
#print axioms candidate_meas
#print axioms classify_meas
#print axioms group_meas
#print axioms low_class
#print axioms low_witness
end
end PrimeGap37.Helmert.Receipt

end

section


/-! target168_helmcert_audit.md §17.2. The high outcomes refer to
the number of all actual large marks and the genuine cap, not the number
of owners or the number of positions in a particular triggering tail. -/
open MeasureTheory Finset
open scoped ENNReal Classical
namespace PrimeGap37.Helmert.Receipt
noncomputable section
open Sample (Field World Index draw marks)
open PrimeGap37.Helmert.Partition (exactMask supported physicalLaw)
open Bridge (H)
variable {Ω : World} {S : Finset Index} {U : Field}

theorem high_class (he : 10 ≤ classify U) :
    (¬ ∃ j, candidate U j) ∧
    classify U = if 3 ≤ count U then 10 else if exactMask U (.inr 0) then 11 else 12 := by
  have hn : ¬ ∃ j, candidate U j := by
    intro h
    rw [classify,select,ite_eq_left h] at he
    have hδ : (10 : Fin 13) ≤ lowId (first (n:=9) (candidate U)) := he
    change 10 ≤ (first (n:=9) (candidate U)).val at hδ
    exact (first (n:=9) (candidate U)).isLt.not_ge hδ
  exact ⟨hn,by by_cases h : 3 ≤ count U <;> simp [classify,select,hn,h]⟩

theorem high_witness (hs : Sample.valid Ω S) (hu : supported (draw Ω)) (hb : draw Ω ∈ blocked)
    (he : 10 ≤ classify (draw Ω)) :
    ∃ p ∈ marks Ω S, pivot < p ∧ failed (draw Ω) (marks Ω S) (row (draw Ω)) p := by
  obtain ⟨p,hp,hf⟩ := row_failed hs hu hb
  refine ⟨p,hp,lt_of_not_ge fun h => (high_class he).1 ⟨9,?_⟩,hf⟩
  exact (detection hs (upper_valid 9).1).mpr ⟨p,hp,h,hf⟩

theorem triple_class (hs : Sample.valid Ω S) (he : classify (draw Ω) = 10) :
    3 ≤ (large Ω S).card := by
  have h := (high_class (le_of_eq he.symm)).2
  rw [he] at h
  have ht : 3 ≤ count (draw Ω) := by
    by_contra hn
    rw [ite_eq_right hn] at h
    split at h <;> contradiction
  rw [count_eq hs] at ht
  exact_mod_cast ht

theorem rank_class (hs : Sample.valid Ω S) (hu : supported (draw Ω)) (hb : draw Ω ∈ blocked)
    (he : 11 ≤ classify (draw Ω)) :
    ∃ p ∈ marks Ω S, pivot < p ∧ failed (draw Ω) (marks Ω S) (row (draw Ω)) p ∧
      (tails Ω S p).card = 2 ∧ (large Ω S).card = 2 ∧ tails Ω S p = large Ω S ∧
      (classify (draw Ω) = 11 ↔ ∀ v ∈ marks Ω S, v ≤ 2952*H) ∧
      (classify (draw Ω) = 11 → 2096*H < p) := by
  have h₀ := le_trans (by decide : (10 : Fin 13) ≤ 11) he
  obtain ⟨p,hp,hl,hf⟩ := high_witness hs hu hb h₀
  have h := (high_class h₀).2
  have hc : ¬ 3 ≤ count (draw Ω) := by
    intro ht
    rw [ite_eq_left ht] at h
    exact (by decide : ¬ (11 : Fin 13) ≤ 10) (he.trans_eq h)
  obtain ⟨_,hr,ht,_⟩ := failed_geometry hs hu hb.1 hp hf
  obtain ⟨hm,hk,ha⟩ := exact_two hs hl ht hc
  have ha' : classify (draw Ω) = 11 ↔ ∀ v ∈ marks Ω S, v ≤ 2952*H := by
    have hm : exactMask (draw Ω) (.inr 0) ↔ ∀ v ∈ marks Ω S, v ≤ 2952*H :=
      cap_mask_eq hs hu 0
    rw [h,ite_eq_right hc,←hm]
    by_cases hδ : exactMask (draw Ω) (.inr 0) <;> simp [hδ]
  exact ⟨p,hp,hl,hf,hm,hk,ha,ha',fun hδ => rank_small hp hm (ha'.mp hδ) hr⟩

theorem low_no_last (hf : Sample.finite Ω) (hs : Sample.valid Ω S)
    (hu : supported (draw Ω)) {x : Box.Grid} (he : draw Ω ∈ event (Extra.embed x)) :
    draw Ω ∉ group 12 := by
  rintro ⟨hb,hk⟩
  change classify (draw Ω) = 12 at hk
  obtain ⟨_,_,_,_,_,_,_,hr,_⟩ := rank_class hs hu hb (by rw [hk]; decide)
  have hz := hr.mpr fun _ hp => (low_cap hf hs he hp).le
  rw [hk] at hz
  contradiction

theorem low_last_null (x : Box.Grid) :
    physicalLaw (event (Extra.embed x) ∩ group 12) = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  refine physical_ae ?_ ?_
  · exact ((event_meas _).inter (group_meas 12)).compl
  filter_upwards [Sample.sample_law.2.2,Sample.finite_ae,Partition.draw_ae Partition.supported_ae]
    with Ω hf hs hu
  obtain ⟨S,hs⟩ := hs
  exact fun h => low_no_last hf hs hu h.1 h.2

#print axioms high_class
#print axioms high_witness
#print axioms triple_class
#print axioms rank_class
#print axioms low_no_last
#print axioms low_last_null
end
end PrimeGap37.Helmert.Receipt

end

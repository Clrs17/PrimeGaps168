import Target168GateAuditFubini
import Target168GateAuditCRT

/-! target168_rough_tail.md §3 and target168_gateaudit_ordinary.md §9.
Sum the exact retained rejection over 29141 upper-endpoint layers. -/
open MeasureTheory PrimeGap186 Filter Finset
open scoped Classical Topology
namespace PrimeGap37.GateAuditFailures
open PrimeGap37.Helmert
open Box (Owner)
open Insertion (Config)
open SmallTail (law)
open GateAuditBand (Grid c read mass values)
open GateAuditLaw (Spec mother shape)
open GateAuditRead (draw axes)
open GateAuditLimit (physicalJ)
open GateAuditFubini (Env parent erased extension passes mask mass36)
open GateAuditCRT (layers physicalFailure)
noncomputable section
variable {m : ℕ}

theorem parent_meas (s : Spec m) : Measurable (parent s) := by
  unfold parent
  have h := (GateAuditLaw.mother_meas s (id : Owner → Owner)).comp (GateAuditRead.draw_meas s.grid (n:=37))
  rw [Function.comp_def] at h
  exact h

theorem parent_bound (s : Spec m) : Bornology.IsBounded (Set.range (parent s)) := by
  apply (GateAuditLaw.finite_spectrum s.t).isBounded.subset
  rintro _ ⟨Y,rfl⟩
  exact GateAuditLaw.mother_mem s id _

theorem erased_meas (s : Spec m) (i : Owner) : Measurable (erased s i) := by
  have hf := (parent_meas s).comp (GateAuditFubini.inserted i).measurable
  have hh := (hf.stronglyMeasurable.integral_prod_right' (ν:=law c)).measurable
  unfold erased
  simp only [Function.comp_def] at hh
  exact hh

theorem energy (s : Spec m) (i : Owner) :
    Integrable (fun Y => erased s i Y ^ 2) (axes 36) := by
  have h36 : IsFiniteMeasure (axes 36) := by unfold axes; infer_instance
  obtain ⟨C,_,hC⟩ := (parent_bound s).exists_pos_norm_le
  refine Integrable.of_bound ((erased_meas s i).pow_const 2).aestronglyMeasurable
    ((C * (law c).real Set.univ)^2) (.of_forall fun Y => ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_of_norm_le_const
    (.of_forall fun a => hC _ ⟨extension i (Y,a),rfl⟩)) _

theorem passes_meas (s : Spec m) : Measurable (passes s) := by
  refine Measurable.forall fun l => ?_
  exact measurableSet_setOfPred.mp (measurableSet_le measurable_const
    ((GateAuditBand.mass_cont _ _).measurable.comp (GateAuditRead.draw_meas _)))

theorem mask_meas (s : Spec m) (j : ℕ) (check : Bool) : Measurable (mask s j check) := by
  have h : Measurable (fun Y : Env => ⌈100000 * mass36 s Y⌉₊) :=
    (measurable_const.mul ((GateAuditBand.mass_cont _ _).measurable.comp
      (GateAuditRead.draw_meas _))).nat_ceil
  exact measurableSet_setOfPred.mp ((measurableSet_eq_fun h measurable_const).inter
    (measurableSet_setOfPred.mpr (measurable_const.imp (passes_meas s))))

theorem mass36_active (s : Spec m) (i : Owner) (Y : Env)
    (h : erased s i Y ≠ 0) : ⌈100000 * mass36 s Y⌉₊ ∈ layers := by
  obtain ⟨a,ha⟩ : ∃ a, parent s (extension i (Y,a)) ≠ 0 := by
    by_contra! hz
    exact h (by simp [erased,hz])
  let X := extension i (Y,a)
  let f : Owner → ℕ := shape id (draw s.grid X)
  have ht : (∑ k, f k) ≤ 1421 := by
    by_contra hn
    apply ha
    change mother s id (draw s.grid X) = 0
    rw [mother,ite_eq_right (fun q => hn q.1)]
  have hb : (∑ j : Fin 36, f (i.succAbove j)) ≤ 1421 := by
    refine (sum_le_sum_of_injOn i.succAbove Fin.succAbove_right_injective.injOn (subset_univ _)
      (fun j _ => le_rfl) (fun _ _ _ => Nat.zero_le _)).trans ht
  have hj (j : Fin 36) : 5000 * read univ (draw s.grid Y j) < (f (i.succAbove j) : ℝ) + 1 := by
    simp only [f,shape,draw,id_eq,X,extension,Fin.insertNth_apply_succAbove]
    exact Nat.lt_floor_add_one _
  have hu := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Fin 36)).Nonempty)
      (fun j _ => hj j)
  have hc : (∑ j : Fin 36, (f (i.succAbove j):ℝ)) ≤ 1421 := by exact_mod_cast hb
  rw [←mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  rw [layers,mem_range,Nat.lt_succ_iff,Nat.ceil_le,mass36,mass]
  push_cast at hu ⊢
  linarith

def picked (s : Spec m) (i : Owner) (check : Bool) (Y : Env) :=
  if check = true → passes s Y then erased s i Y ^ 2 else 0

theorem picked_int (s : Spec m) (i : Owner) (check : Bool) :
    Integrable (picked s i check) (axes 36) := by
  have hm : Measurable (fun Y => check = true → passes s Y) :=
    measurable_const.imp (passes_meas s)
  have h := (energy s i).indicator (measurableSet_setOfPred.mpr hm)
  apply h.congr
  refine .of_forall fun Y => ?_
  by_cases hY : check = true → passes s Y <;> simp [Set.indicator,picked,hY]

theorem partition (s : Spec m) (i : Owner) (check : Bool) :
    (∑ j ∈ layers, physicalJ s i j check) = ∫ Y, picked s i check Y ∂axes 36 := by
  let f := fun (j : ℕ) (Y : Env) => if mask s j check Y then erased s i Y ^ 2 else 0
  have hi : ∀ j ∈ layers, Integrable (f j) (axes 36) := fun j _ =>
    (energy s i).indicator (measurableSet_setOfPred.mpr (mask_meas s j check))
  simp_rw [GateAuditFubini.physicalJ_eq]
  rw [←integral_finsetSum layers hi]
  refine integral_congr_ae (.of_forall fun Y => ?_)
  by_cases hz : erased s i Y = 0
  · simp [f,hz,picked]
  change (∑ j ∈ layers, f j Y) = picked s i check Y
  rw [sum_eq_single_of_mem _ (mass36_active s i Y hz)]
  · simp [f,mask,picked]
  intro k _ hk
  simp [f,mask,Ne.symm hk]

def Jfail (s : Spec m) :=
  ∑ i : Owner, ∫ Y, if passes s Y then 0 else erased s i Y ^ 2 ∂axes 36

theorem physicalFailure_eq (s : Spec m) : physicalFailure s = Jfail s := by
  refine sum_congr rfl fun i _ => ?_
  rw [sum_sub_distrib,partition,partition,←integral_sub (picked_int _ _ _) (picked_int _ _ _)]
  refine integral_congr_ae (.of_forall fun Y => ?_)
  by_cases h : passes s Y <;> simp [picked,h]
#print axioms parent_meas
#print axioms parent_bound
#print axioms erased_meas
#print axioms energy
#print axioms passes_meas
#print axioms mask_meas
#print axioms mass36_active
#print axioms picked_int
#print axioms partition
#print axioms physicalFailure_eq
end
end PrimeGap37.GateAuditFailures

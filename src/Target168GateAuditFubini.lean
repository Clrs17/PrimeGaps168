import Target168GateAuditPhysical


/-! target168_gateaudit_ordinary.md §9. Split the genuine 38-axis physical
limit into the 36 retained axes and two independent insertions. Apply the
existing signed 186 identity with zero base term and the true indicator. -/
open MeasureTheory PrimeGap186 Filter Finset
open scoped Classical Topology
namespace PrimeGap37.GateAuditFubini
open PrimeGap37.Helmert
open Box (Owner)
open Insertion (Config)
open SmallTail (law)
open GateAuditBand (Grid c read mass values)
open GateAuditLaw (Spec above below tiny mother pair layer lower kept left right)
open GateAuditRead (draw axes)
open GateAuditLimit (physicalI physicalJ)
noncomputable section
variable {m n : ℕ}

abbrev Env := Fin 36 → Config
abbrev Twin := (Env × Config) × Config
def extension (i : Owner) (p : Env × Config) : Owner → Config :=
  i.insertNth p.2 p.1
def splice (i : Owner) (p : Twin) : Fin 38 → Config :=
  (Fin.last 37).insertNth p.2 (extension i p.1)
def parent (s : Spec m) (X : Owner → Config) : ℝ := mother s id (draw s.grid X)
def erased (s : Spec m) (i : Owner) (Y : Env) : ℝ :=
  ∫ a, parent s (extension i (Y,a)) ∂law c
def mass36 (s : Spec m) (Y : Env) := mass univ univ (draw s.grid Y)
def passes (s : Spec m) (Y : Env) : Prop :=
  ∀ l, 1.8 * tiny l ≤ mass univ (below (s.low l)) (draw s.grid Y)
def mask (s : Spec m) (j : ℕ) (check : Bool) (Y : Env) : Prop :=
  ⌈100000 * mass36 s Y⌉₊ = j ∧ (check = true → passes s Y)
def signed (s : Spec m) (i : Owner) (j : ℕ) (check : Bool) (p : Env × Config) : ℝ :=
  if mask s j check p.1 then parent s (extension i p) else 0

theorem inserted (i : Owner) :
    MeasurePreserving (extension i) ((axes 36).prod (law c)) (axes 37) :=
  measurePreserving_insertNth (law c) i

theorem preserving (i : Owner) :
    MeasurePreserving (splice i) (((axes 36).prod (law c)).prod (law c)) (axes 38) := by
  have h36 : IsFiniteMeasure (axes 36) := by unfold axes; infer_instance
  have h37 : IsFiniteMeasure (axes 37) := by unfold axes; infer_instance
  exact (measurePreserving_insertNth (law c) (Fin.last 37)).comp
    ((inserted i).prod (MeasurePreserving.id (law c)))

theorem left_at (i : Owner) (p : Twin) (k : Owner) :
    splice i p (left k) = extension i p.1 k := by
  rw [left,←Fin.succAbove_last_apply,splice,Fin.insertNth_apply_succAbove]

theorem right_at (i : Owner) (p : Twin) (k : Owner) :
    splice i p (right i k) = extension i (p.1.1,p.2) k := by
  by_cases he : k = i
  · subst k
    simp [splice,right,extension]
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq he
  rw [right,ite_eq_right he,show (i.succAbove l).castSucc = left (i.succAbove l) from rfl,
    left_at]
  simp [extension]

theorem kept_eq (i : Owner) :
    kept i = univ.image (fun j : Fin 36 => left (i.succAbove j)) := by
  have h : univ.erase i = univ.image i.succAbove := by ext k; simp
  rw [kept,h,image_image]
  rfl

theorem kept_read (i : Owner) (p : Twin) (s : Spec m) (S : Finset (Fin (m+1))) :
    mass (kept i) S (draw s.grid (splice i p)) = mass univ S (draw s.grid p.1.1) := by
  have hi : Function.Injective (fun j : Fin 36 => left (i.succAbove j)) :=
    (Fin.castSucc_injective 37).comp Fin.succAbove_right_injective
  rw [kept_eq,mass,mass,sum_image hi.injOn]
  refine sum_congr rfl fun j _ => ?_
  simp only [draw,left_at,extension,Fin.insertNth_apply_succAbove]

theorem reindex (s : Spec m) (e : Owner → Fin n) (he : Function.Injective e)
    (X : Fin n → Config) :
    mother s e (draw s.grid X) = parent s (fun k => X (e k)) := by
  have h : GateAuditLaw.upper s e (draw s.grid X) ↔
      GateAuditLaw.upper s id (draw s.grid (fun k => X (e k))) := by
    unfold GateAuditLaw.upper
    simp only [mass,sum_image he.injOn,image_id,draw]
  unfold parent
  simp only [mother,h,GateAuditLaw.shape,draw,id_eq]
  rfl

theorem pointwise (s : Spec m) (i : Owner) (j : ℕ) (check : Bool) (p : Twin) :
    pair s i j check (draw s.grid (splice i p)) =
      signed s i j check p.1 * signed s i j check (p.1.1,p.2) := by
  have hl : Function.Injective left := Fin.castSucc_injective 37
  have hr := GateAuditLaw.right_injective i
  have hm : (layer i (draw s.grid (splice i p)) = j ∧
      (check = true → lower s i (draw s.grid (splice i p)))) ↔ mask s j check p.1.1 := by
    simp only [layer,lower,kept_read,mask,mass36,passes]
  rw [pair,reindex s left hl,reindex s (right i) hr,funext (left_at i p),
    funext (right_at i p)]
  by_cases h : mask s j check p.1.1 <;> simp [hm,h,signed]

theorem physicalI_eq (s : Spec m) :
    physicalI s = ∫ X, (parent s X)^2 ∂axes 37 :=
  GateAuditRead.integralI s

theorem physicalJ_eq (s : Spec m) (i : Owner) (j : ℕ) (check : Bool) :
    physicalJ s i j check =
      ∫ Y, if mask s j check Y then erased s i Y ^ 2 else 0 ∂axes 36 := by
  let P := fun X => pair s i j check (draw s.grid X)
  let μ := ((axes 36).prod (law c)).prod (law c)
  have hP : Measurable P := (GateAuditLaw.pair_meas s i j check).comp
    (GateAuditRead.draw_meas _)
  have hmu : IsFiniteMeasure (axes 38) := by unfold axes; infer_instance
  have h36 : IsFiniteMeasure (axes 36) := by unfold axes; infer_instance
  have hB : Bornology.IsBounded (Set.range P) := by
    refine (GateAuditLaw.pair_bound s i j check).subset ?_
    rintro _ ⟨X,rfl⟩
    exact ⟨_,rfl⟩
  have hi : Integrable P (axes 38) :=
    integrable_of_measurable_of_bounded_range _ _ hP hB
  have he : P ∘ splice i = fun p : Twin =>
      signed s i j check p.1 * signed s i j check (p.1.1,p.2) := funext (pointwise s i j check)
  have hin : Integrable (fun p : Twin =>
      signed s i j check p.1 * signed s i j check (p.1.1,p.2)) μ := by
    rw [←he]
    have hm : Integrable P (Measure.map (splice i) μ) := by
      change Integrable P (Measure.map (splice i) (((axes 36).prod (law c)).prod (law c)))
      rw [(preserving i).map_eq]
      exact hi
    exact hm.comp_measurable (preserving i).measurable
  have h := integral_product_of_sums_with_marginals (axes 36) (law c)
    (fun _ => 0) (fun _ => 0) (signed s i j check) (signed s i j check)
    (by simp) (by simp) (by simp) hin
  simp only [zero_mul,mul_zero,integral_zero,zero_add] at h
  rw [GateAuditRead.integralJ]
  change (∫ X, P X ∂axes 38) = _
  rw [←(preserving i).map_eq,integral_map_of_stronglyMeasurable
      (preserving i).measurable hP.stronglyMeasurable]
  change (∫ y, (P ∘ splice i) y ∂μ) = _
  rw [he,←h]
  refine integral_congr_ae (.of_forall fun Y => ?_)
  by_cases hy : mask s j check Y <;> simp [signed,hy,erased,pow_two]

#print axioms PrimeGap186.measurePreserving_insertNth
#print axioms PrimeGap186.integrable_of_measurable_of_bounded_range
#print axioms PrimeGap186.integral_product_of_sums_with_marginals
#print axioms inserted
#print axioms preserving
#print axioms left_at
#print axioms right_at
#print axioms kept_eq
#print axioms kept_read
#print axioms reindex
#print axioms pointwise
#print axioms physicalI_eq
#print axioms physicalJ_eq
end
end PrimeGap37.GateAuditFubini

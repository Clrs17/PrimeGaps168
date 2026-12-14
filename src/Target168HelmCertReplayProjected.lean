import Target168HelmCertReplayCharges
import Target168GateAuditCauchy
import Target168RoughBook

section




/-! target168_helmcert_smalltail.md §12.1. First failure in the
actual order .047, .033, .018, .009. Equality survives on each gate. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def firstLoss (p : Row) : Set Original :=
  {X | threshold p < jointTail p X ∧ ∀ q : Row, q < p → jointTail q X ≤ threshold q}
def safe36 (Y : Env) := ∀ p : Row, jointTail p Y ≤ threshold p
def sharpF (X : Original) := if allowed X then baseF X else 0
def lossValue (p : Row) := (firstLoss p).indicator baseF
def firstFibre (p : Row) (i : Fin 37) (Y : Env) (A : Config) := lossValue p (extension i (Y,A))
def delta (p : Row) (i : Fin 37) (Y : Env) :=
  ∫ A, firstFibre p i Y A ∂law cap
def sharpE (i : Fin 37) (Y : Env) := ∫ A, sharpF (extension i (Y,A)) ∂law cap
attribute [local irreducible] baseF

theorem loss_meas (p : Row) : MeasurableSet (firstLoss p) := by
  have he : firstLoss p = exceeded p ∩
      ⋂ q : Row, ⋂ _ : q < p, {X | jointTail q X ≤ threshold q} := by
    ext X
    simp [firstLoss,exceeded]
  rw [he]
  exact (exceeded_meas p _).inter (MeasurableSet.iInter fun q =>
    MeasurableSet.iInter fun _ => measurableSet_le (jointTail_meas q) measurable_const)

theorem first_loss_exists (X : Original) (hx : ¬ allowed X) : ∃ p, X ∈ firstLoss p := by
  let T : Finset Row := univ.filter fun p => threshold p < jointTail p X
  have ht : T.Nonempty := by
    unfold allowed at hx
    push Not at hx
    obtain ⟨p,hp⟩ := hx
    exact ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  refine ⟨T.min' ht,(mem_filter.mp (T.min'_mem ht)).2,fun q hq => ?_⟩
  by_contra! hn
  exact hq.not_ge (T.min'_le q (mem_filter.mpr ⟨mem_univ _,hn⟩))

theorem first_loss_unique {X : Original} {p q : Row}
    (hp : X ∈ firstLoss p) (hq : X ∈ firstLoss q) : p = q := by
  rcases lt_trichotomy p q with h | h | h
  · exact False.elim (hp.1.not_ge (hq.2 p h))
  · exact h
  exact False.elim (hq.1.not_ge (hp.2 q h))

theorem sharp_sum (X : Original) :
    sharpF X = baseF X - ∑ p : Row, lossValue p X := by
  by_cases ha : allowed X
  · have hz (p : Row) : lossValue p X = 0 :=
      Set.indicator_of_notMem (show X ∉ firstLoss p from fun h => h.1.not_ge (ha p)) _
    simp only [sharpF,ite_eq_left ha,hz,sum_const_zero,sub_zero]
  obtain ⟨p,hp⟩ := first_loss_exists X ha
  rw [sharpF,ite_eq_right ha,sum_eq_single_of_mem p (mem_univ p)]
  · rw [lossValue,Set.indicator_of_mem hp,sub_self]
  intro q _ hq
  exact Set.indicator_of_notMem
    (show X ∉ firstLoss q from fun h => hq (first_loss_unique h hp)) _

#print axioms loss_meas
#print axioms first_loss_exists
#print axioms first_loss_unique
#print axioms sharp_sum
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §12.1. Fubini on precisely the
true restoration of 36 retained physical laws to the 37-law field. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

attribute [local irreducible] baseF
variable (i : Fin 37)

theorem insert_field :
    MeasurePreserving (extension i) ((fieldLaw 36).prod (law cap)) (fieldLaw 37) :=
  GateAuditFubini.inserted i

theorem insert_at (Y : Env) : Measurable (fun A : Config => extension i (Y,A)) :=
  (insert_field i).measurable.comp
    ((measurable_const (a:=Y)).prodMk (measurable_id (α:=Config)))

theorem parent_fibre_ae :
    ∀ᵐ Y ∂fieldLaw 36, erased fixed i Y = sharpE i Y := by
  have he : ∀ᵐ U ∂(fieldLaw 36).prod (law cap),
      parent fixed (extension i U) = sharpF (extension i U) :=
    (insert_field i).quasiMeasurePreserving.ae parent_base_ae
  filter_upwards [Measure.ae_ae_of_ae_prod he] with Y hY
  exact integral_congr_ae hY

theorem first_fibre_eq (p : Row) (Y : Env) :
    firstFibre p i Y =
    ((fun A => extension i (Y,A)) ⁻¹' firstLoss p).indicator
      (fun A => baseF (extension i (Y,A))) := by
  funext A
  simp only [firstFibre,lossValue,Set.indicator,Set.mem_preimage]

theorem first_fibre_int (p : Row) (Y : Env) :
    Integrable (firstFibre p i Y) (law cap) := by
  rw [first_fibre_eq]
  exact (original_int i Y).indicator ((loss_meas p).preimage (insert_at i Y))

theorem sharp_erase (Y : Env) :
    sharpE i Y = baseErased i Y - ∑ p : Row, delta p i Y := by
  unfold sharpE baseErased delta
  have he (A : Config) :
      sharpF (extension i (Y,A)) =
        baseF (extension i (Y,A)) - ∑ p, firstFibre p i Y A := sharp_sum _
  simp_rw [he]
  rw [integral_sub (original_int _ _) (integrable_finsetSum _
    fun p _ => first_fibre_int _ p Y),integral_finsetSum _ (fun p _ => first_fibre_int _ p Y)]

theorem retained_reject (Y : Env) (h : ¬ safe36 Y) : sharpE i Y = 0 := by
  unfold safe36 at h
  push Not at h
  obtain ⟨p,hp⟩ := h
  have he (A : Config) : sharpF (extension i (Y,A)) = 0 := by
    have hu : ¬ allowed (extension i (Y,A)) := by
      intro ha
      have hh := ha p
      rw [tail_insert] at hh
      exact hp.not_ge ((le_add_of_nonneg_left (large_nonneg _ _)).trans hh)
    exact ite_eq_right hu
  simp only [sharpE,he,integral_zero]

theorem retained_empty (Y : Env) (h : 1421 < levelOf Y) : sharpE i Y = 0 := by
  simp only [sharpE,sharpF,original_out i Y h,ite_self,integral_zero]

#print axioms insert_field
#print axioms insert_at
#print axioms parent_fibre_ae
#print axioms first_fibre_eq
#print axioms first_fibre_int
#print axioms sharp_erase
#print axioms retained_reject
#print axioms retained_empty
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §§12.1–2. A first failure with
nonzero amplitude requires a true live marker in the inserted slot. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

variable {p : Row} {i : Fin 37} {Y : Env} {A : Config}
attribute [local irreducible] trialAt phi theta

theorem first_nonzero (h : firstFibre p i Y A ≠ 0) :
    extension i (Y,A) ∈ firstLoss p ∧ baseF (extension i (Y,A)) ≠ 0 := by
  by_cases hx : extension i (Y,A) ∈ firstLoss p
  · rw [firstFibre,lossValue,Set.indicator_of_mem hx] at h
    exact ⟨hx,h⟩
  exact False.elim (h (by rw [firstFibre,lossValue,Set.indicator_of_notMem hx]))

theorem live_of_nonzero (hy : safe36 Y) (h : firstFibre p i Y A ≠ 0) :
    extension i (Y,A) ∈ live p i := by
  obtain ⟨hf,hb⟩ := first_nonzero h
  have hu : levelOf (extension i (Y,A)) ≤ 1421 := by
    by_contra hl
    exact hb (by rw [baseF,ite_eq_right hl])
  refine ⟨hu,?_,hf.1⟩
  have he := hf.1
  rw [tail_insert] at he
  have hA : (extension i (Y,A)) i = A := by simp [extension]
  rw [hA]
  linarith only [he,hy p]

theorem nonzero_constraints (hy : safe36 Y) (h : firstFibre p i Y A ≠ 0) :
    0 < large (cutB p) A ∧ raw A + levelOf Y ≤ 1421 := by
  have ht := live_of_nonzero hy h
  have hl := ht.1
  have hp := ht.2.1
  rw [physical_level] at hl
  rw [show (extension i (Y,A)) i = A by simp [extension]] at hp
  exact ⟨hp,hl⟩

theorem active_cell (p : Row) (i : Fin 37) (hy : safe36 Y) :
    ∀ᵐ A ∂law cap, firstFibre p i Y A ≠ 0 →
      cutD p ≤ raw A ∧ raw A + levelOf Y ≤ 1421 := by
  filter_upwards [positive_index p] with A hA
  intro h
  have hw := nonzero_constraints hy h
  exact ⟨hA hw.1,hw.2⟩

theorem inactive_zero (p : Row) (i : Fin 37) (hy : safe36 Y)
    (hl : 1421 < cutD p + levelOf Y) : delta p i Y = 0 := by
  have he : firstFibre p i Y =ᵐ[law cap] (fun _ => (0:ℝ)) := by
    filter_upwards [active_cell p i hy] with A ha
    by_contra h
    obtain ⟨hd,hj⟩ := ha h
    omega
  exact (integral_congr_ae he).trans (integral_zero _ _)

#print axioms first_nonzero
#print axioms live_of_nonzero
#print axioms nonzero_constraints
#print axioms active_cell
#print axioms inactive_zero
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §§11.2,12.1. Disintegration of
the existing absolute cross charge and the active mother's own energy. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def localCross (p : Row) (i : Fin 37) (Y : Env) :=
  ∫ A, cross p i (extension i (Y,A)) ∂law cap
def localDebit (p : Row) (i : Fin 37) (Y : Env) :=
  ∫ A, motherDebit p i (extension i (Y,A)) ∂law cap
def readable (i : Fin 37) (Y : Env) :=
  ∀ p : Row, Integrable (fun A => cross p i (extension i (Y,A))) (law cap) ∧
    Integrable (fun A => motherDebit p i (extension i (Y,A))) (law cap)
variable (p : Row) (i : Fin 37)

theorem debit_meas : Measurable (motherDebit p i) :=
  (baseF_meas.pow_const 2).indicator (live_meas p i)

theorem debit_nonneg (X : Original) : 0 ≤ motherDebit p i X := by
  unfold motherDebit Set.indicator
  split <;> positivity

theorem debit_lift :
    Integrable (fun z => motherDebit p i (extension i z)) ((fieldLaw 36).prod (law cap)) :=
  (insert_field i).integrable_comp_of_integrable (motherDebit_int p i)

theorem cross_lift :
    Integrable (fun z => cross p i (extension i z)) ((fieldLaw 36).prod (law cap)) :=
  (insert_field i).integrable_comp_of_integrable (cross_int p i)

theorem readable_ae : ∀ᵐ Y ∂fieldLaw 36, readable i Y :=
  ae_all_iff.mpr fun a =>
    (cross_lift a i).prod_right_ae.and (debit_lift a i).prod_right_ae

theorem localDebit_nonneg (Y : Env) : 0 ≤ localDebit p i Y :=
  integral_nonneg fun _ => debit_nonneg p i _

theorem localCross_nonneg (Y : Env) : 0 ≤ localCross p i Y :=
  integral_nonneg fun _ => cross_nonneg p i _

theorem localDebit_int : Integrable (localDebit p i) (fieldLaw 36) :=
  (debit_lift p i).integral_prod_left
theorem localCross_int : Integrable (localCross p i) (fieldLaw 36) :=
  (cross_lift p i).integral_prod_left

theorem localDebit_total :
    (∫ Y, localDebit p i Y ∂fieldLaw 36) = ∫ X, motherDebit p i X ∂fieldLaw 37 := by
  rw [←(insert_field i).map_eq,integral_map_of_stronglyMeasurable
    (insert_field i).measurable (debit_meas p i).stronglyMeasurable,integral_prod _ (debit_lift p i)]
  rfl

theorem localCross_total :
    (∫ Y, localCross p i Y ∂fieldLaw 36) = ∫ X, cross p i X ∂fieldLaw 37 := by
  rw [←(insert_field i).map_eq,integral_map_of_stronglyMeasurable
    (insert_field i).measurable (cross_meas p i).stronglyMeasurable,integral_prod _ (cross_lift p i)]
  rfl

#print axioms debit_meas
#print axioms debit_nonneg
#print axioms debit_lift
#print axioms cross_lift
#print axioms readable_ae
#print axioms localDebit_nonneg
#print axioms localCross_nonneg
#print axioms localDebit_int
#print axioms localCross_int
#print axioms localDebit_total
#print axioms localCross_total
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_rough_tail.md §2. The first failed row is used before
passing to absolute values. Each live-event upper bound may then overlap. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

variable {Y : Env} (p : Row) (i : Fin 37)

theorem first_eq_nonzero (A : Config) (h : firstFibre p i Y A ≠ 0) :
    firstFibre p i Y A = baseF (extension i (Y,A)) := by
  have he := (first_nonzero h).1
  rw [firstFibre,lossValue,Set.indicator_of_mem he]

theorem live_debit (hy : safe36 Y) (A : Config) (h : firstFibre p i Y A ≠ 0) :
    motherDebit p i (extension i (Y,A)) = firstFibre p i Y A ^2 := by
  rw [motherDebit,Set.indicator_of_mem (live_of_nonzero hy h),first_eq_nonzero p i A h]

theorem live_cross (hy : safe36 Y) (A : Config) :
    |firstFibre p i Y A * (costY Y * baseErased i Y)| ≤ cross p i (extension i (Y,A)) := by
  by_cases h : firstFibre p i Y A = 0
  · rw [h,zero_mul,abs_zero]
    exact cross_nonneg _ _ _
  rw [cross,Set.indicator_of_mem (live_of_nonzero hy h),
    first_eq_nonzero p i A h,leave_insert]

theorem cross_from_first (hy : safe36 Y) (hr : readable i Y) :
    |delta p i Y * (costY Y * baseErased i Y)| ≤ localCross p i Y := by
  rw [delta,←integral_mul_const,←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (hr p).1 (Filter.Eventually.of_forall fun A => ?_)
  simpa only [Real.norm_eq_abs] using live_cross p i hy A

theorem linear_price (hy : safe36 Y) (hr : readable i Y) :
    2 * (∑ a, delta a i Y) * (costY Y * baseErased i Y) ≤
      ∑ a, 2 * localCross a i Y := by
  rw [mul_assoc,sum_mul,mul_sum]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (cross_from_first a i hy hr)) (by norm_num)

#print axioms first_eq_nonzero
#print axioms live_debit
#print axioms live_cross
#print axioms cross_from_first
#print axioms linear_price
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §12.2. Physical shell for a
first loss at a live row. The actual grid support lets us use 1422-y before comparison with S=1458 h. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

open RoughPrice (physical)
def shell (p : Row) (y : ℕ) :=
  ⋃ j ∈ Finset.Ico (cutD p) (1422-y), boxAt j
def shellWidth (p : Row) (y : ℕ) : ℝ := step * ((1422-y-cutD p : ℕ):ℝ)
def blockNeg (p : Row) (y : ℕ) := max 0 (-physical (20*(y+36))) * shellWidth p y
def negMax (p : Row) := (range 1422).sup' ⟨0,mem_range.mpr (by decide)⟩ (blockNeg p)
attribute [local irreducible] physical
variable (p : Row) (y : ℕ)

theorem shell_meas : MeasurableSet (shell p y) :=
  MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => boxAt_meas j

theorem box_width (j : ℕ) : (law cap).real (boxAt j) ≤ step :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (unweighted_le j)).trans_eq
    (ENNReal.toReal_ofReal step_pos.le)

theorem shell_width_bound : (law cap).real (shell p y) ≤ shellWidth p y := by
  refine (measureReal_biUnion_finset_le (μ:=law cap)
    (Finset.Ico (cutD p) (1422-y)) boxAt).trans ?_
  refine (sum_le_sum (fun j _ => box_width j)).trans_eq ?_
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_comm]
  rfl

theorem width_nonneg : 0 ≤ shellWidth p y :=
  mul_nonneg step_pos.le (Nat.cast_nonneg _)

theorem width_strict (hy : cutD p + y ≤ 1421) : 0 < shellWidth p y := by
  unfold shellWidth
  exact mul_pos step_pos (Nat.cast_pos.mpr (by omega))

theorem negMax_ge (hy : y ≤ 1421) : blockNeg p y ≤ negMax p :=
  Finset.le_sup' (blockNeg p) (mem_range.mpr (Nat.lt_succ_of_le hy))

theorem negMax_nonneg : 0 ≤ negMax p :=
  (mul_nonneg (le_max_left _ _) (width_nonneg p 0)).trans (negMax_ge p 0 (by decide))

theorem shell_active (i : Fin 37) {Y : Env} (hy : safe36 Y) :
    ∀ᵐ A ∂law cap, firstFibre p i Y A ≠ 0 → A ∈ shell p (levelOf Y) := by
  filter_upwards [active_cell p i hy] with A h
  intro hn
  obtain ⟨hd,hs⟩ := h hn
  exact Set.mem_iUnion₂.mpr ⟨raw A,Finset.mem_Ico.mpr ⟨hd,by omega⟩,raw_bounds A⟩

#print axioms shell_meas
#print axioms box_width
#print axioms shell_width_bound
#print axioms width_nonneg
#print axioms width_strict
#print axioms negMax_ge
#print axioms negMax_nonneg
#print axioms shell_active
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_rough_tail.md §2. On each true retained sample the
physical fibre width controls the square of its signed missing part. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

variable {Y : Env} (p : Row) (i : Fin 37)
attribute [local irreducible] shellWidth firstFibre motherDebit

theorem shell_quadratic (hy : safe36 Y) (D : ℝ) :
    (fun A => 2 * shellWidth p (levelOf Y) * D * firstFibre p i Y A -
      (shellWidth p (levelOf Y))^2 * motherDebit p i (extension i (Y,A))) ≤ᵐ[law cap]
      (shell p (levelOf Y)).indicator (fun _ => D^2) := by
  filter_upwards [shell_active p i hy] with A ha
  by_cases h : firstFibre p i Y A = 0
  · rw [h,mul_zero,zero_sub]
    have hb := mul_nonneg (sq_nonneg (shellWidth p (levelOf Y)))
      (debit_nonneg p i (extension i (Y,A)))
    refine (neg_nonpos.mpr hb).trans ?_
    unfold Set.indicator
    split <;> positivity
  rw [Set.indicator_of_mem (ha h),live_debit p i hy A h]
  nlinarith only [sq_nonneg (D - shellWidth p (levelOf Y) * firstFibre p i Y A)]

private theorem eliminate_width {L D U : ℝ} (hL : 0 < L)
    (h : 2*L*D*D-L^2*U ≤ L*D^2) : D^2 ≤ L*U := by
  apply le_of_mul_le_mul_left _ hL
  linarith only [h]

theorem shell_cauchy (hy : safe36 Y) (hr : readable i Y) :
    delta p i Y ^ 2 ≤ shellWidth p (levelOf Y) * localDebit p i Y := by
  by_cases hl : cutD p + levelOf Y ≤ 1421
  · let L := shellWidth p (levelOf Y)
    let D := delta p i Y
    have hf := first_fibre_int i p Y
    have hm := (hr p).2
    have hi : Integrable ((shell p (levelOf Y)).indicator (fun _ : Config => D^2))
        (law cap) := (integrable_const _).indicator (shell_meas _ _)
    have h := integral_mono_ae
      ((hf.const_mul (2*L*D)).sub (hm.const_mul (L^2))) hi (shell_quadratic p i hy D)
    simp only [Pi.sub_apply] at h
    rw [integral_sub (hf.const_mul (2*L*D)) (hm.const_mul (L^2)),
      integral_const_mul,integral_const_mul,integral_indicator_const _ (shell_meas _ _),
      smul_eq_mul] at h
    exact eliminate_width (width_strict p _ hl)
      (h.trans (mul_le_mul_of_nonneg_right (shell_width_bound p _) (sq_nonneg D)))
  rw [inactive_zero p i hy (lt_of_not_ge hl),zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (width_nonneg _ _) (localDebit_nonneg p i Y)

#print axioms shell_quadratic
#print axioms shell_cauchy
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_rough_tail.md §2. Negative price and the exact empty
first two rows. The remaining two squares cost a factor 2. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

open RoughPrice (physical)
variable {Y : Env} (i : Fin 37)
attribute [local irreducible] delta firstFibre shellWidth negMax

theorem stamp_max (hy : levelOf Y ≤ 1421) :
    stampY Y ≤ 20*(levelOf Y + 36) :=
  (stamp_upper (x:=indexGrade Y hy) (sector_index Y hy)).trans_eq
    (congrArg (fun z : ℕ => 20*(z+36)) (sector_level (sector_index Y hy)).symm)

theorem bad_price_level (hy : levelOf Y ≤ 1421) (h : costY Y < 0) :
    1277 ≤ levelOf Y := by
  have hu := stamp_max hy
  have hl : 26248 < stampY Y := by
    by_contra! hn
    have he : 0 < costY Y := by
      rw [costY,physical,ite_eq_left hn]
      exact (RoughPrice.inner_range _).1
    exact (lt_asymm he h)
  omega

theorem two_inactive (hy : safe36 Y) (hl : levelOf Y ≤ 1421) (h : costY Y < 0) :
    delta 0 i Y = 0 ∧ delta 1 i Y = 0 := by
  have ht := bad_price_level hl h
  constructor
  · apply inactive_zero 0 i hy
    rw [show cutD 0 = 235 by decide]
    omega
  apply inactive_zero 1 i hy
  rw [show cutD 1 = 165 by decide]
  omega

private theorem two_square (d : Row → ℝ) (h0 : d 0 = 0) (h1 : d 1 = 0) :
    (∑ p, d p)^2 ≤ 2 * ∑ p, (d p)^2 := by
  have hf (f : Row → ℝ) : (∑ p, f p) = f 0 + (f 1 + (f 2 + f 3)) := by
    simp [Row,Fin.sum_univ_succ]
  rw [hf,hf,h0,h1]
  nlinarith only [sq_nonneg (d 2 - d 3)]

theorem negative_row (p : Row) (hy : safe36 Y) (hr : readable i Y)
    (hl : levelOf Y ≤ 1421) :
    (-costY Y) * delta p i Y ^2 ≤ negMax p * localDebit p i Y := by
  have hv : -costY Y ≤ max 0 (-physical (20*(levelOf Y+36))) :=
    le_trans (neg_le_neg (cost_lower (x:=indexGrade Y hl) hl (sector_index _ _)))
      (le_max_right _ _)
  refine (mul_le_mul hv (shell_cauchy p i hy hr) (sq_nonneg _) (le_max_left _ _)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (negMax_ge p _ hl) (localDebit_nonneg p i Y)

theorem quadratic_price (hy : safe36 Y) (hr : readable i Y) (hl : levelOf Y ≤ 1421) :
    (-costY Y) * (∑ p : Row, delta p i Y)^2 ≤
      ∑ p : Row, 2 * negMax p * localDebit p i Y := by
  by_cases h : costY Y < 0
  · obtain ⟨h0,h1⟩ := two_inactive i hy hl h
    refine (mul_le_mul_of_nonneg_left (two_square (fun p => delta p i Y) h0 h1)
      (neg_pos.mpr h).le).trans ?_
    rw [mul_left_comm,mul_sum,mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [mul_assoc (2:ℝ) (negMax p)]
    exact mul_le_mul_of_nonneg_left (negative_row i p hy hr hl) (by norm_num)
  refine (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_not_gt h))
    (sq_nonneg _)).trans ?_
  exact sum_nonneg fun p _ => mul_nonneg (mul_nonneg (by norm_num) (negMax_nonneg p))
    (localDebit_nonneg _ _ _)

#print axioms stamp_max
#print axioms bad_price_level
#print axioms two_inactive
#print axioms negative_row
#print axioms quadratic_price
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §12. Pointwise comparison of the
actual signed erasure before and after the four physical cuts. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def retainedDebit (p : Row) (i : Fin 37) :=
  (exceeded p).indicator (fun Y => baseErased i Y ^2)
def totalCharge (p : Row) (i : Fin 37) (Y : Env) :=
  retainedDebit p i Y + 2 * localCross p i Y + 2 * negMax p * localDebit p i Y
def difference (i : Fin 37) (Y : Env) :=
  costY Y * baseErased i Y ^2 - costY Y * erased fixed i Y ^2
attribute [local irreducible] delta baseErased sharpE localCross localDebit negMax
variable (i : Fin 37) (Y : Env)

theorem retainedDebit_nonneg (p : Row) : 0 ≤ retainedDebit p i Y := by
  unfold retainedDebit Set.indicator
  split <;> positivity

theorem totalCharge_ge (p : Row) : retainedDebit p i Y ≤ totalCharge p i Y := by
  unfold totalCharge
  have hc := localCross_nonneg p i Y
  have hn := mul_nonneg (negMax_nonneg p) (localDebit_nonneg p i Y)
  linarith only [hc,hn]

theorem totalCharge_zero (p : Row) : 0 ≤ totalCharge p i Y :=
  (retainedDebit_nonneg i Y p).trans (totalCharge_ge i Y p)

theorem reject_paid (h : ¬ safe36 Y) :
    costY Y * baseErased i Y ^2 - costY Y * sharpE i Y^2 ≤ ∑ p, totalCharge p i Y := by
  rw [retained_reject i Y h,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
  unfold safe36 at h
  push Not at h
  obtain ⟨p,hp⟩ := h
  have hz : retainedDebit p i Y = baseErased i Y ^2 :=
    Set.indicator_of_mem (show Y ∈ exceeded p from hp) _
  refine (mul_le_of_le_one_left (sq_nonneg _) (show costY Y ≤ 1 from
    RoughPrice.physical_cap _)).trans ?_
  rw [←hz]
  exact (totalCharge_ge i Y p).trans (single_le_sum (f:=fun q => totalCharge q i Y)
    (fun q _ => totalCharge_zero i Y q) (mem_univ p))

theorem retain_paid (hy : safe36 Y) (hr : readable i Y) (hl : levelOf Y ≤ 1421) :
    costY Y * baseErased i Y ^2 - costY Y * sharpE i Y^2 ≤ ∑ p, totalCharge p i Y := by
  have ha := linear_price i hy hr
  have hb := quadratic_price i hy hr hl
  have hc := sum_nonneg (s:=univ) fun p _ => retainedDebit_nonneg i Y p
  rw [sharp_erase]
  unfold totalCharge
  rw [sum_add_distrib,sum_add_distrib]
  linarith only [ha,hb,hc]

theorem partial_price (hr : readable i Y) :
    costY Y * baseErased i Y ^2 - costY Y * sharpE i Y^2 ≤ ∑ p, totalCharge p i Y := by
  by_cases hl : levelOf Y ≤ 1421
  · by_cases hy : safe36 Y
    · exact retain_paid i Y hy hr hl
    exact reject_paid i Y hy
  have he := lt_of_not_ge hl
  rw [erased_out i Y he,retained_empty i Y he,sub_self]
  exact sum_nonneg fun _ _ => totalCharge_zero i Y _

theorem difference_paid : ∀ᵐ Z ∂fieldLaw 36, difference i Z ≤ ∑ p, totalCharge p i Z := by
  filter_upwards [parent_fibre_ae i,readable_ae i] with Z hz hr
  rw [difference,hz]
  exact partial_price i Z hr

#print axioms retainedDebit_nonneg
#print axioms totalCharge_ge
#print axioms totalCharge_zero
#print axioms reject_paid
#print axioms retain_paid
#print axioms partial_price
#print axioms difference_paid
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_rough_tail.md §2. Integrability of both signed erasure
charges under the physical law, including the exact negative tiers. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

open RoughPrice (physical)
def signedSharp :=
  (∑ i : Fin 37, ∫ Y, costY Y * erased fixed i Y ^ 2 ∂fieldLaw 36) / divisor
attribute [local irreducible] phi theta baseErased
variable (p : Row) (i : Fin 37)

theorem retainedDebit_int : Integrable (retainedDebit p i) (fieldLaw 36) := by
  have he : retainedDebit p i =
      fun Y => ∑ y ∈ range 1422, ∑ x, oneSquare p (.kept i) y x Y := by
    funext Y
    erw [←zone_sum p (.kept i) Y]
    exact congrFun (congrArg (Set.indicator (exceeded p)) (funext fun Z : Env =>
      congrArg (fun z : ℝ => z^2) (zone_kept i Z).symm)) Y
  rw [he]
  exact integrable_finsetSum _ fun y _ => integrable_finsetSum _ fun x _ => oneSquare_int _ _ y x

theorem totalCharge_int : Integrable (totalCharge p i) (fieldLaw 36) :=
  ((retainedDebit_int p i).add ((localCross_int p i).const_mul 2)).add
    ((localDebit_int p i).const_mul (2*negMax p))

theorem outer_zero (k : ℕ) (hk : 29140 < k) : physical k = 0 := by
  rw [physical,ite_eq_right (by omega),RoughPrice.outer,
    RoughPrice.beyond _ (by omega),Nat.cast_zero,div_zero]

theorem bounded_cost (Y : Env) : ‖costY Y‖ ≤ 1 + |physical 29140| := by
  by_cases h : stampY Y ≤ 29140
  · have hu : costY Y ≤ 1 := RoughPrice.physical_cap _
    have hl : physical 29140 ≤ costY Y := RoughPrice.physical_dec h le_rfl
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [hu,hl,abs_nonneg (physical 29140),neg_le_abs (physical 29140)]
  rw [costY,outer_zero _ (lt_of_not_ge h),norm_zero]
  positivity

theorem projected_int :
    Integrable (fun Y => costY Y * erased fixed i Y ^2) (fieldLaw 36) := by
  have he : Integrable (fun Y => erased fixed i Y ^2) (fieldLaw 36) :=
    GateAuditFailures.energy fixed i
  refine (he.const_mul (1+|physical 29140|)).mono'
    (costY_meas.mul ((GateAuditFailures.erased_meas fixed i).pow_const 2)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun Y => ?_)
  rw [norm_mul,Real.norm_eq_abs (erased fixed i Y ^ 2),abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (bounded_cost Y) (sq_nonneg _)

theorem difference_int : Integrable (difference i) (fieldLaw 36) :=
  (erase_signed_integrable i).sub (projected_int i)

#print axioms retainedDebit_int
#print axioms totalCharge_int
#print axioms outer_zero
#print axioms bounded_cost
#print axioms projected_int
#print axioms difference_int
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §12.3. The 37 positions and four
failed rows share the exact physical divisor. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def assignedRow (p : Row) :=
  (∑ i : Fin 37, ∫ Y, totalCharge p i Y ∂fieldLaw 36) / divisor
def trueFee (p : Row) :=
  physicalJcut p + 2 * Real.sqrt (maxLive p * physicalIcut p * physicalKcut p) +
    2 * negMax p * (maxLive p * physicalIcut p)
def certifiedForm (p : Row) :=
  tableJ p + 2 * Real.sqrt (maxLive p * tableI p * tableK p) +
    2 * negMax p * (maxLive p * tableI p)
attribute [local irreducible] baseErased costY
variable (p : Row) (i : Fin 37)

theorem difference_total :
    (∫ Y, costY Y * baseErased i Y ^2 ∂fieldLaw 36) -
      (∫ Y, costY Y * erased fixed i Y ^2 ∂fieldLaw 36) ≤
      ∑ a : Row, ∫ Y, totalCharge a i Y ∂fieldLaw 36 := by
  rw [←integral_sub (erase_signed_integrable i) (projected_int i),
    ←integral_finsetSum _ (fun a _ => totalCharge_int a i)]
  exact integral_mono_ae (difference_int i)
    (integrable_finsetSum _ fun a _ => totalCharge_int a i) (difference_paid i)

theorem assigned_total : signedBase - signedSharp ≤ ∑ a, assignedRow a := by
  unfold signedBase signedSharp assignedRow
  rw [←sub_div,←sum_sub_distrib,←Finset.sum_div,sum_comm (s:=univ) (t:=univ)
    (f:=fun a i => ∫ Y, totalCharge a i Y ∂fieldLaw 36)]
  exact div_le_div_of_nonneg_right (sum_le_sum fun a _ => difference_total a) divisor_pos.le

theorem charge_split :
    (∫ Y, totalCharge p i Y ∂fieldLaw 36) =
      (∫ Y in exceeded p, baseErased i Y ^2 ∂fieldLaw 36) +
      2 * (∫ X, cross p i X ∂fieldLaw 37) +
      2 * negMax p * (∫ X, motherDebit p i X ∂fieldLaw 37) := by
  unfold totalCharge
  have h : Integrable (fun Y => retainedDebit p i Y + 2 * localCross p i Y) (fieldLaw 36) :=
    (retainedDebit_int p i).add ((localCross_int p i).const_mul 2)
  rw [integral_add h
    ((localDebit_int p i).const_mul (2*negMax p)),
    integral_add (retainedDebit_int p i) ((localCross_int p i).const_mul 2),
    integral_const_mul,integral_const_mul,localCross_total,localDebit_total,retainedDebit,
    integral_indicator (exceeded_meas _ _)]

theorem assigned_value :
    assignedRow p = physicalJcut p + 2*crossValue p +
      2*negMax p * (totalDebit p / divisor) := by
  unfold assignedRow physicalJcut crossValue totalDebit
  simp_rw [charge_split]
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,add_div,add_div,
    mul_div_assoc,mul_div_assoc]

theorem row_paid : assignedRow p ≤ trueFee p := by
  rw [assigned_value,trueFee]
  exact add_le_add (add_le_add le_rfl (cross_paid p))
    (mul_le_mul_of_nonneg_left (totalDebit_le p)
      (mul_nonneg (by norm_num) (negMax_nonneg p)))

theorem row_table : assignedRow p ≤ certifiedForm p := by
  rw [assigned_value,certifiedForm]
  exact add_le_add (add_le_add (Jcut_paid p) (cross_table p))
    (mul_le_mul_of_nonneg_left ((totalDebit_le p).trans
      (mul_le_mul_of_nonneg_left (Icut_paid p) (Nat.cast_nonneg _)))
      (mul_nonneg (by norm_num) (negMax_nonneg p)))

theorem four_rows : signedBase - signedSharp ≤ ∑ a, trueFee a :=
  assigned_total.trans (sum_le_sum fun a _ => row_paid a)

theorem four_prices : signedBase - signedSharp ≤ ∑ a, certifiedForm a :=
  assigned_total.trans (sum_le_sum fun a _ => row_table a)

#print axioms difference_total
#print axioms assigned_total
#print axioms charge_split
#print axioms assigned_value
#print axioms row_paid
#print axioms row_table
#print axioms four_rows
#print axioms four_prices
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §12.5. The actual 29141 physical
layers of the original 38-law integration, with the true 36-axis masks. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

open GateAuditCRT (layers)
open GateAuditLimit (physicalJ)
open GateAuditFubini (mask mass36)
open GateAuditFailures (mask_meas energy)
open GateAuditRead (good)
open RoughPrice (physical)
def layerTerm (i : Fin 37) (j : ℕ) (check : Bool) (Y : Env) :=
  if mask fixed j check Y then erased fixed i Y ^ 2 else 0
def tierTotal (check : Bool) :=
  (∑ i : Fin 37, ∑ j ∈ layers, physicalJ fixed i j check) / divisor
def tierSigned (check : Bool) :=
  (∑ i : Fin 37, ∑ j ∈ layers, physical j * physicalJ fixed i j check) / divisor
variable (i : Fin 37) (j : ℕ) (check : Bool)

theorem tier_formula :
    physicalJ fixed i j check = ∫ Y, layerTerm i j check Y ∂fieldLaw 36 :=
  GateAuditFubini.physicalJ_eq fixed i j check

theorem layerTerm_int : Integrable (layerTerm i j check) (fieldLaw 36) :=
  (energy fixed i).indicator (measurableSet_setOfPred.mpr (mask_meas fixed j check))

theorem tier_nonneg : 0 ≤ physicalJ fixed i j check := by
  rw [tier_formula]
  apply integral_nonneg
  intro Y
  unfold layerTerm
  split <;> positivity

theorem checked_le : physicalJ fixed i j true ≤ physicalJ fixed i j false := by
  rw [tier_formula,tier_formula]
  apply integral_mono (layerTerm_int i j true) (layerTerm_int i j false)
  intro Y
  by_cases h : ⌈100000 * mass36 fixed Y⌉₊ = j
  · simp only [layerTerm,mask,h,true_and,Bool.false_eq_true,false_implies,ite_true]
    split
    · exact le_rfl
    exact sq_nonneg _
  simp [layerTerm,mask,h]

theorem mass_read {Y : Env} (hy : ∀ a, good (Y a)) :
    mass36 fixed Y = ∑ a, length (Y a) := by
  unfold mass36 GateAuditBand.mass GateAuditRead.draw
  exact sum_congr rfl fun a _ => GateAuditRead.length_eq _ (hy a)

#print axioms tier_formula
#print axioms layerTerm_int
#print axioms tier_nonneg
#print axioms checked_le
#print axioms mass_read
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §12.5. The exact weighted sum
of the genuine unchecked layer integrals and the cost of the 45 tests. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

open GateAuditCRT (layers physicalFailure)
open GateAuditLimit (physicalJ)
open GateAuditFubini (mask mass36)
open GateAuditRead (good)
open GateAuditFailures (Jfail)
open RoughPrice (physical)
attribute [local irreducible] physical
variable (i : Fin 37)

theorem active_price (Y : Env) (hy : ∀ a, good (Y a)) :
    (∑ j ∈ layers, physical j * layerTerm i j false Y) =
      costY Y * erased fixed i Y ^2 := by
  by_cases hz : erased fixed i Y = 0
  · simp [layerTerm,hz]
  have hj := GateAuditFailures.mass36_active fixed i Y hz
  rw [sum_eq_single_of_mem _ hj]
  · simp [layerTerm,mask,costY,stampY,mass_read hy]
  intro j _ hn
  simp [layerTerm,mask,Ne.symm hn]

theorem weighted_partition :
    (∑ j ∈ layers, physical j * physicalJ fixed i j false) =
    ∫ Y, costY Y * erased fixed i Y ^2 ∂fieldLaw 36 := by
  have he (j : ℕ) : physical j * physicalJ fixed i j false =
      ∫ Y, physical j * layerTerm i j false Y ∂fieldLaw 36 := by
    rw [tier_formula,integral_const_mul]
  simp_rw [he]
  rw [←integral_finsetSum layers (fun j _ => (layerTerm_int i j false).const_mul (physical j))]
  apply integral_congr_ae
  filter_upwards [GateAuditRead.supported 36] with Y hy
  exact active_price i Y hy

theorem signedSharp_iff : tierSigned false = signedSharp :=
  congrArg (· / divisor) (sum_congr rfl fun a _ => weighted_partition a)

theorem family_loss (j : ℕ) :
    physical j * physicalJ fixed i j false - physical j * physicalJ fixed i j true ≤
      physicalJ fixed i j false - physicalJ fixed i j true := by
  rw [←mul_sub]
  exact mul_le_of_le_one_left (sub_nonneg.mpr (checked_le i j)) (RoughPrice.physical_cap j)

theorem passed_price :
    signedSharp - Jfail fixed / divisor ≤ tierSigned true := by
  rw [←signedSharp_iff,sub_le_comm,←GateAuditFailures.physicalFailure_eq,tierSigned,
    tierSigned,←sub_div,←sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ divisor_pos.le
  refine sum_le_sum fun a _ => ?_
  rw [←sum_sub_distrib]
  exact sum_le_sum fun j _ => family_loss a j

#print axioms active_price
#print axioms weighted_partition
#print axioms signedSharp_iff
#print axioms family_loss
#print axioms passed_price
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §12.5. Both actual layer-energy
sums bounded in the same units by 37 S D. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

open GateAuditCRT (layers)
open GateAuditLimit (physicalI physicalJ)
open GateAuditFailures (Jfail)
def testCap : ℝ := 37 * 0.2916 * D

theorem plain_partition (i : Fin 37) :
    (∑ j ∈ layers, physicalJ fixed i j false) =
    ∫ Y, erased fixed i Y ^2 ∂fieldLaw 36 := by
  rw [GateAuditFailures.partition]
  exact integral_congr_ae (Filter.Eventually.of_forall fun Y => by
    simp [GateAuditFailures.picked])

theorem plain_energy : tierTotal false ≤ testCap := by
  unfold tierTotal testCap
  simp_rw [plain_partition]
  refine (div_le_div_of_nonneg_right (GateAuditCauchy.total_energy fixed) divisor_pos.le).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left denominator_upper (by norm_num)

theorem checked_energy (check : Bool) : tierTotal check ≤ testCap := by
  cases check
  · exact plain_energy
  refine le_trans ?_ plain_energy
  exact div_le_div_of_nonneg_right (sum_le_sum fun a _ =>
    sum_le_sum fun j _ => checked_le a j) divisor_pos.le

theorem physical_failure_total :
    tierTotal false - tierTotal true = Jfail fixed / divisor := by
  rw [←GateAuditFailures.physicalFailure_eq,tierTotal,tierTotal,←sub_div,
    ←sum_sub_distrib,GateAuditCRT.physicalFailure]
  exact congrArg (· / divisor) (sum_congr rfl fun _ _ => by rw [sum_sub_distrib])

theorem fail_nonnegative : 0 ≤ Jfail fixed := by
  rw [←GateAuditFailures.physicalFailure_eq]
  exact sum_nonneg fun a _ => sum_nonneg fun j _ => sub_nonneg.mpr (checked_le a j)

theorem prices_after_tiny :
    signedBase - (∑ a, certifiedForm a) - Jfail fixed / divisor ≤ tierSigned true :=
  (sub_le_sub (sub_le_comm.mp four_prices) le_rfl).trans passed_price

#print axioms plain_partition
#print axioms plain_energy
#print axioms checked_energy
#print axioms physical_failure_total
#print axioms fail_nonnegative
#print axioms prices_after_tiny
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §12.4. A lower bound for the
actual cumulative drop table. No input monotonicity assumption. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

open RoughPrice (physical outer units dropAt auxCost)
open RoughWitness (priceNumerator)
attribute [local irreducible] priceNumerator

theorem unit_step (j : ℕ) (h : j < 1446) : units j = dropAt j + units (j+1) := by
  have hj : j ∈ (range 1446).filter (j ≤ ·) := mem_filter.mpr ⟨mem_range.mpr h,le_rfl⟩
  have he : ((range 1446).filter (j ≤ ·)).erase j = (range 1446).filter (j+1 ≤ ·) := by
    ext a
    simp only [mem_erase,mem_filter,mem_range]
    omega
  rw [units,units,←add_sum_erase _ _ hj,he]

private theorem positive_drop (v w : ℤ) (u : ℕ) (h : w ≤ u) :
    v ≤ (((v-w).toNat + u : ℕ) : ℤ) := by omega
private theorem final_drop (v : ℤ) (u : ℕ) :
    v ≤ (((v-1).toNat + 1 + u : ℕ) : ℤ) := by omega

theorem units_ge (j : ℕ) (h : j < 1446) : priceNumerator ⟨j,h⟩ ≤ (units j : ℤ) := by
  let T := fun k : ℕ => ∀ g : k < 1446, priceNumerator ⟨k,g⟩ ≤ (units k : ℤ)
  have hs (k : ℕ) (hk : k < 1446) (ih : T (k+1)) : T k := by
    intro g
    rw [unit_step k hk,dropAt,dite_eq_left hk]
    by_cases he : k+1 < 1446
    · rw [dite_eq_left he]
      exact positive_drop _ _ _ (ih he)
    rw [dite_eq_right he]
    exact final_drop _ _
  have hl : T 1446 := fun h => (lt_irrefl _ h).elim
  exact Nat.decreasingInduction (motive:=fun k _ => T k) hs hl h.le h

theorem outer_price_ge {j v : ℕ} (hj : j < 1446) (hv : 0 < v)
    (hp : (v:ℤ) ≤ priceNumerator ⟨j,hj⟩) :
    -(auxCost * 2^28) / (v:ℝ) ≤ outer j := by
  have he : (v:ℝ) ≤ units j := by exact_mod_cast (hp.trans (units_ge j hj))
  rw [outer,neg_div,neg_div,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by norm_num [auxCost]) (by positivity) he

#print axioms unit_step
#print axioms units_ge
#print axioms outer_price_ge
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §12.4. At most one frozen price
is required on each of the two possible negative rows. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

open RoughPrice (physical outer auxCost)
open RoughWitness (priceNumerator)
attribute [local irreducible] outer

theorem early_zero (p : Row) {y : ℕ} (hy : y < 1277) : blockNeg p y = 0 := by
  have hu : 20*(y+36) ≤ 26248 := by omega
  have he : 0 ≤ physical (20*(y+36)) := by
    rw [physical,ite_eq_left hu]
    exact (RoughPrice.inner_range _).1.le
  rw [blockNeg,max_eq_left (neg_nonpos.mpr he),zero_mul]

theorem late_zero (p : Row) {y : ℕ} (hy : 1421 < y + cutD p) : blockNeg p y = 0 := by
  rw [blockNeg,shellWidth,show 1422-y-cutD p=0 by omega,Nat.cast_zero,mul_zero,mul_zero]

theorem negMax_zero {p : Row} (hd : 145 ≤ cutD p) : negMax p = 0 := by
  apply le_antisymm _ (negMax_nonneg _)
  apply Finset.sup'_le (s:=range 1422) ⟨0,mem_range.mpr (by decide)⟩ (blockNeg p)
  intro y _
  by_cases h : y < 1277
  · exact (early_zero p h).le
  exact (late_zero p (by omega)).le

theorem negMax_0 : negMax 0 = 0 := negMax_zero (by decide)
theorem negMax_1 : negMax 1 = 0 := negMax_zero (by decide)

theorem span_upper (p : Row) {y : ℕ} (hy : 1277 ≤ y) :
    shellWidth p y ≤ step * ((145 - cutD p : ℕ):ℝ) := by
  rw [shellWidth]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast
    (show 1422-y-cutD p ≤ 145-cutD p by omega)) step_pos.le

theorem negMax_endpoint (p : Row) {j v : ℕ} (hj : j < 1446) (hv : 0 < v)
    (hp : (v:ℤ) ≤ priceNumerator ⟨j,hj⟩)
    (he : physical (20*(1421-cutD p+36)) = outer j) :
    negMax p ≤ auxCost * 2^28 / (v:ℝ) * (step * ((145-cutD p:ℕ):ℝ)) := by
  have hu : 0 ≤ auxCost * 2^28 / (v:ℝ) := by unfold auxCost; positivity
  have hr := mul_nonneg hu (mul_nonneg step_pos.le (Nat.cast_nonneg (145 - cutD p)))
  apply Finset.sup'_le (s:=range 1422) ⟨0,mem_range.mpr (by decide)⟩ (blockNeg p)
  intro y _
  by_cases hl : y < 1277
  · rw [early_zero _ hl]
    exact hr
  by_cases hh : 1421 < y + cutD p
  · rw [late_zero _ hh]
    exact hr
  have hpm := RoughPrice.physical_dec
    (show 20*(y+36) ≤ 20*(1421-cutD p+36) by omega) (by omega)
  rw [he] at hpm
  have h := (outer_price_ge hj hv hp).trans hpm
  rw [neg_div] at h
  exact mul_le_mul (max_le hu (neg_le.mp h)) (span_upper p (le_of_not_gt hl))
    (width_nonneg p y) hu

#print axioms early_zero
#print axioms late_zero
#print axioms negMax_zero
#print axioms negMax_0
#print axioms negMax_1
#print axioms span_upper
#print axioms negMax_endpoint
end
end PrimeGap37.Helmert.SmallGram

end

section



/-! target168_helmcert_smalltail.md §12.4 and target168_rough_book.json.
Four physical price rows in the original 10^-12 tick units. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

open RoughPrice (physical outer auxCost)
open RoughWitness (priceNumerator)
open RoughBook (ticks upperFee)
def digitPair : Prop :=
  (1459964669:ℤ) ≤ priceNumerator ⟨545,by decide⟩ ∧
  (83825099:ℤ) ≤ priceNumerator ⟨995,by decide⟩
def Iend : Row → ℕ := ![30783605,11010848,2778400,1616979]
def Jend : Row → ℕ := ![9901023,3066722,600084,258039]
def Kend : Row → ℕ := ![44924221,19812909,7524462,6106125]
def Tend : Row → ℕ := ![0,8088233,10310009328,391027661941]
def tableReceipt : Prop := ∀ a : Row,
  tableI a ≤ ticks (Iend a) ∧ tableJ a ≤ ticks (Jend a) ∧ tableK a ≤ ticks (Kend a)
def receiptFee (a : Row) :=
  upperFee (maxLive a) (Iend a) (Jend a) (Kend a) (Tend a)
attribute [local irreducible] outer priceNumerator

theorem negMax_2 (hp : digitPair) : negMax 2 ≤ ticks (Tend 2) := by
  have he : physical (20*(1421-cutD 2+36)) = outer 545 := by
    rw [physical,ite_eq_right (by decide),
      show (20*(1421-cutD 2+36)-26249)/2=545 by decide]
  refine (negMax_endpoint 2 (v:=1459964669) (j:=545) (by decide) (by decide) hp.1 he).trans ?_
  norm_num [auxCost,step,cutD,ticks,Tend]

theorem negMax_3 (hp : digitPair) : negMax 3 ≤ ticks (Tend 3) := by
  have he : physical (20*(1421-cutD 3+36)) = outer 995 := by
    rw [physical,ite_eq_right (by decide),
      show (20*(1421-cutD 3+36)-26249)/2=995 by decide]
  refine (negMax_endpoint 3 (v:=83825099) (j:=995) (by decide) (by decide) hp.2 he).trans ?_
  norm_num [auxCost,step,cutD,ticks,Tend]

theorem negMax_ticks (hp : digitPair) (p : Row) : negMax p ≤ ticks (Tend p) := by
  fin_cases p
  · change negMax 0 ≤ ticks (Tend 0)
    rw [negMax_0]
    norm_num [ticks,Tend]
  · change negMax 1 ≤ ticks (Tend 1)
    rw [negMax_1]
    norm_num [ticks,Tend]
  · exact negMax_2 hp
  exact negMax_3 hp

#print axioms negMax_2
#print axioms negMax_3
#print axioms negMax_ticks
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_rough_book.json. Direct transfer to the four existing
receipts. The three finite Gram comparisons per row remain explicit. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

open RoughBook (ticks upperFee fee47000 fee33000 fee18000 fee9000 denom)
open GateAuditFailures (Jfail)
def upperCuts := fee47000 + fee33000 + fee18000 + fee9000
attribute [local irreducible] tableI tableJ tableK

theorem tick_nonneg (n : ℕ) : 0 ≤ ticks n := by unfold ticks; positivity

theorem receipt_fee (hd : digitPair) (ht : tableReceipt) (a : Row) :
    certifiedForm a ≤ receiptFee a := by
  obtain ⟨hi,hj,hk⟩ := ht a
  have hI := (I_nonneg a).trans (Icut_paid a)
  have hK := (K_nonneg a).trans (Kcut_paid a)
  have hm := Nat.cast_nonneg (α:=ℝ) (maxLive a)
  have hx := mul_le_mul_of_nonneg_left hi hm
  have hs := Real.sqrt_le_sqrt (mul_le_mul hx hk hK
    (mul_nonneg hm (tick_nonneg _)))
  have hv := mul_le_mul (negMax_ticks hd a) hx (mul_nonneg hm hI) (tick_nonneg _)
  unfold certifiedForm receiptFee upperFee
  linarith only [hj,hs,hv]

theorem receipt_sum : (∑ a : Row, receiptFee a) = upperCuts := by
  have he (f : Row → ℝ) : (∑ a, f a) = f 0 + (f 1 + (f 2 + f 3)) := by
    simp [Row,Fin.sum_univ_succ]
  rw [he,upperCuts,add_assoc,add_assoc]
  rfl

theorem charges_book (hd : digitPair) (ht : tableReceipt) :
    signedBase - signedSharp ≤ upperCuts :=
  four_prices.trans ((sum_le_sum fun a _ => receipt_fee hd ht a).trans_eq receipt_sum)

theorem checked_book (hd : digitPair) (ht : tableReceipt) :
    signedBase - upperCuts - Jfail fixed / divisor ≤ tierSigned true :=
  (sub_le_sub (sub_le_comm.mp (charges_book hd ht)) le_rfl).trans passed_price

theorem test_book (hD : D ≤ denom) (check : Bool) :
    tierTotal check ≤ 37 * 0.2916 * denom :=
  (checked_energy check).trans (mul_le_mul_of_nonneg_left hD (by norm_num))

theorem charge_number : upperCuts ≤ ticks 390029886 := by
  have h := add_le_add (add_le_add (add_le_add RoughBook.fee47000_le
    RoughBook.fee33000_le) RoughBook.fee18000_le) RoughBook.fee9000_le
  exact h.trans (by norm_num [ticks])

#print axioms tick_nonneg
#print axioms receipt_fee
#print axioms receipt_sum
#print axioms charges_book
#print axioms checked_book
#print axioms test_book
#print axioms charge_number
end
end PrimeGap37.Helmert.SmallGram

end

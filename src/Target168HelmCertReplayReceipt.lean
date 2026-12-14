import Target168HelmCertReplayRegularity

section


/-! target168_helmcert_audit.md §14. F keeps the five caps, G keeps
those caps and all 98 original tests, and D is the true deleted part. -/
open Finset MeasureTheory
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.Receipt
noncomputable section
open Bridge (Tables)
open Sample (Field)
open BandTest (Mask capIndex projected cells accept)
open PrimeGap37.Helmert.Partition (exactMask values physicalLaw)

def caps (m : Mask) : Mask
  | .inl _ => True
  | .inr j => m (.inr j)
def F (U : Field) : ℝ := projected (cells (values U)) (caps (exactMask U))
def G (U : Field) : ℝ := projected (cells (values U)) (exactMask U)
def D (U : Field) : ℝ := F U - G U
def retained : Set Field := {U | accept (exactMask U)}
def delta (t : Tables) (U : Field) : ℝ := RealCell.lifted t (values U)
def original : ℝ := ∫ U, F U ^ 2 ∂physicalLaw
def after : ℝ := ∫ U, G U ^ 2 ∂physicalLaw
def deletion : ℝ := ∫ U, D U ^ 2 ∂physicalLaw

attribute [local irreducible] F3.factor F3.polynomial RealCell.lifted

theorem retained_meas : MeasurableSet retained := by
  have ha : Measurable accept := measurable_of_countable _
  exact (ha.comp Partition.exactMask_meas).setOf

theorem G_eq (U : Field) : G U = if U ∈ retained then F U else 0 := by
  have hc : accept (caps (exactMask U)) := fun _ => trivial
  change _ = if accept (exactMask U) then F U else 0
  simp only [G,F,projected,ite_eq_left hc,caps]
  split <;> rfl

theorem D_eq (U : Field) : D U = if U ∈ retained then 0 else F U := by
  rw [D,G_eq]
  split <;> simp

theorem F_sq (U : Field) : F U ^ 2 = G U ^ 2 + D U ^ 2 := by
  rw [G_eq,D_eq]
  split <;> simp

theorem mother_point (t : Tables) (U : Field) :
    Partition.mother t U = (G U - delta t U)^2 := rfl

attribute [local irreducible] BandTest.projected
theorem F_meas : Measurable F := by
  have hm : Measurable caps := measurable_of_countable _
  exact Partition.projected_meas.comp ((Partition.cells_meas.comp Partition.values_meas).prodMk
    (hm.comp Partition.exactMask_meas))

theorem G_meas : Measurable G :=
  Partition.projected_meas.comp ((Partition.cells_meas.comp Partition.values_meas).prodMk
    Partition.exactMask_meas)

theorem D_meas : Measurable D := F_meas.sub G_meas

theorem delta_meas (t : Tables) : Measurable (delta t) :=
  (Mass.lifted_meas t).comp Partition.values_meas

theorem F_bound (U : Field) : |F U| ≤ Ordinary.oldBound := BandTest.projected_bound _ _
theorem G_bound (U : Field) : |G U| ≤ Ordinary.oldBound := BandTest.projected_bound _ _
theorem D_bound (U : Field) : |D U| ≤ Ordinary.oldBound := by
  rw [D_eq]
  split
  · rw [abs_zero]
    exact Ordinary.old_nonneg
  exact F_bound U

theorem F_int : Integrable F physicalLaw :=
  Integrable.of_bound F_meas.aestronglyMeasurable Ordinary.oldBound
    (.of_forall fun U => (Real.norm_eq_abs _).trans_le (F_bound U))

theorem G_int : Integrable G physicalLaw :=
  Integrable.of_bound G_meas.aestronglyMeasurable Ordinary.oldBound
    (.of_forall fun U => (Real.norm_eq_abs _).trans_le (G_bound U))

theorem D_int : Integrable D physicalLaw := F_int.sub G_int

theorem F_sq_int : Integrable (fun U => F U^2) physicalLaw := by
  refine Integrable.of_bound (F_meas.pow_const 2).aestronglyMeasurable (Ordinary.oldBound^2)
    (.of_forall fun U => ?_)
  rw [norm_pow,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (F_bound U) _

theorem G_sq_int : Integrable (fun U => G U^2) physicalLaw := by
  refine Integrable.of_bound (G_meas.pow_const 2).aestronglyMeasurable (Ordinary.oldBound^2)
    (.of_forall fun U => ?_)
  rw [norm_pow,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (G_bound U) _

theorem D_sq_int : Integrable (fun U => D U^2) physicalLaw := by
  refine Integrable.of_bound (D_meas.pow_const 2).aestronglyMeasurable (Ordinary.oldBound^2)
    (.of_forall fun U => ?_)
  rw [norm_pow,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (D_bound U) _

theorem split_original : original = after + deletion := by
  unfold original after deletion
  simp_rw [F_sq]
  exact integral_add G_sq_int D_sq_int

theorem cap_mask_eq {Ω : Sample.World} {S : Finset Sample.Index}
    (hs : Sample.valid Ω S) (hu : Partition.supported (Sample.draw Ω)) (j : Fin 5) :
    caps (exactMask (Sample.draw Ω)) (.inr j) ↔
      ∀ q ∈ Sample.marks Ω S, q ≤ BandTest.cap j := by
  rw [caps,Partition.exactMask_eq hs hu,BandTest.passes_cap]

#print axioms retained_meas
#print axioms G_eq
#print axioms D_eq
#print axioms F_sq
#print axioms mother_point
#print axioms F_meas
#print axioms G_meas
#print axioms D_meas
#print axioms delta_meas
#print axioms F_bound
#print axioms G_bound
#print axioms D_bound
#print axioms F_int
#print axioms G_int
#print axioms D_int
#print axioms F_sq_int
#print axioms G_sq_int
#print axioms D_sq_int
#print axioms split_original
#print axioms cap_mask_eq
end
end PrimeGap37.Helmert.Receipt

end

section


/-! target168_helmcert_audit.md §14. The real 37-owner cells all have
mass h^37 under the physical law on the support of the correction. -/
open Finset MeasureTheory PrimeGap186
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.Receipt
noncomputable section
open Box (Owner)
open Bridge (Tables h h_pos correction)
open Extra (Wide)
open Sample (Field)
open RealCell (Slot cell box)
open PrimeGap37.Helmert.Partition (values physicalLaw)
open Mass (cap scale)

def event (x : Wide) : Set Field := values ⁻¹' box x
def slice (j : Slot) : Set (FiniteMeasure ℝ) := {c | (c.mass:ℝ) ∈ cell j}

theorem event_meas (x : Wide) : MeasurableSet (event x) :=
  (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ico)).preimage
    Partition.values_meas

theorem event_pi (x : Wide) : event x = Set.pi Set.univ (fun i => slice (x i)) := rfl

theorem cell_sub (j : Slot) : cell j ⊆ Set.Ico (0:ℝ) cap := by
  intro a ha
  have hu : ((j.val:ℝ)+1) ≤ 5904 := by exact_mod_cast j.isLt
  exact ⟨(mul_nonneg (Nat.cast_nonneg _) h_pos.le).trans ha.1,
    (ha.2.trans_le (mul_le_mul_of_nonneg_right hu h_pos.le)).trans Mass.cap_large⟩

theorem slice_mass (j : Slot) :
    (scale • fragmentLaw cap) (slice j) = ENNReal.ofReal h := by
  have he := congrArg (fun μ : Measure ℝ => μ (cell j)) Mass.ev_volume
  have hm : MeasurableSet (cell j) := measurableSet_Ico
  change ((Mass.nu.map Mass.ev).restrict (Set.Ico 0 cap)) (cell j) =
    (volume.restrict (Set.Ico (0:ℝ) cap)) (cell j) at he
  rw [Measure.restrict_apply hm,Measure.restrict_apply hm,Set.inter_eq_self_of_subset_left
    (cell_sub j),Mass.ev_push,Measure.smul_apply,Measure.map_apply Partition.axisMass_meas hm] at he
  refine he.trans ?_
  rw [cell,Real.volume_Ico]
  congr 1
  ring

theorem event_mass (x : Wide) : physicalLaw (event x) = ENNReal.ofReal h ^ 37 := by
  let : IsProbabilityMeasure (fragmentLaw cap) := fragmentLaw_isProbabilityMeasure cap
  let : IsFiniteMeasure (scale • fragmentLaw cap) :=
    (fragmentLaw cap).smul_finite (show scale ≠ ∞ from ENNReal.ofReal_ne_top)
  rw [event_pi,physicalLaw,Measure.pi_pi]
  simp only [slice_mass,prod_const,card_univ,Fintype.card_fin]

theorem event_real (x : Wide) : physicalLaw.real (event x) = h^37 := by
  rw [Measure.real,event_mass,ENNReal.toReal_pow,ENNReal.toReal_ofReal h_pos.le]

theorem event_cells {x : Wide} {U : Field} (hx : U ∈ event x) :
    BandTest.cells (values U) = fun i => (x i).val :=
  funext fun i => (Partition.cell_iff i (U i).mass.coe_nonneg (x i)).mp (hx i (Set.mem_univ i))

theorem event_unique {x y : Wide} {U : Field} (hx : U ∈ event x) (hy : U ∈ event y) :
    x = y := RealCell.box_unique hx hy

theorem delta_eq (t : Tables) (U : Field) :
    delta t U = ∑ x : Wide, (event x).indicator (fun _ => correction t x) U := by
  unfold delta RealCell.lifted
  refine sum_congr rfl fun x _ => ?_
  by_cases he : U ∈ event x
  · rw [Set.indicator_of_mem he,Set.indicator_of_mem (show values U ∈ box x from he)]
  rw [Set.indicator_of_notMem he,Set.indicator_of_notMem
    (show values U ∉ box x from he)]

theorem delta_sq (t : Tables) (U : Field) : delta t U ^ 2 =
    ∑ x : Wide, (event x).indicator (fun _ => correction t x ^ 2) U := by
  by_cases he : ∃ x : Wide, U ∈ event x
  · obtain ⟨x,hx⟩ := he
    rw [delta,RealCell.on_box t (show values U ∈ box x from hx),sum_eq_single x]
    · rw [Set.indicator_of_mem hx]
    · exact fun y _ hy => Set.indicator_of_notMem (fun e => hy (event_unique e hx)) _
    · simp
  have hn := not_exists.mp he
  rw [delta,RealCell.outside t (show ∀ x, values U ∉ box x from hn),zero_pow (by decide : 2 ≠ 0)]
  exact (sum_eq_zero fun x _ => Set.indicator_of_notMem (hn x) _).symm

theorem delta_sq_int (t : Tables) : Integrable (fun U => delta t U ^ 2) physicalLaw := by
  simp_rw [delta_sq]
  exact integrable_finsetSum _ (fun x _ => (integrable_const _).indicator (event_meas x))

theorem delta_energy (t : Tables) :
    (∫ U, delta t U ^ 2 ∂physicalLaw) =
      1.00634458^2 * ∑ x : Wide, Bridge.Y t x ^ 2 +
      0.92161016^2 * ∑ x : Wide, Bridge.X t x ^ 2 := by
  refine Eq.trans ?_ (Bridge.energy t)
  simp_rw [delta_sq]
  rw [integral_finsetSum univ (fun x _ => (integrable_const (μ:=physicalLaw) ((correction t x)^2)).indicator (event_meas x))]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_indicator_const _ (event_meas x),event_real,smul_eq_mul]

#print axioms event_meas
#print axioms event_pi
#print axioms cell_sub
#print axioms slice_mass
#print axioms event_mass
#print axioms event_real
#print axioms event_cells
#print axioms event_unique
#print axioms delta_eq
#print axioms delta_sq
#print axioms delta_sq_int
#print axioms delta_energy
end
end PrimeGap37.Helmert.Receipt

end

section


/-! target168_helmcert_audit.md §14. The mixed integral on the original
measure has exactly one inverse cell volume, including high labels on
low physical cells. -/
open Finset MeasureTheory
open scoped Classical
namespace PrimeGap37.Helmert.Receipt
noncomputable section
open Bridge (Tables correction Y X)
open Extra (Wide)
open Sample (Field)
open PrimeGap37.Helmert.Partition (physicalLaw)

def originalCell (x : Wide) := (∫ U in event x, F U ∂physicalLaw) / Bridge.volume
def deletedCell (x : Wide) := (∫ U in event x, D U ∂physicalLaw) / Bridge.volume
def retainedCell (x : Wide) := (∫ U in event x, G U ∂physicalLaw) / Bridge.volume

def mixY (t : Tables) := ∑ x, originalCell x * Y t x
def mixX (t : Tables) := ∑ x, originalCell x * X t x
def lostY (t : Tables) := ∑ x, deletedCell x * Y t x
def lostX (t : Tables) := ∑ x, deletedCell x * X t x
def energyY (t : Tables) := ∑ x, (Y t x)^2
def energyX (t : Tables) := ∑ x, (X t x)^2

theorem retained_eq (x : Wide) : retainedCell x = originalCell x - deletedCell x := by
  have e : ∫ U in event x, D U ∂physicalLaw = (∫ U in event x, F U ∂physicalLaw) -
      ∫ U in event x, G U ∂physicalLaw :=
    integral_sub F_int.restrict G_int.restrict
  rw [retainedCell,originalCell,deletedCell,e]
  ring

theorem mixed_point (t : Tables) (U : Field) : G U * delta t U =
    ∑ x, (event x).indicator (fun V => G V * correction t x) U := by
  rw [delta_eq,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases he : U ∈ event x
  · rw [Set.indicator_of_mem he,Set.indicator_of_mem he]
  rw [Set.indicator_of_notMem he,Set.indicator_of_notMem he,mul_zero]

theorem mixed_int (t : Tables) : Integrable (fun U => G U * delta t U) physicalLaw := by
  simp_rw [mixed_point]
  exact integrable_finsetSum _ fun x _ => (G_int.mul_const (correction t x)).indicator (event_meas x)

theorem mixed_integral (t : Tables) :
    (∫ U, G U * delta t U ∂physicalLaw) =
      1.00634458 * (mixY t - lostY t) + 0.92161016 * (mixX t - lostX t) := by
  simp_rw [mixed_point]
  rw [integral_finsetSum univ (fun x _ => (G_int.mul_const (correction t x)).indicator (event_meas x)),
    mixY,lostY,mixX,lostX,←sum_sub_distrib,←sum_sub_distrib,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_indicator (event_meas x),integral_mul_const,correction,
      ←sub_mul,←sub_mul,←retained_eq,retainedCell]
  ring

theorem square_integral (t : Tables) :
    Partition.integral t = after - 2*(∫ U, G U * delta t U ∂physicalLaw) +
      ∫ U, delta t U ^ 2 ∂physicalLaw := by
  have he (U : Field) : Partition.mother t U =
      G U^2 - 2*(G U * delta t U) + delta t U^2 := by rw [mother_point]; ring
  unfold Partition.integral
  simp_rw [he]
  have hg := (mixed_int t).const_mul (2:ℝ)
  rw [integral_add (G_sq_int.sub' hg) (delta_sq_int t),integral_sub G_sq_int hg,
    integral_const_mul,after]

theorem credit_eq (t : Tables) :
    after - Partition.integral t =
      2*1.00634458*(mixY t - lostY t) - 1.00634458^2*energyY t +
      2*0.92161016*(mixX t - lostX t) - 0.92161016^2*energyX t := by
  rw [square_integral,mixed_integral,delta_energy,energyY,energyX]
  ring

theorem original_eq (t : Tables) :
    original - Partition.integral t = deletion + (after - Partition.integral t) := by
  rw [split_original]
  ring

#print axioms retained_eq
#print axioms mixed_point
#print axioms mixed_int
#print axioms mixed_integral
#print axioms square_integral
#print axioms credit_eq
#print axioms original_eq
end
end PrimeGap37.Helmert.Receipt

end

section


/-! target168_helmcert_audit.md §14.1. Orthogonal cell averaging of the
fixed F3. Its norm never needs F3 to vanish outside the 5904 box. -/
open Finset MeasureTheory
open scoped Classical
namespace PrimeGap37.Helmert.Receipt
noncomputable section
open Extra (Wide)
open Sample (Field)
open PrimeGap37.Helmert.Partition (physicalLaw)

theorem originalCell_sq (x : Wide) :
    (originalCell x)^2 ≤ ∫ U in event x, (F U)^2 ∂physicalLaw := by
  let a := originalCell x / Bridge.volume
  have he : 0 ≤ ∫ U in event x, ((F U)^2 - (2*a)*(F U) + a^2) ∂physicalLaw := by
    refine integral_nonneg fun U => ?_
    exact le_trans (sq_nonneg (F U - a)) (le_of_eq (by ring))
  have hi := F_sq_int.restrict (s:=event x)
  have hj := (F_int.restrict (s:=event x)).const_mul (2*a)
  rw [integral_add (hi.sub' hj) (integrable_const (a^2)),integral_sub hi hj,integral_const_mul,
    integral_const,measureReal_restrict_apply_univ,event_real,smul_eq_mul,←Bridge.volume_sq] at he
  have hv := Bridge.volume_pos.ne'
  have hu : ∫ U in event x, F U ∂physicalLaw = originalCell x * Bridge.volume :=
    (div_mul_cancel₀ _ hv).symm
  rw [hu] at he
  have e : 2*a*(originalCell x*Bridge.volume) = 2*(originalCell x)^2 := by
    unfold a
    field_simp
  have e' : Bridge.volume^2 * a^2 = (originalCell x)^2 := by
    rw [←mul_pow]
    unfold a
    rw [mul_div_cancel₀ _ hv]
  rw [e,e'] at he
  linarith

theorem events_le (U : Field) :
    (∑ x : Wide, (event x).indicator (fun V => (F V)^2) U) ≤ (F U)^2 := by
  by_cases he : ∃ x, U ∈ event x
  · obtain ⟨x,hx⟩ := he
    rw [sum_eq_single x]
    · rw [Set.indicator_of_mem hx]
    · exact fun y _ hy => Set.indicator_of_notMem (fun e => hy (event_unique e hx)) _
    · simp
  have hn := not_exists.mp he
  rw [sum_eq_zero fun x _ => Set.indicator_of_notMem (hn x) _]
  exact sq_nonneg _

theorem originalCell_norm : ∑ x, (originalCell x)^2 ≤ original := by
  have he := integral_mono (integrable_finsetSum univ
    (fun x _ => F_sq_int.indicator (event_meas x))) F_sq_int events_le
  rw [integral_finsetSum univ (fun x _ => F_sq_int.indicator (event_meas x))] at he
  refine le_trans (sum_le_sum (fun x _ => originalCell_sq x)) (le_trans ?_ he)
  exact le_of_eq (sum_congr rfl (fun x _ => (integral_indicator (event_meas x)).symm))

#print axioms originalCell_sq
#print axioms events_le
#print axioms originalCell_norm
end
end PrimeGap37.Helmert.Receipt

end

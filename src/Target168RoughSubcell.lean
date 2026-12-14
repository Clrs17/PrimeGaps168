import Target168HelmCertReplayJoint


/-! target168_rough_dice.md §1. The forty equal subdivisions of each actual
    unmarked cell on SmallTail.law cap, before any projection. -/
open MeasureTheory PrimeGap186 Finset Function
open scoped ENNReal Classical
noncomputable section
namespace PrimeGap37.RoughDice
open Helmert.SmallTail
abbrev Face := Fin 40
def cut (j a : ℕ) := (j:ℝ)*step + (a:ℝ)/200000
def piece (j : ℕ) (d : Face) := Set.Ico (cut j d.val) (cut j (d.val+1))
def event (j : ℕ) (d : Face) := length ⁻¹' piece j d
def weight (j : ℕ) (d : Face) := (law cap).real (event j d)
def whole (j : ℕ) := (law cap).real (boxAt j)

theorem cut_zero (j : ℕ) : cut j 0 = (j:ℝ)*step := by simp [cut]
theorem cut_last (j : ℕ) : cut j 40 = ((j:ℝ)+1)*step := by
  norm_num [cut,step]
  ring
theorem cut_nonneg (j a : ℕ) : 0 ≤ cut j a := by
  unfold cut
  have := step_pos
  positivity
theorem cut_mono (j : ℕ) : Monotone (cut j) := by
  intro a b h
  exact add_le_add_right (div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)) _

theorem event_meas (j : ℕ) (d : Face) : MeasurableSet (event j d) :=
  measurableSet_Ico.preimage length_meas

theorem event_all (j : ℕ) : (⋃ d, event j d) = boxAt j := by
  ext X
  change (X ∈ ⋃ d, event j d) ↔ length X ∈ cell j
  rw [Set.mem_iUnion, cell, ←cut_zero, ←cut_last]
  constructor
  · rintro ⟨d,hd⟩
    change length X ∈ piece j d at hd
    exact ⟨(cut_mono j (Nat.zero_le _)).trans hd.1,
      hd.2.trans_le (cut_mono j d.isLt)⟩
  intro h
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (Ico_subset_biUnion_Ico 40 (cut j) h)
  obtain ⟨hi,hx⟩ := Set.mem_iUnion.mp ha
  exact ⟨⟨a,mem_range.mp hi⟩,hx⟩

theorem separated (j : ℕ) {a b : Face} (h : a < b) : Disjoint (event j a) (event j b) := by
  apply Set.disjoint_left.mpr
  intro X ha hb
  change length X ∈ piece j a at ha
  change length X ∈ piece j b at hb
  exact ha.2.not_ge ((cut_mono j (show a.val+1 ≤ b.val from h)).trans hb.1)

theorem events_disjoint (j : ℕ) : Pairwise (Disjoint on event j) := by
  intro i k h
  exact (lt_or_gt_of_ne h).elim (separated j) (fun g => (separated j g).symm)

theorem weight_total (j : ℕ) : (∑ d, weight j d) = whole j := by
  unfold weight whole
  rw [←event_all,measureReal_iUnion_fintype (events_disjoint j) (event_meas j)]

theorem event_mass (j : ℕ) (d : Face) :
    law cap (event j d) = ∫⁻ t in piece j d, profile cap t ∂volume := by
  have h : piece j d ⊆ Set.Ici 0 := fun _ hx => (cut_nonneg ..).trans hx.1
  rw [event,←Measure.map_apply length_meas (show MeasurableSet (piece j d) from measurableSet_Ico),
    cap_mass cap_pos,withDensity_apply _ (show MeasurableSet (piece j d) from measurableSet_Ico),
    Measure.restrict_restrict_of_subset h]

theorem piece_volume (j : ℕ) (d : Face) :
    volume (piece j d) = ENNReal.ofReal (1/200000) := by
  rw [piece, Real.volume_Ico]
  apply congrArg ENNReal.ofReal
  simp only [cut,Nat.cast_add,Nat.cast_one]
  ring

theorem decreasing {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) : profile cap v ≤ profile cap u :=
  ENNReal.ofReal_le_ofReal (dickmanRho_analytic.2.2.2.2.2.2.1
    (div_nonneg hu cap_pos.le) (div_nonneg (hu.trans hv) cap_pos.le)
    (div_le_div_of_nonneg_right hv cap_pos.le))

theorem weight_nonneg (j : ℕ) (a : Face) : 0 ≤ weight j a := measureReal_nonneg
theorem whole_nonneg (j : ℕ) : 0 ≤ whole j := measureReal_nonneg

theorem weight_anti (j : ℕ) : Antitone (weight j) := by
  intro a b h
  rcases h.eq_or_lt with rfl | hab
  · exact le_rfl
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [event_mass,event_mass]
  let t := cut j b.val
  calc
    _ ≤ ∫⁻ _ in piece j b, profile cap t ∂volume :=
      setLIntegral_mono' measurableSet_Ico (fun _ hx => decreasing (cut_nonneg _ _) hx.1)
    _ = ∫⁻ _ in piece j a, profile cap t ∂volume := by
      rw [setLIntegral_const,setLIntegral_const,piece_volume,piece_volume]
    _ ≤ _ := setLIntegral_mono' measurableSet_Ico (fun _ hx => decreasing
      ((cut_nonneg ..).trans hx.1)
      (hx.2.le.trans (cut_mono j (show a.val+1 ≤ b.val from hab))))

#print axioms cut_zero
#print axioms cut_last
#print axioms cut_nonneg
#print axioms cut_mono
#print axioms event_meas
#print axioms event_all
#print axioms separated
#print axioms events_disjoint
#print axioms weight_total
#print axioms event_mass
#print axioms piece_volume
#print axioms decreasing
#print axioms weight_nonneg
#print axioms whole_nonneg
#print axioms weight_anti
end PrimeGap37.RoughDice
end

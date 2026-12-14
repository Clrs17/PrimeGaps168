import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k14_n07_000 : intRows 7 := ![![400000,400000,400000,400000,400000,400000,400000],![354928,407512,407512,407512,407512,407512,407512],![381220,381220,407512,407512,407512,407512,407512],![389984,389984,389984,407512,407512,407512,407512],![394366,394366,394366,394366,407512,407512,407512],![394366,394366,394366,394366,394366,414085,414085],![394366,394366,394366,394366,394366,394366,433804]]

def a_k14_n07_000 : digs 7 := ![-230328000000000000,-230328000000000000,-230328000000000000,-230328000000000000,-230328000000000000,-230328000000000000,-230328000000000000]

def plan_k14_n07_000 : MidPlan 7 1 := (.node 1 6 .leaf .leaf)

theorem rows_k14_n07_000 : ∀ i, ∑ j, z_k14_n07_000 i j = 2800000 := by
  decide +kernel

theorem normalized_k14_n07_000 : normalized (scaleRows 2800000 z_k14_n07_000) :=
  normalized_of_rows (by decide) rows_k14_n07_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n07_000 : a_k14_n07_000 = fun i => ExtD.bitHeight 14 5214401853277568295361350912147455 7 7 2800000 (z_k14_n07_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n07_000 : wideNumer (10^18) plan_k14_n07_000 2800000 z_k14_n07_000 a_k14_n07_000 = some 44145097034794173597643009389537180254208000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n07_000 : Chopped (scaleRows 2800000 z_k14_n07_000) (scaleVec 16800000000000000 (fun i => ExtD.bitHeight 14 5214401853277568295361350912147455 7 7 2800000 (z_k14_n07_000 i))) ((44145097034794173597643009389537180254208000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 16800000000000000) := by
  rw [←height_k14_n07_000]
  exact run_wide (by decide) (by decide) evaluate_k14_n07_000

theorem price_k14_n07_000 (hdet : (fullMatrix (scaleRows 2800000 z_k14_n07_000)).det = (99097567995121287294921523200000:ℤ) / (2800000^7:ℤ)) :
    jac (scaleRows 2800000 z_k14_n07_000) * (normVol 6 * ((44145097034794173597643009389537180254208000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 16800000000000000)) ≤
      (395701476:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n07_000 hdet (by decide +kernel)

theorem sheet_k14_n07_000 (hf : FiniteKK 14 6) {D_k14_n07_000 : Set (cube 6)} (hmeas : MeasurableSet D_k14_n07_000)
    (hasc : D_k14_n07_000 ⊆ ascending 6) (hgeom : ∀ x ∈ D_k14_n07_000, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents7_2 ∧ ExtD.rankAt (zeta 14) (finish x) 7 ∧ readsCut 14 (finish x) (ExtD.rankFlag 7 7))
    (hdet : (fullMatrix (scaleRows 2800000 z_k14_n07_000)).det = (99097567995121287294921523200000:ℤ) / (2800000^7:ℤ)) :
    sheet 14 (shell (scaleRows 2800000 z_k14_n07_000) ∩ D_k14_n07_000) ≤ (395701476:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n07_000 2800000 z_k14_n07_000 (fun i => ExtD.bitHeight 14 5214401853277568295361350912147455 7 7 2800000 (z_k14_n07_000 i)) = some 44145097034794173597643009389537180254208000000000000000000000000 := by
    rw [←height_k14_n07_000]
    exact evaluate_k14_n07_000
  have htracks : tracks 14 D_k14_n07_000 (scaleRows 2800000 z_k14_n07_000) (scaleVec 16800000000000000 (fun i => ExtD.bitHeight 14 5214401853277568295361350912147455 7 7 2800000 (z_k14_n07_000 i))) := by
    exact ExtD.family7_tracks (k := 14) (T := 5214401853277568295361350912147455) (q := 7) (r := 7)
      (P := ExtD.parents7_2) (d := 2800000) (Z := z_k14_n07_000) (D := D_k14_n07_000)
      (by decide) (by decide) (by decide) ExtD.parents7_2_link
      (by decide) normalized_k14_n07_000 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 2800000) (e := 16800000000000000)
    (c := 44145097034794173597643009389537180254208000000000000000000000000) (A := fun i => ExtD.bitHeight 14 5214401853277568295361350912147455 7 7 2800000 (z_k14_n07_000 i)) (Z := z_k14_n07_000) (D := D_k14_n07_000) (t := plan_k14_n07_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n07_000 htracks
  exact hp.trans (price_k14_n07_000 hdet)

#print axioms rows_k14_n07_000

#print axioms normalized_k14_n07_000

#print axioms height_k14_n07_000

#print axioms evaluate_k14_n07_000

#print axioms chopped_k14_n07_000

#print axioms price_k14_n07_000

#print axioms sheet_k14_n07_000

set_option maxRecDepth 16384 in
theorem units_k14_n07 : 395701476 = rate 14 5 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k14_n07
    (hdet_k14_n07_000 : (fullMatrix (scaleRows 2800000 z_k14_n07_000)).det = (99097567995121287294921523200000:ℤ) / (2800000^7:ℤ)) :
    jac (scaleRows 2800000 z_k14_n07_000) * (normVol 6 * ((44145097034794173597643009389537180254208000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 16800000000000000)) ≤ (rate 14 5:ℝ) / 10^14 := by
  calc
    _ ≤ (395701476:ℝ) / 10^14 := price_k14_n07_000 hdet_k14_n07_000
    _ = _ := by rw [←units_k14_n07]; simp only [Nat.cast_ofNat]

#print axioms units_k14_n07

#print axioms price_group_k14_n07

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k14_n07
    (hf : FiniteKK 14 6)
    {D_k14_n07_000 : Set (cube 6)}
    (hmeas_k14_n07_000 : MeasurableSet D_k14_n07_000)
    (hasc_k14_n07_000 : D_k14_n07_000 ⊆ ascending 6)
    (hgeom_k14_n07_000 : ∀ x ∈ D_k14_n07_000, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents7_2 ∧ ExtD.rankAt (zeta 14) (finish x) 7 ∧ readsCut 14 (finish x) (ExtD.rankFlag 7 7))
    (hdet_k14_n07_000 : (fullMatrix (scaleRows 2800000 z_k14_n07_000)).det = (99097567995121287294921523200000:ℤ) / (2800000^7:ℤ)) :
    sheet 14 (shell (scaleRows 2800000 z_k14_n07_000) ∩ D_k14_n07_000) ≤ (rate 14 5:ℝ) / 10^14 := by
  calc
    _ ≤ (395701476:ℝ) / 10^14 := sheet_k14_n07_000 hf hmeas_k14_n07_000 hasc_k14_n07_000 hgeom_k14_n07_000 hdet_k14_n07_000
    _ = _ := by rw [←units_k14_n07]; simp only [Nat.cast_ofNat]

#print axioms sheet_group_k14_n07

end
end PrimeGap37.ExtM

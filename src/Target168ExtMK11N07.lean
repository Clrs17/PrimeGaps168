import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k11_n07_000 : intRows 7 := ![![3600000,3600000,3600000,3600000,3600000,3600000,3600000],![3595536,3600744,3600744,3600744,3600744,3600744,3600744],![3598140,3598140,3600744,3600744,3600744,3600744,3600744],![3599008,3599008,3599008,3600744,3600744,3600744,3600744],![3599442,3599442,3599442,3599442,3600744,3600744,3600744],![3599442,3599442,3599442,3599442,3599442,3601395,3601395],![3599442,3599442,3599442,3599442,3599442,3599442,3603348]]

def a_k11_n07_000 : digs 7 := ![10107720000000000000,10107720000000000000,10107720000000000000,10107720000000000000,10107720000000000000,10107720000000000000,10107720000000000000]

def plan_k11_n07_000 : MidPlan 7 1 := (.node 1 6 .leaf .leaf)

theorem rows_k11_n07_000 : ∀ i, ∑ j, z_k11_n07_000 i j = 25200000 := by
  decide +kernel

theorem normalized_k11_n07_000 : normalized (scaleRows 25200000 z_k11_n07_000) :=
  normalized_of_rows (by decide) rows_k11_n07_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n07_000 : a_k11_n07_000 = fun i => ExtD.bitHeight 11 5214401853277568295361350912147455 7 7 25200000 (z_k11_n07_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n07_000 : wideNumer (10^18) plan_k11_n07_000 25200000 z_k11_n07_000 a_k11_n07_000 = some 84811226144062426830698876992576414052812800000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n07_000 : Chopped (scaleRows 25200000 z_k11_n07_000) (scaleVec 151200000000000000 (fun i => ExtD.bitHeight 11 5214401853277568295361350912147455 7 7 25200000 (z_k11_n07_000 i))) ((84811226144062426830698876992576414052812800000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 151200000000000000) := by
  rw [←height_k11_n07_000]
  exact run_wide (by decide) (by decide) evaluate_k11_n07_000

theorem price_k11_n07_000 (hdet : (fullMatrix (scaleRows 25200000 z_k11_n07_000)).det = (841801399705586821939200000:ℤ) / (25200000^7:ℤ)) :
    jac (scaleRows 25200000 z_k11_n07_000) * (normVol 6 * ((84811226144062426830698876992576414052812800000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 151200000000000000)) ≤
      (1:ℝ) / 10^14 := by
  simpa only [Int.cast_ofNat, Nat.cast_one] using
    (parent_price (n := 6) (depth := 1) (P := (10^18 : ℤ)) (d := 25200000) (e := 151200000000000000) (c := 84811226144062426830698876992576414052812800000000000000000000000000) (detZ := 841801399705586821939200000) (Z := z_k11_n07_000) (units := 1) (by decide) (by decide) (by decide) normalized_k11_n07_000 hdet (by decide +kernel))

theorem sheet_k11_n07_000 (hf : FiniteKK 11 6) {D_k11_n07_000 : Set (cube 6)} (hmeas : MeasurableSet D_k11_n07_000)
    (hasc : D_k11_n07_000 ⊆ ascending 6) (hgeom : ∀ x ∈ D_k11_n07_000, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents7_2 ∧ ExtD.rankAt (zeta 11) (finish x) 7 ∧ readsCut 11 (finish x) (ExtD.rankFlag 7 7))
    (hdet : (fullMatrix (scaleRows 25200000 z_k11_n07_000)).det = (841801399705586821939200000:ℤ) / (25200000^7:ℤ)) :
    sheet 11 (shell (scaleRows 25200000 z_k11_n07_000) ∩ D_k11_n07_000) ≤ (1:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n07_000 25200000 z_k11_n07_000 (fun i => ExtD.bitHeight 11 5214401853277568295361350912147455 7 7 25200000 (z_k11_n07_000 i)) = some 84811226144062426830698876992576414052812800000000000000000000000000 := by
    rw [←height_k11_n07_000]
    exact evaluate_k11_n07_000
  have htracks : tracks 11 D_k11_n07_000 (scaleRows 25200000 z_k11_n07_000) (scaleVec 151200000000000000 (fun i => ExtD.bitHeight 11 5214401853277568295361350912147455 7 7 25200000 (z_k11_n07_000 i))) := by
    exact ExtD.family7_tracks (k := 11) (T := 5214401853277568295361350912147455) (q := 7) (r := 7)
      (P := ExtD.parents7_2) (d := 25200000) (Z := z_k11_n07_000) (D := D_k11_n07_000)
      (by decide) (by decide) (by decide) ExtD.parents7_2_link
      (by decide) normalized_k11_n07_000 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 25200000) (e := 151200000000000000)
    (c := 84811226144062426830698876992576414052812800000000000000000000000000) (A := fun i => ExtD.bitHeight 11 5214401853277568295361350912147455 7 7 25200000 (z_k11_n07_000 i)) (Z := z_k11_n07_000) (D := D_k11_n07_000) (t := plan_k11_n07_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n07_000 htracks
  exact hp.trans (price_k11_n07_000 hdet)

#print axioms rows_k11_n07_000

#print axioms normalized_k11_n07_000

#print axioms height_k11_n07_000

#print axioms evaluate_k11_n07_000

#print axioms chopped_k11_n07_000

#print axioms price_k11_n07_000

#print axioms sheet_k11_n07_000

set_option maxRecDepth 16384 in
theorem units_k11_n07 : 1 = rate 11 5 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k11_n07
    (hdet_k11_n07_000 : (fullMatrix (scaleRows 25200000 z_k11_n07_000)).det = (841801399705586821939200000:ℤ) / (25200000^7:ℤ)) :
    jac (scaleRows 25200000 z_k11_n07_000) * (normVol 6 * ((84811226144062426830698876992576414052812800000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 151200000000000000)) ≤ (rate 11 5:ℝ) / 10^14 := by
  calc
    _ ≤ (1:ℝ) / 10^14 := price_k11_n07_000 hdet_k11_n07_000
    _ = _ := by rw [←units_k11_n07]; simp only [Nat.cast_one]

#print axioms units_k11_n07

#print axioms price_group_k11_n07

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k11_n07
    (hf : FiniteKK 11 6)
    {D_k11_n07_000 : Set (cube 6)}
    (hmeas_k11_n07_000 : MeasurableSet D_k11_n07_000)
    (hasc_k11_n07_000 : D_k11_n07_000 ⊆ ascending 6)
    (hgeom_k11_n07_000 : ∀ x ∈ D_k11_n07_000, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents7_2 ∧ ExtD.rankAt (zeta 11) (finish x) 7 ∧ readsCut 11 (finish x) (ExtD.rankFlag 7 7))
    (hdet_k11_n07_000 : (fullMatrix (scaleRows 25200000 z_k11_n07_000)).det = (841801399705586821939200000:ℤ) / (25200000^7:ℤ)) :
    sheet 11 (shell (scaleRows 25200000 z_k11_n07_000) ∩ D_k11_n07_000) ≤ (rate 11 5:ℝ) / 10^14 := by
  calc
    _ ≤ (1:ℝ) / 10^14 := sheet_k11_n07_000 hf hmeas_k11_n07_000 hasc_k11_n07_000 hgeom_k11_n07_000 hdet_k11_n07_000
    _ = _ := by rw [←units_k11_n07]; simp only [Nat.cast_one]

#print axioms sheet_group_k11_n07

end
end PrimeGap37.ExtM

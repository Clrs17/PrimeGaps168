import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k09_n04_000 : intRows 4 := ![![15104,15104,27344,42448],![20798,20798,21650,36754],![15104,20798,21650,42448],![17951,17951,21650,42448]]

def a_k09_n04_000 : digs 4 := ![295248720000000,360672780000000,295248720000000,295248720000000]

def plan_k09_n04_000 : MidPlan 4 4 := (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k09_n04_000 : ∀ i, ∑ j, z_k09_n04_000 i j = 100000 := by
  decide +kernel

theorem normalized_k09_n04_000 : normalized (scaleRows 100000 z_k09_n04_000) :=
  normalized_of_rows (by decide) rows_k09_n04_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n04_000 : a_k09_n04_000 = fun i => ExtD.bitHeight 9 383 2 3 100000 (z_k09_n04_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n04_000 : wideNumer (10^18) plan_k09_n04_000 100000 z_k09_n04_000 a_k09_n04_000 = some 31574045073774201001308245133209602353830400000000000000 := by
  decide +kernel

theorem chopped_k09_n04_000 : Chopped (scaleRows 100000 z_k09_n04_000) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 9 383 2 3 100000 (z_k09_n04_000 i))) ((31574045073774201001308245133209602353830400000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k09_n04_000]
  exact run_wide (by decide) (by decide) evaluate_k09_n04_000

theorem price_k09_n04_000 (hdet : (fullMatrix (scaleRows 100000 z_k09_n04_000)).det = (9230439769200000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k09_n04_000) * (normVol 3 * ((31574045073774201001308245133209602353830400000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (274509685492:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n04_000 hdet (by decide +kernel)

theorem sheet_k09_n04_000 (hf : FiniteKK 9 3) {D_k09_n04_000 : Set (cube 3)} (hmeas : MeasurableSet D_k09_n04_000)
    (hasc : D_k09_n04_000 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k09_n04_000, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 9) (finish x) 2 ∧ readsCut 9 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k09_n04_000)).det = (9230439769200000:ℤ) / (100000^4:ℤ)) :
    sheet 9 (shell (scaleRows 100000 z_k09_n04_000) ∩ D_k09_n04_000) ≤ (274509685492:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n04_000 100000 z_k09_n04_000 (fun i => ExtD.bitHeight 9 383 2 3 100000 (z_k09_n04_000 i)) = some 31574045073774201001308245133209602353830400000000000000 := by
    rw [←height_k09_n04_000]
    exact evaluate_k09_n04_000
  have htracks : tracks 9 D_k09_n04_000 (scaleRows 100000 z_k09_n04_000) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 9 383 2 3 100000 (z_k09_n04_000 i))) := by
    exact ExtD.family4_tracks (k := 9) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k09_n04_000) (D := D_k09_n04_000)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k09_n04_000 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 31574045073774201001308245133209602353830400000000000000) (A := fun i => ExtD.bitHeight 9 383 2 3 100000 (z_k09_n04_000 i)) (Z := z_k09_n04_000) (D := D_k09_n04_000) (t := plan_k09_n04_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n04_000 htracks
  exact hp.trans (price_k09_n04_000 hdet)

#print axioms rows_k09_n04_000

#print axioms normalized_k09_n04_000

#print axioms height_k09_n04_000

#print axioms evaluate_k09_n04_000

#print axioms chopped_k09_n04_000

#print axioms price_k09_n04_000

#print axioms sheet_k09_n04_000

def z_k09_n04_001 : intRows 4 := ![![2653,2653,2653,4541],![2600,2653,2653,4594],![2600,2600,2600,4700],![2600,2600,2706,4594]]

def a_k09_n04_001 : digs 4 := ![42395940000000,41786970000000,40569030000000,41786970000000]

def plan_k09_n04_001 : MidPlan 4 4 := (.node 0 2 (.node 2 3 (.node 0 3 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 0 3 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k09_n04_001 : ∀ i, ∑ j, z_k09_n04_001 i j = 12500 := by
  decide +kernel

theorem normalized_k09_n04_001 : normalized (scaleRows 12500 z_k09_n04_001) :=
  normalized_of_rows (by decide) rows_k09_n04_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n04_001 : a_k09_n04_001 = fun i => ExtD.bitHeight 9 383 3 3 12500 (z_k09_n04_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n04_001 : wideNumer (10^18) plan_k09_n04_001 12500 z_k09_n04_001 a_k09_n04_001 = some 247967057100781877454621350514240900393600000000000000 := by
  decide +kernel

theorem chopped_k09_n04_001 : Chopped (scaleRows 12500 z_k09_n04_001) (scaleVec 75000000000000 (fun i => ExtD.bitHeight 9 383 3 3 12500 (z_k09_n04_001 i))) ((247967057100781877454621350514240900393600000000000000:ℝ) / treeDenom 4 4 (10^18) 75000000000000) := by
  rw [←height_k09_n04_001]
  exact run_wide (by decide) (by decide) evaluate_k09_n04_001

theorem price_k09_n04_001 (hdet : (fullMatrix (scaleRows 12500 z_k09_n04_001)).det = (-3721925000:ℤ) / (12500^4:ℤ)) :
    jac (scaleRows 12500 z_k09_n04_001) * (normVol 3 * ((247967057100781877454621350514240900393600000000000000:ℝ) / treeDenom 4 4 (10^18) 75000000000000)) ≤
      (227880195:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n04_001 hdet (by decide +kernel)

theorem sheet_k09_n04_001 (hf : FiniteKK 9 3) {D_k09_n04_001 : Set (cube 3)} (hmeas : MeasurableSet D_k09_n04_001)
    (hasc : D_k09_n04_001 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k09_n04_001, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 9) (finish x) 3 ∧ readsCut 9 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 12500 z_k09_n04_001)).det = (-3721925000:ℤ) / (12500^4:ℤ)) :
    sheet 9 (shell (scaleRows 12500 z_k09_n04_001) ∩ D_k09_n04_001) ≤ (227880195:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n04_001 12500 z_k09_n04_001 (fun i => ExtD.bitHeight 9 383 3 3 12500 (z_k09_n04_001 i)) = some 247967057100781877454621350514240900393600000000000000 := by
    rw [←height_k09_n04_001]
    exact evaluate_k09_n04_001
  have htracks : tracks 9 D_k09_n04_001 (scaleRows 12500 z_k09_n04_001) (scaleVec 75000000000000 (fun i => ExtD.bitHeight 9 383 3 3 12500 (z_k09_n04_001 i))) := by
    exact ExtD.family4_tracks (k := 9) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 12500) (Z := z_k09_n04_001) (D := D_k09_n04_001)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k09_n04_001 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 12500) (e := 75000000000000)
    (c := 247967057100781877454621350514240900393600000000000000) (A := fun i => ExtD.bitHeight 9 383 3 3 12500 (z_k09_n04_001 i)) (Z := z_k09_n04_001) (D := D_k09_n04_001) (t := plan_k09_n04_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n04_001 htracks
  exact hp.trans (price_k09_n04_001 hdet)

#print axioms rows_k09_n04_001

#print axioms normalized_k09_n04_001

#print axioms height_k09_n04_001

#print axioms evaluate_k09_n04_001

#print axioms chopped_k09_n04_001

#print axioms price_k09_n04_001

#print axioms sheet_k09_n04_001

def z_k09_n04_002 : intRows 4 := ![![1888,2653,2653,5306],![2600,2653,2653,4594],![2600,2600,2600,4700],![2600,2600,2706,4594]]

def a_k09_n04_002 : digs 4 := ![33606090000000,41786970000000,40569030000000,41786970000000]

def plan_k09_n04_002 : MidPlan 4 4 := (.node 0 3 (.node 0 1 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 0 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k09_n04_002 : ∀ i, ∑ j, z_k09_n04_002 i j = 12500 := by
  decide +kernel

theorem normalized_k09_n04_002 : normalized (scaleRows 12500 z_k09_n04_002) :=
  normalized_of_rows (by decide) rows_k09_n04_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n04_002 : a_k09_n04_002 = fun i => ExtD.bitHeight 9 383 3 3 12500 (z_k09_n04_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n04_002 : wideNumer (10^18) plan_k09_n04_002 12500 z_k09_n04_002 a_k09_n04_002 = some 268639552128051044748702845215392381350400000000000000 := by
  decide +kernel

theorem chopped_k09_n04_002 : Chopped (scaleRows 12500 z_k09_n04_002) (scaleVec 75000000000000 (fun i => ExtD.bitHeight 9 383 3 3 12500 (z_k09_n04_002 i))) ((268639552128051044748702845215392381350400000000000000:ℝ) / treeDenom 4 4 (10^18) 75000000000000) := by
  rw [←height_k09_n04_002]
  exact run_wide (by decide) (by decide) evaluate_k09_n04_002

theorem price_k09_n04_002 (hdet : (fullMatrix (scaleRows 12500 z_k09_n04_002)).det = (50000200000:ℤ) / (12500^4:ℤ)) :
    jac (scaleRows 12500 z_k09_n04_002) * (normVol 3 * ((268639552128051044748702845215392381350400000000000000:ℝ) / treeDenom 4 4 (10^18) 75000000000000)) ≤
      (3316550947:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n04_002 hdet (by decide +kernel)

theorem sheet_k09_n04_002 (hf : FiniteKK 9 3) {D_k09_n04_002 : Set (cube 3)} (hmeas : MeasurableSet D_k09_n04_002)
    (hasc : D_k09_n04_002 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k09_n04_002, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 9) (finish x) 3 ∧ readsCut 9 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 12500 z_k09_n04_002)).det = (50000200000:ℤ) / (12500^4:ℤ)) :
    sheet 9 (shell (scaleRows 12500 z_k09_n04_002) ∩ D_k09_n04_002) ≤ (3316550947:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n04_002 12500 z_k09_n04_002 (fun i => ExtD.bitHeight 9 383 3 3 12500 (z_k09_n04_002 i)) = some 268639552128051044748702845215392381350400000000000000 := by
    rw [←height_k09_n04_002]
    exact evaluate_k09_n04_002
  have htracks : tracks 9 D_k09_n04_002 (scaleRows 12500 z_k09_n04_002) (scaleVec 75000000000000 (fun i => ExtD.bitHeight 9 383 3 3 12500 (z_k09_n04_002 i))) := by
    exact ExtD.family4_tracks (k := 9) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 12500) (Z := z_k09_n04_002) (D := D_k09_n04_002)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k09_n04_002 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 12500) (e := 75000000000000)
    (c := 268639552128051044748702845215392381350400000000000000) (A := fun i => ExtD.bitHeight 9 383 3 3 12500 (z_k09_n04_002 i)) (Z := z_k09_n04_002) (D := D_k09_n04_002) (t := plan_k09_n04_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n04_002 htracks
  exact hp.trans (price_k09_n04_002 hdet)

#print axioms rows_k09_n04_002

#print axioms normalized_k09_n04_002

#print axioms height_k09_n04_002

#print axioms evaluate_k09_n04_002

#print axioms chopped_k09_n04_002

#print axioms price_k09_n04_002

#print axioms sheet_k09_n04_002

def z_k09_n04_003 : intRows 4 := ![![1888,2653,2653,5306],![2600,2600,2600,4700],![2600,2600,2706,4594],![1888,2600,2706,5306]]

def a_k09_n04_003 : digs 4 := ![33606090000000,40569030000000,41786970000000,33606090000000]

def plan_k09_n04_003 : MidPlan 4 4 := (.node 0 2 (.node 2 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k09_n04_003 : ∀ i, ∑ j, z_k09_n04_003 i j = 12500 := by
  decide +kernel

theorem normalized_k09_n04_003 : normalized (scaleRows 12500 z_k09_n04_003) :=
  normalized_of_rows (by decide) rows_k09_n04_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n04_003 : a_k09_n04_003 = fun i => ExtD.bitHeight 9 383 3 3 12500 (z_k09_n04_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n04_003 : wideNumer (10^18) plan_k09_n04_003 12500 z_k09_n04_003 a_k09_n04_003 = some 294839353867668442139952603478057854988800000000000000 := by
  decide +kernel

theorem chopped_k09_n04_003 : Chopped (scaleRows 12500 z_k09_n04_003) (scaleVec 75000000000000 (fun i => ExtD.bitHeight 9 383 3 3 12500 (z_k09_n04_003 i))) ((294839353867668442139952603478057854988800000000000000:ℝ) / treeDenom 4 4 (10^18) 75000000000000) := by
  rw [←height_k09_n04_003]
  exact run_wide (by decide) (by decide) evaluate_k09_n04_003

theorem price_k09_n04_003 (hdet : (fullMatrix (scaleRows 12500 z_k09_n04_003)).det = (-50000200000:ℤ) / (12500^4:ℤ)) :
    jac (scaleRows 12500 z_k09_n04_003) * (normVol 3 * ((294839353867668442139952603478057854988800000000000000:ℝ) / treeDenom 4 4 (10^18) 75000000000000)) ≤
      (3640006584:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n04_003 hdet (by decide +kernel)

theorem sheet_k09_n04_003 (hf : FiniteKK 9 3) {D_k09_n04_003 : Set (cube 3)} (hmeas : MeasurableSet D_k09_n04_003)
    (hasc : D_k09_n04_003 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k09_n04_003, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 9) (finish x) 3 ∧ readsCut 9 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 12500 z_k09_n04_003)).det = (-50000200000:ℤ) / (12500^4:ℤ)) :
    sheet 9 (shell (scaleRows 12500 z_k09_n04_003) ∩ D_k09_n04_003) ≤ (3640006584:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n04_003 12500 z_k09_n04_003 (fun i => ExtD.bitHeight 9 383 3 3 12500 (z_k09_n04_003 i)) = some 294839353867668442139952603478057854988800000000000000 := by
    rw [←height_k09_n04_003]
    exact evaluate_k09_n04_003
  have htracks : tracks 9 D_k09_n04_003 (scaleRows 12500 z_k09_n04_003) (scaleVec 75000000000000 (fun i => ExtD.bitHeight 9 383 3 3 12500 (z_k09_n04_003 i))) := by
    exact ExtD.family4_tracks (k := 9) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 12500) (Z := z_k09_n04_003) (D := D_k09_n04_003)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k09_n04_003 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 12500) (e := 75000000000000)
    (c := 294839353867668442139952603478057854988800000000000000) (A := fun i => ExtD.bitHeight 9 383 3 3 12500 (z_k09_n04_003 i)) (Z := z_k09_n04_003) (D := D_k09_n04_003) (t := plan_k09_n04_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n04_003 htracks
  exact hp.trans (price_k09_n04_003 hdet)

#print axioms rows_k09_n04_003

#print axioms normalized_k09_n04_003

#print axioms height_k09_n04_003

#print axioms evaluate_k09_n04_003

#print axioms chopped_k09_n04_003

#print axioms price_k09_n04_003

#print axioms sheet_k09_n04_003

def z_k09_n04_004 : intRows 4 := ![![1888,2653,2653,5306],![2600,2600,2600,4700],![1994,2600,2600,5306],![1888,2600,2706,5306]]

def a_k09_n04_004 : digs 4 := ![33606090000000,40569030000000,33606090000000,33606090000000]

def plan_k09_n04_004 : MidPlan 4 4 := (.node 1 3 (.node 0 1 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 1 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k09_n04_004 : ∀ i, ∑ j, z_k09_n04_004 i j = 12500 := by
  decide +kernel

theorem normalized_k09_n04_004 : normalized (scaleRows 12500 z_k09_n04_004) :=
  normalized_of_rows (by decide) rows_k09_n04_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n04_004 : a_k09_n04_004 = fun i => ExtD.bitHeight 9 383 3 3 12500 (z_k09_n04_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n04_004 : wideNumer (10^18) plan_k09_n04_004 12500 z_k09_n04_004 a_k09_n04_004 = some 314269352588767031648963885844462871987200000000000000 := by
  decide +kernel

theorem chopped_k09_n04_004 : Chopped (scaleRows 12500 z_k09_n04_004) (scaleVec 75000000000000 (fun i => ExtD.bitHeight 9 383 3 3 12500 (z_k09_n04_004 i))) ((314269352588767031648963885844462871987200000000000000:ℝ) / treeDenom 4 4 (10^18) 75000000000000) := by
  rw [←height_k09_n04_004]
  exact run_wide (by decide) (by decide) evaluate_k09_n04_004

theorem price_k09_n04_004 (hdet : (fullMatrix (scaleRows 12500 z_k09_n04_004)).det = (42556350000:ℤ) / (12500^4:ℤ)) :
    jac (scaleRows 12500 z_k09_n04_004) * (normVol 3 * ((314269352588767031648963885844462871987200000000000000:ℝ) / treeDenom 4 4 (10^18) 75000000000000)) ≤
      (3302260880:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n04_004 hdet (by decide +kernel)

theorem sheet_k09_n04_004 (hf : FiniteKK 9 3) {D_k09_n04_004 : Set (cube 3)} (hmeas : MeasurableSet D_k09_n04_004)
    (hasc : D_k09_n04_004 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k09_n04_004, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 9) (finish x) 3 ∧ readsCut 9 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 12500 z_k09_n04_004)).det = (42556350000:ℤ) / (12500^4:ℤ)) :
    sheet 9 (shell (scaleRows 12500 z_k09_n04_004) ∩ D_k09_n04_004) ≤ (3302260880:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n04_004 12500 z_k09_n04_004 (fun i => ExtD.bitHeight 9 383 3 3 12500 (z_k09_n04_004 i)) = some 314269352588767031648963885844462871987200000000000000 := by
    rw [←height_k09_n04_004]
    exact evaluate_k09_n04_004
  have htracks : tracks 9 D_k09_n04_004 (scaleRows 12500 z_k09_n04_004) (scaleVec 75000000000000 (fun i => ExtD.bitHeight 9 383 3 3 12500 (z_k09_n04_004 i))) := by
    exact ExtD.family4_tracks (k := 9) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 12500) (Z := z_k09_n04_004) (D := D_k09_n04_004)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k09_n04_004 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 12500) (e := 75000000000000)
    (c := 314269352588767031648963885844462871987200000000000000) (A := fun i => ExtD.bitHeight 9 383 3 3 12500 (z_k09_n04_004 i)) (Z := z_k09_n04_004) (D := D_k09_n04_004) (t := plan_k09_n04_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n04_004 htracks
  exact hp.trans (price_k09_n04_004 hdet)

#print axioms rows_k09_n04_004

#print axioms normalized_k09_n04_004

#print axioms height_k09_n04_004

#print axioms evaluate_k09_n04_004

#print axioms chopped_k09_n04_004

#print axioms price_k09_n04_004

#print axioms sheet_k09_n04_004

def z_k09_n04_005 : intRows 4 := ![![10399,10399,10825,18377],![10400,10400,10400,18800],![10400,10400,10824,18376],![7552,10400,10824,21224]]

def a_k09_n04_005 : digs 4 := ![167136390000000,162276120000000,167147880000000,134424360000000]

def plan_k09_n04_005 : MidPlan 4 4 := (.node 2 3 (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 2 3 (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 2 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k09_n04_005 : ∀ i, ∑ j, z_k09_n04_005 i j = 50000 := by
  decide +kernel

theorem normalized_k09_n04_005 : normalized (scaleRows 50000 z_k09_n04_005) :=
  normalized_of_rows (by decide) rows_k09_n04_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n04_005 : a_k09_n04_005 = fun i => ExtD.bitHeight 9 383 3 3 50000 (z_k09_n04_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n04_005 : wideNumer (10^18) plan_k09_n04_005 50000 z_k09_n04_005 a_k09_n04_005 = some 4299571516979139960360550258144817435347200000000000000 := by
  decide +kernel

theorem chopped_k09_n04_005 : Chopped (scaleRows 50000 z_k09_n04_005) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 9 383 3 3 50000 (z_k09_n04_005 i))) ((4299571516979139960360550258144817435347200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k09_n04_005]
  exact run_wide (by decide) (by decide) evaluate_k09_n04_005

theorem price_k09_n04_005 (hdet : (fullMatrix (scaleRows 50000 z_k09_n04_005)).det = (60377600000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k09_n04_005) * (normVol 3 * ((4299571516979139960360550258144817435347200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (15648981:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n04_005 hdet (by decide +kernel)

theorem sheet_k09_n04_005 (hf : FiniteKK 9 3) {D_k09_n04_005 : Set (cube 3)} (hmeas : MeasurableSet D_k09_n04_005)
    (hasc : D_k09_n04_005 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k09_n04_005, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 9) (finish x) 3 ∧ readsCut 9 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 50000 z_k09_n04_005)).det = (60377600000:ℤ) / (50000^4:ℤ)) :
    sheet 9 (shell (scaleRows 50000 z_k09_n04_005) ∩ D_k09_n04_005) ≤ (15648981:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n04_005 50000 z_k09_n04_005 (fun i => ExtD.bitHeight 9 383 3 3 50000 (z_k09_n04_005 i)) = some 4299571516979139960360550258144817435347200000000000000 := by
    rw [←height_k09_n04_005]
    exact evaluate_k09_n04_005
  have htracks : tracks 9 D_k09_n04_005 (scaleRows 50000 z_k09_n04_005) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 9 383 3 3 50000 (z_k09_n04_005 i))) := by
    exact ExtD.family4_tracks (k := 9) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k09_n04_005) (D := D_k09_n04_005)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k09_n04_005 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 4299571516979139960360550258144817435347200000000000000) (A := fun i => ExtD.bitHeight 9 383 3 3 50000 (z_k09_n04_005 i)) (Z := z_k09_n04_005) (D := D_k09_n04_005) (t := plan_k09_n04_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n04_005 htracks
  exact hp.trans (price_k09_n04_005 hdet)

#print axioms rows_k09_n04_005

#print axioms normalized_k09_n04_005

#print axioms height_k09_n04_005

#print axioms evaluate_k09_n04_005

#print axioms chopped_k09_n04_005

#print axioms price_k09_n04_005

#print axioms sheet_k09_n04_005

def z_k09_n04_006 : intRows 4 := ![![10399,10399,10825,18377],![10400,10400,10400,18800],![7976,10400,10400,21224],![7552,10400,10824,21224]]

def a_k09_n04_006 : digs 4 := ![167136390000000,162276120000000,134424360000000,134424360000000]

def plan_k09_n04_006 : MidPlan 4 4 := (.node 0 3 (.node 1 3 (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k09_n04_006 : ∀ i, ∑ j, z_k09_n04_006 i j = 50000 := by
  decide +kernel

theorem normalized_k09_n04_006 : normalized (scaleRows 50000 z_k09_n04_006) :=
  normalized_of_rows (by decide) rows_k09_n04_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n04_006 : a_k09_n04_006 = fun i => ExtD.bitHeight 9 383 3 3 50000 (z_k09_n04_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n04_006 : wideNumer (10^18) plan_k09_n04_006 50000 z_k09_n04_006 a_k09_n04_006 = some 4576630119338214234188672695620575783356800000000000000 := by
  decide +kernel

theorem chopped_k09_n04_006 : Chopped (scaleRows 50000 z_k09_n04_006) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 9 383 3 3 50000 (z_k09_n04_006 i))) ((4576630119338214234188672695620575783356800000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k09_n04_006]
  exact run_wide (by decide) (by decide) evaluate_k09_n04_006

theorem price_k09_n04_006 (hdet : (fullMatrix (scaleRows 50000 z_k09_n04_006)).det = (-51388800000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k09_n04_006) * (normVol 3 * ((4576630119338214234188672695620575783356800000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (14177490:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n04_006 hdet (by decide +kernel)

theorem sheet_k09_n04_006 (hf : FiniteKK 9 3) {D_k09_n04_006 : Set (cube 3)} (hmeas : MeasurableSet D_k09_n04_006)
    (hasc : D_k09_n04_006 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k09_n04_006, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 9) (finish x) 3 ∧ readsCut 9 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 50000 z_k09_n04_006)).det = (-51388800000:ℤ) / (50000^4:ℤ)) :
    sheet 9 (shell (scaleRows 50000 z_k09_n04_006) ∩ D_k09_n04_006) ≤ (14177490:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n04_006 50000 z_k09_n04_006 (fun i => ExtD.bitHeight 9 383 3 3 50000 (z_k09_n04_006 i)) = some 4576630119338214234188672695620575783356800000000000000 := by
    rw [←height_k09_n04_006]
    exact evaluate_k09_n04_006
  have htracks : tracks 9 D_k09_n04_006 (scaleRows 50000 z_k09_n04_006) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 9 383 3 3 50000 (z_k09_n04_006 i))) := by
    exact ExtD.family4_tracks (k := 9) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k09_n04_006) (D := D_k09_n04_006)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k09_n04_006 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 4576630119338214234188672695620575783356800000000000000) (A := fun i => ExtD.bitHeight 9 383 3 3 50000 (z_k09_n04_006 i)) (Z := z_k09_n04_006) (D := D_k09_n04_006) (t := plan_k09_n04_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n04_006 htracks
  exact hp.trans (price_k09_n04_006 hdet)

#print axioms rows_k09_n04_006

#print axioms normalized_k09_n04_006

#print axioms height_k09_n04_006

#print axioms evaluate_k09_n04_006

#print axioms chopped_k09_n04_006

#print axioms price_k09_n04_006

#print axioms sheet_k09_n04_006

def z_k09_n04_007 : intRows 4 := ![![10399,10399,10825,18377],![10400,10400,10400,18800],![7976,10400,10400,21224],![9188,9188,10400,21224]]

def a_k09_n04_007 : digs 4 := ![167136390000000,162276120000000,134424360000000,134424360000000]

def plan_k09_n04_007 : MidPlan 4 4 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k09_n04_007 : ∀ i, ∑ j, z_k09_n04_007 i j = 50000 := by
  decide +kernel

theorem normalized_k09_n04_007 : normalized (scaleRows 50000 z_k09_n04_007) :=
  normalized_of_rows (by decide) rows_k09_n04_007

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n04_007 : a_k09_n04_007 = fun i => ExtD.bitHeight 9 383 3 3 50000 (z_k09_n04_007 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n04_007 : wideNumer (10^18) plan_k09_n04_007 50000 z_k09_n04_007 a_k09_n04_007 = some 4440969813364750428250151059600979165184000000000000000 := by
  decide +kernel

theorem chopped_k09_n04_007 : Chopped (scaleRows 50000 z_k09_n04_007) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 9 383 3 3 50000 (z_k09_n04_007 i))) ((4440969813364750428250151059600979165184000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k09_n04_007]
  exact run_wide (by decide) (by decide) evaluate_k09_n04_007

theorem price_k09_n04_007 (hdet : (fullMatrix (scaleRows 50000 z_k09_n04_007)).det = (62430120000000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k09_n04_007) * (normVol 3 * ((4440969813364750428250151059600979165184000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (16713100307:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n04_007 hdet (by decide +kernel)

theorem sheet_k09_n04_007 (hf : FiniteKK 9 3) {D_k09_n04_007 : Set (cube 3)} (hmeas : MeasurableSet D_k09_n04_007)
    (hasc : D_k09_n04_007 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k09_n04_007, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 9) (finish x) 3 ∧ readsCut 9 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 50000 z_k09_n04_007)).det = (62430120000000:ℤ) / (50000^4:ℤ)) :
    sheet 9 (shell (scaleRows 50000 z_k09_n04_007) ∩ D_k09_n04_007) ≤ (16713100307:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n04_007 50000 z_k09_n04_007 (fun i => ExtD.bitHeight 9 383 3 3 50000 (z_k09_n04_007 i)) = some 4440969813364750428250151059600979165184000000000000000 := by
    rw [←height_k09_n04_007]
    exact evaluate_k09_n04_007
  have htracks : tracks 9 D_k09_n04_007 (scaleRows 50000 z_k09_n04_007) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 9 383 3 3 50000 (z_k09_n04_007 i))) := by
    exact ExtD.family4_tracks (k := 9) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k09_n04_007) (D := D_k09_n04_007)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k09_n04_007 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 4440969813364750428250151059600979165184000000000000000) (A := fun i => ExtD.bitHeight 9 383 3 3 50000 (z_k09_n04_007 i)) (Z := z_k09_n04_007) (D := D_k09_n04_007) (t := plan_k09_n04_007)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n04_007 htracks
  exact hp.trans (price_k09_n04_007 hdet)

#print axioms rows_k09_n04_007

#print axioms normalized_k09_n04_007

#print axioms height_k09_n04_007

#print axioms evaluate_k09_n04_007

#print axioms chopped_k09_n04_007

#print axioms price_k09_n04_007

#print axioms sheet_k09_n04_007

def z_k09_n04_008 : intRows 4 := ![![10399,10399,10825,18377],![7552,10399,10825,21224],![7976,10400,10400,21224],![7552,10400,10824,21224]]

def a_k09_n04_008 : digs 4 := ![167136390000000,134424360000000,134424360000000,134424360000000]

def plan_k09_n04_008 : MidPlan 4 4 := (.node 0 3 (.node 0 1 (.node 0 3 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 0 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k09_n04_008 : ∀ i, ∑ j, z_k09_n04_008 i j = 50000 := by
  decide +kernel

theorem normalized_k09_n04_008 : normalized (scaleRows 50000 z_k09_n04_008) :=
  normalized_of_rows (by decide) rows_k09_n04_008

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n04_008 : a_k09_n04_008 = fun i => ExtD.bitHeight 9 383 3 3 50000 (z_k09_n04_008 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n04_008 : wideNumer (10^18) plan_k09_n04_008 50000 z_k09_n04_008 a_k09_n04_008 = some 5087932472884660941669004364706772023873600000000000000 := by
  decide +kernel

theorem chopped_k09_n04_008 : Chopped (scaleRows 50000 z_k09_n04_008) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 9 383 3 3 50000 (z_k09_n04_008 i))) ((5087932472884660941669004364706772023873600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k09_n04_008]
  exact run_wide (by decide) (by decide) evaluate_k09_n04_008

theorem price_k09_n04_008 (hdet : (fullMatrix (scaleRows 50000 z_k09_n04_008)).det = (60356400000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k09_n04_008) * (normVol 3 * ((5087932472884660941669004364706772023873600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (18511845:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n04_008 hdet (by decide +kernel)

theorem sheet_k09_n04_008 (hf : FiniteKK 9 3) {D_k09_n04_008 : Set (cube 3)} (hmeas : MeasurableSet D_k09_n04_008)
    (hasc : D_k09_n04_008 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k09_n04_008, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 9) (finish x) 3 ∧ readsCut 9 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 50000 z_k09_n04_008)).det = (60356400000:ℤ) / (50000^4:ℤ)) :
    sheet 9 (shell (scaleRows 50000 z_k09_n04_008) ∩ D_k09_n04_008) ≤ (18511845:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n04_008 50000 z_k09_n04_008 (fun i => ExtD.bitHeight 9 383 3 3 50000 (z_k09_n04_008 i)) = some 5087932472884660941669004364706772023873600000000000000 := by
    rw [←height_k09_n04_008]
    exact evaluate_k09_n04_008
  have htracks : tracks 9 D_k09_n04_008 (scaleRows 50000 z_k09_n04_008) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 9 383 3 3 50000 (z_k09_n04_008 i))) := by
    exact ExtD.family4_tracks (k := 9) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k09_n04_008) (D := D_k09_n04_008)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k09_n04_008 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 5087932472884660941669004364706772023873600000000000000) (A := fun i => ExtD.bitHeight 9 383 3 3 50000 (z_k09_n04_008 i)) (Z := z_k09_n04_008) (D := D_k09_n04_008) (t := plan_k09_n04_008)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n04_008 htracks
  exact hp.trans (price_k09_n04_008 hdet)

#print axioms rows_k09_n04_008

#print axioms normalized_k09_n04_008

#print axioms height_k09_n04_008

#print axioms evaluate_k09_n04_008

#print axioms chopped_k09_n04_008

#print axioms price_k09_n04_008

#print axioms sheet_k09_n04_008

def z_k09_n04_009 : intRows 4 := ![![20798,20798,21650,36754],![15104,20798,21650,42448],![17951,17951,21650,42448],![18376,18376,20800,42448]]

def a_k09_n04_009 : digs 4 := ![334272780000000,268848720000000,268848720000000,268848720000000]

def plan_k09_n04_009 : MidPlan 4 4 := (.node 0 1 (.node 1 3 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k09_n04_009 : ∀ i, ∑ j, z_k09_n04_009 i j = 100000 := by
  decide +kernel

theorem normalized_k09_n04_009 : normalized (scaleRows 100000 z_k09_n04_009) :=
  normalized_of_rows (by decide) rows_k09_n04_009

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n04_009 : a_k09_n04_009 = fun i => ExtD.bitHeight 9 383 3 3 100000 (z_k09_n04_009 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n04_009 : wideNumer (10^18) plan_k09_n04_009 100000 z_k09_n04_009 a_k09_n04_009 = some 20176046774221367009245048761554339520844800000000000000 := by
  decide +kernel

theorem chopped_k09_n04_009 : Chopped (scaleRows 100000 z_k09_n04_009) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 9 383 3 3 100000 (z_k09_n04_009 i))) ((20176046774221367009245048761554339520844800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k09_n04_009]
  exact run_wide (by decide) (by decide) evaluate_k09_n04_009

theorem price_k09_n04_009 (hdet : (fullMatrix (scaleRows 100000 z_k09_n04_009)).det = (1377919530000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k09_n04_009) * (normVol 3 * ((20176046774221367009245048761554339520844800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (26185748149:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n04_009 hdet (by decide +kernel)

theorem sheet_k09_n04_009 (hf : FiniteKK 9 3) {D_k09_n04_009 : Set (cube 3)} (hmeas : MeasurableSet D_k09_n04_009)
    (hasc : D_k09_n04_009 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k09_n04_009, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 9) (finish x) 3 ∧ readsCut 9 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k09_n04_009)).det = (1377919530000000:ℤ) / (100000^4:ℤ)) :
    sheet 9 (shell (scaleRows 100000 z_k09_n04_009) ∩ D_k09_n04_009) ≤ (26185748149:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n04_009 100000 z_k09_n04_009 (fun i => ExtD.bitHeight 9 383 3 3 100000 (z_k09_n04_009 i)) = some 20176046774221367009245048761554339520844800000000000000 := by
    rw [←height_k09_n04_009]
    exact evaluate_k09_n04_009
  have htracks : tracks 9 D_k09_n04_009 (scaleRows 100000 z_k09_n04_009) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 9 383 3 3 100000 (z_k09_n04_009 i))) := by
    exact ExtD.family4_tracks (k := 9) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k09_n04_009) (D := D_k09_n04_009)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k09_n04_009 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 20176046774221367009245048761554339520844800000000000000) (A := fun i => ExtD.bitHeight 9 383 3 3 100000 (z_k09_n04_009 i)) (Z := z_k09_n04_009) (D := D_k09_n04_009) (t := plan_k09_n04_009)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n04_009 htracks
  exact hp.trans (price_k09_n04_009 hdet)

#print axioms rows_k09_n04_009

#print axioms normalized_k09_n04_009

#print axioms height_k09_n04_009

#print axioms evaluate_k09_n04_009

#print axioms chopped_k09_n04_009

#print axioms price_k09_n04_009

#print axioms sheet_k09_n04_009

def z_k09_n04_010 : intRows 4 := ![![10399,10399,10825,18377],![7552,10399,10825,21224],![7976,10400,10400,21224],![9188,9188,10400,21224]]

def a_k09_n04_010 : digs 4 := ![167136390000000,134424360000000,134424360000000,134424360000000]

def plan_k09_n04_010 : MidPlan 4 4 := (.node 0 1 (.node 1 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k09_n04_010 : ∀ i, ∑ j, z_k09_n04_010 i j = 50000 := by
  decide +kernel

theorem normalized_k09_n04_010 : normalized (scaleRows 50000 z_k09_n04_010) :=
  normalized_of_rows (by decide) rows_k09_n04_010

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n04_010 : a_k09_n04_010 = fun i => ExtD.bitHeight 9 383 3 3 50000 (z_k09_n04_010 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n04_010 : wideNumer (10^18) plan_k09_n04_010 50000 z_k09_n04_010 a_k09_n04_010 = some 4926609594880824537628044867765589132598400000000000000 := by
  decide +kernel

theorem chopped_k09_n04_010 : Chopped (scaleRows 50000 z_k09_n04_010) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 9 383 3 3 50000 (z_k09_n04_010 i))) ((4926609594880824537628044867765589132598400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k09_n04_010]
  exact run_wide (by decide) (by decide) evaluate_k09_n04_010

theorem price_k09_n04_010 (hdet : (fullMatrix (scaleRows 50000 z_k09_n04_010)).det = (-73324485000000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k09_n04_010) * (normVol 3 * ((4926609594880824537628044867765589132598400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (21776205111:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n04_010 hdet (by decide +kernel)

theorem sheet_k09_n04_010 (hf : FiniteKK 9 3) {D_k09_n04_010 : Set (cube 3)} (hmeas : MeasurableSet D_k09_n04_010)
    (hasc : D_k09_n04_010 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k09_n04_010, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 9) (finish x) 3 ∧ readsCut 9 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 50000 z_k09_n04_010)).det = (-73324485000000:ℤ) / (50000^4:ℤ)) :
    sheet 9 (shell (scaleRows 50000 z_k09_n04_010) ∩ D_k09_n04_010) ≤ (21776205111:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n04_010 50000 z_k09_n04_010 (fun i => ExtD.bitHeight 9 383 3 3 50000 (z_k09_n04_010 i)) = some 4926609594880824537628044867765589132598400000000000000 := by
    rw [←height_k09_n04_010]
    exact evaluate_k09_n04_010
  have htracks : tracks 9 D_k09_n04_010 (scaleRows 50000 z_k09_n04_010) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 9 383 3 3 50000 (z_k09_n04_010 i))) := by
    exact ExtD.family4_tracks (k := 9) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k09_n04_010) (D := D_k09_n04_010)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k09_n04_010 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 4926609594880824537628044867765589132598400000000000000) (A := fun i => ExtD.bitHeight 9 383 3 3 50000 (z_k09_n04_010 i)) (Z := z_k09_n04_010) (D := D_k09_n04_010) (t := plan_k09_n04_010)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n04_010 htracks
  exact hp.trans (price_k09_n04_010 hdet)

#print axioms rows_k09_n04_010

#print axioms normalized_k09_n04_010

#print axioms height_k09_n04_010

#print axioms evaluate_k09_n04_010

#print axioms chopped_k09_n04_010

#print axioms price_k09_n04_010

#print axioms sheet_k09_n04_010

def z_k09_n04_011 : intRows 4 := ![![2398,2398,2398,5306],![2600,2600,2600,4700],![1994,2600,2600,5306],![2297,2297,2600,5306]]

def a_k09_n04_011 : digs 4 := ![33606090000000,40569030000000,33606090000000,33606090000000]

def plan_k09_n04_011 : MidPlan 4 4 := (.node 1 2 (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k09_n04_011 : ∀ i, ∑ j, z_k09_n04_011 i j = 12500 := by
  decide +kernel

theorem normalized_k09_n04_011 : normalized (scaleRows 12500 z_k09_n04_011) :=
  normalized_of_rows (by decide) rows_k09_n04_011

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n04_011 : a_k09_n04_011 = fun i => ExtD.bitHeight 9 383 3 3 12500 (z_k09_n04_011 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n04_011 : wideNumer (10^18) plan_k09_n04_011 12500 z_k09_n04_011 a_k09_n04_011 = some 294252037087748256646782689438523922406400000000000000 := by
  decide +kernel

theorem chopped_k09_n04_011 : Chopped (scaleRows 12500 z_k09_n04_011) (scaleVec 75000000000000 (fun i => ExtD.bitHeight 9 383 3 3 12500 (z_k09_n04_011 i))) ((294252037087748256646782689438523922406400000000000000:ℝ) / treeDenom 4 4 (10^18) 75000000000000) := by
  rw [←height_k09_n04_011]
  exact run_wide (by decide) (by decide) evaluate_k09_n04_011

theorem price_k09_n04_011 (hdet : (fullMatrix (scaleRows 12500 z_k09_n04_011)).det = (-463635450000:ℤ) / (12500^4:ℤ)) :
    jac (scaleRows 12500 z_k09_n04_011) * (normVol 3 * ((294252037087748256646782689438523922406400000000000000:ℝ) / treeDenom 4 4 (10^18) 75000000000000)) ≤
      (33685352008:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n04_011 hdet (by decide +kernel)

theorem sheet_k09_n04_011 (hf : FiniteKK 9 3) {D_k09_n04_011 : Set (cube 3)} (hmeas : MeasurableSet D_k09_n04_011)
    (hasc : D_k09_n04_011 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k09_n04_011, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 9) (finish x) 3 ∧ readsCut 9 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 12500 z_k09_n04_011)).det = (-463635450000:ℤ) / (12500^4:ℤ)) :
    sheet 9 (shell (scaleRows 12500 z_k09_n04_011) ∩ D_k09_n04_011) ≤ (33685352008:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n04_011 12500 z_k09_n04_011 (fun i => ExtD.bitHeight 9 383 3 3 12500 (z_k09_n04_011 i)) = some 294252037087748256646782689438523922406400000000000000 := by
    rw [←height_k09_n04_011]
    exact evaluate_k09_n04_011
  have htracks : tracks 9 D_k09_n04_011 (scaleRows 12500 z_k09_n04_011) (scaleVec 75000000000000 (fun i => ExtD.bitHeight 9 383 3 3 12500 (z_k09_n04_011 i))) := by
    exact ExtD.family4_tracks (k := 9) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 12500) (Z := z_k09_n04_011) (D := D_k09_n04_011)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k09_n04_011 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 12500) (e := 75000000000000)
    (c := 294252037087748256646782689438523922406400000000000000) (A := fun i => ExtD.bitHeight 9 383 3 3 12500 (z_k09_n04_011 i)) (Z := z_k09_n04_011) (D := D_k09_n04_011) (t := plan_k09_n04_011)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n04_011 htracks
  exact hp.trans (price_k09_n04_011 hdet)

#print axioms rows_k09_n04_011

#print axioms normalized_k09_n04_011

#print axioms height_k09_n04_011

#print axioms evaluate_k09_n04_011

#print axioms chopped_k09_n04_011

#print axioms price_k09_n04_011

#print axioms sheet_k09_n04_011

set_option maxRecDepth 16384 in
theorem units_k09_n04 : (274509685492+227880195+3316550947+3640006584+3302260880+15648981+14177490+16713100307+18511845+26185748149+21776205111+33685352008) = rate 9 2 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k09_n04
    (hdet_k09_n04_000 : (fullMatrix (scaleRows 100000 z_k09_n04_000)).det = (9230439769200000:ℤ) / (100000^4:ℤ))
    (hdet_k09_n04_001 : (fullMatrix (scaleRows 12500 z_k09_n04_001)).det = (-3721925000:ℤ) / (12500^4:ℤ))
    (hdet_k09_n04_002 : (fullMatrix (scaleRows 12500 z_k09_n04_002)).det = (50000200000:ℤ) / (12500^4:ℤ))
    (hdet_k09_n04_003 : (fullMatrix (scaleRows 12500 z_k09_n04_003)).det = (-50000200000:ℤ) / (12500^4:ℤ))
    (hdet_k09_n04_004 : (fullMatrix (scaleRows 12500 z_k09_n04_004)).det = (42556350000:ℤ) / (12500^4:ℤ))
    (hdet_k09_n04_005 : (fullMatrix (scaleRows 50000 z_k09_n04_005)).det = (60377600000:ℤ) / (50000^4:ℤ))
    (hdet_k09_n04_006 : (fullMatrix (scaleRows 50000 z_k09_n04_006)).det = (-51388800000:ℤ) / (50000^4:ℤ))
    (hdet_k09_n04_007 : (fullMatrix (scaleRows 50000 z_k09_n04_007)).det = (62430120000000:ℤ) / (50000^4:ℤ))
    (hdet_k09_n04_008 : (fullMatrix (scaleRows 50000 z_k09_n04_008)).det = (60356400000:ℤ) / (50000^4:ℤ))
    (hdet_k09_n04_009 : (fullMatrix (scaleRows 100000 z_k09_n04_009)).det = (1377919530000000:ℤ) / (100000^4:ℤ))
    (hdet_k09_n04_010 : (fullMatrix (scaleRows 50000 z_k09_n04_010)).det = (-73324485000000:ℤ) / (50000^4:ℤ))
    (hdet_k09_n04_011 : (fullMatrix (scaleRows 12500 z_k09_n04_011)).det = (-463635450000:ℤ) / (12500^4:ℤ)) :
    (jac (scaleRows 100000 z_k09_n04_000) * (normVol 3 * ((31574045073774201001308245133209602353830400000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 12500 z_k09_n04_001) * (normVol 3 * ((247967057100781877454621350514240900393600000000000000:ℝ) / treeDenom 4 4 (10^18) 75000000000000))+jac (scaleRows 12500 z_k09_n04_002) * (normVol 3 * ((268639552128051044748702845215392381350400000000000000:ℝ) / treeDenom 4 4 (10^18) 75000000000000))+jac (scaleRows 12500 z_k09_n04_003) * (normVol 3 * ((294839353867668442139952603478057854988800000000000000:ℝ) / treeDenom 4 4 (10^18) 75000000000000))+jac (scaleRows 12500 z_k09_n04_004) * (normVol 3 * ((314269352588767031648963885844462871987200000000000000:ℝ) / treeDenom 4 4 (10^18) 75000000000000))+jac (scaleRows 50000 z_k09_n04_005) * (normVol 3 * ((4299571516979139960360550258144817435347200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k09_n04_006) * (normVol 3 * ((4576630119338214234188672695620575783356800000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k09_n04_007) * (normVol 3 * ((4440969813364750428250151059600979165184000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k09_n04_008) * (normVol 3 * ((5087932472884660941669004364706772023873600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 100000 z_k09_n04_009) * (normVol 3 * ((20176046774221367009245048761554339520844800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 50000 z_k09_n04_010) * (normVol 3 * ((4926609594880824537628044867765589132598400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 12500 z_k09_n04_011) * (normVol 3 * ((294252037087748256646782689438523922406400000000000000:ℝ) / treeDenom 4 4 (10^18) 75000000000000))) ≤ (rate 9 2:ℝ) / 10^14 := by
  calc
    _ ≤ ((274509685492:ℝ) / 10^14+(227880195:ℝ) / 10^14+(3316550947:ℝ) / 10^14+(3640006584:ℝ) / 10^14+(3302260880:ℝ) / 10^14+(15648981:ℝ) / 10^14+(14177490:ℝ) / 10^14+(16713100307:ℝ) / 10^14+(18511845:ℝ) / 10^14+(26185748149:ℝ) / 10^14+(21776205111:ℝ) / 10^14+(33685352008:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k09_n04_000 hdet_k09_n04_000) (price_k09_n04_001 hdet_k09_n04_001)) (price_k09_n04_002 hdet_k09_n04_002)) (price_k09_n04_003 hdet_k09_n04_003)) (price_k09_n04_004 hdet_k09_n04_004)) (price_k09_n04_005 hdet_k09_n04_005)) (price_k09_n04_006 hdet_k09_n04_006)) (price_k09_n04_007 hdet_k09_n04_007)) (price_k09_n04_008 hdet_k09_n04_008)) (price_k09_n04_009 hdet_k09_n04_009)) (price_k09_n04_010 hdet_k09_n04_010)) (price_k09_n04_011 hdet_k09_n04_011)
    _ = _ := by rw [←units_k09_n04]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k09_n04

#print axioms price_group_k09_n04

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k09_n04
    (hf : FiniteKK 9 3)
    {D_k09_n04_000 : Set (cube 3)}
    (hmeas_k09_n04_000 : MeasurableSet D_k09_n04_000)
    (hasc_k09_n04_000 : D_k09_n04_000 ⊆ ascending 3)
    (hgeom_k09_n04_000 : ∀ x ∈ D_k09_n04_000, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 9) (finish x) 2 ∧ readsCut 9 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k09_n04_000 : (fullMatrix (scaleRows 100000 z_k09_n04_000)).det = (9230439769200000:ℤ) / (100000^4:ℤ))
    {D_k09_n04_001 : Set (cube 3)}
    (hmeas_k09_n04_001 : MeasurableSet D_k09_n04_001)
    (hasc_k09_n04_001 : D_k09_n04_001 ⊆ ascending 3)
    (hgeom_k09_n04_001 : ∀ x ∈ D_k09_n04_001, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 9) (finish x) 3 ∧ readsCut 9 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k09_n04_001 : (fullMatrix (scaleRows 12500 z_k09_n04_001)).det = (-3721925000:ℤ) / (12500^4:ℤ))
    {D_k09_n04_002 : Set (cube 3)}
    (hmeas_k09_n04_002 : MeasurableSet D_k09_n04_002)
    (hasc_k09_n04_002 : D_k09_n04_002 ⊆ ascending 3)
    (hgeom_k09_n04_002 : ∀ x ∈ D_k09_n04_002, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 9) (finish x) 3 ∧ readsCut 9 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k09_n04_002 : (fullMatrix (scaleRows 12500 z_k09_n04_002)).det = (50000200000:ℤ) / (12500^4:ℤ))
    {D_k09_n04_003 : Set (cube 3)}
    (hmeas_k09_n04_003 : MeasurableSet D_k09_n04_003)
    (hasc_k09_n04_003 : D_k09_n04_003 ⊆ ascending 3)
    (hgeom_k09_n04_003 : ∀ x ∈ D_k09_n04_003, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 9) (finish x) 3 ∧ readsCut 9 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k09_n04_003 : (fullMatrix (scaleRows 12500 z_k09_n04_003)).det = (-50000200000:ℤ) / (12500^4:ℤ))
    {D_k09_n04_004 : Set (cube 3)}
    (hmeas_k09_n04_004 : MeasurableSet D_k09_n04_004)
    (hasc_k09_n04_004 : D_k09_n04_004 ⊆ ascending 3)
    (hgeom_k09_n04_004 : ∀ x ∈ D_k09_n04_004, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 9) (finish x) 3 ∧ readsCut 9 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k09_n04_004 : (fullMatrix (scaleRows 12500 z_k09_n04_004)).det = (42556350000:ℤ) / (12500^4:ℤ))
    {D_k09_n04_005 : Set (cube 3)}
    (hmeas_k09_n04_005 : MeasurableSet D_k09_n04_005)
    (hasc_k09_n04_005 : D_k09_n04_005 ⊆ ascending 3)
    (hgeom_k09_n04_005 : ∀ x ∈ D_k09_n04_005, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 9) (finish x) 3 ∧ readsCut 9 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k09_n04_005 : (fullMatrix (scaleRows 50000 z_k09_n04_005)).det = (60377600000:ℤ) / (50000^4:ℤ))
    {D_k09_n04_006 : Set (cube 3)}
    (hmeas_k09_n04_006 : MeasurableSet D_k09_n04_006)
    (hasc_k09_n04_006 : D_k09_n04_006 ⊆ ascending 3)
    (hgeom_k09_n04_006 : ∀ x ∈ D_k09_n04_006, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 9) (finish x) 3 ∧ readsCut 9 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k09_n04_006 : (fullMatrix (scaleRows 50000 z_k09_n04_006)).det = (-51388800000:ℤ) / (50000^4:ℤ))
    {D_k09_n04_007 : Set (cube 3)}
    (hmeas_k09_n04_007 : MeasurableSet D_k09_n04_007)
    (hasc_k09_n04_007 : D_k09_n04_007 ⊆ ascending 3)
    (hgeom_k09_n04_007 : ∀ x ∈ D_k09_n04_007, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 9) (finish x) 3 ∧ readsCut 9 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k09_n04_007 : (fullMatrix (scaleRows 50000 z_k09_n04_007)).det = (62430120000000:ℤ) / (50000^4:ℤ))
    {D_k09_n04_008 : Set (cube 3)}
    (hmeas_k09_n04_008 : MeasurableSet D_k09_n04_008)
    (hasc_k09_n04_008 : D_k09_n04_008 ⊆ ascending 3)
    (hgeom_k09_n04_008 : ∀ x ∈ D_k09_n04_008, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 9) (finish x) 3 ∧ readsCut 9 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k09_n04_008 : (fullMatrix (scaleRows 50000 z_k09_n04_008)).det = (60356400000:ℤ) / (50000^4:ℤ))
    {D_k09_n04_009 : Set (cube 3)}
    (hmeas_k09_n04_009 : MeasurableSet D_k09_n04_009)
    (hasc_k09_n04_009 : D_k09_n04_009 ⊆ ascending 3)
    (hgeom_k09_n04_009 : ∀ x ∈ D_k09_n04_009, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 9) (finish x) 3 ∧ readsCut 9 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k09_n04_009 : (fullMatrix (scaleRows 100000 z_k09_n04_009)).det = (1377919530000000:ℤ) / (100000^4:ℤ))
    {D_k09_n04_010 : Set (cube 3)}
    (hmeas_k09_n04_010 : MeasurableSet D_k09_n04_010)
    (hasc_k09_n04_010 : D_k09_n04_010 ⊆ ascending 3)
    (hgeom_k09_n04_010 : ∀ x ∈ D_k09_n04_010, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 9) (finish x) 3 ∧ readsCut 9 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k09_n04_010 : (fullMatrix (scaleRows 50000 z_k09_n04_010)).det = (-73324485000000:ℤ) / (50000^4:ℤ))
    {D_k09_n04_011 : Set (cube 3)}
    (hmeas_k09_n04_011 : MeasurableSet D_k09_n04_011)
    (hasc_k09_n04_011 : D_k09_n04_011 ⊆ ascending 3)
    (hgeom_k09_n04_011 : ∀ x ∈ D_k09_n04_011, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 9) (finish x) 3 ∧ readsCut 9 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k09_n04_011 : (fullMatrix (scaleRows 12500 z_k09_n04_011)).det = (-463635450000:ℤ) / (12500^4:ℤ)) :
    (sheet 9 (shell (scaleRows 100000 z_k09_n04_000) ∩ D_k09_n04_000)+sheet 9 (shell (scaleRows 12500 z_k09_n04_001) ∩ D_k09_n04_001)+sheet 9 (shell (scaleRows 12500 z_k09_n04_002) ∩ D_k09_n04_002)+sheet 9 (shell (scaleRows 12500 z_k09_n04_003) ∩ D_k09_n04_003)+sheet 9 (shell (scaleRows 12500 z_k09_n04_004) ∩ D_k09_n04_004)+sheet 9 (shell (scaleRows 50000 z_k09_n04_005) ∩ D_k09_n04_005)+sheet 9 (shell (scaleRows 50000 z_k09_n04_006) ∩ D_k09_n04_006)+sheet 9 (shell (scaleRows 50000 z_k09_n04_007) ∩ D_k09_n04_007)+sheet 9 (shell (scaleRows 50000 z_k09_n04_008) ∩ D_k09_n04_008)+sheet 9 (shell (scaleRows 100000 z_k09_n04_009) ∩ D_k09_n04_009)+sheet 9 (shell (scaleRows 50000 z_k09_n04_010) ∩ D_k09_n04_010)+sheet 9 (shell (scaleRows 12500 z_k09_n04_011) ∩ D_k09_n04_011)) ≤ (rate 9 2:ℝ) / 10^14 := by
  calc
    _ ≤ ((274509685492:ℝ) / 10^14+(227880195:ℝ) / 10^14+(3316550947:ℝ) / 10^14+(3640006584:ℝ) / 10^14+(3302260880:ℝ) / 10^14+(15648981:ℝ) / 10^14+(14177490:ℝ) / 10^14+(16713100307:ℝ) / 10^14+(18511845:ℝ) / 10^14+(26185748149:ℝ) / 10^14+(21776205111:ℝ) / 10^14+(33685352008:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k09_n04_000 hf hmeas_k09_n04_000 hasc_k09_n04_000 hgeom_k09_n04_000 hdet_k09_n04_000) (sheet_k09_n04_001 hf hmeas_k09_n04_001 hasc_k09_n04_001 hgeom_k09_n04_001 hdet_k09_n04_001)) (sheet_k09_n04_002 hf hmeas_k09_n04_002 hasc_k09_n04_002 hgeom_k09_n04_002 hdet_k09_n04_002)) (sheet_k09_n04_003 hf hmeas_k09_n04_003 hasc_k09_n04_003 hgeom_k09_n04_003 hdet_k09_n04_003)) (sheet_k09_n04_004 hf hmeas_k09_n04_004 hasc_k09_n04_004 hgeom_k09_n04_004 hdet_k09_n04_004)) (sheet_k09_n04_005 hf hmeas_k09_n04_005 hasc_k09_n04_005 hgeom_k09_n04_005 hdet_k09_n04_005)) (sheet_k09_n04_006 hf hmeas_k09_n04_006 hasc_k09_n04_006 hgeom_k09_n04_006 hdet_k09_n04_006)) (sheet_k09_n04_007 hf hmeas_k09_n04_007 hasc_k09_n04_007 hgeom_k09_n04_007 hdet_k09_n04_007)) (sheet_k09_n04_008 hf hmeas_k09_n04_008 hasc_k09_n04_008 hgeom_k09_n04_008 hdet_k09_n04_008)) (sheet_k09_n04_009 hf hmeas_k09_n04_009 hasc_k09_n04_009 hgeom_k09_n04_009 hdet_k09_n04_009)) (sheet_k09_n04_010 hf hmeas_k09_n04_010 hasc_k09_n04_010 hgeom_k09_n04_010 hdet_k09_n04_010)) (sheet_k09_n04_011 hf hmeas_k09_n04_011 hasc_k09_n04_011 hgeom_k09_n04_011 hdet_k09_n04_011)
    _ = _ := by rw [←units_k09_n04]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k09_n04

end
end PrimeGap37.ExtM

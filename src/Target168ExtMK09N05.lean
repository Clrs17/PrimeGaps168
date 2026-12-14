import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k09_n05_000 : intRows 5 := ![![38368,38368,38368,38368,46528],![39175,39175,39175,39175,43300],![31912,41596,41596,41596,43300],![36754,36754,41596,41596,43300],![38368,38368,38368,41596,43300]]

def a_k09_n05_000 : digs 5 := ![-13122000000000000,-13122000000000000,-13122000000000000,-13122000000000000,-13122000000000000]

def plan_k09_n05_000 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k09_n05_000 : ∀ i, ∑ j, z_k09_n05_000 i j = 200000 := by
  decide +kernel

theorem normalized_k09_n05_000 : normalized (scaleRows 200000 z_k09_n05_000) :=
  normalized_of_rows (by decide) rows_k09_n05_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n05_000 : a_k09_n05_000 = fun i => ExtD.bitHeight 9 18290559 4 5 200000 (z_k09_n05_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n05_000 : wideNumer (10^18) plan_k09_n05_000 200000 z_k09_n05_000 a_k09_n05_000 = some 103546207363695589680944252331612672000000000000000000000000 := by
  decide +kernel

theorem chopped_k09_n05_000 : Chopped (scaleRows 200000 z_k09_n05_000) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 9 18290559 4 5 200000 (z_k09_n05_000 i))) ((103546207363695589680944252331612672000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k09_n05_000]
  exact run_wide (by decide) (by decide) evaluate_k09_n05_000

theorem price_k09_n05_000 (hdet : (fullMatrix (scaleRows 200000 z_k09_n05_000)).det = (24429614976057600000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k09_n05_000) * (normVol 4 * ((103546207363695589680944252331612672000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (212734462776:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n05_000 hdet (by decide +kernel)

theorem sheet_k09_n05_000 (hf : FiniteKK 9 4) {D_k09_n05_000 : Set (cube 4)} (hmeas : MeasurableSet D_k09_n05_000)
    (hasc : D_k09_n05_000 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k09_n05_000, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 4 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k09_n05_000)).det = (24429614976057600000:ℤ) / (200000^5:ℤ)) :
    sheet 9 (shell (scaleRows 200000 z_k09_n05_000) ∩ D_k09_n05_000) ≤ (212734462776:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n05_000 200000 z_k09_n05_000 (fun i => ExtD.bitHeight 9 18290559 4 5 200000 (z_k09_n05_000 i)) = some 103546207363695589680944252331612672000000000000000000000000 := by
    rw [←height_k09_n05_000]
    exact evaluate_k09_n05_000
  have htracks : tracks 9 D_k09_n05_000 (scaleRows 200000 z_k09_n05_000) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 9 18290559 4 5 200000 (z_k09_n05_000 i))) := by
    exact ExtD.family5_tracks (k := 9) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k09_n05_000) (D := D_k09_n05_000)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k09_n05_000 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 103546207363695589680944252331612672000000000000000000000000) (A := fun i => ExtD.bitHeight 9 18290559 4 5 200000 (z_k09_n05_000 i)) (Z := z_k09_n05_000) (D := D_k09_n05_000) (t := plan_k09_n05_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n05_000 htracks
  exact hp.trans (price_k09_n05_000 hdet)

#print axioms rows_k09_n05_000

#print axioms normalized_k09_n05_000

#print axioms height_k09_n05_000

#print axioms evaluate_k09_n05_000

#print axioms chopped_k09_n05_000

#print axioms price_k09_n05_000

#print axioms sheet_k09_n05_000

def z_k09_n05_001 : intRows 5 := ![![1888,2653,2653,2653,2653],![2100,2600,2600,2600,2600],![1941,2600,2653,2653,2653],![1994,2600,2600,2653,2653],![1994,2600,2600,2600,2706]]

def a_k09_n05_001 : digs 5 := ![-820125000000000,-820125000000000,-820125000000000,-820125000000000,-820125000000000]

def plan_k09_n05_001 : MidPlan 5 3 := (.node 0 1 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k09_n05_001 : ∀ i, ∑ j, z_k09_n05_001 i j = 12500 := by
  decide +kernel

theorem normalized_k09_n05_001 : normalized (scaleRows 12500 z_k09_n05_001) :=
  normalized_of_rows (by decide) rows_k09_n05_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n05_001 : a_k09_n05_001 = fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n05_001 : wideNumer (10^18) plan_k09_n05_001 12500 z_k09_n05_001 a_k09_n05_001 = some 399675211755271451349502694859072000000000000000000000000 := by
  decide +kernel

theorem chopped_k09_n05_001 : Chopped (scaleRows 12500 z_k09_n05_001) (scaleVec 75000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_001 i))) ((399675211755271451349502694859072000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 75000000000000) := by
  rw [←height_k09_n05_001]
  exact run_wide (by decide) (by decide) evaluate_k09_n05_001

theorem price_k09_n05_001 (hdet : (fullMatrix (scaleRows 12500 z_k09_n05_001)).det = (-197262025000:ℤ) / (12500^5:ℤ)) :
    jac (scaleRows 12500 z_k09_n05_001) * (normVol 4 * ((399675211755271451349502694859072000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 75000000000000)) ≤
      (1779826266:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n05_001 hdet (by decide +kernel)

theorem sheet_k09_n05_001 (hf : FiniteKK 9 4) {D_k09_n05_001 : Set (cube 4)} (hmeas : MeasurableSet D_k09_n05_001)
    (hasc : D_k09_n05_001 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k09_n05_001, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 12500 z_k09_n05_001)).det = (-197262025000:ℤ) / (12500^5:ℤ)) :
    sheet 9 (shell (scaleRows 12500 z_k09_n05_001) ∩ D_k09_n05_001) ≤ (1779826266:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n05_001 12500 z_k09_n05_001 (fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_001 i)) = some 399675211755271451349502694859072000000000000000000000000 := by
    rw [←height_k09_n05_001]
    exact evaluate_k09_n05_001
  have htracks : tracks 9 D_k09_n05_001 (scaleRows 12500 z_k09_n05_001) (scaleVec 75000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_001 i))) := by
    exact ExtD.family5_tracks (k := 9) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 12500) (Z := z_k09_n05_001) (D := D_k09_n05_001)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k09_n05_001 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 12500) (e := 75000000000000)
    (c := 399675211755271451349502694859072000000000000000000000000) (A := fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_001 i)) (Z := z_k09_n05_001) (D := D_k09_n05_001) (t := plan_k09_n05_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n05_001 htracks
  exact hp.trans (price_k09_n05_001 hdet)

#print axioms rows_k09_n05_001

#print axioms normalized_k09_n05_001

#print axioms height_k09_n05_001

#print axioms evaluate_k09_n05_001

#print axioms chopped_k09_n05_001

#print axioms price_k09_n05_001

#print axioms sheet_k09_n05_001

def z_k09_n05_002 : intRows 5 := ![![4541,4541,5306,5306,5306],![4200,5200,5200,5200,5200],![3882,5200,5306,5306,5306],![3988,5200,5200,5306,5306],![3988,5200,5200,5200,5412]]

def a_k09_n05_002 : digs 5 := ![-1640250000000000,-1640250000000000,-1640250000000000,-1640250000000000,-1640250000000000]

def plan_k09_n05_002 : MidPlan 5 3 := (.node 0 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 0 4 (.node 0 3 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k09_n05_002 : ∀ i, ∑ j, z_k09_n05_002 i j = 25000 := by
  decide +kernel

theorem normalized_k09_n05_002 : normalized (scaleRows 25000 z_k09_n05_002) :=
  normalized_of_rows (by decide) rows_k09_n05_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n05_002 : a_k09_n05_002 = fun i => ExtD.bitHeight 9 18290559 5 5 25000 (z_k09_n05_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n05_002 : wideNumer (10^18) plan_k09_n05_002 25000 z_k09_n05_002 a_k09_n05_002 = some 1571867624248621377479287563101472000000000000000000000000 := by
  decide +kernel

theorem chopped_k09_n05_002 : Chopped (scaleRows 25000 z_k09_n05_002) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 25000 (z_k09_n05_002 i))) ((1571867624248621377479287563101472000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000) := by
  rw [←height_k09_n05_002]
  exact run_wide (by decide) (by decide) evaluate_k09_n05_002

theorem price_k09_n05_002 (hdet : (fullMatrix (scaleRows 25000 z_k09_n05_002)).det = (39243977200000:ℤ) / (25000^5:ℤ)) :
    jac (scaleRows 25000 z_k09_n05_002) * (normVol 4 * ((1571867624248621377479287563101472000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000)) ≤
      (10879424552:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n05_002 hdet (by decide +kernel)

theorem sheet_k09_n05_002 (hf : FiniteKK 9 4) {D_k09_n05_002 : Set (cube 4)} (hmeas : MeasurableSet D_k09_n05_002)
    (hasc : D_k09_n05_002 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k09_n05_002, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 25000 z_k09_n05_002)).det = (39243977200000:ℤ) / (25000^5:ℤ)) :
    sheet 9 (shell (scaleRows 25000 z_k09_n05_002) ∩ D_k09_n05_002) ≤ (10879424552:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n05_002 25000 z_k09_n05_002 (fun i => ExtD.bitHeight 9 18290559 5 5 25000 (z_k09_n05_002 i)) = some 1571867624248621377479287563101472000000000000000000000000 := by
    rw [←height_k09_n05_002]
    exact evaluate_k09_n05_002
  have htracks : tracks 9 D_k09_n05_002 (scaleRows 25000 z_k09_n05_002) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 25000 (z_k09_n05_002 i))) := by
    exact ExtD.family5_tracks (k := 9) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 25000) (Z := z_k09_n05_002) (D := D_k09_n05_002)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k09_n05_002 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 25000) (e := 150000000000000)
    (c := 1571867624248621377479287563101472000000000000000000000000) (A := fun i => ExtD.bitHeight 9 18290559 5 5 25000 (z_k09_n05_002 i)) (Z := z_k09_n05_002) (D := D_k09_n05_002) (t := plan_k09_n05_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n05_002 htracks
  exact hp.trans (price_k09_n05_002 hdet)

#print axioms rows_k09_n05_002

#print axioms normalized_k09_n05_002

#print axioms height_k09_n05_002

#print axioms evaluate_k09_n05_002

#print axioms chopped_k09_n05_002

#print axioms price_k09_n05_002

#print axioms sheet_k09_n05_002

def z_k09_n05_003 : intRows 5 := ![![4541,4541,5306,5306,5306],![4200,5200,5200,5200,5200],![3988,5200,5200,5306,5306],![3988,5200,5200,5200,5412],![4594,4594,5200,5200,5412]]

def a_k09_n05_003 : digs 5 := ![-1640250000000000,-1640250000000000,-1640250000000000,-1640250000000000,-1640250000000000]

def plan_k09_n05_003 : MidPlan 5 3 := (.node 0 3 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 2 4 (.node 0 1 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k09_n05_003 : ∀ i, ∑ j, z_k09_n05_003 i j = 25000 := by
  decide +kernel

theorem normalized_k09_n05_003 : normalized (scaleRows 25000 z_k09_n05_003) :=
  normalized_of_rows (by decide) rows_k09_n05_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n05_003 : a_k09_n05_003 = fun i => ExtD.bitHeight 9 18290559 5 5 25000 (z_k09_n05_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n05_003 : wideNumer (10^18) plan_k09_n05_003 25000 z_k09_n05_003 a_k09_n05_003 = some 1546386742405386830112840669495096000000000000000000000000 := by
  decide +kernel

theorem chopped_k09_n05_003 : Chopped (scaleRows 25000 z_k09_n05_003) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 25000 (z_k09_n05_003 i))) ((1546386742405386830112840669495096000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000) := by
  rw [←height_k09_n05_003]
  exact run_wide (by decide) (by decide) evaluate_k09_n05_003

theorem price_k09_n05_003 (hdet : (fullMatrix (scaleRows 25000 z_k09_n05_003)).det = (-36087784800000:ℤ) / (25000^5:ℤ)) :
    jac (scaleRows 25000 z_k09_n05_003) * (normVol 4 * ((1546386742405386830112840669495096000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000)) ≤
      (9842270191:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n05_003 hdet (by decide +kernel)

theorem sheet_k09_n05_003 (hf : FiniteKK 9 4) {D_k09_n05_003 : Set (cube 4)} (hmeas : MeasurableSet D_k09_n05_003)
    (hasc : D_k09_n05_003 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k09_n05_003, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 25000 z_k09_n05_003)).det = (-36087784800000:ℤ) / (25000^5:ℤ)) :
    sheet 9 (shell (scaleRows 25000 z_k09_n05_003) ∩ D_k09_n05_003) ≤ (9842270191:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n05_003 25000 z_k09_n05_003 (fun i => ExtD.bitHeight 9 18290559 5 5 25000 (z_k09_n05_003 i)) = some 1546386742405386830112840669495096000000000000000000000000 := by
    rw [←height_k09_n05_003]
    exact evaluate_k09_n05_003
  have htracks : tracks 9 D_k09_n05_003 (scaleRows 25000 z_k09_n05_003) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 25000 (z_k09_n05_003 i))) := by
    exact ExtD.family5_tracks (k := 9) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 25000) (Z := z_k09_n05_003) (D := D_k09_n05_003)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k09_n05_003 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 25000) (e := 150000000000000)
    (c := 1546386742405386830112840669495096000000000000000000000000) (A := fun i => ExtD.bitHeight 9 18290559 5 5 25000 (z_k09_n05_003 i)) (Z := z_k09_n05_003) (D := D_k09_n05_003) (t := plan_k09_n05_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n05_003 htracks
  exact hp.trans (price_k09_n05_003 hdet)

#print axioms rows_k09_n05_003

#print axioms normalized_k09_n05_003

#print axioms height_k09_n05_003

#print axioms evaluate_k09_n05_003

#print axioms chopped_k09_n05_003

#print axioms price_k09_n05_003

#print axioms sheet_k09_n05_003

def z_k09_n05_004 : intRows 5 := ![![4541,4541,5306,5306,5306],![4200,5200,5200,5200,5200],![3988,5200,5200,5306,5306],![4594,4594,5200,5306,5306],![4594,4594,5200,5200,5412]]

def a_k09_n05_004 : digs 5 := ![-1640250000000000,-1640250000000000,-1640250000000000,-1640250000000000,-1640250000000000]

def plan_k09_n05_004 : MidPlan 5 3 := (.node 2 4 (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k09_n05_004 : ∀ i, ∑ j, z_k09_n05_004 i j = 25000 := by
  decide +kernel

theorem normalized_k09_n05_004 : normalized (scaleRows 25000 z_k09_n05_004) :=
  normalized_of_rows (by decide) rows_k09_n05_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n05_004 : a_k09_n05_004 = fun i => ExtD.bitHeight 9 18290559 5 5 25000 (z_k09_n05_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n05_004 : wideNumer (10^18) plan_k09_n05_004 25000 z_k09_n05_004 a_k09_n05_004 = some 1540392509660886333459153231072624000000000000000000000000 := by
  decide +kernel

theorem chopped_k09_n05_004 : Chopped (scaleRows 25000 z_k09_n05_004) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 25000 (z_k09_n05_004 i))) ((1540392509660886333459153231072624000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000) := by
  rw [←height_k09_n05_004]
  exact run_wide (by decide) (by decide) evaluate_k09_n05_004

theorem price_k09_n05_004 (hdet : (fullMatrix (scaleRows 25000 z_k09_n05_004)).det = (36087784800000:ℤ) / (25000^5:ℤ)) :
    jac (scaleRows 25000 z_k09_n05_004) * (normVol 4 * ((1540392509660886333459153231072624000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000)) ≤
      (9804118765:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n05_004 hdet (by decide +kernel)

theorem sheet_k09_n05_004 (hf : FiniteKK 9 4) {D_k09_n05_004 : Set (cube 4)} (hmeas : MeasurableSet D_k09_n05_004)
    (hasc : D_k09_n05_004 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k09_n05_004, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 25000 z_k09_n05_004)).det = (36087784800000:ℤ) / (25000^5:ℤ)) :
    sheet 9 (shell (scaleRows 25000 z_k09_n05_004) ∩ D_k09_n05_004) ≤ (9804118765:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n05_004 25000 z_k09_n05_004 (fun i => ExtD.bitHeight 9 18290559 5 5 25000 (z_k09_n05_004 i)) = some 1540392509660886333459153231072624000000000000000000000000 := by
    rw [←height_k09_n05_004]
    exact evaluate_k09_n05_004
  have htracks : tracks 9 D_k09_n05_004 (scaleRows 25000 z_k09_n05_004) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 25000 (z_k09_n05_004 i))) := by
    exact ExtD.family5_tracks (k := 9) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 25000) (Z := z_k09_n05_004) (D := D_k09_n05_004)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k09_n05_004 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 25000) (e := 150000000000000)
    (c := 1540392509660886333459153231072624000000000000000000000000) (A := fun i => ExtD.bitHeight 9 18290559 5 5 25000 (z_k09_n05_004 i)) (Z := z_k09_n05_004) (D := D_k09_n05_004) (t := plan_k09_n05_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n05_004 htracks
  exact hp.trans (price_k09_n05_004 hdet)

#print axioms rows_k09_n05_004

#print axioms normalized_k09_n05_004

#print axioms height_k09_n05_004

#print axioms evaluate_k09_n05_004

#print axioms chopped_k09_n05_004

#print axioms price_k09_n05_004

#print axioms sheet_k09_n05_004

def z_k09_n05_005 : intRows 5 := ![![4541,4541,5306,5306,5306],![4200,5200,5200,5200,5200],![4700,4700,5200,5200,5200],![4594,4594,5200,5306,5306],![4594,4594,5200,5200,5412]]

def a_k09_n05_005 : digs 5 := ![-1640250000000000,-1640250000000000,-1640250000000000,-1640250000000000,-1640250000000000]

def plan_k09_n05_005 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 4 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k09_n05_005 : ∀ i, ∑ j, z_k09_n05_005 i j = 25000 := by
  decide +kernel

theorem normalized_k09_n05_005 : normalized (scaleRows 25000 z_k09_n05_005) :=
  normalized_of_rows (by decide) rows_k09_n05_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n05_005 : a_k09_n05_005 = fun i => ExtD.bitHeight 9 18290559 5 5 25000 (z_k09_n05_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n05_005 : wideNumer (10^18) plan_k09_n05_005 25000 z_k09_n05_005 a_k09_n05_005 = some 1503689989878478361200602977092008000000000000000000000000 := by
  decide +kernel

theorem chopped_k09_n05_005 : Chopped (scaleRows 25000 z_k09_n05_005) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 25000 (z_k09_n05_005 i))) ((1503689989878478361200602977092008000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000) := by
  rw [←height_k09_n05_005]
  exact run_wide (by decide) (by decide) evaluate_k09_n05_005

theorem price_k09_n05_005 (hdet : (fullMatrix (scaleRows 25000 z_k09_n05_005)).det = (-29775400000000:ℤ) / (25000^5:ℤ)) :
    jac (scaleRows 25000 z_k09_n05_005) * (normVol 4 * ((1503689989878478361200602977092008000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000)) ≤
      (7896467536:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n05_005 hdet (by decide +kernel)

theorem sheet_k09_n05_005 (hf : FiniteKK 9 4) {D_k09_n05_005 : Set (cube 4)} (hmeas : MeasurableSet D_k09_n05_005)
    (hasc : D_k09_n05_005 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k09_n05_005, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 25000 z_k09_n05_005)).det = (-29775400000000:ℤ) / (25000^5:ℤ)) :
    sheet 9 (shell (scaleRows 25000 z_k09_n05_005) ∩ D_k09_n05_005) ≤ (7896467536:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n05_005 25000 z_k09_n05_005 (fun i => ExtD.bitHeight 9 18290559 5 5 25000 (z_k09_n05_005 i)) = some 1503689989878478361200602977092008000000000000000000000000 := by
    rw [←height_k09_n05_005]
    exact evaluate_k09_n05_005
  have htracks : tracks 9 D_k09_n05_005 (scaleRows 25000 z_k09_n05_005) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 25000 (z_k09_n05_005 i))) := by
    exact ExtD.family5_tracks (k := 9) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 25000) (Z := z_k09_n05_005) (D := D_k09_n05_005)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k09_n05_005 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 25000) (e := 150000000000000)
    (c := 1503689989878478361200602977092008000000000000000000000000) (A := fun i => ExtD.bitHeight 9 18290559 5 5 25000 (z_k09_n05_005 i)) (Z := z_k09_n05_005) (D := D_k09_n05_005) (t := plan_k09_n05_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n05_005 htracks
  exact hp.trans (price_k09_n05_005 hdet)

#print axioms rows_k09_n05_005

#print axioms normalized_k09_n05_005

#print axioms height_k09_n05_005

#print axioms evaluate_k09_n05_005

#print axioms chopped_k09_n05_005

#print axioms price_k09_n05_005

#print axioms sheet_k09_n05_005

def z_k09_n05_006 : intRows 5 := ![![2398,2398,2398,2653,2653],![2100,2600,2600,2600,2600],![1994,2600,2600,2653,2653],![1994,2600,2600,2600,2706],![2297,2297,2600,2600,2706]]

def a_k09_n05_006 : digs 5 := ![-820125000000000,-820125000000000,-820125000000000,-820125000000000,-820125000000000]

def plan_k09_n05_006 : MidPlan 5 3 := (.node 0 3 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k09_n05_006 : ∀ i, ∑ j, z_k09_n05_006 i j = 12500 := by
  decide +kernel

theorem normalized_k09_n05_006 : normalized (scaleRows 12500 z_k09_n05_006) :=
  normalized_of_rows (by decide) rows_k09_n05_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n05_006 : a_k09_n05_006 = fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n05_006 : wideNumer (10^18) plan_k09_n05_006 12500 z_k09_n05_006 a_k09_n05_006 = some 381600174973404913105365647413776000000000000000000000000 := by
  decide +kernel

theorem chopped_k09_n05_006 : Chopped (scaleRows 12500 z_k09_n05_006) (scaleVec 75000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_006 i))) ((381600174973404913105365647413776000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 75000000000000) := by
  rw [←height_k09_n05_006]
  exact run_wide (by decide) (by decide) evaluate_k09_n05_006

theorem price_k09_n05_006 (hdet : (fullMatrix (scaleRows 12500 z_k09_n05_006)).det = (4298191350000:ℤ) / (12500^5:ℤ)) :
    jac (scaleRows 12500 z_k09_n05_006) * (normVol 4 * ((381600174973404913105365647413776000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 75000000000000)) ≤
      (37027229827:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n05_006 hdet (by decide +kernel)

theorem sheet_k09_n05_006 (hf : FiniteKK 9 4) {D_k09_n05_006 : Set (cube 4)} (hmeas : MeasurableSet D_k09_n05_006)
    (hasc : D_k09_n05_006 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k09_n05_006, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 12500 z_k09_n05_006)).det = (4298191350000:ℤ) / (12500^5:ℤ)) :
    sheet 9 (shell (scaleRows 12500 z_k09_n05_006) ∩ D_k09_n05_006) ≤ (37027229827:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n05_006 12500 z_k09_n05_006 (fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_006 i)) = some 381600174973404913105365647413776000000000000000000000000 := by
    rw [←height_k09_n05_006]
    exact evaluate_k09_n05_006
  have htracks : tracks 9 D_k09_n05_006 (scaleRows 12500 z_k09_n05_006) (scaleVec 75000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_006 i))) := by
    exact ExtD.family5_tracks (k := 9) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 12500) (Z := z_k09_n05_006) (D := D_k09_n05_006)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k09_n05_006 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 12500) (e := 75000000000000)
    (c := 381600174973404913105365647413776000000000000000000000000) (A := fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_006 i)) (Z := z_k09_n05_006) (D := D_k09_n05_006) (t := plan_k09_n05_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n05_006 htracks
  exact hp.trans (price_k09_n05_006 hdet)

#print axioms rows_k09_n05_006

#print axioms normalized_k09_n05_006

#print axioms height_k09_n05_006

#print axioms evaluate_k09_n05_006

#print axioms chopped_k09_n05_006

#print axioms price_k09_n05_006

#print axioms sheet_k09_n05_006

def z_k09_n05_007 : intRows 5 := ![![2398,2398,2398,2653,2653],![2100,2600,2600,2600,2600],![1994,2600,2600,2653,2653],![2297,2297,2600,2653,2653],![2297,2297,2600,2600,2706]]

def a_k09_n05_007 : digs 5 := ![-820125000000000,-820125000000000,-820125000000000,-820125000000000,-820125000000000]

def plan_k09_n05_007 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k09_n05_007 : ∀ i, ∑ j, z_k09_n05_007 i j = 12500 := by
  decide +kernel

theorem normalized_k09_n05_007 : normalized (scaleRows 12500 z_k09_n05_007) :=
  normalized_of_rows (by decide) rows_k09_n05_007

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n05_007 : a_k09_n05_007 = fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_007 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n05_007 : wideNumer (10^18) plan_k09_n05_007 12500 z_k09_n05_007 a_k09_n05_007 = some 380242478912402034091332311933448000000000000000000000000 := by
  decide +kernel

theorem chopped_k09_n05_007 : Chopped (scaleRows 12500 z_k09_n05_007) (scaleVec 75000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_007 i))) ((380242478912402034091332311933448000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 75000000000000) := by
  rw [←height_k09_n05_007]
  exact run_wide (by decide) (by decide) evaluate_k09_n05_007

theorem price_k09_n05_007 (hdet : (fullMatrix (scaleRows 12500 z_k09_n05_007)).det = (-4298191350000:ℤ) / (12500^5:ℤ)) :
    jac (scaleRows 12500 z_k09_n05_007) * (normVol 4 * ((380242478912402034091332311933448000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 75000000000000)) ≤
      (36895490569:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n05_007 hdet (by decide +kernel)

theorem sheet_k09_n05_007 (hf : FiniteKK 9 4) {D_k09_n05_007 : Set (cube 4)} (hmeas : MeasurableSet D_k09_n05_007)
    (hasc : D_k09_n05_007 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k09_n05_007, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 12500 z_k09_n05_007)).det = (-4298191350000:ℤ) / (12500^5:ℤ)) :
    sheet 9 (shell (scaleRows 12500 z_k09_n05_007) ∩ D_k09_n05_007) ≤ (36895490569:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n05_007 12500 z_k09_n05_007 (fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_007 i)) = some 380242478912402034091332311933448000000000000000000000000 := by
    rw [←height_k09_n05_007]
    exact evaluate_k09_n05_007
  have htracks : tracks 9 D_k09_n05_007 (scaleRows 12500 z_k09_n05_007) (scaleVec 75000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_007 i))) := by
    exact ExtD.family5_tracks (k := 9) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 12500) (Z := z_k09_n05_007) (D := D_k09_n05_007)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k09_n05_007 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 12500) (e := 75000000000000)
    (c := 380242478912402034091332311933448000000000000000000000000) (A := fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_007 i)) (Z := z_k09_n05_007) (D := D_k09_n05_007) (t := plan_k09_n05_007)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n05_007 htracks
  exact hp.trans (price_k09_n05_007 hdet)

#print axioms rows_k09_n05_007

#print axioms normalized_k09_n05_007

#print axioms height_k09_n05_007

#print axioms evaluate_k09_n05_007

#print axioms chopped_k09_n05_007

#print axioms price_k09_n05_007

#print axioms sheet_k09_n05_007

def z_k09_n05_008 : intRows 5 := ![![2398,2398,2398,2653,2653],![2100,2600,2600,2600,2600],![2350,2350,2600,2600,2600],![2297,2297,2600,2653,2653],![2297,2297,2600,2600,2706]]

def a_k09_n05_008 : digs 5 := ![-820125000000000,-820125000000000,-820125000000000,-820125000000000,-820125000000000]

def plan_k09_n05_008 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k09_n05_008 : ∀ i, ∑ j, z_k09_n05_008 i j = 12500 := by
  decide +kernel

theorem normalized_k09_n05_008 : normalized (scaleRows 12500 z_k09_n05_008) :=
  normalized_of_rows (by decide) rows_k09_n05_008

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n05_008 : a_k09_n05_008 = fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_008 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n05_008 : wideNumer (10^18) plan_k09_n05_008 12500 z_k09_n05_008 a_k09_n05_008 = some 371232391632636203406315322609068000000000000000000000000 := by
  decide +kernel

theorem chopped_k09_n05_008 : Chopped (scaleRows 12500 z_k09_n05_008) (scaleVec 75000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_008 i))) ((371232391632636203406315322609068000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 75000000000000) := by
  rw [←height_k09_n05_008]
  exact run_wide (by decide) (by decide) evaluate_k09_n05_008

theorem price_k09_n05_008 (hdet : (fullMatrix (scaleRows 12500 z_k09_n05_008)).det = (3546362500000:ℤ) / (12500^5:ℤ)) :
    jac (scaleRows 12500 z_k09_n05_008) * (normVol 4 * ((371232391632636203406315322609068000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 75000000000000)) ≤
      (29720485531:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n05_008 hdet (by decide +kernel)

theorem sheet_k09_n05_008 (hf : FiniteKK 9 4) {D_k09_n05_008 : Set (cube 4)} (hmeas : MeasurableSet D_k09_n05_008)
    (hasc : D_k09_n05_008 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k09_n05_008, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 12500 z_k09_n05_008)).det = (3546362500000:ℤ) / (12500^5:ℤ)) :
    sheet 9 (shell (scaleRows 12500 z_k09_n05_008) ∩ D_k09_n05_008) ≤ (29720485531:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n05_008 12500 z_k09_n05_008 (fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_008 i)) = some 371232391632636203406315322609068000000000000000000000000 := by
    rw [←height_k09_n05_008]
    exact evaluate_k09_n05_008
  have htracks : tracks 9 D_k09_n05_008 (scaleRows 12500 z_k09_n05_008) (scaleVec 75000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_008 i))) := by
    exact ExtD.family5_tracks (k := 9) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 12500) (Z := z_k09_n05_008) (D := D_k09_n05_008)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k09_n05_008 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 12500) (e := 75000000000000)
    (c := 371232391632636203406315322609068000000000000000000000000) (A := fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_008 i)) (Z := z_k09_n05_008) (D := D_k09_n05_008) (t := plan_k09_n05_008)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n05_008 htracks
  exact hp.trans (price_k09_n05_008 hdet)

#print axioms rows_k09_n05_008

#print axioms normalized_k09_n05_008

#print axioms height_k09_n05_008

#print axioms evaluate_k09_n05_008

#print axioms chopped_k09_n05_008

#print axioms price_k09_n05_008

#print axioms sheet_k09_n05_008

def z_k09_n05_009 : intRows 5 := ![![2398,2398,2398,2653,2653],![2100,2600,2600,2600,2600],![1994,2600,2600,2600,2706],![2297,2297,2600,2600,2706],![2398,2398,2398,2600,2706]]

def a_k09_n05_009 : digs 5 := ![-820125000000000,-820125000000000,-820125000000000,-820125000000000,-820125000000000]

def plan_k09_n05_009 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 4 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k09_n05_009 : ∀ i, ∑ j, z_k09_n05_009 i j = 12500 := by
  decide +kernel

theorem normalized_k09_n05_009 : normalized (scaleRows 12500 z_k09_n05_009) :=
  normalized_of_rows (by decide) rows_k09_n05_009

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n05_009 : a_k09_n05_009 = fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_009 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n05_009 : wideNumer (10^18) plan_k09_n05_009 12500 z_k09_n05_009 a_k09_n05_009 = some 379811693701512349997080738560120000000000000000000000000 := by
  decide +kernel

theorem chopped_k09_n05_009 : Chopped (scaleRows 12500 z_k09_n05_009) (scaleVec 75000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_009 i))) ((379811693701512349997080738560120000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 75000000000000) := by
  rw [←height_k09_n05_009]
  exact run_wide (by decide) (by decide) evaluate_k09_n05_009

theorem price_k09_n05_009 (hdet : (fullMatrix (scaleRows 12500 z_k09_n05_009)).det = (-4298191350000:ℤ) / (12500^5:ℤ)) :
    jac (scaleRows 12500 z_k09_n05_009) * (normVol 4 * ((379811693701512349997080738560120000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 75000000000000)) ≤
      (36853690842:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n05_009 hdet (by decide +kernel)

theorem sheet_k09_n05_009 (hf : FiniteKK 9 4) {D_k09_n05_009 : Set (cube 4)} (hmeas : MeasurableSet D_k09_n05_009)
    (hasc : D_k09_n05_009 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k09_n05_009, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 12500 z_k09_n05_009)).det = (-4298191350000:ℤ) / (12500^5:ℤ)) :
    sheet 9 (shell (scaleRows 12500 z_k09_n05_009) ∩ D_k09_n05_009) ≤ (36853690842:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n05_009 12500 z_k09_n05_009 (fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_009 i)) = some 379811693701512349997080738560120000000000000000000000000 := by
    rw [←height_k09_n05_009]
    exact evaluate_k09_n05_009
  have htracks : tracks 9 D_k09_n05_009 (scaleRows 12500 z_k09_n05_009) (scaleVec 75000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_009 i))) := by
    exact ExtD.family5_tracks (k := 9) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 12500) (Z := z_k09_n05_009) (D := D_k09_n05_009)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k09_n05_009 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 12500) (e := 75000000000000)
    (c := 379811693701512349997080738560120000000000000000000000000) (A := fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_009 i)) (Z := z_k09_n05_009) (D := D_k09_n05_009) (t := plan_k09_n05_009)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n05_009 htracks
  exact hp.trans (price_k09_n05_009 hdet)

#print axioms rows_k09_n05_009

#print axioms normalized_k09_n05_009

#print axioms height_k09_n05_009

#print axioms evaluate_k09_n05_009

#print axioms chopped_k09_n05_009

#print axioms price_k09_n05_009

#print axioms sheet_k09_n05_009

def z_k09_n05_010 : intRows 5 := ![![2398,2398,2398,2653,2653],![2100,2600,2600,2600,2600],![2350,2350,2600,2600,2600],![2297,2297,2600,2600,2706],![2398,2398,2398,2600,2706]]

def a_k09_n05_010 : digs 5 := ![-820125000000000,-820125000000000,-820125000000000,-820125000000000,-820125000000000]

def plan_k09_n05_010 : MidPlan 5 3 := (.node 1 4 (.node 0 3 (.node 3 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k09_n05_010 : ∀ i, ∑ j, z_k09_n05_010 i j = 12500 := by
  decide +kernel

theorem normalized_k09_n05_010 : normalized (scaleRows 12500 z_k09_n05_010) :=
  normalized_of_rows (by decide) rows_k09_n05_010

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n05_010 : a_k09_n05_010 = fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_010 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n05_010 : wideNumer (10^18) plan_k09_n05_010 12500 z_k09_n05_010 a_k09_n05_010 = some 370812867495024961704638484264672000000000000000000000000 := by
  decide +kernel

theorem chopped_k09_n05_010 : Chopped (scaleRows 12500 z_k09_n05_010) (scaleVec 75000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_010 i))) ((370812867495024961704638484264672000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 75000000000000) := by
  rw [←height_k09_n05_010]
  exact run_wide (by decide) (by decide) evaluate_k09_n05_010

theorem price_k09_n05_010 (hdet : (fullMatrix (scaleRows 12500 z_k09_n05_010)).det = (3546362500000:ℤ) / (12500^5:ℤ)) :
    jac (scaleRows 12500 z_k09_n05_010) * (normVol 4 * ((370812867495024961704638484264672000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 75000000000000)) ≤
      (29686898857:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n05_010 hdet (by decide +kernel)

theorem sheet_k09_n05_010 (hf : FiniteKK 9 4) {D_k09_n05_010 : Set (cube 4)} (hmeas : MeasurableSet D_k09_n05_010)
    (hasc : D_k09_n05_010 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k09_n05_010, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 12500 z_k09_n05_010)).det = (3546362500000:ℤ) / (12500^5:ℤ)) :
    sheet 9 (shell (scaleRows 12500 z_k09_n05_010) ∩ D_k09_n05_010) ≤ (29686898857:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n05_010 12500 z_k09_n05_010 (fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_010 i)) = some 370812867495024961704638484264672000000000000000000000000 := by
    rw [←height_k09_n05_010]
    exact evaluate_k09_n05_010
  have htracks : tracks 9 D_k09_n05_010 (scaleRows 12500 z_k09_n05_010) (scaleVec 75000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_010 i))) := by
    exact ExtD.family5_tracks (k := 9) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 12500) (Z := z_k09_n05_010) (D := D_k09_n05_010)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k09_n05_010 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 12500) (e := 75000000000000)
    (c := 370812867495024961704638484264672000000000000000000000000) (A := fun i => ExtD.bitHeight 9 18290559 5 5 12500 (z_k09_n05_010 i)) (Z := z_k09_n05_010) (D := D_k09_n05_010) (t := plan_k09_n05_010)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n05_010 htracks
  exact hp.trans (price_k09_n05_010 hdet)

#print axioms rows_k09_n05_010

#print axioms normalized_k09_n05_010

#print axioms height_k09_n05_010

#print axioms evaluate_k09_n05_010

#print axioms chopped_k09_n05_010

#print axioms price_k09_n05_010

#print axioms sheet_k09_n05_010

def z_k09_n05_011 : intRows 5 := ![![7194,7194,7194,7959,7959],![6300,7800,7800,7800,7800],![7050,7050,7800,7800,7800],![7300,7300,7300,7800,7800],![7194,7194,7194,7800,8118]]

def a_k09_n05_011 : digs 5 := ![-2460375000000000,-2460375000000000,-2460375000000000,-2460375000000000,-2460375000000000]

def plan_k09_n05_011 : MidPlan 5 3 := (.node 1 4 (.node 2 4 (.node 0 1 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k09_n05_011 : ∀ i, ∑ j, z_k09_n05_011 i j = 37500 := by
  decide +kernel

theorem normalized_k09_n05_011 : normalized (scaleRows 37500 z_k09_n05_011) :=
  normalized_of_rows (by decide) rows_k09_n05_011

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n05_011 : a_k09_n05_011 = fun i => ExtD.bitHeight 9 18290559 5 5 37500 (z_k09_n05_011 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n05_011 : wideNumer (10^18) plan_k09_n05_011 37500 z_k09_n05_011 a_k09_n05_011 = some 3262771992941848090076141212559262000000000000000000000000 := by
  decide +kernel

theorem chopped_k09_n05_011 : Chopped (scaleRows 37500 z_k09_n05_011) (scaleVec 225000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 37500 (z_k09_n05_011 i))) ((3262771992941848090076141212559262000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 225000000000000) := by
  rw [←height_k09_n05_011]
  exact run_wide (by decide) (by decide) evaluate_k09_n05_011

theorem price_k09_n05_011 (hdet : (fullMatrix (scaleRows 37500 z_k09_n05_011)).det = (-711028125000000:ℤ) / (37500^5:ℤ)) :
    jac (scaleRows 37500 z_k09_n05_011) * (normVol 4 * ((3262771992941848090076141212559262000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 225000000000000)) ≤
      (23947028619:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n05_011 hdet (by decide +kernel)

theorem sheet_k09_n05_011 (hf : FiniteKK 9 4) {D_k09_n05_011 : Set (cube 4)} (hmeas : MeasurableSet D_k09_n05_011)
    (hasc : D_k09_n05_011 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k09_n05_011, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 37500 z_k09_n05_011)).det = (-711028125000000:ℤ) / (37500^5:ℤ)) :
    sheet 9 (shell (scaleRows 37500 z_k09_n05_011) ∩ D_k09_n05_011) ≤ (23947028619:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n05_011 37500 z_k09_n05_011 (fun i => ExtD.bitHeight 9 18290559 5 5 37500 (z_k09_n05_011 i)) = some 3262771992941848090076141212559262000000000000000000000000 := by
    rw [←height_k09_n05_011]
    exact evaluate_k09_n05_011
  have htracks : tracks 9 D_k09_n05_011 (scaleRows 37500 z_k09_n05_011) (scaleVec 225000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 37500 (z_k09_n05_011 i))) := by
    exact ExtD.family5_tracks (k := 9) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 37500) (Z := z_k09_n05_011) (D := D_k09_n05_011)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k09_n05_011 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 37500) (e := 225000000000000)
    (c := 3262771992941848090076141212559262000000000000000000000000) (A := fun i => ExtD.bitHeight 9 18290559 5 5 37500 (z_k09_n05_011 i)) (Z := z_k09_n05_011) (D := D_k09_n05_011) (t := plan_k09_n05_011)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n05_011 htracks
  exact hp.trans (price_k09_n05_011 hdet)

#print axioms rows_k09_n05_011

#print axioms normalized_k09_n05_011

#print axioms height_k09_n05_011

#print axioms evaluate_k09_n05_011

#print axioms chopped_k09_n05_011

#print axioms price_k09_n05_011

#print axioms sheet_k09_n05_011

def z_k09_n05_012 : intRows 5 := ![![39175,39175,39175,39175,43300],![31912,41596,41596,41596,43300],![36754,36754,41596,41596,43300],![38368,38368,38368,41596,43300],![38368,38368,38368,41600,43296]]

def a_k09_n05_012 : digs 5 := ![-13122000000000000,-13122000000000000,-13122000000000000,-13122000000000000,-13122000000000000]

def plan_k09_n05_012 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 4 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k09_n05_012 : ∀ i, ∑ j, z_k09_n05_012 i j = 200000 := by
  decide +kernel

theorem normalized_k09_n05_012 : normalized (scaleRows 200000 z_k09_n05_012) :=
  normalized_of_rows (by decide) rows_k09_n05_012

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n05_012 : a_k09_n05_012 = fun i => ExtD.bitHeight 9 18290559 5 5 200000 (z_k09_n05_012 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n05_012 : wideNumer (10^18) plan_k09_n05_012 200000 z_k09_n05_012 a_k09_n05_012 = some 98999327088864696382391999329473024000000000000000000000000 := by
  decide +kernel

theorem chopped_k09_n05_012 : Chopped (scaleRows 200000 z_k09_n05_012) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 200000 (z_k09_n05_012 i))) ((98999327088864696382391999329473024000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k09_n05_012]
  exact run_wide (by decide) (by decide) evaluate_k09_n05_012

theorem price_k09_n05_012 (hdet : (fullMatrix (scaleRows 200000 z_k09_n05_012)).det = (-30272137516800000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k09_n05_012) * (normVol 4 * ((98999327088864696382391999329473024000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (252035875:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n05_012 hdet (by decide +kernel)

theorem sheet_k09_n05_012 (hf : FiniteKK 9 4) {D_k09_n05_012 : Set (cube 4)} (hmeas : MeasurableSet D_k09_n05_012)
    (hasc : D_k09_n05_012 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k09_n05_012, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k09_n05_012)).det = (-30272137516800000:ℤ) / (200000^5:ℤ)) :
    sheet 9 (shell (scaleRows 200000 z_k09_n05_012) ∩ D_k09_n05_012) ≤ (252035875:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n05_012 200000 z_k09_n05_012 (fun i => ExtD.bitHeight 9 18290559 5 5 200000 (z_k09_n05_012 i)) = some 98999327088864696382391999329473024000000000000000000000000 := by
    rw [←height_k09_n05_012]
    exact evaluate_k09_n05_012
  have htracks : tracks 9 D_k09_n05_012 (scaleRows 200000 z_k09_n05_012) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 200000 (z_k09_n05_012 i))) := by
    exact ExtD.family5_tracks (k := 9) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k09_n05_012) (D := D_k09_n05_012)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k09_n05_012 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 98999327088864696382391999329473024000000000000000000000000) (A := fun i => ExtD.bitHeight 9 18290559 5 5 200000 (z_k09_n05_012 i)) (Z := z_k09_n05_012) (D := D_k09_n05_012) (t := plan_k09_n05_012)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n05_012 htracks
  exact hp.trans (price_k09_n05_012 hdet)

#print axioms rows_k09_n05_012

#print axioms normalized_k09_n05_012

#print axioms height_k09_n05_012

#print axioms evaluate_k09_n05_012

#print axioms chopped_k09_n05_012

#print axioms price_k09_n05_012

#print axioms sheet_k09_n05_012

def z_k09_n05_013 : intRows 5 := ![![39175,39175,39175,39175,43300],![31912,41596,41596,41596,43300],![36754,36754,41596,41596,43300],![36752,36752,41600,41600,43296],![38368,38368,38368,41600,43296]]

def a_k09_n05_013 : digs 5 := ![-13122000000000000,-13122000000000000,-13122000000000000,-13122000000000000,-13122000000000000]

def plan_k09_n05_013 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k09_n05_013 : ∀ i, ∑ j, z_k09_n05_013 i j = 200000 := by
  decide +kernel

theorem normalized_k09_n05_013 : normalized (scaleRows 200000 z_k09_n05_013) :=
  normalized_of_rows (by decide) rows_k09_n05_013

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n05_013 : a_k09_n05_013 = fun i => ExtD.bitHeight 9 18290559 5 5 200000 (z_k09_n05_013 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n05_013 : wideNumer (10^18) plan_k09_n05_013 200000 z_k09_n05_013 a_k09_n05_013 = some 99102454711369694747463544541222400000000000000000000000000 := by
  decide +kernel

theorem chopped_k09_n05_013 : Chopped (scaleRows 200000 z_k09_n05_013) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 200000 (z_k09_n05_013 i))) ((99102454711369694747463544541222400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k09_n05_013]
  exact run_wide (by decide) (by decide) evaluate_k09_n05_013

theorem price_k09_n05_013 (hdet : (fullMatrix (scaleRows 200000 z_k09_n05_013)).det = (30309649459200000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k09_n05_013) * (normVol 4 * ((99102454711369694747463544541222400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (252611058:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n05_013 hdet (by decide +kernel)

theorem sheet_k09_n05_013 (hf : FiniteKK 9 4) {D_k09_n05_013 : Set (cube 4)} (hmeas : MeasurableSet D_k09_n05_013)
    (hasc : D_k09_n05_013 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k09_n05_013, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k09_n05_013)).det = (30309649459200000:ℤ) / (200000^5:ℤ)) :
    sheet 9 (shell (scaleRows 200000 z_k09_n05_013) ∩ D_k09_n05_013) ≤ (252611058:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n05_013 200000 z_k09_n05_013 (fun i => ExtD.bitHeight 9 18290559 5 5 200000 (z_k09_n05_013 i)) = some 99102454711369694747463544541222400000000000000000000000000 := by
    rw [←height_k09_n05_013]
    exact evaluate_k09_n05_013
  have htracks : tracks 9 D_k09_n05_013 (scaleRows 200000 z_k09_n05_013) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 200000 (z_k09_n05_013 i))) := by
    exact ExtD.family5_tracks (k := 9) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k09_n05_013) (D := D_k09_n05_013)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k09_n05_013 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 99102454711369694747463544541222400000000000000000000000000) (A := fun i => ExtD.bitHeight 9 18290559 5 5 200000 (z_k09_n05_013 i)) (Z := z_k09_n05_013) (D := D_k09_n05_013) (t := plan_k09_n05_013)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n05_013 htracks
  exact hp.trans (price_k09_n05_013 hdet)

#print axioms rows_k09_n05_013

#print axioms normalized_k09_n05_013

#print axioms height_k09_n05_013

#print axioms evaluate_k09_n05_013

#print axioms chopped_k09_n05_013

#print axioms price_k09_n05_013

#print axioms sheet_k09_n05_013

def z_k09_n05_014 : intRows 5 := ![![39175,39175,39175,39175,43300],![31912,41596,41596,41596,43300],![31904,41600,41600,41600,43296],![36752,36752,41600,41600,43296],![38368,38368,38368,41600,43296]]

def a_k09_n05_014 : digs 5 := ![-13122000000000000,-13122000000000000,-13122000000000000,-13122000000000000,-13122000000000000]

def plan_k09_n05_014 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k09_n05_014 : ∀ i, ∑ j, z_k09_n05_014 i j = 200000 := by
  decide +kernel

theorem normalized_k09_n05_014 : normalized (scaleRows 200000 z_k09_n05_014) :=
  normalized_of_rows (by decide) rows_k09_n05_014

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n05_014 : a_k09_n05_014 = fun i => ExtD.bitHeight 9 18290559 5 5 200000 (z_k09_n05_014 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n05_014 : wideNumer (10^18) plan_k09_n05_014 200000 z_k09_n05_014 a_k09_n05_014 = some 99356840683677529575463916359248384000000000000000000000000 := by
  decide +kernel

theorem chopped_k09_n05_014 : Chopped (scaleRows 200000 z_k09_n05_014) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 200000 (z_k09_n05_014 i))) ((99356840683677529575463916359248384000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k09_n05_014]
  exact run_wide (by decide) (by decide) evaluate_k09_n05_014

theorem price_k09_n05_014 (hdet : (fullMatrix (scaleRows 200000 z_k09_n05_014)).det = (-30347207884800000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k09_n05_014) * (normVol 4 * ((99356840683677529575463916359248384000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (253573314:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n05_014 hdet (by decide +kernel)

theorem sheet_k09_n05_014 (hf : FiniteKK 9 4) {D_k09_n05_014 : Set (cube 4)} (hmeas : MeasurableSet D_k09_n05_014)
    (hasc : D_k09_n05_014 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k09_n05_014, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k09_n05_014)).det = (-30347207884800000:ℤ) / (200000^5:ℤ)) :
    sheet 9 (shell (scaleRows 200000 z_k09_n05_014) ∩ D_k09_n05_014) ≤ (253573314:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n05_014 200000 z_k09_n05_014 (fun i => ExtD.bitHeight 9 18290559 5 5 200000 (z_k09_n05_014 i)) = some 99356840683677529575463916359248384000000000000000000000000 := by
    rw [←height_k09_n05_014]
    exact evaluate_k09_n05_014
  have htracks : tracks 9 D_k09_n05_014 (scaleRows 200000 z_k09_n05_014) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 200000 (z_k09_n05_014 i))) := by
    exact ExtD.family5_tracks (k := 9) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k09_n05_014) (D := D_k09_n05_014)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k09_n05_014 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 99356840683677529575463916359248384000000000000000000000000) (A := fun i => ExtD.bitHeight 9 18290559 5 5 200000 (z_k09_n05_014 i)) (Z := z_k09_n05_014) (D := D_k09_n05_014) (t := plan_k09_n05_014)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n05_014 htracks
  exact hp.trans (price_k09_n05_014 hdet)

#print axioms rows_k09_n05_014

#print axioms normalized_k09_n05_014

#print axioms height_k09_n05_014

#print axioms evaluate_k09_n05_014

#print axioms chopped_k09_n05_014

#print axioms price_k09_n05_014

#print axioms sheet_k09_n05_014

def z_k09_n05_015 : intRows 5 := ![![39175,39175,39175,39175,43300],![33600,41600,41600,41600,41600],![31904,41600,41600,41600,43296],![36752,36752,41600,41600,43296],![38368,38368,38368,41600,43296]]

def a_k09_n05_015 : digs 5 := ![-13122000000000000,-13122000000000000,-13122000000000000,-13122000000000000,-13122000000000000]

def plan_k09_n05_015 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k09_n05_015 : ∀ i, ∑ j, z_k09_n05_015 i j = 200000 := by
  decide +kernel

theorem normalized_k09_n05_015 : normalized (scaleRows 200000 z_k09_n05_015) :=
  normalized_of_rows (by decide) rows_k09_n05_015

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n05_015 : a_k09_n05_015 = fun i => ExtD.bitHeight 9 18290559 5 5 200000 (z_k09_n05_015 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n05_015 : wideNumer (10^18) plan_k09_n05_015 200000 z_k09_n05_015 a_k09_n05_015 = some 97176161195140798924757603221565952000000000000000000000000 := by
  decide +kernel

theorem chopped_k09_n05_015 : Chopped (scaleRows 200000 z_k09_n05_015) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 200000 (z_k09_n05_015 i))) ((97176161195140798924757603221565952000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k09_n05_015]
  exact run_wide (by decide) (by decide) evaluate_k09_n05_015

theorem price_k09_n05_015 (hdet : (fullMatrix (scaleRows 200000 z_k09_n05_015)).det = (12888475484160000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k09_n05_015) * (normVol 4 * ((97176161195140798924757603221565952000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (105329087274:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n05_015 hdet (by decide +kernel)

theorem sheet_k09_n05_015 (hf : FiniteKK 9 4) {D_k09_n05_015 : Set (cube 4)} (hmeas : MeasurableSet D_k09_n05_015)
    (hasc : D_k09_n05_015 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k09_n05_015, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k09_n05_015)).det = (12888475484160000000:ℤ) / (200000^5:ℤ)) :
    sheet 9 (shell (scaleRows 200000 z_k09_n05_015) ∩ D_k09_n05_015) ≤ (105329087274:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n05_015 200000 z_k09_n05_015 (fun i => ExtD.bitHeight 9 18290559 5 5 200000 (z_k09_n05_015 i)) = some 97176161195140798924757603221565952000000000000000000000000 := by
    rw [←height_k09_n05_015]
    exact evaluate_k09_n05_015
  have htracks : tracks 9 D_k09_n05_015 (scaleRows 200000 z_k09_n05_015) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 200000 (z_k09_n05_015 i))) := by
    exact ExtD.family5_tracks (k := 9) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k09_n05_015) (D := D_k09_n05_015)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k09_n05_015 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 97176161195140798924757603221565952000000000000000000000000) (A := fun i => ExtD.bitHeight 9 18290559 5 5 200000 (z_k09_n05_015 i)) (Z := z_k09_n05_015) (D := D_k09_n05_015) (t := plan_k09_n05_015)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n05_015 htracks
  exact hp.trans (price_k09_n05_015 hdet)

#print axioms rows_k09_n05_015

#print axioms normalized_k09_n05_015

#print axioms height_k09_n05_015

#print axioms evaluate_k09_n05_015

#print axioms chopped_k09_n05_015

#print axioms price_k09_n05_015

#print axioms sheet_k09_n05_015

def z_k09_n05_016 : intRows 5 := ![![39175,39175,39175,39175,43300],![33600,41600,41600,41600,41600],![37600,37600,41600,41600,41600],![36752,36752,41600,41600,43296],![38368,38368,38368,41600,43296]]

def a_k09_n05_016 : digs 5 := ![-13122000000000000,-13122000000000000,-13122000000000000,-13122000000000000,-13122000000000000]

def plan_k09_n05_016 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k09_n05_016 : ∀ i, ∑ j, z_k09_n05_016 i j = 200000 := by
  decide +kernel

theorem normalized_k09_n05_016 : normalized (scaleRows 200000 z_k09_n05_016) :=
  normalized_of_rows (by decide) rows_k09_n05_016

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n05_016 : a_k09_n05_016 = fun i => ExtD.bitHeight 9 18290559 5 5 200000 (z_k09_n05_016 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n05_016 : wideNumer (10^18) plan_k09_n05_016 200000 z_k09_n05_016 a_k09_n05_016 = some 94870597845109008948881607834550272000000000000000000000000 := by
  decide +kernel

theorem chopped_k09_n05_016 : Chopped (scaleRows 200000 z_k09_n05_016) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 200000 (z_k09_n05_016 i))) ((94870597845109008948881607834550272000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k09_n05_016]
  exact run_wide (by decide) (by decide) evaluate_k09_n05_016

theorem price_k09_n05_016 (hdet : (fullMatrix (scaleRows 200000 z_k09_n05_016)).det = (-10634055680000000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k09_n05_016) * (normVol 4 * ((94870597845109008948881607834550272000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (84843309248:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n05_016 hdet (by decide +kernel)

theorem sheet_k09_n05_016 (hf : FiniteKK 9 4) {D_k09_n05_016 : Set (cube 4)} (hmeas : MeasurableSet D_k09_n05_016)
    (hasc : D_k09_n05_016 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k09_n05_016, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k09_n05_016)).det = (-10634055680000000000:ℤ) / (200000^5:ℤ)) :
    sheet 9 (shell (scaleRows 200000 z_k09_n05_016) ∩ D_k09_n05_016) ≤ (84843309248:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n05_016 200000 z_k09_n05_016 (fun i => ExtD.bitHeight 9 18290559 5 5 200000 (z_k09_n05_016 i)) = some 94870597845109008948881607834550272000000000000000000000000 := by
    rw [←height_k09_n05_016]
    exact evaluate_k09_n05_016
  have htracks : tracks 9 D_k09_n05_016 (scaleRows 200000 z_k09_n05_016) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 200000 (z_k09_n05_016 i))) := by
    exact ExtD.family5_tracks (k := 9) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k09_n05_016) (D := D_k09_n05_016)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k09_n05_016 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 94870597845109008948881607834550272000000000000000000000000) (A := fun i => ExtD.bitHeight 9 18290559 5 5 200000 (z_k09_n05_016 i)) (Z := z_k09_n05_016) (D := D_k09_n05_016) (t := plan_k09_n05_016)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n05_016 htracks
  exact hp.trans (price_k09_n05_016 hdet)

#print axioms rows_k09_n05_016

#print axioms normalized_k09_n05_016

#print axioms height_k09_n05_016

#print axioms evaluate_k09_n05_016

#print axioms chopped_k09_n05_016

#print axioms price_k09_n05_016

#print axioms sheet_k09_n05_016

def z_k09_n05_017 : intRows 5 := ![![117525,117525,117525,117525,129900],![100800,124800,124800,124800,124800],![112800,112800,124800,124800,124800],![116800,116800,116800,124800,124800],![115104,115104,115104,124800,129888]]

def a_k09_n05_017 : digs 5 := ![-39366000000000000,-39366000000000000,-39366000000000000,-39366000000000000,-39366000000000000]

def plan_k09_n05_017 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k09_n05_017 : ∀ i, ∑ j, z_k09_n05_017 i j = 600000 := by
  decide +kernel

theorem normalized_k09_n05_017 : normalized (scaleRows 600000 z_k09_n05_017) :=
  normalized_of_rows (by decide) rows_k09_n05_017

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n05_017 : a_k09_n05_017 = fun i => ExtD.bitHeight 9 18290559 5 5 600000 (z_k09_n05_017 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n05_017 : wideNumer (10^18) plan_k09_n05_017 600000 z_k09_n05_017 a_k09_n05_017 = some 834820296062871693251048001921639936000000000000000000000000 := by
  decide +kernel

theorem chopped_k09_n05_017 : Chopped (scaleRows 600000 z_k09_n05_017) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 600000 (z_k09_n05_017 i))) ((834820296062871693251048001921639936000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k09_n05_017]
  exact run_wide (by decide) (by decide) evaluate_k09_n05_017

theorem price_k09_n05_017 (hdet : (fullMatrix (scaleRows 600000 z_k09_n05_017)).det = (2132075520000000000000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k09_n05_017) * (normVol 4 * ((834820296062871693251048001921639936000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (68443755609:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n05_017 hdet (by decide +kernel)

theorem sheet_k09_n05_017 (hf : FiniteKK 9 4) {D_k09_n05_017 : Set (cube 4)} (hmeas : MeasurableSet D_k09_n05_017)
    (hasc : D_k09_n05_017 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k09_n05_017, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k09_n05_017)).det = (2132075520000000000000:ℤ) / (600000^5:ℤ)) :
    sheet 9 (shell (scaleRows 600000 z_k09_n05_017) ∩ D_k09_n05_017) ≤ (68443755609:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n05_017 600000 z_k09_n05_017 (fun i => ExtD.bitHeight 9 18290559 5 5 600000 (z_k09_n05_017 i)) = some 834820296062871693251048001921639936000000000000000000000000 := by
    rw [←height_k09_n05_017]
    exact evaluate_k09_n05_017
  have htracks : tracks 9 D_k09_n05_017 (scaleRows 600000 z_k09_n05_017) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 600000 (z_k09_n05_017 i))) := by
    exact ExtD.family5_tracks (k := 9) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k09_n05_017) (D := D_k09_n05_017)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k09_n05_017 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 834820296062871693251048001921639936000000000000000000000000) (A := fun i => ExtD.bitHeight 9 18290559 5 5 600000 (z_k09_n05_017 i)) (Z := z_k09_n05_017) (D := D_k09_n05_017) (t := plan_k09_n05_017)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n05_017 htracks
  exact hp.trans (price_k09_n05_017 hdet)

#print axioms rows_k09_n05_017

#print axioms normalized_k09_n05_017

#print axioms height_k09_n05_017

#print axioms evaluate_k09_n05_017

#print axioms chopped_k09_n05_017

#print axioms price_k09_n05_017

#print axioms sheet_k09_n05_017

def z_k09_n05_018 : intRows 5 := ![![4701,4701,4701,4701,5196],![4032,4992,4992,4992,4992],![4512,4512,4992,4992,4992],![4672,4672,4672,4992,4992],![4752,4752,4752,4752,4992]]

def a_k09_n05_018 : digs 5 := ![-1574640000000000,-1574640000000000,-1574640000000000,-1574640000000000,-1574640000000000]

def plan_k09_n05_018 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k09_n05_018 : ∀ i, ∑ j, z_k09_n05_018 i j = 24000 := by
  decide +kernel

theorem normalized_k09_n05_018 : normalized (scaleRows 24000 z_k09_n05_018) :=
  normalized_of_rows (by decide) rows_k09_n05_018

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n05_018 : a_k09_n05_018 = fun i => ExtD.bitHeight 9 18290559 5 5 24000 (z_k09_n05_018 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n05_018 : wideNumer (10^18) plan_k09_n05_018 24000 z_k09_n05_018 a_k09_n05_018 = some 1306962801497516376556695596334509260800000000000000000000 := by
  decide +kernel

theorem chopped_k09_n05_018 : Chopped (scaleRows 24000 z_k09_n05_018) (scaleVec 144000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 24000 (z_k09_n05_018 i))) ((1306962801497516376556695596334509260800000000000000000000:ℝ) / treeDenom 5 3 (10^18) 144000000000000) := by
  rw [←height_k09_n05_018]
  exact run_wide (by decide) (by decide) evaluate_k09_n05_018

theorem price_k09_n05_018 (hdet : (fullMatrix (scaleRows 24000 z_k09_n05_018)).det = (-180486144000000:ℤ) / (24000^5:ℤ)) :
    jac (scaleRows 24000 z_k09_n05_018) * (normVol 4 * ((1306962801497516376556695596334509260800000000000000000000:ℝ) / treeDenom 5 3 (10^18) 144000000000000)) ≤
      (55363737820:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n05_018 hdet (by decide +kernel)

theorem sheet_k09_n05_018 (hf : FiniteKK 9 4) {D_k09_n05_018 : Set (cube 4)} (hmeas : MeasurableSet D_k09_n05_018)
    (hasc : D_k09_n05_018 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k09_n05_018, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 24000 z_k09_n05_018)).det = (-180486144000000:ℤ) / (24000^5:ℤ)) :
    sheet 9 (shell (scaleRows 24000 z_k09_n05_018) ∩ D_k09_n05_018) ≤ (55363737820:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n05_018 24000 z_k09_n05_018 (fun i => ExtD.bitHeight 9 18290559 5 5 24000 (z_k09_n05_018 i)) = some 1306962801497516376556695596334509260800000000000000000000 := by
    rw [←height_k09_n05_018]
    exact evaluate_k09_n05_018
  have htracks : tracks 9 D_k09_n05_018 (scaleRows 24000 z_k09_n05_018) (scaleVec 144000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 24000 (z_k09_n05_018 i))) := by
    exact ExtD.family5_tracks (k := 9) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 24000) (Z := z_k09_n05_018) (D := D_k09_n05_018)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k09_n05_018 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 24000) (e := 144000000000000)
    (c := 1306962801497516376556695596334509260800000000000000000000) (A := fun i => ExtD.bitHeight 9 18290559 5 5 24000 (z_k09_n05_018 i)) (Z := z_k09_n05_018) (D := D_k09_n05_018) (t := plan_k09_n05_018)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n05_018 htracks
  exact hp.trans (price_k09_n05_018 hdet)

#print axioms rows_k09_n05_018

#print axioms normalized_k09_n05_018

#print axioms height_k09_n05_018

#print axioms evaluate_k09_n05_018

#print axioms chopped_k09_n05_018

#print axioms price_k09_n05_018

#print axioms sheet_k09_n05_018

def z_k09_n05_019 : intRows 5 := ![![300,300,300,300,300],![252,312,312,312,312],![282,282,312,312,312],![292,292,292,312,312],![297,297,297,297,312]]

def a_k09_n05_019 : digs 5 := ![-98415000000000,-98415000000000,-98415000000000,-98415000000000,-98415000000000]

def plan_k09_n05_019 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k09_n05_019 : ∀ i, ∑ j, z_k09_n05_019 i j = 1500 := by
  decide +kernel

theorem normalized_k09_n05_019 : normalized (scaleRows 1500 z_k09_n05_019) :=
  normalized_of_rows (by decide) rows_k09_n05_019

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n05_019 : a_k09_n05_019 = fun i => ExtD.bitHeight 9 18290559 5 5 1500 (z_k09_n05_019 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n05_019 : wideNumer (10^18) plan_k09_n05_019 1500 z_k09_n05_019 a_k09_n05_019 = some 4995718386077470097476475807938848000000000000000000000 := by
  decide +kernel

theorem chopped_k09_n05_019 : Chopped (scaleRows 1500 z_k09_n05_019) (scaleVec 9000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 1500 (z_k09_n05_019 i))) ((4995718386077470097476475807938848000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 9000000000000) := by
  rw [←height_k09_n05_019]
  exact run_wide (by decide) (by decide) evaluate_k09_n05_019

theorem price_k09_n05_019 (hdet : (fullMatrix (scaleRows 1500 z_k09_n05_019)).det = (162000000:ℤ) / (1500^5:ℤ)) :
    jac (scaleRows 1500 z_k09_n05_019) * (normVol 4 * ((4995718386077470097476475807938848000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 9000000000000)) ≤
      (50988372711:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n05_019 hdet (by decide +kernel)

theorem sheet_k09_n05_019 (hf : FiniteKK 9 4) {D_k09_n05_019 : Set (cube 4)} (hmeas : MeasurableSet D_k09_n05_019)
    (hasc : D_k09_n05_019 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k09_n05_019, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 1500 z_k09_n05_019)).det = (162000000:ℤ) / (1500^5:ℤ)) :
    sheet 9 (shell (scaleRows 1500 z_k09_n05_019) ∩ D_k09_n05_019) ≤ (50988372711:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n05_019 1500 z_k09_n05_019 (fun i => ExtD.bitHeight 9 18290559 5 5 1500 (z_k09_n05_019 i)) = some 4995718386077470097476475807938848000000000000000000000 := by
    rw [←height_k09_n05_019]
    exact evaluate_k09_n05_019
  have htracks : tracks 9 D_k09_n05_019 (scaleRows 1500 z_k09_n05_019) (scaleVec 9000000000000 (fun i => ExtD.bitHeight 9 18290559 5 5 1500 (z_k09_n05_019 i))) := by
    exact ExtD.family5_tracks (k := 9) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 1500) (Z := z_k09_n05_019) (D := D_k09_n05_019)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k09_n05_019 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 1500) (e := 9000000000000)
    (c := 4995718386077470097476475807938848000000000000000000000) (A := fun i => ExtD.bitHeight 9 18290559 5 5 1500 (z_k09_n05_019 i)) (Z := z_k09_n05_019) (D := D_k09_n05_019) (t := plan_k09_n05_019)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n05_019 htracks
  exact hp.trans (price_k09_n05_019 hdet)

#print axioms rows_k09_n05_019

#print axioms normalized_k09_n05_019

#print axioms height_k09_n05_019

#print axioms evaluate_k09_n05_019

#print axioms chopped_k09_n05_019

#print axioms price_k09_n05_019

#print axioms sheet_k09_n05_019

set_option maxRecDepth 16384 in
theorem units_k09_n05 : (212734462776+1779826266+10879424552+9842270191+9804118765+7896467536+37027229827+36895490569+29720485531+36853690842+29686898857+23947028619+252035875+252611058+253573314+105329087274+84843309248+68443755609+55363737820+50988372711) = rate 9 3 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k09_n05
    (hdet_k09_n05_000 : (fullMatrix (scaleRows 200000 z_k09_n05_000)).det = (24429614976057600000:ℤ) / (200000^5:ℤ))
    (hdet_k09_n05_001 : (fullMatrix (scaleRows 12500 z_k09_n05_001)).det = (-197262025000:ℤ) / (12500^5:ℤ))
    (hdet_k09_n05_002 : (fullMatrix (scaleRows 25000 z_k09_n05_002)).det = (39243977200000:ℤ) / (25000^5:ℤ))
    (hdet_k09_n05_003 : (fullMatrix (scaleRows 25000 z_k09_n05_003)).det = (-36087784800000:ℤ) / (25000^5:ℤ))
    (hdet_k09_n05_004 : (fullMatrix (scaleRows 25000 z_k09_n05_004)).det = (36087784800000:ℤ) / (25000^5:ℤ))
    (hdet_k09_n05_005 : (fullMatrix (scaleRows 25000 z_k09_n05_005)).det = (-29775400000000:ℤ) / (25000^5:ℤ))
    (hdet_k09_n05_006 : (fullMatrix (scaleRows 12500 z_k09_n05_006)).det = (4298191350000:ℤ) / (12500^5:ℤ))
    (hdet_k09_n05_007 : (fullMatrix (scaleRows 12500 z_k09_n05_007)).det = (-4298191350000:ℤ) / (12500^5:ℤ))
    (hdet_k09_n05_008 : (fullMatrix (scaleRows 12500 z_k09_n05_008)).det = (3546362500000:ℤ) / (12500^5:ℤ))
    (hdet_k09_n05_009 : (fullMatrix (scaleRows 12500 z_k09_n05_009)).det = (-4298191350000:ℤ) / (12500^5:ℤ))
    (hdet_k09_n05_010 : (fullMatrix (scaleRows 12500 z_k09_n05_010)).det = (3546362500000:ℤ) / (12500^5:ℤ))
    (hdet_k09_n05_011 : (fullMatrix (scaleRows 37500 z_k09_n05_011)).det = (-711028125000000:ℤ) / (37500^5:ℤ))
    (hdet_k09_n05_012 : (fullMatrix (scaleRows 200000 z_k09_n05_012)).det = (-30272137516800000:ℤ) / (200000^5:ℤ))
    (hdet_k09_n05_013 : (fullMatrix (scaleRows 200000 z_k09_n05_013)).det = (30309649459200000:ℤ) / (200000^5:ℤ))
    (hdet_k09_n05_014 : (fullMatrix (scaleRows 200000 z_k09_n05_014)).det = (-30347207884800000:ℤ) / (200000^5:ℤ))
    (hdet_k09_n05_015 : (fullMatrix (scaleRows 200000 z_k09_n05_015)).det = (12888475484160000000:ℤ) / (200000^5:ℤ))
    (hdet_k09_n05_016 : (fullMatrix (scaleRows 200000 z_k09_n05_016)).det = (-10634055680000000000:ℤ) / (200000^5:ℤ))
    (hdet_k09_n05_017 : (fullMatrix (scaleRows 600000 z_k09_n05_017)).det = (2132075520000000000000:ℤ) / (600000^5:ℤ))
    (hdet_k09_n05_018 : (fullMatrix (scaleRows 24000 z_k09_n05_018)).det = (-180486144000000:ℤ) / (24000^5:ℤ))
    (hdet_k09_n05_019 : (fullMatrix (scaleRows 1500 z_k09_n05_019)).det = (162000000:ℤ) / (1500^5:ℤ)) :
    (jac (scaleRows 200000 z_k09_n05_000) * (normVol 4 * ((103546207363695589680944252331612672000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 12500 z_k09_n05_001) * (normVol 4 * ((399675211755271451349502694859072000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 75000000000000))+jac (scaleRows 25000 z_k09_n05_002) * (normVol 4 * ((1571867624248621377479287563101472000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000))+jac (scaleRows 25000 z_k09_n05_003) * (normVol 4 * ((1546386742405386830112840669495096000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000))+jac (scaleRows 25000 z_k09_n05_004) * (normVol 4 * ((1540392509660886333459153231072624000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000))+jac (scaleRows 25000 z_k09_n05_005) * (normVol 4 * ((1503689989878478361200602977092008000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000))+jac (scaleRows 12500 z_k09_n05_006) * (normVol 4 * ((381600174973404913105365647413776000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 75000000000000))+jac (scaleRows 12500 z_k09_n05_007) * (normVol 4 * ((380242478912402034091332311933448000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 75000000000000))+jac (scaleRows 12500 z_k09_n05_008) * (normVol 4 * ((371232391632636203406315322609068000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 75000000000000))+jac (scaleRows 12500 z_k09_n05_009) * (normVol 4 * ((379811693701512349997080738560120000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 75000000000000))+jac (scaleRows 12500 z_k09_n05_010) * (normVol 4 * ((370812867495024961704638484264672000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 75000000000000))+jac (scaleRows 37500 z_k09_n05_011) * (normVol 4 * ((3262771992941848090076141212559262000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 225000000000000))+jac (scaleRows 200000 z_k09_n05_012) * (normVol 4 * ((98999327088864696382391999329473024000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k09_n05_013) * (normVol 4 * ((99102454711369694747463544541222400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k09_n05_014) * (normVol 4 * ((99356840683677529575463916359248384000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k09_n05_015) * (normVol 4 * ((97176161195140798924757603221565952000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k09_n05_016) * (normVol 4 * ((94870597845109008948881607834550272000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 600000 z_k09_n05_017) * (normVol 4 * ((834820296062871693251048001921639936000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 24000 z_k09_n05_018) * (normVol 4 * ((1306962801497516376556695596334509260800000000000000000000:ℝ) / treeDenom 5 3 (10^18) 144000000000000))+jac (scaleRows 1500 z_k09_n05_019) * (normVol 4 * ((4995718386077470097476475807938848000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 9000000000000))) ≤ (rate 9 3:ℝ) / 10^14 := by
  calc
    _ ≤ ((212734462776:ℝ) / 10^14+(1779826266:ℝ) / 10^14+(10879424552:ℝ) / 10^14+(9842270191:ℝ) / 10^14+(9804118765:ℝ) / 10^14+(7896467536:ℝ) / 10^14+(37027229827:ℝ) / 10^14+(36895490569:ℝ) / 10^14+(29720485531:ℝ) / 10^14+(36853690842:ℝ) / 10^14+(29686898857:ℝ) / 10^14+(23947028619:ℝ) / 10^14+(252035875:ℝ) / 10^14+(252611058:ℝ) / 10^14+(253573314:ℝ) / 10^14+(105329087274:ℝ) / 10^14+(84843309248:ℝ) / 10^14+(68443755609:ℝ) / 10^14+(55363737820:ℝ) / 10^14+(50988372711:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k09_n05_000 hdet_k09_n05_000) (price_k09_n05_001 hdet_k09_n05_001)) (price_k09_n05_002 hdet_k09_n05_002)) (price_k09_n05_003 hdet_k09_n05_003)) (price_k09_n05_004 hdet_k09_n05_004)) (price_k09_n05_005 hdet_k09_n05_005)) (price_k09_n05_006 hdet_k09_n05_006)) (price_k09_n05_007 hdet_k09_n05_007)) (price_k09_n05_008 hdet_k09_n05_008)) (price_k09_n05_009 hdet_k09_n05_009)) (price_k09_n05_010 hdet_k09_n05_010)) (price_k09_n05_011 hdet_k09_n05_011)) (price_k09_n05_012 hdet_k09_n05_012)) (price_k09_n05_013 hdet_k09_n05_013)) (price_k09_n05_014 hdet_k09_n05_014)) (price_k09_n05_015 hdet_k09_n05_015)) (price_k09_n05_016 hdet_k09_n05_016)) (price_k09_n05_017 hdet_k09_n05_017)) (price_k09_n05_018 hdet_k09_n05_018)) (price_k09_n05_019 hdet_k09_n05_019)
    _ = _ := by rw [←units_k09_n05]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k09_n05

#print axioms price_group_k09_n05

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k09_n05
    (hf : FiniteKK 9 4)
    {D_k09_n05_000 : Set (cube 4)}
    (hmeas_k09_n05_000 : MeasurableSet D_k09_n05_000)
    (hasc_k09_n05_000 : D_k09_n05_000 ⊆ ascending 4)
    (hgeom_k09_n05_000 : ∀ x ∈ D_k09_n05_000, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 4 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k09_n05_000 : (fullMatrix (scaleRows 200000 z_k09_n05_000)).det = (24429614976057600000:ℤ) / (200000^5:ℤ))
    {D_k09_n05_001 : Set (cube 4)}
    (hmeas_k09_n05_001 : MeasurableSet D_k09_n05_001)
    (hasc_k09_n05_001 : D_k09_n05_001 ⊆ ascending 4)
    (hgeom_k09_n05_001 : ∀ x ∈ D_k09_n05_001, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k09_n05_001 : (fullMatrix (scaleRows 12500 z_k09_n05_001)).det = (-197262025000:ℤ) / (12500^5:ℤ))
    {D_k09_n05_002 : Set (cube 4)}
    (hmeas_k09_n05_002 : MeasurableSet D_k09_n05_002)
    (hasc_k09_n05_002 : D_k09_n05_002 ⊆ ascending 4)
    (hgeom_k09_n05_002 : ∀ x ∈ D_k09_n05_002, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k09_n05_002 : (fullMatrix (scaleRows 25000 z_k09_n05_002)).det = (39243977200000:ℤ) / (25000^5:ℤ))
    {D_k09_n05_003 : Set (cube 4)}
    (hmeas_k09_n05_003 : MeasurableSet D_k09_n05_003)
    (hasc_k09_n05_003 : D_k09_n05_003 ⊆ ascending 4)
    (hgeom_k09_n05_003 : ∀ x ∈ D_k09_n05_003, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k09_n05_003 : (fullMatrix (scaleRows 25000 z_k09_n05_003)).det = (-36087784800000:ℤ) / (25000^5:ℤ))
    {D_k09_n05_004 : Set (cube 4)}
    (hmeas_k09_n05_004 : MeasurableSet D_k09_n05_004)
    (hasc_k09_n05_004 : D_k09_n05_004 ⊆ ascending 4)
    (hgeom_k09_n05_004 : ∀ x ∈ D_k09_n05_004, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k09_n05_004 : (fullMatrix (scaleRows 25000 z_k09_n05_004)).det = (36087784800000:ℤ) / (25000^5:ℤ))
    {D_k09_n05_005 : Set (cube 4)}
    (hmeas_k09_n05_005 : MeasurableSet D_k09_n05_005)
    (hasc_k09_n05_005 : D_k09_n05_005 ⊆ ascending 4)
    (hgeom_k09_n05_005 : ∀ x ∈ D_k09_n05_005, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k09_n05_005 : (fullMatrix (scaleRows 25000 z_k09_n05_005)).det = (-29775400000000:ℤ) / (25000^5:ℤ))
    {D_k09_n05_006 : Set (cube 4)}
    (hmeas_k09_n05_006 : MeasurableSet D_k09_n05_006)
    (hasc_k09_n05_006 : D_k09_n05_006 ⊆ ascending 4)
    (hgeom_k09_n05_006 : ∀ x ∈ D_k09_n05_006, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k09_n05_006 : (fullMatrix (scaleRows 12500 z_k09_n05_006)).det = (4298191350000:ℤ) / (12500^5:ℤ))
    {D_k09_n05_007 : Set (cube 4)}
    (hmeas_k09_n05_007 : MeasurableSet D_k09_n05_007)
    (hasc_k09_n05_007 : D_k09_n05_007 ⊆ ascending 4)
    (hgeom_k09_n05_007 : ∀ x ∈ D_k09_n05_007, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k09_n05_007 : (fullMatrix (scaleRows 12500 z_k09_n05_007)).det = (-4298191350000:ℤ) / (12500^5:ℤ))
    {D_k09_n05_008 : Set (cube 4)}
    (hmeas_k09_n05_008 : MeasurableSet D_k09_n05_008)
    (hasc_k09_n05_008 : D_k09_n05_008 ⊆ ascending 4)
    (hgeom_k09_n05_008 : ∀ x ∈ D_k09_n05_008, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k09_n05_008 : (fullMatrix (scaleRows 12500 z_k09_n05_008)).det = (3546362500000:ℤ) / (12500^5:ℤ))
    {D_k09_n05_009 : Set (cube 4)}
    (hmeas_k09_n05_009 : MeasurableSet D_k09_n05_009)
    (hasc_k09_n05_009 : D_k09_n05_009 ⊆ ascending 4)
    (hgeom_k09_n05_009 : ∀ x ∈ D_k09_n05_009, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k09_n05_009 : (fullMatrix (scaleRows 12500 z_k09_n05_009)).det = (-4298191350000:ℤ) / (12500^5:ℤ))
    {D_k09_n05_010 : Set (cube 4)}
    (hmeas_k09_n05_010 : MeasurableSet D_k09_n05_010)
    (hasc_k09_n05_010 : D_k09_n05_010 ⊆ ascending 4)
    (hgeom_k09_n05_010 : ∀ x ∈ D_k09_n05_010, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k09_n05_010 : (fullMatrix (scaleRows 12500 z_k09_n05_010)).det = (3546362500000:ℤ) / (12500^5:ℤ))
    {D_k09_n05_011 : Set (cube 4)}
    (hmeas_k09_n05_011 : MeasurableSet D_k09_n05_011)
    (hasc_k09_n05_011 : D_k09_n05_011 ⊆ ascending 4)
    (hgeom_k09_n05_011 : ∀ x ∈ D_k09_n05_011, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k09_n05_011 : (fullMatrix (scaleRows 37500 z_k09_n05_011)).det = (-711028125000000:ℤ) / (37500^5:ℤ))
    {D_k09_n05_012 : Set (cube 4)}
    (hmeas_k09_n05_012 : MeasurableSet D_k09_n05_012)
    (hasc_k09_n05_012 : D_k09_n05_012 ⊆ ascending 4)
    (hgeom_k09_n05_012 : ∀ x ∈ D_k09_n05_012, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k09_n05_012 : (fullMatrix (scaleRows 200000 z_k09_n05_012)).det = (-30272137516800000:ℤ) / (200000^5:ℤ))
    {D_k09_n05_013 : Set (cube 4)}
    (hmeas_k09_n05_013 : MeasurableSet D_k09_n05_013)
    (hasc_k09_n05_013 : D_k09_n05_013 ⊆ ascending 4)
    (hgeom_k09_n05_013 : ∀ x ∈ D_k09_n05_013, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k09_n05_013 : (fullMatrix (scaleRows 200000 z_k09_n05_013)).det = (30309649459200000:ℤ) / (200000^5:ℤ))
    {D_k09_n05_014 : Set (cube 4)}
    (hmeas_k09_n05_014 : MeasurableSet D_k09_n05_014)
    (hasc_k09_n05_014 : D_k09_n05_014 ⊆ ascending 4)
    (hgeom_k09_n05_014 : ∀ x ∈ D_k09_n05_014, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k09_n05_014 : (fullMatrix (scaleRows 200000 z_k09_n05_014)).det = (-30347207884800000:ℤ) / (200000^5:ℤ))
    {D_k09_n05_015 : Set (cube 4)}
    (hmeas_k09_n05_015 : MeasurableSet D_k09_n05_015)
    (hasc_k09_n05_015 : D_k09_n05_015 ⊆ ascending 4)
    (hgeom_k09_n05_015 : ∀ x ∈ D_k09_n05_015, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k09_n05_015 : (fullMatrix (scaleRows 200000 z_k09_n05_015)).det = (12888475484160000000:ℤ) / (200000^5:ℤ))
    {D_k09_n05_016 : Set (cube 4)}
    (hmeas_k09_n05_016 : MeasurableSet D_k09_n05_016)
    (hasc_k09_n05_016 : D_k09_n05_016 ⊆ ascending 4)
    (hgeom_k09_n05_016 : ∀ x ∈ D_k09_n05_016, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k09_n05_016 : (fullMatrix (scaleRows 200000 z_k09_n05_016)).det = (-10634055680000000000:ℤ) / (200000^5:ℤ))
    {D_k09_n05_017 : Set (cube 4)}
    (hmeas_k09_n05_017 : MeasurableSet D_k09_n05_017)
    (hasc_k09_n05_017 : D_k09_n05_017 ⊆ ascending 4)
    (hgeom_k09_n05_017 : ∀ x ∈ D_k09_n05_017, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k09_n05_017 : (fullMatrix (scaleRows 600000 z_k09_n05_017)).det = (2132075520000000000000:ℤ) / (600000^5:ℤ))
    {D_k09_n05_018 : Set (cube 4)}
    (hmeas_k09_n05_018 : MeasurableSet D_k09_n05_018)
    (hasc_k09_n05_018 : D_k09_n05_018 ⊆ ascending 4)
    (hgeom_k09_n05_018 : ∀ x ∈ D_k09_n05_018, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k09_n05_018 : (fullMatrix (scaleRows 24000 z_k09_n05_018)).det = (-180486144000000:ℤ) / (24000^5:ℤ))
    {D_k09_n05_019 : Set (cube 4)}
    (hmeas_k09_n05_019 : MeasurableSet D_k09_n05_019)
    (hasc_k09_n05_019 : D_k09_n05_019 ⊆ ascending 4)
    (hgeom_k09_n05_019 : ∀ x ∈ D_k09_n05_019, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 9) (finish x) 5 ∧ readsCut 9 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k09_n05_019 : (fullMatrix (scaleRows 1500 z_k09_n05_019)).det = (162000000:ℤ) / (1500^5:ℤ)) :
    (sheet 9 (shell (scaleRows 200000 z_k09_n05_000) ∩ D_k09_n05_000)+sheet 9 (shell (scaleRows 12500 z_k09_n05_001) ∩ D_k09_n05_001)+sheet 9 (shell (scaleRows 25000 z_k09_n05_002) ∩ D_k09_n05_002)+sheet 9 (shell (scaleRows 25000 z_k09_n05_003) ∩ D_k09_n05_003)+sheet 9 (shell (scaleRows 25000 z_k09_n05_004) ∩ D_k09_n05_004)+sheet 9 (shell (scaleRows 25000 z_k09_n05_005) ∩ D_k09_n05_005)+sheet 9 (shell (scaleRows 12500 z_k09_n05_006) ∩ D_k09_n05_006)+sheet 9 (shell (scaleRows 12500 z_k09_n05_007) ∩ D_k09_n05_007)+sheet 9 (shell (scaleRows 12500 z_k09_n05_008) ∩ D_k09_n05_008)+sheet 9 (shell (scaleRows 12500 z_k09_n05_009) ∩ D_k09_n05_009)+sheet 9 (shell (scaleRows 12500 z_k09_n05_010) ∩ D_k09_n05_010)+sheet 9 (shell (scaleRows 37500 z_k09_n05_011) ∩ D_k09_n05_011)+sheet 9 (shell (scaleRows 200000 z_k09_n05_012) ∩ D_k09_n05_012)+sheet 9 (shell (scaleRows 200000 z_k09_n05_013) ∩ D_k09_n05_013)+sheet 9 (shell (scaleRows 200000 z_k09_n05_014) ∩ D_k09_n05_014)+sheet 9 (shell (scaleRows 200000 z_k09_n05_015) ∩ D_k09_n05_015)+sheet 9 (shell (scaleRows 200000 z_k09_n05_016) ∩ D_k09_n05_016)+sheet 9 (shell (scaleRows 600000 z_k09_n05_017) ∩ D_k09_n05_017)+sheet 9 (shell (scaleRows 24000 z_k09_n05_018) ∩ D_k09_n05_018)+sheet 9 (shell (scaleRows 1500 z_k09_n05_019) ∩ D_k09_n05_019)) ≤ (rate 9 3:ℝ) / 10^14 := by
  calc
    _ ≤ ((212734462776:ℝ) / 10^14+(1779826266:ℝ) / 10^14+(10879424552:ℝ) / 10^14+(9842270191:ℝ) / 10^14+(9804118765:ℝ) / 10^14+(7896467536:ℝ) / 10^14+(37027229827:ℝ) / 10^14+(36895490569:ℝ) / 10^14+(29720485531:ℝ) / 10^14+(36853690842:ℝ) / 10^14+(29686898857:ℝ) / 10^14+(23947028619:ℝ) / 10^14+(252035875:ℝ) / 10^14+(252611058:ℝ) / 10^14+(253573314:ℝ) / 10^14+(105329087274:ℝ) / 10^14+(84843309248:ℝ) / 10^14+(68443755609:ℝ) / 10^14+(55363737820:ℝ) / 10^14+(50988372711:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k09_n05_000 hf hmeas_k09_n05_000 hasc_k09_n05_000 hgeom_k09_n05_000 hdet_k09_n05_000) (sheet_k09_n05_001 hf hmeas_k09_n05_001 hasc_k09_n05_001 hgeom_k09_n05_001 hdet_k09_n05_001)) (sheet_k09_n05_002 hf hmeas_k09_n05_002 hasc_k09_n05_002 hgeom_k09_n05_002 hdet_k09_n05_002)) (sheet_k09_n05_003 hf hmeas_k09_n05_003 hasc_k09_n05_003 hgeom_k09_n05_003 hdet_k09_n05_003)) (sheet_k09_n05_004 hf hmeas_k09_n05_004 hasc_k09_n05_004 hgeom_k09_n05_004 hdet_k09_n05_004)) (sheet_k09_n05_005 hf hmeas_k09_n05_005 hasc_k09_n05_005 hgeom_k09_n05_005 hdet_k09_n05_005)) (sheet_k09_n05_006 hf hmeas_k09_n05_006 hasc_k09_n05_006 hgeom_k09_n05_006 hdet_k09_n05_006)) (sheet_k09_n05_007 hf hmeas_k09_n05_007 hasc_k09_n05_007 hgeom_k09_n05_007 hdet_k09_n05_007)) (sheet_k09_n05_008 hf hmeas_k09_n05_008 hasc_k09_n05_008 hgeom_k09_n05_008 hdet_k09_n05_008)) (sheet_k09_n05_009 hf hmeas_k09_n05_009 hasc_k09_n05_009 hgeom_k09_n05_009 hdet_k09_n05_009)) (sheet_k09_n05_010 hf hmeas_k09_n05_010 hasc_k09_n05_010 hgeom_k09_n05_010 hdet_k09_n05_010)) (sheet_k09_n05_011 hf hmeas_k09_n05_011 hasc_k09_n05_011 hgeom_k09_n05_011 hdet_k09_n05_011)) (sheet_k09_n05_012 hf hmeas_k09_n05_012 hasc_k09_n05_012 hgeom_k09_n05_012 hdet_k09_n05_012)) (sheet_k09_n05_013 hf hmeas_k09_n05_013 hasc_k09_n05_013 hgeom_k09_n05_013 hdet_k09_n05_013)) (sheet_k09_n05_014 hf hmeas_k09_n05_014 hasc_k09_n05_014 hgeom_k09_n05_014 hdet_k09_n05_014)) (sheet_k09_n05_015 hf hmeas_k09_n05_015 hasc_k09_n05_015 hgeom_k09_n05_015 hdet_k09_n05_015)) (sheet_k09_n05_016 hf hmeas_k09_n05_016 hasc_k09_n05_016 hgeom_k09_n05_016 hdet_k09_n05_016)) (sheet_k09_n05_017 hf hmeas_k09_n05_017 hasc_k09_n05_017 hgeom_k09_n05_017 hdet_k09_n05_017)) (sheet_k09_n05_018 hf hmeas_k09_n05_018 hasc_k09_n05_018 hgeom_k09_n05_018 hdet_k09_n05_018)) (sheet_k09_n05_019 hf hmeas_k09_n05_019 hasc_k09_n05_019 hgeom_k09_n05_019 hdet_k09_n05_019)
    _ = _ := by rw [←units_k09_n05]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k09_n05

end
end PrimeGap37.ExtM

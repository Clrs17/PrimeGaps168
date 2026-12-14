import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k15_n04_000 : intRows 4 := ![![22031,22031,22031,33907],![20800,20800,20800,37600],![20800,22031,22031,35138],![20800,20800,23262,35138]]

def a_k15_n04_000 : digs 4 := ![-81861720000000,14304000000000,-49806480000000,-49806480000000]

def plan_k15_n04_000 : MidPlan 4 4 := (.node 0 1 (.node 1 3 (.node 0 3 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k15_n04_000 : ∀ i, ∑ j, z_k15_n04_000 i j = 100000 := by
  decide +kernel

theorem normalized_k15_n04_000 : normalized (scaleRows 100000 z_k15_n04_000) :=
  normalized_of_rows (by decide) rows_k15_n04_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n04_000 : a_k15_n04_000 = fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n04_000 : wideNumer (10^18) plan_k15_n04_000 100000 z_k15_n04_000 a_k15_n04_000 = some 275592545158937423574332664317367010713600000000000000 := by
  decide +kernel

theorem chopped_k15_n04_000 : Chopped (scaleRows 100000 z_k15_n04_000) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_000 i))) ((275592545158937423574332664317367010713600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k15_n04_000]
  exact run_wide (by decide) (by decide) evaluate_k15_n04_000

theorem price_k15_n04_000 (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_000)).det = (373081878200000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k15_n04_000) * (normVol 3 * ((275592545158937423574332664317367010713600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (96844883:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n04_000 hdet (by decide +kernel)

theorem sheet_k15_n04_000 (hf : FiniteKK 15 3) {D_k15_n04_000 : Set (cube 3)} (hmeas : MeasurableSet D_k15_n04_000)
    (hasc : D_k15_n04_000 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k15_n04_000, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_000)).det = (373081878200000:ℤ) / (100000^4:ℤ)) :
    sheet 15 (shell (scaleRows 100000 z_k15_n04_000) ∩ D_k15_n04_000) ≤ (96844883:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n04_000 100000 z_k15_n04_000 (fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_000 i)) = some 275592545158937423574332664317367010713600000000000000 := by
    rw [←height_k15_n04_000]
    exact evaluate_k15_n04_000
  have htracks : tracks 15 D_k15_n04_000 (scaleRows 100000 z_k15_n04_000) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_000 i))) := by
    exact ExtD.family4_tracks (k := 15) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k15_n04_000) (D := D_k15_n04_000)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k15_n04_000 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 275592545158937423574332664317367010713600000000000000) (A := fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_000 i)) (Z := z_k15_n04_000) (D := D_k15_n04_000) (t := plan_k15_n04_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n04_000 htracks
  exact hp.trans (price_k15_n04_000 hdet)

#print axioms rows_k15_n04_000

#print axioms normalized_k15_n04_000

#print axioms height_k15_n04_000

#print axioms evaluate_k15_n04_000

#print axioms chopped_k15_n04_000

#print axioms price_k15_n04_000

#print axioms sheet_k15_n04_000

def z_k15_n04_001 : intRows 4 := ![![18636,22031,22031,37302],![20800,20800,20800,37600],![20800,22031,22031,35138],![20800,20800,23262,35138]]

def a_k15_n04_001 : digs 4 := ![6544080000000,14304000000000,-49806480000000,-49806480000000]

def plan_k15_n04_001 : MidPlan 4 4 := (.node 0 3 (.node 1 3 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k15_n04_001 : ∀ i, ∑ j, z_k15_n04_001 i j = 100000 := by
  decide +kernel

theorem normalized_k15_n04_001 : normalized (scaleRows 100000 z_k15_n04_001) :=
  normalized_of_rows (by decide) rows_k15_n04_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n04_001 : a_k15_n04_001 = fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n04_001 : wideNumer (10^18) plan_k15_n04_001 100000 z_k15_n04_001 a_k15_n04_001 = some 82888349356647792835697266253621321932800000000000000 := by
  decide +kernel

theorem chopped_k15_n04_001 : Chopped (scaleRows 100000 z_k15_n04_001) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_001 i))) ((82888349356647792835697266253621321932800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k15_n04_001]
  exact run_wide (by decide) (by decide) evaluate_k15_n04_001

theorem price_k15_n04_001 (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_001)).det = (-655848240800000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k15_n04_001) * (normVol 3 * ((82888349356647792835697266253621321932800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (51203766:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n04_001 hdet (by decide +kernel)

theorem sheet_k15_n04_001 (hf : FiniteKK 15 3) {D_k15_n04_001 : Set (cube 3)} (hmeas : MeasurableSet D_k15_n04_001)
    (hasc : D_k15_n04_001 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k15_n04_001, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_001)).det = (-655848240800000:ℤ) / (100000^4:ℤ)) :
    sheet 15 (shell (scaleRows 100000 z_k15_n04_001) ∩ D_k15_n04_001) ≤ (51203766:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n04_001 100000 z_k15_n04_001 (fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_001 i)) = some 82888349356647792835697266253621321932800000000000000 := by
    rw [←height_k15_n04_001]
    exact evaluate_k15_n04_001
  have htracks : tracks 15 D_k15_n04_001 (scaleRows 100000 z_k15_n04_001) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_001 i))) := by
    exact ExtD.family4_tracks (k := 15) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k15_n04_001) (D := D_k15_n04_001)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k15_n04_001 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 82888349356647792835697266253621321932800000000000000) (A := fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_001 i)) (Z := z_k15_n04_001) (D := D_k15_n04_001) (t := plan_k15_n04_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n04_001 htracks
  exact hp.trans (price_k15_n04_001 hdet)

#print axioms rows_k15_n04_001

#print axioms normalized_k15_n04_001

#print axioms height_k15_n04_001

#print axioms evaluate_k15_n04_001

#print axioms chopped_k15_n04_001

#print axioms price_k15_n04_001

#print axioms sheet_k15_n04_001

def z_k15_n04_002 : intRows 4 := ![![18636,22031,22031,37302],![20800,20800,20800,37600],![20800,20800,23262,35138],![18636,20800,23262,37302]]

def a_k15_n04_002 : digs 4 := ![6544080000000,14304000000000,-49806480000000,6544080000000]

def plan_k15_n04_002 : MidPlan 4 4 := (.node 0 2 (.node 1 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k15_n04_002 : ∀ i, ∑ j, z_k15_n04_002 i j = 100000 := by
  decide +kernel

theorem normalized_k15_n04_002 : normalized (scaleRows 100000 z_k15_n04_002) :=
  normalized_of_rows (by decide) rows_k15_n04_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n04_002 : a_k15_n04_002 = fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n04_002 : wideNumer (10^18) plan_k15_n04_002 100000 z_k15_n04_002 a_k15_n04_002 = some 24853096864317113392062685060500671692800000000000000 := by
  decide +kernel

theorem chopped_k15_n04_002 : Chopped (scaleRows 100000 z_k15_n04_002) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_002 i))) ((24853096864317113392062685060500671692800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k15_n04_002]
  exact run_wide (by decide) (by decide) evaluate_k15_n04_002

theorem price_k15_n04_002 (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_002)).det = (-655848240800000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k15_n04_002) * (normVol 3 * ((24853096864317113392062685060500671692800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (15352848:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n04_002 hdet (by decide +kernel)

theorem sheet_k15_n04_002 (hf : FiniteKK 15 3) {D_k15_n04_002 : Set (cube 3)} (hmeas : MeasurableSet D_k15_n04_002)
    (hasc : D_k15_n04_002 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k15_n04_002, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_002)).det = (-655848240800000:ℤ) / (100000^4:ℤ)) :
    sheet 15 (shell (scaleRows 100000 z_k15_n04_002) ∩ D_k15_n04_002) ≤ (15352848:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n04_002 100000 z_k15_n04_002 (fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_002 i)) = some 24853096864317113392062685060500671692800000000000000 := by
    rw [←height_k15_n04_002]
    exact evaluate_k15_n04_002
  have htracks : tracks 15 D_k15_n04_002 (scaleRows 100000 z_k15_n04_002) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_002 i))) := by
    exact ExtD.family4_tracks (k := 15) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k15_n04_002) (D := D_k15_n04_002)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k15_n04_002 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 24853096864317113392062685060500671692800000000000000) (A := fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_002 i)) (Z := z_k15_n04_002) (D := D_k15_n04_002) (t := plan_k15_n04_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n04_002 htracks
  exact hp.trans (price_k15_n04_002 hdet)

#print axioms rows_k15_n04_002

#print axioms normalized_k15_n04_002

#print axioms height_k15_n04_002

#print axioms evaluate_k15_n04_002

#print axioms chopped_k15_n04_002

#print axioms price_k15_n04_002

#print axioms sheet_k15_n04_002

def z_k15_n04_003 : intRows 4 := ![![18636,22031,22031,37302],![20800,20800,20800,37600],![18636,20800,20800,39764],![18636,20800,23262,37302]]

def a_k15_n04_003 : digs 4 := ![6544080000000,14304000000000,70654560000000,6544080000000]

def plan_k15_n04_003 : MidPlan 4 4 := (.node 2 3 (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf))) (.node 1 2 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k15_n04_003 : ∀ i, ∑ j, z_k15_n04_003 i j = 100000 := by
  decide +kernel

theorem normalized_k15_n04_003 : normalized (scaleRows 100000 z_k15_n04_003) :=
  normalized_of_rows (by decide) rows_k15_n04_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n04_003 : a_k15_n04_003 = fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n04_003 : wideNumer (10^18) plan_k15_n04_003 100000 z_k15_n04_003 a_k15_n04_003 = some 131946429982339817757735215907374108467200000000000000 := by
  decide +kernel

theorem chopped_k15_n04_003 : Chopped (scaleRows 100000 z_k15_n04_003) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_003 i))) ((131946429982339817757735215907374108467200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k15_n04_003]
  exact run_wide (by decide) (by decide) evaluate_k15_n04_003

theorem price_k15_n04_003 (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_003)).det = (655848240800000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k15_n04_003) * (normVol 3 * ((131946429982339817757735215907374108467200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (81509093:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n04_003 hdet (by decide +kernel)

theorem sheet_k15_n04_003 (hf : FiniteKK 15 3) {D_k15_n04_003 : Set (cube 3)} (hmeas : MeasurableSet D_k15_n04_003)
    (hasc : D_k15_n04_003 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k15_n04_003, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_003)).det = (655848240800000:ℤ) / (100000^4:ℤ)) :
    sheet 15 (shell (scaleRows 100000 z_k15_n04_003) ∩ D_k15_n04_003) ≤ (81509093:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n04_003 100000 z_k15_n04_003 (fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_003 i)) = some 131946429982339817757735215907374108467200000000000000 := by
    rw [←height_k15_n04_003]
    exact evaluate_k15_n04_003
  have htracks : tracks 15 D_k15_n04_003 (scaleRows 100000 z_k15_n04_003) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_003 i))) := by
    exact ExtD.family4_tracks (k := 15) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k15_n04_003) (D := D_k15_n04_003)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k15_n04_003 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 131946429982339817757735215907374108467200000000000000) (A := fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_003 i)) (Z := z_k15_n04_003) (D := D_k15_n04_003) (t := plan_k15_n04_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n04_003 htracks
  exact hp.trans (price_k15_n04_003 hdet)

#print axioms rows_k15_n04_003

#print axioms normalized_k15_n04_003

#print axioms height_k15_n04_003

#print axioms evaluate_k15_n04_003

#print axioms chopped_k15_n04_003

#print axioms price_k15_n04_003

#print axioms sheet_k15_n04_003

def z_k15_n04_004 : intRows 4 := ![![9318,9318,12713,18651],![10400,10400,10400,18800],![10400,10400,11631,17569],![9318,10400,11631,18651]]

def a_k15_n04_004 : digs 4 := ![3272040000000,7152000000000,-24903240000000,3272040000000]

def plan_k15_n04_004 : MidPlan 4 4 := (.node 0 1 (.node 1 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k15_n04_004 : ∀ i, ∑ j, z_k15_n04_004 i j = 50000 := by
  decide +kernel

theorem normalized_k15_n04_004 : normalized (scaleRows 50000 z_k15_n04_004) :=
  normalized_of_rows (by decide) rows_k15_n04_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n04_004 : a_k15_n04_004 = fun i => ExtD.bitHeight 15 383 0 0 50000 (z_k15_n04_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n04_004 : wideNumer (10^18) plan_k15_n04_004 50000 z_k15_n04_004 a_k15_n04_004 = some 6470283148513826459735503081614731212800000000000000 := by
  decide +kernel

theorem chopped_k15_n04_004 : Chopped (scaleRows 50000 z_k15_n04_004) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 383 0 0 50000 (z_k15_n04_004 i))) ((6470283148513826459735503081614731212800000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k15_n04_004]
  exact run_wide (by decide) (by decide) evaluate_k15_n04_004

theorem price_k15_n04_004 (hdet : (fullMatrix (scaleRows 50000 z_k15_n04_004)).det = (72058062200000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k15_n04_004) * (normVol 3 * ((6470283148513826459735503081614731212800000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (28105473:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n04_004 hdet (by decide +kernel)

theorem sheet_k15_n04_004 (hf : FiniteKK 15 3) {D_k15_n04_004 : Set (cube 3)} (hmeas : MeasurableSet D_k15_n04_004)
    (hasc : D_k15_n04_004 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k15_n04_004, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k15_n04_004)).det = (72058062200000:ℤ) / (50000^4:ℤ)) :
    sheet 15 (shell (scaleRows 50000 z_k15_n04_004) ∩ D_k15_n04_004) ≤ (28105473:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n04_004 50000 z_k15_n04_004 (fun i => ExtD.bitHeight 15 383 0 0 50000 (z_k15_n04_004 i)) = some 6470283148513826459735503081614731212800000000000000 := by
    rw [←height_k15_n04_004]
    exact evaluate_k15_n04_004
  have htracks : tracks 15 D_k15_n04_004 (scaleRows 50000 z_k15_n04_004) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 383 0 0 50000 (z_k15_n04_004 i))) := by
    exact ExtD.family4_tracks (k := 15) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k15_n04_004) (D := D_k15_n04_004)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k15_n04_004 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 6470283148513826459735503081614731212800000000000000) (A := fun i => ExtD.bitHeight 15 383 0 0 50000 (z_k15_n04_004 i)) (Z := z_k15_n04_004) (D := D_k15_n04_004) (t := plan_k15_n04_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n04_004 htracks
  exact hp.trans (price_k15_n04_004 hdet)

#print axioms rows_k15_n04_004

#print axioms normalized_k15_n04_004

#print axioms height_k15_n04_004

#print axioms evaluate_k15_n04_004

#print axioms chopped_k15_n04_004

#print axioms price_k15_n04_004

#print axioms sheet_k15_n04_004

def z_k15_n04_005 : intRows 4 := ![![9318,9318,12713,18651],![10400,10400,10400,18800],![9318,10400,10400,19882],![9318,10400,11631,18651]]

def a_k15_n04_005 : digs 4 := ![3272040000000,7152000000000,35327280000000,3272040000000]

def plan_k15_n04_005 : MidPlan 4 4 := (.node 0 2 (.node 2 3 (.node 0 1 (.node 1 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 1 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k15_n04_005 : ∀ i, ∑ j, z_k15_n04_005 i j = 50000 := by
  decide +kernel

theorem normalized_k15_n04_005 : normalized (scaleRows 50000 z_k15_n04_005) :=
  normalized_of_rows (by decide) rows_k15_n04_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n04_005 : a_k15_n04_005 = fun i => ExtD.bitHeight 15 383 0 0 50000 (z_k15_n04_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n04_005 : wideNumer (10^18) plan_k15_n04_005 50000 z_k15_n04_005 a_k15_n04_005 = some 34543595486488219622060903074266935731200000000000000 := by
  decide +kernel

theorem chopped_k15_n04_005 : Chopped (scaleRows 50000 z_k15_n04_005) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 383 0 0 50000 (z_k15_n04_005 i))) ((34543595486488219622060903074266935731200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k15_n04_005]
  exact run_wide (by decide) (by decide) evaluate_k15_n04_005

theorem price_k15_n04_005 (hdet : (fullMatrix (scaleRows 50000 z_k15_n04_005)).det = (-72058062200000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k15_n04_005) * (normVol 3 * ((34543595486488219622060903074266935731200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (150049706:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n04_005 hdet (by decide +kernel)

theorem sheet_k15_n04_005 (hf : FiniteKK 15 3) {D_k15_n04_005 : Set (cube 3)} (hmeas : MeasurableSet D_k15_n04_005)
    (hasc : D_k15_n04_005 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k15_n04_005, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k15_n04_005)).det = (-72058062200000:ℤ) / (50000^4:ℤ)) :
    sheet 15 (shell (scaleRows 50000 z_k15_n04_005) ∩ D_k15_n04_005) ≤ (150049706:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n04_005 50000 z_k15_n04_005 (fun i => ExtD.bitHeight 15 383 0 0 50000 (z_k15_n04_005 i)) = some 34543595486488219622060903074266935731200000000000000 := by
    rw [←height_k15_n04_005]
    exact evaluate_k15_n04_005
  have htracks : tracks 15 D_k15_n04_005 (scaleRows 50000 z_k15_n04_005) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 383 0 0 50000 (z_k15_n04_005 i))) := by
    exact ExtD.family4_tracks (k := 15) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k15_n04_005) (D := D_k15_n04_005)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k15_n04_005 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 34543595486488219622060903074266935731200000000000000) (A := fun i => ExtD.bitHeight 15 383 0 0 50000 (z_k15_n04_005 i)) (Z := z_k15_n04_005) (D := D_k15_n04_005) (t := plan_k15_n04_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n04_005 htracks
  exact hp.trans (price_k15_n04_005 hdet)

#print axioms rows_k15_n04_005

#print axioms normalized_k15_n04_005

#print axioms height_k15_n04_005

#print axioms evaluate_k15_n04_005

#print axioms chopped_k15_n04_005

#print axioms price_k15_n04_005

#print axioms sheet_k15_n04_005

def z_k15_n04_006 : intRows 4 := ![![9318,9318,12713,18651],![10400,10400,10400,18800],![9318,10400,10400,19882],![9318,9318,10400,20964]]

def a_k15_n04_006 : digs 4 := ![3272040000000,7152000000000,35327280000000,63502560000000]

def plan_k15_n04_006 : MidPlan 4 4 := (.node 0 3 (.node 1 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k15_n04_006 : ∀ i, ∑ j, z_k15_n04_006 i j = 50000 := by
  decide +kernel

theorem normalized_k15_n04_006 : normalized (scaleRows 50000 z_k15_n04_006) :=
  normalized_of_rows (by decide) rows_k15_n04_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n04_006 : a_k15_n04_006 = fun i => ExtD.bitHeight 15 383 0 0 50000 (z_k15_n04_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n04_006 : wideNumer (10^18) plan_k15_n04_006 50000 z_k15_n04_006 a_k15_n04_006 = some 182468587467586189184180254949744049408000000000000000 := by
  decide +kernel

theorem chopped_k15_n04_006 : Chopped (scaleRows 50000 z_k15_n04_006) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 383 0 0 50000 (z_k15_n04_006 i))) ((182468587467586189184180254949744049408000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k15_n04_006]
  exact run_wide (by decide) (by decide) evaluate_k15_n04_006

theorem price_k15_n04_006 (hdet : (fullMatrix (scaleRows 50000 z_k15_n04_006)).det = (135394230600000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k15_n04_006) * (normVol 3 * ((182468587467586189184180254949744049408000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (1489269508:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n04_006 hdet (by decide +kernel)

theorem sheet_k15_n04_006 (hf : FiniteKK 15 3) {D_k15_n04_006 : Set (cube 3)} (hmeas : MeasurableSet D_k15_n04_006)
    (hasc : D_k15_n04_006 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k15_n04_006, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k15_n04_006)).det = (135394230600000:ℤ) / (50000^4:ℤ)) :
    sheet 15 (shell (scaleRows 50000 z_k15_n04_006) ∩ D_k15_n04_006) ≤ (1489269508:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n04_006 50000 z_k15_n04_006 (fun i => ExtD.bitHeight 15 383 0 0 50000 (z_k15_n04_006 i)) = some 182468587467586189184180254949744049408000000000000000 := by
    rw [←height_k15_n04_006]
    exact evaluate_k15_n04_006
  have htracks : tracks 15 D_k15_n04_006 (scaleRows 50000 z_k15_n04_006) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 383 0 0 50000 (z_k15_n04_006 i))) := by
    exact ExtD.family4_tracks (k := 15) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k15_n04_006) (D := D_k15_n04_006)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k15_n04_006 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 182468587467586189184180254949744049408000000000000000) (A := fun i => ExtD.bitHeight 15 383 0 0 50000 (z_k15_n04_006 i)) (Z := z_k15_n04_006) (D := D_k15_n04_006) (t := plan_k15_n04_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n04_006 htracks
  exact hp.trans (price_k15_n04_006 hdet)

#print axioms rows_k15_n04_006

#print axioms normalized_k15_n04_006

#print axioms height_k15_n04_006

#print axioms evaluate_k15_n04_006

#print axioms chopped_k15_n04_006

#print axioms price_k15_n04_006

#print axioms sheet_k15_n04_006

def z_k15_n04_007 : intRows 4 := ![![18646,18646,18646,44062],![18636,18651,18651,44062],![18636,18636,18666,44062],![18636,18636,20800,41928]]

def a_k15_n04_007 : digs 4 := ![182574480000000,182574480000000,182574480000000,127005120000000]

def plan_k15_n04_007 : MidPlan 4 4 := (.node 0 3 (.node 1 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k15_n04_007 : ∀ i, ∑ j, z_k15_n04_007 i j = 100000 := by
  decide +kernel

theorem normalized_k15_n04_007 : normalized (scaleRows 100000 z_k15_n04_007) :=
  normalized_of_rows (by decide) rows_k15_n04_007

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n04_007 : a_k15_n04_007 = fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_007 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n04_007 : wideNumer (10^18) plan_k15_n04_007 100000 z_k15_n04_007 a_k15_n04_007 = some 9543829719507664860724654933922498095065600000000000000 := by
  decide +kernel

theorem chopped_k15_n04_007 : Chopped (scaleRows 100000 z_k15_n04_007) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_007 i))) ((9543829719507664860724654933922498095065600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k15_n04_007]
  exact run_wide (by decide) (by decide) evaluate_k15_n04_007

theorem price_k15_n04_007 (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_007)).det = (-32010000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k15_n04_007) * (normVol 3 * ((9543829719507664860724654933922498095065600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (287749:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n04_007 hdet (by decide +kernel)

theorem sheet_k15_n04_007 (hf : FiniteKK 15 3) {D_k15_n04_007 : Set (cube 3)} (hmeas : MeasurableSet D_k15_n04_007)
    (hasc : D_k15_n04_007 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k15_n04_007, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_007)).det = (-32010000000:ℤ) / (100000^4:ℤ)) :
    sheet 15 (shell (scaleRows 100000 z_k15_n04_007) ∩ D_k15_n04_007) ≤ (287749:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n04_007 100000 z_k15_n04_007 (fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_007 i)) = some 9543829719507664860724654933922498095065600000000000000 := by
    rw [←height_k15_n04_007]
    exact evaluate_k15_n04_007
  have htracks : tracks 15 D_k15_n04_007 (scaleRows 100000 z_k15_n04_007) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_007 i))) := by
    exact ExtD.family4_tracks (k := 15) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k15_n04_007) (D := D_k15_n04_007)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k15_n04_007 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 9543829719507664860724654933922498095065600000000000000) (A := fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_007 i)) (Z := z_k15_n04_007) (D := D_k15_n04_007) (t := plan_k15_n04_007)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n04_007 htracks
  exact hp.trans (price_k15_n04_007 hdet)

#print axioms rows_k15_n04_007

#print axioms normalized_k15_n04_007

#print axioms height_k15_n04_007

#print axioms evaluate_k15_n04_007

#print axioms chopped_k15_n04_007

#print axioms price_k15_n04_007

#print axioms sheet_k15_n04_007

def z_k15_n04_008 : intRows 4 := ![![18646,18646,18646,44062],![18636,18651,18651,44062],![18636,20800,20800,39764],![18636,18636,20800,41928]]

def a_k15_n04_008 : digs 4 := ![182574480000000,182574480000000,70654560000000,127005120000000]

def plan_k15_n04_008 : MidPlan 4 4 := (.node 0 2 (.node 1 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 2 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k15_n04_008 : ∀ i, ∑ j, z_k15_n04_008 i j = 100000 := by
  decide +kernel

theorem normalized_k15_n04_008 : normalized (scaleRows 100000 z_k15_n04_008) :=
  normalized_of_rows (by decide) rows_k15_n04_008

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n04_008 : a_k15_n04_008 = fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_008 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n04_008 : wideNumer (10^18) plan_k15_n04_008 100000 z_k15_n04_008 a_k15_n04_008 = some 5904754693470975626418284191952963022643200000000000000 := by
  decide +kernel

theorem chopped_k15_n04_008 : Chopped (scaleRows 100000 z_k15_n04_008) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_008 i))) ((5904754693470975626418284191952963022643200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k15_n04_008]
  exact run_wide (by decide) (by decide) evaluate_k15_n04_008

theorem price_k15_n04_008 (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_008)).det = (4650436000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k15_n04_008) * (normVol 3 * ((5904754693470975626418284191952963022643200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (25864292:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n04_008 hdet (by decide +kernel)

theorem sheet_k15_n04_008 (hf : FiniteKK 15 3) {D_k15_n04_008 : Set (cube 3)} (hmeas : MeasurableSet D_k15_n04_008)
    (hasc : D_k15_n04_008 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k15_n04_008, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_008)).det = (4650436000000:ℤ) / (100000^4:ℤ)) :
    sheet 15 (shell (scaleRows 100000 z_k15_n04_008) ∩ D_k15_n04_008) ≤ (25864292:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n04_008 100000 z_k15_n04_008 (fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_008 i)) = some 5904754693470975626418284191952963022643200000000000000 := by
    rw [←height_k15_n04_008]
    exact evaluate_k15_n04_008
  have htracks : tracks 15 D_k15_n04_008 (scaleRows 100000 z_k15_n04_008) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_008 i))) := by
    exact ExtD.family4_tracks (k := 15) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k15_n04_008) (D := D_k15_n04_008)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k15_n04_008 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 5904754693470975626418284191952963022643200000000000000) (A := fun i => ExtD.bitHeight 15 383 0 0 100000 (z_k15_n04_008 i)) (Z := z_k15_n04_008) (D := D_k15_n04_008) (t := plan_k15_n04_008)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n04_008 htracks
  exact hp.trans (price_k15_n04_008 hdet)

#print axioms rows_k15_n04_008

#print axioms normalized_k15_n04_008

#print axioms height_k15_n04_008

#print axioms evaluate_k15_n04_008

#print axioms chopped_k15_n04_008

#print axioms price_k15_n04_008

#print axioms sheet_k15_n04_008

def z_k15_n04_009 : intRows 4 := ![![9323,9323,9323,22031],![10400,10400,10400,18800],![9318,10400,10400,19882],![9318,9318,10400,20964]]

def a_k15_n04_009 : digs 4 := ![91287240000000,7152000000000,35327280000000,63502560000000]

def plan_k15_n04_009 : MidPlan 4 4 := (.node 0 1 (.node 1 3 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k15_n04_009 : ∀ i, ∑ j, z_k15_n04_009 i j = 50000 := by
  decide +kernel

theorem normalized_k15_n04_009 : normalized (scaleRows 50000 z_k15_n04_009) :=
  normalized_of_rows (by decide) rows_k15_n04_009

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n04_009 : a_k15_n04_009 = fun i => ExtD.bitHeight 15 383 0 0 50000 (z_k15_n04_009 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n04_009 : wideNumer (10^18) plan_k15_n04_009 50000 z_k15_n04_009 a_k15_n04_009 = some 638274001537911868887745783977453577728000000000000000 := by
  decide +kernel

theorem chopped_k15_n04_009 : Chopped (scaleRows 50000 z_k15_n04_009) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 383 0 0 50000 (z_k15_n04_009 i))) ((638274001537911868887745783977453577728000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k15_n04_009]
  exact run_wide (by decide) (by decide) evaluate_k15_n04_009

theorem price_k15_n04_009 (hdet : (fullMatrix (scaleRows 50000 z_k15_n04_009)).det = (-63043487400000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k15_n04_009) * (normVol 3 * ((638274001537911868887745783977453577728000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (2425673887:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n04_009 hdet (by decide +kernel)

theorem sheet_k15_n04_009 (hf : FiniteKK 15 3) {D_k15_n04_009 : Set (cube 3)} (hmeas : MeasurableSet D_k15_n04_009)
    (hasc : D_k15_n04_009 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k15_n04_009, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k15_n04_009)).det = (-63043487400000:ℤ) / (50000^4:ℤ)) :
    sheet 15 (shell (scaleRows 50000 z_k15_n04_009) ∩ D_k15_n04_009) ≤ (2425673887:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n04_009 50000 z_k15_n04_009 (fun i => ExtD.bitHeight 15 383 0 0 50000 (z_k15_n04_009 i)) = some 638274001537911868887745783977453577728000000000000000 := by
    rw [←height_k15_n04_009]
    exact evaluate_k15_n04_009
  have htracks : tracks 15 D_k15_n04_009 (scaleRows 50000 z_k15_n04_009) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 383 0 0 50000 (z_k15_n04_009 i))) := by
    exact ExtD.family4_tracks (k := 15) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k15_n04_009) (D := D_k15_n04_009)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k15_n04_009 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 638274001537911868887745783977453577728000000000000000) (A := fun i => ExtD.bitHeight 15 383 0 0 50000 (z_k15_n04_009 i)) (Z := z_k15_n04_009) (D := D_k15_n04_009) (t := plan_k15_n04_009)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n04_009 htracks
  exact hp.trans (price_k15_n04_009 hdet)

#print axioms rows_k15_n04_009

#print axioms normalized_k15_n04_009

#print axioms height_k15_n04_009

#print axioms evaluate_k15_n04_009

#print axioms chopped_k15_n04_009

#print axioms price_k15_n04_009

#print axioms sheet_k15_n04_009

def z_k15_n04_010 : intRows 4 := ![![11876,22031,22031,44062],![18636,22031,22031,37302],![18636,20800,20800,39764],![18636,20800,23262,37302]]

def a_k15_n04_010 : digs 4 := ![32574480000000,-143455920000000,-79345440000000,-143455920000000]

def plan_k15_n04_010 : MidPlan 4 4 := (.node 0 3 (.node 0 1 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 0 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k15_n04_010 : ∀ i, ∑ j, z_k15_n04_010 i j = 100000 := by
  decide +kernel

theorem normalized_k15_n04_010 : normalized (scaleRows 100000 z_k15_n04_010) :=
  normalized_of_rows (by decide) rows_k15_n04_010

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n04_010 : a_k15_n04_010 = fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_010 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n04_010 : wideNumer (10^18) plan_k15_n04_010 100000 z_k15_n04_010 a_k15_n04_010 = some 1715434391525891870353109697075128780390400000000000000 := by
  decide +kernel

theorem chopped_k15_n04_010 : Chopped (scaleRows 100000 z_k15_n04_010) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_010 i))) ((1715434391525891870353109697075128780390400000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k15_n04_010]
  exact run_wide (by decide) (by decide) evaluate_k15_n04_010

theorem price_k15_n04_010 (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_010)).det = (2048768072000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k15_n04_010) * (normVol 3 * ((1715434391525891870353109697075128780390400000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (3310335147:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n04_010 hdet (by decide +kernel)

theorem sheet_k15_n04_010 (hf : FiniteKK 15 3) {D_k15_n04_010 : Set (cube 3)} (hmeas : MeasurableSet D_k15_n04_010)
    (hasc : D_k15_n04_010 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k15_n04_010, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_010)).det = (2048768072000000:ℤ) / (100000^4:ℤ)) :
    sheet 15 (shell (scaleRows 100000 z_k15_n04_010) ∩ D_k15_n04_010) ≤ (3310335147:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n04_010 100000 z_k15_n04_010 (fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_010 i)) = some 1715434391525891870353109697075128780390400000000000000 := by
    rw [←height_k15_n04_010]
    exact evaluate_k15_n04_010
  have htracks : tracks 15 D_k15_n04_010 (scaleRows 100000 z_k15_n04_010) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_010 i))) := by
    exact ExtD.family4_tracks (k := 15) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k15_n04_010) (D := D_k15_n04_010)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k15_n04_010 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 1715434391525891870353109697075128780390400000000000000) (A := fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_010 i)) (Z := z_k15_n04_010) (D := D_k15_n04_010) (t := plan_k15_n04_010)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n04_010 htracks
  exact hp.trans (price_k15_n04_010 hdet)

#print axioms rows_k15_n04_010

#print axioms normalized_k15_n04_010

#print axioms height_k15_n04_010

#print axioms evaluate_k15_n04_010

#print axioms chopped_k15_n04_010

#print axioms price_k15_n04_010

#print axioms sheet_k15_n04_010

def z_k15_n04_011 : intRows 4 := ![![11876,22031,22031,44062],![14338,20800,20800,44062],![18636,20800,20800,39764],![18636,20800,23262,37302]]

def a_k15_n04_011 : digs 4 := ![32574480000000,32574480000000,-79345440000000,-143455920000000]

def plan_k15_n04_011 : MidPlan 4 4 := (.node 0 3 (.node 1 3 (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k15_n04_011 : ∀ i, ∑ j, z_k15_n04_011 i j = 100000 := by
  decide +kernel

theorem normalized_k15_n04_011 : normalized (scaleRows 100000 z_k15_n04_011) :=
  normalized_of_rows (by decide) rows_k15_n04_011

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n04_011 : a_k15_n04_011 = fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_011 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n04_011 : wideNumer (10^18) plan_k15_n04_011 100000 z_k15_n04_011 a_k15_n04_011 = some 637360794019372477555803561915287448576000000000000000 := by
  decide +kernel

theorem chopped_k15_n04_011 : Chopped (scaleRows 100000 z_k15_n04_011) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_011 i))) ((637360794019372477555803561915287448576000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k15_n04_011]
  exact run_wide (by decide) (by decide) evaluate_k15_n04_011

theorem price_k15_n04_011 (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_011)).det = (-1302604315600000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k15_n04_011) * (normVol 3 * ((637360794019372477555803561915287448576000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (781993086:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n04_011 hdet (by decide +kernel)

theorem sheet_k15_n04_011 (hf : FiniteKK 15 3) {D_k15_n04_011 : Set (cube 3)} (hmeas : MeasurableSet D_k15_n04_011)
    (hasc : D_k15_n04_011 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k15_n04_011, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_011)).det = (-1302604315600000:ℤ) / (100000^4:ℤ)) :
    sheet 15 (shell (scaleRows 100000 z_k15_n04_011) ∩ D_k15_n04_011) ≤ (781993086:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n04_011 100000 z_k15_n04_011 (fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_011 i)) = some 637360794019372477555803561915287448576000000000000000 := by
    rw [←height_k15_n04_011]
    exact evaluate_k15_n04_011
  have htracks : tracks 15 D_k15_n04_011 (scaleRows 100000 z_k15_n04_011) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_011 i))) := by
    exact ExtD.family4_tracks (k := 15) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k15_n04_011) (D := D_k15_n04_011)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k15_n04_011 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 637360794019372477555803561915287448576000000000000000) (A := fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_011 i)) (Z := z_k15_n04_011) (D := D_k15_n04_011) (t := plan_k15_n04_011)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n04_011 htracks
  exact hp.trans (price_k15_n04_011 hdet)

#print axioms rows_k15_n04_011

#print axioms normalized_k15_n04_011

#print axioms height_k15_n04_011

#print axioms evaluate_k15_n04_011

#print axioms chopped_k15_n04_011

#print axioms price_k15_n04_011

#print axioms sheet_k15_n04_011

def z_k15_n04_012 : intRows 4 := ![![11876,22031,22031,44062],![14338,20800,20800,44062],![18636,20800,23262,37302],![11876,20800,23262,44062]]

def a_k15_n04_012 : digs 4 := ![32574480000000,32574480000000,-143455920000000,32574480000000]

def plan_k15_n04_012 : MidPlan 4 4 := (.node 0 2 (.node 2 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 0 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k15_n04_012 : ∀ i, ∑ j, z_k15_n04_012 i j = 100000 := by
  decide +kernel

theorem normalized_k15_n04_012 : normalized (scaleRows 100000 z_k15_n04_012) :=
  normalized_of_rows (by decide) rows_k15_n04_012

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n04_012 : a_k15_n04_012 = fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_012 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n04_012 : wideNumer (10^18) plan_k15_n04_012 100000 z_k15_n04_012 a_k15_n04_012 = some 385469575095521783133951017403697311744000000000000000 := by
  decide +kernel

theorem chopped_k15_n04_012 : Chopped (scaleRows 100000 z_k15_n04_012) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_012 i))) ((385469575095521783133951017403697311744000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k15_n04_012]
  exact run_wide (by decide) (by decide) evaluate_k15_n04_012

theorem price_k15_n04_012 (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_012)).det = (-2048768072000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k15_n04_012) * (normVol 3 * ((385469575095521783133951017403697311744000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (743854437:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n04_012 hdet (by decide +kernel)

theorem sheet_k15_n04_012 (hf : FiniteKK 15 3) {D_k15_n04_012 : Set (cube 3)} (hmeas : MeasurableSet D_k15_n04_012)
    (hasc : D_k15_n04_012 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k15_n04_012, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_012)).det = (-2048768072000000:ℤ) / (100000^4:ℤ)) :
    sheet 15 (shell (scaleRows 100000 z_k15_n04_012) ∩ D_k15_n04_012) ≤ (743854437:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n04_012 100000 z_k15_n04_012 (fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_012 i)) = some 385469575095521783133951017403697311744000000000000000 := by
    rw [←height_k15_n04_012]
    exact evaluate_k15_n04_012
  have htracks : tracks 15 D_k15_n04_012 (scaleRows 100000 z_k15_n04_012) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_012 i))) := by
    exact ExtD.family4_tracks (k := 15) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k15_n04_012) (D := D_k15_n04_012)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k15_n04_012 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 385469575095521783133951017403697311744000000000000000) (A := fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_012 i)) (Z := z_k15_n04_012) (D := D_k15_n04_012) (t := plan_k15_n04_012)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n04_012 htracks
  exact hp.trans (price_k15_n04_012 hdet)

#print axioms rows_k15_n04_012

#print axioms normalized_k15_n04_012

#print axioms height_k15_n04_012

#print axioms evaluate_k15_n04_012

#print axioms chopped_k15_n04_012

#print axioms price_k15_n04_012

#print axioms sheet_k15_n04_012

def z_k15_n04_013 : intRows 4 := ![![9318,9318,12713,18651],![7169,10400,10400,22031],![9318,10400,10400,19882],![9318,10400,11631,18651]]

def a_k15_n04_013 : digs 4 := ![-71727960000000,16287240000000,-39672720000000,-71727960000000]

def plan_k15_n04_013 : MidPlan 4 4 := (.node 0 1 (.node 1 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k15_n04_013 : ∀ i, ∑ j, z_k15_n04_013 i j = 50000 := by
  decide +kernel

theorem normalized_k15_n04_013 : normalized (scaleRows 50000 z_k15_n04_013) :=
  normalized_of_rows (by decide) rows_k15_n04_013

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n04_013 : a_k15_n04_013 = fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_013 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n04_013 : wideNumer (10^18) plan_k15_n04_013 50000 z_k15_n04_013 a_k15_n04_013 = some 442037881526401271320323647002784549683200000000000000 := by
  decide +kernel

theorem chopped_k15_n04_013 : Chopped (scaleRows 50000 z_k15_n04_013) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_013 i))) ((442037881526401271320323647002784549683200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k15_n04_013]
  exact run_wide (by decide) (by decide) evaluate_k15_n04_013

theorem price_k15_n04_013 (hdet : (fullMatrix (scaleRows 50000 z_k15_n04_013)).det = (143117167900000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k15_n04_013) * (normVol 3 * ((442037881526401271320323647002784549683200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (3813609768:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n04_013 hdet (by decide +kernel)

theorem sheet_k15_n04_013 (hf : FiniteKK 15 3) {D_k15_n04_013 : Set (cube 3)} (hmeas : MeasurableSet D_k15_n04_013)
    (hasc : D_k15_n04_013 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k15_n04_013, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k15_n04_013)).det = (143117167900000:ℤ) / (50000^4:ℤ)) :
    sheet 15 (shell (scaleRows 50000 z_k15_n04_013) ∩ D_k15_n04_013) ≤ (3813609768:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n04_013 50000 z_k15_n04_013 (fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_013 i)) = some 442037881526401271320323647002784549683200000000000000 := by
    rw [←height_k15_n04_013]
    exact evaluate_k15_n04_013
  have htracks : tracks 15 D_k15_n04_013 (scaleRows 50000 z_k15_n04_013) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_013 i))) := by
    exact ExtD.family4_tracks (k := 15) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k15_n04_013) (D := D_k15_n04_013)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k15_n04_013 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 442037881526401271320323647002784549683200000000000000) (A := fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_013 i)) (Z := z_k15_n04_013) (D := D_k15_n04_013) (t := plan_k15_n04_013)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n04_013 htracks
  exact hp.trans (price_k15_n04_013 hdet)

#print axioms rows_k15_n04_013

#print axioms normalized_k15_n04_013

#print axioms height_k15_n04_013

#print axioms evaluate_k15_n04_013

#print axioms chopped_k15_n04_013

#print axioms price_k15_n04_013

#print axioms sheet_k15_n04_013

def z_k15_n04_014 : intRows 4 := ![![9318,9318,12713,18651],![7169,10400,10400,22031],![9318,10400,11631,18651],![5938,10400,11631,22031]]

def a_k15_n04_014 : digs 4 := ![-71727960000000,16287240000000,-71727960000000,16287240000000]

def plan_k15_n04_014 : MidPlan 4 4 := (.node 0 3 (.node 2 3 (.node 0 1 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k15_n04_014 : ∀ i, ∑ j, z_k15_n04_014 i j = 50000 := by
  decide +kernel

theorem normalized_k15_n04_014 : normalized (scaleRows 50000 z_k15_n04_014) :=
  normalized_of_rows (by decide) rows_k15_n04_014

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n04_014 : a_k15_n04_014 = fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_014 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n04_014 : wideNumer (10^18) plan_k15_n04_014 50000 z_k15_n04_014 a_k15_n04_014 = some 301568982526022213529372763640802336768000000000000000 := by
  decide +kernel

theorem chopped_k15_n04_014 : Chopped (scaleRows 50000 z_k15_n04_014) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_014 i))) ((301568982526022213529372763640802336768000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k15_n04_014]
  exact run_wide (by decide) (by decide) evaluate_k15_n04_014

theorem price_k15_n04_014 (hdet : (fullMatrix (scaleRows 50000 z_k15_n04_014)).det = (225098198000000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k15_n04_014) * (normVol 3 * ((301568982526022213529372763640802336768000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (4092076253:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n04_014 hdet (by decide +kernel)

theorem sheet_k15_n04_014 (hf : FiniteKK 15 3) {D_k15_n04_014 : Set (cube 3)} (hmeas : MeasurableSet D_k15_n04_014)
    (hasc : D_k15_n04_014 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k15_n04_014, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k15_n04_014)).det = (225098198000000:ℤ) / (50000^4:ℤ)) :
    sheet 15 (shell (scaleRows 50000 z_k15_n04_014) ∩ D_k15_n04_014) ≤ (4092076253:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n04_014 50000 z_k15_n04_014 (fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_014 i)) = some 301568982526022213529372763640802336768000000000000000 := by
    rw [←height_k15_n04_014]
    exact evaluate_k15_n04_014
  have htracks : tracks 15 D_k15_n04_014 (scaleRows 50000 z_k15_n04_014) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_014 i))) := by
    exact ExtD.family4_tracks (k := 15) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k15_n04_014) (D := D_k15_n04_014)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k15_n04_014 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 301568982526022213529372763640802336768000000000000000) (A := fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_014 i)) (Z := z_k15_n04_014) (D := D_k15_n04_014) (t := plan_k15_n04_014)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n04_014 htracks
  exact hp.trans (price_k15_n04_014 hdet)

#print axioms rows_k15_n04_014

#print axioms normalized_k15_n04_014

#print axioms height_k15_n04_014

#print axioms evaluate_k15_n04_014

#print axioms chopped_k15_n04_014

#print axioms price_k15_n04_014

#print axioms sheet_k15_n04_014

def z_k15_n04_015 : intRows 4 := ![![9318,9318,12713,18651],![5938,9318,12713,22031],![7169,10400,10400,22031],![5938,10400,11631,22031]]

def a_k15_n04_015 : digs 4 := ![-71727960000000,16287240000000,16287240000000,16287240000000]

def plan_k15_n04_015 : MidPlan 4 4 := (.node 0 3 (.node 1 2 (.node 0 2 (.node 0 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 0 3 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 0 1 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k15_n04_015 : ∀ i, ∑ j, z_k15_n04_015 i j = 50000 := by
  decide +kernel

theorem normalized_k15_n04_015 : normalized (scaleRows 50000 z_k15_n04_015) :=
  normalized_of_rows (by decide) rows_k15_n04_015

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n04_015 : a_k15_n04_015 = fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_015 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n04_015 : wideNumer (10^18) plan_k15_n04_015 50000 z_k15_n04_015 a_k15_n04_015 = some 118555020171244678881457195683243927552000000000000000 := by
  decide +kernel

theorem chopped_k15_n04_015 : Chopped (scaleRows 50000 z_k15_n04_015) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_015 i))) ((118555020171244678881457195683243927552000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k15_n04_015]
  exact run_wide (by decide) (by decide) evaluate_k15_n04_015

theorem price_k15_n04_015 (hdet : (fullMatrix (scaleRows 50000 z_k15_n04_015)).det = (225098198000000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k15_n04_015) * (normVol 3 * ((118555020171244678881457195683243927552000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (1608707165:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n04_015 hdet (by decide +kernel)

theorem sheet_k15_n04_015 (hf : FiniteKK 15 3) {D_k15_n04_015 : Set (cube 3)} (hmeas : MeasurableSet D_k15_n04_015)
    (hasc : D_k15_n04_015 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k15_n04_015, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k15_n04_015)).det = (225098198000000:ℤ) / (50000^4:ℤ)) :
    sheet 15 (shell (scaleRows 50000 z_k15_n04_015) ∩ D_k15_n04_015) ≤ (1608707165:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n04_015 50000 z_k15_n04_015 (fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_015 i)) = some 118555020171244678881457195683243927552000000000000000 := by
    rw [←height_k15_n04_015]
    exact evaluate_k15_n04_015
  have htracks : tracks 15 D_k15_n04_015 (scaleRows 50000 z_k15_n04_015) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_015 i))) := by
    exact ExtD.family4_tracks (k := 15) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k15_n04_015) (D := D_k15_n04_015)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k15_n04_015 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 118555020171244678881457195683243927552000000000000000) (A := fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_015 i)) (Z := z_k15_n04_015) (D := D_k15_n04_015) (t := plan_k15_n04_015)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n04_015 htracks
  exact hp.trans (price_k15_n04_015 hdet)

#print axioms rows_k15_n04_015

#print axioms normalized_k15_n04_015

#print axioms height_k15_n04_015

#print axioms evaluate_k15_n04_015

#print axioms chopped_k15_n04_015

#print axioms price_k15_n04_015

#print axioms sheet_k15_n04_015

def z_k15_n04_016 : intRows 4 := ![![9318,9318,12713,18651],![5938,9318,12713,22031],![7169,10400,10400,22031],![8251,9318,10400,22031]]

def a_k15_n04_016 : digs 4 := ![-71727960000000,16287240000000,16287240000000,16287240000000]

def plan_k15_n04_016 : MidPlan 4 4 := (.node 0 1 (.node 1 3 (.node 0 2 (.node 0 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k15_n04_016 : ∀ i, ∑ j, z_k15_n04_016 i j = 50000 := by
  decide +kernel

theorem normalized_k15_n04_016 : normalized (scaleRows 50000 z_k15_n04_016) :=
  normalized_of_rows (by decide) rows_k15_n04_016

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n04_016 : a_k15_n04_016 = fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_016 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n04_016 : wideNumer (10^18) plan_k15_n04_016 50000 z_k15_n04_016 a_k15_n04_016 = some 109095155688218102537605027201373607936000000000000000 := by
  decide +kernel

theorem chopped_k15_n04_016 : Chopped (scaleRows 50000 z_k15_n04_016) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_016 i))) ((109095155688218102537605027201373607936000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k15_n04_016]
  exact run_wide (by decide) (by decide) evaluate_k15_n04_016

theorem price_k15_n04_016 (hdet : (fullMatrix (scaleRows 50000 z_k15_n04_016)).det = (-422950554000000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k15_n04_016) * (normVol 3 * ((109095155688218102537605027201373607936000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (2781506592:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n04_016 hdet (by decide +kernel)

theorem sheet_k15_n04_016 (hf : FiniteKK 15 3) {D_k15_n04_016 : Set (cube 3)} (hmeas : MeasurableSet D_k15_n04_016)
    (hasc : D_k15_n04_016 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k15_n04_016, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k15_n04_016)).det = (-422950554000000:ℤ) / (50000^4:ℤ)) :
    sheet 15 (shell (scaleRows 50000 z_k15_n04_016) ∩ D_k15_n04_016) ≤ (2781506592:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n04_016 50000 z_k15_n04_016 (fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_016 i)) = some 109095155688218102537605027201373607936000000000000000 := by
    rw [←height_k15_n04_016]
    exact evaluate_k15_n04_016
  have htracks : tracks 15 D_k15_n04_016 (scaleRows 50000 z_k15_n04_016) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_016 i))) := by
    exact ExtD.family4_tracks (k := 15) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k15_n04_016) (D := D_k15_n04_016)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k15_n04_016 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 109095155688218102537605027201373607936000000000000000) (A := fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_016 i)) (Z := z_k15_n04_016) (D := D_k15_n04_016) (t := plan_k15_n04_016)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n04_016 htracks
  exact hp.trans (price_k15_n04_016 hdet)

#print axioms rows_k15_n04_016

#print axioms normalized_k15_n04_016

#print axioms height_k15_n04_016

#print axioms evaluate_k15_n04_016

#print axioms chopped_k15_n04_016

#print axioms price_k15_n04_016

#print axioms sheet_k15_n04_016

def z_k15_n04_017 : intRows 4 := ![![9318,9318,12713,18651],![7169,10400,10400,22031],![9318,10400,10400,19882],![9318,9318,10400,20964]]

def a_k15_n04_017 : digs 4 := ![-71727960000000,16287240000000,-39672720000000,-11497440000000]

def plan_k15_n04_017 : MidPlan 4 4 := (.node 0 1 (.node 1 2 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k15_n04_017 : ∀ i, ∑ j, z_k15_n04_017 i j = 50000 := by
  decide +kernel

theorem normalized_k15_n04_017 : normalized (scaleRows 50000 z_k15_n04_017) :=
  normalized_of_rows (by decide) rows_k15_n04_017

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n04_017 : a_k15_n04_017 = fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_017 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n04_017 : wideNumer (10^18) plan_k15_n04_017 50000 z_k15_n04_017 a_k15_n04_017 = some 223128467243899746642750366145863298713600000000000000 := by
  decide +kernel

theorem chopped_k15_n04_017 : Chopped (scaleRows 50000 z_k15_n04_017) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_017 i))) ((223128467243899746642750366145863298713600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k15_n04_017]
  exact run_wide (by decide) (by decide) evaluate_k15_n04_017

theorem price_k15_n04_017 (hdet : (fullMatrix (scaleRows 50000 z_k15_n04_017)).det = (-268911461700000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k15_n04_017) * (normVol 3 * ((223128467243899746642750366145863298713600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (3617006793:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n04_017 hdet (by decide +kernel)

theorem sheet_k15_n04_017 (hf : FiniteKK 15 3) {D_k15_n04_017 : Set (cube 3)} (hmeas : MeasurableSet D_k15_n04_017)
    (hasc : D_k15_n04_017 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k15_n04_017, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k15_n04_017)).det = (-268911461700000:ℤ) / (50000^4:ℤ)) :
    sheet 15 (shell (scaleRows 50000 z_k15_n04_017) ∩ D_k15_n04_017) ≤ (3617006793:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n04_017 50000 z_k15_n04_017 (fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_017 i)) = some 223128467243899746642750366145863298713600000000000000 := by
    rw [←height_k15_n04_017]
    exact evaluate_k15_n04_017
  have htracks : tracks 15 D_k15_n04_017 (scaleRows 50000 z_k15_n04_017) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_017 i))) := by
    exact ExtD.family4_tracks (k := 15) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k15_n04_017) (D := D_k15_n04_017)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k15_n04_017 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 223128467243899746642750366145863298713600000000000000) (A := fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_017 i)) (Z := z_k15_n04_017) (D := D_k15_n04_017) (t := plan_k15_n04_017)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n04_017 htracks
  exact hp.trans (price_k15_n04_017 hdet)

#print axioms rows_k15_n04_017

#print axioms normalized_k15_n04_017

#print axioms height_k15_n04_017

#print axioms evaluate_k15_n04_017

#print axioms chopped_k15_n04_017

#print axioms price_k15_n04_017

#print axioms sheet_k15_n04_017

def z_k15_n04_018 : intRows 4 := ![![9318,9318,12713,18651],![7169,10400,10400,22031],![9318,9318,10400,20964],![8251,9318,10400,22031]]

def a_k15_n04_018 : digs 4 := ![-71727960000000,16287240000000,-11497440000000,16287240000000]

def plan_k15_n04_018 : MidPlan 4 4 := (.node 0 1 (.node 1 2 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k15_n04_018 : ∀ i, ∑ j, z_k15_n04_018 i j = 50000 := by
  decide +kernel

theorem normalized_k15_n04_018 : normalized (scaleRows 50000 z_k15_n04_018) :=
  normalized_of_rows (by decide) rows_k15_n04_018

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n04_018 : a_k15_n04_018 = fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_018 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n04_018 : wideNumer (10^18) plan_k15_n04_018 50000 z_k15_n04_018 a_k15_n04_018 = some 114075294558386924212915581790773586329600000000000000 := by
  decide +kernel

theorem chopped_k15_n04_018 : Chopped (scaleRows 50000 z_k15_n04_018) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_018 i))) ((114075294558386924212915581790773586329600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k15_n04_018]
  exact run_wide (by decide) (by decide) evaluate_k15_n04_018

theorem price_k15_n04_018 (hdet : (fullMatrix (scaleRows 50000 z_k15_n04_018)).det = (-133517231100000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k15_n04_018) * (normVol 3 * ((114075294558386924212915581790773586329600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (918150648:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n04_018 hdet (by decide +kernel)

theorem sheet_k15_n04_018 (hf : FiniteKK 15 3) {D_k15_n04_018 : Set (cube 3)} (hmeas : MeasurableSet D_k15_n04_018)
    (hasc : D_k15_n04_018 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k15_n04_018, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k15_n04_018)).det = (-133517231100000:ℤ) / (50000^4:ℤ)) :
    sheet 15 (shell (scaleRows 50000 z_k15_n04_018) ∩ D_k15_n04_018) ≤ (918150648:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n04_018 50000 z_k15_n04_018 (fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_018 i)) = some 114075294558386924212915581790773586329600000000000000 := by
    rw [←height_k15_n04_018]
    exact evaluate_k15_n04_018
  have htracks : tracks 15 D_k15_n04_018 (scaleRows 50000 z_k15_n04_018) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_018 i))) := by
    exact ExtD.family4_tracks (k := 15) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k15_n04_018) (D := D_k15_n04_018)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k15_n04_018 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 114075294558386924212915581790773586329600000000000000) (A := fun i => ExtD.bitHeight 15 383 1 0 50000 (z_k15_n04_018 i)) (Z := z_k15_n04_018) (D := D_k15_n04_018) (t := plan_k15_n04_018)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n04_018 htracks
  exact hp.trans (price_k15_n04_018 hdet)

#print axioms rows_k15_n04_018

#print axioms normalized_k15_n04_018

#print axioms height_k15_n04_018

#print axioms evaluate_k15_n04_018

#print axioms chopped_k15_n04_018

#print axioms price_k15_n04_018

#print axioms sheet_k15_n04_018

def z_k15_n04_019 : intRows 4 := ![![18636,18651,18651,44062],![18636,18636,18666,44062],![18636,18636,20800,41928],![16502,18636,20800,44062]]

def a_k15_n04_019 : digs 4 := ![32574480000000,32574480000000,-22994880000000,32574480000000]

def plan_k15_n04_019 : MidPlan 4 4 := (.node 0 2 (.node 1 2 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k15_n04_019 : ∀ i, ∑ j, z_k15_n04_019 i j = 100000 := by
  decide +kernel

theorem normalized_k15_n04_019 : normalized (scaleRows 100000 z_k15_n04_019) :=
  normalized_of_rows (by decide) rows_k15_n04_019

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n04_019 : a_k15_n04_019 = fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_019 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n04_019 : wideNumer (10^18) plan_k15_n04_019 100000 z_k15_n04_019 a_k15_n04_019 = some 161180126022826170374598265701598455398400000000000000 := by
  decide +kernel

theorem chopped_k15_n04_019 : Chopped (scaleRows 100000 z_k15_n04_019) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_019 i))) ((161180126022826170374598265701598455398400000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k15_n04_019]
  exact run_wide (by decide) (by decide) evaluate_k15_n04_019

theorem price_k15_n04_019 (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_019)).det = (-6830934000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k15_n04_019) * (normVol 3 * ((161180126022826170374598265701598455398400000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (1037043:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n04_019 hdet (by decide +kernel)

theorem sheet_k15_n04_019 (hf : FiniteKK 15 3) {D_k15_n04_019 : Set (cube 3)} (hmeas : MeasurableSet D_k15_n04_019)
    (hasc : D_k15_n04_019 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k15_n04_019, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_019)).det = (-6830934000000:ℤ) / (100000^4:ℤ)) :
    sheet 15 (shell (scaleRows 100000 z_k15_n04_019) ∩ D_k15_n04_019) ≤ (1037043:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n04_019 100000 z_k15_n04_019 (fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_019 i)) = some 161180126022826170374598265701598455398400000000000000 := by
    rw [←height_k15_n04_019]
    exact evaluate_k15_n04_019
  have htracks : tracks 15 D_k15_n04_019 (scaleRows 100000 z_k15_n04_019) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_019 i))) := by
    exact ExtD.family4_tracks (k := 15) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k15_n04_019) (D := D_k15_n04_019)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k15_n04_019 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 161180126022826170374598265701598455398400000000000000) (A := fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_019 i)) (Z := z_k15_n04_019) (D := D_k15_n04_019) (t := plan_k15_n04_019)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n04_019 htracks
  exact hp.trans (price_k15_n04_019 hdet)

#print axioms rows_k15_n04_019

#print axioms normalized_k15_n04_019

#print axioms height_k15_n04_019

#print axioms evaluate_k15_n04_019

#print axioms chopped_k15_n04_019

#print axioms price_k15_n04_019

#print axioms sheet_k15_n04_019

def z_k15_n04_020 : intRows 4 := ![![18636,18651,18651,44062],![14338,20800,20800,44062],![18636,20800,20800,39764],![18636,18636,20800,41928]]

def a_k15_n04_020 : digs 4 := ![32574480000000,32574480000000,-79345440000000,-22994880000000]

def plan_k15_n04_020 : MidPlan 4 4 := (.node 1 2 (.node 0 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k15_n04_020 : ∀ i, ∑ j, z_k15_n04_020 i j = 100000 := by
  decide +kernel

theorem normalized_k15_n04_020 : normalized (scaleRows 100000 z_k15_n04_020) :=
  normalized_of_rows (by decide) rows_k15_n04_020

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n04_020 : a_k15_n04_020 = fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_020 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n04_020 : wideNumer (10^18) plan_k15_n04_020 100000 z_k15_n04_020 a_k15_n04_020 = some 130204451361287638917614031595117712179200000000000000 := by
  decide +kernel

theorem chopped_k15_n04_020 : Chopped (scaleRows 100000 z_k15_n04_020) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_020 i))) ((130204451361287638917614031595117712179200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k15_n04_020]
  exact run_wide (by decide) (by decide) evaluate_k15_n04_020

theorem price_k15_n04_020 (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_020)).det = (1998757392800000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k15_n04_020) * (normVol 3 * ((130204451361287638917614031595117712179200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (245126899:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n04_020 hdet (by decide +kernel)

theorem sheet_k15_n04_020 (hf : FiniteKK 15 3) {D_k15_n04_020 : Set (cube 3)} (hmeas : MeasurableSet D_k15_n04_020)
    (hasc : D_k15_n04_020 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k15_n04_020, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_020)).det = (1998757392800000:ℤ) / (100000^4:ℤ)) :
    sheet 15 (shell (scaleRows 100000 z_k15_n04_020) ∩ D_k15_n04_020) ≤ (245126899:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n04_020 100000 z_k15_n04_020 (fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_020 i)) = some 130204451361287638917614031595117712179200000000000000 := by
    rw [←height_k15_n04_020]
    exact evaluate_k15_n04_020
  have htracks : tracks 15 D_k15_n04_020 (scaleRows 100000 z_k15_n04_020) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_020 i))) := by
    exact ExtD.family4_tracks (k := 15) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k15_n04_020) (D := D_k15_n04_020)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k15_n04_020 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 130204451361287638917614031595117712179200000000000000) (A := fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_020 i)) (Z := z_k15_n04_020) (D := D_k15_n04_020) (t := plan_k15_n04_020)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n04_020 htracks
  exact hp.trans (price_k15_n04_020 hdet)

#print axioms rows_k15_n04_020

#print axioms normalized_k15_n04_020

#print axioms height_k15_n04_020

#print axioms evaluate_k15_n04_020

#print axioms chopped_k15_n04_020

#print axioms price_k15_n04_020

#print axioms sheet_k15_n04_020

def z_k15_n04_021 : intRows 4 := ![![18636,18651,18651,44062],![14338,20800,20800,44062],![18636,18636,20800,41928],![16502,18636,20800,44062]]

def a_k15_n04_021 : digs 4 := ![32574480000000,32574480000000,-22994880000000,32574480000000]

def plan_k15_n04_021 : MidPlan 4 4 := (.node 1 2 (.node 0 1 (.node 2 3 (.node 0 1 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 0 1 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 0 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k15_n04_021 : ∀ i, ∑ j, z_k15_n04_021 i j = 100000 := by
  decide +kernel

theorem normalized_k15_n04_021 : normalized (scaleRows 100000 z_k15_n04_021) :=
  normalized_of_rows (by decide) rows_k15_n04_021

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n04_021 : a_k15_n04_021 = fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_021 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n04_021 : wideNumer (10^18) plan_k15_n04_021 100000 z_k15_n04_021 a_k15_n04_021 = some 162717082208920835745090264894716304076800000000000000 := by
  decide +kernel

theorem chopped_k15_n04_021 : Chopped (scaleRows 100000 z_k15_n04_021) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_021 i))) ((162717082208920835745090264894716304076800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k15_n04_021]
  exact run_wide (by decide) (by decide) evaluate_k15_n04_021

theorem price_k15_n04_021 (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_021)).det = (992403042400000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k15_n04_021) * (normVol 3 * ((162717082208920835745090264894716304076800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (152098976:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n04_021 hdet (by decide +kernel)

theorem sheet_k15_n04_021 (hf : FiniteKK 15 3) {D_k15_n04_021 : Set (cube 3)} (hmeas : MeasurableSet D_k15_n04_021)
    (hasc : D_k15_n04_021 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k15_n04_021, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_021)).det = (992403042400000:ℤ) / (100000^4:ℤ)) :
    sheet 15 (shell (scaleRows 100000 z_k15_n04_021) ∩ D_k15_n04_021) ≤ (152098976:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n04_021 100000 z_k15_n04_021 (fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_021 i)) = some 162717082208920835745090264894716304076800000000000000 := by
    rw [←height_k15_n04_021]
    exact evaluate_k15_n04_021
  have htracks : tracks 15 D_k15_n04_021 (scaleRows 100000 z_k15_n04_021) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_021 i))) := by
    exact ExtD.family4_tracks (k := 15) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k15_n04_021) (D := D_k15_n04_021)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k15_n04_021 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 162717082208920835745090264894716304076800000000000000) (A := fun i => ExtD.bitHeight 15 383 1 0 100000 (z_k15_n04_021 i)) (Z := z_k15_n04_021) (D := D_k15_n04_021) (t := plan_k15_n04_021)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n04_021 htracks
  exact hp.trans (price_k15_n04_021 hdet)

#print axioms rows_k15_n04_021

#print axioms normalized_k15_n04_021

#print axioms height_k15_n04_021

#print axioms evaluate_k15_n04_021

#print axioms chopped_k15_n04_021

#print axioms price_k15_n04_021

#print axioms sheet_k15_n04_021

def z_k15_n04_022 : intRows 4 := ![![5938,5938,16093,22031],![9318,9318,12713,18651],![5938,9318,12713,22031],![8251,9318,10400,22031]]

def a_k15_n04_022 : digs 4 := ![80487240000000,-7527960000000,80487240000000,80487240000000]

def plan_k15_n04_022 : MidPlan 4 4 := (.node 0 3 (.node 1 2 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k15_n04_022 : ∀ i, ∑ j, z_k15_n04_022 i j = 50000 := by
  decide +kernel

theorem normalized_k15_n04_022 : normalized (scaleRows 50000 z_k15_n04_022) :=
  normalized_of_rows (by decide) rows_k15_n04_022

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n04_022 : a_k15_n04_022 = fun i => ExtD.bitHeight 15 383 2 0 50000 (z_k15_n04_022 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n04_022 : wideNumer (10^18) plan_k15_n04_022 50000 z_k15_n04_022 a_k15_n04_022 = some 4207507889420764050135682468124431503360000000000000000 := by
  decide +kernel

theorem chopped_k15_n04_022 : Chopped (scaleRows 50000 z_k15_n04_022) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 383 2 0 50000 (z_k15_n04_022 i))) ((4207507889420764050135682468124431503360000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k15_n04_022]
  exact run_wide (by decide) (by decide) evaluate_k15_n04_022

theorem price_k15_n04_022 (hdet : (fullMatrix (scaleRows 50000 z_k15_n04_022)).det = (1321231860000000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k15_n04_022) * (normVol 3 * ((4207507889420764050135682468124431503360000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (335111248234:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n04_022 hdet (by decide +kernel)

theorem sheet_k15_n04_022 (hf : FiniteKK 15 3) {D_k15_n04_022 : Set (cube 3)} (hmeas : MeasurableSet D_k15_n04_022)
    (hasc : D_k15_n04_022 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k15_n04_022, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 2 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k15_n04_022)).det = (1321231860000000:ℤ) / (50000^4:ℤ)) :
    sheet 15 (shell (scaleRows 50000 z_k15_n04_022) ∩ D_k15_n04_022) ≤ (335111248234:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n04_022 50000 z_k15_n04_022 (fun i => ExtD.bitHeight 15 383 2 0 50000 (z_k15_n04_022 i)) = some 4207507889420764050135682468124431503360000000000000000 := by
    rw [←height_k15_n04_022]
    exact evaluate_k15_n04_022
  have htracks : tracks 15 D_k15_n04_022 (scaleRows 50000 z_k15_n04_022) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 383 2 0 50000 (z_k15_n04_022 i))) := by
    exact ExtD.family4_tracks (k := 15) (T := 383) (q := 2) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k15_n04_022) (D := D_k15_n04_022)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k15_n04_022 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 4207507889420764050135682468124431503360000000000000000) (A := fun i => ExtD.bitHeight 15 383 2 0 50000 (z_k15_n04_022 i)) (Z := z_k15_n04_022) (D := D_k15_n04_022) (t := plan_k15_n04_022)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n04_022 htracks
  exact hp.trans (price_k15_n04_022 hdet)

#print axioms rows_k15_n04_022

#print axioms normalized_k15_n04_022

#print axioms height_k15_n04_022

#print axioms evaluate_k15_n04_022

#print axioms chopped_k15_n04_022

#print axioms price_k15_n04_022

#print axioms sheet_k15_n04_022

def z_k15_n04_023 : intRows 4 := ![![5938,5938,16093,22031],![9318,9318,12713,18651],![9318,9318,10400,20964],![8251,9318,10400,22031]]

def a_k15_n04_023 : digs 4 := ![80487240000000,-7527960000000,52702560000000,80487240000000]

def plan_k15_n04_023 : MidPlan 4 4 := (.node 0 2 (.node 1 3 (.node 0 2 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 3 (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k15_n04_023 : ∀ i, ∑ j, z_k15_n04_023 i j = 50000 := by
  decide +kernel

theorem normalized_k15_n04_023 : normalized (scaleRows 50000 z_k15_n04_023) :=
  normalized_of_rows (by decide) rows_k15_n04_023

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n04_023 : a_k15_n04_023 = fun i => ExtD.bitHeight 15 383 2 0 50000 (z_k15_n04_023 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n04_023 : wideNumer (10^18) plan_k15_n04_023 50000 z_k15_n04_023 a_k15_n04_023 = some 2647382072038425841635913813967498638694400000000000000 := by
  decide +kernel

theorem chopped_k15_n04_023 : Chopped (scaleRows 50000 z_k15_n04_023) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 383 2 0 50000 (z_k15_n04_023 i))) ((2647382072038425841635913813967498638694400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k15_n04_023]
  exact run_wide (by decide) (by decide) evaluate_k15_n04_023

theorem price_k15_n04_023 (hdet : (fullMatrix (scaleRows 50000 z_k15_n04_023)).det = (-417087099000000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k15_n04_023) * (normVol 3 * ((2647382072038425841635913813967498638694400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (66562313632:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n04_023 hdet (by decide +kernel)

theorem sheet_k15_n04_023 (hf : FiniteKK 15 3) {D_k15_n04_023 : Set (cube 3)} (hmeas : MeasurableSet D_k15_n04_023)
    (hasc : D_k15_n04_023 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k15_n04_023, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 2 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k15_n04_023)).det = (-417087099000000:ℤ) / (50000^4:ℤ)) :
    sheet 15 (shell (scaleRows 50000 z_k15_n04_023) ∩ D_k15_n04_023) ≤ (66562313632:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n04_023 50000 z_k15_n04_023 (fun i => ExtD.bitHeight 15 383 2 0 50000 (z_k15_n04_023 i)) = some 2647382072038425841635913813967498638694400000000000000 := by
    rw [←height_k15_n04_023]
    exact evaluate_k15_n04_023
  have htracks : tracks 15 D_k15_n04_023 (scaleRows 50000 z_k15_n04_023) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 383 2 0 50000 (z_k15_n04_023 i))) := by
    exact ExtD.family4_tracks (k := 15) (T := 383) (q := 2) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k15_n04_023) (D := D_k15_n04_023)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k15_n04_023 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 2647382072038425841635913813967498638694400000000000000) (A := fun i => ExtD.bitHeight 15 383 2 0 50000 (z_k15_n04_023 i)) (Z := z_k15_n04_023) (D := D_k15_n04_023) (t := plan_k15_n04_023)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n04_023 htracks
  exact hp.trans (price_k15_n04_023 hdet)

#print axioms rows_k15_n04_023

#print axioms normalized_k15_n04_023

#print axioms height_k15_n04_023

#print axioms evaluate_k15_n04_023

#print axioms chopped_k15_n04_023

#print axioms price_k15_n04_023

#print axioms sheet_k15_n04_023

def z_k15_n04_024 : intRows 4 := ![![11876,11876,32186,44062],![17569,17569,20800,44062],![18636,18636,20800,41928],![16502,18636,20800,44062]]

def a_k15_n04_024 : digs 4 := ![160974480000000,160974480000000,105405120000000,160974480000000]

def plan_k15_n04_024 : MidPlan 4 4 := (.node 0 2 (.node 0 2 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 3 (.node 0 1 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k15_n04_024 : ∀ i, ∑ j, z_k15_n04_024 i j = 100000 := by
  decide +kernel

theorem normalized_k15_n04_024 : normalized (scaleRows 100000 z_k15_n04_024) :=
  normalized_of_rows (by decide) rows_k15_n04_024

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n04_024 : a_k15_n04_024 = fun i => ExtD.bitHeight 15 383 2 0 100000 (z_k15_n04_024 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n04_024 : wideNumer (10^18) plan_k15_n04_024 100000 z_k15_n04_024 a_k15_n04_024 = some 17569607397467069665147954165866735953817600000000000000 := by
  decide +kernel

theorem chopped_k15_n04_024 : Chopped (scaleRows 100000 z_k15_n04_024) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 2 0 100000 (z_k15_n04_024 i))) ((17569607397467069665147954165866735953817600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k15_n04_024]
  exact run_wide (by decide) (by decide) evaluate_k15_n04_024

theorem price_k15_n04_024 (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_024)).det = (2592567150800000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k15_n04_024) * (normVol 3 * ((17569607397467069665147954165866735953817600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (42903934989:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n04_024 hdet (by decide +kernel)

theorem sheet_k15_n04_024 (hf : FiniteKK 15 3) {D_k15_n04_024 : Set (cube 3)} (hmeas : MeasurableSet D_k15_n04_024)
    (hasc : D_k15_n04_024 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k15_n04_024, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 2 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_024)).det = (2592567150800000:ℤ) / (100000^4:ℤ)) :
    sheet 15 (shell (scaleRows 100000 z_k15_n04_024) ∩ D_k15_n04_024) ≤ (42903934989:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n04_024 100000 z_k15_n04_024 (fun i => ExtD.bitHeight 15 383 2 0 100000 (z_k15_n04_024 i)) = some 17569607397467069665147954165866735953817600000000000000 := by
    rw [←height_k15_n04_024]
    exact evaluate_k15_n04_024
  have htracks : tracks 15 D_k15_n04_024 (scaleRows 100000 z_k15_n04_024) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 2 0 100000 (z_k15_n04_024 i))) := by
    exact ExtD.family4_tracks (k := 15) (T := 383) (q := 2) (r := 0)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k15_n04_024) (D := D_k15_n04_024)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k15_n04_024 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 17569607397467069665147954165866735953817600000000000000) (A := fun i => ExtD.bitHeight 15 383 2 0 100000 (z_k15_n04_024 i)) (Z := z_k15_n04_024) (D := D_k15_n04_024) (t := plan_k15_n04_024)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n04_024 htracks
  exact hp.trans (price_k15_n04_024 hdet)

#print axioms rows_k15_n04_024

#print axioms normalized_k15_n04_024

#print axioms height_k15_n04_024

#print axioms evaluate_k15_n04_024

#print axioms chopped_k15_n04_024

#print axioms price_k15_n04_024

#print axioms sheet_k15_n04_024

def z_k15_n04_025 : intRows 4 := ![![18636,18636,18666,44062],![17569,17569,20800,44062],![18636,18636,20800,41928],![16502,18636,20800,44062]]

def a_k15_n04_025 : digs 4 := ![160974480000000,160974480000000,105405120000000,160974480000000]

def plan_k15_n04_025 : MidPlan 4 4 := (.node 0 2 (.node 2 3 (.node 0 3 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 3 (.node 2 3 (.node 0 1 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k15_n04_025 : ∀ i, ∑ j, z_k15_n04_025 i j = 100000 := by
  decide +kernel

theorem normalized_k15_n04_025 : normalized (scaleRows 100000 z_k15_n04_025) :=
  normalized_of_rows (by decide) rows_k15_n04_025

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n04_025 : a_k15_n04_025 = fun i => ExtD.bitHeight 15 383 2 0 100000 (z_k15_n04_025 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n04_025 : wideNumer (10^18) plan_k15_n04_025 100000 z_k15_n04_025 a_k15_n04_025 = some 7314706687045772096891325149336964264960000000000000000 := by
  decide +kernel

theorem chopped_k15_n04_025 : Chopped (scaleRows 100000 z_k15_n04_025) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 2 0 100000 (z_k15_n04_025 i))) ((7314706687045772096891325149336964264960000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k15_n04_025]
  exact run_wide (by decide) (by decide) evaluate_k15_n04_025

theorem price_k15_n04_025 (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_025)).det = (-485907105200000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k15_n04_025) * (normVol 3 * ((7314706687045772096891325149336964264960000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (3347766973:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n04_025 hdet (by decide +kernel)

theorem sheet_k15_n04_025 (hf : FiniteKK 15 3) {D_k15_n04_025 : Set (cube 3)} (hmeas : MeasurableSet D_k15_n04_025)
    (hasc : D_k15_n04_025 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k15_n04_025, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 2 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k15_n04_025)).det = (-485907105200000:ℤ) / (100000^4:ℤ)) :
    sheet 15 (shell (scaleRows 100000 z_k15_n04_025) ∩ D_k15_n04_025) ≤ (3347766973:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n04_025 100000 z_k15_n04_025 (fun i => ExtD.bitHeight 15 383 2 0 100000 (z_k15_n04_025 i)) = some 7314706687045772096891325149336964264960000000000000000 := by
    rw [←height_k15_n04_025]
    exact evaluate_k15_n04_025
  have htracks : tracks 15 D_k15_n04_025 (scaleRows 100000 z_k15_n04_025) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 15 383 2 0 100000 (z_k15_n04_025 i))) := by
    exact ExtD.family4_tracks (k := 15) (T := 383) (q := 2) (r := 0)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k15_n04_025) (D := D_k15_n04_025)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k15_n04_025 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 7314706687045772096891325149336964264960000000000000000) (A := fun i => ExtD.bitHeight 15 383 2 0 100000 (z_k15_n04_025 i)) (Z := z_k15_n04_025) (D := D_k15_n04_025) (t := plan_k15_n04_025)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n04_025 htracks
  exact hp.trans (price_k15_n04_025 hdet)

#print axioms rows_k15_n04_025

#print axioms normalized_k15_n04_025

#print axioms height_k15_n04_025

#print axioms evaluate_k15_n04_025

#print axioms chopped_k15_n04_025

#print axioms price_k15_n04_025

#print axioms sheet_k15_n04_025

def z_k15_n04_026 : intRows 4 := ![![35628,88124,88124,88124],![48279,83907,83907,83907],![35628,71256,96558,96558],![35628,83907,83907,96558]]

def a_k15_n04_026 : digs 4 := ![83846880000000,-245585160000000,83846880000000,83846880000000]

def plan_k15_n04_026 : MidPlan 4 4 := (.node 1 2 (.node 0 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k15_n04_026 : ∀ i, ∑ j, z_k15_n04_026 i j = 300000 := by
  decide +kernel

theorem normalized_k15_n04_026 : normalized (scaleRows 300000 z_k15_n04_026) :=
  normalized_of_rows (by decide) rows_k15_n04_026

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n04_026 : a_k15_n04_026 = fun i => ExtD.bitHeight 15 831 1 0 300000 (z_k15_n04_026 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n04_026 : wideNumer (10^18) plan_k15_n04_026 300000 z_k15_n04_026 a_k15_n04_026 = some 1513505160428263258313839720563102404044800000000000000 := by
  decide +kernel

theorem chopped_k15_n04_026 : Chopped (scaleRows 300000 z_k15_n04_026) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 15 831 1 0 300000 (z_k15_n04_026 i))) ((1513505160428263258313839720563102404044800000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000) := by
  rw [←height_k15_n04_026]
  exact run_wide (by decide) (by decide) evaluate_k15_n04_026

theorem price_k15_n04_026 (hdet : (fullMatrix (scaleRows 300000 z_k15_n04_026)).det = (-404952946090200000:ℤ) / (300000^4:ℤ)) :
    jac (scaleRows 300000 z_k15_n04_026) * (normVol 3 * ((1513505160428263258313839720563102404044800000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000)) ≤
      (791892073:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n04_026 hdet (by decide +kernel)

theorem sheet_k15_n04_026 (hf : FiniteKK 15 3) {D_k15_n04_026 : Set (cube 3)} (hmeas : MeasurableSet D_k15_n04_026)
    (hasc : D_k15_n04_026 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k15_n04_026, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_1 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k15_n04_026)).det = (-404952946090200000:ℤ) / (300000^4:ℤ)) :
    sheet 15 (shell (scaleRows 300000 z_k15_n04_026) ∩ D_k15_n04_026) ≤ (791892073:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n04_026 300000 z_k15_n04_026 (fun i => ExtD.bitHeight 15 831 1 0 300000 (z_k15_n04_026 i)) = some 1513505160428263258313839720563102404044800000000000000 := by
    rw [←height_k15_n04_026]
    exact evaluate_k15_n04_026
  have htracks : tracks 15 D_k15_n04_026 (scaleRows 300000 z_k15_n04_026) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 15 831 1 0 300000 (z_k15_n04_026 i))) := by
    exact ExtD.family4_tracks (k := 15) (T := 831) (q := 1) (r := 0)
      (P := ExtD.parents4_1) (d := 300000) (Z := z_k15_n04_026) (D := D_k15_n04_026)
      (by decide) (by decide) (by decide) ExtD.parents4_1_link
      (by decide) normalized_k15_n04_026 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 1513505160428263258313839720563102404044800000000000000) (A := fun i => ExtD.bitHeight 15 831 1 0 300000 (z_k15_n04_026 i)) (Z := z_k15_n04_026) (D := D_k15_n04_026) (t := plan_k15_n04_026)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n04_026 htracks
  exact hp.trans (price_k15_n04_026 hdet)

#print axioms rows_k15_n04_026

#print axioms normalized_k15_n04_026

#print axioms height_k15_n04_026

#print axioms evaluate_k15_n04_026

#print axioms chopped_k15_n04_026

#print axioms price_k15_n04_026

#print axioms sheet_k15_n04_026

set_option maxRecDepth 16384 in
theorem units_k15_n04 : (96844883+51203766+15352848+81509093+28105473+150049706+1489269508+287749+25864292+2425673887+3310335147+781993086+743854437+3813609768+4092076253+1608707165+2781506592+3617006793+918150648+1037043+245126899+152098976+335111248234+66562313632+42903934989+3347766973+791892073) = rate 15 2 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k15_n04
    (hdet_k15_n04_000 : (fullMatrix (scaleRows 100000 z_k15_n04_000)).det = (373081878200000:ℤ) / (100000^4:ℤ))
    (hdet_k15_n04_001 : (fullMatrix (scaleRows 100000 z_k15_n04_001)).det = (-655848240800000:ℤ) / (100000^4:ℤ))
    (hdet_k15_n04_002 : (fullMatrix (scaleRows 100000 z_k15_n04_002)).det = (-655848240800000:ℤ) / (100000^4:ℤ))
    (hdet_k15_n04_003 : (fullMatrix (scaleRows 100000 z_k15_n04_003)).det = (655848240800000:ℤ) / (100000^4:ℤ))
    (hdet_k15_n04_004 : (fullMatrix (scaleRows 50000 z_k15_n04_004)).det = (72058062200000:ℤ) / (50000^4:ℤ))
    (hdet_k15_n04_005 : (fullMatrix (scaleRows 50000 z_k15_n04_005)).det = (-72058062200000:ℤ) / (50000^4:ℤ))
    (hdet_k15_n04_006 : (fullMatrix (scaleRows 50000 z_k15_n04_006)).det = (135394230600000:ℤ) / (50000^4:ℤ))
    (hdet_k15_n04_007 : (fullMatrix (scaleRows 100000 z_k15_n04_007)).det = (-32010000000:ℤ) / (100000^4:ℤ))
    (hdet_k15_n04_008 : (fullMatrix (scaleRows 100000 z_k15_n04_008)).det = (4650436000000:ℤ) / (100000^4:ℤ))
    (hdet_k15_n04_009 : (fullMatrix (scaleRows 50000 z_k15_n04_009)).det = (-63043487400000:ℤ) / (50000^4:ℤ))
    (hdet_k15_n04_010 : (fullMatrix (scaleRows 100000 z_k15_n04_010)).det = (2048768072000000:ℤ) / (100000^4:ℤ))
    (hdet_k15_n04_011 : (fullMatrix (scaleRows 100000 z_k15_n04_011)).det = (-1302604315600000:ℤ) / (100000^4:ℤ))
    (hdet_k15_n04_012 : (fullMatrix (scaleRows 100000 z_k15_n04_012)).det = (-2048768072000000:ℤ) / (100000^4:ℤ))
    (hdet_k15_n04_013 : (fullMatrix (scaleRows 50000 z_k15_n04_013)).det = (143117167900000:ℤ) / (50000^4:ℤ))
    (hdet_k15_n04_014 : (fullMatrix (scaleRows 50000 z_k15_n04_014)).det = (225098198000000:ℤ) / (50000^4:ℤ))
    (hdet_k15_n04_015 : (fullMatrix (scaleRows 50000 z_k15_n04_015)).det = (225098198000000:ℤ) / (50000^4:ℤ))
    (hdet_k15_n04_016 : (fullMatrix (scaleRows 50000 z_k15_n04_016)).det = (-422950554000000:ℤ) / (50000^4:ℤ))
    (hdet_k15_n04_017 : (fullMatrix (scaleRows 50000 z_k15_n04_017)).det = (-268911461700000:ℤ) / (50000^4:ℤ))
    (hdet_k15_n04_018 : (fullMatrix (scaleRows 50000 z_k15_n04_018)).det = (-133517231100000:ℤ) / (50000^4:ℤ))
    (hdet_k15_n04_019 : (fullMatrix (scaleRows 100000 z_k15_n04_019)).det = (-6830934000000:ℤ) / (100000^4:ℤ))
    (hdet_k15_n04_020 : (fullMatrix (scaleRows 100000 z_k15_n04_020)).det = (1998757392800000:ℤ) / (100000^4:ℤ))
    (hdet_k15_n04_021 : (fullMatrix (scaleRows 100000 z_k15_n04_021)).det = (992403042400000:ℤ) / (100000^4:ℤ))
    (hdet_k15_n04_022 : (fullMatrix (scaleRows 50000 z_k15_n04_022)).det = (1321231860000000:ℤ) / (50000^4:ℤ))
    (hdet_k15_n04_023 : (fullMatrix (scaleRows 50000 z_k15_n04_023)).det = (-417087099000000:ℤ) / (50000^4:ℤ))
    (hdet_k15_n04_024 : (fullMatrix (scaleRows 100000 z_k15_n04_024)).det = (2592567150800000:ℤ) / (100000^4:ℤ))
    (hdet_k15_n04_025 : (fullMatrix (scaleRows 100000 z_k15_n04_025)).det = (-485907105200000:ℤ) / (100000^4:ℤ))
    (hdet_k15_n04_026 : (fullMatrix (scaleRows 300000 z_k15_n04_026)).det = (-404952946090200000:ℤ) / (300000^4:ℤ)) :
    (jac (scaleRows 100000 z_k15_n04_000) * (normVol 3 * ((275592545158937423574332664317367010713600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k15_n04_001) * (normVol 3 * ((82888349356647792835697266253621321932800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k15_n04_002) * (normVol 3 * ((24853096864317113392062685060500671692800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k15_n04_003) * (normVol 3 * ((131946429982339817757735215907374108467200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 50000 z_k15_n04_004) * (normVol 3 * ((6470283148513826459735503081614731212800000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k15_n04_005) * (normVol 3 * ((34543595486488219622060903074266935731200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k15_n04_006) * (normVol 3 * ((182468587467586189184180254949744049408000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 100000 z_k15_n04_007) * (normVol 3 * ((9543829719507664860724654933922498095065600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k15_n04_008) * (normVol 3 * ((5904754693470975626418284191952963022643200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 50000 z_k15_n04_009) * (normVol 3 * ((638274001537911868887745783977453577728000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 100000 z_k15_n04_010) * (normVol 3 * ((1715434391525891870353109697075128780390400000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k15_n04_011) * (normVol 3 * ((637360794019372477555803561915287448576000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k15_n04_012) * (normVol 3 * ((385469575095521783133951017403697311744000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 50000 z_k15_n04_013) * (normVol 3 * ((442037881526401271320323647002784549683200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k15_n04_014) * (normVol 3 * ((301568982526022213529372763640802336768000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k15_n04_015) * (normVol 3 * ((118555020171244678881457195683243927552000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k15_n04_016) * (normVol 3 * ((109095155688218102537605027201373607936000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k15_n04_017) * (normVol 3 * ((223128467243899746642750366145863298713600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k15_n04_018) * (normVol 3 * ((114075294558386924212915581790773586329600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 100000 z_k15_n04_019) * (normVol 3 * ((161180126022826170374598265701598455398400000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k15_n04_020) * (normVol 3 * ((130204451361287638917614031595117712179200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k15_n04_021) * (normVol 3 * ((162717082208920835745090264894716304076800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 50000 z_k15_n04_022) * (normVol 3 * ((4207507889420764050135682468124431503360000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k15_n04_023) * (normVol 3 * ((2647382072038425841635913813967498638694400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 100000 z_k15_n04_024) * (normVol 3 * ((17569607397467069665147954165866735953817600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k15_n04_025) * (normVol 3 * ((7314706687045772096891325149336964264960000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 300000 z_k15_n04_026) * (normVol 3 * ((1513505160428263258313839720563102404044800000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000))) ≤ (rate 15 2:ℝ) / 10^14 := by
  calc
    _ ≤ ((96844883:ℝ) / 10^14+(51203766:ℝ) / 10^14+(15352848:ℝ) / 10^14+(81509093:ℝ) / 10^14+(28105473:ℝ) / 10^14+(150049706:ℝ) / 10^14+(1489269508:ℝ) / 10^14+(287749:ℝ) / 10^14+(25864292:ℝ) / 10^14+(2425673887:ℝ) / 10^14+(3310335147:ℝ) / 10^14+(781993086:ℝ) / 10^14+(743854437:ℝ) / 10^14+(3813609768:ℝ) / 10^14+(4092076253:ℝ) / 10^14+(1608707165:ℝ) / 10^14+(2781506592:ℝ) / 10^14+(3617006793:ℝ) / 10^14+(918150648:ℝ) / 10^14+(1037043:ℝ) / 10^14+(245126899:ℝ) / 10^14+(152098976:ℝ) / 10^14+(335111248234:ℝ) / 10^14+(66562313632:ℝ) / 10^14+(42903934989:ℝ) / 10^14+(3347766973:ℝ) / 10^14+(791892073:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k15_n04_000 hdet_k15_n04_000) (price_k15_n04_001 hdet_k15_n04_001)) (price_k15_n04_002 hdet_k15_n04_002)) (price_k15_n04_003 hdet_k15_n04_003)) (price_k15_n04_004 hdet_k15_n04_004)) (price_k15_n04_005 hdet_k15_n04_005)) (price_k15_n04_006 hdet_k15_n04_006)) (price_k15_n04_007 hdet_k15_n04_007)) (price_k15_n04_008 hdet_k15_n04_008)) (price_k15_n04_009 hdet_k15_n04_009)) (price_k15_n04_010 hdet_k15_n04_010)) (price_k15_n04_011 hdet_k15_n04_011)) (price_k15_n04_012 hdet_k15_n04_012)) (price_k15_n04_013 hdet_k15_n04_013)) (price_k15_n04_014 hdet_k15_n04_014)) (price_k15_n04_015 hdet_k15_n04_015)) (price_k15_n04_016 hdet_k15_n04_016)) (price_k15_n04_017 hdet_k15_n04_017)) (price_k15_n04_018 hdet_k15_n04_018)) (price_k15_n04_019 hdet_k15_n04_019)) (price_k15_n04_020 hdet_k15_n04_020)) (price_k15_n04_021 hdet_k15_n04_021)) (price_k15_n04_022 hdet_k15_n04_022)) (price_k15_n04_023 hdet_k15_n04_023)) (price_k15_n04_024 hdet_k15_n04_024)) (price_k15_n04_025 hdet_k15_n04_025)) (price_k15_n04_026 hdet_k15_n04_026)
    _ = _ := by rw [←units_k15_n04]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k15_n04

#print axioms price_group_k15_n04

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k15_n04
    (hf : FiniteKK 15 3)
    {D_k15_n04_000 : Set (cube 3)}
    (hmeas_k15_n04_000 : MeasurableSet D_k15_n04_000)
    (hasc_k15_n04_000 : D_k15_n04_000 ⊆ ascending 3)
    (hgeom_k15_n04_000 : ∀ x ∈ D_k15_n04_000, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k15_n04_000 : (fullMatrix (scaleRows 100000 z_k15_n04_000)).det = (373081878200000:ℤ) / (100000^4:ℤ))
    {D_k15_n04_001 : Set (cube 3)}
    (hmeas_k15_n04_001 : MeasurableSet D_k15_n04_001)
    (hasc_k15_n04_001 : D_k15_n04_001 ⊆ ascending 3)
    (hgeom_k15_n04_001 : ∀ x ∈ D_k15_n04_001, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k15_n04_001 : (fullMatrix (scaleRows 100000 z_k15_n04_001)).det = (-655848240800000:ℤ) / (100000^4:ℤ))
    {D_k15_n04_002 : Set (cube 3)}
    (hmeas_k15_n04_002 : MeasurableSet D_k15_n04_002)
    (hasc_k15_n04_002 : D_k15_n04_002 ⊆ ascending 3)
    (hgeom_k15_n04_002 : ∀ x ∈ D_k15_n04_002, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k15_n04_002 : (fullMatrix (scaleRows 100000 z_k15_n04_002)).det = (-655848240800000:ℤ) / (100000^4:ℤ))
    {D_k15_n04_003 : Set (cube 3)}
    (hmeas_k15_n04_003 : MeasurableSet D_k15_n04_003)
    (hasc_k15_n04_003 : D_k15_n04_003 ⊆ ascending 3)
    (hgeom_k15_n04_003 : ∀ x ∈ D_k15_n04_003, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k15_n04_003 : (fullMatrix (scaleRows 100000 z_k15_n04_003)).det = (655848240800000:ℤ) / (100000^4:ℤ))
    {D_k15_n04_004 : Set (cube 3)}
    (hmeas_k15_n04_004 : MeasurableSet D_k15_n04_004)
    (hasc_k15_n04_004 : D_k15_n04_004 ⊆ ascending 3)
    (hgeom_k15_n04_004 : ∀ x ∈ D_k15_n04_004, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k15_n04_004 : (fullMatrix (scaleRows 50000 z_k15_n04_004)).det = (72058062200000:ℤ) / (50000^4:ℤ))
    {D_k15_n04_005 : Set (cube 3)}
    (hmeas_k15_n04_005 : MeasurableSet D_k15_n04_005)
    (hasc_k15_n04_005 : D_k15_n04_005 ⊆ ascending 3)
    (hgeom_k15_n04_005 : ∀ x ∈ D_k15_n04_005, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k15_n04_005 : (fullMatrix (scaleRows 50000 z_k15_n04_005)).det = (-72058062200000:ℤ) / (50000^4:ℤ))
    {D_k15_n04_006 : Set (cube 3)}
    (hmeas_k15_n04_006 : MeasurableSet D_k15_n04_006)
    (hasc_k15_n04_006 : D_k15_n04_006 ⊆ ascending 3)
    (hgeom_k15_n04_006 : ∀ x ∈ D_k15_n04_006, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k15_n04_006 : (fullMatrix (scaleRows 50000 z_k15_n04_006)).det = (135394230600000:ℤ) / (50000^4:ℤ))
    {D_k15_n04_007 : Set (cube 3)}
    (hmeas_k15_n04_007 : MeasurableSet D_k15_n04_007)
    (hasc_k15_n04_007 : D_k15_n04_007 ⊆ ascending 3)
    (hgeom_k15_n04_007 : ∀ x ∈ D_k15_n04_007, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k15_n04_007 : (fullMatrix (scaleRows 100000 z_k15_n04_007)).det = (-32010000000:ℤ) / (100000^4:ℤ))
    {D_k15_n04_008 : Set (cube 3)}
    (hmeas_k15_n04_008 : MeasurableSet D_k15_n04_008)
    (hasc_k15_n04_008 : D_k15_n04_008 ⊆ ascending 3)
    (hgeom_k15_n04_008 : ∀ x ∈ D_k15_n04_008, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k15_n04_008 : (fullMatrix (scaleRows 100000 z_k15_n04_008)).det = (4650436000000:ℤ) / (100000^4:ℤ))
    {D_k15_n04_009 : Set (cube 3)}
    (hmeas_k15_n04_009 : MeasurableSet D_k15_n04_009)
    (hasc_k15_n04_009 : D_k15_n04_009 ⊆ ascending 3)
    (hgeom_k15_n04_009 : ∀ x ∈ D_k15_n04_009, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k15_n04_009 : (fullMatrix (scaleRows 50000 z_k15_n04_009)).det = (-63043487400000:ℤ) / (50000^4:ℤ))
    {D_k15_n04_010 : Set (cube 3)}
    (hmeas_k15_n04_010 : MeasurableSet D_k15_n04_010)
    (hasc_k15_n04_010 : D_k15_n04_010 ⊆ ascending 3)
    (hgeom_k15_n04_010 : ∀ x ∈ D_k15_n04_010, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k15_n04_010 : (fullMatrix (scaleRows 100000 z_k15_n04_010)).det = (2048768072000000:ℤ) / (100000^4:ℤ))
    {D_k15_n04_011 : Set (cube 3)}
    (hmeas_k15_n04_011 : MeasurableSet D_k15_n04_011)
    (hasc_k15_n04_011 : D_k15_n04_011 ⊆ ascending 3)
    (hgeom_k15_n04_011 : ∀ x ∈ D_k15_n04_011, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k15_n04_011 : (fullMatrix (scaleRows 100000 z_k15_n04_011)).det = (-1302604315600000:ℤ) / (100000^4:ℤ))
    {D_k15_n04_012 : Set (cube 3)}
    (hmeas_k15_n04_012 : MeasurableSet D_k15_n04_012)
    (hasc_k15_n04_012 : D_k15_n04_012 ⊆ ascending 3)
    (hgeom_k15_n04_012 : ∀ x ∈ D_k15_n04_012, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k15_n04_012 : (fullMatrix (scaleRows 100000 z_k15_n04_012)).det = (-2048768072000000:ℤ) / (100000^4:ℤ))
    {D_k15_n04_013 : Set (cube 3)}
    (hmeas_k15_n04_013 : MeasurableSet D_k15_n04_013)
    (hasc_k15_n04_013 : D_k15_n04_013 ⊆ ascending 3)
    (hgeom_k15_n04_013 : ∀ x ∈ D_k15_n04_013, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k15_n04_013 : (fullMatrix (scaleRows 50000 z_k15_n04_013)).det = (143117167900000:ℤ) / (50000^4:ℤ))
    {D_k15_n04_014 : Set (cube 3)}
    (hmeas_k15_n04_014 : MeasurableSet D_k15_n04_014)
    (hasc_k15_n04_014 : D_k15_n04_014 ⊆ ascending 3)
    (hgeom_k15_n04_014 : ∀ x ∈ D_k15_n04_014, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k15_n04_014 : (fullMatrix (scaleRows 50000 z_k15_n04_014)).det = (225098198000000:ℤ) / (50000^4:ℤ))
    {D_k15_n04_015 : Set (cube 3)}
    (hmeas_k15_n04_015 : MeasurableSet D_k15_n04_015)
    (hasc_k15_n04_015 : D_k15_n04_015 ⊆ ascending 3)
    (hgeom_k15_n04_015 : ∀ x ∈ D_k15_n04_015, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k15_n04_015 : (fullMatrix (scaleRows 50000 z_k15_n04_015)).det = (225098198000000:ℤ) / (50000^4:ℤ))
    {D_k15_n04_016 : Set (cube 3)}
    (hmeas_k15_n04_016 : MeasurableSet D_k15_n04_016)
    (hasc_k15_n04_016 : D_k15_n04_016 ⊆ ascending 3)
    (hgeom_k15_n04_016 : ∀ x ∈ D_k15_n04_016, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k15_n04_016 : (fullMatrix (scaleRows 50000 z_k15_n04_016)).det = (-422950554000000:ℤ) / (50000^4:ℤ))
    {D_k15_n04_017 : Set (cube 3)}
    (hmeas_k15_n04_017 : MeasurableSet D_k15_n04_017)
    (hasc_k15_n04_017 : D_k15_n04_017 ⊆ ascending 3)
    (hgeom_k15_n04_017 : ∀ x ∈ D_k15_n04_017, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k15_n04_017 : (fullMatrix (scaleRows 50000 z_k15_n04_017)).det = (-268911461700000:ℤ) / (50000^4:ℤ))
    {D_k15_n04_018 : Set (cube 3)}
    (hmeas_k15_n04_018 : MeasurableSet D_k15_n04_018)
    (hasc_k15_n04_018 : D_k15_n04_018 ⊆ ascending 3)
    (hgeom_k15_n04_018 : ∀ x ∈ D_k15_n04_018, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k15_n04_018 : (fullMatrix (scaleRows 50000 z_k15_n04_018)).det = (-133517231100000:ℤ) / (50000^4:ℤ))
    {D_k15_n04_019 : Set (cube 3)}
    (hmeas_k15_n04_019 : MeasurableSet D_k15_n04_019)
    (hasc_k15_n04_019 : D_k15_n04_019 ⊆ ascending 3)
    (hgeom_k15_n04_019 : ∀ x ∈ D_k15_n04_019, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k15_n04_019 : (fullMatrix (scaleRows 100000 z_k15_n04_019)).det = (-6830934000000:ℤ) / (100000^4:ℤ))
    {D_k15_n04_020 : Set (cube 3)}
    (hmeas_k15_n04_020 : MeasurableSet D_k15_n04_020)
    (hasc_k15_n04_020 : D_k15_n04_020 ⊆ ascending 3)
    (hgeom_k15_n04_020 : ∀ x ∈ D_k15_n04_020, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k15_n04_020 : (fullMatrix (scaleRows 100000 z_k15_n04_020)).det = (1998757392800000:ℤ) / (100000^4:ℤ))
    {D_k15_n04_021 : Set (cube 3)}
    (hmeas_k15_n04_021 : MeasurableSet D_k15_n04_021)
    (hasc_k15_n04_021 : D_k15_n04_021 ⊆ ascending 3)
    (hgeom_k15_n04_021 : ∀ x ∈ D_k15_n04_021, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k15_n04_021 : (fullMatrix (scaleRows 100000 z_k15_n04_021)).det = (992403042400000:ℤ) / (100000^4:ℤ))
    {D_k15_n04_022 : Set (cube 3)}
    (hmeas_k15_n04_022 : MeasurableSet D_k15_n04_022)
    (hasc_k15_n04_022 : D_k15_n04_022 ⊆ ascending 3)
    (hgeom_k15_n04_022 : ∀ x ∈ D_k15_n04_022, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 2 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k15_n04_022 : (fullMatrix (scaleRows 50000 z_k15_n04_022)).det = (1321231860000000:ℤ) / (50000^4:ℤ))
    {D_k15_n04_023 : Set (cube 3)}
    (hmeas_k15_n04_023 : MeasurableSet D_k15_n04_023)
    (hasc_k15_n04_023 : D_k15_n04_023 ⊆ ascending 3)
    (hgeom_k15_n04_023 : ∀ x ∈ D_k15_n04_023, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 2 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k15_n04_023 : (fullMatrix (scaleRows 50000 z_k15_n04_023)).det = (-417087099000000:ℤ) / (50000^4:ℤ))
    {D_k15_n04_024 : Set (cube 3)}
    (hmeas_k15_n04_024 : MeasurableSet D_k15_n04_024)
    (hasc_k15_n04_024 : D_k15_n04_024 ⊆ ascending 3)
    (hgeom_k15_n04_024 : ∀ x ∈ D_k15_n04_024, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 2 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k15_n04_024 : (fullMatrix (scaleRows 100000 z_k15_n04_024)).det = (2592567150800000:ℤ) / (100000^4:ℤ))
    {D_k15_n04_025 : Set (cube 3)}
    (hmeas_k15_n04_025 : MeasurableSet D_k15_n04_025)
    (hasc_k15_n04_025 : D_k15_n04_025 ⊆ ascending 3)
    (hgeom_k15_n04_025 : ∀ x ∈ D_k15_n04_025, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 15) (finish x) 2 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k15_n04_025 : (fullMatrix (scaleRows 100000 z_k15_n04_025)).det = (-485907105200000:ℤ) / (100000^4:ℤ))
    {D_k15_n04_026 : Set (cube 3)}
    (hmeas_k15_n04_026 : MeasurableSet D_k15_n04_026)
    (hasc_k15_n04_026 : D_k15_n04_026 ⊆ ascending 3)
    (hgeom_k15_n04_026 : ∀ x ∈ D_k15_n04_026, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents4_1 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k15_n04_026 : (fullMatrix (scaleRows 300000 z_k15_n04_026)).det = (-404952946090200000:ℤ) / (300000^4:ℤ)) :
    (sheet 15 (shell (scaleRows 100000 z_k15_n04_000) ∩ D_k15_n04_000)+sheet 15 (shell (scaleRows 100000 z_k15_n04_001) ∩ D_k15_n04_001)+sheet 15 (shell (scaleRows 100000 z_k15_n04_002) ∩ D_k15_n04_002)+sheet 15 (shell (scaleRows 100000 z_k15_n04_003) ∩ D_k15_n04_003)+sheet 15 (shell (scaleRows 50000 z_k15_n04_004) ∩ D_k15_n04_004)+sheet 15 (shell (scaleRows 50000 z_k15_n04_005) ∩ D_k15_n04_005)+sheet 15 (shell (scaleRows 50000 z_k15_n04_006) ∩ D_k15_n04_006)+sheet 15 (shell (scaleRows 100000 z_k15_n04_007) ∩ D_k15_n04_007)+sheet 15 (shell (scaleRows 100000 z_k15_n04_008) ∩ D_k15_n04_008)+sheet 15 (shell (scaleRows 50000 z_k15_n04_009) ∩ D_k15_n04_009)+sheet 15 (shell (scaleRows 100000 z_k15_n04_010) ∩ D_k15_n04_010)+sheet 15 (shell (scaleRows 100000 z_k15_n04_011) ∩ D_k15_n04_011)+sheet 15 (shell (scaleRows 100000 z_k15_n04_012) ∩ D_k15_n04_012)+sheet 15 (shell (scaleRows 50000 z_k15_n04_013) ∩ D_k15_n04_013)+sheet 15 (shell (scaleRows 50000 z_k15_n04_014) ∩ D_k15_n04_014)+sheet 15 (shell (scaleRows 50000 z_k15_n04_015) ∩ D_k15_n04_015)+sheet 15 (shell (scaleRows 50000 z_k15_n04_016) ∩ D_k15_n04_016)+sheet 15 (shell (scaleRows 50000 z_k15_n04_017) ∩ D_k15_n04_017)+sheet 15 (shell (scaleRows 50000 z_k15_n04_018) ∩ D_k15_n04_018)+sheet 15 (shell (scaleRows 100000 z_k15_n04_019) ∩ D_k15_n04_019)+sheet 15 (shell (scaleRows 100000 z_k15_n04_020) ∩ D_k15_n04_020)+sheet 15 (shell (scaleRows 100000 z_k15_n04_021) ∩ D_k15_n04_021)+sheet 15 (shell (scaleRows 50000 z_k15_n04_022) ∩ D_k15_n04_022)+sheet 15 (shell (scaleRows 50000 z_k15_n04_023) ∩ D_k15_n04_023)+sheet 15 (shell (scaleRows 100000 z_k15_n04_024) ∩ D_k15_n04_024)+sheet 15 (shell (scaleRows 100000 z_k15_n04_025) ∩ D_k15_n04_025)+sheet 15 (shell (scaleRows 300000 z_k15_n04_026) ∩ D_k15_n04_026)) ≤ (rate 15 2:ℝ) / 10^14 := by
  calc
    _ ≤ ((96844883:ℝ) / 10^14+(51203766:ℝ) / 10^14+(15352848:ℝ) / 10^14+(81509093:ℝ) / 10^14+(28105473:ℝ) / 10^14+(150049706:ℝ) / 10^14+(1489269508:ℝ) / 10^14+(287749:ℝ) / 10^14+(25864292:ℝ) / 10^14+(2425673887:ℝ) / 10^14+(3310335147:ℝ) / 10^14+(781993086:ℝ) / 10^14+(743854437:ℝ) / 10^14+(3813609768:ℝ) / 10^14+(4092076253:ℝ) / 10^14+(1608707165:ℝ) / 10^14+(2781506592:ℝ) / 10^14+(3617006793:ℝ) / 10^14+(918150648:ℝ) / 10^14+(1037043:ℝ) / 10^14+(245126899:ℝ) / 10^14+(152098976:ℝ) / 10^14+(335111248234:ℝ) / 10^14+(66562313632:ℝ) / 10^14+(42903934989:ℝ) / 10^14+(3347766973:ℝ) / 10^14+(791892073:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k15_n04_000 hf hmeas_k15_n04_000 hasc_k15_n04_000 hgeom_k15_n04_000 hdet_k15_n04_000) (sheet_k15_n04_001 hf hmeas_k15_n04_001 hasc_k15_n04_001 hgeom_k15_n04_001 hdet_k15_n04_001)) (sheet_k15_n04_002 hf hmeas_k15_n04_002 hasc_k15_n04_002 hgeom_k15_n04_002 hdet_k15_n04_002)) (sheet_k15_n04_003 hf hmeas_k15_n04_003 hasc_k15_n04_003 hgeom_k15_n04_003 hdet_k15_n04_003)) (sheet_k15_n04_004 hf hmeas_k15_n04_004 hasc_k15_n04_004 hgeom_k15_n04_004 hdet_k15_n04_004)) (sheet_k15_n04_005 hf hmeas_k15_n04_005 hasc_k15_n04_005 hgeom_k15_n04_005 hdet_k15_n04_005)) (sheet_k15_n04_006 hf hmeas_k15_n04_006 hasc_k15_n04_006 hgeom_k15_n04_006 hdet_k15_n04_006)) (sheet_k15_n04_007 hf hmeas_k15_n04_007 hasc_k15_n04_007 hgeom_k15_n04_007 hdet_k15_n04_007)) (sheet_k15_n04_008 hf hmeas_k15_n04_008 hasc_k15_n04_008 hgeom_k15_n04_008 hdet_k15_n04_008)) (sheet_k15_n04_009 hf hmeas_k15_n04_009 hasc_k15_n04_009 hgeom_k15_n04_009 hdet_k15_n04_009)) (sheet_k15_n04_010 hf hmeas_k15_n04_010 hasc_k15_n04_010 hgeom_k15_n04_010 hdet_k15_n04_010)) (sheet_k15_n04_011 hf hmeas_k15_n04_011 hasc_k15_n04_011 hgeom_k15_n04_011 hdet_k15_n04_011)) (sheet_k15_n04_012 hf hmeas_k15_n04_012 hasc_k15_n04_012 hgeom_k15_n04_012 hdet_k15_n04_012)) (sheet_k15_n04_013 hf hmeas_k15_n04_013 hasc_k15_n04_013 hgeom_k15_n04_013 hdet_k15_n04_013)) (sheet_k15_n04_014 hf hmeas_k15_n04_014 hasc_k15_n04_014 hgeom_k15_n04_014 hdet_k15_n04_014)) (sheet_k15_n04_015 hf hmeas_k15_n04_015 hasc_k15_n04_015 hgeom_k15_n04_015 hdet_k15_n04_015)) (sheet_k15_n04_016 hf hmeas_k15_n04_016 hasc_k15_n04_016 hgeom_k15_n04_016 hdet_k15_n04_016)) (sheet_k15_n04_017 hf hmeas_k15_n04_017 hasc_k15_n04_017 hgeom_k15_n04_017 hdet_k15_n04_017)) (sheet_k15_n04_018 hf hmeas_k15_n04_018 hasc_k15_n04_018 hgeom_k15_n04_018 hdet_k15_n04_018)) (sheet_k15_n04_019 hf hmeas_k15_n04_019 hasc_k15_n04_019 hgeom_k15_n04_019 hdet_k15_n04_019)) (sheet_k15_n04_020 hf hmeas_k15_n04_020 hasc_k15_n04_020 hgeom_k15_n04_020 hdet_k15_n04_020)) (sheet_k15_n04_021 hf hmeas_k15_n04_021 hasc_k15_n04_021 hgeom_k15_n04_021 hdet_k15_n04_021)) (sheet_k15_n04_022 hf hmeas_k15_n04_022 hasc_k15_n04_022 hgeom_k15_n04_022 hdet_k15_n04_022)) (sheet_k15_n04_023 hf hmeas_k15_n04_023 hasc_k15_n04_023 hgeom_k15_n04_023 hdet_k15_n04_023)) (sheet_k15_n04_024 hf hmeas_k15_n04_024 hasc_k15_n04_024 hgeom_k15_n04_024 hdet_k15_n04_024)) (sheet_k15_n04_025 hf hmeas_k15_n04_025 hasc_k15_n04_025 hgeom_k15_n04_025 hdet_k15_n04_025)) (sheet_k15_n04_026 hf hmeas_k15_n04_026 hasc_k15_n04_026 hgeom_k15_n04_026 hdet_k15_n04_026)
    _ = _ := by rw [←units_k15_n04]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k15_n04

end
end PrimeGap37.ExtM

import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k17_n05_000 : intRows 5 := ![![10284,10284,17287,17287,44858],![10578,10578,17140,17140,44564],![10284,10578,17140,17140,44858],![10284,10284,17140,17434,44858],![10431,10431,17140,17140,44858]]

def a_k17_n05_000 : digs 5 := ![-131700000000000,-131700000000000,-131700000000000,-131700000000000,-131700000000000]

def plan_k17_n05_000 : MidPlan 5 3 := (.node 1 3 (.node 2 3 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k17_n05_000 : ∀ i, ∑ j, z_k17_n05_000 i j = 100000 := by
  decide +kernel

theorem normalized_k17_n05_000 : normalized (scaleRows 100000 z_k17_n05_000) :=
  normalized_of_rows (by decide) rows_k17_n05_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_000 : a_k17_n05_000 = fun i => ExtD.bitHeight 17 98303 2 0 100000 (z_k17_n05_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_000 : wideNumer (10^18) plan_k17_n05_000 100000 z_k17_n05_000 a_k17_n05_000 = some 3252221642939506490659242660394556160000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_000 : Chopped (scaleRows 100000 z_k17_n05_000) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 98303 2 0 100000 (z_k17_n05_000 i))) ((3252221642939506490659242660394556160000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k17_n05_000]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_000

theorem price_k17_n05_000 (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_000)).det = (186779552400000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k17_n05_000) * (normVol 4 * ((3252221642939506490659242660394556160000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (6538927:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_000 hdet (by decide +kernel)

theorem sheet_k17_n05_000 (hf : FiniteKK 17 4) {D_k17_n05_000 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_000)
    (hasc : D_k17_n05_000 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_000, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 2 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_000)).det = (186779552400000:ℤ) / (100000^5:ℤ)) :
    sheet 17 (shell (scaleRows 100000 z_k17_n05_000) ∩ D_k17_n05_000) ≤ (6538927:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_000 100000 z_k17_n05_000 (fun i => ExtD.bitHeight 17 98303 2 0 100000 (z_k17_n05_000 i)) = some 3252221642939506490659242660394556160000000000000000000000 := by
    rw [←height_k17_n05_000]
    exact evaluate_k17_n05_000
  have htracks : tracks 17 D_k17_n05_000 (scaleRows 100000 z_k17_n05_000) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 98303 2 0 100000 (z_k17_n05_000 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 98303) (q := 2) (r := 0)
      (P := ExtD.parents5_0) (d := 100000) (Z := z_k17_n05_000) (D := D_k17_n05_000)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k17_n05_000 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 3252221642939506490659242660394556160000000000000000000000) (A := fun i => ExtD.bitHeight 17 98303 2 0 100000 (z_k17_n05_000 i)) (Z := z_k17_n05_000) (D := D_k17_n05_000) (t := plan_k17_n05_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_000 htracks
  exact hp.trans (price_k17_n05_000 hdet)

#print axioms rows_k17_n05_000

#print axioms normalized_k17_n05_000

#print axioms height_k17_n05_000

#print axioms evaluate_k17_n05_000

#print axioms chopped_k17_n05_000

#print axioms price_k17_n05_000

#print axioms sheet_k17_n05_000

def z_k17_n05_001 : intRows 5 := ![![30852,30852,30852,72870,134574],![30852,30852,41322,62400,134574],![36087,36087,36087,62400,129339],![30852,36087,36087,62400,134574],![34342,34342,34342,62400,134574]]

def a_k17_n05_001 : digs 5 := ![-134100000000000,-134100000000000,-134100000000000,-134100000000000,-134100000000000]

def plan_k17_n05_001 : MidPlan 5 3 := (.node 0 1 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k17_n05_001 : ∀ i, ∑ j, z_k17_n05_001 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_001 : normalized (scaleRows 300000 z_k17_n05_001) :=
  normalized_of_rows (by decide) rows_k17_n05_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_001 : a_k17_n05_001 = fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_001 : wideNumer (10^18) plan_k17_n05_001 300000 z_k17_n05_001 a_k17_n05_001 = some 3502125112210627028429839778280299520000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_001 : Chopped (scaleRows 300000 z_k17_n05_001) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_001 i))) ((3502125112210627028429839778280299520000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_001]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_001

theorem price_k17_n05_001 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_001)).det = (-300418542920250000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_001) * (normVol 4 * ((3502125112210627028429839778280299520000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (5178531368:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_001 hdet (by decide +kernel)

theorem sheet_k17_n05_001 (hf : FiniteKK 17 4) {D_k17_n05_001 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_001)
    (hasc : D_k17_n05_001 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_001, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_001)).det = (-300418542920250000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_001) ∩ D_k17_n05_001) ≤ (5178531368:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_001 300000 z_k17_n05_001 (fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_001 i)) = some 3502125112210627028429839778280299520000000000000000000000 := by
    rw [←height_k17_n05_001]
    exact evaluate_k17_n05_001
  have htracks : tracks 17 D_k17_n05_001 (scaleRows 300000 z_k17_n05_001) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_001 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 98303) (q := 3) (r := 0)
      (P := ExtD.parents5_0) (d := 300000) (Z := z_k17_n05_001) (D := D_k17_n05_001)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k17_n05_001 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 3502125112210627028429839778280299520000000000000000000000) (A := fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_001 i)) (Z := z_k17_n05_001) (D := D_k17_n05_001) (t := plan_k17_n05_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_001 htracks
  exact hp.trans (price_k17_n05_001 hdet)

#print axioms rows_k17_n05_001

#print axioms normalized_k17_n05_001

#print axioms height_k17_n05_001

#print axioms evaluate_k17_n05_001

#print axioms chopped_k17_n05_001

#print axioms price_k17_n05_001

#print axioms sheet_k17_n05_001

def z_k17_n05_002 : intRows 5 := ![![31734,31734,51420,51420,133692],![30852,31734,51420,51420,134574],![30852,30852,51420,52302,134574],![31293,31293,51420,51420,134574],![38002,38002,38002,51420,134574]]

def a_k17_n05_002 : digs 5 := ![-134100000000000,-134100000000000,-134100000000000,-134100000000000,-134100000000000]

def plan_k17_n05_002 : MidPlan 5 3 := (.node 2 4 (.node 1 4 (.node 3 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 4 .leaf .leaf)))

theorem rows_k17_n05_002 : ∀ i, ∑ j, z_k17_n05_002 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_002 : normalized (scaleRows 300000 z_k17_n05_002) :=
  normalized_of_rows (by decide) rows_k17_n05_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_002 : a_k17_n05_002 = fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_002 : wideNumer (10^18) plan_k17_n05_002 300000 z_k17_n05_002 a_k17_n05_002 = some 3279522406840618604079227419229299200000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_002 : Chopped (scaleRows 300000 z_k17_n05_002) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_002 i))) ((3279522406840618604079227419229299200000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_002]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_002

theorem price_k17_n05_002 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_002)).det = (-1380971773893600000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_002) * (normVol 4 * ((3279522406840618604079227419229299200000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (22291723:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_002 hdet (by decide +kernel)

theorem sheet_k17_n05_002 (hf : FiniteKK 17 4) {D_k17_n05_002 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_002)
    (hasc : D_k17_n05_002 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_002, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_002)).det = (-1380971773893600000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_002) ∩ D_k17_n05_002) ≤ (22291723:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_002 300000 z_k17_n05_002 (fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_002 i)) = some 3279522406840618604079227419229299200000000000000000000000 := by
    rw [←height_k17_n05_002]
    exact evaluate_k17_n05_002
  have htracks : tracks 17 D_k17_n05_002 (scaleRows 300000 z_k17_n05_002) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_002 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 98303) (q := 3) (r := 0)
      (P := ExtD.parents5_0) (d := 300000) (Z := z_k17_n05_002) (D := D_k17_n05_002)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k17_n05_002 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 3279522406840618604079227419229299200000000000000000000000) (A := fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_002 i)) (Z := z_k17_n05_002) (D := D_k17_n05_002) (t := plan_k17_n05_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_002 htracks
  exact hp.trans (price_k17_n05_002 hdet)

#print axioms rows_k17_n05_002

#print axioms normalized_k17_n05_002

#print axioms height_k17_n05_002

#print axioms evaluate_k17_n05_002

#print axioms chopped_k17_n05_002

#print axioms price_k17_n05_002

#print axioms sheet_k17_n05_002

def z_k17_n05_003 : intRows 5 := ![![15867,15867,25710,25710,66846],![15426,15867,25710,25710,67287],![15426,15426,25710,26151,67287],![19001,19001,19001,25710,67287],![17171,17171,17171,31200,67287]]

def a_k17_n05_003 : digs 5 := ![-67050000000000,-67050000000000,-67050000000000,-67050000000000,-67050000000000]

def plan_k17_n05_003 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 2 3 (.node 1 3 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k17_n05_003 : ∀ i, ∑ j, z_k17_n05_003 i j = 150000 := by
  decide +kernel

theorem normalized_k17_n05_003 : normalized (scaleRows 150000 z_k17_n05_003) :=
  normalized_of_rows (by decide) rows_k17_n05_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_003 : a_k17_n05_003 = fun i => ExtD.bitHeight 17 98303 3 0 150000 (z_k17_n05_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_003 : wideNumer (10^18) plan_k17_n05_003 150000 z_k17_n05_003 a_k17_n05_003 = some 819493156194806229421970862181287360000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_003 : Chopped (scaleRows 150000 z_k17_n05_003) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 17 98303 3 0 150000 (z_k17_n05_003 i))) ((819493156194806229421970862181287360000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k17_n05_003]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_003

theorem price_k17_n05_003 (hdet : (fullMatrix (scaleRows 150000 z_k17_n05_003)).det = (-549011694798000000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k17_n05_003) * (normVol 4 * ((819493156194806229421970862181287360000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (283455649:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_003 hdet (by decide +kernel)

theorem sheet_k17_n05_003 (hf : FiniteKK 17 4) {D_k17_n05_003 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_003)
    (hasc : D_k17_n05_003 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_003, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 150000 z_k17_n05_003)).det = (-549011694798000000:ℤ) / (150000^5:ℤ)) :
    sheet 17 (shell (scaleRows 150000 z_k17_n05_003) ∩ D_k17_n05_003) ≤ (283455649:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_003 150000 z_k17_n05_003 (fun i => ExtD.bitHeight 17 98303 3 0 150000 (z_k17_n05_003 i)) = some 819493156194806229421970862181287360000000000000000000000 := by
    rw [←height_k17_n05_003]
    exact evaluate_k17_n05_003
  have htracks : tracks 17 D_k17_n05_003 (scaleRows 150000 z_k17_n05_003) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 17 98303 3 0 150000 (z_k17_n05_003 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 98303) (q := 3) (r := 0)
      (P := ExtD.parents5_0) (d := 150000) (Z := z_k17_n05_003) (D := D_k17_n05_003)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k17_n05_003 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 819493156194806229421970862181287360000000000000000000000) (A := fun i => ExtD.bitHeight 17 98303 3 0 150000 (z_k17_n05_003 i)) (Z := z_k17_n05_003) (D := D_k17_n05_003) (t := plan_k17_n05_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_003 htracks
  exact hp.trans (price_k17_n05_003 hdet)

#print axioms rows_k17_n05_003

#print axioms normalized_k17_n05_003

#print axioms height_k17_n05_003

#print axioms evaluate_k17_n05_003

#print axioms chopped_k17_n05_003

#print axioms price_k17_n05_003

#print axioms sheet_k17_n05_003

def z_k17_n05_004 : intRows 5 := ![![15867,15867,25710,25710,66846],![15426,15867,25710,25710,67287],![15426,15426,25710,26151,67287],![15426,15426,20661,31200,67287],![17171,17171,17171,31200,67287]]

def a_k17_n05_004 : digs 5 := ![-67050000000000,-67050000000000,-67050000000000,-67050000000000,-67050000000000]

def plan_k17_n05_004 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k17_n05_004 : ∀ i, ∑ j, z_k17_n05_004 i j = 150000 := by
  decide +kernel

theorem normalized_k17_n05_004 : normalized (scaleRows 150000 z_k17_n05_004) :=
  normalized_of_rows (by decide) rows_k17_n05_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_004 : a_k17_n05_004 = fun i => ExtD.bitHeight 17 98303 3 0 150000 (z_k17_n05_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_004 : wideNumer (10^18) plan_k17_n05_004 150000 z_k17_n05_004 a_k17_n05_004 = some 844402567498616284811771826787067520000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_004 : Chopped (scaleRows 150000 z_k17_n05_004) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 17 98303 3 0 150000 (z_k17_n05_004 i))) ((844402567498616284811771826787067520000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k17_n05_004]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_004

theorem price_k17_n05_004 (hdet : (fullMatrix (scaleRows 150000 z_k17_n05_004)).det = (257021373435750000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k17_n05_004) * (normVol 4 * ((844402567498616284811771826787067520000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (136734144:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_004 hdet (by decide +kernel)

theorem sheet_k17_n05_004 (hf : FiniteKK 17 4) {D_k17_n05_004 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_004)
    (hasc : D_k17_n05_004 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_004, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 150000 z_k17_n05_004)).det = (257021373435750000:ℤ) / (150000^5:ℤ)) :
    sheet 17 (shell (scaleRows 150000 z_k17_n05_004) ∩ D_k17_n05_004) ≤ (136734144:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_004 150000 z_k17_n05_004 (fun i => ExtD.bitHeight 17 98303 3 0 150000 (z_k17_n05_004 i)) = some 844402567498616284811771826787067520000000000000000000000 := by
    rw [←height_k17_n05_004]
    exact evaluate_k17_n05_004
  have htracks : tracks 17 D_k17_n05_004 (scaleRows 150000 z_k17_n05_004) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 17 98303 3 0 150000 (z_k17_n05_004 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 98303) (q := 3) (r := 0)
      (P := ExtD.parents5_0) (d := 150000) (Z := z_k17_n05_004) (D := D_k17_n05_004)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k17_n05_004 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 844402567498616284811771826787067520000000000000000000000) (A := fun i => ExtD.bitHeight 17 98303 3 0 150000 (z_k17_n05_004 i)) (Z := z_k17_n05_004) (D := D_k17_n05_004) (t := plan_k17_n05_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_004 htracks
  exact hp.trans (price_k17_n05_004 hdet)

#print axioms rows_k17_n05_004

#print axioms normalized_k17_n05_004

#print axioms height_k17_n05_004

#print axioms evaluate_k17_n05_004

#print axioms chopped_k17_n05_004

#print axioms price_k17_n05_004

#print axioms sheet_k17_n05_004

def z_k17_n05_005 : intRows 5 := ![![31734,31734,51420,51420,133692],![30852,31734,51420,51420,134574],![30852,41577,41577,51420,134574],![38002,38002,38002,51420,134574],![34342,34342,34342,62400,134574]]

def a_k17_n05_005 : digs 5 := ![-134100000000000,-134100000000000,-134100000000000,-134100000000000,-134100000000000]

def plan_k17_n05_005 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k17_n05_005 : ∀ i, ∑ j, z_k17_n05_005 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_005 : normalized (scaleRows 300000 z_k17_n05_005) :=
  normalized_of_rows (by decide) rows_k17_n05_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_005 : a_k17_n05_005 = fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_005 : wideNumer (10^18) plan_k17_n05_005 300000 z_k17_n05_005 a_k17_n05_005 = some 3234597831614836915675756308806929920000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_005 : Chopped (scaleRows 300000 z_k17_n05_005) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_005 i))) ((3234597831614836915675756308806929920000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_005]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_005

theorem price_k17_n05_005 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_005)).det = (204468168504600000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_005) * (normVol 4 * ((3234597831614836915675756308806929920000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (3255323975:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_005 hdet (by decide +kernel)

theorem sheet_k17_n05_005 (hf : FiniteKK 17 4) {D_k17_n05_005 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_005)
    (hasc : D_k17_n05_005 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_005, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_005)).det = (204468168504600000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_005) ∩ D_k17_n05_005) ≤ (3255323975:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_005 300000 z_k17_n05_005 (fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_005 i)) = some 3234597831614836915675756308806929920000000000000000000000 := by
    rw [←height_k17_n05_005]
    exact evaluate_k17_n05_005
  have htracks : tracks 17 D_k17_n05_005 (scaleRows 300000 z_k17_n05_005) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_005 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 98303) (q := 3) (r := 0)
      (P := ExtD.parents5_0) (d := 300000) (Z := z_k17_n05_005) (D := D_k17_n05_005)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k17_n05_005 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 3234597831614836915675756308806929920000000000000000000000) (A := fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_005 i)) (Z := z_k17_n05_005) (D := D_k17_n05_005) (t := plan_k17_n05_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_005 htracks
  exact hp.trans (price_k17_n05_005 hdet)

#print axioms rows_k17_n05_005

#print axioms normalized_k17_n05_005

#print axioms height_k17_n05_005

#print axioms evaluate_k17_n05_005

#print axioms chopped_k17_n05_005

#print axioms price_k17_n05_005

#print axioms sheet_k17_n05_005

def z_k17_n05_006 : intRows 5 := ![![31734,31734,51420,51420,133692],![30852,31734,51420,51420,134574],![30852,41577,41577,51420,134574],![30852,36087,36087,62400,134574],![34342,34342,34342,62400,134574]]

def a_k17_n05_006 : digs 5 := ![-134100000000000,-134100000000000,-134100000000000,-134100000000000,-134100000000000]

def plan_k17_n05_006 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k17_n05_006 : ∀ i, ∑ j, z_k17_n05_006 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_006 : normalized (scaleRows 300000 z_k17_n05_006) :=
  normalized_of_rows (by decide) rows_k17_n05_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_006 : a_k17_n05_006 = fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_006 : wideNumer (10^18) plan_k17_n05_006 300000 z_k17_n05_006 a_k17_n05_006 = some 3310329729036255045265056008878583040000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_006 : Chopped (scaleRows 300000 z_k17_n05_006) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_006 i))) ((3310329729036255045265056008878583040000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_006]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_006

theorem price_k17_n05_006 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_006)).det = (-99803343787560000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_006) * (normVol 4 * ((3310329729036255045265056008878583040000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (1626164834:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_006 hdet (by decide +kernel)

theorem sheet_k17_n05_006 (hf : FiniteKK 17 4) {D_k17_n05_006 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_006)
    (hasc : D_k17_n05_006 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_006, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_006)).det = (-99803343787560000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_006) ∩ D_k17_n05_006) ≤ (1626164834:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_006 300000 z_k17_n05_006 (fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_006 i)) = some 3310329729036255045265056008878583040000000000000000000000 := by
    rw [←height_k17_n05_006]
    exact evaluate_k17_n05_006
  have htracks : tracks 17 D_k17_n05_006 (scaleRows 300000 z_k17_n05_006) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_006 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 98303) (q := 3) (r := 0)
      (P := ExtD.parents5_0) (d := 300000) (Z := z_k17_n05_006) (D := D_k17_n05_006)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k17_n05_006 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 3310329729036255045265056008878583040000000000000000000000) (A := fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_006 i)) (Z := z_k17_n05_006) (D := D_k17_n05_006) (t := plan_k17_n05_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_006 htracks
  exact hp.trans (price_k17_n05_006 hdet)

#print axioms rows_k17_n05_006

#print axioms normalized_k17_n05_006

#print axioms height_k17_n05_006

#print axioms evaluate_k17_n05_006

#print axioms chopped_k17_n05_006

#print axioms price_k17_n05_006

#print axioms sheet_k17_n05_006

def z_k17_n05_007 : intRows 5 := ![![31734,31734,51420,51420,133692],![30852,31734,51420,51420,134574],![30852,30852,41322,62400,134574],![30852,36087,36087,62400,134574],![34342,34342,34342,62400,134574]]

def a_k17_n05_007 : digs 5 := ![-134100000000000,-134100000000000,-134100000000000,-134100000000000,-134100000000000]

def plan_k17_n05_007 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k17_n05_007 : ∀ i, ∑ j, z_k17_n05_007 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_007 : normalized (scaleRows 300000 z_k17_n05_007) :=
  normalized_of_rows (by decide) rows_k17_n05_007

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_007 : a_k17_n05_007 = fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_007 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_007 : wideNumer (10^18) plan_k17_n05_007 300000 z_k17_n05_007 a_k17_n05_007 = some 3386781642960821134131842293145786880000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_007 : Chopped (scaleRows 300000 z_k17_n05_007) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_007 i))) ((3386781642960821134131842293145786880000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_007]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_007

theorem price_k17_n05_007 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_007)).det = (53080412956200000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_007) * (normVol 4 * ((3386781642960821134131842293145786880000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (884850110:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_007 hdet (by decide +kernel)

theorem sheet_k17_n05_007 (hf : FiniteKK 17 4) {D_k17_n05_007 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_007)
    (hasc : D_k17_n05_007 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_007, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_007)).det = (53080412956200000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_007) ∩ D_k17_n05_007) ≤ (884850110:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_007 300000 z_k17_n05_007 (fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_007 i)) = some 3386781642960821134131842293145786880000000000000000000000 := by
    rw [←height_k17_n05_007]
    exact evaluate_k17_n05_007
  have htracks : tracks 17 D_k17_n05_007 (scaleRows 300000 z_k17_n05_007) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_007 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 98303) (q := 3) (r := 0)
      (P := ExtD.parents5_0) (d := 300000) (Z := z_k17_n05_007) (D := D_k17_n05_007)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k17_n05_007 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 3386781642960821134131842293145786880000000000000000000000) (A := fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_007 i)) (Z := z_k17_n05_007) (D := D_k17_n05_007) (t := plan_k17_n05_007)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_007 htracks
  exact hp.trans (price_k17_n05_007 hdet)

#print axioms rows_k17_n05_007

#print axioms normalized_k17_n05_007

#print axioms height_k17_n05_007

#print axioms evaluate_k17_n05_007

#print axioms chopped_k17_n05_007

#print axioms price_k17_n05_007

#print axioms sheet_k17_n05_007

def z_k17_n05_008 : intRows 5 := ![![31734,31734,51420,51420,133692],![41577,41577,41577,51420,123849],![30852,41577,41577,51420,134574],![38002,38002,38002,51420,134574],![34342,34342,34342,62400,134574]]

def a_k17_n05_008 : digs 5 := ![-134100000000000,-134100000000000,-134100000000000,-134100000000000,-134100000000000]

def plan_k17_n05_008 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k17_n05_008 : ∀ i, ∑ j, z_k17_n05_008 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_008 : normalized (scaleRows 300000 z_k17_n05_008) :=
  normalized_of_rows (by decide) rows_k17_n05_008

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_008 : a_k17_n05_008 = fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_008 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_008 : wideNumer (10^18) plan_k17_n05_008 300000 z_k17_n05_008 a_k17_n05_008 = some 3070476387872680116236217685378018560000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_008 : Chopped (scaleRows 300000 z_k17_n05_008) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_008 i))) ((3070476387872680116236217685378018560000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_008]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_008

theorem price_k17_n05_008 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_008)).det = (-2486305110217500000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_008) * (normVol 4 * ((3070476387872680116236217685378018560000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (37575814513:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_008 hdet (by decide +kernel)

theorem sheet_k17_n05_008 (hf : FiniteKK 17 4) {D_k17_n05_008 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_008)
    (hasc : D_k17_n05_008 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_008, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_008)).det = (-2486305110217500000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_008) ∩ D_k17_n05_008) ≤ (37575814513:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_008 300000 z_k17_n05_008 (fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_008 i)) = some 3070476387872680116236217685378018560000000000000000000000 := by
    rw [←height_k17_n05_008]
    exact evaluate_k17_n05_008
  have htracks : tracks 17 D_k17_n05_008 (scaleRows 300000 z_k17_n05_008) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_008 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 98303) (q := 3) (r := 0)
      (P := ExtD.parents5_0) (d := 300000) (Z := z_k17_n05_008) (D := D_k17_n05_008)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k17_n05_008 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 3070476387872680116236217685378018560000000000000000000000) (A := fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_008 i)) (Z := z_k17_n05_008) (D := D_k17_n05_008) (t := plan_k17_n05_008)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_008 htracks
  exact hp.trans (price_k17_n05_008 hdet)

#print axioms rows_k17_n05_008

#print axioms normalized_k17_n05_008

#print axioms height_k17_n05_008

#print axioms evaluate_k17_n05_008

#print axioms chopped_k17_n05_008

#print axioms price_k17_n05_008

#print axioms sheet_k17_n05_008

def z_k17_n05_009 : intRows 5 := ![![31734,31734,51420,51420,133692],![41577,41577,41577,51420,123849],![30852,41577,41577,51420,134574],![30852,36087,36087,62400,134574],![34342,34342,34342,62400,134574]]

def a_k17_n05_009 : digs 5 := ![-134100000000000,-134100000000000,-134100000000000,-134100000000000,-134100000000000]

def plan_k17_n05_009 : MidPlan 5 3 := (.node 0 4 (.node 1 3 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k17_n05_009 : ∀ i, ∑ j, z_k17_n05_009 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_009 : normalized (scaleRows 300000 z_k17_n05_009) :=
  normalized_of_rows (by decide) rows_k17_n05_009

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_009 : a_k17_n05_009 = fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_009 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_009 : wideNumer (10^18) plan_k17_n05_009 300000 z_k17_n05_009 a_k17_n05_009 = some 3143582202595370338575629736614380800000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_009 : Chopped (scaleRows 300000 z_k17_n05_009) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_009 i))) ((3143582202595370338575629736614380800000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_009]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_009

theorem price_k17_n05_009 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_009)).det = (1213595081770500000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_009) * (normVol 4 * ((3143582202595370338575629736614380800000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (18777892475:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_009 hdet (by decide +kernel)

theorem sheet_k17_n05_009 (hf : FiniteKK 17 4) {D_k17_n05_009 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_009)
    (hasc : D_k17_n05_009 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_009, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_009)).det = (1213595081770500000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_009) ∩ D_k17_n05_009) ≤ (18777892475:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_009 300000 z_k17_n05_009 (fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_009 i)) = some 3143582202595370338575629736614380800000000000000000000000 := by
    rw [←height_k17_n05_009]
    exact evaluate_k17_n05_009
  have htracks : tracks 17 D_k17_n05_009 (scaleRows 300000 z_k17_n05_009) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_009 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 98303) (q := 3) (r := 0)
      (P := ExtD.parents5_0) (d := 300000) (Z := z_k17_n05_009) (D := D_k17_n05_009)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k17_n05_009 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 3143582202595370338575629736614380800000000000000000000000) (A := fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_009 i)) (Z := z_k17_n05_009) (D := D_k17_n05_009) (t := plan_k17_n05_009)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_009 htracks
  exact hp.trans (price_k17_n05_009 hdet)

#print axioms rows_k17_n05_009

#print axioms normalized_k17_n05_009

#print axioms height_k17_n05_009

#print axioms evaluate_k17_n05_009

#print axioms chopped_k17_n05_009

#print axioms price_k17_n05_009

#print axioms sheet_k17_n05_009

def z_k17_n05_010 : intRows 5 := ![![31734,31734,51420,51420,133692],![41577,41577,41577,51420,123849],![36087,36087,36087,62400,129339],![30852,36087,36087,62400,134574],![34342,34342,34342,62400,134574]]

def a_k17_n05_010 : digs 5 := ![-134100000000000,-134100000000000,-134100000000000,-134100000000000,-134100000000000]

def plan_k17_n05_010 : MidPlan 5 3 := (.node 0 4 (.node 1 3 (.node 0 2 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 2 (.node 1 3 .leaf .leaf) (.node 1 3 .leaf .leaf)))

theorem rows_k17_n05_010 : ∀ i, ∑ j, z_k17_n05_010 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_010 : normalized (scaleRows 300000 z_k17_n05_010) :=
  normalized_of_rows (by decide) rows_k17_n05_010

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_010 : a_k17_n05_010 = fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_010 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_010 : wideNumer (10^18) plan_k17_n05_010 300000 z_k17_n05_010 a_k17_n05_010 = some 3128471314695392614887329046529896960000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_010 : Chopped (scaleRows 300000 z_k17_n05_010) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_010 i))) ((3128471314695392614887329046529896960000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_010]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_010

theorem price_k17_n05_010 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_010)).det = (-592370186766300000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_010) * (normVol 4 * ((3128471314695392614887329046529896960000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (9121653880:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_010 hdet (by decide +kernel)

theorem sheet_k17_n05_010 (hf : FiniteKK 17 4) {D_k17_n05_010 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_010)
    (hasc : D_k17_n05_010 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_010, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_010)).det = (-592370186766300000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_010) ∩ D_k17_n05_010) ≤ (9121653880:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_010 300000 z_k17_n05_010 (fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_010 i)) = some 3128471314695392614887329046529896960000000000000000000000 := by
    rw [←height_k17_n05_010]
    exact evaluate_k17_n05_010
  have htracks : tracks 17 D_k17_n05_010 (scaleRows 300000 z_k17_n05_010) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_010 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 98303) (q := 3) (r := 0)
      (P := ExtD.parents5_0) (d := 300000) (Z := z_k17_n05_010) (D := D_k17_n05_010)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k17_n05_010 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 3128471314695392614887329046529896960000000000000000000000) (A := fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_010 i)) (Z := z_k17_n05_010) (D := D_k17_n05_010) (t := plan_k17_n05_010)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_010 htracks
  exact hp.trans (price_k17_n05_010 hdet)

#print axioms rows_k17_n05_010

#print axioms normalized_k17_n05_010

#print axioms height_k17_n05_010

#print axioms evaluate_k17_n05_010

#print axioms chopped_k17_n05_010

#print axioms price_k17_n05_010

#print axioms sheet_k17_n05_010

def z_k17_n05_011 : intRows 5 := ![![31734,31734,51420,51420,133692],![30852,30852,41322,62400,134574],![36087,36087,36087,62400,129339],![30852,36087,36087,62400,134574],![34342,34342,34342,62400,134574]]

def a_k17_n05_011 : digs 5 := ![-134100000000000,-134100000000000,-134100000000000,-134100000000000,-134100000000000]

def plan_k17_n05_011 : MidPlan 5 3 := (.node 0 4 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k17_n05_011 : ∀ i, ∑ j, z_k17_n05_011 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_011 : normalized (scaleRows 300000 z_k17_n05_011) :=
  normalized_of_rows (by decide) rows_k17_n05_011

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_011 : a_k17_n05_011 = fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_011 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_011 : wideNumer (10^18) plan_k17_n05_011 300000 z_k17_n05_011 a_k17_n05_011 = some 3341406049127699542690362515932861440000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_011 : Chopped (scaleRows 300000 z_k17_n05_011) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_011 i))) ((3341406049127699542690362515932861440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_011]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_011

theorem price_k17_n05_011 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_011)).det = (315052110913500000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_011) * (normVol 4 * ((3341406049127699542690362515932861440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (5181552074:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_011 hdet (by decide +kernel)

theorem sheet_k17_n05_011 (hf : FiniteKK 17 4) {D_k17_n05_011 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_011)
    (hasc : D_k17_n05_011 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_011, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_011)).det = (315052110913500000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_011) ∩ D_k17_n05_011) ≤ (5181552074:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_011 300000 z_k17_n05_011 (fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_011 i)) = some 3341406049127699542690362515932861440000000000000000000000 := by
    rw [←height_k17_n05_011]
    exact evaluate_k17_n05_011
  have htracks : tracks 17 D_k17_n05_011 (scaleRows 300000 z_k17_n05_011) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_011 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 98303) (q := 3) (r := 0)
      (P := ExtD.parents5_0) (d := 300000) (Z := z_k17_n05_011) (D := D_k17_n05_011)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k17_n05_011 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 3341406049127699542690362515932861440000000000000000000000) (A := fun i => ExtD.bitHeight 17 98303 3 0 300000 (z_k17_n05_011 i)) (Z := z_k17_n05_011) (D := D_k17_n05_011) (t := plan_k17_n05_011)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_011 htracks
  exact hp.trans (price_k17_n05_011 hdet)

#print axioms rows_k17_n05_011

#print axioms normalized_k17_n05_011

#print axioms height_k17_n05_011

#print axioms evaluate_k17_n05_011

#print axioms chopped_k17_n05_011

#print axioms price_k17_n05_011

#print axioms sheet_k17_n05_011

def z_k17_n05_012 : intRows 5 := ![![89716,89716,89716,89716,241136],![61704,89716,89716,89716,269148],![82713,82713,82713,82713,269148],![62586,62586,102840,102840,269148],![76004,76004,76004,102840,269148]]

def a_k17_n05_012 : digs 5 := ![253800000000000,253800000000000,253800000000000,253800000000000,253800000000000]

def plan_k17_n05_012 : MidPlan 5 3 := (.node 0 3 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k17_n05_012 : ∀ i, ∑ j, z_k17_n05_012 i j = 600000 := by
  decide +kernel

theorem normalized_k17_n05_012 : normalized (scaleRows 600000 z_k17_n05_012) :=
  normalized_of_rows (by decide) rows_k17_n05_012

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_012 : a_k17_n05_012 = fun i => ExtD.bitHeight 17 98303 4 0 600000 (z_k17_n05_012 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_012 : wideNumer (10^18) plan_k17_n05_012 600000 z_k17_n05_012 a_k17_n05_012 = some 10528128579193775300522224971568189440000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_012 : Chopped (scaleRows 600000 z_k17_n05_012) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 17 98303 4 0 600000 (z_k17_n05_012 i))) ((10528128579193775300522224971568189440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k17_n05_012]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_012

theorem price_k17_n05_012 (hdet : (fullMatrix (scaleRows 600000 z_k17_n05_012)).det = (127147059227412230400000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k17_n05_012) * (normVol 4 * ((10528128579193775300522224971568189440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (51474928176:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_012 hdet (by decide +kernel)

theorem sheet_k17_n05_012 (hf : FiniteKK 17 4) {D_k17_n05_012 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_012)
    (hasc : D_k17_n05_012 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_012, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 4 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 600000 z_k17_n05_012)).det = (127147059227412230400000:ℤ) / (600000^5:ℤ)) :
    sheet 17 (shell (scaleRows 600000 z_k17_n05_012) ∩ D_k17_n05_012) ≤ (51474928176:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_012 600000 z_k17_n05_012 (fun i => ExtD.bitHeight 17 98303 4 0 600000 (z_k17_n05_012 i)) = some 10528128579193775300522224971568189440000000000000000000000 := by
    rw [←height_k17_n05_012]
    exact evaluate_k17_n05_012
  have htracks : tracks 17 D_k17_n05_012 (scaleRows 600000 z_k17_n05_012) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 17 98303 4 0 600000 (z_k17_n05_012 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 98303) (q := 4) (r := 0)
      (P := ExtD.parents5_0) (d := 600000) (Z := z_k17_n05_012) (D := D_k17_n05_012)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k17_n05_012 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 10528128579193775300522224971568189440000000000000000000000) (A := fun i => ExtD.bitHeight 17 98303 4 0 600000 (z_k17_n05_012 i)) (Z := z_k17_n05_012) (D := D_k17_n05_012) (t := plan_k17_n05_012)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_012 htracks
  exact hp.trans (price_k17_n05_012 hdet)

#print axioms rows_k17_n05_012

#print axioms normalized_k17_n05_012

#print axioms height_k17_n05_012

#print axioms evaluate_k17_n05_012

#print axioms chopped_k17_n05_012

#print axioms price_k17_n05_012

#print axioms sheet_k17_n05_012

def z_k17_n05_013 : intRows 5 := ![![44858,44858,44858,44858,120568],![30852,44858,44858,44858,134574],![30852,31734,51420,51420,134574],![31293,31293,51420,51420,134574],![38002,38002,38002,51420,134574]]

def a_k17_n05_013 : digs 5 := ![126900000000000,126900000000000,126900000000000,126900000000000,126900000000000]

def plan_k17_n05_013 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k17_n05_013 : ∀ i, ∑ j, z_k17_n05_013 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_013 : normalized (scaleRows 300000 z_k17_n05_013) :=
  normalized_of_rows (by decide) rows_k17_n05_013

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_013 : a_k17_n05_013 = fun i => ExtD.bitHeight 17 98303 4 0 300000 (z_k17_n05_013 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_013 : wideNumer (10^18) plan_k17_n05_013 300000 z_k17_n05_013 a_k17_n05_013 = some 2695189274880088906677355416262241280000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_013 : Chopped (scaleRows 300000 z_k17_n05_013) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 4 0 300000 (z_k17_n05_013 i))) ((2695189274880088906677355416262241280000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_013]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_013

theorem price_k17_n05_013 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_013)).det = (-163154095444720800000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_013) * (normVol 4 * ((2695189274880088906677355416262241280000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (2164389749:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_013 hdet (by decide +kernel)

theorem sheet_k17_n05_013 (hf : FiniteKK 17 4) {D_k17_n05_013 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_013)
    (hasc : D_k17_n05_013 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_013, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 4 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_013)).det = (-163154095444720800000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_013) ∩ D_k17_n05_013) ≤ (2164389749:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_013 300000 z_k17_n05_013 (fun i => ExtD.bitHeight 17 98303 4 0 300000 (z_k17_n05_013 i)) = some 2695189274880088906677355416262241280000000000000000000000 := by
    rw [←height_k17_n05_013]
    exact evaluate_k17_n05_013
  have htracks : tracks 17 D_k17_n05_013 (scaleRows 300000 z_k17_n05_013) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 4 0 300000 (z_k17_n05_013 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 98303) (q := 4) (r := 0)
      (P := ExtD.parents5_0) (d := 300000) (Z := z_k17_n05_013) (D := D_k17_n05_013)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k17_n05_013 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 2695189274880088906677355416262241280000000000000000000000) (A := fun i => ExtD.bitHeight 17 98303 4 0 300000 (z_k17_n05_013 i)) (Z := z_k17_n05_013) (D := D_k17_n05_013) (t := plan_k17_n05_013)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_013 htracks
  exact hp.trans (price_k17_n05_013 hdet)

#print axioms rows_k17_n05_013

#print axioms normalized_k17_n05_013

#print axioms height_k17_n05_013

#print axioms evaluate_k17_n05_013

#print axioms chopped_k17_n05_013

#print axioms price_k17_n05_013

#print axioms sheet_k17_n05_013

def z_k17_n05_014 : intRows 5 := ![![44858,44858,44858,44858,120568],![30852,44858,44858,44858,134574],![30852,31734,51420,51420,134574],![30852,41577,41577,51420,134574],![38002,38002,38002,51420,134574]]

def a_k17_n05_014 : digs 5 := ![126900000000000,126900000000000,126900000000000,126900000000000,126900000000000]

def plan_k17_n05_014 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 3 (.node 1 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k17_n05_014 : ∀ i, ∑ j, z_k17_n05_014 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_014 : normalized (scaleRows 300000 z_k17_n05_014) :=
  normalized_of_rows (by decide) rows_k17_n05_014

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_014 : a_k17_n05_014 = fun i => ExtD.bitHeight 17 98303 4 0 300000 (z_k17_n05_014 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_014 : wideNumer (10^18) plan_k17_n05_014 300000 z_k17_n05_014 a_k17_n05_014 = some 2669031449546666840276985285240176640000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_014 : Chopped (scaleRows 300000 z_k17_n05_014) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 4 0 300000 (z_k17_n05_014 i))) ((2669031449546666840276985285240176640000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_014]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_014

theorem price_k17_n05_014 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_014)).det = (1940461943268420000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_014) * (normVol 4 * ((2669031449546666840276985285240176640000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (25492183714:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_014 hdet (by decide +kernel)

theorem sheet_k17_n05_014 (hf : FiniteKK 17 4) {D_k17_n05_014 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_014)
    (hasc : D_k17_n05_014 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_014, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 4 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_014)).det = (1940461943268420000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_014) ∩ D_k17_n05_014) ≤ (25492183714:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_014 300000 z_k17_n05_014 (fun i => ExtD.bitHeight 17 98303 4 0 300000 (z_k17_n05_014 i)) = some 2669031449546666840276985285240176640000000000000000000000 := by
    rw [←height_k17_n05_014]
    exact evaluate_k17_n05_014
  have htracks : tracks 17 D_k17_n05_014 (scaleRows 300000 z_k17_n05_014) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 4 0 300000 (z_k17_n05_014 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 98303) (q := 4) (r := 0)
      (P := ExtD.parents5_0) (d := 300000) (Z := z_k17_n05_014) (D := D_k17_n05_014)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k17_n05_014 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 2669031449546666840276985285240176640000000000000000000000) (A := fun i => ExtD.bitHeight 17 98303 4 0 300000 (z_k17_n05_014 i)) (Z := z_k17_n05_014) (D := D_k17_n05_014) (t := plan_k17_n05_014)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_014 htracks
  exact hp.trans (price_k17_n05_014 hdet)

#print axioms rows_k17_n05_014

#print axioms normalized_k17_n05_014

#print axioms height_k17_n05_014

#print axioms evaluate_k17_n05_014

#print axioms chopped_k17_n05_014

#print axioms price_k17_n05_014

#print axioms sheet_k17_n05_014

def z_k17_n05_015 : intRows 5 := ![![44858,44858,44858,44858,120568],![31734,31734,51420,51420,133692],![30852,31734,51420,51420,134574],![31293,31293,51420,51420,134574],![38002,38002,38002,51420,134574]]

def a_k17_n05_015 : digs 5 := ![126900000000000,126900000000000,126900000000000,126900000000000,126900000000000]

def plan_k17_n05_015 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k17_n05_015 : ∀ i, ∑ j, z_k17_n05_015 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_015 : normalized (scaleRows 300000 z_k17_n05_015) :=
  normalized_of_rows (by decide) rows_k17_n05_015

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_015 : a_k17_n05_015 = fun i => ExtD.bitHeight 17 98303 4 0 300000 (z_k17_n05_015 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_015 : wideNumer (10^18) plan_k17_n05_015 300000 z_k17_n05_015 a_k17_n05_015 = some 2723022837598643144822598216514087680000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_015 : Chopped (scaleRows 300000 z_k17_n05_015) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 4 0 300000 (z_k17_n05_015 i))) ((2723022837598643144822598216514087680000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_015]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_015

theorem price_k17_n05_015 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_015)).det = (10274304739557600000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_015) * (normVol 4 * ((2723022837598643144822598216514087680000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (137705709:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_015 hdet (by decide +kernel)

theorem sheet_k17_n05_015 (hf : FiniteKK 17 4) {D_k17_n05_015 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_015)
    (hasc : D_k17_n05_015 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_015, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 4 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_015)).det = (10274304739557600000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_015) ∩ D_k17_n05_015) ≤ (137705709:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_015 300000 z_k17_n05_015 (fun i => ExtD.bitHeight 17 98303 4 0 300000 (z_k17_n05_015 i)) = some 2723022837598643144822598216514087680000000000000000000000 := by
    rw [←height_k17_n05_015]
    exact evaluate_k17_n05_015
  have htracks : tracks 17 D_k17_n05_015 (scaleRows 300000 z_k17_n05_015) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 4 0 300000 (z_k17_n05_015 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 98303) (q := 4) (r := 0)
      (P := ExtD.parents5_0) (d := 300000) (Z := z_k17_n05_015) (D := D_k17_n05_015)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k17_n05_015 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 2723022837598643144822598216514087680000000000000000000000) (A := fun i => ExtD.bitHeight 17 98303 4 0 300000 (z_k17_n05_015 i)) (Z := z_k17_n05_015) (D := D_k17_n05_015) (t := plan_k17_n05_015)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_015 htracks
  exact hp.trans (price_k17_n05_015 hdet)

#print axioms rows_k17_n05_015

#print axioms normalized_k17_n05_015

#print axioms height_k17_n05_015

#print axioms evaluate_k17_n05_015

#print axioms chopped_k17_n05_015

#print axioms price_k17_n05_015

#print axioms sheet_k17_n05_015

def z_k17_n05_016 : intRows 5 := ![![44858,44858,44858,44858,120568],![31734,31734,51420,51420,133692],![30852,31734,51420,51420,134574],![30852,41577,41577,51420,134574],![38002,38002,38002,51420,134574]]

def a_k17_n05_016 : digs 5 := ![126900000000000,126900000000000,126900000000000,126900000000000,126900000000000]

def plan_k17_n05_016 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k17_n05_016 : ∀ i, ∑ j, z_k17_n05_016 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_016 : normalized (scaleRows 300000 z_k17_n05_016) :=
  normalized_of_rows (by decide) rows_k17_n05_016

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_016 : a_k17_n05_016 = fun i => ExtD.bitHeight 17 98303 4 0 300000 (z_k17_n05_016 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_016 : wideNumer (10^18) plan_k17_n05_016 300000 z_k17_n05_016 a_k17_n05_016 = some 2693152781159187480889507500189853440000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_016 : Chopped (scaleRows 300000 z_k17_n05_016) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 4 0 300000 (z_k17_n05_016 i))) ((2693152781159187480889507500189853440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_016]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_016

theorem price_k17_n05_016 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_016)).det = (-122196732397740000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_016) * (normVol 4 * ((2693152781159187480889507500189853440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (1619827632:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_016 hdet (by decide +kernel)

theorem sheet_k17_n05_016 (hf : FiniteKK 17 4) {D_k17_n05_016 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_016)
    (hasc : D_k17_n05_016 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_016, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 4 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_016)).det = (-122196732397740000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_016) ∩ D_k17_n05_016) ≤ (1619827632:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_016 300000 z_k17_n05_016 (fun i => ExtD.bitHeight 17 98303 4 0 300000 (z_k17_n05_016 i)) = some 2693152781159187480889507500189853440000000000000000000000 := by
    rw [←height_k17_n05_016]
    exact evaluate_k17_n05_016
  have htracks : tracks 17 D_k17_n05_016 (scaleRows 300000 z_k17_n05_016) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 4 0 300000 (z_k17_n05_016 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 98303) (q := 4) (r := 0)
      (P := ExtD.parents5_0) (d := 300000) (Z := z_k17_n05_016) (D := D_k17_n05_016)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k17_n05_016 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 2693152781159187480889507500189853440000000000000000000000) (A := fun i => ExtD.bitHeight 17 98303 4 0 300000 (z_k17_n05_016 i)) (Z := z_k17_n05_016) (D := D_k17_n05_016) (t := plan_k17_n05_016)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_016 htracks
  exact hp.trans (price_k17_n05_016 hdet)

#print axioms rows_k17_n05_016

#print axioms normalized_k17_n05_016

#print axioms height_k17_n05_016

#print axioms evaluate_k17_n05_016

#print axioms chopped_k17_n05_016

#print axioms price_k17_n05_016

#print axioms sheet_k17_n05_016

def z_k17_n05_017 : intRows 5 := ![![44858,44858,44858,44858,120568],![31734,31734,51420,51420,133692],![41577,41577,41577,51420,123849],![30852,41577,41577,51420,134574],![38002,38002,38002,51420,134574]]

def a_k17_n05_017 : digs 5 := ![126900000000000,126900000000000,126900000000000,126900000000000,126900000000000]

def plan_k17_n05_017 : MidPlan 5 3 := (.node 0 1 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k17_n05_017 : ∀ i, ∑ j, z_k17_n05_017 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_017 : normalized (scaleRows 300000 z_k17_n05_017) :=
  normalized_of_rows (by decide) rows_k17_n05_017

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_017 : a_k17_n05_017 = fun i => ExtD.bitHeight 17 98303 4 0 300000 (z_k17_n05_017 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_017 : wideNumer (10^18) plan_k17_n05_017 300000 z_k17_n05_017 a_k17_n05_017 = some 2555061112914669423016996672120423680000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_017 : Chopped (scaleRows 300000 z_k17_n05_017) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 4 0 300000 (z_k17_n05_017 i))) ((2555061112914669423016996672120423680000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_017]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_017

theorem price_k17_n05_017 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_017)).det = (1485895640550750000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_017) * (normVol 4 * ((2555061112914669423016996672120423680000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (18686924009:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_017 hdet (by decide +kernel)

theorem sheet_k17_n05_017 (hf : FiniteKK 17 4) {D_k17_n05_017 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_017)
    (hasc : D_k17_n05_017 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_017, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 4 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_017)).det = (1485895640550750000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_017) ∩ D_k17_n05_017) ≤ (18686924009:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_017 300000 z_k17_n05_017 (fun i => ExtD.bitHeight 17 98303 4 0 300000 (z_k17_n05_017 i)) = some 2555061112914669423016996672120423680000000000000000000000 := by
    rw [←height_k17_n05_017]
    exact evaluate_k17_n05_017
  have htracks : tracks 17 D_k17_n05_017 (scaleRows 300000 z_k17_n05_017) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 98303 4 0 300000 (z_k17_n05_017 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 98303) (q := 4) (r := 0)
      (P := ExtD.parents5_0) (d := 300000) (Z := z_k17_n05_017) (D := D_k17_n05_017)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k17_n05_017 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 2555061112914669423016996672120423680000000000000000000000) (A := fun i => ExtD.bitHeight 17 98303 4 0 300000 (z_k17_n05_017 i)) (Z := z_k17_n05_017) (D := D_k17_n05_017) (t := plan_k17_n05_017)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_017 htracks
  exact hp.trans (price_k17_n05_017 hdet)

#print axioms rows_k17_n05_017

#print axioms normalized_k17_n05_017

#print axioms height_k17_n05_017

#print axioms evaluate_k17_n05_017

#print axioms chopped_k17_n05_017

#print axioms price_k17_n05_017

#print axioms sheet_k17_n05_017

def z_k17_n05_018 : intRows 5 := ![![61704,61704,134574,134574,207444],![67287,67287,134574,134574,196278],![61704,72870,134574,134574,196278],![69148,69148,130852,130852,200000],![63096,63096,124800,142956,206052]]

def a_k17_n05_018 : digs 5 := ![-156600000000000,-156600000000000,-156600000000000,-156600000000000,-156600000000000]

def plan_k17_n05_018 : MidPlan 5 3 := (.node 2 4 (.node 1 4 (.node 3 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 2 (.node 3 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k17_n05_018 : ∀ i, ∑ j, z_k17_n05_018 i j = 600000 := by
  decide +kernel

theorem normalized_k17_n05_018 : normalized (scaleRows 600000 z_k17_n05_018) :=
  normalized_of_rows (by decide) rows_k17_n05_018

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_018 : a_k17_n05_018 = fun i => ExtD.bitHeight 17 466943 2 0 600000 (z_k17_n05_018 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_018 : wideNumer (10^18) plan_k17_n05_018 600000 z_k17_n05_018 a_k17_n05_018 = some 3312131884311972319044990407655920640000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_018 : Chopped (scaleRows 600000 z_k17_n05_018) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 17 466943 2 0 600000 (z_k17_n05_018 i))) ((3312131884311972319044990407655920640000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k17_n05_018]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_018

theorem price_k17_n05_018 (hdet : (fullMatrix (scaleRows 600000 z_k17_n05_018)).det = (-2527627342120617600000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k17_n05_018) * (normVol 4 * ((3312131884311972319044990407655920640000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (321928122:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_018 hdet (by decide +kernel)

theorem sheet_k17_n05_018 (hf : FiniteKK 17 4) {D_k17_n05_018 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_018)
    (hasc : D_k17_n05_018 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_018, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_1 ∧ ExtD.rankAt (zeta 17) (finish x) 2 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 600000 z_k17_n05_018)).det = (-2527627342120617600000:ℤ) / (600000^5:ℤ)) :
    sheet 17 (shell (scaleRows 600000 z_k17_n05_018) ∩ D_k17_n05_018) ≤ (321928122:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_018 600000 z_k17_n05_018 (fun i => ExtD.bitHeight 17 466943 2 0 600000 (z_k17_n05_018 i)) = some 3312131884311972319044990407655920640000000000000000000000 := by
    rw [←height_k17_n05_018]
    exact evaluate_k17_n05_018
  have htracks : tracks 17 D_k17_n05_018 (scaleRows 600000 z_k17_n05_018) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 17 466943 2 0 600000 (z_k17_n05_018 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 466943) (q := 2) (r := 0)
      (P := ExtD.parents5_1) (d := 600000) (Z := z_k17_n05_018) (D := D_k17_n05_018)
      (by decide) (by decide) (by decide) ExtD.parents5_1_link
      (by decide) normalized_k17_n05_018 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 3312131884311972319044990407655920640000000000000000000000) (A := fun i => ExtD.bitHeight 17 466943 2 0 600000 (z_k17_n05_018 i)) (Z := z_k17_n05_018) (D := D_k17_n05_018) (t := plan_k17_n05_018)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_018 htracks
  exact hp.trans (price_k17_n05_018 hdet)

#print axioms rows_k17_n05_018

#print axioms normalized_k17_n05_018

#print axioms height_k17_n05_018

#print axioms evaluate_k17_n05_018

#print axioms chopped_k17_n05_018

#print axioms price_k17_n05_018

#print axioms sheet_k17_n05_018

def z_k17_n05_019 : intRows 5 := ![![20568,20568,44858,44858,69148],![22429,22429,44858,44858,65426],![20568,24290,44858,44858,65426],![20568,21032,41600,48116,68684],![21032,21032,41600,47652,68684]]

def a_k17_n05_019 : digs 5 := ![-52200000000000,-52200000000000,-52200000000000,-52200000000000,-52200000000000]

def plan_k17_n05_019 : MidPlan 5 3 := (.node 2 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 2 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k17_n05_019 : ∀ i, ∑ j, z_k17_n05_019 i j = 200000 := by
  decide +kernel

theorem normalized_k17_n05_019 : normalized (scaleRows 200000 z_k17_n05_019) :=
  normalized_of_rows (by decide) rows_k17_n05_019

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_019 : a_k17_n05_019 = fun i => ExtD.bitHeight 17 466943 2 0 200000 (z_k17_n05_019 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_019 : wideNumer (10^18) plan_k17_n05_019 200000 z_k17_n05_019 a_k17_n05_019 = some 377304370992619729430849926081551360000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_019 : Chopped (scaleRows 200000 z_k17_n05_019) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 17 466943 2 0 200000 (z_k17_n05_019 i))) ((377304370992619729430849926081551360000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k17_n05_019]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_019

theorem price_k17_n05_019 (hdet : (fullMatrix (scaleRows 200000 z_k17_n05_019)).det = (2094217566220800000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k17_n05_019) * (normVol 4 * ((377304370992619729430849926081551360000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (66450870:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_019 hdet (by decide +kernel)

theorem sheet_k17_n05_019 (hf : FiniteKK 17 4) {D_k17_n05_019 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_019)
    (hasc : D_k17_n05_019 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_019, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_1 ∧ ExtD.rankAt (zeta 17) (finish x) 2 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 200000 z_k17_n05_019)).det = (2094217566220800000:ℤ) / (200000^5:ℤ)) :
    sheet 17 (shell (scaleRows 200000 z_k17_n05_019) ∩ D_k17_n05_019) ≤ (66450870:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_019 200000 z_k17_n05_019 (fun i => ExtD.bitHeight 17 466943 2 0 200000 (z_k17_n05_019 i)) = some 377304370992619729430849926081551360000000000000000000000 := by
    rw [←height_k17_n05_019]
    exact evaluate_k17_n05_019
  have htracks : tracks 17 D_k17_n05_019 (scaleRows 200000 z_k17_n05_019) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 17 466943 2 0 200000 (z_k17_n05_019 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 466943) (q := 2) (r := 0)
      (P := ExtD.parents5_1) (d := 200000) (Z := z_k17_n05_019) (D := D_k17_n05_019)
      (by decide) (by decide) (by decide) ExtD.parents5_1_link
      (by decide) normalized_k17_n05_019 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 377304370992619729430849926081551360000000000000000000000) (A := fun i => ExtD.bitHeight 17 466943 2 0 200000 (z_k17_n05_019 i)) (Z := z_k17_n05_019) (D := D_k17_n05_019) (t := plan_k17_n05_019)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_019 htracks
  exact hp.trans (price_k17_n05_019 hdet)

#print axioms rows_k17_n05_019

#print axioms normalized_k17_n05_019

#print axioms height_k17_n05_019

#print axioms evaluate_k17_n05_019

#print axioms chopped_k17_n05_019

#print axioms price_k17_n05_019

#print axioms sheet_k17_n05_019

def z_k17_n05_020 : intRows 5 := ![![20568,20568,44858,44858,69148],![22429,22429,44858,44858,65426],![20800,20800,41600,48116,68684],![20568,21032,41600,48116,68684],![21032,21032,41600,47652,68684]]

def a_k17_n05_020 : digs 5 := ![-52200000000000,-52200000000000,-52200000000000,-52200000000000,-52200000000000]

def plan_k17_n05_020 : MidPlan 5 3 := (.node 1 3 (.node 0 3 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k17_n05_020 : ∀ i, ∑ j, z_k17_n05_020 i j = 200000 := by
  decide +kernel

theorem normalized_k17_n05_020 : normalized (scaleRows 200000 z_k17_n05_020) :=
  normalized_of_rows (by decide) rows_k17_n05_020

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_020 : a_k17_n05_020 = fun i => ExtD.bitHeight 17 466943 2 0 200000 (z_k17_n05_020 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_020 : wideNumer (10^18) plan_k17_n05_020 200000 z_k17_n05_020 a_k17_n05_020 = some 385172423541205054845608702125670400000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_020 : Chopped (scaleRows 200000 z_k17_n05_020) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 17 466943 2 0 200000 (z_k17_n05_020 i))) ((385172423541205054845608702125670400000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k17_n05_020]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_020

theorem price_k17_n05_020 (hdet : (fullMatrix (scaleRows 200000 z_k17_n05_020)).det = (-261073871769600000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k17_n05_020) * (normVol 4 * ((385172423541205054845608702125670400000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (8456792:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_020 hdet (by decide +kernel)

theorem sheet_k17_n05_020 (hf : FiniteKK 17 4) {D_k17_n05_020 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_020)
    (hasc : D_k17_n05_020 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_020, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_1 ∧ ExtD.rankAt (zeta 17) (finish x) 2 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 200000 z_k17_n05_020)).det = (-261073871769600000:ℤ) / (200000^5:ℤ)) :
    sheet 17 (shell (scaleRows 200000 z_k17_n05_020) ∩ D_k17_n05_020) ≤ (8456792:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_020 200000 z_k17_n05_020 (fun i => ExtD.bitHeight 17 466943 2 0 200000 (z_k17_n05_020 i)) = some 385172423541205054845608702125670400000000000000000000000 := by
    rw [←height_k17_n05_020]
    exact evaluate_k17_n05_020
  have htracks : tracks 17 D_k17_n05_020 (scaleRows 200000 z_k17_n05_020) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 17 466943 2 0 200000 (z_k17_n05_020 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 466943) (q := 2) (r := 0)
      (P := ExtD.parents5_1) (d := 200000) (Z := z_k17_n05_020) (D := D_k17_n05_020)
      (by decide) (by decide) (by decide) ExtD.parents5_1_link
      (by decide) normalized_k17_n05_020 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 385172423541205054845608702125670400000000000000000000000) (A := fun i => ExtD.bitHeight 17 466943 2 0 200000 (z_k17_n05_020 i)) (Z := z_k17_n05_020) (D := D_k17_n05_020) (t := plan_k17_n05_020)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_020 htracks
  exact hp.trans (price_k17_n05_020 hdet)

#print axioms rows_k17_n05_020

#print axioms normalized_k17_n05_020

#print axioms height_k17_n05_020

#print axioms evaluate_k17_n05_020

#print axioms chopped_k17_n05_020

#print axioms price_k17_n05_020

#print axioms sheet_k17_n05_020

def z_k17_n05_021 : intRows 5 := ![![10284,10284,22429,22429,34574],![10284,10284,20800,24058,34574],![10400,10400,20800,24058,34342],![10284,10516,20800,24058,34342],![10516,10516,20800,23826,34342]]

def a_k17_n05_021 : digs 5 := ![-26100000000000,-26100000000000,-26100000000000,-26100000000000,-26100000000000]

def plan_k17_n05_021 : MidPlan 5 3 := (.node 0 3 (.node 0 1 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k17_n05_021 : ∀ i, ∑ j, z_k17_n05_021 i j = 100000 := by
  decide +kernel

theorem normalized_k17_n05_021 : normalized (scaleRows 100000 z_k17_n05_021) :=
  normalized_of_rows (by decide) rows_k17_n05_021

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_021 : a_k17_n05_021 = fun i => ExtD.bitHeight 17 466943 2 0 100000 (z_k17_n05_021 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_021 : wideNumer (10^18) plan_k17_n05_021 100000 z_k17_n05_021 a_k17_n05_021 = some 98733224667342092754931283912048640000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_021 : Chopped (scaleRows 100000 z_k17_n05_021) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 466943 2 0 100000 (z_k17_n05_021 i))) ((98733224667342092754931283912048640000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k17_n05_021]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_021

theorem price_k17_n05_021 (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_021)).det = (1017079833600000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k17_n05_021) * (normVol 4 * ((98733224667342092754931283912048640000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (1080975:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_021 hdet (by decide +kernel)

theorem sheet_k17_n05_021 (hf : FiniteKK 17 4) {D_k17_n05_021 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_021)
    (hasc : D_k17_n05_021 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_021, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_1 ∧ ExtD.rankAt (zeta 17) (finish x) 2 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_021)).det = (1017079833600000:ℤ) / (100000^5:ℤ)) :
    sheet 17 (shell (scaleRows 100000 z_k17_n05_021) ∩ D_k17_n05_021) ≤ (1080975:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_021 100000 z_k17_n05_021 (fun i => ExtD.bitHeight 17 466943 2 0 100000 (z_k17_n05_021 i)) = some 98733224667342092754931283912048640000000000000000000000 := by
    rw [←height_k17_n05_021]
    exact evaluate_k17_n05_021
  have htracks : tracks 17 D_k17_n05_021 (scaleRows 100000 z_k17_n05_021) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 466943 2 0 100000 (z_k17_n05_021 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 466943) (q := 2) (r := 0)
      (P := ExtD.parents5_1) (d := 100000) (Z := z_k17_n05_021) (D := D_k17_n05_021)
      (by decide) (by decide) (by decide) ExtD.parents5_1_link
      (by decide) normalized_k17_n05_021 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 98733224667342092754931283912048640000000000000000000000) (A := fun i => ExtD.bitHeight 17 466943 2 0 100000 (z_k17_n05_021 i)) (Z := z_k17_n05_021) (D := D_k17_n05_021) (t := plan_k17_n05_021)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_021 htracks
  exact hp.trans (price_k17_n05_021 hdet)

#print axioms rows_k17_n05_021

#print axioms normalized_k17_n05_021

#print axioms height_k17_n05_021

#print axioms evaluate_k17_n05_021

#print axioms chopped_k17_n05_021

#print axioms price_k17_n05_021

#print axioms sheet_k17_n05_021

def z_k17_n05_022 : intRows 5 := ![![5142,5142,10284,12145,17287],![5142,5142,10400,12029,17287],![5200,5200,10400,12029,17171],![5142,5258,10400,12029,17171],![5258,5258,10400,11913,17171]]

def a_k17_n05_022 : digs 5 := ![-13050000000000,-13050000000000,-13050000000000,-13050000000000,-13050000000000]

def plan_k17_n05_022 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k17_n05_022 : ∀ i, ∑ j, z_k17_n05_022 i j = 50000 := by
  decide +kernel

theorem normalized_k17_n05_022 : normalized (scaleRows 50000 z_k17_n05_022) :=
  normalized_of_rows (by decide) rows_k17_n05_022

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_022 : a_k17_n05_022 = fun i => ExtD.bitHeight 17 466943 2 0 50000 (z_k17_n05_022 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_022 : wideNumer (10^18) plan_k17_n05_022 50000 z_k17_n05_022 a_k17_n05_022 = some 24728910187961044499842902113827200000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_022 : Chopped (scaleRows 50000 z_k17_n05_022) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 17 466943 2 0 50000 (z_k17_n05_022 i))) ((24728910187961044499842902113827200000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k17_n05_022]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_022

theorem price_k17_n05_022 (hdet : (fullMatrix (scaleRows 50000 z_k17_n05_022)).det = (-4526598400000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k17_n05_022) * (normVol 4 * ((24728910187961044499842902113827200000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (154236:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_022 hdet (by decide +kernel)

theorem sheet_k17_n05_022 (hf : FiniteKK 17 4) {D_k17_n05_022 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_022)
    (hasc : D_k17_n05_022 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_022, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_1 ∧ ExtD.rankAt (zeta 17) (finish x) 2 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k17_n05_022)).det = (-4526598400000:ℤ) / (50000^5:ℤ)) :
    sheet 17 (shell (scaleRows 50000 z_k17_n05_022) ∩ D_k17_n05_022) ≤ (154236:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_022 50000 z_k17_n05_022 (fun i => ExtD.bitHeight 17 466943 2 0 50000 (z_k17_n05_022 i)) = some 24728910187961044499842902113827200000000000000000000000 := by
    rw [←height_k17_n05_022]
    exact evaluate_k17_n05_022
  have htracks : tracks 17 D_k17_n05_022 (scaleRows 50000 z_k17_n05_022) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 17 466943 2 0 50000 (z_k17_n05_022 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 466943) (q := 2) (r := 0)
      (P := ExtD.parents5_1) (d := 50000) (Z := z_k17_n05_022) (D := D_k17_n05_022)
      (by decide) (by decide) (by decide) ExtD.parents5_1_link
      (by decide) normalized_k17_n05_022 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 24728910187961044499842902113827200000000000000000000000) (A := fun i => ExtD.bitHeight 17 466943 2 0 50000 (z_k17_n05_022 i)) (Z := z_k17_n05_022) (D := D_k17_n05_022) (t := plan_k17_n05_022)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_022 htracks
  exact hp.trans (price_k17_n05_022 hdet)

#print axioms rows_k17_n05_022

#print axioms normalized_k17_n05_022

#print axioms height_k17_n05_022

#print axioms evaluate_k17_n05_022

#print axioms chopped_k17_n05_022

#print axioms price_k17_n05_022

#print axioms sheet_k17_n05_022

def z_k17_n05_023 : intRows 5 := ![![10284,17287,17287,27571,27571],![10284,17140,17140,27718,27718],![10578,17140,17140,27571,27571],![10431,17140,17287,27571,27571],![10578,17140,17140,27424,27718]]

def a_k17_n05_023 : digs 5 := ![388200000000000,388200000000000,388200000000000,388200000000000,388200000000000]

def plan_k17_n05_023 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 3 4 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k17_n05_023 : ∀ i, ∑ j, z_k17_n05_023 i j = 100000 := by
  decide +kernel

theorem normalized_k17_n05_023 : normalized (scaleRows 100000 z_k17_n05_023) :=
  normalized_of_rows (by decide) rows_k17_n05_023

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_023 : a_k17_n05_023 = fun i => ExtD.bitHeight 17 1513471 1 0 100000 (z_k17_n05_023 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_023 : wideNumer (10^18) plan_k17_n05_023 100000 z_k17_n05_023 a_k17_n05_023 = some 2510462422398235275886747498646676480000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_023 : Chopped (scaleRows 100000 z_k17_n05_023) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 1513471 1 0 100000 (z_k17_n05_023 i))) ((2510462422398235275886747498646676480000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k17_n05_023]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_023

theorem price_k17_n05_023 (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_023)).det = (-93389776200000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k17_n05_023) * (normVol 4 * ((2510462422398235275886747498646676480000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (2523772:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_023 hdet (by decide +kernel)

theorem sheet_k17_n05_023 (hf : FiniteKK 17 4) {D_k17_n05_023 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_023)
    (hasc : D_k17_n05_023 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_023, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_023)).det = (-93389776200000:ℤ) / (100000^5:ℤ)) :
    sheet 17 (shell (scaleRows 100000 z_k17_n05_023) ∩ D_k17_n05_023) ≤ (2523772:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_023 100000 z_k17_n05_023 (fun i => ExtD.bitHeight 17 1513471 1 0 100000 (z_k17_n05_023 i)) = some 2510462422398235275886747498646676480000000000000000000000 := by
    rw [←height_k17_n05_023]
    exact evaluate_k17_n05_023
  have htracks : tracks 17 D_k17_n05_023 (scaleRows 100000 z_k17_n05_023) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 1513471 1 0 100000 (z_k17_n05_023 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 1513471) (q := 1) (r := 0)
      (P := ExtD.parents5_2) (d := 100000) (Z := z_k17_n05_023) (D := D_k17_n05_023)
      (by decide) (by decide) (by decide) ExtD.parents5_2_link
      (by decide) normalized_k17_n05_023 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 2510462422398235275886747498646676480000000000000000000000) (A := fun i => ExtD.bitHeight 17 1513471 1 0 100000 (z_k17_n05_023 i)) (Z := z_k17_n05_023) (D := D_k17_n05_023) (t := plan_k17_n05_023)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_023 htracks
  exact hp.trans (price_k17_n05_023 hdet)

#print axioms rows_k17_n05_023

#print axioms normalized_k17_n05_023

#print axioms height_k17_n05_023

#print axioms evaluate_k17_n05_023

#print axioms chopped_k17_n05_023

#print axioms price_k17_n05_023

#print axioms sheet_k17_n05_023

def z_k17_n05_024 : intRows 5 := ![![27571,27571,34574,55142,55142],![20568,34280,34280,55436,55436],![21156,34280,34280,55142,55142],![20862,34280,34574,55142,55142],![21156,34280,34280,54848,55436]]

def a_k17_n05_024 : digs 5 := ![-104400000000000,-104400000000000,-104400000000000,-104400000000000,-104400000000000]

def plan_k17_n05_024 : MidPlan 5 3 := (.node 0 1 (.node 0 1 (.node 0 1 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 3 (.node 0 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k17_n05_024 : ∀ i, ∑ j, z_k17_n05_024 i j = 200000 := by
  decide +kernel

theorem normalized_k17_n05_024 : normalized (scaleRows 200000 z_k17_n05_024) :=
  normalized_of_rows (by decide) rows_k17_n05_024

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_024 : a_k17_n05_024 = fun i => ExtD.bitHeight 17 1513471 2 0 200000 (z_k17_n05_024 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_024 : wideNumer (10^18) plan_k17_n05_024 200000 z_k17_n05_024 a_k17_n05_024 = some 178009928629569552847449885216952320000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_024 : Chopped (scaleRows 200000 z_k17_n05_024) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 17 1513471 2 0 200000 (z_k17_n05_024 i))) ((178009928629569552847449885216952320000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k17_n05_024]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_024

theorem price_k17_n05_024 (hdet : (fullMatrix (scaleRows 200000 z_k17_n05_024)).det = (68196136982400000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k17_n05_024) * (normVol 4 * ((178009928629569552847449885216952320000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (1020919:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_024 hdet (by decide +kernel)

theorem sheet_k17_n05_024 (hf : FiniteKK 17 4) {D_k17_n05_024 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_024)
    (hasc : D_k17_n05_024 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_024, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 17) (finish x) 2 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 200000 z_k17_n05_024)).det = (68196136982400000:ℤ) / (200000^5:ℤ)) :
    sheet 17 (shell (scaleRows 200000 z_k17_n05_024) ∩ D_k17_n05_024) ≤ (1020919:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_024 200000 z_k17_n05_024 (fun i => ExtD.bitHeight 17 1513471 2 0 200000 (z_k17_n05_024 i)) = some 178009928629569552847449885216952320000000000000000000000 := by
    rw [←height_k17_n05_024]
    exact evaluate_k17_n05_024
  have htracks : tracks 17 D_k17_n05_024 (scaleRows 200000 z_k17_n05_024) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 17 1513471 2 0 200000 (z_k17_n05_024 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 1513471) (q := 2) (r := 0)
      (P := ExtD.parents5_2) (d := 200000) (Z := z_k17_n05_024) (D := D_k17_n05_024)
      (by decide) (by decide) (by decide) ExtD.parents5_2_link
      (by decide) normalized_k17_n05_024 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 178009928629569552847449885216952320000000000000000000000) (A := fun i => ExtD.bitHeight 17 1513471 2 0 200000 (z_k17_n05_024 i)) (Z := z_k17_n05_024) (D := D_k17_n05_024) (t := plan_k17_n05_024)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_024 htracks
  exact hp.trans (price_k17_n05_024 hdet)

#print axioms rows_k17_n05_024

#print axioms normalized_k17_n05_024

#print axioms height_k17_n05_024

#print axioms evaluate_k17_n05_024

#print axioms chopped_k17_n05_024

#print axioms price_k17_n05_024

#print axioms sheet_k17_n05_024

def z_k17_n05_025 : intRows 5 := ![![27571,27571,34574,55142,55142],![20568,34280,34280,55436,55436],![21156,34280,34280,55142,55142],![21156,34280,34280,54848,55436],![27718,27718,34280,54848,55436]]

def a_k17_n05_025 : digs 5 := ![-104400000000000,-104400000000000,-104400000000000,-104400000000000,-104400000000000]

def plan_k17_n05_025 : MidPlan 5 3 := (.node 1 4 (.node 0 3 (.node 2 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k17_n05_025 : ∀ i, ∑ j, z_k17_n05_025 i j = 200000 := by
  decide +kernel

theorem normalized_k17_n05_025 : normalized (scaleRows 200000 z_k17_n05_025) :=
  normalized_of_rows (by decide) rows_k17_n05_025

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_025 : a_k17_n05_025 = fun i => ExtD.bitHeight 17 1513471 2 0 200000 (z_k17_n05_025 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_025 : wideNumer (10^18) plan_k17_n05_025 200000 z_k17_n05_025 a_k17_n05_025 = some 175326265821124834407345853636300800000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_025 : Chopped (scaleRows 200000 z_k17_n05_025) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 17 1513471 2 0 200000 (z_k17_n05_025 i))) ((175326265821124834407345853636300800000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k17_n05_025]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_025

theorem price_k17_n05_025 (hdet : (fullMatrix (scaleRows 200000 z_k17_n05_025)).det = (66701900563200000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k17_n05_025) * (normVol 4 * ((175326265821124834407345853636300800000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (983496:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_025 hdet (by decide +kernel)

theorem sheet_k17_n05_025 (hf : FiniteKK 17 4) {D_k17_n05_025 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_025)
    (hasc : D_k17_n05_025 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_025, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 17) (finish x) 2 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 200000 z_k17_n05_025)).det = (66701900563200000:ℤ) / (200000^5:ℤ)) :
    sheet 17 (shell (scaleRows 200000 z_k17_n05_025) ∩ D_k17_n05_025) ≤ (983496:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_025 200000 z_k17_n05_025 (fun i => ExtD.bitHeight 17 1513471 2 0 200000 (z_k17_n05_025 i)) = some 175326265821124834407345853636300800000000000000000000000 := by
    rw [←height_k17_n05_025]
    exact evaluate_k17_n05_025
  have htracks : tracks 17 D_k17_n05_025 (scaleRows 200000 z_k17_n05_025) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 17 1513471 2 0 200000 (z_k17_n05_025 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 1513471) (q := 2) (r := 0)
      (P := ExtD.parents5_2) (d := 200000) (Z := z_k17_n05_025) (D := D_k17_n05_025)
      (by decide) (by decide) (by decide) ExtD.parents5_2_link
      (by decide) normalized_k17_n05_025 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 175326265821124834407345853636300800000000000000000000000) (A := fun i => ExtD.bitHeight 17 1513471 2 0 200000 (z_k17_n05_025 i)) (Z := z_k17_n05_025) (D := D_k17_n05_025) (t := plan_k17_n05_025)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_025 htracks
  exact hp.trans (price_k17_n05_025 hdet)

#print axioms rows_k17_n05_025

#print axioms normalized_k17_n05_025

#print axioms height_k17_n05_025

#print axioms evaluate_k17_n05_025

#print axioms chopped_k17_n05_025

#print axioms price_k17_n05_025

#print axioms sheet_k17_n05_025

def z_k17_n05_026 : intRows 5 := ![![27571,27571,34574,55142,55142],![20568,34280,34280,55436,55436],![21156,34280,34280,55142,55142],![27718,27718,34280,55142,55142],![27718,27718,34280,54848,55436]]

def a_k17_n05_026 : digs 5 := ![-104400000000000,-104400000000000,-104400000000000,-104400000000000,-104400000000000]

def plan_k17_n05_026 : MidPlan 5 3 := (.node 1 4 (.node 2 4 (.node 0 1 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k17_n05_026 : ∀ i, ∑ j, z_k17_n05_026 i j = 200000 := by
  decide +kernel

theorem normalized_k17_n05_026 : normalized (scaleRows 200000 z_k17_n05_026) :=
  normalized_of_rows (by decide) rows_k17_n05_026

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_026 : a_k17_n05_026 = fun i => ExtD.bitHeight 17 1513471 2 0 200000 (z_k17_n05_026 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_026 : wideNumer (10^18) plan_k17_n05_026 200000 z_k17_n05_026 a_k17_n05_026 = some 173287154734854149820770035479613440000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_026 : Chopped (scaleRows 200000 z_k17_n05_026) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 17 1513471 2 0 200000 (z_k17_n05_026 i))) ((173287154734854149820770035479613440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k17_n05_026]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_026

theorem price_k17_n05_026 (hdet : (fullMatrix (scaleRows 200000 z_k17_n05_026)).det = (-66701900563200000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k17_n05_026) * (normVol 4 * ((173287154734854149820770035479613440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (972057:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_026 hdet (by decide +kernel)

theorem sheet_k17_n05_026 (hf : FiniteKK 17 4) {D_k17_n05_026 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_026)
    (hasc : D_k17_n05_026 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_026, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 17) (finish x) 2 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 200000 z_k17_n05_026)).det = (-66701900563200000:ℤ) / (200000^5:ℤ)) :
    sheet 17 (shell (scaleRows 200000 z_k17_n05_026) ∩ D_k17_n05_026) ≤ (972057:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_026 200000 z_k17_n05_026 (fun i => ExtD.bitHeight 17 1513471 2 0 200000 (z_k17_n05_026 i)) = some 173287154734854149820770035479613440000000000000000000000 := by
    rw [←height_k17_n05_026]
    exact evaluate_k17_n05_026
  have htracks : tracks 17 D_k17_n05_026 (scaleRows 200000 z_k17_n05_026) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 17 1513471 2 0 200000 (z_k17_n05_026 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 1513471) (q := 2) (r := 0)
      (P := ExtD.parents5_2) (d := 200000) (Z := z_k17_n05_026) (D := D_k17_n05_026)
      (by decide) (by decide) (by decide) ExtD.parents5_2_link
      (by decide) normalized_k17_n05_026 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 173287154734854149820770035479613440000000000000000000000) (A := fun i => ExtD.bitHeight 17 1513471 2 0 200000 (z_k17_n05_026 i)) (Z := z_k17_n05_026) (D := D_k17_n05_026) (t := plan_k17_n05_026)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_026 htracks
  exact hp.trans (price_k17_n05_026 hdet)

#print axioms rows_k17_n05_026

#print axioms normalized_k17_n05_026

#print axioms height_k17_n05_026

#print axioms evaluate_k17_n05_026

#print axioms chopped_k17_n05_026

#print axioms price_k17_n05_026

#print axioms sheet_k17_n05_026

def z_k17_n05_027 : intRows 5 := ![![27571,27571,34574,55142,55142],![20568,34280,34280,55436,55436],![27424,27424,34280,55436,55436],![27718,27718,34280,55142,55142],![27718,27718,34280,54848,55436]]

def a_k17_n05_027 : digs 5 := ![-104400000000000,-104400000000000,-104400000000000,-104400000000000,-104400000000000]

def plan_k17_n05_027 : MidPlan 5 3 := (.node 1 4 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 3 (.node 0 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k17_n05_027 : ∀ i, ∑ j, z_k17_n05_027 i j = 200000 := by
  decide +kernel

theorem normalized_k17_n05_027 : normalized (scaleRows 200000 z_k17_n05_027) :=
  normalized_of_rows (by decide) rows_k17_n05_027

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_027 : a_k17_n05_027 = fun i => ExtD.bitHeight 17 1513471 2 0 200000 (z_k17_n05_027 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_027 : wideNumer (10^18) plan_k17_n05_027 200000 z_k17_n05_027 a_k17_n05_027 = some 177807655156677843110213242831564800000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_027 : Chopped (scaleRows 200000 z_k17_n05_027) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 17 1513471 2 0 200000 (z_k17_n05_027 i))) ((177807655156677843110213242831564800000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k17_n05_027]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_027

theorem price_k17_n05_027 (hdet : (fullMatrix (scaleRows 200000 z_k17_n05_027)).det = (69690373401600000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k17_n05_027) * (normVol 4 * ((177807655156677843110213242831564800000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (1042103:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_027 hdet (by decide +kernel)

theorem sheet_k17_n05_027 (hf : FiniteKK 17 4) {D_k17_n05_027 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_027)
    (hasc : D_k17_n05_027 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_027, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 17) (finish x) 2 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 200000 z_k17_n05_027)).det = (69690373401600000:ℤ) / (200000^5:ℤ)) :
    sheet 17 (shell (scaleRows 200000 z_k17_n05_027) ∩ D_k17_n05_027) ≤ (1042103:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_027 200000 z_k17_n05_027 (fun i => ExtD.bitHeight 17 1513471 2 0 200000 (z_k17_n05_027 i)) = some 177807655156677843110213242831564800000000000000000000000 := by
    rw [←height_k17_n05_027]
    exact evaluate_k17_n05_027
  have htracks : tracks 17 D_k17_n05_027 (scaleRows 200000 z_k17_n05_027) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 17 1513471 2 0 200000 (z_k17_n05_027 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 1513471) (q := 2) (r := 0)
      (P := ExtD.parents5_2) (d := 200000) (Z := z_k17_n05_027) (D := D_k17_n05_027)
      (by decide) (by decide) (by decide) ExtD.parents5_2_link
      (by decide) normalized_k17_n05_027 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 177807655156677843110213242831564800000000000000000000000) (A := fun i => ExtD.bitHeight 17 1513471 2 0 200000 (z_k17_n05_027 i)) (Z := z_k17_n05_027) (D := D_k17_n05_027) (t := plan_k17_n05_027)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_027 htracks
  exact hp.trans (price_k17_n05_027 hdet)

#print axioms rows_k17_n05_027

#print axioms normalized_k17_n05_027

#print axioms height_k17_n05_027

#print axioms evaluate_k17_n05_027

#print axioms chopped_k17_n05_027

#print axioms price_k17_n05_027

#print axioms sheet_k17_n05_027

def z_k17_n05_028 : intRows 5 := ![![30852,30852,30852,103722,103722],![44858,44858,44858,82713,82713],![44858,44858,44858,75710,89716],![31734,51420,51420,82272,83154],![41577,41577,51420,82272,83154]]

def a_k17_n05_028 : digs 5 := ![-156600000000000,-156600000000000,-156600000000000,-156600000000000,-156600000000000]

def plan_k17_n05_028 : MidPlan 5 3 := (.node 0 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k17_n05_028 : ∀ i, ∑ j, z_k17_n05_028 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_028 : normalized (scaleRows 300000 z_k17_n05_028) :=
  normalized_of_rows (by decide) rows_k17_n05_028

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_028 : a_k17_n05_028 = fun i => ExtD.bitHeight 17 1513471 3 0 300000 (z_k17_n05_028 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_028 : wideNumer (10^18) plan_k17_n05_028 300000 z_k17_n05_028 a_k17_n05_028 = some 2961970607122153746231476518247439360000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_028 : Chopped (scaleRows 300000 z_k17_n05_028) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 1513471 3 0 300000 (z_k17_n05_028 i))) ((2961970607122153746231476518247439360000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_028]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_028

theorem price_k17_n05_028 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_028)).det = (-5701701393863809200000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_028) * (normVol 4 * ((2961970607122153746231476518247439360000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (83125339537:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_028 hdet (by decide +kernel)

theorem sheet_k17_n05_028 (hf : FiniteKK 17 4) {D_k17_n05_028 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_028)
    (hasc : D_k17_n05_028 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_028, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_028)).det = (-5701701393863809200000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_028) ∩ D_k17_n05_028) ≤ (83125339537:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_028 300000 z_k17_n05_028 (fun i => ExtD.bitHeight 17 1513471 3 0 300000 (z_k17_n05_028 i)) = some 2961970607122153746231476518247439360000000000000000000000 := by
    rw [←height_k17_n05_028]
    exact evaluate_k17_n05_028
  have htracks : tracks 17 D_k17_n05_028 (scaleRows 300000 z_k17_n05_028) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 1513471 3 0 300000 (z_k17_n05_028 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 1513471) (q := 3) (r := 0)
      (P := ExtD.parents5_2) (d := 300000) (Z := z_k17_n05_028) (D := D_k17_n05_028)
      (by decide) (by decide) (by decide) ExtD.parents5_2_link
      (by decide) normalized_k17_n05_028 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 2961970607122153746231476518247439360000000000000000000000) (A := fun i => ExtD.bitHeight 17 1513471 3 0 300000 (z_k17_n05_028 i)) (Z := z_k17_n05_028) (D := D_k17_n05_028) (t := plan_k17_n05_028)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_028 htracks
  exact hp.trans (price_k17_n05_028 hdet)

#print axioms rows_k17_n05_028

#print axioms normalized_k17_n05_028

#print axioms height_k17_n05_028

#print axioms evaluate_k17_n05_028

#print axioms chopped_k17_n05_028

#print axioms price_k17_n05_028

#print axioms sheet_k17_n05_028

def z_k17_n05_029 : intRows 5 := ![![30852,30852,30852,103722,103722],![44858,44858,44858,82713,82713],![31734,51420,51420,82713,82713],![31734,51420,51420,82272,83154],![41577,41577,51420,82272,83154]]

def a_k17_n05_029 : digs 5 := ![-156600000000000,-156600000000000,-156600000000000,-156600000000000,-156600000000000]

def plan_k17_n05_029 : MidPlan 5 3 := (.node 0 3 (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 0 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k17_n05_029 : ∀ i, ∑ j, z_k17_n05_029 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_029 : normalized (scaleRows 300000 z_k17_n05_029) :=
  normalized_of_rows (by decide) rows_k17_n05_029

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_029 : a_k17_n05_029 = fun i => ExtD.bitHeight 17 1513471 3 0 300000 (z_k17_n05_029 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_029 : wideNumer (10^18) plan_k17_n05_029 300000 z_k17_n05_029 a_k17_n05_029 = some 2999121893422079893634940611591255040000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_029 : Chopped (scaleRows 300000 z_k17_n05_029) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 1513471 3 0 300000 (z_k17_n05_029 i))) ((2999121893422079893634940611591255040000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_029]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_029

theorem price_k17_n05_029 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_029)).det = (359053307824352400000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_029) * (normVol 4 * ((2999121893422079893634940611591255040000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (5300309964:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_029 hdet (by decide +kernel)

theorem sheet_k17_n05_029 (hf : FiniteKK 17 4) {D_k17_n05_029 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_029)
    (hasc : D_k17_n05_029 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_029, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_029)).det = (359053307824352400000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_029) ∩ D_k17_n05_029) ≤ (5300309964:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_029 300000 z_k17_n05_029 (fun i => ExtD.bitHeight 17 1513471 3 0 300000 (z_k17_n05_029 i)) = some 2999121893422079893634940611591255040000000000000000000000 := by
    rw [←height_k17_n05_029]
    exact evaluate_k17_n05_029
  have htracks : tracks 17 D_k17_n05_029 (scaleRows 300000 z_k17_n05_029) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 1513471 3 0 300000 (z_k17_n05_029 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 1513471) (q := 3) (r := 0)
      (P := ExtD.parents5_2) (d := 300000) (Z := z_k17_n05_029) (D := D_k17_n05_029)
      (by decide) (by decide) (by decide) ExtD.parents5_2_link
      (by decide) normalized_k17_n05_029 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 2999121893422079893634940611591255040000000000000000000000) (A := fun i => ExtD.bitHeight 17 1513471 3 0 300000 (z_k17_n05_029 i)) (Z := z_k17_n05_029) (D := D_k17_n05_029) (t := plan_k17_n05_029)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_029 htracks
  exact hp.trans (price_k17_n05_029 hdet)

#print axioms rows_k17_n05_029

#print axioms normalized_k17_n05_029

#print axioms height_k17_n05_029

#print axioms evaluate_k17_n05_029

#print axioms chopped_k17_n05_029

#print axioms price_k17_n05_029

#print axioms sheet_k17_n05_029

def z_k17_n05_030 : intRows 5 := ![![30852,30852,30852,103722,103722],![44858,44858,44858,82713,82713],![31734,51420,51420,82713,82713],![41577,41577,51420,82713,82713],![41577,41577,51420,82272,83154]]

def a_k17_n05_030 : digs 5 := ![-156600000000000,-156600000000000,-156600000000000,-156600000000000,-156600000000000]

def plan_k17_n05_030 : MidPlan 5 3 := (.node 0 2 (.node 0 4 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k17_n05_030 : ∀ i, ∑ j, z_k17_n05_030 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_030 : normalized (scaleRows 300000 z_k17_n05_030) :=
  normalized_of_rows (by decide) rows_k17_n05_030

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_030 : a_k17_n05_030 = fun i => ExtD.bitHeight 17 1513471 3 0 300000 (z_k17_n05_030 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_030 : wideNumer (10^18) plan_k17_n05_030 300000 z_k17_n05_030 a_k17_n05_030 = some 2968583824230865180669652053548303360000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_030 : Chopped (scaleRows 300000 z_k17_n05_030) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 1513471 3 0 300000 (z_k17_n05_030 i))) ((2968583824230865180669652053548303360000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_030]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_030

theorem price_k17_n05_030 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_030)).det = (-359053307824352400000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_030) * (normVol 4 * ((2968583824230865180669652053548303360000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (5246340423:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_030 hdet (by decide +kernel)

theorem sheet_k17_n05_030 (hf : FiniteKK 17 4) {D_k17_n05_030 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_030)
    (hasc : D_k17_n05_030 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_030, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_030)).det = (-359053307824352400000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_030) ∩ D_k17_n05_030) ≤ (5246340423:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_030 300000 z_k17_n05_030 (fun i => ExtD.bitHeight 17 1513471 3 0 300000 (z_k17_n05_030 i)) = some 2968583824230865180669652053548303360000000000000000000000 := by
    rw [←height_k17_n05_030]
    exact evaluate_k17_n05_030
  have htracks : tracks 17 D_k17_n05_030 (scaleRows 300000 z_k17_n05_030) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 1513471 3 0 300000 (z_k17_n05_030 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 1513471) (q := 3) (r := 0)
      (P := ExtD.parents5_2) (d := 300000) (Z := z_k17_n05_030) (D := D_k17_n05_030)
      (by decide) (by decide) (by decide) ExtD.parents5_2_link
      (by decide) normalized_k17_n05_030 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 2968583824230865180669652053548303360000000000000000000000) (A := fun i => ExtD.bitHeight 17 1513471 3 0 300000 (z_k17_n05_030 i)) (Z := z_k17_n05_030) (D := D_k17_n05_030) (t := plan_k17_n05_030)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_030 htracks
  exact hp.trans (price_k17_n05_030 hdet)

#print axioms rows_k17_n05_030

#print axioms normalized_k17_n05_030

#print axioms height_k17_n05_030

#print axioms evaluate_k17_n05_030

#print axioms chopped_k17_n05_030

#print axioms price_k17_n05_030

#print axioms sheet_k17_n05_030

def z_k17_n05_031 : intRows 5 := ![![10284,10284,10284,34574,34574],![10284,17140,17140,27718,27718],![10578,17140,17140,27571,27571],![10578,17140,17140,27424,27718],![13859,13859,17140,27424,27718]]

def a_k17_n05_031 : digs 5 := ![-52200000000000,-52200000000000,-52200000000000,-52200000000000,-52200000000000]

def plan_k17_n05_031 : MidPlan 5 3 := (.node 0 3 (.node 0 2 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 2 (.node 0 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k17_n05_031 : ∀ i, ∑ j, z_k17_n05_031 i j = 100000 := by
  decide +kernel

theorem normalized_k17_n05_031 : normalized (scaleRows 100000 z_k17_n05_031) :=
  normalized_of_rows (by decide) rows_k17_n05_031

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_031 : a_k17_n05_031 = fun i => ExtD.bitHeight 17 1513471 3 0 100000 (z_k17_n05_031 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_031 : wideNumer (10^18) plan_k17_n05_031 100000 z_k17_n05_031 a_k17_n05_031 = some 339021336657000013464535692645196800000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_031 : Chopped (scaleRows 100000 z_k17_n05_031) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 1513471 3 0 100000 (z_k17_n05_031 i))) ((339021336657000013464535692645196800000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k17_n05_031]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_031

theorem price_k17_n05_031 (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_031)).det = (-97216885684800000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k17_n05_031) * (normVol 4 * ((339021336657000013464535692645196800000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (354785399:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_031 hdet (by decide +kernel)

theorem sheet_k17_n05_031 (hf : FiniteKK 17 4) {D_k17_n05_031 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_031)
    (hasc : D_k17_n05_031 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_031, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_031)).det = (-97216885684800000:ℤ) / (100000^5:ℤ)) :
    sheet 17 (shell (scaleRows 100000 z_k17_n05_031) ∩ D_k17_n05_031) ≤ (354785399:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_031 100000 z_k17_n05_031 (fun i => ExtD.bitHeight 17 1513471 3 0 100000 (z_k17_n05_031 i)) = some 339021336657000013464535692645196800000000000000000000000 := by
    rw [←height_k17_n05_031]
    exact evaluate_k17_n05_031
  have htracks : tracks 17 D_k17_n05_031 (scaleRows 100000 z_k17_n05_031) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 1513471 3 0 100000 (z_k17_n05_031 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 1513471) (q := 3) (r := 0)
      (P := ExtD.parents5_2) (d := 100000) (Z := z_k17_n05_031) (D := D_k17_n05_031)
      (by decide) (by decide) (by decide) ExtD.parents5_2_link
      (by decide) normalized_k17_n05_031 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 339021336657000013464535692645196800000000000000000000000) (A := fun i => ExtD.bitHeight 17 1513471 3 0 100000 (z_k17_n05_031 i)) (Z := z_k17_n05_031) (D := D_k17_n05_031) (t := plan_k17_n05_031)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_031 htracks
  exact hp.trans (price_k17_n05_031 hdet)

#print axioms rows_k17_n05_031

#print axioms normalized_k17_n05_031

#print axioms height_k17_n05_031

#print axioms evaluate_k17_n05_031

#print axioms chopped_k17_n05_031

#print axioms price_k17_n05_031

#print axioms sheet_k17_n05_031

def z_k17_n05_032 : intRows 5 := ![![10284,10284,10284,34574,34574],![10284,17140,17140,27718,27718],![10578,17140,17140,27571,27571],![13859,13859,17140,27571,27571],![13859,13859,17140,27424,27718]]

def a_k17_n05_032 : digs 5 := ![-52200000000000,-52200000000000,-52200000000000,-52200000000000,-52200000000000]

def plan_k17_n05_032 : MidPlan 5 3 := (.node 0 2 (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 0 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k17_n05_032 : ∀ i, ∑ j, z_k17_n05_032 i j = 100000 := by
  decide +kernel

theorem normalized_k17_n05_032 : normalized (scaleRows 100000 z_k17_n05_032) :=
  normalized_of_rows (by decide) rows_k17_n05_032

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_032 : a_k17_n05_032 = fun i => ExtD.bitHeight 17 1513471 3 0 100000 (z_k17_n05_032 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_032 : wideNumer (10^18) plan_k17_n05_032 100000 z_k17_n05_032 a_k17_n05_032 = some 335408411972377674818577032687447040000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_032 : Chopped (scaleRows 100000 z_k17_n05_032) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 1513471 3 0 100000 (z_k17_n05_032 i))) ((335408411972377674818577032687447040000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k17_n05_032]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_032

theorem price_k17_n05_032 (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_032)).det = (97216885684800000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k17_n05_032) * (normVol 4 * ((335408411972377674818577032687447040000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (351004478:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_032 hdet (by decide +kernel)

theorem sheet_k17_n05_032 (hf : FiniteKK 17 4) {D_k17_n05_032 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_032)
    (hasc : D_k17_n05_032 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_032, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_032)).det = (97216885684800000:ℤ) / (100000^5:ℤ)) :
    sheet 17 (shell (scaleRows 100000 z_k17_n05_032) ∩ D_k17_n05_032) ≤ (351004478:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_032 100000 z_k17_n05_032 (fun i => ExtD.bitHeight 17 1513471 3 0 100000 (z_k17_n05_032 i)) = some 335408411972377674818577032687447040000000000000000000000 := by
    rw [←height_k17_n05_032]
    exact evaluate_k17_n05_032
  have htracks : tracks 17 D_k17_n05_032 (scaleRows 100000 z_k17_n05_032) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 1513471 3 0 100000 (z_k17_n05_032 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 1513471) (q := 3) (r := 0)
      (P := ExtD.parents5_2) (d := 100000) (Z := z_k17_n05_032) (D := D_k17_n05_032)
      (by decide) (by decide) (by decide) ExtD.parents5_2_link
      (by decide) normalized_k17_n05_032 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 335408411972377674818577032687447040000000000000000000000) (A := fun i => ExtD.bitHeight 17 1513471 3 0 100000 (z_k17_n05_032 i)) (Z := z_k17_n05_032) (D := D_k17_n05_032) (t := plan_k17_n05_032)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_032 htracks
  exact hp.trans (price_k17_n05_032 hdet)

#print axioms rows_k17_n05_032

#print axioms normalized_k17_n05_032

#print axioms height_k17_n05_032

#print axioms evaluate_k17_n05_032

#print axioms chopped_k17_n05_032

#print axioms price_k17_n05_032

#print axioms sheet_k17_n05_032

def z_k17_n05_033 : intRows 5 := ![![10284,10284,10284,34574,34574],![10284,17140,17140,27718,27718],![13712,13712,17140,27718,27718],![13859,13859,17140,27571,27571],![13859,13859,17140,27424,27718]]

def a_k17_n05_033 : digs 5 := ![-52200000000000,-52200000000000,-52200000000000,-52200000000000,-52200000000000]

def plan_k17_n05_033 : MidPlan 5 3 := (.node 0 1 (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k17_n05_033 : ∀ i, ∑ j, z_k17_n05_033 i j = 100000 := by
  decide +kernel

theorem normalized_k17_n05_033 : normalized (scaleRows 100000 z_k17_n05_033) :=
  normalized_of_rows (by decide) rows_k17_n05_033

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_033 : a_k17_n05_033 = fun i => ExtD.bitHeight 17 1513471 3 0 100000 (z_k17_n05_033 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_033 : wideNumer (10^18) plan_k17_n05_033 100000 z_k17_n05_033 a_k17_n05_033 = some 332597332061038391835675899744686080000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_033 : Chopped (scaleRows 100000 z_k17_n05_033) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 1513471 3 0 100000 (z_k17_n05_033 i))) ((332597332061038391835675899744686080000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k17_n05_033]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_033

theorem price_k17_n05_033 (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_033)).det = (-101572534022400000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k17_n05_033) * (normVol 4 * ((332597332061038391835675899744686080000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (363657083:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_033 hdet (by decide +kernel)

theorem sheet_k17_n05_033 (hf : FiniteKK 17 4) {D_k17_n05_033 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_033)
    (hasc : D_k17_n05_033 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_033, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_033)).det = (-101572534022400000:ℤ) / (100000^5:ℤ)) :
    sheet 17 (shell (scaleRows 100000 z_k17_n05_033) ∩ D_k17_n05_033) ≤ (363657083:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_033 100000 z_k17_n05_033 (fun i => ExtD.bitHeight 17 1513471 3 0 100000 (z_k17_n05_033 i)) = some 332597332061038391835675899744686080000000000000000000000 := by
    rw [←height_k17_n05_033]
    exact evaluate_k17_n05_033
  have htracks : tracks 17 D_k17_n05_033 (scaleRows 100000 z_k17_n05_033) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 1513471 3 0 100000 (z_k17_n05_033 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 1513471) (q := 3) (r := 0)
      (P := ExtD.parents5_2) (d := 100000) (Z := z_k17_n05_033) (D := D_k17_n05_033)
      (by decide) (by decide) (by decide) ExtD.parents5_2_link
      (by decide) normalized_k17_n05_033 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 332597332061038391835675899744686080000000000000000000000) (A := fun i => ExtD.bitHeight 17 1513471 3 0 100000 (z_k17_n05_033 i)) (Z := z_k17_n05_033) (D := D_k17_n05_033) (t := plan_k17_n05_033)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_033 htracks
  exact hp.trans (price_k17_n05_033 hdet)

#print axioms rows_k17_n05_033

#print axioms normalized_k17_n05_033

#print axioms height_k17_n05_033

#print axioms evaluate_k17_n05_033

#print axioms chopped_k17_n05_033

#print axioms price_k17_n05_033

#print axioms sheet_k17_n05_033

def z_k17_n05_034 : intRows 5 := ![![51420,51420,65720,65720,65720],![51420,51420,62586,67287,67287],![51420,51420,62586,62586,71988],![51513,51513,62400,62400,72174],![51420,51606,62400,62400,72174]]

def a_k17_n05_034 : digs 5 := ![5710500000000000,5710500000000000,5710500000000000,5710500000000000,5710500000000000]

def plan_k17_n05_034 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 0 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k17_n05_034 : ∀ i, ∑ j, z_k17_n05_034 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_034 : normalized (scaleRows 300000 z_k17_n05_034) :=
  normalized_of_rows (by decide) rows_k17_n05_034

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_034 : a_k17_n05_034 = fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_034 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_034 : wideNumer (10^18) plan_k17_n05_034 300000 z_k17_n05_034 a_k17_n05_034 = some 26872556165451748024195827647405376000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_034 : Chopped (scaleRows 300000 z_k17_n05_034) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_034 i))) ((26872556165451748024195827647405376000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_034]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_034

theorem price_k17_n05_034 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_034)).det = (76455087699600000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_034) * (normVol 4 * ((26872556165451748024195827647405376000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (10112618:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_034 hdet (by decide +kernel)

theorem sheet_k17_n05_034 (hf : FiniteKK 17 4) {D_k17_n05_034 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_034)
    (hasc : D_k17_n05_034 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_034, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_034)).det = (76455087699600000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_034) ∩ D_k17_n05_034) ≤ (10112618:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_034 300000 z_k17_n05_034 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_034 i)) = some 26872556165451748024195827647405376000000000000000000000000 := by
    rw [←height_k17_n05_034]
    exact evaluate_k17_n05_034
  have htracks : tracks 17 D_k17_n05_034 (scaleRows 300000 z_k17_n05_034) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_034 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_034) (D := D_k17_n05_034)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_034 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 26872556165451748024195827647405376000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_034 i)) (Z := z_k17_n05_034) (D := D_k17_n05_034) (t := plan_k17_n05_034)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_034 htracks
  exact hp.trans (price_k17_n05_034 hdet)

#print axioms rows_k17_n05_034

#print axioms normalized_k17_n05_034

#print axioms height_k17_n05_034

#print axioms evaluate_k17_n05_034

#print axioms chopped_k17_n05_034

#print axioms price_k17_n05_034

#print axioms sheet_k17_n05_034

def z_k17_n05_035 : intRows 5 := ![![51420,51420,65720,65720,65720],![51420,51420,62586,67287,67287],![51513,51513,62400,67287,67287],![51513,51513,62400,62400,72174],![51420,51606,62400,62400,72174]]

def a_k17_n05_035 : digs 5 := ![5710500000000000,5710500000000000,5710500000000000,5710500000000000,5710500000000000]

def plan_k17_n05_035 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k17_n05_035 : ∀ i, ∑ j, z_k17_n05_035 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_035 : normalized (scaleRows 300000 z_k17_n05_035) :=
  normalized_of_rows (by decide) rows_k17_n05_035

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_035 : a_k17_n05_035 = fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_035 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_035 : wideNumer (10^18) plan_k17_n05_035 300000 z_k17_n05_035 a_k17_n05_035 = some 26794362177909496351073045797215264000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_035 : Chopped (scaleRows 300000 z_k17_n05_035) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_035 i))) ((26794362177909496351073045797215264000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_035]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_035

theorem price_k17_n05_035 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_035)).det = (-79480113505200000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_035) * (normVol 4 * ((26794362177909496351073045797215264000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (10482144:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_035 hdet (by decide +kernel)

theorem sheet_k17_n05_035 (hf : FiniteKK 17 4) {D_k17_n05_035 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_035)
    (hasc : D_k17_n05_035 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_035, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_035)).det = (-79480113505200000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_035) ∩ D_k17_n05_035) ≤ (10482144:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_035 300000 z_k17_n05_035 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_035 i)) = some 26794362177909496351073045797215264000000000000000000000000 := by
    rw [←height_k17_n05_035]
    exact evaluate_k17_n05_035
  have htracks : tracks 17 D_k17_n05_035 (scaleRows 300000 z_k17_n05_035) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_035 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_035) (D := D_k17_n05_035)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_035 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 26794362177909496351073045797215264000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_035 i)) (Z := z_k17_n05_035) (D := D_k17_n05_035) (t := plan_k17_n05_035)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_035 htracks
  exact hp.trans (price_k17_n05_035 hdet)

#print axioms rows_k17_n05_035

#print axioms normalized_k17_n05_035

#print axioms height_k17_n05_035

#print axioms evaluate_k17_n05_035

#print axioms chopped_k17_n05_035

#print axioms price_k17_n05_035

#print axioms sheet_k17_n05_035

def z_k17_n05_036 : intRows 5 := ![![51420,51420,65720,65720,65720],![51420,51420,62586,67287,67287],![51513,51513,62400,67287,67287],![51420,51606,62400,67287,67287],![51420,51606,62400,62400,72174]]

def a_k17_n05_036 : digs 5 := ![5710500000000000,5710500000000000,5710500000000000,5710500000000000,5710500000000000]

def plan_k17_n05_036 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 3 (.node 2 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k17_n05_036 : ∀ i, ∑ j, z_k17_n05_036 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_036 : normalized (scaleRows 300000 z_k17_n05_036) :=
  normalized_of_rows (by decide) rows_k17_n05_036

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_036 : a_k17_n05_036 = fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_036 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_036 : wideNumer (10^18) plan_k17_n05_036 300000 z_k17_n05_036 a_k17_n05_036 = some 26771882691614788223428192211849184000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_036 : Chopped (scaleRows 300000 z_k17_n05_036) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_036 i))) ((26771882691614788223428192211849184000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_036]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_036

theorem price_k17_n05_036 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_036)).det = (79480113505200000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_036) * (normVol 4 * ((26771882691614788223428192211849184000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (10473350:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_036 hdet (by decide +kernel)

theorem sheet_k17_n05_036 (hf : FiniteKK 17 4) {D_k17_n05_036 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_036)
    (hasc : D_k17_n05_036 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_036, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_036)).det = (79480113505200000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_036) ∩ D_k17_n05_036) ≤ (10473350:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_036 300000 z_k17_n05_036 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_036 i)) = some 26771882691614788223428192211849184000000000000000000000000 := by
    rw [←height_k17_n05_036]
    exact evaluate_k17_n05_036
  have htracks : tracks 17 D_k17_n05_036 (scaleRows 300000 z_k17_n05_036) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_036 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_036) (D := D_k17_n05_036)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_036 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 26771882691614788223428192211849184000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_036 i)) (Z := z_k17_n05_036) (D := D_k17_n05_036) (t := plan_k17_n05_036)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_036 htracks
  exact hp.trans (price_k17_n05_036 hdet)

#print axioms rows_k17_n05_036

#print axioms normalized_k17_n05_036

#print axioms height_k17_n05_036

#print axioms evaluate_k17_n05_036

#print axioms chopped_k17_n05_036

#print axioms price_k17_n05_036

#print axioms sheet_k17_n05_036

def z_k17_n05_037 : intRows 5 := ![![51420,51420,65720,65720,65720],![56400,56400,62400,62400,62400],![51513,51513,62400,67287,67287],![51513,51513,62400,62400,72174],![51420,51606,62400,62400,72174]]

def a_k17_n05_037 : digs 5 := ![5710500000000000,5710500000000000,5710500000000000,5710500000000000,5710500000000000]

def plan_k17_n05_037 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)))

theorem rows_k17_n05_037 : ∀ i, ∑ j, z_k17_n05_037 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_037 : normalized (scaleRows 300000 z_k17_n05_037) :=
  normalized_of_rows (by decide) rows_k17_n05_037

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_037 : a_k17_n05_037 = fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_037 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_037 : wideNumer (10^18) plan_k17_n05_037 300000 z_k17_n05_037 a_k17_n05_037 = some 24476769371419965659437752015292896000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_037 : Chopped (scaleRows 300000 z_k17_n05_037) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_037 i))) ((24476769371419965659437752015292896000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_037]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_037

theorem price_k17_n05_037 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_037)).det = (4424426253864000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_037) * (normVol 4 * ((24476769371419965659437752015292896000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (533039356:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_037 hdet (by decide +kernel)

theorem sheet_k17_n05_037 (hf : FiniteKK 17 4) {D_k17_n05_037 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_037)
    (hasc : D_k17_n05_037 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_037, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_037)).det = (4424426253864000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_037) ∩ D_k17_n05_037) ≤ (533039356:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_037 300000 z_k17_n05_037 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_037 i)) = some 24476769371419965659437752015292896000000000000000000000000 := by
    rw [←height_k17_n05_037]
    exact evaluate_k17_n05_037
  have htracks : tracks 17 D_k17_n05_037 (scaleRows 300000 z_k17_n05_037) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_037 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_037) (D := D_k17_n05_037)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_037 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 24476769371419965659437752015292896000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_037 i)) (Z := z_k17_n05_037) (D := D_k17_n05_037) (t := plan_k17_n05_037)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_037 htracks
  exact hp.trans (price_k17_n05_037 hdet)

#print axioms rows_k17_n05_037

#print axioms normalized_k17_n05_037

#print axioms height_k17_n05_037

#print axioms evaluate_k17_n05_037

#print axioms chopped_k17_n05_037

#print axioms price_k17_n05_037

#print axioms sheet_k17_n05_037

def z_k17_n05_038 : intRows 5 := ![![51420,51420,65720,65720,65720],![56400,56400,62400,62400,62400],![51513,51513,62400,67287,67287],![51420,51606,62400,67287,67287],![51420,51606,62400,62400,72174]]

def a_k17_n05_038 : digs 5 := ![5710500000000000,5710500000000000,5710500000000000,5710500000000000,5710500000000000]

def plan_k17_n05_038 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 1 3 (.node 0 4 .leaf .leaf) (.node 1 2 .leaf .leaf)))

theorem rows_k17_n05_038 : ∀ i, ∑ j, z_k17_n05_038 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_038 : normalized (scaleRows 300000 z_k17_n05_038) :=
  normalized_of_rows (by decide) rows_k17_n05_038

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_038 : a_k17_n05_038 = fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_038 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_038 : wideNumer (10^18) plan_k17_n05_038 300000 z_k17_n05_038 a_k17_n05_038 = some 24427554252363998797551825055361760000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_038 : Chopped (scaleRows 300000 z_k17_n05_038) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_038 i))) ((24427554252363998797551825055361760000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_038]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_038

theorem price_k17_n05_038 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_038)).det = (-4424426253864000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_038) * (normVol 4 * ((24427554252363998797551825055361760000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (531967581:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_038 hdet (by decide +kernel)

theorem sheet_k17_n05_038 (hf : FiniteKK 17 4) {D_k17_n05_038 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_038)
    (hasc : D_k17_n05_038 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_038, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_038)).det = (-4424426253864000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_038) ∩ D_k17_n05_038) ≤ (531967581:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_038 300000 z_k17_n05_038 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_038 i)) = some 24427554252363998797551825055361760000000000000000000000000 := by
    rw [←height_k17_n05_038]
    exact evaluate_k17_n05_038
  have htracks : tracks 17 D_k17_n05_038 (scaleRows 300000 z_k17_n05_038) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_038 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_038) (D := D_k17_n05_038)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_038 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 24427554252363998797551825055361760000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_038 i)) (Z := z_k17_n05_038) (D := D_k17_n05_038) (t := plan_k17_n05_038)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_038 htracks
  exact hp.trans (price_k17_n05_038 hdet)

#print axioms rows_k17_n05_038

#print axioms normalized_k17_n05_038

#print axioms height_k17_n05_038

#print axioms evaluate_k17_n05_038

#print axioms chopped_k17_n05_038

#print axioms price_k17_n05_038

#print axioms sheet_k17_n05_038

def z_k17_n05_039 : intRows 5 := ![![51420,51420,65720,65720,65720],![56400,56400,62400,62400,62400],![51420,61380,62400,62400,62400],![51420,51606,62400,67287,67287],![51420,51606,62400,62400,72174]]

def a_k17_n05_039 : digs 5 := ![5710500000000000,5710500000000000,5710500000000000,5710500000000000,5710500000000000]

def plan_k17_n05_039 : MidPlan 5 3 := (.node 2 4 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k17_n05_039 : ∀ i, ∑ j, z_k17_n05_039 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_039 : normalized (scaleRows 300000 z_k17_n05_039) :=
  normalized_of_rows (by decide) rows_k17_n05_039

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_039 : a_k17_n05_039 = fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_039 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_039 : wideNumer (10^18) plan_k17_n05_039 300000 z_k17_n05_039 a_k17_n05_039 = some 22340442620891643015181434046812576000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_039 : Chopped (scaleRows 300000 z_k17_n05_039) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_039 i))) ((22340442620891643015181434046812576000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_039]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_039

theorem price_k17_n05_039 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_039)).det = (236920889723040000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_039) * (normVol 4 * ((22340442620891643015181434046812576000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (26052136622:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_039 hdet (by decide +kernel)

theorem sheet_k17_n05_039 (hf : FiniteKK 17 4) {D_k17_n05_039 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_039)
    (hasc : D_k17_n05_039 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_039, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_039)).det = (236920889723040000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_039) ∩ D_k17_n05_039) ≤ (26052136622:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_039 300000 z_k17_n05_039 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_039 i)) = some 22340442620891643015181434046812576000000000000000000000000 := by
    rw [←height_k17_n05_039]
    exact evaluate_k17_n05_039
  have htracks : tracks 17 D_k17_n05_039 (scaleRows 300000 z_k17_n05_039) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_039 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_039) (D := D_k17_n05_039)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_039 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 22340442620891643015181434046812576000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_039 i)) (Z := z_k17_n05_039) (D := D_k17_n05_039) (t := plan_k17_n05_039)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_039 htracks
  exact hp.trans (price_k17_n05_039 hdet)

#print axioms rows_k17_n05_039

#print axioms normalized_k17_n05_039

#print axioms height_k17_n05_039

#print axioms evaluate_k17_n05_039

#print axioms chopped_k17_n05_039

#print axioms price_k17_n05_039

#print axioms sheet_k17_n05_039

def z_k17_n05_040 : intRows 5 := ![![55142,55142,55142,67287,67287],![56400,56400,62400,62400,62400],![51513,51513,62400,67287,67287],![51513,51513,62400,62400,72174],![51420,51606,62400,62400,72174]]

def a_k17_n05_040 : digs 5 := ![5710500000000000,5710500000000000,5710500000000000,5710500000000000,5710500000000000]

def plan_k17_n05_040 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k17_n05_040 : ∀ i, ∑ j, z_k17_n05_040 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_040 : normalized (scaleRows 300000 z_k17_n05_040) :=
  normalized_of_rows (by decide) rows_k17_n05_040

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_040 : a_k17_n05_040 = fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_040 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_040 : wideNumer (10^18) plan_k17_n05_040 300000 z_k17_n05_040 a_k17_n05_040 = some 24355505933752172283449756604660096000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_040 : Chopped (scaleRows 300000 z_k17_n05_040) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_040 i))) ((24355505933752172283449756604660096000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_040]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_040

theorem price_k17_n05_040 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_040)).det = (-9672435467031600000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_040) * (normVol 4 * ((24355505933752172283449756604660096000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (1159527933:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_040 hdet (by decide +kernel)

theorem sheet_k17_n05_040 (hf : FiniteKK 17 4) {D_k17_n05_040 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_040)
    (hasc : D_k17_n05_040 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_040, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_040)).det = (-9672435467031600000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_040) ∩ D_k17_n05_040) ≤ (1159527933:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_040 300000 z_k17_n05_040 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_040 i)) = some 24355505933752172283449756604660096000000000000000000000000 := by
    rw [←height_k17_n05_040]
    exact evaluate_k17_n05_040
  have htracks : tracks 17 D_k17_n05_040 (scaleRows 300000 z_k17_n05_040) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_040 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_040) (D := D_k17_n05_040)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_040 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 24355505933752172283449756604660096000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_040 i)) (Z := z_k17_n05_040) (D := D_k17_n05_040) (t := plan_k17_n05_040)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_040 htracks
  exact hp.trans (price_k17_n05_040 hdet)

#print axioms rows_k17_n05_040

#print axioms normalized_k17_n05_040

#print axioms height_k17_n05_040

#print axioms evaluate_k17_n05_040

#print axioms chopped_k17_n05_040

#print axioms price_k17_n05_040

#print axioms sheet_k17_n05_040

def z_k17_n05_041 : intRows 5 := ![![55142,55142,55142,67287,67287],![56400,56400,62400,62400,62400],![51513,51513,62400,67287,67287],![51420,51606,62400,67287,67287],![51420,51606,62400,62400,72174]]

def a_k17_n05_041 : digs 5 := ![5710500000000000,5710500000000000,5710500000000000,5710500000000000,5710500000000000]

def plan_k17_n05_041 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k17_n05_041 : ∀ i, ∑ j, z_k17_n05_041 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_041 : normalized (scaleRows 300000 z_k17_n05_041) :=
  normalized_of_rows (by decide) rows_k17_n05_041

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_041 : a_k17_n05_041 = fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_041 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_041 : wideNumer (10^18) plan_k17_n05_041 300000 z_k17_n05_041 a_k17_n05_041 = some 24315567378049657362404477178857376000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_041 : Chopped (scaleRows 300000 z_k17_n05_041) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_041 i))) ((24315567378049657362404477178857376000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_041]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_041

theorem price_k17_n05_041 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_041)).det = (9672435467031600000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_041) * (normVol 4 * ((24315567378049657362404477178857376000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (1157626521:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_041 hdet (by decide +kernel)

theorem sheet_k17_n05_041 (hf : FiniteKK 17 4) {D_k17_n05_041 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_041)
    (hasc : D_k17_n05_041 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_041, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_041)).det = (9672435467031600000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_041) ∩ D_k17_n05_041) ≤ (1157626521:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_041 300000 z_k17_n05_041 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_041 i)) = some 24315567378049657362404477178857376000000000000000000000000 := by
    rw [←height_k17_n05_041]
    exact evaluate_k17_n05_041
  have htracks : tracks 17 D_k17_n05_041 (scaleRows 300000 z_k17_n05_041) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_041 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_041) (D := D_k17_n05_041)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_041 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 24315567378049657362404477178857376000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_041 i)) (Z := z_k17_n05_041) (D := D_k17_n05_041) (t := plan_k17_n05_041)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_041 htracks
  exact hp.trans (price_k17_n05_041 hdet)

#print axioms rows_k17_n05_041

#print axioms normalized_k17_n05_041

#print axioms height_k17_n05_041

#print axioms evaluate_k17_n05_041

#print axioms chopped_k17_n05_041

#print axioms price_k17_n05_041

#print axioms sheet_k17_n05_041

def z_k17_n05_042 : intRows 5 := ![![55142,55142,55142,67287,67287],![56400,56400,62400,62400,62400],![51420,61380,62400,62400,62400],![51420,51606,62400,67287,67287],![51420,51606,62400,62400,72174]]

def a_k17_n05_042 : digs 5 := ![5710500000000000,5710500000000000,5710500000000000,5710500000000000,5710500000000000]

def plan_k17_n05_042 : MidPlan 5 3 := (.node 2 4 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k17_n05_042 : ∀ i, ∑ j, z_k17_n05_042 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_042 : normalized (scaleRows 300000 z_k17_n05_042) :=
  normalized_of_rows (by decide) rows_k17_n05_042

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_042 : a_k17_n05_042 = fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_042 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_042 : wideNumer (10^18) plan_k17_n05_042 300000 z_k17_n05_042 a_k17_n05_042 = some 22235960009528911357543203802468416000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_042 : Chopped (scaleRows 300000 z_k17_n05_042) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_042 i))) ((22235960009528911357543203802468416000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_042]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_042

theorem price_k17_n05_042 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_042)).det = (-517943318557176000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_042) * (normVol 4 * ((22235960009528911357543203802468416000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (56687373877:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_042 hdet (by decide +kernel)

theorem sheet_k17_n05_042 (hf : FiniteKK 17 4) {D_k17_n05_042 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_042)
    (hasc : D_k17_n05_042 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_042, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_042)).det = (-517943318557176000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_042) ∩ D_k17_n05_042) ≤ (56687373877:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_042 300000 z_k17_n05_042 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_042 i)) = some 22235960009528911357543203802468416000000000000000000000000 := by
    rw [←height_k17_n05_042]
    exact evaluate_k17_n05_042
  have htracks : tracks 17 D_k17_n05_042 (scaleRows 300000 z_k17_n05_042) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_042 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_042) (D := D_k17_n05_042)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_042 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 22235960009528911357543203802468416000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_042 i)) (Z := z_k17_n05_042) (D := D_k17_n05_042) (t := plan_k17_n05_042)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_042 htracks
  exact hp.trans (price_k17_n05_042 hdet)

#print axioms rows_k17_n05_042

#print axioms normalized_k17_n05_042

#print axioms height_k17_n05_042

#print axioms evaluate_k17_n05_042

#print axioms chopped_k17_n05_042

#print axioms price_k17_n05_042

#print axioms sheet_k17_n05_042

def z_k17_n05_043 : intRows 5 := ![![55142,55142,55142,67287,67287],![51420,57003,57003,67287,67287],![51420,61380,62400,62400,62400],![51420,51606,62400,67287,67287],![51420,51606,62400,62400,72174]]

def a_k17_n05_043 : digs 5 := ![5710500000000000,5710500000000000,5710500000000000,5710500000000000,5710500000000000]

def plan_k17_n05_043 : MidPlan 5 3 := (.node 2 4 (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k17_n05_043 : ∀ i, ∑ j, z_k17_n05_043 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_043 : normalized (scaleRows 300000 z_k17_n05_043) :=
  normalized_of_rows (by decide) rows_k17_n05_043

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_043 : a_k17_n05_043 = fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_043 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_043 : wideNumer (10^18) plan_k17_n05_043 300000 z_k17_n05_043 a_k17_n05_043 = some 24282739998938287565732427364297152000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_043 : Chopped (scaleRows 300000 z_k17_n05_043) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_043 i))) ((24282739998938287565732427364297152000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_043]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_043

theorem price_k17_n05_043 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_043)).det = (287848993547127600000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_043) * (normVol 4 * ((24282739998938287565732427364297152000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (34404133473:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_043 hdet (by decide +kernel)

theorem sheet_k17_n05_043 (hf : FiniteKK 17 4) {D_k17_n05_043 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_043)
    (hasc : D_k17_n05_043 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_043, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_043)).det = (287848993547127600000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_043) ∩ D_k17_n05_043) ≤ (34404133473:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_043 300000 z_k17_n05_043 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_043 i)) = some 24282739998938287565732427364297152000000000000000000000000 := by
    rw [←height_k17_n05_043]
    exact evaluate_k17_n05_043
  have htracks : tracks 17 D_k17_n05_043 (scaleRows 300000 z_k17_n05_043) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_043 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_043) (D := D_k17_n05_043)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_043 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 24282739998938287565732427364297152000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_043 i)) (Z := z_k17_n05_043) (D := D_k17_n05_043) (t := plan_k17_n05_043)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_043 htracks
  exact hp.trans (price_k17_n05_043 hdet)

#print axioms rows_k17_n05_043

#print axioms normalized_k17_n05_043

#print axioms height_k17_n05_043

#print axioms evaluate_k17_n05_043

#print axioms chopped_k17_n05_043

#print axioms price_k17_n05_043

#print axioms sheet_k17_n05_043

def z_k17_n05_044 : intRows 5 := ![![55142,55142,55142,67287,67287],![51420,57003,57003,67287,67287],![51420,61380,62400,62400,62400],![51420,51606,62400,62400,72174],![51420,57003,57003,62400,72174]]

def a_k17_n05_044 : digs 5 := ![5710500000000000,5710500000000000,5710500000000000,5710500000000000,5710500000000000]

def plan_k17_n05_044 : MidPlan 5 3 := (.node 2 3 (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k17_n05_044 : ∀ i, ∑ j, z_k17_n05_044 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_044 : normalized (scaleRows 300000 z_k17_n05_044) :=
  normalized_of_rows (by decide) rows_k17_n05_044

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_044 : a_k17_n05_044 = fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_044 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_044 : wideNumer (10^18) plan_k17_n05_044 300000 z_k17_n05_044 a_k17_n05_044 = some 24264352544674206941097647749342560000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_044 : Chopped (scaleRows 300000 z_k17_n05_044) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_044 i))) ((24264352544674206941097647749342560000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_044]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_044

theorem price_k17_n05_044 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_044)).det = (287848993547127600000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_044) * (normVol 4 * ((24264352544674206941097647749342560000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (34378081864:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_044 hdet (by decide +kernel)

theorem sheet_k17_n05_044 (hf : FiniteKK 17 4) {D_k17_n05_044 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_044)
    (hasc : D_k17_n05_044 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_044, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_044)).det = (287848993547127600000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_044) ∩ D_k17_n05_044) ≤ (34378081864:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_044 300000 z_k17_n05_044 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_044 i)) = some 24264352544674206941097647749342560000000000000000000000000 := by
    rw [←height_k17_n05_044]
    exact evaluate_k17_n05_044
  have htracks : tracks 17 D_k17_n05_044 (scaleRows 300000 z_k17_n05_044) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_044 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_044) (D := D_k17_n05_044)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_044 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 24264352544674206941097647749342560000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_044 i)) (Z := z_k17_n05_044) (D := D_k17_n05_044) (t := plan_k17_n05_044)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_044 htracks
  exact hp.trans (price_k17_n05_044 hdet)

#print axioms rows_k17_n05_044

#print axioms normalized_k17_n05_044

#print axioms height_k17_n05_044

#print axioms evaluate_k17_n05_044

#print axioms chopped_k17_n05_044

#print axioms price_k17_n05_044

#print axioms sheet_k17_n05_044

def z_k17_n05_045 : intRows 5 := ![![55142,55142,55142,67287,67287],![51420,57003,57003,67287,67287],![51420,61380,62400,62400,62400],![51420,61890,61890,62400,62400],![51420,57003,57003,62400,72174]]

def a_k17_n05_045 : digs 5 := ![5710500000000000,5710500000000000,5710500000000000,5710500000000000,5710500000000000]

def plan_k17_n05_045 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k17_n05_045 : ∀ i, ∑ j, z_k17_n05_045 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_045 : normalized (scaleRows 300000 z_k17_n05_045) :=
  normalized_of_rows (by decide) rows_k17_n05_045

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_045 : a_k17_n05_045 = fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_045 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_045 : wideNumer (10^18) plan_k17_n05_045 300000 z_k17_n05_045 a_k17_n05_045 = some 22189230996410650395071351351380896000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_045 : Chopped (scaleRows 300000 z_k17_n05_045) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_045 i))) ((22189230996410650395071351351380896000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_045]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_045

theorem price_k17_n05_045 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_045)).det = (-27200849862708000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_045) * (normVol 4 * ((22189230996410650395071351351380896000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (2970796773:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_045 hdet (by decide +kernel)

theorem sheet_k17_n05_045 (hf : FiniteKK 17 4) {D_k17_n05_045 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_045)
    (hasc : D_k17_n05_045 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_045, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_045)).det = (-27200849862708000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_045) ∩ D_k17_n05_045) ≤ (2970796773:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_045 300000 z_k17_n05_045 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_045 i)) = some 22189230996410650395071351351380896000000000000000000000000 := by
    rw [←height_k17_n05_045]
    exact evaluate_k17_n05_045
  have htracks : tracks 17 D_k17_n05_045 (scaleRows 300000 z_k17_n05_045) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_045 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_045) (D := D_k17_n05_045)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_045 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 22189230996410650395071351351380896000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_045 i)) (Z := z_k17_n05_045) (D := D_k17_n05_045) (t := plan_k17_n05_045)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_045 htracks
  exact hp.trans (price_k17_n05_045 hdet)

#print axioms rows_k17_n05_045

#print axioms normalized_k17_n05_045

#print axioms height_k17_n05_045

#print axioms evaluate_k17_n05_045

#print axioms chopped_k17_n05_045

#print axioms price_k17_n05_045

#print axioms sheet_k17_n05_045

def z_k17_n05_046 : intRows 5 := ![![55142,55142,55142,67287,67287],![56400,56400,62400,62400,62400],![51513,51513,62400,62400,72174],![51420,51606,62400,62400,72174],![51420,57003,57003,62400,72174]]

def a_k17_n05_046 : digs 5 := ![5710500000000000,5710500000000000,5710500000000000,5710500000000000,5710500000000000]

def plan_k17_n05_046 : MidPlan 5 3 := (.node 1 4 (.node 0 3 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)))

theorem rows_k17_n05_046 : ∀ i, ∑ j, z_k17_n05_046 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_046 : normalized (scaleRows 300000 z_k17_n05_046) :=
  normalized_of_rows (by decide) rows_k17_n05_046

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_046 : a_k17_n05_046 = fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_046 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_046 : wideNumer (10^18) plan_k17_n05_046 300000 z_k17_n05_046 a_k17_n05_046 = some 24322901741917225937396059835114496000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_046 : Chopped (scaleRows 300000 z_k17_n05_046) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_046 i))) ((24322901741917225937396059835114496000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_046]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_046

theorem price_k17_n05_046 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_046)).det = (7192357979549400000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_046) * (normVol 4 * ((24322901741917225937396059835114496000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (861062944:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_046 hdet (by decide +kernel)

theorem sheet_k17_n05_046 (hf : FiniteKK 17 4) {D_k17_n05_046 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_046)
    (hasc : D_k17_n05_046 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_046, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_046)).det = (7192357979549400000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_046) ∩ D_k17_n05_046) ≤ (861062944:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_046 300000 z_k17_n05_046 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_046 i)) = some 24322901741917225937396059835114496000000000000000000000000 := by
    rw [←height_k17_n05_046]
    exact evaluate_k17_n05_046
  have htracks : tracks 17 D_k17_n05_046 (scaleRows 300000 z_k17_n05_046) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_046 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_046) (D := D_k17_n05_046)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_046 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 24322901741917225937396059835114496000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_046 i)) (Z := z_k17_n05_046) (D := D_k17_n05_046) (t := plan_k17_n05_046)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_046 htracks
  exact hp.trans (price_k17_n05_046 hdet)

#print axioms rows_k17_n05_046

#print axioms normalized_k17_n05_046

#print axioms height_k17_n05_046

#print axioms evaluate_k17_n05_046

#print axioms chopped_k17_n05_046

#print axioms price_k17_n05_046

#print axioms sheet_k17_n05_046

def z_k17_n05_047 : intRows 5 := ![![55142,55142,55142,67287,67287],![56400,56400,62400,62400,62400],![51513,51513,62400,62400,72174],![55142,55142,55142,62400,72174],![51420,57003,57003,62400,72174]]

def a_k17_n05_047 : digs 5 := ![5710500000000000,5710500000000000,5710500000000000,5710500000000000,5710500000000000]

def plan_k17_n05_047 : MidPlan 5 3 := (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 1 4 (.node 0 2 .leaf .leaf) (.node 1 2 .leaf .leaf)))

theorem rows_k17_n05_047 : ∀ i, ∑ j, z_k17_n05_047 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_047 : normalized (scaleRows 300000 z_k17_n05_047) :=
  normalized_of_rows (by decide) rows_k17_n05_047

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_047 : a_k17_n05_047 = fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_047 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_047 : wideNumer (10^18) plan_k17_n05_047 300000 z_k17_n05_047 a_k17_n05_047 = some 24275699995292400777835563923819040000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_047 : Chopped (scaleRows 300000 z_k17_n05_047) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_047 i))) ((24275699995292400777835563923819040000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_047]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_047

theorem price_k17_n05_047 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_047)).det = (-290329071034609800000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_047) * (normVol 4 * ((24275699995292400777835563923819040000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (34690495652:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_047 hdet (by decide +kernel)

theorem sheet_k17_n05_047 (hf : FiniteKK 17 4) {D_k17_n05_047 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_047)
    (hasc : D_k17_n05_047 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_047, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_047)).det = (-290329071034609800000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_047) ∩ D_k17_n05_047) ≤ (34690495652:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_047 300000 z_k17_n05_047 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_047 i)) = some 24275699995292400777835563923819040000000000000000000000000 := by
    rw [←height_k17_n05_047]
    exact evaluate_k17_n05_047
  have htracks : tracks 17 D_k17_n05_047 (scaleRows 300000 z_k17_n05_047) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_047 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_047) (D := D_k17_n05_047)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_047 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 24275699995292400777835563923819040000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_047 i)) (Z := z_k17_n05_047) (D := D_k17_n05_047) (t := plan_k17_n05_047)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_047 htracks
  exact hp.trans (price_k17_n05_047 hdet)

#print axioms rows_k17_n05_047

#print axioms normalized_k17_n05_047

#print axioms height_k17_n05_047

#print axioms evaluate_k17_n05_047

#print axioms chopped_k17_n05_047

#print axioms price_k17_n05_047

#print axioms sheet_k17_n05_047

def z_k17_n05_048 : intRows 5 := ![![55142,55142,55142,67287,67287],![56400,56400,62400,62400,62400],![51420,61380,62400,62400,62400],![51420,51606,62400,62400,72174],![51420,57003,57003,62400,72174]]

def a_k17_n05_048 : digs 5 := ![5710500000000000,5710500000000000,5710500000000000,5710500000000000,5710500000000000]

def plan_k17_n05_048 : MidPlan 5 3 := (.node 2 3 (.node 1 4 (.node 0 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 4 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k17_n05_048 : ∀ i, ∑ j, z_k17_n05_048 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_048 : normalized (scaleRows 300000 z_k17_n05_048) :=
  normalized_of_rows (by decide) rows_k17_n05_048

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_048 : a_k17_n05_048 = fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_048 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_048 : wideNumer (10^18) plan_k17_n05_048 300000 z_k17_n05_048 a_k17_n05_048 = some 22212471391204748894539570819624608000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_048 : Chopped (scaleRows 300000 z_k17_n05_048) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_048 i))) ((22212471391204748894539570819624608000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_048]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_048

theorem price_k17_n05_048 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_048)).det = (-385139169227484000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_048) * (normVol 4 * ((22212471391204748894539570819624608000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (42107823077:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_048 hdet (by decide +kernel)

theorem sheet_k17_n05_048 (hf : FiniteKK 17 4) {D_k17_n05_048 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_048)
    (hasc : D_k17_n05_048 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_048, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_048)).det = (-385139169227484000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_048) ∩ D_k17_n05_048) ≤ (42107823077:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_048 300000 z_k17_n05_048 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_048 i)) = some 22212471391204748894539570819624608000000000000000000000000 := by
    rw [←height_k17_n05_048]
    exact evaluate_k17_n05_048
  have htracks : tracks 17 D_k17_n05_048 (scaleRows 300000 z_k17_n05_048) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_048 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_048) (D := D_k17_n05_048)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_048 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 22212471391204748894539570819624608000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_048 i)) (Z := z_k17_n05_048) (D := D_k17_n05_048) (t := plan_k17_n05_048)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_048 htracks
  exact hp.trans (price_k17_n05_048 hdet)

#print axioms rows_k17_n05_048

#print axioms normalized_k17_n05_048

#print axioms height_k17_n05_048

#print axioms evaluate_k17_n05_048

#print axioms chopped_k17_n05_048

#print axioms price_k17_n05_048

#print axioms sheet_k17_n05_048

def z_k17_n05_049 : intRows 5 := ![![55142,55142,55142,67287,67287],![56400,56400,62400,62400,62400],![51420,61380,62400,62400,62400],![51420,61890,61890,62400,62400],![51420,57003,57003,62400,72174]]

def a_k17_n05_049 : digs 5 := ![5710500000000000,5710500000000000,5710500000000000,5710500000000000,5710500000000000]

def plan_k17_n05_049 : MidPlan 5 3 := (.node 0 2 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 3 4 .leaf .leaf)) (.node 0 3 (.node 1 4 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k17_n05_049 : ∀ i, ∑ j, z_k17_n05_049 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_049 : normalized (scaleRows 300000 z_k17_n05_049) :=
  normalized_of_rows (by decide) rows_k17_n05_049

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_049 : a_k17_n05_049 = fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_049 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_049 : wideNumer (10^18) plan_k17_n05_049 300000 z_k17_n05_049 a_k17_n05_049 = some 20263031345625768483898238841973536000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_049 : Chopped (scaleRows 300000 z_k17_n05_049) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_049 i))) ((20263031345625768483898238841973536000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_049]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_049

theorem price_k17_n05_049 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_049)).det = (36394474023720000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_049) * (normVol 4 * ((20263031345625768483898238841973536000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (3629845017:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_049 hdet (by decide +kernel)

theorem sheet_k17_n05_049 (hf : FiniteKK 17 4) {D_k17_n05_049 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_049)
    (hasc : D_k17_n05_049 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_049, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_049)).det = (36394474023720000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_049) ∩ D_k17_n05_049) ≤ (3629845017:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_049 300000 z_k17_n05_049 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_049 i)) = some 20263031345625768483898238841973536000000000000000000000000 := by
    rw [←height_k17_n05_049]
    exact evaluate_k17_n05_049
  have htracks : tracks 17 D_k17_n05_049 (scaleRows 300000 z_k17_n05_049) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_049 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_049) (D := D_k17_n05_049)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_049 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 20263031345625768483898238841973536000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_049 i)) (Z := z_k17_n05_049) (D := D_k17_n05_049) (t := plan_k17_n05_049)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_049 htracks
  exact hp.trans (price_k17_n05_049 hdet)

#print axioms rows_k17_n05_049

#print axioms normalized_k17_n05_049

#print axioms height_k17_n05_049

#print axioms evaluate_k17_n05_049

#print axioms chopped_k17_n05_049

#print axioms price_k17_n05_049

#print axioms sheet_k17_n05_049

def z_k17_n05_050 : intRows 5 := ![![55142,55142,55142,67287,67287],![56400,56400,62400,62400,62400],![58400,58400,58400,62400,62400],![55142,55142,55142,62400,72174],![51420,57003,57003,62400,72174]]

def a_k17_n05_050 : digs 5 := ![5710500000000000,5710500000000000,5710500000000000,5710500000000000,5710500000000000]

def plan_k17_n05_050 : MidPlan 5 3 := (.node 1 3 (.node 2 4 (.node 0 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k17_n05_050 : ∀ i, ∑ j, z_k17_n05_050 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_050 : normalized (scaleRows 300000 z_k17_n05_050) :=
  normalized_of_rows (by decide) rows_k17_n05_050

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_050 : a_k17_n05_050 = fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_050 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_050 : wideNumer (10^18) plan_k17_n05_050 300000 z_k17_n05_050 a_k17_n05_050 = some 22122956826732222259344513177771456000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_050 : Chopped (scaleRows 300000 z_k17_n05_050) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_050 i))) ((22122956826732222259344513177771456000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_050]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_050

theorem price_k17_n05_050 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_050)).det = (160004999192400000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_050) * (normVol 4 * ((22122956826732222259344513177771456000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (17423080474:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_050 hdet (by decide +kernel)

theorem sheet_k17_n05_050 (hf : FiniteKK 17 4) {D_k17_n05_050 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_050)
    (hasc : D_k17_n05_050 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_050, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_050)).det = (160004999192400000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_050) ∩ D_k17_n05_050) ≤ (17423080474:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_050 300000 z_k17_n05_050 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_050 i)) = some 22122956826732222259344513177771456000000000000000000000000 := by
    rw [←height_k17_n05_050]
    exact evaluate_k17_n05_050
  have htracks : tracks 17 D_k17_n05_050 (scaleRows 300000 z_k17_n05_050) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_050 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_050) (D := D_k17_n05_050)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_050 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 22122956826732222259344513177771456000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_050 i)) (Z := z_k17_n05_050) (D := D_k17_n05_050) (t := plan_k17_n05_050)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_050 htracks
  exact hp.trans (price_k17_n05_050 hdet)

#print axioms rows_k17_n05_050

#print axioms normalized_k17_n05_050

#print axioms height_k17_n05_050

#print axioms evaluate_k17_n05_050

#print axioms chopped_k17_n05_050

#print axioms price_k17_n05_050

#print axioms sheet_k17_n05_050

def z_k17_n05_051 : intRows 5 := ![![55142,55142,55142,67287,67287],![56400,56400,62400,62400,62400],![58400,58400,58400,62400,62400],![51420,61890,61890,62400,62400],![51420,57003,57003,62400,72174]]

def a_k17_n05_051 : digs 5 := ![5710500000000000,5710500000000000,5710500000000000,5710500000000000,5710500000000000]

def plan_k17_n05_051 : MidPlan 5 3 := (.node 0 3 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k17_n05_051 : ∀ i, ∑ j, z_k17_n05_051 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_051 : normalized (scaleRows 300000 z_k17_n05_051) :=
  normalized_of_rows (by decide) rows_k17_n05_051

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_051 : a_k17_n05_051 = fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_051 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_051 : wideNumer (10^18) plan_k17_n05_051 300000 z_k17_n05_051 a_k17_n05_051 = some 20229649720909201022397357599560224000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_051 : Chopped (scaleRows 300000 z_k17_n05_051) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_051 i))) ((20229649720909201022397357599560224000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_051]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_051

theorem price_k17_n05_051 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_051)).det = (-300063109716000000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_051) * (normVol 4 * ((20229649720909201022397357599560224000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (29877839333:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_051 hdet (by decide +kernel)

theorem sheet_k17_n05_051 (hf : FiniteKK 17 4) {D_k17_n05_051 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_051)
    (hasc : D_k17_n05_051 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_051, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_051)).det = (-300063109716000000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_051) ∩ D_k17_n05_051) ≤ (29877839333:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_051 300000 z_k17_n05_051 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_051 i)) = some 20229649720909201022397357599560224000000000000000000000000 := by
    rw [←height_k17_n05_051]
    exact evaluate_k17_n05_051
  have htracks : tracks 17 D_k17_n05_051 (scaleRows 300000 z_k17_n05_051) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_051 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_051) (D := D_k17_n05_051)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_051 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 20229649720909201022397357599560224000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_051 i)) (Z := z_k17_n05_051) (D := D_k17_n05_051) (t := plan_k17_n05_051)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_051 htracks
  exact hp.trans (price_k17_n05_051 hdet)

#print axioms rows_k17_n05_051

#print axioms normalized_k17_n05_051

#print axioms height_k17_n05_051

#print axioms evaluate_k17_n05_051

#print axioms chopped_k17_n05_051

#print axioms price_k17_n05_051

#print axioms sheet_k17_n05_051

def z_k17_n05_052 : intRows 5 := ![![55142,55142,55142,55142,79432],![56400,56400,62400,62400,62400],![51513,51513,62400,62400,72174],![51420,51606,62400,62400,72174],![51420,57003,57003,62400,72174]]

def a_k17_n05_052 : digs 5 := ![5710500000000000,5710500000000000,5710500000000000,5710500000000000,5710500000000000]

def plan_k17_n05_052 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k17_n05_052 : ∀ i, ∑ j, z_k17_n05_052 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_052 : normalized (scaleRows 300000 z_k17_n05_052) :=
  normalized_of_rows (by decide) rows_k17_n05_052

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_052 : a_k17_n05_052 = fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_052 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_052 : wideNumer (10^18) plan_k17_n05_052 300000 z_k17_n05_052 a_k17_n05_052 = some 26360356969102506636012472420321248000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_052 : Chopped (scaleRows 300000 z_k17_n05_052) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_052 i))) ((26360356969102506636012472420321248000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_052]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_052

theorem price_k17_n05_052 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_052)).det = (-10681836344499600000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_052) * (normVol 4 * ((26360356969102506636012472420321248000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (1385943181:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_052 hdet (by decide +kernel)

theorem sheet_k17_n05_052 (hf : FiniteKK 17 4) {D_k17_n05_052 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_052)
    (hasc : D_k17_n05_052 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_052, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_052)).det = (-10681836344499600000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_052) ∩ D_k17_n05_052) ≤ (1385943181:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_052 300000 z_k17_n05_052 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_052 i)) = some 26360356969102506636012472420321248000000000000000000000000 := by
    rw [←height_k17_n05_052]
    exact evaluate_k17_n05_052
  have htracks : tracks 17 D_k17_n05_052 (scaleRows 300000 z_k17_n05_052) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_052 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_052) (D := D_k17_n05_052)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_052 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 26360356969102506636012472420321248000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_052 i)) (Z := z_k17_n05_052) (D := D_k17_n05_052) (t := plan_k17_n05_052)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_052 htracks
  exact hp.trans (price_k17_n05_052 hdet)

#print axioms rows_k17_n05_052

#print axioms normalized_k17_n05_052

#print axioms height_k17_n05_052

#print axioms evaluate_k17_n05_052

#print axioms chopped_k17_n05_052

#print axioms price_k17_n05_052

#print axioms sheet_k17_n05_052

def z_k17_n05_053 : intRows 5 := ![![55142,55142,55142,55142,79432],![56400,56400,62400,62400,62400],![51513,51513,62400,62400,72174],![55142,55142,55142,62400,72174],![51420,57003,57003,62400,72174]]

def a_k17_n05_053 : digs 5 := ![5710500000000000,5710500000000000,5710500000000000,5710500000000000,5710500000000000]

def plan_k17_n05_053 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k17_n05_053 : ∀ i, ∑ j, z_k17_n05_053 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_053 : normalized (scaleRows 300000 z_k17_n05_053) :=
  normalized_of_rows (by decide) rows_k17_n05_053

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_053 : a_k17_n05_053 = fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_053 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_053 : wideNumer (10^18) plan_k17_n05_053 300000 z_k17_n05_053 a_k17_n05_053 = some 26299372589686466905689223040966976000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_053 : Chopped (scaleRows 300000 z_k17_n05_053) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_053 i))) ((26299372589686466905689223040966976000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_053]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_053

theorem price_k17_n05_053 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_053)).det = (431186494284673200000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_053) * (normVol 4 * ((26299372589686466905689223040966976000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (55816005914:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_053 hdet (by decide +kernel)

theorem sheet_k17_n05_053 (hf : FiniteKK 17 4) {D_k17_n05_053 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_053)
    (hasc : D_k17_n05_053 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_053, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_053)).det = (431186494284673200000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_053) ∩ D_k17_n05_053) ≤ (55816005914:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_053 300000 z_k17_n05_053 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_053 i)) = some 26299372589686466905689223040966976000000000000000000000000 := by
    rw [←height_k17_n05_053]
    exact evaluate_k17_n05_053
  have htracks : tracks 17 D_k17_n05_053 (scaleRows 300000 z_k17_n05_053) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_053 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_053) (D := D_k17_n05_053)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_053 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 26299372589686466905689223040966976000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_053 i)) (Z := z_k17_n05_053) (D := D_k17_n05_053) (t := plan_k17_n05_053)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_053 htracks
  exact hp.trans (price_k17_n05_053 hdet)

#print axioms rows_k17_n05_053

#print axioms normalized_k17_n05_053

#print axioms height_k17_n05_053

#print axioms evaluate_k17_n05_053

#print axioms chopped_k17_n05_053

#print axioms price_k17_n05_053

#print axioms sheet_k17_n05_053

def z_k17_n05_054 : intRows 5 := ![![55142,55142,55142,55142,79432],![56400,56400,62400,62400,62400],![51420,61380,62400,62400,62400],![51420,51606,62400,62400,72174],![51420,57003,57003,62400,72174]]

def a_k17_n05_054 : digs 5 := ![5710500000000000,5710500000000000,5710500000000000,5710500000000000,5710500000000000]

def plan_k17_n05_054 : MidPlan 5 3 := (.node 0 2 (.node 2 3 (.node 1 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k17_n05_054 : ∀ i, ∑ j, z_k17_n05_054 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_054 : normalized (scaleRows 300000 z_k17_n05_054) :=
  normalized_of_rows (by decide) rows_k17_n05_054

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_054 : a_k17_n05_054 = fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_054 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_054 : wideNumer (10^18) plan_k17_n05_054 300000 z_k17_n05_054 a_k17_n05_054 = some 24047698102707657560586864034127616000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_054 : Chopped (scaleRows 300000 z_k17_n05_054) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_054 i))) ((24047698102707657560586864034127616000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_054]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_054

theorem price_k17_n05_054 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_054)).det = (571995107479656000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_054) * (normVol 4 * ((24047698102707657560586864034127616000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (67703955743:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_054 hdet (by decide +kernel)

theorem sheet_k17_n05_054 (hf : FiniteKK 17 4) {D_k17_n05_054 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_054)
    (hasc : D_k17_n05_054 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_054, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_054)).det = (571995107479656000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_054) ∩ D_k17_n05_054) ≤ (67703955743:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_054 300000 z_k17_n05_054 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_054 i)) = some 24047698102707657560586864034127616000000000000000000000000 := by
    rw [←height_k17_n05_054]
    exact evaluate_k17_n05_054
  have htracks : tracks 17 D_k17_n05_054 (scaleRows 300000 z_k17_n05_054) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_054 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_054) (D := D_k17_n05_054)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_054 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 24047698102707657560586864034127616000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_054 i)) (Z := z_k17_n05_054) (D := D_k17_n05_054) (t := plan_k17_n05_054)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_054 htracks
  exact hp.trans (price_k17_n05_054 hdet)

#print axioms rows_k17_n05_054

#print axioms normalized_k17_n05_054

#print axioms height_k17_n05_054

#print axioms evaluate_k17_n05_054

#print axioms chopped_k17_n05_054

#print axioms price_k17_n05_054

#print axioms sheet_k17_n05_054

def z_k17_n05_055 : intRows 5 := ![![55142,55142,55142,55142,79432],![56400,56400,62400,62400,62400],![51420,61380,62400,62400,62400],![51420,61890,61890,62400,62400],![51420,57003,57003,62400,72174]]

def a_k17_n05_055 : digs 5 := ![5710500000000000,5710500000000000,5710500000000000,5710500000000000,5710500000000000]

def plan_k17_n05_055 : MidPlan 5 3 := (.node 0 2 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k17_n05_055 : ∀ i, ∑ j, z_k17_n05_055 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_055 : normalized (scaleRows 300000 z_k17_n05_055) :=
  normalized_of_rows (by decide) rows_k17_n05_055

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_055 : a_k17_n05_055 = fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_055 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_055 : wideNumer (10^18) plan_k17_n05_055 300000 z_k17_n05_055 a_k17_n05_055 = some 21970309935016604948670655062528384000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_055 : Chopped (scaleRows 300000 z_k17_n05_055) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_055 i))) ((21970309935016604948670655062528384000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_055]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_055

theorem price_k17_n05_055 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_055)).det = (-54051788922480000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_055) * (normVol 4 * ((21970309935016604948670655062528384000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (5845134036:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_055 hdet (by decide +kernel)

theorem sheet_k17_n05_055 (hf : FiniteKK 17 4) {D_k17_n05_055 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_055)
    (hasc : D_k17_n05_055 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_055, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_055)).det = (-54051788922480000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_055) ∩ D_k17_n05_055) ≤ (5845134036:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_055 300000 z_k17_n05_055 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_055 i)) = some 21970309935016604948670655062528384000000000000000000000000 := by
    rw [←height_k17_n05_055]
    exact evaluate_k17_n05_055
  have htracks : tracks 17 D_k17_n05_055 (scaleRows 300000 z_k17_n05_055) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_055 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_055) (D := D_k17_n05_055)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_055 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 21970309935016604948670655062528384000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_055 i)) (Z := z_k17_n05_055) (D := D_k17_n05_055) (t := plan_k17_n05_055)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_055 htracks
  exact hp.trans (price_k17_n05_055 hdet)

#print axioms rows_k17_n05_055

#print axioms normalized_k17_n05_055

#print axioms height_k17_n05_055

#print axioms evaluate_k17_n05_055

#print axioms chopped_k17_n05_055

#print axioms price_k17_n05_055

#print axioms sheet_k17_n05_055

def z_k17_n05_056 : intRows 5 := ![![55142,55142,55142,55142,79432],![56400,56400,62400,62400,62400],![58400,58400,58400,62400,62400],![55142,55142,55142,62400,72174],![51420,57003,57003,62400,72174]]

def a_k17_n05_056 : digs 5 := ![5710500000000000,5710500000000000,5710500000000000,5710500000000000,5710500000000000]

def plan_k17_n05_056 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k17_n05_056 : ∀ i, ∑ j, z_k17_n05_056 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_056 : normalized (scaleRows 300000 z_k17_n05_056) :=
  normalized_of_rows (by decide) rows_k17_n05_056

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_056 : a_k17_n05_056 = fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_056 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_056 : wideNumer (10^18) plan_k17_n05_056 300000 z_k17_n05_056 a_k17_n05_056 = some 23954071354363204614498145010557824000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_056 : Chopped (scaleRows 300000 z_k17_n05_056) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_056 i))) ((23954071354363204614498145010557824000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_056]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_056

theorem price_k17_n05_056 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_056)).det = (-237633780261600000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_056) * (normVol 4 * ((23954071354363204614498145010557824000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (28017909908:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_056 hdet (by decide +kernel)

theorem sheet_k17_n05_056 (hf : FiniteKK 17 4) {D_k17_n05_056 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_056)
    (hasc : D_k17_n05_056 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_056, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_056)).det = (-237633780261600000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_056) ∩ D_k17_n05_056) ≤ (28017909908:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_056 300000 z_k17_n05_056 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_056 i)) = some 23954071354363204614498145010557824000000000000000000000000 := by
    rw [←height_k17_n05_056]
    exact evaluate_k17_n05_056
  have htracks : tracks 17 D_k17_n05_056 (scaleRows 300000 z_k17_n05_056) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_056 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_056) (D := D_k17_n05_056)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_056 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 23954071354363204614498145010557824000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_056 i)) (Z := z_k17_n05_056) (D := D_k17_n05_056) (t := plan_k17_n05_056)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_056 htracks
  exact hp.trans (price_k17_n05_056 hdet)

#print axioms rows_k17_n05_056

#print axioms normalized_k17_n05_056

#print axioms height_k17_n05_056

#print axioms evaluate_k17_n05_056

#print axioms chopped_k17_n05_056

#print axioms price_k17_n05_056

#print axioms sheet_k17_n05_056

def z_k17_n05_057 : intRows 5 := ![![55142,55142,55142,55142,79432],![56400,56400,62400,62400,62400],![58400,58400,58400,62400,62400],![51420,61890,61890,62400,62400],![51420,57003,57003,62400,72174]]

def a_k17_n05_057 : digs 5 := ![5710500000000000,5710500000000000,5710500000000000,5710500000000000,5710500000000000]

def plan_k17_n05_057 : MidPlan 5 3 := (.node 0 3 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k17_n05_057 : ∀ i, ∑ j, z_k17_n05_057 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_057 : normalized (scaleRows 300000 z_k17_n05_057) :=
  normalized_of_rows (by decide) rows_k17_n05_057

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_057 : a_k17_n05_057 = fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_057 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_057 : wideNumer (10^18) plan_k17_n05_057 300000 z_k17_n05_057 a_k17_n05_057 = some 21932527950210780383025576024677376000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_057 : Chopped (scaleRows 300000 z_k17_n05_057) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_057 i))) ((21932527950210780383025576024677376000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_057]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_057

theorem price_k17_n05_057 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_057)).det = (445643145144000000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_057) * (normVol 4 * ((21932527950210780383025576024677376000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (48108757535:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_057 hdet (by decide +kernel)

theorem sheet_k17_n05_057 (hf : FiniteKK 17 4) {D_k17_n05_057 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_057)
    (hasc : D_k17_n05_057 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_057, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_057)).det = (445643145144000000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_057) ∩ D_k17_n05_057) ≤ (48108757535:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_057 300000 z_k17_n05_057 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_057 i)) = some 21932527950210780383025576024677376000000000000000000000000 := by
    rw [←height_k17_n05_057]
    exact evaluate_k17_n05_057
  have htracks : tracks 17 D_k17_n05_057 (scaleRows 300000 z_k17_n05_057) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_057 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_057) (D := D_k17_n05_057)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_057 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 21932527950210780383025576024677376000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_057 i)) (Z := z_k17_n05_057) (D := D_k17_n05_057) (t := plan_k17_n05_057)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_057 htracks
  exact hp.trans (price_k17_n05_057 hdet)

#print axioms rows_k17_n05_057

#print axioms normalized_k17_n05_057

#print axioms height_k17_n05_057

#print axioms evaluate_k17_n05_057

#print axioms chopped_k17_n05_057

#print axioms price_k17_n05_057

#print axioms sheet_k17_n05_057

def z_k17_n05_058 : intRows 5 := ![![55142,55142,55142,55142,79432],![51420,57003,57003,57003,77571],![51420,61380,62400,62400,62400],![51420,51606,62400,62400,72174],![51420,57003,57003,62400,72174]]

def a_k17_n05_058 : digs 5 := ![5710500000000000,5710500000000000,5710500000000000,5710500000000000,5710500000000000]

def plan_k17_n05_058 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k17_n05_058 : ∀ i, ∑ j, z_k17_n05_058 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_058 : normalized (scaleRows 300000 z_k17_n05_058) :=
  normalized_of_rows (by decide) rows_k17_n05_058

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_058 : a_k17_n05_058 = fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_058 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_058 : wideNumer (10^18) plan_k17_n05_058 300000 z_k17_n05_058 a_k17_n05_058 = some 27965317753228154141785499216069760000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_058 : Chopped (scaleRows 300000 z_k17_n05_058) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_058 i))) ((27965317753228154141785499216069760000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_058]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_058

theorem price_k17_n05_058 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_058)).det = (-317888483358675600000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_058) * (normVol 4 * ((27965317753228154141785499216069760000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (43756519659:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_058 hdet (by decide +kernel)

theorem sheet_k17_n05_058 (hf : FiniteKK 17 4) {D_k17_n05_058 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_058)
    (hasc : D_k17_n05_058 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_058, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_058)).det = (-317888483358675600000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_058) ∩ D_k17_n05_058) ≤ (43756519659:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_058 300000 z_k17_n05_058 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_058 i)) = some 27965317753228154141785499216069760000000000000000000000000 := by
    rw [←height_k17_n05_058]
    exact evaluate_k17_n05_058
  have htracks : tracks 17 D_k17_n05_058 (scaleRows 300000 z_k17_n05_058) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_058 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_058) (D := D_k17_n05_058)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_058 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 27965317753228154141785499216069760000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_058 i)) (Z := z_k17_n05_058) (D := D_k17_n05_058) (t := plan_k17_n05_058)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_058 htracks
  exact hp.trans (price_k17_n05_058 hdet)

#print axioms rows_k17_n05_058

#print axioms normalized_k17_n05_058

#print axioms height_k17_n05_058

#print axioms evaluate_k17_n05_058

#print axioms chopped_k17_n05_058

#print axioms price_k17_n05_058

#print axioms sheet_k17_n05_058

def z_k17_n05_059 : intRows 5 := ![![55142,55142,55142,55142,79432],![51420,57003,57003,57003,77571],![51420,61380,62400,62400,62400],![51420,61890,61890,62400,62400],![51420,57003,57003,62400,72174]]

def a_k17_n05_059 : digs 5 := ![5710500000000000,5710500000000000,5710500000000000,5710500000000000,5710500000000000]

def plan_k17_n05_059 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k17_n05_059 : ∀ i, ∑ j, z_k17_n05_059 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_059 : normalized (scaleRows 300000 z_k17_n05_059) :=
  normalized_of_rows (by decide) rows_k17_n05_059

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_059 : a_k17_n05_059 = fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_059 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_059 : wideNumer (10^18) plan_k17_n05_059 300000 z_k17_n05_059 a_k17_n05_059 = some 25530168586405237806731614853300928000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_059 : Chopped (scaleRows 300000 z_k17_n05_059) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_059 i))) ((25530168586405237806731614853300928000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_059]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_059

theorem price_k17_n05_059 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_059)).det = (30039489811548000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_059) * (normVol 4 * ((25530168586405237806731614853300928000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (3774804411:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_059 hdet (by decide +kernel)

theorem sheet_k17_n05_059 (hf : FiniteKK 17 4) {D_k17_n05_059 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_059)
    (hasc : D_k17_n05_059 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_059, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_059)).det = (30039489811548000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_059) ∩ D_k17_n05_059) ≤ (3774804411:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_059 300000 z_k17_n05_059 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_059 i)) = some 25530168586405237806731614853300928000000000000000000000000 := by
    rw [←height_k17_n05_059]
    exact evaluate_k17_n05_059
  have htracks : tracks 17 D_k17_n05_059 (scaleRows 300000 z_k17_n05_059) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_059 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_059) (D := D_k17_n05_059)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_059 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 25530168586405237806731614853300928000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_059 i)) (Z := z_k17_n05_059) (D := D_k17_n05_059) (t := plan_k17_n05_059)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_059 htracks
  exact hp.trans (price_k17_n05_059 hdet)

#print axioms rows_k17_n05_059

#print axioms normalized_k17_n05_059

#print axioms height_k17_n05_059

#print axioms evaluate_k17_n05_059

#print axioms chopped_k17_n05_059

#print axioms price_k17_n05_059

#print axioms sheet_k17_n05_059

def z_k17_n05_060 : intRows 5 := ![![55142,55142,55142,55142,79432],![51420,57003,57003,57003,77571],![51420,61380,62400,62400,62400],![51420,61890,61890,62400,62400],![51420,62060,62060,62060,62400]]

def a_k17_n05_060 : digs 5 := ![5710500000000000,5710500000000000,5710500000000000,5710500000000000,5710500000000000]

def plan_k17_n05_060 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k17_n05_060 : ∀ i, ∑ j, z_k17_n05_060 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_060 : normalized (scaleRows 300000 z_k17_n05_060) :=
  normalized_of_rows (by decide) rows_k17_n05_060

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_060 : a_k17_n05_060 = fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_060 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_060 : wideNumer (10^18) plan_k17_n05_060 300000 z_k17_n05_060 a_k17_n05_060 = some 23493149329975530795808494033393216000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_060 : Chopped (scaleRows 300000 z_k17_n05_060) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_060 i))) ((23493149329975530795808494033393216000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_060]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_060

theorem price_k17_n05_060 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_060)).det = (-2937385353240000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_060) * (normVol 4 * ((23493149329975530795808494033393216000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (339664676:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_060 hdet (by decide +kernel)

theorem sheet_k17_n05_060 (hf : FiniteKK 17 4) {D_k17_n05_060 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_060)
    (hasc : D_k17_n05_060 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_060, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_060)).det = (-2937385353240000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_060) ∩ D_k17_n05_060) ≤ (339664676:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_060 300000 z_k17_n05_060 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_060 i)) = some 23493149329975530795808494033393216000000000000000000000000 := by
    rw [←height_k17_n05_060]
    exact evaluate_k17_n05_060
  have htracks : tracks 17 D_k17_n05_060 (scaleRows 300000 z_k17_n05_060) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_060 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_060) (D := D_k17_n05_060)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_060 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 23493149329975530795808494033393216000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 300000 (z_k17_n05_060 i)) (Z := z_k17_n05_060) (D := D_k17_n05_060) (t := plan_k17_n05_060)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_060 htracks
  exact hp.trans (price_k17_n05_060 hdet)

#print axioms rows_k17_n05_060

#print axioms normalized_k17_n05_060

#print axioms height_k17_n05_060

#print axioms evaluate_k17_n05_060

#print axioms chopped_k17_n05_060

#print axioms price_k17_n05_060

#print axioms sheet_k17_n05_060

def z_k17_n05_061 : intRows 5 := ![![27571,27571,27571,27571,39716],![28200,28200,31200,31200,31200],![25710,30690,31200,31200,31200],![25710,30945,30945,31200,31200],![25710,31030,31030,31030,31200]]

def a_k17_n05_061 : digs 5 := ![2855250000000000,2855250000000000,2855250000000000,2855250000000000,2855250000000000]

def plan_k17_n05_061 : MidPlan 5 3 := (.node 0 2 (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 3 (.node 0 1 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k17_n05_061 : ∀ i, ∑ j, z_k17_n05_061 i j = 150000 := by
  decide +kernel

theorem normalized_k17_n05_061 : normalized (scaleRows 150000 z_k17_n05_061) :=
  normalized_of_rows (by decide) rows_k17_n05_061

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_061 : a_k17_n05_061 = fun i => ExtD.bitHeight 17 18290559 0 0 150000 (z_k17_n05_061 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_061 : wideNumer (10^18) plan_k17_n05_061 150000 z_k17_n05_061 a_k17_n05_061 = some 5034189272231964543156680870071872000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_061 : Chopped (scaleRows 150000 z_k17_n05_061) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 150000 (z_k17_n05_061 i))) ((5034189272231964543156680870071872000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k17_n05_061]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_061

theorem price_k17_n05_061 (hdet : (fullMatrix (scaleRows 150000 z_k17_n05_061)).det = (137884472100000000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k17_n05_061) * (normVol 4 * ((5034189272231964543156680870071872000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (437323776:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_061 hdet (by decide +kernel)

theorem sheet_k17_n05_061 (hf : FiniteKK 17 4) {D_k17_n05_061 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_061)
    (hasc : D_k17_n05_061 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_061, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 150000 z_k17_n05_061)).det = (137884472100000000:ℤ) / (150000^5:ℤ)) :
    sheet 17 (shell (scaleRows 150000 z_k17_n05_061) ∩ D_k17_n05_061) ≤ (437323776:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_061 150000 z_k17_n05_061 (fun i => ExtD.bitHeight 17 18290559 0 0 150000 (z_k17_n05_061 i)) = some 5034189272231964543156680870071872000000000000000000000000 := by
    rw [←height_k17_n05_061]
    exact evaluate_k17_n05_061
  have htracks : tracks 17 D_k17_n05_061 (scaleRows 150000 z_k17_n05_061) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 150000 (z_k17_n05_061 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 150000) (Z := z_k17_n05_061) (D := D_k17_n05_061)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_061 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 5034189272231964543156680870071872000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 150000 (z_k17_n05_061 i)) (Z := z_k17_n05_061) (D := D_k17_n05_061) (t := plan_k17_n05_061)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_061 htracks
  exact hp.trans (price_k17_n05_061 hdet)

#print axioms rows_k17_n05_061

#print axioms normalized_k17_n05_061

#print axioms height_k17_n05_061

#print axioms evaluate_k17_n05_061

#print axioms chopped_k17_n05_061

#print axioms price_k17_n05_061

#print axioms sheet_k17_n05_061

def z_k17_n05_062 : intRows 5 := ![![27571,27571,27571,27571,39716],![28200,28200,31200,31200,31200],![29200,29200,29200,31200,31200],![25710,30945,30945,31200,31200],![25710,31030,31030,31030,31200]]

def a_k17_n05_062 : digs 5 := ![2855250000000000,2855250000000000,2855250000000000,2855250000000000,2855250000000000]

def plan_k17_n05_062 : MidPlan 5 3 := (.node 0 3 (.node 0 1 (.node 2 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 4 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k17_n05_062 : ∀ i, ∑ j, z_k17_n05_062 i j = 150000 := by
  decide +kernel

theorem normalized_k17_n05_062 : normalized (scaleRows 150000 z_k17_n05_062) :=
  normalized_of_rows (by decide) rows_k17_n05_062

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_062 : a_k17_n05_062 = fun i => ExtD.bitHeight 17 18290559 0 0 150000 (z_k17_n05_062 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_062 : wideNumer (10^18) plan_k17_n05_062 150000 z_k17_n05_062 a_k17_n05_062 = some 5024405834693471909871488675386368000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_062 : Chopped (scaleRows 150000 z_k17_n05_062) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 150000 (z_k17_n05_062 i))) ((5024405834693471909871488675386368000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k17_n05_062]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_062

theorem price_k17_n05_062 (hdet : (fullMatrix (scaleRows 150000 z_k17_n05_062)).det = (-1136822130000000000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k17_n05_062) * (normVol 4 * ((5024405834693471909871488675386368000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (3598615274:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_062 hdet (by decide +kernel)

theorem sheet_k17_n05_062 (hf : FiniteKK 17 4) {D_k17_n05_062 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_062)
    (hasc : D_k17_n05_062 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_062, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 150000 z_k17_n05_062)).det = (-1136822130000000000:ℤ) / (150000^5:ℤ)) :
    sheet 17 (shell (scaleRows 150000 z_k17_n05_062) ∩ D_k17_n05_062) ≤ (3598615274:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_062 150000 z_k17_n05_062 (fun i => ExtD.bitHeight 17 18290559 0 0 150000 (z_k17_n05_062 i)) = some 5024405834693471909871488675386368000000000000000000000000 := by
    rw [←height_k17_n05_062]
    exact evaluate_k17_n05_062
  have htracks : tracks 17 D_k17_n05_062 (scaleRows 150000 z_k17_n05_062) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 150000 (z_k17_n05_062 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 150000) (Z := z_k17_n05_062) (D := D_k17_n05_062)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_062 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 5024405834693471909871488675386368000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 150000 (z_k17_n05_062 i)) (Z := z_k17_n05_062) (D := D_k17_n05_062) (t := plan_k17_n05_062)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_062 htracks
  exact hp.trans (price_k17_n05_062 hdet)

#print axioms rows_k17_n05_062

#print axioms normalized_k17_n05_062

#print axioms height_k17_n05_062

#print axioms evaluate_k17_n05_062

#print axioms chopped_k17_n05_062

#print axioms price_k17_n05_062

#print axioms sheet_k17_n05_062

def z_k17_n05_063 : intRows 5 := ![![27571,27571,27571,27571,39716],![28200,28200,31200,31200,31200],![29200,29200,29200,31200,31200],![29700,29700,29700,29700,31200],![25710,31030,31030,31030,31200]]

def a_k17_n05_063 : digs 5 := ![2855250000000000,2855250000000000,2855250000000000,2855250000000000,2855250000000000]

def plan_k17_n05_063 : MidPlan 5 3 := (.node 0 4 (.node 0 1 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k17_n05_063 : ∀ i, ∑ j, z_k17_n05_063 i j = 150000 := by
  decide +kernel

theorem normalized_k17_n05_063 : normalized (scaleRows 150000 z_k17_n05_063) :=
  normalized_of_rows (by decide) rows_k17_n05_063

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_063 : a_k17_n05_063 = fun i => ExtD.bitHeight 17 18290559 0 0 150000 (z_k17_n05_063 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_063 : wideNumer (10^18) plan_k17_n05_063 150000 z_k17_n05_063 a_k17_n05_063 = some 5013935528758215699913699208720112000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_063 : Chopped (scaleRows 150000 z_k17_n05_063) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 150000 (z_k17_n05_063 i))) ((5013935528758215699913699208720112000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k17_n05_063]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_063

theorem price_k17_n05_063 (hdet : (fullMatrix (scaleRows 150000 z_k17_n05_063)).det = (10193652000000000000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k17_n05_063) * (normVol 4 * ((5013935528758215699913699208720112000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (32200805593:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_063 hdet (by decide +kernel)

theorem sheet_k17_n05_063 (hf : FiniteKK 17 4) {D_k17_n05_063 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_063)
    (hasc : D_k17_n05_063 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_063, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 150000 z_k17_n05_063)).det = (10193652000000000000:ℤ) / (150000^5:ℤ)) :
    sheet 17 (shell (scaleRows 150000 z_k17_n05_063) ∩ D_k17_n05_063) ≤ (32200805593:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_063 150000 z_k17_n05_063 (fun i => ExtD.bitHeight 17 18290559 0 0 150000 (z_k17_n05_063 i)) = some 5013935528758215699913699208720112000000000000000000000000 := by
    rw [←height_k17_n05_063]
    exact evaluate_k17_n05_063
  have htracks : tracks 17 D_k17_n05_063 (scaleRows 150000 z_k17_n05_063) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 150000 (z_k17_n05_063 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 150000) (Z := z_k17_n05_063) (D := D_k17_n05_063)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_063 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 5013935528758215699913699208720112000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 150000 (z_k17_n05_063 i)) (Z := z_k17_n05_063) (D := D_k17_n05_063) (t := plan_k17_n05_063)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_063 htracks
  exact hp.trans (price_k17_n05_063 hdet)

#print axioms rows_k17_n05_063

#print axioms normalized_k17_n05_063

#print axioms height_k17_n05_063

#print axioms evaluate_k17_n05_063

#print axioms chopped_k17_n05_063

#print axioms price_k17_n05_063

#print axioms sheet_k17_n05_063

def z_k17_n05_064 : intRows 5 := ![![12000,12000,12000,12000,12000],![10284,12429,12429,12429,12429],![10284,12276,12480,12480,12480],![10284,12378,12378,12480,12480],![10284,12412,12412,12412,12480]]

def a_k17_n05_064 : digs 5 := ![1142100000000000,1142100000000000,1142100000000000,1142100000000000,1142100000000000]

def plan_k17_n05_064 : MidPlan 5 3 := (.node 0 2 (.node 0 1 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 3 (.node 1 2 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k17_n05_064 : ∀ i, ∑ j, z_k17_n05_064 i j = 60000 := by
  decide +kernel

theorem normalized_k17_n05_064 : normalized (scaleRows 60000 z_k17_n05_064) :=
  normalized_of_rows (by decide) rows_k17_n05_064

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_064 : a_k17_n05_064 = fun i => ExtD.bitHeight 17 18290559 0 0 60000 (z_k17_n05_064 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_064 : wideNumer (10^18) plan_k17_n05_064 60000 z_k17_n05_064 a_k17_n05_064 = some 676878154844781493911503961578177280000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_064 : Chopped (scaleRows 60000 z_k17_n05_064) (scaleVec 360000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 60000 (z_k17_n05_064 i))) ((676878154844781493911503961578177280000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 360000000000000) := by
  rw [←height_k17_n05_064]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_064

theorem price_k17_n05_064 (hdet : (fullMatrix (scaleRows 60000 z_k17_n05_064)).det = (36420658560000:ℤ) / (60000^5:ℤ)) :
    jac (scaleRows 60000 z_k17_n05_064) * (normVol 4 * ((676878154844781493911503961578177280000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 360000000000000)) ≤
      (9479743:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_064 hdet (by decide +kernel)

theorem sheet_k17_n05_064 (hf : FiniteKK 17 4) {D_k17_n05_064 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_064)
    (hasc : D_k17_n05_064 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_064, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 60000 z_k17_n05_064)).det = (36420658560000:ℤ) / (60000^5:ℤ)) :
    sheet 17 (shell (scaleRows 60000 z_k17_n05_064) ∩ D_k17_n05_064) ≤ (9479743:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_064 60000 z_k17_n05_064 (fun i => ExtD.bitHeight 17 18290559 0 0 60000 (z_k17_n05_064 i)) = some 676878154844781493911503961578177280000000000000000000000 := by
    rw [←height_k17_n05_064]
    exact evaluate_k17_n05_064
  have htracks : tracks 17 D_k17_n05_064 (scaleRows 60000 z_k17_n05_064) (scaleVec 360000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 60000 (z_k17_n05_064 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 60000) (Z := z_k17_n05_064) (D := D_k17_n05_064)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_064 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 60000) (e := 360000000000000)
    (c := 676878154844781493911503961578177280000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 60000 (z_k17_n05_064 i)) (Z := z_k17_n05_064) (D := D_k17_n05_064) (t := plan_k17_n05_064)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_064 htracks
  exact hp.trans (price_k17_n05_064 hdet)

#print axioms rows_k17_n05_064

#print axioms normalized_k17_n05_064

#print axioms height_k17_n05_064

#print axioms evaluate_k17_n05_064

#print axioms chopped_k17_n05_064

#print axioms price_k17_n05_064

#print axioms sheet_k17_n05_064

def z_k17_n05_065 : intRows 5 := ![![6000,6000,6000,6000,6000],![5640,5640,6240,6240,6240],![5142,6138,6240,6240,6240],![5142,6189,6189,6240,6240],![5142,6206,6206,6206,6240]]

def a_k17_n05_065 : digs 5 := ![571050000000000,571050000000000,571050000000000,571050000000000,571050000000000]

def plan_k17_n05_065 : MidPlan 5 3 := (.node 0 2 (.node 1 4 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k17_n05_065 : ∀ i, ∑ j, z_k17_n05_065 i j = 30000 := by
  decide +kernel

theorem normalized_k17_n05_065 : normalized (scaleRows 30000 z_k17_n05_065) :=
  normalized_of_rows (by decide) rows_k17_n05_065

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_065 : a_k17_n05_065 = fun i => ExtD.bitHeight 17 18290559 0 0 30000 (z_k17_n05_065 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_065 : wideNumer (10^18) plan_k17_n05_065 30000 z_k17_n05_065 a_k17_n05_065 = some 168910208333937680376722921744486400000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_065 : Chopped (scaleRows 30000 z_k17_n05_065) (scaleVec 180000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 30000 (z_k17_n05_065 i))) ((168910208333937680376722921744486400000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 180000000000000) := by
  rw [←height_k17_n05_065]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_065

theorem price_k17_n05_065 (hdet : (fullMatrix (scaleRows 30000 z_k17_n05_065)).det = (-6217430400000:ℤ) / (30000^5:ℤ)) :
    jac (scaleRows 30000 z_k17_n05_065) * (normVol 4 * ((168910208333937680376722921744486400000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 180000000000000)) ≤
      (51691014:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_065 hdet (by decide +kernel)

theorem sheet_k17_n05_065 (hf : FiniteKK 17 4) {D_k17_n05_065 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_065)
    (hasc : D_k17_n05_065 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_065, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 30000 z_k17_n05_065)).det = (-6217430400000:ℤ) / (30000^5:ℤ)) :
    sheet 17 (shell (scaleRows 30000 z_k17_n05_065) ∩ D_k17_n05_065) ≤ (51691014:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_065 30000 z_k17_n05_065 (fun i => ExtD.bitHeight 17 18290559 0 0 30000 (z_k17_n05_065 i)) = some 168910208333937680376722921744486400000000000000000000000 := by
    rw [←height_k17_n05_065]
    exact evaluate_k17_n05_065
  have htracks : tracks 17 D_k17_n05_065 (scaleRows 30000 z_k17_n05_065) (scaleVec 180000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 30000 (z_k17_n05_065 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 30000) (Z := z_k17_n05_065) (D := D_k17_n05_065)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_065 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 30000) (e := 180000000000000)
    (c := 168910208333937680376722921744486400000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 30000 (z_k17_n05_065 i)) (Z := z_k17_n05_065) (D := D_k17_n05_065) (t := plan_k17_n05_065)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_065 htracks
  exact hp.trans (price_k17_n05_065 hdet)

#print axioms rows_k17_n05_065

#print axioms normalized_k17_n05_065

#print axioms height_k17_n05_065

#print axioms evaluate_k17_n05_065

#print axioms chopped_k17_n05_065

#print axioms price_k17_n05_065

#print axioms sheet_k17_n05_065

def z_k17_n05_066 : intRows 5 := ![![6000,6000,6000,6000,6000],![5640,5640,6240,6240,6240],![5840,5840,5840,6240,6240],![5142,6189,6189,6240,6240],![5142,6206,6206,6206,6240]]

def a_k17_n05_066 : digs 5 := ![571050000000000,571050000000000,571050000000000,571050000000000,571050000000000]

def plan_k17_n05_066 : MidPlan 5 3 := (.node 0 3 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k17_n05_066 : ∀ i, ∑ j, z_k17_n05_066 i j = 30000 := by
  decide +kernel

theorem normalized_k17_n05_066 : normalized (scaleRows 30000 z_k17_n05_066) :=
  normalized_of_rows (by decide) rows_k17_n05_066

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_066 : a_k17_n05_066 = fun i => ExtD.bitHeight 17 18290559 0 0 30000 (z_k17_n05_066 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_066 : wideNumer (10^18) plan_k17_n05_066 30000 z_k17_n05_066 a_k17_n05_066 = some 168512193504506480577901099493996160000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_066 : Chopped (scaleRows 30000 z_k17_n05_066) (scaleVec 180000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 30000 (z_k17_n05_066 i))) ((168512193504506480577901099493996160000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 180000000000000) := by
  rw [←height_k17_n05_066]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_066

theorem price_k17_n05_066 (hdet : (fullMatrix (scaleRows 30000 z_k17_n05_066)).det = (51261120000000:ℤ) / (30000^5:ℤ)) :
    jac (scaleRows 30000 z_k17_n05_066) * (normVol 4 * ((168512193504506480577901099493996160000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 180000000000000)) ≤
      (425174923:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_066 hdet (by decide +kernel)

theorem sheet_k17_n05_066 (hf : FiniteKK 17 4) {D_k17_n05_066 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_066)
    (hasc : D_k17_n05_066 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_066, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 30000 z_k17_n05_066)).det = (51261120000000:ℤ) / (30000^5:ℤ)) :
    sheet 17 (shell (scaleRows 30000 z_k17_n05_066) ∩ D_k17_n05_066) ≤ (425174923:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_066 30000 z_k17_n05_066 (fun i => ExtD.bitHeight 17 18290559 0 0 30000 (z_k17_n05_066 i)) = some 168512193504506480577901099493996160000000000000000000000 := by
    rw [←height_k17_n05_066]
    exact evaluate_k17_n05_066
  have htracks : tracks 17 D_k17_n05_066 (scaleRows 30000 z_k17_n05_066) (scaleVec 180000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 30000 (z_k17_n05_066 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 30000) (Z := z_k17_n05_066) (D := D_k17_n05_066)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_066 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 30000) (e := 180000000000000)
    (c := 168512193504506480577901099493996160000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 30000 (z_k17_n05_066 i)) (Z := z_k17_n05_066) (D := D_k17_n05_066) (t := plan_k17_n05_066)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_066 htracks
  exact hp.trans (price_k17_n05_066 hdet)

#print axioms rows_k17_n05_066

#print axioms normalized_k17_n05_066

#print axioms height_k17_n05_066

#print axioms evaluate_k17_n05_066

#print axioms chopped_k17_n05_066

#print axioms price_k17_n05_066

#print axioms sheet_k17_n05_066

def z_k17_n05_067 : intRows 5 := ![![3000,3000,3000,3000,3000],![2820,2820,3120,3120,3120],![2920,2920,2920,3120,3120],![2970,2970,2970,2970,3120],![2571,3103,3103,3103,3120]]

def a_k17_n05_067 : digs 5 := ![285525000000000,285525000000000,285525000000000,285525000000000,285525000000000]

def plan_k17_n05_067 : MidPlan 5 3 := (.node 0 4 (.node 3 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 2 4 .leaf .leaf)))

theorem rows_k17_n05_067 : ∀ i, ∑ j, z_k17_n05_067 i j = 15000 := by
  decide +kernel

theorem normalized_k17_n05_067 : normalized (scaleRows 15000 z_k17_n05_067) :=
  normalized_of_rows (by decide) rows_k17_n05_067

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_067 : a_k17_n05_067 = fun i => ExtD.bitHeight 17 18290559 0 0 15000 (z_k17_n05_067 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_067 : wideNumer (10^18) plan_k17_n05_067 15000 z_k17_n05_067 a_k17_n05_067 = some 42033477579911293183982306785725840000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_067 : Chopped (scaleRows 15000 z_k17_n05_067) (scaleVec 90000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 15000 (z_k17_n05_067 i))) ((42033477579911293183982306785725840000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 90000000000000) := by
  rw [←height_k17_n05_067]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_067

theorem price_k17_n05_067 (hdet : (fullMatrix (scaleRows 15000 z_k17_n05_067)).det = (-14364000000000:ℤ) / (15000^5:ℤ)) :
    jac (scaleRows 15000 z_k17_n05_067) * (normVol 4 * ((42033477579911293183982306785725840000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 90000000000000)) ≤
      (3803898387:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_067 hdet (by decide +kernel)

theorem sheet_k17_n05_067 (hf : FiniteKK 17 4) {D_k17_n05_067 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_067)
    (hasc : D_k17_n05_067 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_067, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 15000 z_k17_n05_067)).det = (-14364000000000:ℤ) / (15000^5:ℤ)) :
    sheet 17 (shell (scaleRows 15000 z_k17_n05_067) ∩ D_k17_n05_067) ≤ (3803898387:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_067 15000 z_k17_n05_067 (fun i => ExtD.bitHeight 17 18290559 0 0 15000 (z_k17_n05_067 i)) = some 42033477579911293183982306785725840000000000000000000000 := by
    rw [←height_k17_n05_067]
    exact evaluate_k17_n05_067
  have htracks : tracks 17 D_k17_n05_067 (scaleRows 15000 z_k17_n05_067) (scaleVec 90000000000000 (fun i => ExtD.bitHeight 17 18290559 0 0 15000 (z_k17_n05_067 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 15000) (Z := z_k17_n05_067) (D := D_k17_n05_067)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_067 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 15000) (e := 90000000000000)
    (c := 42033477579911293183982306785725840000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 0 0 15000 (z_k17_n05_067 i)) (Z := z_k17_n05_067) (D := D_k17_n05_067) (t := plan_k17_n05_067)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_067 htracks
  exact hp.trans (price_k17_n05_067 hdet)

#print axioms rows_k17_n05_067

#print axioms normalized_k17_n05_067

#print axioms height_k17_n05_067

#print axioms evaluate_k17_n05_067

#print axioms chopped_k17_n05_067

#print axioms price_k17_n05_067

#print axioms sheet_k17_n05_067

def z_k17_n05_068 : intRows 5 := ![![10284,22429,22429,22429,22429],![16800,20800,20800,20800,20800],![13542,20800,20800,22429,22429],![13542,20800,20800,20800,24058],![11913,20800,22429,22429,22429]]

def a_k17_n05_068 : digs 5 := ![582300000000000,582300000000000,582300000000000,582300000000000,582300000000000]

def plan_k17_n05_068 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 3 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k17_n05_068 : ∀ i, ∑ j, z_k17_n05_068 i j = 100000 := by
  decide +kernel

theorem normalized_k17_n05_068 : normalized (scaleRows 100000 z_k17_n05_068) :=
  normalized_of_rows (by decide) rows_k17_n05_068

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_068 : a_k17_n05_068 = fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_068 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_068 : wideNumer (10^18) plan_k17_n05_068 100000 z_k17_n05_068 a_k17_n05_068 = some 317747092091443529294095849432650240000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_068 : Chopped (scaleRows 100000 z_k17_n05_068) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_068 i))) ((317747092091443529294095849432650240000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k17_n05_068]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_068

theorem price_k17_n05_068 (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_068)).det = (-1408362111376200000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k17_n05_068) * (normVol 4 * ((317747092091443529294095849432650240000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (4817180498:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_068 hdet (by decide +kernel)

theorem sheet_k17_n05_068 (hf : FiniteKK 17 4) {D_k17_n05_068 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_068)
    (hasc : D_k17_n05_068 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_068, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_068)).det = (-1408362111376200000:ℤ) / (100000^5:ℤ)) :
    sheet 17 (shell (scaleRows 100000 z_k17_n05_068) ∩ D_k17_n05_068) ≤ (4817180498:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_068 100000 z_k17_n05_068 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_068 i)) = some 317747092091443529294095849432650240000000000000000000000 := by
    rw [←height_k17_n05_068]
    exact evaluate_k17_n05_068
  have htracks : tracks 17 D_k17_n05_068 (scaleRows 100000 z_k17_n05_068) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_068 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k17_n05_068) (D := D_k17_n05_068)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_068 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 317747092091443529294095849432650240000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_068 i)) (Z := z_k17_n05_068) (D := D_k17_n05_068) (t := plan_k17_n05_068)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_068 htracks
  exact hp.trans (price_k17_n05_068 hdet)

#print axioms rows_k17_n05_068

#print axioms normalized_k17_n05_068

#print axioms height_k17_n05_068

#print axioms evaluate_k17_n05_068

#print axioms chopped_k17_n05_068

#print axioms price_k17_n05_068

#print axioms sheet_k17_n05_068

def z_k17_n05_069 : intRows 5 := ![![51420,51420,65720,65720,65720],![50400,62400,62400,62400,62400],![40626,62400,62400,67287,67287],![40626,62400,62400,62400,72174],![35739,62400,67287,67287,67287]]

def a_k17_n05_069 : digs 5 := ![1746900000000000,1746900000000000,1746900000000000,1746900000000000,1746900000000000]

def plan_k17_n05_069 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 0 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k17_n05_069 : ∀ i, ∑ j, z_k17_n05_069 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_069 : normalized (scaleRows 300000 z_k17_n05_069) :=
  normalized_of_rows (by decide) rows_k17_n05_069

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_069 : a_k17_n05_069 = fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_069 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_069 : wideNumer (10^18) plan_k17_n05_069 300000 z_k17_n05_069 a_k17_n05_069 = some 2509974827901958958474178108519210240000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_069 : Chopped (scaleRows 300000 z_k17_n05_069) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_069 i))) ((2509974827901958958474178108519210240000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_069]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_069

theorem price_k17_n05_069 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_069)).det = (768919026774564000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_069) * (normVol 4 * ((2509974827901958958474178108519210240000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (9499444121:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_069 hdet (by decide +kernel)

theorem sheet_k17_n05_069 (hf : FiniteKK 17 4) {D_k17_n05_069 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_069)
    (hasc : D_k17_n05_069 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_069, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_069)).det = (768919026774564000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_069) ∩ D_k17_n05_069) ≤ (9499444121:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_069 300000 z_k17_n05_069 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_069 i)) = some 2509974827901958958474178108519210240000000000000000000000 := by
    rw [←height_k17_n05_069]
    exact evaluate_k17_n05_069
  have htracks : tracks 17 D_k17_n05_069 (scaleRows 300000 z_k17_n05_069) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_069 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_069) (D := D_k17_n05_069)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_069 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 2509974827901958958474178108519210240000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_069 i)) (Z := z_k17_n05_069) (D := D_k17_n05_069) (t := plan_k17_n05_069)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_069 htracks
  exact hp.trans (price_k17_n05_069 hdet)

#print axioms rows_k17_n05_069

#print axioms normalized_k17_n05_069

#print axioms height_k17_n05_069

#print axioms evaluate_k17_n05_069

#print axioms chopped_k17_n05_069

#print axioms price_k17_n05_069

#print axioms sheet_k17_n05_069

def z_k17_n05_070 : intRows 5 := ![![51420,51420,65720,65720,65720],![51420,51420,62586,67287,67287],![40626,62400,62400,67287,67287],![40626,62400,62400,62400,72174],![35739,62400,67287,67287,67287]]

def a_k17_n05_070 : digs 5 := ![1746900000000000,1746900000000000,1746900000000000,1746900000000000,1746900000000000]

def plan_k17_n05_070 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 0 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k17_n05_070 : ∀ i, ∑ j, z_k17_n05_070 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_070 : normalized (scaleRows 300000 z_k17_n05_070) :=
  normalized_of_rows (by decide) rows_k17_n05_070

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_070 : a_k17_n05_070 = fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_070 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_070 : wideNumer (10^18) plan_k17_n05_070 300000 z_k17_n05_070 a_k17_n05_070 = some 2719529957052427396627925528190082560000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_070 : Chopped (scaleRows 300000 z_k17_n05_070) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_070 i))) ((2719529957052427396627925528190082560000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_070]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_070

theorem price_k17_n05_070 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_070)).det = (-246551281963524000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_070) * (normVol 4 * ((2719529957052427396627925528190082560000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (3300268932:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_070 hdet (by decide +kernel)

theorem sheet_k17_n05_070 (hf : FiniteKK 17 4) {D_k17_n05_070 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_070)
    (hasc : D_k17_n05_070 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_070, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_070)).det = (-246551281963524000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_070) ∩ D_k17_n05_070) ≤ (3300268932:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_070 300000 z_k17_n05_070 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_070 i)) = some 2719529957052427396627925528190082560000000000000000000000 := by
    rw [←height_k17_n05_070]
    exact evaluate_k17_n05_070
  have htracks : tracks 17 D_k17_n05_070 (scaleRows 300000 z_k17_n05_070) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_070 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_070) (D := D_k17_n05_070)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_070 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 2719529957052427396627925528190082560000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_070 i)) (Z := z_k17_n05_070) (D := D_k17_n05_070) (t := plan_k17_n05_070)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_070 htracks
  exact hp.trans (price_k17_n05_070 hdet)

#print axioms rows_k17_n05_070

#print axioms normalized_k17_n05_070

#print axioms height_k17_n05_070

#print axioms evaluate_k17_n05_070

#print axioms chopped_k17_n05_070

#print axioms price_k17_n05_070

#print axioms sheet_k17_n05_070

def z_k17_n05_071 : intRows 5 := ![![51420,51420,65720,65720,65720],![51420,51420,62586,67287,67287],![51420,51420,62586,62586,71988],![46719,51420,67287,67287,67287],![35739,62400,67287,67287,67287]]

def a_k17_n05_071 : digs 5 := ![1746900000000000,1746900000000000,1746900000000000,1746900000000000,1746900000000000]

def plan_k17_n05_071 : MidPlan 5 3 := (.node 2 4 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)))

theorem rows_k17_n05_071 : ∀ i, ∑ j, z_k17_n05_071 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_071 : normalized (scaleRows 300000 z_k17_n05_071) :=
  normalized_of_rows (by decide) rows_k17_n05_071

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_071 : a_k17_n05_071 = fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_071 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_071 : wideNumer (10^18) plan_k17_n05_071 300000 z_k17_n05_071 a_k17_n05_071 = some 2832952717362153604873100728589637120000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_071 : Chopped (scaleRows 300000 z_k17_n05_071) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_071 i))) ((2832952717362153604873100728589637120000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_071]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_071

theorem price_k17_n05_071 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_071)).det = (-228140867885796000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_071) * (normVol 4 * ((2832952717362153604873100728589637120000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (3181197513:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_071 hdet (by decide +kernel)

theorem sheet_k17_n05_071 (hf : FiniteKK 17 4) {D_k17_n05_071 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_071)
    (hasc : D_k17_n05_071 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_071, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_071)).det = (-228140867885796000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_071) ∩ D_k17_n05_071) ≤ (3181197513:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_071 300000 z_k17_n05_071 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_071 i)) = some 2832952717362153604873100728589637120000000000000000000000 := by
    rw [←height_k17_n05_071]
    exact evaluate_k17_n05_071
  have htracks : tracks 17 D_k17_n05_071 (scaleRows 300000 z_k17_n05_071) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_071 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_071) (D := D_k17_n05_071)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_071 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 2832952717362153604873100728589637120000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_071 i)) (Z := z_k17_n05_071) (D := D_k17_n05_071) (t := plan_k17_n05_071)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_071 htracks
  exact hp.trans (price_k17_n05_071 hdet)

#print axioms rows_k17_n05_071

#print axioms normalized_k17_n05_071

#print axioms height_k17_n05_071

#print axioms evaluate_k17_n05_071

#print axioms chopped_k17_n05_071

#print axioms price_k17_n05_071

#print axioms sheet_k17_n05_071

def z_k17_n05_072 : intRows 5 := ![![51420,51420,65720,65720,65720],![51420,51420,62586,67287,67287],![51420,51420,62586,62586,71988],![40626,62400,62400,62400,72174],![35739,62400,67287,67287,67287]]

def a_k17_n05_072 : digs 5 := ![1746900000000000,1746900000000000,1746900000000000,1746900000000000,1746900000000000]

def plan_k17_n05_072 : MidPlan 5 3 := (.node 2 4 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k17_n05_072 : ∀ i, ∑ j, z_k17_n05_072 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_072 : normalized (scaleRows 300000 z_k17_n05_072) :=
  normalized_of_rows (by decide) rows_k17_n05_072

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_072 : a_k17_n05_072 = fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_072 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_072 : wideNumer (10^18) plan_k17_n05_072 300000 z_k17_n05_072 a_k17_n05_072 = some 2698203592458375346226860912690122240000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_072 : Chopped (scaleRows 300000 z_k17_n05_072) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_072 i))) ((2698203592458375346226860912690122240000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_072]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_072

theorem price_k17_n05_072 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_072)).det = (237167500820652000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_072) * (normVol 4 * ((2698203592458375346226860912690122240000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (3149764705:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_072 hdet (by decide +kernel)

theorem sheet_k17_n05_072 (hf : FiniteKK 17 4) {D_k17_n05_072 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_072)
    (hasc : D_k17_n05_072 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_072, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_072)).det = (237167500820652000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_072) ∩ D_k17_n05_072) ≤ (3149764705:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_072 300000 z_k17_n05_072 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_072 i)) = some 2698203592458375346226860912690122240000000000000000000000 := by
    rw [←height_k17_n05_072]
    exact evaluate_k17_n05_072
  have htracks : tracks 17 D_k17_n05_072 (scaleRows 300000 z_k17_n05_072) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_072 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_072) (D := D_k17_n05_072)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_072 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 2698203592458375346226860912690122240000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_072 i)) (Z := z_k17_n05_072) (D := D_k17_n05_072) (t := plan_k17_n05_072)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_072 htracks
  exact hp.trans (price_k17_n05_072 hdet)

#print axioms rows_k17_n05_072

#print axioms normalized_k17_n05_072

#print axioms height_k17_n05_072

#print axioms evaluate_k17_n05_072

#print axioms chopped_k17_n05_072

#print axioms price_k17_n05_072

#print axioms sheet_k17_n05_072

def z_k17_n05_073 : intRows 5 := ![![51420,51420,65720,65720,65720],![51420,51420,62586,67287,67287],![51420,51420,62586,62586,71988],![40626,62400,62400,62400,72174],![51420,51606,62400,62400,72174]]

def a_k17_n05_073 : digs 5 := ![1746900000000000,1746900000000000,1746900000000000,1746900000000000,1746900000000000]

def plan_k17_n05_073 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k17_n05_073 : ∀ i, ∑ j, z_k17_n05_073 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_073 : normalized (scaleRows 300000 z_k17_n05_073) :=
  normalized_of_rows (by decide) rows_k17_n05_073

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_073 : a_k17_n05_073 = fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_073 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_073 : wideNumer (10^18) plan_k17_n05_073 300000 z_k17_n05_073 a_k17_n05_073 = some 2526798219445137376940303927879228160000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_073 : Chopped (scaleRows 300000 z_k17_n05_073) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_073 i))) ((2526798219445137376940303927879228160000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_073]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_073

theorem price_k17_n05_073 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_073)).det = (-8873722759456800000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_073) * (normVol 4 * ((2526798219445137376940303927879228160000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (110363290:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_073 hdet (by decide +kernel)

theorem sheet_k17_n05_073 (hf : FiniteKK 17 4) {D_k17_n05_073 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_073)
    (hasc : D_k17_n05_073 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_073, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_073)).det = (-8873722759456800000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_073) ∩ D_k17_n05_073) ≤ (110363290:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_073 300000 z_k17_n05_073 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_073 i)) = some 2526798219445137376940303927879228160000000000000000000000 := by
    rw [←height_k17_n05_073]
    exact evaluate_k17_n05_073
  have htracks : tracks 17 D_k17_n05_073 (scaleRows 300000 z_k17_n05_073) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_073 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_073) (D := D_k17_n05_073)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_073 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 2526798219445137376940303927879228160000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_073 i)) (Z := z_k17_n05_073) (D := D_k17_n05_073) (t := plan_k17_n05_073)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_073 htracks
  exact hp.trans (price_k17_n05_073 hdet)

#print axioms rows_k17_n05_073

#print axioms normalized_k17_n05_073

#print axioms height_k17_n05_073

#print axioms evaluate_k17_n05_073

#print axioms chopped_k17_n05_073

#print axioms price_k17_n05_073

#print axioms sheet_k17_n05_073

def z_k17_n05_074 : intRows 5 := ![![51420,51420,65720,65720,65720],![51420,51420,62586,67287,67287],![40626,62400,62400,67287,67287],![40626,62400,62400,62400,72174],![51420,51606,62400,62400,72174]]

def a_k17_n05_074 : digs 5 := ![1746900000000000,1746900000000000,1746900000000000,1746900000000000,1746900000000000]

def plan_k17_n05_074 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 2 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 2 4 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k17_n05_074 : ∀ i, ∑ j, z_k17_n05_074 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_074 : normalized (scaleRows 300000 z_k17_n05_074) :=
  normalized_of_rows (by decide) rows_k17_n05_074

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_074 : a_k17_n05_074 = fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_074 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_074 : wideNumer (10^18) plan_k17_n05_074 300000 z_k17_n05_074 a_k17_n05_074 = some 2537553369607288482122612204097692160000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_074 : Chopped (scaleRows 300000 z_k17_n05_074) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_074 i))) ((2537553369607288482122612204097692160000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_074]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_074

theorem price_k17_n05_074 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_074)).det = (9224820915861600000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_074) * (normVol 4 * ((2537553369607288482122612204097692160000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (115218270:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_074 hdet (by decide +kernel)

theorem sheet_k17_n05_074 (hf : FiniteKK 17 4) {D_k17_n05_074 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_074)
    (hasc : D_k17_n05_074 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_074, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_074)).det = (9224820915861600000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_074) ∩ D_k17_n05_074) ≤ (115218270:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_074 300000 z_k17_n05_074 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_074 i)) = some 2537553369607288482122612204097692160000000000000000000000 := by
    rw [←height_k17_n05_074]
    exact evaluate_k17_n05_074
  have htracks : tracks 17 D_k17_n05_074 (scaleRows 300000 z_k17_n05_074) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_074 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_074) (D := D_k17_n05_074)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_074 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 2537553369607288482122612204097692160000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_074 i)) (Z := z_k17_n05_074) (D := D_k17_n05_074) (t := plan_k17_n05_074)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_074 htracks
  exact hp.trans (price_k17_n05_074 hdet)

#print axioms rows_k17_n05_074

#print axioms normalized_k17_n05_074

#print axioms height_k17_n05_074

#print axioms evaluate_k17_n05_074

#print axioms chopped_k17_n05_074

#print axioms price_k17_n05_074

#print axioms sheet_k17_n05_074

def z_k17_n05_075 : intRows 5 := ![![51420,51420,65720,65720,65720],![51420,51420,62586,67287,67287],![40626,62400,62400,67287,67287],![51420,51606,62400,67287,67287],![51420,51606,62400,62400,72174]]

def a_k17_n05_075 : digs 5 := ![1746900000000000,1746900000000000,1746900000000000,1746900000000000,1746900000000000]

def plan_k17_n05_075 : MidPlan 5 3 := (.node 2 4 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k17_n05_075 : ∀ i, ∑ j, z_k17_n05_075 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_075 : normalized (scaleRows 300000 z_k17_n05_075) :=
  normalized_of_rows (by decide) rows_k17_n05_075

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_075 : a_k17_n05_075 = fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_075 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_075 : wideNumer (10^18) plan_k17_n05_075 300000 z_k17_n05_075 a_k17_n05_075 = some 2517143226765743603797009652791411200000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_075 : Chopped (scaleRows 300000 z_k17_n05_075) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_075 i))) ((2517143226765743603797009652791411200000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_075]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_075

theorem price_k17_n05_075 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_075)).det = (-9224820915861600000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_075) * (normVol 4 * ((2517143226765743603797009652791411200000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (114291542:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_075 hdet (by decide +kernel)

theorem sheet_k17_n05_075 (hf : FiniteKK 17 4) {D_k17_n05_075 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_075)
    (hasc : D_k17_n05_075 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_075, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_075)).det = (-9224820915861600000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_075) ∩ D_k17_n05_075) ≤ (114291542:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_075 300000 z_k17_n05_075 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_075 i)) = some 2517143226765743603797009652791411200000000000000000000000 := by
    rw [←height_k17_n05_075]
    exact evaluate_k17_n05_075
  have htracks : tracks 17 D_k17_n05_075 (scaleRows 300000 z_k17_n05_075) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_075 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_075) (D := D_k17_n05_075)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_075 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 2517143226765743603797009652791411200000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_075 i)) (Z := z_k17_n05_075) (D := D_k17_n05_075) (t := plan_k17_n05_075)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_075 htracks
  exact hp.trans (price_k17_n05_075 hdet)

#print axioms rows_k17_n05_075

#print axioms normalized_k17_n05_075

#print axioms height_k17_n05_075

#print axioms evaluate_k17_n05_075

#print axioms chopped_k17_n05_075

#print axioms price_k17_n05_075

#print axioms sheet_k17_n05_075

def z_k17_n05_076 : intRows 5 := ![![51420,51420,65720,65720,65720],![50400,62400,62400,62400,62400],![40626,62400,62400,67287,67287],![40626,62400,62400,62400,72174],![51420,51606,62400,62400,72174]]

def a_k17_n05_076 : digs 5 := ![1746900000000000,1746900000000000,1746900000000000,1746900000000000,1746900000000000]

def plan_k17_n05_076 : MidPlan 5 3 := (.node 0 3 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 2 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k17_n05_076 : ∀ i, ∑ j, z_k17_n05_076 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_076 : normalized (scaleRows 300000 z_k17_n05_076) :=
  normalized_of_rows (by decide) rows_k17_n05_076

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_076 : a_k17_n05_076 = fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_076 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_076 : wideNumer (10^18) plan_k17_n05_076 300000 z_k17_n05_076 a_k17_n05_076 = some 2345514248642969589365902885149530880000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_076 : Chopped (scaleRows 300000 z_k17_n05_076) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_076 i))) ((2345514248642969589365902885149530880000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_076]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_076

theorem price_k17_n05_076 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_076)).det = (-513518892303312000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_076) * (normVol 4 * ((2345514248642969589365902885149530880000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (5928471279:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_076 hdet (by decide +kernel)

theorem sheet_k17_n05_076 (hf : FiniteKK 17 4) {D_k17_n05_076 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_076)
    (hasc : D_k17_n05_076 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_076, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_076)).det = (-513518892303312000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_076) ∩ D_k17_n05_076) ≤ (5928471279:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_076 300000 z_k17_n05_076 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_076 i)) = some 2345514248642969589365902885149530880000000000000000000000 := by
    rw [←height_k17_n05_076]
    exact evaluate_k17_n05_076
  have htracks : tracks 17 D_k17_n05_076 (scaleRows 300000 z_k17_n05_076) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_076 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_076) (D := D_k17_n05_076)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_076 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 2345514248642969589365902885149530880000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_076 i)) (Z := z_k17_n05_076) (D := D_k17_n05_076) (t := plan_k17_n05_076)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_076 htracks
  exact hp.trans (price_k17_n05_076 hdet)

#print axioms rows_k17_n05_076

#print axioms normalized_k17_n05_076

#print axioms height_k17_n05_076

#print axioms evaluate_k17_n05_076

#print axioms chopped_k17_n05_076

#print axioms price_k17_n05_076

#print axioms sheet_k17_n05_076

def z_k17_n05_077 : intRows 5 := ![![51420,51420,65720,65720,65720],![50400,62400,62400,62400,62400],![40626,62400,62400,67287,67287],![51420,51606,62400,67287,67287],![51420,51606,62400,62400,72174]]

def a_k17_n05_077 : digs 5 := ![1746900000000000,1746900000000000,1746900000000000,1746900000000000,1746900000000000]

def plan_k17_n05_077 : MidPlan 5 3 := (.node 2 4 (.node 1 4 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)))

theorem rows_k17_n05_077 : ∀ i, ∑ j, z_k17_n05_077 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_077 : normalized (scaleRows 300000 z_k17_n05_077) :=
  normalized_of_rows (by decide) rows_k17_n05_077

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_077 : a_k17_n05_077 = fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_077 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_077 : wideNumer (10^18) plan_k17_n05_077 300000 z_k17_n05_077 a_k17_n05_077 = some 2316700147192241464179770073809011200000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_077 : Chopped (scaleRows 300000 z_k17_n05_077) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_077 i))) ((2316700147192241464179770073809011200000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_077]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_077

theorem price_k17_n05_077 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_077)).det = (513518892303312000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_077) * (normVol 4 * ((2316700147192241464179770073809011200000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (5855641377:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_077 hdet (by decide +kernel)

theorem sheet_k17_n05_077 (hf : FiniteKK 17 4) {D_k17_n05_077 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_077)
    (hasc : D_k17_n05_077 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_077, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_077)).det = (513518892303312000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_077) ∩ D_k17_n05_077) ≤ (5855641377:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_077 300000 z_k17_n05_077 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_077 i)) = some 2316700147192241464179770073809011200000000000000000000000 := by
    rw [←height_k17_n05_077]
    exact evaluate_k17_n05_077
  have htracks : tracks 17 D_k17_n05_077 (scaleRows 300000 z_k17_n05_077) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_077 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_077) (D := D_k17_n05_077)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_077 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 2316700147192241464179770073809011200000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_077 i)) (Z := z_k17_n05_077) (D := D_k17_n05_077) (t := plan_k17_n05_077)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_077 htracks
  exact hp.trans (price_k17_n05_077 hdet)

#print axioms rows_k17_n05_077

#print axioms normalized_k17_n05_077

#print axioms height_k17_n05_077

#print axioms evaluate_k17_n05_077

#print axioms chopped_k17_n05_077

#print axioms price_k17_n05_077

#print axioms sheet_k17_n05_077

def z_k17_n05_078 : intRows 5 := ![![51420,51420,65720,65720,65720],![50400,62400,62400,62400,62400],![51420,61380,62400,62400,62400],![51420,51606,62400,67287,67287],![51420,51606,62400,62400,72174]]

def a_k17_n05_078 : digs 5 := ![1746900000000000,1746900000000000,1746900000000000,1746900000000000,1746900000000000]

def plan_k17_n05_078 : MidPlan 5 3 := (.node 1 4 (.node 2 4 (.node 0 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k17_n05_078 : ∀ i, ∑ j, z_k17_n05_078 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_078 : normalized (scaleRows 300000 z_k17_n05_078) :=
  normalized_of_rows (by decide) rows_k17_n05_078

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_078 : a_k17_n05_078 = fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_078 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_078 : wideNumer (10^18) plan_k17_n05_078 300000 z_k17_n05_078 a_k17_n05_078 = some 2093561964988564775065198837530370560000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_078 : Chopped (scaleRows 300000 z_k17_n05_078) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_078 i))) ((2093561964988564775065198837530370560000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_078]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_078

theorem price_k17_n05_078 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_078)).det = (-48525965364960000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_078) * (normVol 4 * ((2093561964988564775065198837530370560000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (500044002:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_078 hdet (by decide +kernel)

theorem sheet_k17_n05_078 (hf : FiniteKK 17 4) {D_k17_n05_078 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_078)
    (hasc : D_k17_n05_078 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_078, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_078)).det = (-48525965364960000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_078) ∩ D_k17_n05_078) ≤ (500044002:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_078 300000 z_k17_n05_078 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_078 i)) = some 2093561964988564775065198837530370560000000000000000000000 := by
    rw [←height_k17_n05_078]
    exact evaluate_k17_n05_078
  have htracks : tracks 17 D_k17_n05_078 (scaleRows 300000 z_k17_n05_078) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_078 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_078) (D := D_k17_n05_078)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_078 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 2093561964988564775065198837530370560000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_078 i)) (Z := z_k17_n05_078) (D := D_k17_n05_078) (t := plan_k17_n05_078)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_078 htracks
  exact hp.trans (price_k17_n05_078 hdet)

#print axioms rows_k17_n05_078

#print axioms normalized_k17_n05_078

#print axioms height_k17_n05_078

#print axioms evaluate_k17_n05_078

#print axioms chopped_k17_n05_078

#print axioms price_k17_n05_078

#print axioms sheet_k17_n05_078

def z_k17_n05_079 : intRows 5 := ![![17140,19001,19001,22429,22429],![16800,20800,20800,20800,20800],![13542,20800,20800,22429,22429],![13542,20800,20800,20800,24058],![17140,17202,20800,20800,24058]]

def a_k17_n05_079 : digs 5 := ![582300000000000,582300000000000,582300000000000,582300000000000,582300000000000]

def plan_k17_n05_079 : MidPlan 5 3 := (.node 2 4 (.node 3 4 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k17_n05_079 : ∀ i, ∑ j, z_k17_n05_079 i j = 100000 := by
  decide +kernel

theorem normalized_k17_n05_079 : normalized (scaleRows 100000 z_k17_n05_079) :=
  normalized_of_rows (by decide) rows_k17_n05_079

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_079 : a_k17_n05_079 = fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_079 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_079 : wideNumer (10^18) plan_k17_n05_079 100000 z_k17_n05_079 a_k17_n05_079 = some 259864828903839207131013486602833920000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_079 : Chopped (scaleRows 100000 z_k17_n05_079) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_079 i))) ((259864828903839207131013486602833920000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k17_n05_079]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_079

theorem price_k17_n05_079 (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_079)).det = (3435298554416400000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k17_n05_079) * (normVol 4 * ((259864828903839207131013486602833920000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (9609681480:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_079 hdet (by decide +kernel)

theorem sheet_k17_n05_079 (hf : FiniteKK 17 4) {D_k17_n05_079 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_079)
    (hasc : D_k17_n05_079 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_079, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_079)).det = (3435298554416400000:ℤ) / (100000^5:ℤ)) :
    sheet 17 (shell (scaleRows 100000 z_k17_n05_079) ∩ D_k17_n05_079) ≤ (9609681480:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_079 100000 z_k17_n05_079 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_079 i)) = some 259864828903839207131013486602833920000000000000000000000 := by
    rw [←height_k17_n05_079]
    exact evaluate_k17_n05_079
  have htracks : tracks 17 D_k17_n05_079 (scaleRows 100000 z_k17_n05_079) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_079 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k17_n05_079) (D := D_k17_n05_079)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_079 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 259864828903839207131013486602833920000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_079 i)) (Z := z_k17_n05_079) (D := D_k17_n05_079) (t := plan_k17_n05_079)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_079 htracks
  exact hp.trans (price_k17_n05_079 hdet)

#print axioms rows_k17_n05_079

#print axioms normalized_k17_n05_079

#print axioms height_k17_n05_079

#print axioms evaluate_k17_n05_079

#print axioms chopped_k17_n05_079

#print axioms price_k17_n05_079

#print axioms sheet_k17_n05_079

def z_k17_n05_080 : intRows 5 := ![![17140,19001,19001,22429,22429],![16800,20800,20800,20800,20800],![13542,20800,20800,22429,22429],![17140,17202,20800,22429,22429],![17140,17202,20800,20800,24058]]

def a_k17_n05_080 : digs 5 := ![582300000000000,582300000000000,582300000000000,582300000000000,582300000000000]

def plan_k17_n05_080 : MidPlan 5 3 := (.node 2 4 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k17_n05_080 : ∀ i, ∑ j, z_k17_n05_080 i j = 100000 := by
  decide +kernel

theorem normalized_k17_n05_080 : normalized (scaleRows 100000 z_k17_n05_080) :=
  normalized_of_rows (by decide) rows_k17_n05_080

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_080 : a_k17_n05_080 = fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_080 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_080 : wideNumer (10^18) plan_k17_n05_080 100000 z_k17_n05_080 a_k17_n05_080 = some 256521308314092735703206695830917120000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_080 : Chopped (scaleRows 100000 z_k17_n05_080) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_080 i))) ((256521308314092735703206695830917120000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k17_n05_080]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_080

theorem price_k17_n05_080 (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_080)).det = (-3435298554416400000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k17_n05_080) * (normVol 4 * ((256521308314092735703206695830917120000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (9486039631:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_080 hdet (by decide +kernel)

theorem sheet_k17_n05_080 (hf : FiniteKK 17 4) {D_k17_n05_080 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_080)
    (hasc : D_k17_n05_080 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_080, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_080)).det = (-3435298554416400000:ℤ) / (100000^5:ℤ)) :
    sheet 17 (shell (scaleRows 100000 z_k17_n05_080) ∩ D_k17_n05_080) ≤ (9486039631:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_080 100000 z_k17_n05_080 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_080 i)) = some 256521308314092735703206695830917120000000000000000000000 := by
    rw [←height_k17_n05_080]
    exact evaluate_k17_n05_080
  have htracks : tracks 17 D_k17_n05_080 (scaleRows 100000 z_k17_n05_080) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_080 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k17_n05_080) (D := D_k17_n05_080)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_080 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 256521308314092735703206695830917120000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_080 i)) (Z := z_k17_n05_080) (D := D_k17_n05_080) (t := plan_k17_n05_080)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_080 htracks
  exact hp.trans (price_k17_n05_080 hdet)

#print axioms rows_k17_n05_080

#print axioms normalized_k17_n05_080

#print axioms height_k17_n05_080

#print axioms evaluate_k17_n05_080

#print axioms chopped_k17_n05_080

#print axioms price_k17_n05_080

#print axioms sheet_k17_n05_080

def z_k17_n05_081 : intRows 5 := ![![17140,19001,19001,22429,22429],![16800,20800,20800,20800,20800],![17140,20460,20800,20800,20800],![17140,17202,20800,22429,22429],![17140,17202,20800,20800,24058]]

def a_k17_n05_081 : digs 5 := ![582300000000000,582300000000000,582300000000000,582300000000000,582300000000000]

def plan_k17_n05_081 : MidPlan 5 3 := (.node 1 4 (.node 2 4 (.node 0 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k17_n05_081 : ∀ i, ∑ j, z_k17_n05_081 i j = 100000 := by
  decide +kernel

theorem normalized_k17_n05_081 : normalized (scaleRows 100000 z_k17_n05_081) :=
  normalized_of_rows (by decide) rows_k17_n05_081

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_081 : a_k17_n05_081 = fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_081 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_081 : wideNumer (10^18) plan_k17_n05_081 100000 z_k17_n05_081 a_k17_n05_081 = some 231705383791763425150867094475217920000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_081 : Chopped (scaleRows 100000 z_k17_n05_081) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_081 i))) ((231705383791763425150867094475217920000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k17_n05_081]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_081

theorem price_k17_n05_081 (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_081)).det = (324625210812000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k17_n05_081) * (normVol 4 * ((231705383791763425150867094475217920000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (809683654:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_081 hdet (by decide +kernel)

theorem sheet_k17_n05_081 (hf : FiniteKK 17 4) {D_k17_n05_081 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_081)
    (hasc : D_k17_n05_081 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_081, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_081)).det = (324625210812000000:ℤ) / (100000^5:ℤ)) :
    sheet 17 (shell (scaleRows 100000 z_k17_n05_081) ∩ D_k17_n05_081) ≤ (809683654:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_081 100000 z_k17_n05_081 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_081 i)) = some 231705383791763425150867094475217920000000000000000000000 := by
    rw [←height_k17_n05_081]
    exact evaluate_k17_n05_081
  have htracks : tracks 17 D_k17_n05_081 (scaleRows 100000 z_k17_n05_081) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_081 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k17_n05_081) (D := D_k17_n05_081)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_081 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 231705383791763425150867094475217920000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_081 i)) (Z := z_k17_n05_081) (D := D_k17_n05_081) (t := plan_k17_n05_081)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_081 htracks
  exact hp.trans (price_k17_n05_081 hdet)

#print axioms rows_k17_n05_081

#print axioms normalized_k17_n05_081

#print axioms height_k17_n05_081

#print axioms evaluate_k17_n05_081

#print axioms chopped_k17_n05_081

#print axioms price_k17_n05_081

#print axioms sheet_k17_n05_081

def z_k17_n05_082 : intRows 5 := ![![17140,19001,19001,22429,22429],![16800,20800,20800,20800,20800],![13542,20800,20800,20800,24058],![17140,17202,20800,20800,24058],![17140,19001,19001,20800,24058]]

def a_k17_n05_082 : digs 5 := ![582300000000000,582300000000000,582300000000000,582300000000000,582300000000000]

def plan_k17_n05_082 : MidPlan 5 3 := (.node 2 3 (.node 1 3 (.node 0 2 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k17_n05_082 : ∀ i, ∑ j, z_k17_n05_082 i j = 100000 := by
  decide +kernel

theorem normalized_k17_n05_082 : normalized (scaleRows 100000 z_k17_n05_082) :=
  normalized_of_rows (by decide) rows_k17_n05_082

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_082 : a_k17_n05_082 = fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_082 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_082 : wideNumer (10^18) plan_k17_n05_082 100000 z_k17_n05_082 a_k17_n05_082 = some 256306806697204309213882757617505280000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_082 : Chopped (scaleRows 100000 z_k17_n05_082) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_082 i))) ((256306806697204309213882757617505280000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k17_n05_082]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_082

theorem price_k17_n05_082 (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_082)).det = (-3435298554416400000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k17_n05_082) * (normVol 4 * ((256306806697204309213882757617505280000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (9478107460:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_082 hdet (by decide +kernel)

theorem sheet_k17_n05_082 (hf : FiniteKK 17 4) {D_k17_n05_082 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_082)
    (hasc : D_k17_n05_082 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_082, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_082)).det = (-3435298554416400000:ℤ) / (100000^5:ℤ)) :
    sheet 17 (shell (scaleRows 100000 z_k17_n05_082) ∩ D_k17_n05_082) ≤ (9478107460:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_082 100000 z_k17_n05_082 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_082 i)) = some 256306806697204309213882757617505280000000000000000000000 := by
    rw [←height_k17_n05_082]
    exact evaluate_k17_n05_082
  have htracks : tracks 17 D_k17_n05_082 (scaleRows 100000 z_k17_n05_082) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_082 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k17_n05_082) (D := D_k17_n05_082)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_082 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 256306806697204309213882757617505280000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_082 i)) (Z := z_k17_n05_082) (D := D_k17_n05_082) (t := plan_k17_n05_082)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_082 htracks
  exact hp.trans (price_k17_n05_082 hdet)

#print axioms rows_k17_n05_082

#print axioms normalized_k17_n05_082

#print axioms height_k17_n05_082

#print axioms evaluate_k17_n05_082

#print axioms chopped_k17_n05_082

#print axioms price_k17_n05_082

#print axioms sheet_k17_n05_082

def z_k17_n05_083 : intRows 5 := ![![17140,19001,19001,22429,22429],![16800,20800,20800,20800,20800],![17140,20460,20800,20800,20800],![17140,17202,20800,20800,24058],![17140,19001,19001,20800,24058]]

def a_k17_n05_083 : digs 5 := ![582300000000000,582300000000000,582300000000000,582300000000000,582300000000000]

def plan_k17_n05_083 : MidPlan 5 3 := (.node 1 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k17_n05_083 : ∀ i, ∑ j, z_k17_n05_083 i j = 100000 := by
  decide +kernel

theorem normalized_k17_n05_083 : normalized (scaleRows 100000 z_k17_n05_083) :=
  normalized_of_rows (by decide) rows_k17_n05_083

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_083 : a_k17_n05_083 = fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_083 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_083 : wideNumer (10^18) plan_k17_n05_083 100000 z_k17_n05_083 a_k17_n05_083 = some 231566491884440857342241474129664000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_083 : Chopped (scaleRows 100000 z_k17_n05_083) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_083 i))) ((231566491884440857342241474129664000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k17_n05_083]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_083

theorem price_k17_n05_083 (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_083)).det = (324625210812000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k17_n05_083) * (normVol 4 * ((231566491884440857342241474129664000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (809198303:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_083 hdet (by decide +kernel)

theorem sheet_k17_n05_083 (hf : FiniteKK 17 4) {D_k17_n05_083 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_083)
    (hasc : D_k17_n05_083 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_083, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_083)).det = (324625210812000000:ℤ) / (100000^5:ℤ)) :
    sheet 17 (shell (scaleRows 100000 z_k17_n05_083) ∩ D_k17_n05_083) ≤ (809198303:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_083 100000 z_k17_n05_083 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_083 i)) = some 231566491884440857342241474129664000000000000000000000000 := by
    rw [←height_k17_n05_083]
    exact evaluate_k17_n05_083
  have htracks : tracks 17 D_k17_n05_083 (scaleRows 100000 z_k17_n05_083) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_083 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k17_n05_083) (D := D_k17_n05_083)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_083 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 231566491884440857342241474129664000000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_083 i)) (Z := z_k17_n05_083) (D := D_k17_n05_083) (t := plan_k17_n05_083)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_083 htracks
  exact hp.trans (price_k17_n05_083 hdet)

#print axioms rows_k17_n05_083

#print axioms normalized_k17_n05_083

#print axioms height_k17_n05_083

#print axioms evaluate_k17_n05_083

#print axioms chopped_k17_n05_083

#print axioms price_k17_n05_083

#print axioms sheet_k17_n05_083

def z_k17_n05_084 : intRows 5 := ![![17140,19001,19001,22429,22429],![16800,20800,20800,20800,20800],![17140,20460,20800,20800,20800],![17140,20630,20630,20800,20800],![17140,19001,19001,20800,24058]]

def a_k17_n05_084 : digs 5 := ![582300000000000,582300000000000,582300000000000,582300000000000,582300000000000]

def plan_k17_n05_084 : MidPlan 5 3 := (.node 1 4 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k17_n05_084 : ∀ i, ∑ j, z_k17_n05_084 i j = 100000 := by
  decide +kernel

theorem normalized_k17_n05_084 : normalized (scaleRows 100000 z_k17_n05_084) :=
  normalized_of_rows (by decide) rows_k17_n05_084

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_084 : a_k17_n05_084 = fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_084 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_084 : wideNumer (10^18) plan_k17_n05_084 100000 z_k17_n05_084 a_k17_n05_084 = some 211413115305569316976108116706874880000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_084 : Chopped (scaleRows 100000 z_k17_n05_084) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_084 i))) ((211413115305569316976108116706874880000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k17_n05_084]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_084

theorem price_k17_n05_084 (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_084)).det = (-30676089960000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k17_n05_084) * (normVol 4 * ((211413115305569316976108116706874880000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (69811816:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_084 hdet (by decide +kernel)

theorem sheet_k17_n05_084 (hf : FiniteKK 17 4) {D_k17_n05_084 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_084)
    (hasc : D_k17_n05_084 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_084, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_084)).det = (-30676089960000000:ℤ) / (100000^5:ℤ)) :
    sheet 17 (shell (scaleRows 100000 z_k17_n05_084) ∩ D_k17_n05_084) ≤ (69811816:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_084 100000 z_k17_n05_084 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_084 i)) = some 211413115305569316976108116706874880000000000000000000000 := by
    rw [←height_k17_n05_084]
    exact evaluate_k17_n05_084
  have htracks : tracks 17 D_k17_n05_084 (scaleRows 100000 z_k17_n05_084) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_084 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k17_n05_084) (D := D_k17_n05_084)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_084 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 211413115305569316976108116706874880000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_084 i)) (Z := z_k17_n05_084) (D := D_k17_n05_084) (t := plan_k17_n05_084)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_084 htracks
  exact hp.trans (price_k17_n05_084 hdet)

#print axioms rows_k17_n05_084

#print axioms normalized_k17_n05_084

#print axioms height_k17_n05_084

#print axioms evaluate_k17_n05_084

#print axioms chopped_k17_n05_084

#print axioms price_k17_n05_084

#print axioms sheet_k17_n05_084

def z_k17_n05_085 : intRows 5 := ![![17140,19001,19001,19001,25857],![16800,20800,20800,20800,20800],![13542,20800,20800,20800,24058],![17140,17202,20800,20800,24058],![17140,19001,19001,20800,24058]]

def a_k17_n05_085 : digs 5 := ![582300000000000,582300000000000,582300000000000,582300000000000,582300000000000]

def plan_k17_n05_085 : MidPlan 5 3 := (.node 0 1 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k17_n05_085 : ∀ i, ∑ j, z_k17_n05_085 i j = 100000 := by
  decide +kernel

theorem normalized_k17_n05_085 : normalized (scaleRows 100000 z_k17_n05_085) :=
  normalized_of_rows (by decide) rows_k17_n05_085

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_085 : a_k17_n05_085 = fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_085 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_085 : wideNumer (10^18) plan_k17_n05_085 100000 z_k17_n05_085 a_k17_n05_085 = some 271175553039138365054138523888407040000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_085 : Chopped (scaleRows 100000 z_k17_n05_085) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_085 i))) ((271175553039138365054138523888407040000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k17_n05_085]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_085

theorem price_k17_n05_085 (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_085)).det = (3793801165988400000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k17_n05_085) * (normVol 4 * ((271175553039138365054138523888407040000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (11074448351:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_085 hdet (by decide +kernel)

theorem sheet_k17_n05_085 (hf : FiniteKK 17 4) {D_k17_n05_085 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_085)
    (hasc : D_k17_n05_085 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_085, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_085)).det = (3793801165988400000:ℤ) / (100000^5:ℤ)) :
    sheet 17 (shell (scaleRows 100000 z_k17_n05_085) ∩ D_k17_n05_085) ≤ (11074448351:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_085 100000 z_k17_n05_085 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_085 i)) = some 271175553039138365054138523888407040000000000000000000000 := by
    rw [←height_k17_n05_085]
    exact evaluate_k17_n05_085
  have htracks : tracks 17 D_k17_n05_085 (scaleRows 100000 z_k17_n05_085) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_085 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k17_n05_085) (D := D_k17_n05_085)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_085 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 271175553039138365054138523888407040000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_085 i)) (Z := z_k17_n05_085) (D := D_k17_n05_085) (t := plan_k17_n05_085)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_085 htracks
  exact hp.trans (price_k17_n05_085 hdet)

#print axioms rows_k17_n05_085

#print axioms normalized_k17_n05_085

#print axioms height_k17_n05_085

#print axioms evaluate_k17_n05_085

#print axioms chopped_k17_n05_085

#print axioms price_k17_n05_085

#print axioms sheet_k17_n05_085

def z_k17_n05_086 : intRows 5 := ![![17140,19001,19001,19001,25857],![16800,20800,20800,20800,20800],![17140,20460,20800,20800,20800],![17140,17202,20800,20800,24058],![17140,19001,19001,20800,24058]]

def a_k17_n05_086 : digs 5 := ![582300000000000,582300000000000,582300000000000,582300000000000,582300000000000]

def plan_k17_n05_086 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k17_n05_086 : ∀ i, ∑ j, z_k17_n05_086 i j = 100000 := by
  decide +kernel

theorem normalized_k17_n05_086 : normalized (scaleRows 100000 z_k17_n05_086) :=
  normalized_of_rows (by decide) rows_k17_n05_086

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_086 : a_k17_n05_086 = fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_086 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_086 : wideNumer (10^18) plan_k17_n05_086 100000 z_k17_n05_086 a_k17_n05_086 = some 245274293663077749328492406461094400000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_086 : Chopped (scaleRows 100000 z_k17_n05_086) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_086 i))) ((245274293663077749328492406461094400000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k17_n05_086]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_086

theorem price_k17_n05_086 (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_086)).det = (-358502611572000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k17_n05_086) * (normVol 4 * ((245274293663077749328492406461094400000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (946545204:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_086 hdet (by decide +kernel)

theorem sheet_k17_n05_086 (hf : FiniteKK 17 4) {D_k17_n05_086 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_086)
    (hasc : D_k17_n05_086 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_086, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_086)).det = (-358502611572000000:ℤ) / (100000^5:ℤ)) :
    sheet 17 (shell (scaleRows 100000 z_k17_n05_086) ∩ D_k17_n05_086) ≤ (946545204:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_086 100000 z_k17_n05_086 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_086 i)) = some 245274293663077749328492406461094400000000000000000000000 := by
    rw [←height_k17_n05_086]
    exact evaluate_k17_n05_086
  have htracks : tracks 17 D_k17_n05_086 (scaleRows 100000 z_k17_n05_086) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_086 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k17_n05_086) (D := D_k17_n05_086)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_086 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 245274293663077749328492406461094400000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_086 i)) (Z := z_k17_n05_086) (D := D_k17_n05_086) (t := plan_k17_n05_086)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_086 htracks
  exact hp.trans (price_k17_n05_086 hdet)

#print axioms rows_k17_n05_086

#print axioms normalized_k17_n05_086

#print axioms height_k17_n05_086

#print axioms evaluate_k17_n05_086

#print axioms chopped_k17_n05_086

#print axioms price_k17_n05_086

#print axioms sheet_k17_n05_086

def z_k17_n05_087 : intRows 5 := ![![17140,19001,19001,19001,25857],![16800,20800,20800,20800,20800],![17140,20460,20800,20800,20800],![17140,20630,20630,20800,20800],![17140,19001,19001,20800,24058]]

def a_k17_n05_087 : digs 5 := ![582300000000000,582300000000000,582300000000000,582300000000000,582300000000000]

def plan_k17_n05_087 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k17_n05_087 : ∀ i, ∑ j, z_k17_n05_087 i j = 100000 := by
  decide +kernel

theorem normalized_k17_n05_087 : normalized (scaleRows 100000 z_k17_n05_087) :=
  normalized_of_rows (by decide) rows_k17_n05_087

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_087 : a_k17_n05_087 = fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_087 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_087 : wideNumer (10^18) plan_k17_n05_087 100000 z_k17_n05_087 a_k17_n05_087 = some 224135870439783564508059766143797760000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_087 : Chopped (scaleRows 100000 z_k17_n05_087) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_087 i))) ((224135870439783564508059766143797760000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k17_n05_087]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_087

theorem price_k17_n05_087 (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_087)).det = (33877400760000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k17_n05_087) * (normVol 4 * ((224135870439783564508059766143797760000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (81736955:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_087 hdet (by decide +kernel)

theorem sheet_k17_n05_087 (hf : FiniteKK 17 4) {D_k17_n05_087 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_087)
    (hasc : D_k17_n05_087 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_087, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k17_n05_087)).det = (33877400760000000:ℤ) / (100000^5:ℤ)) :
    sheet 17 (shell (scaleRows 100000 z_k17_n05_087) ∩ D_k17_n05_087) ≤ (81736955:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_087 100000 z_k17_n05_087 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_087 i)) = some 224135870439783564508059766143797760000000000000000000000 := by
    rw [←height_k17_n05_087]
    exact evaluate_k17_n05_087
  have htracks : tracks 17 D_k17_n05_087 (scaleRows 100000 z_k17_n05_087) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_087 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k17_n05_087) (D := D_k17_n05_087)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_087 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 224135870439783564508059766143797760000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 1 0 100000 (z_k17_n05_087 i)) (Z := z_k17_n05_087) (D := D_k17_n05_087) (t := plan_k17_n05_087)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_087 htracks
  exact hp.trans (price_k17_n05_087 hdet)

#print axioms rows_k17_n05_087

#print axioms normalized_k17_n05_087

#print axioms height_k17_n05_087

#print axioms evaluate_k17_n05_087

#print axioms chopped_k17_n05_087

#print axioms price_k17_n05_087

#print axioms sheet_k17_n05_087

def z_k17_n05_088 : intRows 5 := ![![51420,57003,57003,57003,77571],![50400,62400,62400,62400,62400],![51420,61380,62400,62400,62400],![51420,61890,61890,62400,62400],![51420,62060,62060,62060,62400]]

def a_k17_n05_088 : digs 5 := ![1746900000000000,1746900000000000,1746900000000000,1746900000000000,1746900000000000]

def plan_k17_n05_088 : MidPlan 5 3 := (.node 0 1 (.node 0 1 (.node 0 1 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 0 2 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k17_n05_088 : ∀ i, ∑ j, z_k17_n05_088 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n05_088 : normalized (scaleRows 300000 z_k17_n05_088) :=
  normalized_of_rows (by decide) rows_k17_n05_088

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_088 : a_k17_n05_088 = fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_088 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_088 : wideNumer (10^18) plan_k17_n05_088 300000 z_k17_n05_088 a_k17_n05_088 = some 1847327389257698538186463568786845440000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_088 : Chopped (scaleRows 300000 z_k17_n05_088) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_088 i))) ((1847327389257698538186463568786845440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k17_n05_088]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_088

theorem price_k17_n05_088 (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_088)).det = (-804979328400000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k17_n05_088) * (normVol 4 * ((1847327389257698538186463568786845440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (7319423:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_088 hdet (by decide +kernel)

theorem sheet_k17_n05_088 (hf : FiniteKK 17 4) {D_k17_n05_088 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_088)
    (hasc : D_k17_n05_088 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_088, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n05_088)).det = (-804979328400000000:ℤ) / (300000^5:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n05_088) ∩ D_k17_n05_088) ≤ (7319423:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_088 300000 z_k17_n05_088 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_088 i)) = some 1847327389257698538186463568786845440000000000000000000000 := by
    rw [←height_k17_n05_088]
    exact evaluate_k17_n05_088
  have htracks : tracks 17 D_k17_n05_088 (scaleRows 300000 z_k17_n05_088) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_088 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k17_n05_088) (D := D_k17_n05_088)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_088 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 1847327389257698538186463568786845440000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 1 0 300000 (z_k17_n05_088 i)) (Z := z_k17_n05_088) (D := D_k17_n05_088) (t := plan_k17_n05_088)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_088 htracks
  exact hp.trans (price_k17_n05_088 hdet)

#print axioms rows_k17_n05_088

#print axioms normalized_k17_n05_088

#print axioms height_k17_n05_088

#print axioms evaluate_k17_n05_088

#print axioms chopped_k17_n05_088

#print axioms price_k17_n05_088

#print axioms sheet_k17_n05_088

def z_k17_n05_089 : intRows 5 := ![![10284,12429,12429,12429,12429],![10080,12480,12480,12480,12480],![10284,12276,12480,12480,12480],![10284,12378,12378,12480,12480],![10284,12412,12412,12412,12480]]

def a_k17_n05_089 : digs 5 := ![349380000000000,349380000000000,349380000000000,349380000000000,349380000000000]

def plan_k17_n05_089 : MidPlan 5 3 := (.node 1 2 (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 1 3 (.node 0 2 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k17_n05_089 : ∀ i, ∑ j, z_k17_n05_089 i j = 60000 := by
  decide +kernel

theorem normalized_k17_n05_089 : normalized (scaleRows 60000 z_k17_n05_089) :=
  normalized_of_rows (by decide) rows_k17_n05_089

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_089 : a_k17_n05_089 = fun i => ExtD.bitHeight 17 18290559 1 0 60000 (z_k17_n05_089 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_089 : wideNumer (10^18) plan_k17_n05_089 60000 z_k17_n05_089 a_k17_n05_089 = some 63655303507595241460720016155206912000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_089 : Chopped (scaleRows 60000 z_k17_n05_089) (scaleVec 360000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 60000 (z_k17_n05_089 i))) ((63655303507595241460720016155206912000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 360000000000000) := by
  rw [←height_k17_n05_089]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_089

theorem price_k17_n05_089 (hdet : (fullMatrix (scaleRows 60000 z_k17_n05_089)).det = (4329728640000:ℤ) / (60000^5:ℤ)) :
    jac (scaleRows 60000 z_k17_n05_089) * (normVol 4 * ((63655303507595241460720016155206912000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 360000000000000)) ≤
      (105983:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_089 hdet (by decide +kernel)

theorem sheet_k17_n05_089 (hf : FiniteKK 17 4) {D_k17_n05_089 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_089)
    (hasc : D_k17_n05_089 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_089, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 60000 z_k17_n05_089)).det = (4329728640000:ℤ) / (60000^5:ℤ)) :
    sheet 17 (shell (scaleRows 60000 z_k17_n05_089) ∩ D_k17_n05_089) ≤ (105983:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_089 60000 z_k17_n05_089 (fun i => ExtD.bitHeight 17 18290559 1 0 60000 (z_k17_n05_089 i)) = some 63655303507595241460720016155206912000000000000000000000 := by
    rw [←height_k17_n05_089]
    exact evaluate_k17_n05_089
  have htracks : tracks 17 D_k17_n05_089 (scaleRows 60000 z_k17_n05_089) (scaleVec 360000000000000 (fun i => ExtD.bitHeight 17 18290559 1 0 60000 (z_k17_n05_089 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 60000) (Z := z_k17_n05_089) (D := D_k17_n05_089)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_089 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 60000) (e := 360000000000000)
    (c := 63655303507595241460720016155206912000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 1 0 60000 (z_k17_n05_089 i)) (Z := z_k17_n05_089) (D := D_k17_n05_089) (t := plan_k17_n05_089)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_089 htracks
  exact hp.trans (price_k17_n05_089 hdet)

#print axioms rows_k17_n05_089

#print axioms normalized_k17_n05_089

#print axioms height_k17_n05_089

#print axioms evaluate_k17_n05_089

#print axioms chopped_k17_n05_089

#print axioms price_k17_n05_089

#print axioms sheet_k17_n05_089

def z_k17_n05_090 : intRows 5 := ![![98139,98139,134574,134574,134574],![102840,102840,131440,131440,131440],![102840,102840,125172,134574,134574],![102840,102840,125172,125172,143976],![93438,102840,134574,134574,134574]]

def a_k17_n05_090 : digs 5 := ![-469800000000000,-469800000000000,-469800000000000,-469800000000000,-469800000000000]

def plan_k17_n05_090 : MidPlan 5 3 := (.node 3 4 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k17_n05_090 : ∀ i, ∑ j, z_k17_n05_090 i j = 600000 := by
  decide +kernel

theorem normalized_k17_n05_090 : normalized (scaleRows 600000 z_k17_n05_090) :=
  normalized_of_rows (by decide) rows_k17_n05_090

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n05_090 : a_k17_n05_090 = fun i => ExtD.bitHeight 17 18290559 2 0 600000 (z_k17_n05_090 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n05_090 : wideNumer (10^18) plan_k17_n05_090 600000 z_k17_n05_090 a_k17_n05_090 = some 202963623750809278132882893268930560000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n05_090 : Chopped (scaleRows 600000 z_k17_n05_090) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 17 18290559 2 0 600000 (z_k17_n05_090 i))) ((202963623750809278132882893268930560000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k17_n05_090]
  exact run_wide (by decide) (by decide) evaluate_k17_n05_090

theorem price_k17_n05_090 (hdet : (fullMatrix (scaleRows 600000 z_k17_n05_090)).det = (1562827278588163200000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k17_n05_090) * (normVol 4 * ((202963623750809278132882893268930560000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (12197405:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n05_090 hdet (by decide +kernel)

theorem sheet_k17_n05_090 (hf : FiniteKK 17 4) {D_k17_n05_090 : Set (cube 4)} (hmeas : MeasurableSet D_k17_n05_090)
    (hasc : D_k17_n05_090 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k17_n05_090, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 2 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 600000 z_k17_n05_090)).det = (1562827278588163200000:ℤ) / (600000^5:ℤ)) :
    sheet 17 (shell (scaleRows 600000 z_k17_n05_090) ∩ D_k17_n05_090) ≤ (12197405:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n05_090 600000 z_k17_n05_090 (fun i => ExtD.bitHeight 17 18290559 2 0 600000 (z_k17_n05_090 i)) = some 202963623750809278132882893268930560000000000000000000000 := by
    rw [←height_k17_n05_090]
    exact evaluate_k17_n05_090
  have htracks : tracks 17 D_k17_n05_090 (scaleRows 600000 z_k17_n05_090) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 17 18290559 2 0 600000 (z_k17_n05_090 i))) := by
    exact ExtD.family5_tracks (k := 17) (T := 18290559) (q := 2) (r := 0)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k17_n05_090) (D := D_k17_n05_090)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k17_n05_090 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 202963623750809278132882893268930560000000000000000000000) (A := fun i => ExtD.bitHeight 17 18290559 2 0 600000 (z_k17_n05_090 i)) (Z := z_k17_n05_090) (D := D_k17_n05_090) (t := plan_k17_n05_090)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n05_090 htracks
  exact hp.trans (price_k17_n05_090 hdet)

#print axioms rows_k17_n05_090

#print axioms normalized_k17_n05_090

#print axioms height_k17_n05_090

#print axioms evaluate_k17_n05_090

#print axioms chopped_k17_n05_090

#print axioms price_k17_n05_090

#print axioms sheet_k17_n05_090

set_option maxRecDepth 16384 in
theorem units_k17_n05 : (6538927+5178531368+22291723+283455649+136734144+3255323975+1626164834+884850110+37575814513+18777892475+9121653880+5181552074+51474928176+2164389749+25492183714+137705709+1619827632+18686924009+321928122+66450870+8456792+1080975+154236+2523772+1020919+983496+972057+1042103+83125339537+5300309964+5246340423+354785399+351004478+363657083+10112618+10482144+10473350+533039356+531967581+26052136622+1159527933+1157626521+56687373877+34404133473+34378081864+2970796773+861062944+34690495652+42107823077+3629845017+17423080474+29877839333+1385943181+55816005914+67703955743+5845134036+28017909908+48108757535+43756519659+3774804411+339664676+437323776+3598615274+32200805593+9479743+51691014+425174923+3803898387+4817180498+9499444121+3300268932+3181197513+3149764705+110363290+115218270+114291542+5928471279+5855641377+500044002+9609681480+9486039631+809683654+9478107460+809198303+69811816+11074448351+946545204+81736955+7319423+105983+12197405) = rate 17 3 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k17_n05
    (hdet_k17_n05_000 : (fullMatrix (scaleRows 100000 z_k17_n05_000)).det = (186779552400000:ℤ) / (100000^5:ℤ))
    (hdet_k17_n05_001 : (fullMatrix (scaleRows 300000 z_k17_n05_001)).det = (-300418542920250000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_002 : (fullMatrix (scaleRows 300000 z_k17_n05_002)).det = (-1380971773893600000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_003 : (fullMatrix (scaleRows 150000 z_k17_n05_003)).det = (-549011694798000000:ℤ) / (150000^5:ℤ))
    (hdet_k17_n05_004 : (fullMatrix (scaleRows 150000 z_k17_n05_004)).det = (257021373435750000:ℤ) / (150000^5:ℤ))
    (hdet_k17_n05_005 : (fullMatrix (scaleRows 300000 z_k17_n05_005)).det = (204468168504600000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_006 : (fullMatrix (scaleRows 300000 z_k17_n05_006)).det = (-99803343787560000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_007 : (fullMatrix (scaleRows 300000 z_k17_n05_007)).det = (53080412956200000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_008 : (fullMatrix (scaleRows 300000 z_k17_n05_008)).det = (-2486305110217500000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_009 : (fullMatrix (scaleRows 300000 z_k17_n05_009)).det = (1213595081770500000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_010 : (fullMatrix (scaleRows 300000 z_k17_n05_010)).det = (-592370186766300000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_011 : (fullMatrix (scaleRows 300000 z_k17_n05_011)).det = (315052110913500000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_012 : (fullMatrix (scaleRows 600000 z_k17_n05_012)).det = (127147059227412230400000:ℤ) / (600000^5:ℤ))
    (hdet_k17_n05_013 : (fullMatrix (scaleRows 300000 z_k17_n05_013)).det = (-163154095444720800000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_014 : (fullMatrix (scaleRows 300000 z_k17_n05_014)).det = (1940461943268420000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_015 : (fullMatrix (scaleRows 300000 z_k17_n05_015)).det = (10274304739557600000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_016 : (fullMatrix (scaleRows 300000 z_k17_n05_016)).det = (-122196732397740000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_017 : (fullMatrix (scaleRows 300000 z_k17_n05_017)).det = (1485895640550750000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_018 : (fullMatrix (scaleRows 600000 z_k17_n05_018)).det = (-2527627342120617600000:ℤ) / (600000^5:ℤ))
    (hdet_k17_n05_019 : (fullMatrix (scaleRows 200000 z_k17_n05_019)).det = (2094217566220800000:ℤ) / (200000^5:ℤ))
    (hdet_k17_n05_020 : (fullMatrix (scaleRows 200000 z_k17_n05_020)).det = (-261073871769600000:ℤ) / (200000^5:ℤ))
    (hdet_k17_n05_021 : (fullMatrix (scaleRows 100000 z_k17_n05_021)).det = (1017079833600000:ℤ) / (100000^5:ℤ))
    (hdet_k17_n05_022 : (fullMatrix (scaleRows 50000 z_k17_n05_022)).det = (-4526598400000:ℤ) / (50000^5:ℤ))
    (hdet_k17_n05_023 : (fullMatrix (scaleRows 100000 z_k17_n05_023)).det = (-93389776200000:ℤ) / (100000^5:ℤ))
    (hdet_k17_n05_024 : (fullMatrix (scaleRows 200000 z_k17_n05_024)).det = (68196136982400000:ℤ) / (200000^5:ℤ))
    (hdet_k17_n05_025 : (fullMatrix (scaleRows 200000 z_k17_n05_025)).det = (66701900563200000:ℤ) / (200000^5:ℤ))
    (hdet_k17_n05_026 : (fullMatrix (scaleRows 200000 z_k17_n05_026)).det = (-66701900563200000:ℤ) / (200000^5:ℤ))
    (hdet_k17_n05_027 : (fullMatrix (scaleRows 200000 z_k17_n05_027)).det = (69690373401600000:ℤ) / (200000^5:ℤ))
    (hdet_k17_n05_028 : (fullMatrix (scaleRows 300000 z_k17_n05_028)).det = (-5701701393863809200000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_029 : (fullMatrix (scaleRows 300000 z_k17_n05_029)).det = (359053307824352400000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_030 : (fullMatrix (scaleRows 300000 z_k17_n05_030)).det = (-359053307824352400000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_031 : (fullMatrix (scaleRows 100000 z_k17_n05_031)).det = (-97216885684800000:ℤ) / (100000^5:ℤ))
    (hdet_k17_n05_032 : (fullMatrix (scaleRows 100000 z_k17_n05_032)).det = (97216885684800000:ℤ) / (100000^5:ℤ))
    (hdet_k17_n05_033 : (fullMatrix (scaleRows 100000 z_k17_n05_033)).det = (-101572534022400000:ℤ) / (100000^5:ℤ))
    (hdet_k17_n05_034 : (fullMatrix (scaleRows 300000 z_k17_n05_034)).det = (76455087699600000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_035 : (fullMatrix (scaleRows 300000 z_k17_n05_035)).det = (-79480113505200000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_036 : (fullMatrix (scaleRows 300000 z_k17_n05_036)).det = (79480113505200000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_037 : (fullMatrix (scaleRows 300000 z_k17_n05_037)).det = (4424426253864000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_038 : (fullMatrix (scaleRows 300000 z_k17_n05_038)).det = (-4424426253864000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_039 : (fullMatrix (scaleRows 300000 z_k17_n05_039)).det = (236920889723040000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_040 : (fullMatrix (scaleRows 300000 z_k17_n05_040)).det = (-9672435467031600000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_041 : (fullMatrix (scaleRows 300000 z_k17_n05_041)).det = (9672435467031600000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_042 : (fullMatrix (scaleRows 300000 z_k17_n05_042)).det = (-517943318557176000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_043 : (fullMatrix (scaleRows 300000 z_k17_n05_043)).det = (287848993547127600000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_044 : (fullMatrix (scaleRows 300000 z_k17_n05_044)).det = (287848993547127600000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_045 : (fullMatrix (scaleRows 300000 z_k17_n05_045)).det = (-27200849862708000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_046 : (fullMatrix (scaleRows 300000 z_k17_n05_046)).det = (7192357979549400000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_047 : (fullMatrix (scaleRows 300000 z_k17_n05_047)).det = (-290329071034609800000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_048 : (fullMatrix (scaleRows 300000 z_k17_n05_048)).det = (-385139169227484000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_049 : (fullMatrix (scaleRows 300000 z_k17_n05_049)).det = (36394474023720000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_050 : (fullMatrix (scaleRows 300000 z_k17_n05_050)).det = (160004999192400000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_051 : (fullMatrix (scaleRows 300000 z_k17_n05_051)).det = (-300063109716000000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_052 : (fullMatrix (scaleRows 300000 z_k17_n05_052)).det = (-10681836344499600000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_053 : (fullMatrix (scaleRows 300000 z_k17_n05_053)).det = (431186494284673200000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_054 : (fullMatrix (scaleRows 300000 z_k17_n05_054)).det = (571995107479656000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_055 : (fullMatrix (scaleRows 300000 z_k17_n05_055)).det = (-54051788922480000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_056 : (fullMatrix (scaleRows 300000 z_k17_n05_056)).det = (-237633780261600000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_057 : (fullMatrix (scaleRows 300000 z_k17_n05_057)).det = (445643145144000000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_058 : (fullMatrix (scaleRows 300000 z_k17_n05_058)).det = (-317888483358675600000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_059 : (fullMatrix (scaleRows 300000 z_k17_n05_059)).det = (30039489811548000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_060 : (fullMatrix (scaleRows 300000 z_k17_n05_060)).det = (-2937385353240000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_061 : (fullMatrix (scaleRows 150000 z_k17_n05_061)).det = (137884472100000000:ℤ) / (150000^5:ℤ))
    (hdet_k17_n05_062 : (fullMatrix (scaleRows 150000 z_k17_n05_062)).det = (-1136822130000000000:ℤ) / (150000^5:ℤ))
    (hdet_k17_n05_063 : (fullMatrix (scaleRows 150000 z_k17_n05_063)).det = (10193652000000000000:ℤ) / (150000^5:ℤ))
    (hdet_k17_n05_064 : (fullMatrix (scaleRows 60000 z_k17_n05_064)).det = (36420658560000:ℤ) / (60000^5:ℤ))
    (hdet_k17_n05_065 : (fullMatrix (scaleRows 30000 z_k17_n05_065)).det = (-6217430400000:ℤ) / (30000^5:ℤ))
    (hdet_k17_n05_066 : (fullMatrix (scaleRows 30000 z_k17_n05_066)).det = (51261120000000:ℤ) / (30000^5:ℤ))
    (hdet_k17_n05_067 : (fullMatrix (scaleRows 15000 z_k17_n05_067)).det = (-14364000000000:ℤ) / (15000^5:ℤ))
    (hdet_k17_n05_068 : (fullMatrix (scaleRows 100000 z_k17_n05_068)).det = (-1408362111376200000:ℤ) / (100000^5:ℤ))
    (hdet_k17_n05_069 : (fullMatrix (scaleRows 300000 z_k17_n05_069)).det = (768919026774564000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_070 : (fullMatrix (scaleRows 300000 z_k17_n05_070)).det = (-246551281963524000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_071 : (fullMatrix (scaleRows 300000 z_k17_n05_071)).det = (-228140867885796000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_072 : (fullMatrix (scaleRows 300000 z_k17_n05_072)).det = (237167500820652000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_073 : (fullMatrix (scaleRows 300000 z_k17_n05_073)).det = (-8873722759456800000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_074 : (fullMatrix (scaleRows 300000 z_k17_n05_074)).det = (9224820915861600000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_075 : (fullMatrix (scaleRows 300000 z_k17_n05_075)).det = (-9224820915861600000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_076 : (fullMatrix (scaleRows 300000 z_k17_n05_076)).det = (-513518892303312000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_077 : (fullMatrix (scaleRows 300000 z_k17_n05_077)).det = (513518892303312000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_078 : (fullMatrix (scaleRows 300000 z_k17_n05_078)).det = (-48525965364960000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_079 : (fullMatrix (scaleRows 100000 z_k17_n05_079)).det = (3435298554416400000:ℤ) / (100000^5:ℤ))
    (hdet_k17_n05_080 : (fullMatrix (scaleRows 100000 z_k17_n05_080)).det = (-3435298554416400000:ℤ) / (100000^5:ℤ))
    (hdet_k17_n05_081 : (fullMatrix (scaleRows 100000 z_k17_n05_081)).det = (324625210812000000:ℤ) / (100000^5:ℤ))
    (hdet_k17_n05_082 : (fullMatrix (scaleRows 100000 z_k17_n05_082)).det = (-3435298554416400000:ℤ) / (100000^5:ℤ))
    (hdet_k17_n05_083 : (fullMatrix (scaleRows 100000 z_k17_n05_083)).det = (324625210812000000:ℤ) / (100000^5:ℤ))
    (hdet_k17_n05_084 : (fullMatrix (scaleRows 100000 z_k17_n05_084)).det = (-30676089960000000:ℤ) / (100000^5:ℤ))
    (hdet_k17_n05_085 : (fullMatrix (scaleRows 100000 z_k17_n05_085)).det = (3793801165988400000:ℤ) / (100000^5:ℤ))
    (hdet_k17_n05_086 : (fullMatrix (scaleRows 100000 z_k17_n05_086)).det = (-358502611572000000:ℤ) / (100000^5:ℤ))
    (hdet_k17_n05_087 : (fullMatrix (scaleRows 100000 z_k17_n05_087)).det = (33877400760000000:ℤ) / (100000^5:ℤ))
    (hdet_k17_n05_088 : (fullMatrix (scaleRows 300000 z_k17_n05_088)).det = (-804979328400000000:ℤ) / (300000^5:ℤ))
    (hdet_k17_n05_089 : (fullMatrix (scaleRows 60000 z_k17_n05_089)).det = (4329728640000:ℤ) / (60000^5:ℤ))
    (hdet_k17_n05_090 : (fullMatrix (scaleRows 600000 z_k17_n05_090)).det = (1562827278588163200000:ℤ) / (600000^5:ℤ)) :
    (jac (scaleRows 100000 z_k17_n05_000) * (normVol 4 * ((3252221642939506490659242660394556160000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 300000 z_k17_n05_001) * (normVol 4 * ((3502125112210627028429839778280299520000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_002) * (normVol 4 * ((3279522406840618604079227419229299200000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 150000 z_k17_n05_003) * (normVol 4 * ((819493156194806229421970862181287360000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 150000 z_k17_n05_004) * (normVol 4 * ((844402567498616284811771826787067520000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 300000 z_k17_n05_005) * (normVol 4 * ((3234597831614836915675756308806929920000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_006) * (normVol 4 * ((3310329729036255045265056008878583040000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_007) * (normVol 4 * ((3386781642960821134131842293145786880000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_008) * (normVol 4 * ((3070476387872680116236217685378018560000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_009) * (normVol 4 * ((3143582202595370338575629736614380800000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_010) * (normVol 4 * ((3128471314695392614887329046529896960000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_011) * (normVol 4 * ((3341406049127699542690362515932861440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 600000 z_k17_n05_012) * (normVol 4 * ((10528128579193775300522224971568189440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 300000 z_k17_n05_013) * (normVol 4 * ((2695189274880088906677355416262241280000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_014) * (normVol 4 * ((2669031449546666840276985285240176640000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_015) * (normVol 4 * ((2723022837598643144822598216514087680000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_016) * (normVol 4 * ((2693152781159187480889507500189853440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_017) * (normVol 4 * ((2555061112914669423016996672120423680000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 600000 z_k17_n05_018) * (normVol 4 * ((3312131884311972319044990407655920640000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 200000 z_k17_n05_019) * (normVol 4 * ((377304370992619729430849926081551360000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k17_n05_020) * (normVol 4 * ((385172423541205054845608702125670400000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 100000 z_k17_n05_021) * (normVol 4 * ((98733224667342092754931283912048640000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 50000 z_k17_n05_022) * (normVol 4 * ((24728910187961044499842902113827200000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 100000 z_k17_n05_023) * (normVol 4 * ((2510462422398235275886747498646676480000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 200000 z_k17_n05_024) * (normVol 4 * ((178009928629569552847449885216952320000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k17_n05_025) * (normVol 4 * ((175326265821124834407345853636300800000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k17_n05_026) * (normVol 4 * ((173287154734854149820770035479613440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k17_n05_027) * (normVol 4 * ((177807655156677843110213242831564800000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 300000 z_k17_n05_028) * (normVol 4 * ((2961970607122153746231476518247439360000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_029) * (normVol 4 * ((2999121893422079893634940611591255040000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_030) * (normVol 4 * ((2968583824230865180669652053548303360000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 100000 z_k17_n05_031) * (normVol 4 * ((339021336657000013464535692645196800000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k17_n05_032) * (normVol 4 * ((335408411972377674818577032687447040000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k17_n05_033) * (normVol 4 * ((332597332061038391835675899744686080000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 300000 z_k17_n05_034) * (normVol 4 * ((26872556165451748024195827647405376000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_035) * (normVol 4 * ((26794362177909496351073045797215264000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_036) * (normVol 4 * ((26771882691614788223428192211849184000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_037) * (normVol 4 * ((24476769371419965659437752015292896000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_038) * (normVol 4 * ((24427554252363998797551825055361760000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_039) * (normVol 4 * ((22340442620891643015181434046812576000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_040) * (normVol 4 * ((24355505933752172283449756604660096000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_041) * (normVol 4 * ((24315567378049657362404477178857376000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_042) * (normVol 4 * ((22235960009528911357543203802468416000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_043) * (normVol 4 * ((24282739998938287565732427364297152000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_044) * (normVol 4 * ((24264352544674206941097647749342560000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_045) * (normVol 4 * ((22189230996410650395071351351380896000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_046) * (normVol 4 * ((24322901741917225937396059835114496000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_047) * (normVol 4 * ((24275699995292400777835563923819040000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_048) * (normVol 4 * ((22212471391204748894539570819624608000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_049) * (normVol 4 * ((20263031345625768483898238841973536000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_050) * (normVol 4 * ((22122956826732222259344513177771456000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_051) * (normVol 4 * ((20229649720909201022397357599560224000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_052) * (normVol 4 * ((26360356969102506636012472420321248000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_053) * (normVol 4 * ((26299372589686466905689223040966976000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_054) * (normVol 4 * ((24047698102707657560586864034127616000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_055) * (normVol 4 * ((21970309935016604948670655062528384000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_056) * (normVol 4 * ((23954071354363204614498145010557824000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_057) * (normVol 4 * ((21932527950210780383025576024677376000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_058) * (normVol 4 * ((27965317753228154141785499216069760000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_059) * (normVol 4 * ((25530168586405237806731614853300928000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_060) * (normVol 4 * ((23493149329975530795808494033393216000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 150000 z_k17_n05_061) * (normVol 4 * ((5034189272231964543156680870071872000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 150000 z_k17_n05_062) * (normVol 4 * ((5024405834693471909871488675386368000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 150000 z_k17_n05_063) * (normVol 4 * ((5013935528758215699913699208720112000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 60000 z_k17_n05_064) * (normVol 4 * ((676878154844781493911503961578177280000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 360000000000000))+jac (scaleRows 30000 z_k17_n05_065) * (normVol 4 * ((168910208333937680376722921744486400000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 180000000000000))+jac (scaleRows 30000 z_k17_n05_066) * (normVol 4 * ((168512193504506480577901099493996160000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 180000000000000))+jac (scaleRows 15000 z_k17_n05_067) * (normVol 4 * ((42033477579911293183982306785725840000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 90000000000000))+jac (scaleRows 100000 z_k17_n05_068) * (normVol 4 * ((317747092091443529294095849432650240000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 300000 z_k17_n05_069) * (normVol 4 * ((2509974827901958958474178108519210240000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_070) * (normVol 4 * ((2719529957052427396627925528190082560000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_071) * (normVol 4 * ((2832952717362153604873100728589637120000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_072) * (normVol 4 * ((2698203592458375346226860912690122240000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_073) * (normVol 4 * ((2526798219445137376940303927879228160000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_074) * (normVol 4 * ((2537553369607288482122612204097692160000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_075) * (normVol 4 * ((2517143226765743603797009652791411200000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_076) * (normVol 4 * ((2345514248642969589365902885149530880000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_077) * (normVol 4 * ((2316700147192241464179770073809011200000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n05_078) * (normVol 4 * ((2093561964988564775065198837530370560000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 100000 z_k17_n05_079) * (normVol 4 * ((259864828903839207131013486602833920000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k17_n05_080) * (normVol 4 * ((256521308314092735703206695830917120000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k17_n05_081) * (normVol 4 * ((231705383791763425150867094475217920000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k17_n05_082) * (normVol 4 * ((256306806697204309213882757617505280000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k17_n05_083) * (normVol 4 * ((231566491884440857342241474129664000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k17_n05_084) * (normVol 4 * ((211413115305569316976108116706874880000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k17_n05_085) * (normVol 4 * ((271175553039138365054138523888407040000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k17_n05_086) * (normVol 4 * ((245274293663077749328492406461094400000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k17_n05_087) * (normVol 4 * ((224135870439783564508059766143797760000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 300000 z_k17_n05_088) * (normVol 4 * ((1847327389257698538186463568786845440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 60000 z_k17_n05_089) * (normVol 4 * ((63655303507595241460720016155206912000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 360000000000000))+jac (scaleRows 600000 z_k17_n05_090) * (normVol 4 * ((202963623750809278132882893268930560000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))) ≤ (rate 17 3:ℝ) / 10^14 := by
  calc
    _ ≤ ((6538927:ℝ) / 10^14+(5178531368:ℝ) / 10^14+(22291723:ℝ) / 10^14+(283455649:ℝ) / 10^14+(136734144:ℝ) / 10^14+(3255323975:ℝ) / 10^14+(1626164834:ℝ) / 10^14+(884850110:ℝ) / 10^14+(37575814513:ℝ) / 10^14+(18777892475:ℝ) / 10^14+(9121653880:ℝ) / 10^14+(5181552074:ℝ) / 10^14+(51474928176:ℝ) / 10^14+(2164389749:ℝ) / 10^14+(25492183714:ℝ) / 10^14+(137705709:ℝ) / 10^14+(1619827632:ℝ) / 10^14+(18686924009:ℝ) / 10^14+(321928122:ℝ) / 10^14+(66450870:ℝ) / 10^14+(8456792:ℝ) / 10^14+(1080975:ℝ) / 10^14+(154236:ℝ) / 10^14+(2523772:ℝ) / 10^14+(1020919:ℝ) / 10^14+(983496:ℝ) / 10^14+(972057:ℝ) / 10^14+(1042103:ℝ) / 10^14+(83125339537:ℝ) / 10^14+(5300309964:ℝ) / 10^14+(5246340423:ℝ) / 10^14+(354785399:ℝ) / 10^14+(351004478:ℝ) / 10^14+(363657083:ℝ) / 10^14+(10112618:ℝ) / 10^14+(10482144:ℝ) / 10^14+(10473350:ℝ) / 10^14+(533039356:ℝ) / 10^14+(531967581:ℝ) / 10^14+(26052136622:ℝ) / 10^14+(1159527933:ℝ) / 10^14+(1157626521:ℝ) / 10^14+(56687373877:ℝ) / 10^14+(34404133473:ℝ) / 10^14+(34378081864:ℝ) / 10^14+(2970796773:ℝ) / 10^14+(861062944:ℝ) / 10^14+(34690495652:ℝ) / 10^14+(42107823077:ℝ) / 10^14+(3629845017:ℝ) / 10^14+(17423080474:ℝ) / 10^14+(29877839333:ℝ) / 10^14+(1385943181:ℝ) / 10^14+(55816005914:ℝ) / 10^14+(67703955743:ℝ) / 10^14+(5845134036:ℝ) / 10^14+(28017909908:ℝ) / 10^14+(48108757535:ℝ) / 10^14+(43756519659:ℝ) / 10^14+(3774804411:ℝ) / 10^14+(339664676:ℝ) / 10^14+(437323776:ℝ) / 10^14+(3598615274:ℝ) / 10^14+(32200805593:ℝ) / 10^14+(9479743:ℝ) / 10^14+(51691014:ℝ) / 10^14+(425174923:ℝ) / 10^14+(3803898387:ℝ) / 10^14+(4817180498:ℝ) / 10^14+(9499444121:ℝ) / 10^14+(3300268932:ℝ) / 10^14+(3181197513:ℝ) / 10^14+(3149764705:ℝ) / 10^14+(110363290:ℝ) / 10^14+(115218270:ℝ) / 10^14+(114291542:ℝ) / 10^14+(5928471279:ℝ) / 10^14+(5855641377:ℝ) / 10^14+(500044002:ℝ) / 10^14+(9609681480:ℝ) / 10^14+(9486039631:ℝ) / 10^14+(809683654:ℝ) / 10^14+(9478107460:ℝ) / 10^14+(809198303:ℝ) / 10^14+(69811816:ℝ) / 10^14+(11074448351:ℝ) / 10^14+(946545204:ℝ) / 10^14+(81736955:ℝ) / 10^14+(7319423:ℝ) / 10^14+(105983:ℝ) / 10^14+(12197405:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k17_n05_000 hdet_k17_n05_000) (price_k17_n05_001 hdet_k17_n05_001)) (price_k17_n05_002 hdet_k17_n05_002)) (price_k17_n05_003 hdet_k17_n05_003)) (price_k17_n05_004 hdet_k17_n05_004)) (price_k17_n05_005 hdet_k17_n05_005)) (price_k17_n05_006 hdet_k17_n05_006)) (price_k17_n05_007 hdet_k17_n05_007)) (price_k17_n05_008 hdet_k17_n05_008)) (price_k17_n05_009 hdet_k17_n05_009)) (price_k17_n05_010 hdet_k17_n05_010)) (price_k17_n05_011 hdet_k17_n05_011)) (price_k17_n05_012 hdet_k17_n05_012)) (price_k17_n05_013 hdet_k17_n05_013)) (price_k17_n05_014 hdet_k17_n05_014)) (price_k17_n05_015 hdet_k17_n05_015)) (price_k17_n05_016 hdet_k17_n05_016)) (price_k17_n05_017 hdet_k17_n05_017)) (price_k17_n05_018 hdet_k17_n05_018)) (price_k17_n05_019 hdet_k17_n05_019)) (price_k17_n05_020 hdet_k17_n05_020)) (price_k17_n05_021 hdet_k17_n05_021)) (price_k17_n05_022 hdet_k17_n05_022)) (price_k17_n05_023 hdet_k17_n05_023)) (price_k17_n05_024 hdet_k17_n05_024)) (price_k17_n05_025 hdet_k17_n05_025)) (price_k17_n05_026 hdet_k17_n05_026)) (price_k17_n05_027 hdet_k17_n05_027)) (price_k17_n05_028 hdet_k17_n05_028)) (price_k17_n05_029 hdet_k17_n05_029)) (price_k17_n05_030 hdet_k17_n05_030)) (price_k17_n05_031 hdet_k17_n05_031)) (price_k17_n05_032 hdet_k17_n05_032)) (price_k17_n05_033 hdet_k17_n05_033)) (price_k17_n05_034 hdet_k17_n05_034)) (price_k17_n05_035 hdet_k17_n05_035)) (price_k17_n05_036 hdet_k17_n05_036)) (price_k17_n05_037 hdet_k17_n05_037)) (price_k17_n05_038 hdet_k17_n05_038)) (price_k17_n05_039 hdet_k17_n05_039)) (price_k17_n05_040 hdet_k17_n05_040)) (price_k17_n05_041 hdet_k17_n05_041)) (price_k17_n05_042 hdet_k17_n05_042)) (price_k17_n05_043 hdet_k17_n05_043)) (price_k17_n05_044 hdet_k17_n05_044)) (price_k17_n05_045 hdet_k17_n05_045)) (price_k17_n05_046 hdet_k17_n05_046)) (price_k17_n05_047 hdet_k17_n05_047)) (price_k17_n05_048 hdet_k17_n05_048)) (price_k17_n05_049 hdet_k17_n05_049)) (price_k17_n05_050 hdet_k17_n05_050)) (price_k17_n05_051 hdet_k17_n05_051)) (price_k17_n05_052 hdet_k17_n05_052)) (price_k17_n05_053 hdet_k17_n05_053)) (price_k17_n05_054 hdet_k17_n05_054)) (price_k17_n05_055 hdet_k17_n05_055)) (price_k17_n05_056 hdet_k17_n05_056)) (price_k17_n05_057 hdet_k17_n05_057)) (price_k17_n05_058 hdet_k17_n05_058)) (price_k17_n05_059 hdet_k17_n05_059)) (price_k17_n05_060 hdet_k17_n05_060)) (price_k17_n05_061 hdet_k17_n05_061)) (price_k17_n05_062 hdet_k17_n05_062)) (price_k17_n05_063 hdet_k17_n05_063)) (price_k17_n05_064 hdet_k17_n05_064)) (price_k17_n05_065 hdet_k17_n05_065)) (price_k17_n05_066 hdet_k17_n05_066)) (price_k17_n05_067 hdet_k17_n05_067)) (price_k17_n05_068 hdet_k17_n05_068)) (price_k17_n05_069 hdet_k17_n05_069)) (price_k17_n05_070 hdet_k17_n05_070)) (price_k17_n05_071 hdet_k17_n05_071)) (price_k17_n05_072 hdet_k17_n05_072)) (price_k17_n05_073 hdet_k17_n05_073)) (price_k17_n05_074 hdet_k17_n05_074)) (price_k17_n05_075 hdet_k17_n05_075)) (price_k17_n05_076 hdet_k17_n05_076)) (price_k17_n05_077 hdet_k17_n05_077)) (price_k17_n05_078 hdet_k17_n05_078)) (price_k17_n05_079 hdet_k17_n05_079)) (price_k17_n05_080 hdet_k17_n05_080)) (price_k17_n05_081 hdet_k17_n05_081)) (price_k17_n05_082 hdet_k17_n05_082)) (price_k17_n05_083 hdet_k17_n05_083)) (price_k17_n05_084 hdet_k17_n05_084)) (price_k17_n05_085 hdet_k17_n05_085)) (price_k17_n05_086 hdet_k17_n05_086)) (price_k17_n05_087 hdet_k17_n05_087)) (price_k17_n05_088 hdet_k17_n05_088)) (price_k17_n05_089 hdet_k17_n05_089)) (price_k17_n05_090 hdet_k17_n05_090)
    _ = _ := by rw [←units_k17_n05]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k17_n05

#print axioms price_group_k17_n05

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k17_n05
    (hf : FiniteKK 17 4)
    {D_k17_n05_000 : Set (cube 4)}
    (hmeas_k17_n05_000 : MeasurableSet D_k17_n05_000)
    (hasc_k17_n05_000 : D_k17_n05_000 ⊆ ascending 4)
    (hgeom_k17_n05_000 : ∀ x ∈ D_k17_n05_000, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 2 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_000 : (fullMatrix (scaleRows 100000 z_k17_n05_000)).det = (186779552400000:ℤ) / (100000^5:ℤ))
    {D_k17_n05_001 : Set (cube 4)}
    (hmeas_k17_n05_001 : MeasurableSet D_k17_n05_001)
    (hasc_k17_n05_001 : D_k17_n05_001 ⊆ ascending 4)
    (hgeom_k17_n05_001 : ∀ x ∈ D_k17_n05_001, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_001 : (fullMatrix (scaleRows 300000 z_k17_n05_001)).det = (-300418542920250000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_002 : Set (cube 4)}
    (hmeas_k17_n05_002 : MeasurableSet D_k17_n05_002)
    (hasc_k17_n05_002 : D_k17_n05_002 ⊆ ascending 4)
    (hgeom_k17_n05_002 : ∀ x ∈ D_k17_n05_002, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_002 : (fullMatrix (scaleRows 300000 z_k17_n05_002)).det = (-1380971773893600000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_003 : Set (cube 4)}
    (hmeas_k17_n05_003 : MeasurableSet D_k17_n05_003)
    (hasc_k17_n05_003 : D_k17_n05_003 ⊆ ascending 4)
    (hgeom_k17_n05_003 : ∀ x ∈ D_k17_n05_003, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_003 : (fullMatrix (scaleRows 150000 z_k17_n05_003)).det = (-549011694798000000:ℤ) / (150000^5:ℤ))
    {D_k17_n05_004 : Set (cube 4)}
    (hmeas_k17_n05_004 : MeasurableSet D_k17_n05_004)
    (hasc_k17_n05_004 : D_k17_n05_004 ⊆ ascending 4)
    (hgeom_k17_n05_004 : ∀ x ∈ D_k17_n05_004, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_004 : (fullMatrix (scaleRows 150000 z_k17_n05_004)).det = (257021373435750000:ℤ) / (150000^5:ℤ))
    {D_k17_n05_005 : Set (cube 4)}
    (hmeas_k17_n05_005 : MeasurableSet D_k17_n05_005)
    (hasc_k17_n05_005 : D_k17_n05_005 ⊆ ascending 4)
    (hgeom_k17_n05_005 : ∀ x ∈ D_k17_n05_005, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_005 : (fullMatrix (scaleRows 300000 z_k17_n05_005)).det = (204468168504600000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_006 : Set (cube 4)}
    (hmeas_k17_n05_006 : MeasurableSet D_k17_n05_006)
    (hasc_k17_n05_006 : D_k17_n05_006 ⊆ ascending 4)
    (hgeom_k17_n05_006 : ∀ x ∈ D_k17_n05_006, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_006 : (fullMatrix (scaleRows 300000 z_k17_n05_006)).det = (-99803343787560000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_007 : Set (cube 4)}
    (hmeas_k17_n05_007 : MeasurableSet D_k17_n05_007)
    (hasc_k17_n05_007 : D_k17_n05_007 ⊆ ascending 4)
    (hgeom_k17_n05_007 : ∀ x ∈ D_k17_n05_007, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_007 : (fullMatrix (scaleRows 300000 z_k17_n05_007)).det = (53080412956200000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_008 : Set (cube 4)}
    (hmeas_k17_n05_008 : MeasurableSet D_k17_n05_008)
    (hasc_k17_n05_008 : D_k17_n05_008 ⊆ ascending 4)
    (hgeom_k17_n05_008 : ∀ x ∈ D_k17_n05_008, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_008 : (fullMatrix (scaleRows 300000 z_k17_n05_008)).det = (-2486305110217500000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_009 : Set (cube 4)}
    (hmeas_k17_n05_009 : MeasurableSet D_k17_n05_009)
    (hasc_k17_n05_009 : D_k17_n05_009 ⊆ ascending 4)
    (hgeom_k17_n05_009 : ∀ x ∈ D_k17_n05_009, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_009 : (fullMatrix (scaleRows 300000 z_k17_n05_009)).det = (1213595081770500000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_010 : Set (cube 4)}
    (hmeas_k17_n05_010 : MeasurableSet D_k17_n05_010)
    (hasc_k17_n05_010 : D_k17_n05_010 ⊆ ascending 4)
    (hgeom_k17_n05_010 : ∀ x ∈ D_k17_n05_010, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_010 : (fullMatrix (scaleRows 300000 z_k17_n05_010)).det = (-592370186766300000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_011 : Set (cube 4)}
    (hmeas_k17_n05_011 : MeasurableSet D_k17_n05_011)
    (hasc_k17_n05_011 : D_k17_n05_011 ⊆ ascending 4)
    (hgeom_k17_n05_011 : ∀ x ∈ D_k17_n05_011, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_011 : (fullMatrix (scaleRows 300000 z_k17_n05_011)).det = (315052110913500000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_012 : Set (cube 4)}
    (hmeas_k17_n05_012 : MeasurableSet D_k17_n05_012)
    (hasc_k17_n05_012 : D_k17_n05_012 ⊆ ascending 4)
    (hgeom_k17_n05_012 : ∀ x ∈ D_k17_n05_012, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 4 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_012 : (fullMatrix (scaleRows 600000 z_k17_n05_012)).det = (127147059227412230400000:ℤ) / (600000^5:ℤ))
    {D_k17_n05_013 : Set (cube 4)}
    (hmeas_k17_n05_013 : MeasurableSet D_k17_n05_013)
    (hasc_k17_n05_013 : D_k17_n05_013 ⊆ ascending 4)
    (hgeom_k17_n05_013 : ∀ x ∈ D_k17_n05_013, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 4 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_013 : (fullMatrix (scaleRows 300000 z_k17_n05_013)).det = (-163154095444720800000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_014 : Set (cube 4)}
    (hmeas_k17_n05_014 : MeasurableSet D_k17_n05_014)
    (hasc_k17_n05_014 : D_k17_n05_014 ⊆ ascending 4)
    (hgeom_k17_n05_014 : ∀ x ∈ D_k17_n05_014, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 4 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_014 : (fullMatrix (scaleRows 300000 z_k17_n05_014)).det = (1940461943268420000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_015 : Set (cube 4)}
    (hmeas_k17_n05_015 : MeasurableSet D_k17_n05_015)
    (hasc_k17_n05_015 : D_k17_n05_015 ⊆ ascending 4)
    (hgeom_k17_n05_015 : ∀ x ∈ D_k17_n05_015, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 4 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_015 : (fullMatrix (scaleRows 300000 z_k17_n05_015)).det = (10274304739557600000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_016 : Set (cube 4)}
    (hmeas_k17_n05_016 : MeasurableSet D_k17_n05_016)
    (hasc_k17_n05_016 : D_k17_n05_016 ⊆ ascending 4)
    (hgeom_k17_n05_016 : ∀ x ∈ D_k17_n05_016, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 4 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_016 : (fullMatrix (scaleRows 300000 z_k17_n05_016)).det = (-122196732397740000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_017 : Set (cube 4)}
    (hmeas_k17_n05_017 : MeasurableSet D_k17_n05_017)
    (hasc_k17_n05_017 : D_k17_n05_017 ⊆ ascending 4)
    (hgeom_k17_n05_017 : ∀ x ∈ D_k17_n05_017, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 17) (finish x) 4 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_017 : (fullMatrix (scaleRows 300000 z_k17_n05_017)).det = (1485895640550750000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_018 : Set (cube 4)}
    (hmeas_k17_n05_018 : MeasurableSet D_k17_n05_018)
    (hasc_k17_n05_018 : D_k17_n05_018 ⊆ ascending 4)
    (hgeom_k17_n05_018 : ∀ x ∈ D_k17_n05_018, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_1 ∧ ExtD.rankAt (zeta 17) (finish x) 2 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_018 : (fullMatrix (scaleRows 600000 z_k17_n05_018)).det = (-2527627342120617600000:ℤ) / (600000^5:ℤ))
    {D_k17_n05_019 : Set (cube 4)}
    (hmeas_k17_n05_019 : MeasurableSet D_k17_n05_019)
    (hasc_k17_n05_019 : D_k17_n05_019 ⊆ ascending 4)
    (hgeom_k17_n05_019 : ∀ x ∈ D_k17_n05_019, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_1 ∧ ExtD.rankAt (zeta 17) (finish x) 2 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_019 : (fullMatrix (scaleRows 200000 z_k17_n05_019)).det = (2094217566220800000:ℤ) / (200000^5:ℤ))
    {D_k17_n05_020 : Set (cube 4)}
    (hmeas_k17_n05_020 : MeasurableSet D_k17_n05_020)
    (hasc_k17_n05_020 : D_k17_n05_020 ⊆ ascending 4)
    (hgeom_k17_n05_020 : ∀ x ∈ D_k17_n05_020, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_1 ∧ ExtD.rankAt (zeta 17) (finish x) 2 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_020 : (fullMatrix (scaleRows 200000 z_k17_n05_020)).det = (-261073871769600000:ℤ) / (200000^5:ℤ))
    {D_k17_n05_021 : Set (cube 4)}
    (hmeas_k17_n05_021 : MeasurableSet D_k17_n05_021)
    (hasc_k17_n05_021 : D_k17_n05_021 ⊆ ascending 4)
    (hgeom_k17_n05_021 : ∀ x ∈ D_k17_n05_021, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_1 ∧ ExtD.rankAt (zeta 17) (finish x) 2 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_021 : (fullMatrix (scaleRows 100000 z_k17_n05_021)).det = (1017079833600000:ℤ) / (100000^5:ℤ))
    {D_k17_n05_022 : Set (cube 4)}
    (hmeas_k17_n05_022 : MeasurableSet D_k17_n05_022)
    (hasc_k17_n05_022 : D_k17_n05_022 ⊆ ascending 4)
    (hgeom_k17_n05_022 : ∀ x ∈ D_k17_n05_022, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_1 ∧ ExtD.rankAt (zeta 17) (finish x) 2 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_022 : (fullMatrix (scaleRows 50000 z_k17_n05_022)).det = (-4526598400000:ℤ) / (50000^5:ℤ))
    {D_k17_n05_023 : Set (cube 4)}
    (hmeas_k17_n05_023 : MeasurableSet D_k17_n05_023)
    (hasc_k17_n05_023 : D_k17_n05_023 ⊆ ascending 4)
    (hgeom_k17_n05_023 : ∀ x ∈ D_k17_n05_023, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_023 : (fullMatrix (scaleRows 100000 z_k17_n05_023)).det = (-93389776200000:ℤ) / (100000^5:ℤ))
    {D_k17_n05_024 : Set (cube 4)}
    (hmeas_k17_n05_024 : MeasurableSet D_k17_n05_024)
    (hasc_k17_n05_024 : D_k17_n05_024 ⊆ ascending 4)
    (hgeom_k17_n05_024 : ∀ x ∈ D_k17_n05_024, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 17) (finish x) 2 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_024 : (fullMatrix (scaleRows 200000 z_k17_n05_024)).det = (68196136982400000:ℤ) / (200000^5:ℤ))
    {D_k17_n05_025 : Set (cube 4)}
    (hmeas_k17_n05_025 : MeasurableSet D_k17_n05_025)
    (hasc_k17_n05_025 : D_k17_n05_025 ⊆ ascending 4)
    (hgeom_k17_n05_025 : ∀ x ∈ D_k17_n05_025, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 17) (finish x) 2 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_025 : (fullMatrix (scaleRows 200000 z_k17_n05_025)).det = (66701900563200000:ℤ) / (200000^5:ℤ))
    {D_k17_n05_026 : Set (cube 4)}
    (hmeas_k17_n05_026 : MeasurableSet D_k17_n05_026)
    (hasc_k17_n05_026 : D_k17_n05_026 ⊆ ascending 4)
    (hgeom_k17_n05_026 : ∀ x ∈ D_k17_n05_026, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 17) (finish x) 2 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_026 : (fullMatrix (scaleRows 200000 z_k17_n05_026)).det = (-66701900563200000:ℤ) / (200000^5:ℤ))
    {D_k17_n05_027 : Set (cube 4)}
    (hmeas_k17_n05_027 : MeasurableSet D_k17_n05_027)
    (hasc_k17_n05_027 : D_k17_n05_027 ⊆ ascending 4)
    (hgeom_k17_n05_027 : ∀ x ∈ D_k17_n05_027, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 17) (finish x) 2 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_027 : (fullMatrix (scaleRows 200000 z_k17_n05_027)).det = (69690373401600000:ℤ) / (200000^5:ℤ))
    {D_k17_n05_028 : Set (cube 4)}
    (hmeas_k17_n05_028 : MeasurableSet D_k17_n05_028)
    (hasc_k17_n05_028 : D_k17_n05_028 ⊆ ascending 4)
    (hgeom_k17_n05_028 : ∀ x ∈ D_k17_n05_028, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_028 : (fullMatrix (scaleRows 300000 z_k17_n05_028)).det = (-5701701393863809200000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_029 : Set (cube 4)}
    (hmeas_k17_n05_029 : MeasurableSet D_k17_n05_029)
    (hasc_k17_n05_029 : D_k17_n05_029 ⊆ ascending 4)
    (hgeom_k17_n05_029 : ∀ x ∈ D_k17_n05_029, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_029 : (fullMatrix (scaleRows 300000 z_k17_n05_029)).det = (359053307824352400000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_030 : Set (cube 4)}
    (hmeas_k17_n05_030 : MeasurableSet D_k17_n05_030)
    (hasc_k17_n05_030 : D_k17_n05_030 ⊆ ascending 4)
    (hgeom_k17_n05_030 : ∀ x ∈ D_k17_n05_030, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_030 : (fullMatrix (scaleRows 300000 z_k17_n05_030)).det = (-359053307824352400000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_031 : Set (cube 4)}
    (hmeas_k17_n05_031 : MeasurableSet D_k17_n05_031)
    (hasc_k17_n05_031 : D_k17_n05_031 ⊆ ascending 4)
    (hgeom_k17_n05_031 : ∀ x ∈ D_k17_n05_031, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_031 : (fullMatrix (scaleRows 100000 z_k17_n05_031)).det = (-97216885684800000:ℤ) / (100000^5:ℤ))
    {D_k17_n05_032 : Set (cube 4)}
    (hmeas_k17_n05_032 : MeasurableSet D_k17_n05_032)
    (hasc_k17_n05_032 : D_k17_n05_032 ⊆ ascending 4)
    (hgeom_k17_n05_032 : ∀ x ∈ D_k17_n05_032, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_032 : (fullMatrix (scaleRows 100000 z_k17_n05_032)).det = (97216885684800000:ℤ) / (100000^5:ℤ))
    {D_k17_n05_033 : Set (cube 4)}
    (hmeas_k17_n05_033 : MeasurableSet D_k17_n05_033)
    (hasc_k17_n05_033 : D_k17_n05_033 ⊆ ascending 4)
    (hgeom_k17_n05_033 : ∀ x ∈ D_k17_n05_033, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_033 : (fullMatrix (scaleRows 100000 z_k17_n05_033)).det = (-101572534022400000:ℤ) / (100000^5:ℤ))
    {D_k17_n05_034 : Set (cube 4)}
    (hmeas_k17_n05_034 : MeasurableSet D_k17_n05_034)
    (hasc_k17_n05_034 : D_k17_n05_034 ⊆ ascending 4)
    (hgeom_k17_n05_034 : ∀ x ∈ D_k17_n05_034, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_034 : (fullMatrix (scaleRows 300000 z_k17_n05_034)).det = (76455087699600000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_035 : Set (cube 4)}
    (hmeas_k17_n05_035 : MeasurableSet D_k17_n05_035)
    (hasc_k17_n05_035 : D_k17_n05_035 ⊆ ascending 4)
    (hgeom_k17_n05_035 : ∀ x ∈ D_k17_n05_035, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_035 : (fullMatrix (scaleRows 300000 z_k17_n05_035)).det = (-79480113505200000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_036 : Set (cube 4)}
    (hmeas_k17_n05_036 : MeasurableSet D_k17_n05_036)
    (hasc_k17_n05_036 : D_k17_n05_036 ⊆ ascending 4)
    (hgeom_k17_n05_036 : ∀ x ∈ D_k17_n05_036, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_036 : (fullMatrix (scaleRows 300000 z_k17_n05_036)).det = (79480113505200000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_037 : Set (cube 4)}
    (hmeas_k17_n05_037 : MeasurableSet D_k17_n05_037)
    (hasc_k17_n05_037 : D_k17_n05_037 ⊆ ascending 4)
    (hgeom_k17_n05_037 : ∀ x ∈ D_k17_n05_037, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_037 : (fullMatrix (scaleRows 300000 z_k17_n05_037)).det = (4424426253864000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_038 : Set (cube 4)}
    (hmeas_k17_n05_038 : MeasurableSet D_k17_n05_038)
    (hasc_k17_n05_038 : D_k17_n05_038 ⊆ ascending 4)
    (hgeom_k17_n05_038 : ∀ x ∈ D_k17_n05_038, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_038 : (fullMatrix (scaleRows 300000 z_k17_n05_038)).det = (-4424426253864000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_039 : Set (cube 4)}
    (hmeas_k17_n05_039 : MeasurableSet D_k17_n05_039)
    (hasc_k17_n05_039 : D_k17_n05_039 ⊆ ascending 4)
    (hgeom_k17_n05_039 : ∀ x ∈ D_k17_n05_039, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_039 : (fullMatrix (scaleRows 300000 z_k17_n05_039)).det = (236920889723040000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_040 : Set (cube 4)}
    (hmeas_k17_n05_040 : MeasurableSet D_k17_n05_040)
    (hasc_k17_n05_040 : D_k17_n05_040 ⊆ ascending 4)
    (hgeom_k17_n05_040 : ∀ x ∈ D_k17_n05_040, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_040 : (fullMatrix (scaleRows 300000 z_k17_n05_040)).det = (-9672435467031600000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_041 : Set (cube 4)}
    (hmeas_k17_n05_041 : MeasurableSet D_k17_n05_041)
    (hasc_k17_n05_041 : D_k17_n05_041 ⊆ ascending 4)
    (hgeom_k17_n05_041 : ∀ x ∈ D_k17_n05_041, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_041 : (fullMatrix (scaleRows 300000 z_k17_n05_041)).det = (9672435467031600000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_042 : Set (cube 4)}
    (hmeas_k17_n05_042 : MeasurableSet D_k17_n05_042)
    (hasc_k17_n05_042 : D_k17_n05_042 ⊆ ascending 4)
    (hgeom_k17_n05_042 : ∀ x ∈ D_k17_n05_042, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_042 : (fullMatrix (scaleRows 300000 z_k17_n05_042)).det = (-517943318557176000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_043 : Set (cube 4)}
    (hmeas_k17_n05_043 : MeasurableSet D_k17_n05_043)
    (hasc_k17_n05_043 : D_k17_n05_043 ⊆ ascending 4)
    (hgeom_k17_n05_043 : ∀ x ∈ D_k17_n05_043, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_043 : (fullMatrix (scaleRows 300000 z_k17_n05_043)).det = (287848993547127600000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_044 : Set (cube 4)}
    (hmeas_k17_n05_044 : MeasurableSet D_k17_n05_044)
    (hasc_k17_n05_044 : D_k17_n05_044 ⊆ ascending 4)
    (hgeom_k17_n05_044 : ∀ x ∈ D_k17_n05_044, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_044 : (fullMatrix (scaleRows 300000 z_k17_n05_044)).det = (287848993547127600000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_045 : Set (cube 4)}
    (hmeas_k17_n05_045 : MeasurableSet D_k17_n05_045)
    (hasc_k17_n05_045 : D_k17_n05_045 ⊆ ascending 4)
    (hgeom_k17_n05_045 : ∀ x ∈ D_k17_n05_045, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_045 : (fullMatrix (scaleRows 300000 z_k17_n05_045)).det = (-27200849862708000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_046 : Set (cube 4)}
    (hmeas_k17_n05_046 : MeasurableSet D_k17_n05_046)
    (hasc_k17_n05_046 : D_k17_n05_046 ⊆ ascending 4)
    (hgeom_k17_n05_046 : ∀ x ∈ D_k17_n05_046, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_046 : (fullMatrix (scaleRows 300000 z_k17_n05_046)).det = (7192357979549400000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_047 : Set (cube 4)}
    (hmeas_k17_n05_047 : MeasurableSet D_k17_n05_047)
    (hasc_k17_n05_047 : D_k17_n05_047 ⊆ ascending 4)
    (hgeom_k17_n05_047 : ∀ x ∈ D_k17_n05_047, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_047 : (fullMatrix (scaleRows 300000 z_k17_n05_047)).det = (-290329071034609800000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_048 : Set (cube 4)}
    (hmeas_k17_n05_048 : MeasurableSet D_k17_n05_048)
    (hasc_k17_n05_048 : D_k17_n05_048 ⊆ ascending 4)
    (hgeom_k17_n05_048 : ∀ x ∈ D_k17_n05_048, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_048 : (fullMatrix (scaleRows 300000 z_k17_n05_048)).det = (-385139169227484000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_049 : Set (cube 4)}
    (hmeas_k17_n05_049 : MeasurableSet D_k17_n05_049)
    (hasc_k17_n05_049 : D_k17_n05_049 ⊆ ascending 4)
    (hgeom_k17_n05_049 : ∀ x ∈ D_k17_n05_049, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_049 : (fullMatrix (scaleRows 300000 z_k17_n05_049)).det = (36394474023720000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_050 : Set (cube 4)}
    (hmeas_k17_n05_050 : MeasurableSet D_k17_n05_050)
    (hasc_k17_n05_050 : D_k17_n05_050 ⊆ ascending 4)
    (hgeom_k17_n05_050 : ∀ x ∈ D_k17_n05_050, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_050 : (fullMatrix (scaleRows 300000 z_k17_n05_050)).det = (160004999192400000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_051 : Set (cube 4)}
    (hmeas_k17_n05_051 : MeasurableSet D_k17_n05_051)
    (hasc_k17_n05_051 : D_k17_n05_051 ⊆ ascending 4)
    (hgeom_k17_n05_051 : ∀ x ∈ D_k17_n05_051, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_051 : (fullMatrix (scaleRows 300000 z_k17_n05_051)).det = (-300063109716000000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_052 : Set (cube 4)}
    (hmeas_k17_n05_052 : MeasurableSet D_k17_n05_052)
    (hasc_k17_n05_052 : D_k17_n05_052 ⊆ ascending 4)
    (hgeom_k17_n05_052 : ∀ x ∈ D_k17_n05_052, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_052 : (fullMatrix (scaleRows 300000 z_k17_n05_052)).det = (-10681836344499600000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_053 : Set (cube 4)}
    (hmeas_k17_n05_053 : MeasurableSet D_k17_n05_053)
    (hasc_k17_n05_053 : D_k17_n05_053 ⊆ ascending 4)
    (hgeom_k17_n05_053 : ∀ x ∈ D_k17_n05_053, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_053 : (fullMatrix (scaleRows 300000 z_k17_n05_053)).det = (431186494284673200000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_054 : Set (cube 4)}
    (hmeas_k17_n05_054 : MeasurableSet D_k17_n05_054)
    (hasc_k17_n05_054 : D_k17_n05_054 ⊆ ascending 4)
    (hgeom_k17_n05_054 : ∀ x ∈ D_k17_n05_054, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_054 : (fullMatrix (scaleRows 300000 z_k17_n05_054)).det = (571995107479656000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_055 : Set (cube 4)}
    (hmeas_k17_n05_055 : MeasurableSet D_k17_n05_055)
    (hasc_k17_n05_055 : D_k17_n05_055 ⊆ ascending 4)
    (hgeom_k17_n05_055 : ∀ x ∈ D_k17_n05_055, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_055 : (fullMatrix (scaleRows 300000 z_k17_n05_055)).det = (-54051788922480000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_056 : Set (cube 4)}
    (hmeas_k17_n05_056 : MeasurableSet D_k17_n05_056)
    (hasc_k17_n05_056 : D_k17_n05_056 ⊆ ascending 4)
    (hgeom_k17_n05_056 : ∀ x ∈ D_k17_n05_056, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_056 : (fullMatrix (scaleRows 300000 z_k17_n05_056)).det = (-237633780261600000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_057 : Set (cube 4)}
    (hmeas_k17_n05_057 : MeasurableSet D_k17_n05_057)
    (hasc_k17_n05_057 : D_k17_n05_057 ⊆ ascending 4)
    (hgeom_k17_n05_057 : ∀ x ∈ D_k17_n05_057, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_057 : (fullMatrix (scaleRows 300000 z_k17_n05_057)).det = (445643145144000000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_058 : Set (cube 4)}
    (hmeas_k17_n05_058 : MeasurableSet D_k17_n05_058)
    (hasc_k17_n05_058 : D_k17_n05_058 ⊆ ascending 4)
    (hgeom_k17_n05_058 : ∀ x ∈ D_k17_n05_058, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_058 : (fullMatrix (scaleRows 300000 z_k17_n05_058)).det = (-317888483358675600000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_059 : Set (cube 4)}
    (hmeas_k17_n05_059 : MeasurableSet D_k17_n05_059)
    (hasc_k17_n05_059 : D_k17_n05_059 ⊆ ascending 4)
    (hgeom_k17_n05_059 : ∀ x ∈ D_k17_n05_059, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_059 : (fullMatrix (scaleRows 300000 z_k17_n05_059)).det = (30039489811548000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_060 : Set (cube 4)}
    (hmeas_k17_n05_060 : MeasurableSet D_k17_n05_060)
    (hasc_k17_n05_060 : D_k17_n05_060 ⊆ ascending 4)
    (hgeom_k17_n05_060 : ∀ x ∈ D_k17_n05_060, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_060 : (fullMatrix (scaleRows 300000 z_k17_n05_060)).det = (-2937385353240000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_061 : Set (cube 4)}
    (hmeas_k17_n05_061 : MeasurableSet D_k17_n05_061)
    (hasc_k17_n05_061 : D_k17_n05_061 ⊆ ascending 4)
    (hgeom_k17_n05_061 : ∀ x ∈ D_k17_n05_061, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_061 : (fullMatrix (scaleRows 150000 z_k17_n05_061)).det = (137884472100000000:ℤ) / (150000^5:ℤ))
    {D_k17_n05_062 : Set (cube 4)}
    (hmeas_k17_n05_062 : MeasurableSet D_k17_n05_062)
    (hasc_k17_n05_062 : D_k17_n05_062 ⊆ ascending 4)
    (hgeom_k17_n05_062 : ∀ x ∈ D_k17_n05_062, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_062 : (fullMatrix (scaleRows 150000 z_k17_n05_062)).det = (-1136822130000000000:ℤ) / (150000^5:ℤ))
    {D_k17_n05_063 : Set (cube 4)}
    (hmeas_k17_n05_063 : MeasurableSet D_k17_n05_063)
    (hasc_k17_n05_063 : D_k17_n05_063 ⊆ ascending 4)
    (hgeom_k17_n05_063 : ∀ x ∈ D_k17_n05_063, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_063 : (fullMatrix (scaleRows 150000 z_k17_n05_063)).det = (10193652000000000000:ℤ) / (150000^5:ℤ))
    {D_k17_n05_064 : Set (cube 4)}
    (hmeas_k17_n05_064 : MeasurableSet D_k17_n05_064)
    (hasc_k17_n05_064 : D_k17_n05_064 ⊆ ascending 4)
    (hgeom_k17_n05_064 : ∀ x ∈ D_k17_n05_064, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_064 : (fullMatrix (scaleRows 60000 z_k17_n05_064)).det = (36420658560000:ℤ) / (60000^5:ℤ))
    {D_k17_n05_065 : Set (cube 4)}
    (hmeas_k17_n05_065 : MeasurableSet D_k17_n05_065)
    (hasc_k17_n05_065 : D_k17_n05_065 ⊆ ascending 4)
    (hgeom_k17_n05_065 : ∀ x ∈ D_k17_n05_065, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_065 : (fullMatrix (scaleRows 30000 z_k17_n05_065)).det = (-6217430400000:ℤ) / (30000^5:ℤ))
    {D_k17_n05_066 : Set (cube 4)}
    (hmeas_k17_n05_066 : MeasurableSet D_k17_n05_066)
    (hasc_k17_n05_066 : D_k17_n05_066 ⊆ ascending 4)
    (hgeom_k17_n05_066 : ∀ x ∈ D_k17_n05_066, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_066 : (fullMatrix (scaleRows 30000 z_k17_n05_066)).det = (51261120000000:ℤ) / (30000^5:ℤ))
    {D_k17_n05_067 : Set (cube 4)}
    (hmeas_k17_n05_067 : MeasurableSet D_k17_n05_067)
    (hasc_k17_n05_067 : D_k17_n05_067 ⊆ ascending 4)
    (hgeom_k17_n05_067 : ∀ x ∈ D_k17_n05_067, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_067 : (fullMatrix (scaleRows 15000 z_k17_n05_067)).det = (-14364000000000:ℤ) / (15000^5:ℤ))
    {D_k17_n05_068 : Set (cube 4)}
    (hmeas_k17_n05_068 : MeasurableSet D_k17_n05_068)
    (hasc_k17_n05_068 : D_k17_n05_068 ⊆ ascending 4)
    (hgeom_k17_n05_068 : ∀ x ∈ D_k17_n05_068, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_068 : (fullMatrix (scaleRows 100000 z_k17_n05_068)).det = (-1408362111376200000:ℤ) / (100000^5:ℤ))
    {D_k17_n05_069 : Set (cube 4)}
    (hmeas_k17_n05_069 : MeasurableSet D_k17_n05_069)
    (hasc_k17_n05_069 : D_k17_n05_069 ⊆ ascending 4)
    (hgeom_k17_n05_069 : ∀ x ∈ D_k17_n05_069, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_069 : (fullMatrix (scaleRows 300000 z_k17_n05_069)).det = (768919026774564000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_070 : Set (cube 4)}
    (hmeas_k17_n05_070 : MeasurableSet D_k17_n05_070)
    (hasc_k17_n05_070 : D_k17_n05_070 ⊆ ascending 4)
    (hgeom_k17_n05_070 : ∀ x ∈ D_k17_n05_070, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_070 : (fullMatrix (scaleRows 300000 z_k17_n05_070)).det = (-246551281963524000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_071 : Set (cube 4)}
    (hmeas_k17_n05_071 : MeasurableSet D_k17_n05_071)
    (hasc_k17_n05_071 : D_k17_n05_071 ⊆ ascending 4)
    (hgeom_k17_n05_071 : ∀ x ∈ D_k17_n05_071, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_071 : (fullMatrix (scaleRows 300000 z_k17_n05_071)).det = (-228140867885796000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_072 : Set (cube 4)}
    (hmeas_k17_n05_072 : MeasurableSet D_k17_n05_072)
    (hasc_k17_n05_072 : D_k17_n05_072 ⊆ ascending 4)
    (hgeom_k17_n05_072 : ∀ x ∈ D_k17_n05_072, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_072 : (fullMatrix (scaleRows 300000 z_k17_n05_072)).det = (237167500820652000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_073 : Set (cube 4)}
    (hmeas_k17_n05_073 : MeasurableSet D_k17_n05_073)
    (hasc_k17_n05_073 : D_k17_n05_073 ⊆ ascending 4)
    (hgeom_k17_n05_073 : ∀ x ∈ D_k17_n05_073, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_073 : (fullMatrix (scaleRows 300000 z_k17_n05_073)).det = (-8873722759456800000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_074 : Set (cube 4)}
    (hmeas_k17_n05_074 : MeasurableSet D_k17_n05_074)
    (hasc_k17_n05_074 : D_k17_n05_074 ⊆ ascending 4)
    (hgeom_k17_n05_074 : ∀ x ∈ D_k17_n05_074, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_074 : (fullMatrix (scaleRows 300000 z_k17_n05_074)).det = (9224820915861600000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_075 : Set (cube 4)}
    (hmeas_k17_n05_075 : MeasurableSet D_k17_n05_075)
    (hasc_k17_n05_075 : D_k17_n05_075 ⊆ ascending 4)
    (hgeom_k17_n05_075 : ∀ x ∈ D_k17_n05_075, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_075 : (fullMatrix (scaleRows 300000 z_k17_n05_075)).det = (-9224820915861600000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_076 : Set (cube 4)}
    (hmeas_k17_n05_076 : MeasurableSet D_k17_n05_076)
    (hasc_k17_n05_076 : D_k17_n05_076 ⊆ ascending 4)
    (hgeom_k17_n05_076 : ∀ x ∈ D_k17_n05_076, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_076 : (fullMatrix (scaleRows 300000 z_k17_n05_076)).det = (-513518892303312000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_077 : Set (cube 4)}
    (hmeas_k17_n05_077 : MeasurableSet D_k17_n05_077)
    (hasc_k17_n05_077 : D_k17_n05_077 ⊆ ascending 4)
    (hgeom_k17_n05_077 : ∀ x ∈ D_k17_n05_077, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_077 : (fullMatrix (scaleRows 300000 z_k17_n05_077)).det = (513518892303312000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_078 : Set (cube 4)}
    (hmeas_k17_n05_078 : MeasurableSet D_k17_n05_078)
    (hasc_k17_n05_078 : D_k17_n05_078 ⊆ ascending 4)
    (hgeom_k17_n05_078 : ∀ x ∈ D_k17_n05_078, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_078 : (fullMatrix (scaleRows 300000 z_k17_n05_078)).det = (-48525965364960000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_079 : Set (cube 4)}
    (hmeas_k17_n05_079 : MeasurableSet D_k17_n05_079)
    (hasc_k17_n05_079 : D_k17_n05_079 ⊆ ascending 4)
    (hgeom_k17_n05_079 : ∀ x ∈ D_k17_n05_079, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_079 : (fullMatrix (scaleRows 100000 z_k17_n05_079)).det = (3435298554416400000:ℤ) / (100000^5:ℤ))
    {D_k17_n05_080 : Set (cube 4)}
    (hmeas_k17_n05_080 : MeasurableSet D_k17_n05_080)
    (hasc_k17_n05_080 : D_k17_n05_080 ⊆ ascending 4)
    (hgeom_k17_n05_080 : ∀ x ∈ D_k17_n05_080, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_080 : (fullMatrix (scaleRows 100000 z_k17_n05_080)).det = (-3435298554416400000:ℤ) / (100000^5:ℤ))
    {D_k17_n05_081 : Set (cube 4)}
    (hmeas_k17_n05_081 : MeasurableSet D_k17_n05_081)
    (hasc_k17_n05_081 : D_k17_n05_081 ⊆ ascending 4)
    (hgeom_k17_n05_081 : ∀ x ∈ D_k17_n05_081, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_081 : (fullMatrix (scaleRows 100000 z_k17_n05_081)).det = (324625210812000000:ℤ) / (100000^5:ℤ))
    {D_k17_n05_082 : Set (cube 4)}
    (hmeas_k17_n05_082 : MeasurableSet D_k17_n05_082)
    (hasc_k17_n05_082 : D_k17_n05_082 ⊆ ascending 4)
    (hgeom_k17_n05_082 : ∀ x ∈ D_k17_n05_082, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_082 : (fullMatrix (scaleRows 100000 z_k17_n05_082)).det = (-3435298554416400000:ℤ) / (100000^5:ℤ))
    {D_k17_n05_083 : Set (cube 4)}
    (hmeas_k17_n05_083 : MeasurableSet D_k17_n05_083)
    (hasc_k17_n05_083 : D_k17_n05_083 ⊆ ascending 4)
    (hgeom_k17_n05_083 : ∀ x ∈ D_k17_n05_083, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_083 : (fullMatrix (scaleRows 100000 z_k17_n05_083)).det = (324625210812000000:ℤ) / (100000^5:ℤ))
    {D_k17_n05_084 : Set (cube 4)}
    (hmeas_k17_n05_084 : MeasurableSet D_k17_n05_084)
    (hasc_k17_n05_084 : D_k17_n05_084 ⊆ ascending 4)
    (hgeom_k17_n05_084 : ∀ x ∈ D_k17_n05_084, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_084 : (fullMatrix (scaleRows 100000 z_k17_n05_084)).det = (-30676089960000000:ℤ) / (100000^5:ℤ))
    {D_k17_n05_085 : Set (cube 4)}
    (hmeas_k17_n05_085 : MeasurableSet D_k17_n05_085)
    (hasc_k17_n05_085 : D_k17_n05_085 ⊆ ascending 4)
    (hgeom_k17_n05_085 : ∀ x ∈ D_k17_n05_085, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_085 : (fullMatrix (scaleRows 100000 z_k17_n05_085)).det = (3793801165988400000:ℤ) / (100000^5:ℤ))
    {D_k17_n05_086 : Set (cube 4)}
    (hmeas_k17_n05_086 : MeasurableSet D_k17_n05_086)
    (hasc_k17_n05_086 : D_k17_n05_086 ⊆ ascending 4)
    (hgeom_k17_n05_086 : ∀ x ∈ D_k17_n05_086, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_086 : (fullMatrix (scaleRows 100000 z_k17_n05_086)).det = (-358502611572000000:ℤ) / (100000^5:ℤ))
    {D_k17_n05_087 : Set (cube 4)}
    (hmeas_k17_n05_087 : MeasurableSet D_k17_n05_087)
    (hasc_k17_n05_087 : D_k17_n05_087 ⊆ ascending 4)
    (hgeom_k17_n05_087 : ∀ x ∈ D_k17_n05_087, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_087 : (fullMatrix (scaleRows 100000 z_k17_n05_087)).det = (33877400760000000:ℤ) / (100000^5:ℤ))
    {D_k17_n05_088 : Set (cube 4)}
    (hmeas_k17_n05_088 : MeasurableSet D_k17_n05_088)
    (hasc_k17_n05_088 : D_k17_n05_088 ⊆ ascending 4)
    (hgeom_k17_n05_088 : ∀ x ∈ D_k17_n05_088, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_088 : (fullMatrix (scaleRows 300000 z_k17_n05_088)).det = (-804979328400000000:ℤ) / (300000^5:ℤ))
    {D_k17_n05_089 : Set (cube 4)}
    (hmeas_k17_n05_089 : MeasurableSet D_k17_n05_089)
    (hasc_k17_n05_089 : D_k17_n05_089 ⊆ ascending 4)
    (hgeom_k17_n05_089 : ∀ x ∈ D_k17_n05_089, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_089 : (fullMatrix (scaleRows 60000 z_k17_n05_089)).det = (4329728640000:ℤ) / (60000^5:ℤ))
    {D_k17_n05_090 : Set (cube 4)}
    (hmeas_k17_n05_090 : MeasurableSet D_k17_n05_090)
    (hasc_k17_n05_090 : D_k17_n05_090 ⊆ ascending 4)
    (hgeom_k17_n05_090 : ∀ x ∈ D_k17_n05_090, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 17) (finish x) 2 ∧ readsCut 17 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k17_n05_090 : (fullMatrix (scaleRows 600000 z_k17_n05_090)).det = (1562827278588163200000:ℤ) / (600000^5:ℤ)) :
    (sheet 17 (shell (scaleRows 100000 z_k17_n05_000) ∩ D_k17_n05_000)+sheet 17 (shell (scaleRows 300000 z_k17_n05_001) ∩ D_k17_n05_001)+sheet 17 (shell (scaleRows 300000 z_k17_n05_002) ∩ D_k17_n05_002)+sheet 17 (shell (scaleRows 150000 z_k17_n05_003) ∩ D_k17_n05_003)+sheet 17 (shell (scaleRows 150000 z_k17_n05_004) ∩ D_k17_n05_004)+sheet 17 (shell (scaleRows 300000 z_k17_n05_005) ∩ D_k17_n05_005)+sheet 17 (shell (scaleRows 300000 z_k17_n05_006) ∩ D_k17_n05_006)+sheet 17 (shell (scaleRows 300000 z_k17_n05_007) ∩ D_k17_n05_007)+sheet 17 (shell (scaleRows 300000 z_k17_n05_008) ∩ D_k17_n05_008)+sheet 17 (shell (scaleRows 300000 z_k17_n05_009) ∩ D_k17_n05_009)+sheet 17 (shell (scaleRows 300000 z_k17_n05_010) ∩ D_k17_n05_010)+sheet 17 (shell (scaleRows 300000 z_k17_n05_011) ∩ D_k17_n05_011)+sheet 17 (shell (scaleRows 600000 z_k17_n05_012) ∩ D_k17_n05_012)+sheet 17 (shell (scaleRows 300000 z_k17_n05_013) ∩ D_k17_n05_013)+sheet 17 (shell (scaleRows 300000 z_k17_n05_014) ∩ D_k17_n05_014)+sheet 17 (shell (scaleRows 300000 z_k17_n05_015) ∩ D_k17_n05_015)+sheet 17 (shell (scaleRows 300000 z_k17_n05_016) ∩ D_k17_n05_016)+sheet 17 (shell (scaleRows 300000 z_k17_n05_017) ∩ D_k17_n05_017)+sheet 17 (shell (scaleRows 600000 z_k17_n05_018) ∩ D_k17_n05_018)+sheet 17 (shell (scaleRows 200000 z_k17_n05_019) ∩ D_k17_n05_019)+sheet 17 (shell (scaleRows 200000 z_k17_n05_020) ∩ D_k17_n05_020)+sheet 17 (shell (scaleRows 100000 z_k17_n05_021) ∩ D_k17_n05_021)+sheet 17 (shell (scaleRows 50000 z_k17_n05_022) ∩ D_k17_n05_022)+sheet 17 (shell (scaleRows 100000 z_k17_n05_023) ∩ D_k17_n05_023)+sheet 17 (shell (scaleRows 200000 z_k17_n05_024) ∩ D_k17_n05_024)+sheet 17 (shell (scaleRows 200000 z_k17_n05_025) ∩ D_k17_n05_025)+sheet 17 (shell (scaleRows 200000 z_k17_n05_026) ∩ D_k17_n05_026)+sheet 17 (shell (scaleRows 200000 z_k17_n05_027) ∩ D_k17_n05_027)+sheet 17 (shell (scaleRows 300000 z_k17_n05_028) ∩ D_k17_n05_028)+sheet 17 (shell (scaleRows 300000 z_k17_n05_029) ∩ D_k17_n05_029)+sheet 17 (shell (scaleRows 300000 z_k17_n05_030) ∩ D_k17_n05_030)+sheet 17 (shell (scaleRows 100000 z_k17_n05_031) ∩ D_k17_n05_031)+sheet 17 (shell (scaleRows 100000 z_k17_n05_032) ∩ D_k17_n05_032)+sheet 17 (shell (scaleRows 100000 z_k17_n05_033) ∩ D_k17_n05_033)+sheet 17 (shell (scaleRows 300000 z_k17_n05_034) ∩ D_k17_n05_034)+sheet 17 (shell (scaleRows 300000 z_k17_n05_035) ∩ D_k17_n05_035)+sheet 17 (shell (scaleRows 300000 z_k17_n05_036) ∩ D_k17_n05_036)+sheet 17 (shell (scaleRows 300000 z_k17_n05_037) ∩ D_k17_n05_037)+sheet 17 (shell (scaleRows 300000 z_k17_n05_038) ∩ D_k17_n05_038)+sheet 17 (shell (scaleRows 300000 z_k17_n05_039) ∩ D_k17_n05_039)+sheet 17 (shell (scaleRows 300000 z_k17_n05_040) ∩ D_k17_n05_040)+sheet 17 (shell (scaleRows 300000 z_k17_n05_041) ∩ D_k17_n05_041)+sheet 17 (shell (scaleRows 300000 z_k17_n05_042) ∩ D_k17_n05_042)+sheet 17 (shell (scaleRows 300000 z_k17_n05_043) ∩ D_k17_n05_043)+sheet 17 (shell (scaleRows 300000 z_k17_n05_044) ∩ D_k17_n05_044)+sheet 17 (shell (scaleRows 300000 z_k17_n05_045) ∩ D_k17_n05_045)+sheet 17 (shell (scaleRows 300000 z_k17_n05_046) ∩ D_k17_n05_046)+sheet 17 (shell (scaleRows 300000 z_k17_n05_047) ∩ D_k17_n05_047)+sheet 17 (shell (scaleRows 300000 z_k17_n05_048) ∩ D_k17_n05_048)+sheet 17 (shell (scaleRows 300000 z_k17_n05_049) ∩ D_k17_n05_049)+sheet 17 (shell (scaleRows 300000 z_k17_n05_050) ∩ D_k17_n05_050)+sheet 17 (shell (scaleRows 300000 z_k17_n05_051) ∩ D_k17_n05_051)+sheet 17 (shell (scaleRows 300000 z_k17_n05_052) ∩ D_k17_n05_052)+sheet 17 (shell (scaleRows 300000 z_k17_n05_053) ∩ D_k17_n05_053)+sheet 17 (shell (scaleRows 300000 z_k17_n05_054) ∩ D_k17_n05_054)+sheet 17 (shell (scaleRows 300000 z_k17_n05_055) ∩ D_k17_n05_055)+sheet 17 (shell (scaleRows 300000 z_k17_n05_056) ∩ D_k17_n05_056)+sheet 17 (shell (scaleRows 300000 z_k17_n05_057) ∩ D_k17_n05_057)+sheet 17 (shell (scaleRows 300000 z_k17_n05_058) ∩ D_k17_n05_058)+sheet 17 (shell (scaleRows 300000 z_k17_n05_059) ∩ D_k17_n05_059)+sheet 17 (shell (scaleRows 300000 z_k17_n05_060) ∩ D_k17_n05_060)+sheet 17 (shell (scaleRows 150000 z_k17_n05_061) ∩ D_k17_n05_061)+sheet 17 (shell (scaleRows 150000 z_k17_n05_062) ∩ D_k17_n05_062)+sheet 17 (shell (scaleRows 150000 z_k17_n05_063) ∩ D_k17_n05_063)+sheet 17 (shell (scaleRows 60000 z_k17_n05_064) ∩ D_k17_n05_064)+sheet 17 (shell (scaleRows 30000 z_k17_n05_065) ∩ D_k17_n05_065)+sheet 17 (shell (scaleRows 30000 z_k17_n05_066) ∩ D_k17_n05_066)+sheet 17 (shell (scaleRows 15000 z_k17_n05_067) ∩ D_k17_n05_067)+sheet 17 (shell (scaleRows 100000 z_k17_n05_068) ∩ D_k17_n05_068)+sheet 17 (shell (scaleRows 300000 z_k17_n05_069) ∩ D_k17_n05_069)+sheet 17 (shell (scaleRows 300000 z_k17_n05_070) ∩ D_k17_n05_070)+sheet 17 (shell (scaleRows 300000 z_k17_n05_071) ∩ D_k17_n05_071)+sheet 17 (shell (scaleRows 300000 z_k17_n05_072) ∩ D_k17_n05_072)+sheet 17 (shell (scaleRows 300000 z_k17_n05_073) ∩ D_k17_n05_073)+sheet 17 (shell (scaleRows 300000 z_k17_n05_074) ∩ D_k17_n05_074)+sheet 17 (shell (scaleRows 300000 z_k17_n05_075) ∩ D_k17_n05_075)+sheet 17 (shell (scaleRows 300000 z_k17_n05_076) ∩ D_k17_n05_076)+sheet 17 (shell (scaleRows 300000 z_k17_n05_077) ∩ D_k17_n05_077)+sheet 17 (shell (scaleRows 300000 z_k17_n05_078) ∩ D_k17_n05_078)+sheet 17 (shell (scaleRows 100000 z_k17_n05_079) ∩ D_k17_n05_079)+sheet 17 (shell (scaleRows 100000 z_k17_n05_080) ∩ D_k17_n05_080)+sheet 17 (shell (scaleRows 100000 z_k17_n05_081) ∩ D_k17_n05_081)+sheet 17 (shell (scaleRows 100000 z_k17_n05_082) ∩ D_k17_n05_082)+sheet 17 (shell (scaleRows 100000 z_k17_n05_083) ∩ D_k17_n05_083)+sheet 17 (shell (scaleRows 100000 z_k17_n05_084) ∩ D_k17_n05_084)+sheet 17 (shell (scaleRows 100000 z_k17_n05_085) ∩ D_k17_n05_085)+sheet 17 (shell (scaleRows 100000 z_k17_n05_086) ∩ D_k17_n05_086)+sheet 17 (shell (scaleRows 100000 z_k17_n05_087) ∩ D_k17_n05_087)+sheet 17 (shell (scaleRows 300000 z_k17_n05_088) ∩ D_k17_n05_088)+sheet 17 (shell (scaleRows 60000 z_k17_n05_089) ∩ D_k17_n05_089)+sheet 17 (shell (scaleRows 600000 z_k17_n05_090) ∩ D_k17_n05_090)) ≤ (rate 17 3:ℝ) / 10^14 := by
  calc
    _ ≤ ((6538927:ℝ) / 10^14+(5178531368:ℝ) / 10^14+(22291723:ℝ) / 10^14+(283455649:ℝ) / 10^14+(136734144:ℝ) / 10^14+(3255323975:ℝ) / 10^14+(1626164834:ℝ) / 10^14+(884850110:ℝ) / 10^14+(37575814513:ℝ) / 10^14+(18777892475:ℝ) / 10^14+(9121653880:ℝ) / 10^14+(5181552074:ℝ) / 10^14+(51474928176:ℝ) / 10^14+(2164389749:ℝ) / 10^14+(25492183714:ℝ) / 10^14+(137705709:ℝ) / 10^14+(1619827632:ℝ) / 10^14+(18686924009:ℝ) / 10^14+(321928122:ℝ) / 10^14+(66450870:ℝ) / 10^14+(8456792:ℝ) / 10^14+(1080975:ℝ) / 10^14+(154236:ℝ) / 10^14+(2523772:ℝ) / 10^14+(1020919:ℝ) / 10^14+(983496:ℝ) / 10^14+(972057:ℝ) / 10^14+(1042103:ℝ) / 10^14+(83125339537:ℝ) / 10^14+(5300309964:ℝ) / 10^14+(5246340423:ℝ) / 10^14+(354785399:ℝ) / 10^14+(351004478:ℝ) / 10^14+(363657083:ℝ) / 10^14+(10112618:ℝ) / 10^14+(10482144:ℝ) / 10^14+(10473350:ℝ) / 10^14+(533039356:ℝ) / 10^14+(531967581:ℝ) / 10^14+(26052136622:ℝ) / 10^14+(1159527933:ℝ) / 10^14+(1157626521:ℝ) / 10^14+(56687373877:ℝ) / 10^14+(34404133473:ℝ) / 10^14+(34378081864:ℝ) / 10^14+(2970796773:ℝ) / 10^14+(861062944:ℝ) / 10^14+(34690495652:ℝ) / 10^14+(42107823077:ℝ) / 10^14+(3629845017:ℝ) / 10^14+(17423080474:ℝ) / 10^14+(29877839333:ℝ) / 10^14+(1385943181:ℝ) / 10^14+(55816005914:ℝ) / 10^14+(67703955743:ℝ) / 10^14+(5845134036:ℝ) / 10^14+(28017909908:ℝ) / 10^14+(48108757535:ℝ) / 10^14+(43756519659:ℝ) / 10^14+(3774804411:ℝ) / 10^14+(339664676:ℝ) / 10^14+(437323776:ℝ) / 10^14+(3598615274:ℝ) / 10^14+(32200805593:ℝ) / 10^14+(9479743:ℝ) / 10^14+(51691014:ℝ) / 10^14+(425174923:ℝ) / 10^14+(3803898387:ℝ) / 10^14+(4817180498:ℝ) / 10^14+(9499444121:ℝ) / 10^14+(3300268932:ℝ) / 10^14+(3181197513:ℝ) / 10^14+(3149764705:ℝ) / 10^14+(110363290:ℝ) / 10^14+(115218270:ℝ) / 10^14+(114291542:ℝ) / 10^14+(5928471279:ℝ) / 10^14+(5855641377:ℝ) / 10^14+(500044002:ℝ) / 10^14+(9609681480:ℝ) / 10^14+(9486039631:ℝ) / 10^14+(809683654:ℝ) / 10^14+(9478107460:ℝ) / 10^14+(809198303:ℝ) / 10^14+(69811816:ℝ) / 10^14+(11074448351:ℝ) / 10^14+(946545204:ℝ) / 10^14+(81736955:ℝ) / 10^14+(7319423:ℝ) / 10^14+(105983:ℝ) / 10^14+(12197405:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k17_n05_000 hf hmeas_k17_n05_000 hasc_k17_n05_000 hgeom_k17_n05_000 hdet_k17_n05_000) (sheet_k17_n05_001 hf hmeas_k17_n05_001 hasc_k17_n05_001 hgeom_k17_n05_001 hdet_k17_n05_001)) (sheet_k17_n05_002 hf hmeas_k17_n05_002 hasc_k17_n05_002 hgeom_k17_n05_002 hdet_k17_n05_002)) (sheet_k17_n05_003 hf hmeas_k17_n05_003 hasc_k17_n05_003 hgeom_k17_n05_003 hdet_k17_n05_003)) (sheet_k17_n05_004 hf hmeas_k17_n05_004 hasc_k17_n05_004 hgeom_k17_n05_004 hdet_k17_n05_004)) (sheet_k17_n05_005 hf hmeas_k17_n05_005 hasc_k17_n05_005 hgeom_k17_n05_005 hdet_k17_n05_005)) (sheet_k17_n05_006 hf hmeas_k17_n05_006 hasc_k17_n05_006 hgeom_k17_n05_006 hdet_k17_n05_006)) (sheet_k17_n05_007 hf hmeas_k17_n05_007 hasc_k17_n05_007 hgeom_k17_n05_007 hdet_k17_n05_007)) (sheet_k17_n05_008 hf hmeas_k17_n05_008 hasc_k17_n05_008 hgeom_k17_n05_008 hdet_k17_n05_008)) (sheet_k17_n05_009 hf hmeas_k17_n05_009 hasc_k17_n05_009 hgeom_k17_n05_009 hdet_k17_n05_009)) (sheet_k17_n05_010 hf hmeas_k17_n05_010 hasc_k17_n05_010 hgeom_k17_n05_010 hdet_k17_n05_010)) (sheet_k17_n05_011 hf hmeas_k17_n05_011 hasc_k17_n05_011 hgeom_k17_n05_011 hdet_k17_n05_011)) (sheet_k17_n05_012 hf hmeas_k17_n05_012 hasc_k17_n05_012 hgeom_k17_n05_012 hdet_k17_n05_012)) (sheet_k17_n05_013 hf hmeas_k17_n05_013 hasc_k17_n05_013 hgeom_k17_n05_013 hdet_k17_n05_013)) (sheet_k17_n05_014 hf hmeas_k17_n05_014 hasc_k17_n05_014 hgeom_k17_n05_014 hdet_k17_n05_014)) (sheet_k17_n05_015 hf hmeas_k17_n05_015 hasc_k17_n05_015 hgeom_k17_n05_015 hdet_k17_n05_015)) (sheet_k17_n05_016 hf hmeas_k17_n05_016 hasc_k17_n05_016 hgeom_k17_n05_016 hdet_k17_n05_016)) (sheet_k17_n05_017 hf hmeas_k17_n05_017 hasc_k17_n05_017 hgeom_k17_n05_017 hdet_k17_n05_017)) (sheet_k17_n05_018 hf hmeas_k17_n05_018 hasc_k17_n05_018 hgeom_k17_n05_018 hdet_k17_n05_018)) (sheet_k17_n05_019 hf hmeas_k17_n05_019 hasc_k17_n05_019 hgeom_k17_n05_019 hdet_k17_n05_019)) (sheet_k17_n05_020 hf hmeas_k17_n05_020 hasc_k17_n05_020 hgeom_k17_n05_020 hdet_k17_n05_020)) (sheet_k17_n05_021 hf hmeas_k17_n05_021 hasc_k17_n05_021 hgeom_k17_n05_021 hdet_k17_n05_021)) (sheet_k17_n05_022 hf hmeas_k17_n05_022 hasc_k17_n05_022 hgeom_k17_n05_022 hdet_k17_n05_022)) (sheet_k17_n05_023 hf hmeas_k17_n05_023 hasc_k17_n05_023 hgeom_k17_n05_023 hdet_k17_n05_023)) (sheet_k17_n05_024 hf hmeas_k17_n05_024 hasc_k17_n05_024 hgeom_k17_n05_024 hdet_k17_n05_024)) (sheet_k17_n05_025 hf hmeas_k17_n05_025 hasc_k17_n05_025 hgeom_k17_n05_025 hdet_k17_n05_025)) (sheet_k17_n05_026 hf hmeas_k17_n05_026 hasc_k17_n05_026 hgeom_k17_n05_026 hdet_k17_n05_026)) (sheet_k17_n05_027 hf hmeas_k17_n05_027 hasc_k17_n05_027 hgeom_k17_n05_027 hdet_k17_n05_027)) (sheet_k17_n05_028 hf hmeas_k17_n05_028 hasc_k17_n05_028 hgeom_k17_n05_028 hdet_k17_n05_028)) (sheet_k17_n05_029 hf hmeas_k17_n05_029 hasc_k17_n05_029 hgeom_k17_n05_029 hdet_k17_n05_029)) (sheet_k17_n05_030 hf hmeas_k17_n05_030 hasc_k17_n05_030 hgeom_k17_n05_030 hdet_k17_n05_030)) (sheet_k17_n05_031 hf hmeas_k17_n05_031 hasc_k17_n05_031 hgeom_k17_n05_031 hdet_k17_n05_031)) (sheet_k17_n05_032 hf hmeas_k17_n05_032 hasc_k17_n05_032 hgeom_k17_n05_032 hdet_k17_n05_032)) (sheet_k17_n05_033 hf hmeas_k17_n05_033 hasc_k17_n05_033 hgeom_k17_n05_033 hdet_k17_n05_033)) (sheet_k17_n05_034 hf hmeas_k17_n05_034 hasc_k17_n05_034 hgeom_k17_n05_034 hdet_k17_n05_034)) (sheet_k17_n05_035 hf hmeas_k17_n05_035 hasc_k17_n05_035 hgeom_k17_n05_035 hdet_k17_n05_035)) (sheet_k17_n05_036 hf hmeas_k17_n05_036 hasc_k17_n05_036 hgeom_k17_n05_036 hdet_k17_n05_036)) (sheet_k17_n05_037 hf hmeas_k17_n05_037 hasc_k17_n05_037 hgeom_k17_n05_037 hdet_k17_n05_037)) (sheet_k17_n05_038 hf hmeas_k17_n05_038 hasc_k17_n05_038 hgeom_k17_n05_038 hdet_k17_n05_038)) (sheet_k17_n05_039 hf hmeas_k17_n05_039 hasc_k17_n05_039 hgeom_k17_n05_039 hdet_k17_n05_039)) (sheet_k17_n05_040 hf hmeas_k17_n05_040 hasc_k17_n05_040 hgeom_k17_n05_040 hdet_k17_n05_040)) (sheet_k17_n05_041 hf hmeas_k17_n05_041 hasc_k17_n05_041 hgeom_k17_n05_041 hdet_k17_n05_041)) (sheet_k17_n05_042 hf hmeas_k17_n05_042 hasc_k17_n05_042 hgeom_k17_n05_042 hdet_k17_n05_042)) (sheet_k17_n05_043 hf hmeas_k17_n05_043 hasc_k17_n05_043 hgeom_k17_n05_043 hdet_k17_n05_043)) (sheet_k17_n05_044 hf hmeas_k17_n05_044 hasc_k17_n05_044 hgeom_k17_n05_044 hdet_k17_n05_044)) (sheet_k17_n05_045 hf hmeas_k17_n05_045 hasc_k17_n05_045 hgeom_k17_n05_045 hdet_k17_n05_045)) (sheet_k17_n05_046 hf hmeas_k17_n05_046 hasc_k17_n05_046 hgeom_k17_n05_046 hdet_k17_n05_046)) (sheet_k17_n05_047 hf hmeas_k17_n05_047 hasc_k17_n05_047 hgeom_k17_n05_047 hdet_k17_n05_047)) (sheet_k17_n05_048 hf hmeas_k17_n05_048 hasc_k17_n05_048 hgeom_k17_n05_048 hdet_k17_n05_048)) (sheet_k17_n05_049 hf hmeas_k17_n05_049 hasc_k17_n05_049 hgeom_k17_n05_049 hdet_k17_n05_049)) (sheet_k17_n05_050 hf hmeas_k17_n05_050 hasc_k17_n05_050 hgeom_k17_n05_050 hdet_k17_n05_050)) (sheet_k17_n05_051 hf hmeas_k17_n05_051 hasc_k17_n05_051 hgeom_k17_n05_051 hdet_k17_n05_051)) (sheet_k17_n05_052 hf hmeas_k17_n05_052 hasc_k17_n05_052 hgeom_k17_n05_052 hdet_k17_n05_052)) (sheet_k17_n05_053 hf hmeas_k17_n05_053 hasc_k17_n05_053 hgeom_k17_n05_053 hdet_k17_n05_053)) (sheet_k17_n05_054 hf hmeas_k17_n05_054 hasc_k17_n05_054 hgeom_k17_n05_054 hdet_k17_n05_054)) (sheet_k17_n05_055 hf hmeas_k17_n05_055 hasc_k17_n05_055 hgeom_k17_n05_055 hdet_k17_n05_055)) (sheet_k17_n05_056 hf hmeas_k17_n05_056 hasc_k17_n05_056 hgeom_k17_n05_056 hdet_k17_n05_056)) (sheet_k17_n05_057 hf hmeas_k17_n05_057 hasc_k17_n05_057 hgeom_k17_n05_057 hdet_k17_n05_057)) (sheet_k17_n05_058 hf hmeas_k17_n05_058 hasc_k17_n05_058 hgeom_k17_n05_058 hdet_k17_n05_058)) (sheet_k17_n05_059 hf hmeas_k17_n05_059 hasc_k17_n05_059 hgeom_k17_n05_059 hdet_k17_n05_059)) (sheet_k17_n05_060 hf hmeas_k17_n05_060 hasc_k17_n05_060 hgeom_k17_n05_060 hdet_k17_n05_060)) (sheet_k17_n05_061 hf hmeas_k17_n05_061 hasc_k17_n05_061 hgeom_k17_n05_061 hdet_k17_n05_061)) (sheet_k17_n05_062 hf hmeas_k17_n05_062 hasc_k17_n05_062 hgeom_k17_n05_062 hdet_k17_n05_062)) (sheet_k17_n05_063 hf hmeas_k17_n05_063 hasc_k17_n05_063 hgeom_k17_n05_063 hdet_k17_n05_063)) (sheet_k17_n05_064 hf hmeas_k17_n05_064 hasc_k17_n05_064 hgeom_k17_n05_064 hdet_k17_n05_064)) (sheet_k17_n05_065 hf hmeas_k17_n05_065 hasc_k17_n05_065 hgeom_k17_n05_065 hdet_k17_n05_065)) (sheet_k17_n05_066 hf hmeas_k17_n05_066 hasc_k17_n05_066 hgeom_k17_n05_066 hdet_k17_n05_066)) (sheet_k17_n05_067 hf hmeas_k17_n05_067 hasc_k17_n05_067 hgeom_k17_n05_067 hdet_k17_n05_067)) (sheet_k17_n05_068 hf hmeas_k17_n05_068 hasc_k17_n05_068 hgeom_k17_n05_068 hdet_k17_n05_068)) (sheet_k17_n05_069 hf hmeas_k17_n05_069 hasc_k17_n05_069 hgeom_k17_n05_069 hdet_k17_n05_069)) (sheet_k17_n05_070 hf hmeas_k17_n05_070 hasc_k17_n05_070 hgeom_k17_n05_070 hdet_k17_n05_070)) (sheet_k17_n05_071 hf hmeas_k17_n05_071 hasc_k17_n05_071 hgeom_k17_n05_071 hdet_k17_n05_071)) (sheet_k17_n05_072 hf hmeas_k17_n05_072 hasc_k17_n05_072 hgeom_k17_n05_072 hdet_k17_n05_072)) (sheet_k17_n05_073 hf hmeas_k17_n05_073 hasc_k17_n05_073 hgeom_k17_n05_073 hdet_k17_n05_073)) (sheet_k17_n05_074 hf hmeas_k17_n05_074 hasc_k17_n05_074 hgeom_k17_n05_074 hdet_k17_n05_074)) (sheet_k17_n05_075 hf hmeas_k17_n05_075 hasc_k17_n05_075 hgeom_k17_n05_075 hdet_k17_n05_075)) (sheet_k17_n05_076 hf hmeas_k17_n05_076 hasc_k17_n05_076 hgeom_k17_n05_076 hdet_k17_n05_076)) (sheet_k17_n05_077 hf hmeas_k17_n05_077 hasc_k17_n05_077 hgeom_k17_n05_077 hdet_k17_n05_077)) (sheet_k17_n05_078 hf hmeas_k17_n05_078 hasc_k17_n05_078 hgeom_k17_n05_078 hdet_k17_n05_078)) (sheet_k17_n05_079 hf hmeas_k17_n05_079 hasc_k17_n05_079 hgeom_k17_n05_079 hdet_k17_n05_079)) (sheet_k17_n05_080 hf hmeas_k17_n05_080 hasc_k17_n05_080 hgeom_k17_n05_080 hdet_k17_n05_080)) (sheet_k17_n05_081 hf hmeas_k17_n05_081 hasc_k17_n05_081 hgeom_k17_n05_081 hdet_k17_n05_081)) (sheet_k17_n05_082 hf hmeas_k17_n05_082 hasc_k17_n05_082 hgeom_k17_n05_082 hdet_k17_n05_082)) (sheet_k17_n05_083 hf hmeas_k17_n05_083 hasc_k17_n05_083 hgeom_k17_n05_083 hdet_k17_n05_083)) (sheet_k17_n05_084 hf hmeas_k17_n05_084 hasc_k17_n05_084 hgeom_k17_n05_084 hdet_k17_n05_084)) (sheet_k17_n05_085 hf hmeas_k17_n05_085 hasc_k17_n05_085 hgeom_k17_n05_085 hdet_k17_n05_085)) (sheet_k17_n05_086 hf hmeas_k17_n05_086 hasc_k17_n05_086 hgeom_k17_n05_086 hdet_k17_n05_086)) (sheet_k17_n05_087 hf hmeas_k17_n05_087 hasc_k17_n05_087 hgeom_k17_n05_087 hdet_k17_n05_087)) (sheet_k17_n05_088 hf hmeas_k17_n05_088 hasc_k17_n05_088 hgeom_k17_n05_088 hdet_k17_n05_088)) (sheet_k17_n05_089 hf hmeas_k17_n05_089 hasc_k17_n05_089 hgeom_k17_n05_089 hdet_k17_n05_089)) (sheet_k17_n05_090 hf hmeas_k17_n05_090 hasc_k17_n05_090 hgeom_k17_n05_090 hdet_k17_n05_090)
    _ = _ := by rw [←units_k17_n05]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k17_n05

end
end PrimeGap37.ExtM

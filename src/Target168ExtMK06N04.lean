import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k06_n04_000 : intRows 4 := ![![15910,15910,26135,42045],![19652,19652,22393,38303],![15910,19652,22393,42045],![17781,17781,22393,42045]]

def a_k06_n04_000 : digs 4 := ![306660300000000,369750420000000,306660300000000,306660300000000]

def plan_k06_n04_000 : MidPlan 4 4 := (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k06_n04_000 : ∀ i, ∑ j, z_k06_n04_000 i j = 100000 := by
  decide +kernel

theorem normalized_k06_n04_000 : normalized (scaleRows 100000 z_k06_n04_000) :=
  normalized_of_rows (by decide) rows_k06_n04_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n04_000 : a_k06_n04_000 = fun i => ExtD.bitHeight 6 383 2 3 100000 (z_k06_n04_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n04_000 : wideNumer (10^18) plan_k06_n04_000 100000 z_k06_n04_000 a_k06_n04_000 = some 34186601587733924176621012264943468744448000000000000000 := by
  decide +kernel

theorem chopped_k06_n04_000 : Chopped (scaleRows 100000 z_k06_n04_000) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 6 383 2 3 100000 (z_k06_n04_000 i))) ((34186601587733924176621012264943468744448000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k06_n04_000]
  exact run_wide (by decide) (by decide) evaluate_k06_n04_000

theorem price_k06_n04_000 (hdet : (fullMatrix (scaleRows 100000 z_k06_n04_000)).det = (2619879724400000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k06_n04_000) * (normVol 3 * ((34186601587733924176621012264943468744448000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (84361120480:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n04_000 hdet (by decide +kernel)

theorem sheet_k06_n04_000 (hf : FiniteKK 6 3) {D_k06_n04_000 : Set (cube 3)} (hmeas : MeasurableSet D_k06_n04_000)
    (hasc : D_k06_n04_000 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k06_n04_000, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 6) (finish x) 2 ∧ readsCut 6 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k06_n04_000)).det = (2619879724400000:ℤ) / (100000^4:ℤ)) :
    sheet 6 (shell (scaleRows 100000 z_k06_n04_000) ∩ D_k06_n04_000) ≤ (84361120480:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n04_000 100000 z_k06_n04_000 (fun i => ExtD.bitHeight 6 383 2 3 100000 (z_k06_n04_000 i)) = some 34186601587733924176621012264943468744448000000000000000 := by
    rw [←height_k06_n04_000]
    exact evaluate_k06_n04_000
  have htracks : tracks 6 D_k06_n04_000 (scaleRows 100000 z_k06_n04_000) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 6 383 2 3 100000 (z_k06_n04_000 i))) := by
    exact ExtD.family4_tracks (k := 6) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k06_n04_000) (D := D_k06_n04_000)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k06_n04_000 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 34186601587733924176621012264943468744448000000000000000) (A := fun i => ExtD.bitHeight 6 383 2 3 100000 (z_k06_n04_000 i)) (Z := z_k06_n04_000) (D := D_k06_n04_000) (t := plan_k06_n04_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n04_000 htracks
  exact hp.trans (price_k06_n04_000 hdet)

#print axioms rows_k06_n04_000

#print axioms normalized_k06_n04_000

#print axioms height_k06_n04_000

#print axioms evaluate_k06_n04_000

#print axioms chopped_k06_n04_000

#print axioms price_k06_n04_000

#print axioms sheet_k06_n04_000

def z_k06_n04_001 : intRows 4 := ![![8409,8409,8409,14773],![8320,8409,8409,14862],![8320,8320,8320,15040],![8320,8320,8498,14862]]

def a_k06_n04_001 : digs 4 := ![156182820000000,154682280000000,151681200000000,154682280000000]

def plan_k06_n04_001 : MidPlan 4 4 := (.node 0 2 (.node 2 3 (.node 0 3 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 0 3 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k06_n04_001 : ∀ i, ∑ j, z_k06_n04_001 i j = 40000 := by
  decide +kernel

theorem normalized_k06_n04_001 : normalized (scaleRows 40000 z_k06_n04_001) :=
  normalized_of_rows (by decide) rows_k06_n04_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n04_001 : a_k06_n04_001 = fun i => ExtD.bitHeight 6 383 3 3 40000 (z_k06_n04_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n04_001 : wideNumer (10^18) plan_k06_n04_001 40000 z_k06_n04_001 a_k06_n04_001 = some 3430607684075791298797791581416923572851200000000000000 := by
  decide +kernel

theorem chopped_k06_n04_001 : Chopped (scaleRows 40000 z_k06_n04_001) (scaleVec 240000000000000 (fun i => ExtD.bitHeight 6 383 3 3 40000 (z_k06_n04_001 i))) ((3430607684075791298797791581416923572851200000000000000:ℝ) / treeDenom 4 4 (10^18) 240000000000000) := by
  rw [←height_k06_n04_001]
  exact run_wide (by decide) (by decide) evaluate_k06_n04_001

theorem price_k06_n04_001 (hdet : (fullMatrix (scaleRows 40000 z_k06_n04_001)).det = (-56397520000:ℤ) / (40000^4:ℤ)) :
    jac (scaleRows 40000 z_k06_n04_001) * (normVol 3 * ((3430607684075791298797791581416923572851200000000000000:ℝ) / treeDenom 4 4 (10^18) 240000000000000)) ≤
      (44491411:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n04_001 hdet (by decide +kernel)

theorem sheet_k06_n04_001 (hf : FiniteKK 6 3) {D_k06_n04_001 : Set (cube 3)} (hmeas : MeasurableSet D_k06_n04_001)
    (hasc : D_k06_n04_001 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k06_n04_001, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 6) (finish x) 3 ∧ readsCut 6 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 40000 z_k06_n04_001)).det = (-56397520000:ℤ) / (40000^4:ℤ)) :
    sheet 6 (shell (scaleRows 40000 z_k06_n04_001) ∩ D_k06_n04_001) ≤ (44491411:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n04_001 40000 z_k06_n04_001 (fun i => ExtD.bitHeight 6 383 3 3 40000 (z_k06_n04_001 i)) = some 3430607684075791298797791581416923572851200000000000000 := by
    rw [←height_k06_n04_001]
    exact evaluate_k06_n04_001
  have htracks : tracks 6 D_k06_n04_001 (scaleRows 40000 z_k06_n04_001) (scaleVec 240000000000000 (fun i => ExtD.bitHeight 6 383 3 3 40000 (z_k06_n04_001 i))) := by
    exact ExtD.family4_tracks (k := 6) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 40000) (Z := z_k06_n04_001) (D := D_k06_n04_001)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k06_n04_001 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 40000) (e := 240000000000000)
    (c := 3430607684075791298797791581416923572851200000000000000) (A := fun i => ExtD.bitHeight 6 383 3 3 40000 (z_k06_n04_001 i)) (Z := z_k06_n04_001) (D := D_k06_n04_001) (t := plan_k06_n04_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n04_001 htracks
  exact hp.trans (price_k06_n04_001 hdet)

#print axioms rows_k06_n04_001

#print axioms normalized_k06_n04_001

#print axioms height_k06_n04_001

#print axioms evaluate_k06_n04_001

#print axioms chopped_k06_n04_001

#print axioms price_k06_n04_001

#print axioms sheet_k06_n04_001

def z_k06_n04_002 : intRows 4 := ![![6364,8409,8409,16818],![8320,8409,8409,14862],![8320,8320,8320,15040],![8320,8320,8498,14862]]

def a_k06_n04_002 : digs 4 := ![121704120000000,154682280000000,151681200000000,154682280000000]

def plan_k06_n04_002 : MidPlan 4 4 := (.node 0 3 (.node 0 1 (.node 0 3 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 0 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k06_n04_002 : ∀ i, ∑ j, z_k06_n04_002 i j = 40000 := by
  decide +kernel

theorem normalized_k06_n04_002 : normalized (scaleRows 40000 z_k06_n04_002) :=
  normalized_of_rows (by decide) rows_k06_n04_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n04_002 : a_k06_n04_002 = fun i => ExtD.bitHeight 6 383 3 3 40000 (z_k06_n04_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n04_002 : wideNumer (10^18) plan_k06_n04_002 40000 z_k06_n04_002 a_k06_n04_002 = some 3577241089013781165191264532363523319577600000000000000 := by
  decide +kernel

theorem chopped_k06_n04_002 : Chopped (scaleRows 40000 z_k06_n04_002) (scaleVec 240000000000000 (fun i => ExtD.bitHeight 6 383 3 3 40000 (z_k06_n04_002 i))) ((3577241089013781165191264532363523319577600000000000000:ℝ) / treeDenom 4 4 (10^18) 240000000000000) := by
  rw [←height_k06_n04_002]
  exact run_wide (by decide) (by decide) evaluate_k06_n04_002

theorem price_k06_n04_002 (hdet : (fullMatrix (scaleRows 40000 z_k06_n04_002)).det = (1239478080000:ℤ) / (40000^4:ℤ)) :
    jac (scaleRows 40000 z_k06_n04_002) * (normVol 3 * ((3577241089013781165191264532363523319577600000000000000:ℝ) / treeDenom 4 4 (10^18) 240000000000000)) ≤
      (1019605497:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n04_002 hdet (by decide +kernel)

theorem sheet_k06_n04_002 (hf : FiniteKK 6 3) {D_k06_n04_002 : Set (cube 3)} (hmeas : MeasurableSet D_k06_n04_002)
    (hasc : D_k06_n04_002 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k06_n04_002, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 6) (finish x) 3 ∧ readsCut 6 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 40000 z_k06_n04_002)).det = (1239478080000:ℤ) / (40000^4:ℤ)) :
    sheet 6 (shell (scaleRows 40000 z_k06_n04_002) ∩ D_k06_n04_002) ≤ (1019605497:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n04_002 40000 z_k06_n04_002 (fun i => ExtD.bitHeight 6 383 3 3 40000 (z_k06_n04_002 i)) = some 3577241089013781165191264532363523319577600000000000000 := by
    rw [←height_k06_n04_002]
    exact evaluate_k06_n04_002
  have htracks : tracks 6 D_k06_n04_002 (scaleRows 40000 z_k06_n04_002) (scaleVec 240000000000000 (fun i => ExtD.bitHeight 6 383 3 3 40000 (z_k06_n04_002 i))) := by
    exact ExtD.family4_tracks (k := 6) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 40000) (Z := z_k06_n04_002) (D := D_k06_n04_002)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k06_n04_002 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 40000) (e := 240000000000000)
    (c := 3577241089013781165191264532363523319577600000000000000) (A := fun i => ExtD.bitHeight 6 383 3 3 40000 (z_k06_n04_002 i)) (Z := z_k06_n04_002) (D := D_k06_n04_002) (t := plan_k06_n04_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n04_002 htracks
  exact hp.trans (price_k06_n04_002 hdet)

#print axioms rows_k06_n04_002

#print axioms normalized_k06_n04_002

#print axioms height_k06_n04_002

#print axioms evaluate_k06_n04_002

#print axioms chopped_k06_n04_002

#print axioms price_k06_n04_002

#print axioms sheet_k06_n04_002

def z_k06_n04_003 : intRows 4 := ![![6364,8409,8409,16818],![8320,8320,8320,15040],![8320,8320,8498,14862],![6364,8320,8498,16818]]

def a_k06_n04_003 : digs 4 := ![121704120000000,151681200000000,154682280000000,121704120000000]

def plan_k06_n04_003 : MidPlan 4 4 := (.node 0 2 (.node 2 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k06_n04_003 : ∀ i, ∑ j, z_k06_n04_003 i j = 40000 := by
  decide +kernel

theorem normalized_k06_n04_003 : normalized (scaleRows 40000 z_k06_n04_003) :=
  normalized_of_rows (by decide) rows_k06_n04_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n04_003 : a_k06_n04_003 = fun i => ExtD.bitHeight 6 383 3 3 40000 (z_k06_n04_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n04_003 : wideNumer (10^18) plan_k06_n04_003 40000 z_k06_n04_003 a_k06_n04_003 = some 3758203916013786612136183896135908258764800000000000000 := by
  decide +kernel

theorem chopped_k06_n04_003 : Chopped (scaleRows 40000 z_k06_n04_003) (scaleVec 240000000000000 (fun i => ExtD.bitHeight 6 383 3 3 40000 (z_k06_n04_003 i))) ((3758203916013786612136183896135908258764800000000000000:ℝ) / treeDenom 4 4 (10^18) 240000000000000) := by
  rw [←height_k06_n04_003]
  exact run_wide (by decide) (by decide) evaluate_k06_n04_003

theorem price_k06_n04_003 (hdet : (fullMatrix (scaleRows 40000 z_k06_n04_003)).det = (-1239478080000:ℤ) / (40000^4:ℤ)) :
    jac (scaleRows 40000 z_k06_n04_003) * (normVol 3 * ((3758203916013786612136183896135908258764800000000000000:ℝ) / treeDenom 4 4 (10^18) 240000000000000)) ≤
      (1071184546:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n04_003 hdet (by decide +kernel)

theorem sheet_k06_n04_003 (hf : FiniteKK 6 3) {D_k06_n04_003 : Set (cube 3)} (hmeas : MeasurableSet D_k06_n04_003)
    (hasc : D_k06_n04_003 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k06_n04_003, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 6) (finish x) 3 ∧ readsCut 6 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 40000 z_k06_n04_003)).det = (-1239478080000:ℤ) / (40000^4:ℤ)) :
    sheet 6 (shell (scaleRows 40000 z_k06_n04_003) ∩ D_k06_n04_003) ≤ (1071184546:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n04_003 40000 z_k06_n04_003 (fun i => ExtD.bitHeight 6 383 3 3 40000 (z_k06_n04_003 i)) = some 3758203916013786612136183896135908258764800000000000000 := by
    rw [←height_k06_n04_003]
    exact evaluate_k06_n04_003
  have htracks : tracks 6 D_k06_n04_003 (scaleRows 40000 z_k06_n04_003) (scaleVec 240000000000000 (fun i => ExtD.bitHeight 6 383 3 3 40000 (z_k06_n04_003 i))) := by
    exact ExtD.family4_tracks (k := 6) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 40000) (Z := z_k06_n04_003) (D := D_k06_n04_003)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k06_n04_003 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 40000) (e := 240000000000000)
    (c := 3758203916013786612136183896135908258764800000000000000) (A := fun i => ExtD.bitHeight 6 383 3 3 40000 (z_k06_n04_003 i)) (Z := z_k06_n04_003) (D := D_k06_n04_003) (t := plan_k06_n04_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n04_003 htracks
  exact hp.trans (price_k06_n04_003 hdet)

#print axioms rows_k06_n04_003

#print axioms normalized_k06_n04_003

#print axioms height_k06_n04_003

#print axioms evaluate_k06_n04_003

#print axioms chopped_k06_n04_003

#print axioms price_k06_n04_003

#print axioms sheet_k06_n04_003

def z_k06_n04_004 : intRows 4 := ![![6364,8409,8409,16818],![8320,8320,8320,15040],![6542,8320,8320,16818],![6364,8320,8498,16818]]

def a_k06_n04_004 : digs 4 := ![121704120000000,151681200000000,121704120000000,121704120000000]

def plan_k06_n04_004 : MidPlan 4 4 := (.node 1 3 (.node 0 1 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 3 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 1 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k06_n04_004 : ∀ i, ∑ j, z_k06_n04_004 i j = 40000 := by
  decide +kernel

theorem normalized_k06_n04_004 : normalized (scaleRows 40000 z_k06_n04_004) :=
  normalized_of_rows (by decide) rows_k06_n04_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n04_004 : a_k06_n04_004 = fun i => ExtD.bitHeight 6 383 3 3 40000 (z_k06_n04_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n04_004 : wideNumer (10^18) plan_k06_n04_004 40000 z_k06_n04_004 a_k06_n04_004 = some 3887471975864869343706073386094365151449600000000000000 := by
  decide +kernel

theorem chopped_k06_n04_004 : Chopped (scaleRows 40000 z_k06_n04_004) (scaleVec 240000000000000 (fun i => ExtD.bitHeight 6 383 3 3 40000 (z_k06_n04_004 i))) ((3887471975864869343706073386094365151449600000000000000:ℝ) / treeDenom 4 4 (10^18) 240000000000000) := by
  rw [←height_k06_n04_004]
  exact run_wide (by decide) (by decide) evaluate_k06_n04_004

theorem price_k06_n04_004 (hdet : (fullMatrix (scaleRows 40000 z_k06_n04_004)).det = (1126683040000:ℤ) / (40000^4:ℤ)) :
    jac (scaleRows 40000 z_k06_n04_004) * (normVol 3 * ((3887471975864869343706073386094365151449600000000000000:ℝ) / treeDenom 4 4 (10^18) 240000000000000)) ≤
      (1007196332:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n04_004 hdet (by decide +kernel)

theorem sheet_k06_n04_004 (hf : FiniteKK 6 3) {D_k06_n04_004 : Set (cube 3)} (hmeas : MeasurableSet D_k06_n04_004)
    (hasc : D_k06_n04_004 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k06_n04_004, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 6) (finish x) 3 ∧ readsCut 6 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 40000 z_k06_n04_004)).det = (1126683040000:ℤ) / (40000^4:ℤ)) :
    sheet 6 (shell (scaleRows 40000 z_k06_n04_004) ∩ D_k06_n04_004) ≤ (1007196332:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n04_004 40000 z_k06_n04_004 (fun i => ExtD.bitHeight 6 383 3 3 40000 (z_k06_n04_004 i)) = some 3887471975864869343706073386094365151449600000000000000 := by
    rw [←height_k06_n04_004]
    exact evaluate_k06_n04_004
  have htracks : tracks 6 D_k06_n04_004 (scaleRows 40000 z_k06_n04_004) (scaleVec 240000000000000 (fun i => ExtD.bitHeight 6 383 3 3 40000 (z_k06_n04_004 i))) := by
    exact ExtD.family4_tracks (k := 6) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 40000) (Z := z_k06_n04_004) (D := D_k06_n04_004)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k06_n04_004 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 40000) (e := 240000000000000)
    (c := 3887471975864869343706073386094365151449600000000000000) (A := fun i => ExtD.bitHeight 6 383 3 3 40000 (z_k06_n04_004 i)) (Z := z_k06_n04_004) (D := D_k06_n04_004) (t := plan_k06_n04_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n04_004 htracks
  exact hp.trans (price_k06_n04_004 hdet)

#print axioms rows_k06_n04_004

#print axioms normalized_k06_n04_004

#print axioms height_k06_n04_004

#print axioms evaluate_k06_n04_004

#print axioms chopped_k06_n04_004

#print axioms price_k06_n04_004

#print axioms sheet_k06_n04_004

def z_k06_n04_005 : intRows 4 := ![![19652,19652,22393,38303],![20800,20800,20800,37600],![20800,20800,21245,37155],![15910,20800,21245,42045]]

def a_k06_n04_005 : digs 4 := ![367350420000000,379203000000000,386705700000000,304260300000000]

def plan_k06_n04_005 : MidPlan 4 4 := (.node 2 3 (.node 1 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf))) (.node 2 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k06_n04_005 : ∀ i, ∑ j, z_k06_n04_005 i j = 100000 := by
  decide +kernel

theorem normalized_k06_n04_005 : normalized (scaleRows 100000 z_k06_n04_005) :=
  normalized_of_rows (by decide) rows_k06_n04_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n04_005 : a_k06_n04_005 = fun i => ExtD.bitHeight 6 383 3 3 100000 (z_k06_n04_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n04_005 : wideNumer (10^18) plan_k06_n04_005 100000 z_k06_n04_005 a_k06_n04_005 = some 23265609706119671460320916252892578674227200000000000000 := by
  decide +kernel

theorem chopped_k06_n04_005 : Chopped (scaleRows 100000 z_k06_n04_005) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 6 383 3 3 100000 (z_k06_n04_005 i))) ((23265609706119671460320916252892578674227200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k06_n04_005]
  exact run_wide (by decide) (by decide) evaluate_k06_n04_005

theorem price_k06_n04_005 (hdet : (fullMatrix (scaleRows 100000 z_k06_n04_005)).det = (249810540000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k06_n04_005) * (normVol 3 * ((23265609706119671460320916252892578674227200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (5474320894:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n04_005 hdet (by decide +kernel)

theorem sheet_k06_n04_005 (hf : FiniteKK 6 3) {D_k06_n04_005 : Set (cube 3)} (hmeas : MeasurableSet D_k06_n04_005)
    (hasc : D_k06_n04_005 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k06_n04_005, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 6) (finish x) 3 ∧ readsCut 6 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k06_n04_005)).det = (249810540000000:ℤ) / (100000^4:ℤ)) :
    sheet 6 (shell (scaleRows 100000 z_k06_n04_005) ∩ D_k06_n04_005) ≤ (5474320894:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n04_005 100000 z_k06_n04_005 (fun i => ExtD.bitHeight 6 383 3 3 100000 (z_k06_n04_005 i)) = some 23265609706119671460320916252892578674227200000000000000 := by
    rw [←height_k06_n04_005]
    exact evaluate_k06_n04_005
  have htracks : tracks 6 D_k06_n04_005 (scaleRows 100000 z_k06_n04_005) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 6 383 3 3 100000 (z_k06_n04_005 i))) := by
    exact ExtD.family4_tracks (k := 6) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k06_n04_005) (D := D_k06_n04_005)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k06_n04_005 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 23265609706119671460320916252892578674227200000000000000) (A := fun i => ExtD.bitHeight 6 383 3 3 100000 (z_k06_n04_005 i)) (Z := z_k06_n04_005) (D := D_k06_n04_005) (t := plan_k06_n04_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n04_005 htracks
  exact hp.trans (price_k06_n04_005 hdet)

#print axioms rows_k06_n04_005

#print axioms normalized_k06_n04_005

#print axioms height_k06_n04_005

#print axioms evaluate_k06_n04_005

#print axioms chopped_k06_n04_005

#print axioms price_k06_n04_005

#print axioms sheet_k06_n04_005

def z_k06_n04_006 : intRows 4 := ![![19652,19652,22393,38303],![20800,20800,20800,37600],![16355,20800,20800,42045],![15910,20800,21245,42045]]

def a_k06_n04_006 : digs 4 := ![367350420000000,379203000000000,304260300000000,304260300000000]

def plan_k06_n04_006 : MidPlan 4 4 := (.node 1 3 (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 1 3 (.node 0 2 .leaf .leaf) (.node 1 2 .leaf .leaf))))

theorem rows_k06_n04_006 : ∀ i, ∑ j, z_k06_n04_006 i j = 100000 := by
  decide +kernel

theorem normalized_k06_n04_006 : normalized (scaleRows 100000 z_k06_n04_006) :=
  normalized_of_rows (by decide) rows_k06_n04_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n04_006 : a_k06_n04_006 = fun i => ExtD.bitHeight 6 383 3 3 100000 (z_k06_n04_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n04_006 : wideNumer (10^18) plan_k06_n04_006 100000 z_k06_n04_006 a_k06_n04_006 = some 24094724685548879545335257801542454208153600000000000000 := by
  decide +kernel

theorem chopped_k06_n04_006 : Chopped (scaleRows 100000 z_k06_n04_006) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 6 383 3 3 100000 (z_k06_n04_006 i))) ((24094724685548879545335257801542454208153600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k06_n04_006]
  exact run_wide (by decide) (by decide) evaluate_k06_n04_006

theorem price_k06_n04_006 (hdet : (fullMatrix (scaleRows 100000 z_k06_n04_006)).det = (-227077270000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k06_n04_006) * (normVol 3 * ((24094724685548879545335257801542454208153600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (5153481098:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n04_006 hdet (by decide +kernel)

theorem sheet_k06_n04_006 (hf : FiniteKK 6 3) {D_k06_n04_006 : Set (cube 3)} (hmeas : MeasurableSet D_k06_n04_006)
    (hasc : D_k06_n04_006 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k06_n04_006, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 6) (finish x) 3 ∧ readsCut 6 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k06_n04_006)).det = (-227077270000000:ℤ) / (100000^4:ℤ)) :
    sheet 6 (shell (scaleRows 100000 z_k06_n04_006) ∩ D_k06_n04_006) ≤ (5153481098:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n04_006 100000 z_k06_n04_006 (fun i => ExtD.bitHeight 6 383 3 3 100000 (z_k06_n04_006 i)) = some 24094724685548879545335257801542454208153600000000000000 := by
    rw [←height_k06_n04_006]
    exact evaluate_k06_n04_006
  have htracks : tracks 6 D_k06_n04_006 (scaleRows 100000 z_k06_n04_006) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 6 383 3 3 100000 (z_k06_n04_006 i))) := by
    exact ExtD.family4_tracks (k := 6) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k06_n04_006) (D := D_k06_n04_006)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k06_n04_006 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 24094724685548879545335257801542454208153600000000000000) (A := fun i => ExtD.bitHeight 6 383 3 3 100000 (z_k06_n04_006 i)) (Z := z_k06_n04_006) (D := D_k06_n04_006) (t := plan_k06_n04_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n04_006 htracks
  exact hp.trans (price_k06_n04_006 hdet)

#print axioms rows_k06_n04_006

#print axioms normalized_k06_n04_006

#print axioms height_k06_n04_006

#print axioms evaluate_k06_n04_006

#print axioms chopped_k06_n04_006

#print axioms price_k06_n04_006

#print axioms sheet_k06_n04_006

def z_k06_n04_007 : intRows 4 := ![![39304,39304,44786,76606],![41600,41600,41600,75200],![32710,41600,41600,84090],![37155,37155,41600,84090]]

def a_k06_n04_007 : digs 4 := ![734700840000000,758406000000000,608520600000000,608520600000000]

def plan_k06_n04_007 : MidPlan 4 4 := (.node 1 2 (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 1 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf))))

theorem rows_k06_n04_007 : ∀ i, ∑ j, z_k06_n04_007 i j = 200000 := by
  decide +kernel

theorem normalized_k06_n04_007 : normalized (scaleRows 200000 z_k06_n04_007) :=
  normalized_of_rows (by decide) rows_k06_n04_007

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n04_007 : a_k06_n04_007 = fun i => ExtD.bitHeight 6 383 3 3 200000 (z_k06_n04_007 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n04_007 : wideNumer (10^18) plan_k06_n04_007 200000 z_k06_n04_007 a_k06_n04_007 = some 94855161251184378845326598039604560216524800000000000000 := by
  decide +kernel

theorem chopped_k06_n04_007 : Chopped (scaleRows 200000 z_k06_n04_007) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 6 383 3 3 200000 (z_k06_n04_007 i))) ((94855161251184378845326598039604560216524800000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k06_n04_007]
  exact run_wide (by decide) (by decide) evaluate_k06_n04_007

theorem price_k06_n04_007 (hdet : (fullMatrix (scaleRows 200000 z_k06_n04_007)).det = (25179627060000000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k06_n04_007) * (normVol 3 * ((94855161251184378845326598039604560216524800000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (35150810304:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n04_007 hdet (by decide +kernel)

theorem sheet_k06_n04_007 (hf : FiniteKK 6 3) {D_k06_n04_007 : Set (cube 3)} (hmeas : MeasurableSet D_k06_n04_007)
    (hasc : D_k06_n04_007 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k06_n04_007, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 6) (finish x) 3 ∧ readsCut 6 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k06_n04_007)).det = (25179627060000000:ℤ) / (200000^4:ℤ)) :
    sheet 6 (shell (scaleRows 200000 z_k06_n04_007) ∩ D_k06_n04_007) ≤ (35150810304:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n04_007 200000 z_k06_n04_007 (fun i => ExtD.bitHeight 6 383 3 3 200000 (z_k06_n04_007 i)) = some 94855161251184378845326598039604560216524800000000000000 := by
    rw [←height_k06_n04_007]
    exact evaluate_k06_n04_007
  have htracks : tracks 6 D_k06_n04_007 (scaleRows 200000 z_k06_n04_007) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 6 383 3 3 200000 (z_k06_n04_007 i))) := by
    exact ExtD.family4_tracks (k := 6) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k06_n04_007) (D := D_k06_n04_007)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k06_n04_007 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 94855161251184378845326598039604560216524800000000000000) (A := fun i => ExtD.bitHeight 6 383 3 3 200000 (z_k06_n04_007 i)) (Z := z_k06_n04_007) (D := D_k06_n04_007) (t := plan_k06_n04_007)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n04_007 htracks
  exact hp.trans (price_k06_n04_007 hdet)

#print axioms rows_k06_n04_007

#print axioms normalized_k06_n04_007

#print axioms height_k06_n04_007

#print axioms evaluate_k06_n04_007

#print axioms chopped_k06_n04_007

#print axioms price_k06_n04_007

#print axioms sheet_k06_n04_007

def z_k06_n04_008 : intRows 4 := ![![19652,19652,22393,38303],![15910,19652,22393,42045],![16355,20800,20800,42045],![15910,20800,21245,42045]]

def a_k06_n04_008 : digs 4 := ![367350420000000,304260300000000,304260300000000,304260300000000]

def plan_k06_n04_008 : MidPlan 4 4 := (.node 0 3 (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 3 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k06_n04_008 : ∀ i, ∑ j, z_k06_n04_008 i j = 100000 := by
  decide +kernel

theorem normalized_k06_n04_008 : normalized (scaleRows 100000 z_k06_n04_008) :=
  normalized_of_rows (by decide) rows_k06_n04_008

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n04_008 : a_k06_n04_008 = fun i => ExtD.bitHeight 6 383 3 3 100000 (z_k06_n04_008 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n04_008 : wideNumer (10^18) plan_k06_n04_008 100000 z_k06_n04_008 a_k06_n04_008 = some 26585679086164871256306898543577304610252800000000000000 := by
  decide +kernel

theorem chopped_k06_n04_008 : Chopped (scaleRows 100000 z_k06_n04_008) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 6 383 3 3 100000 (z_k06_n04_008 i))) ((26585679086164871256306898543577304610252800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k06_n04_008]
  exact run_wide (by decide) (by decide) evaluate_k06_n04_008

theorem price_k06_n04_008 (hdet : (fullMatrix (scaleRows 100000 z_k06_n04_008)).det = (191163812000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k06_n04_008) * (normVol 3 * ((26585679086164871256306898543577304610252800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (4786945634:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n04_008 hdet (by decide +kernel)

theorem sheet_k06_n04_008 (hf : FiniteKK 6 3) {D_k06_n04_008 : Set (cube 3)} (hmeas : MeasurableSet D_k06_n04_008)
    (hasc : D_k06_n04_008 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k06_n04_008, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 6) (finish x) 3 ∧ readsCut 6 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k06_n04_008)).det = (191163812000000:ℤ) / (100000^4:ℤ)) :
    sheet 6 (shell (scaleRows 100000 z_k06_n04_008) ∩ D_k06_n04_008) ≤ (4786945634:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n04_008 100000 z_k06_n04_008 (fun i => ExtD.bitHeight 6 383 3 3 100000 (z_k06_n04_008 i)) = some 26585679086164871256306898543577304610252800000000000000 := by
    rw [←height_k06_n04_008]
    exact evaluate_k06_n04_008
  have htracks : tracks 6 D_k06_n04_008 (scaleRows 100000 z_k06_n04_008) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 6 383 3 3 100000 (z_k06_n04_008 i))) := by
    exact ExtD.family4_tracks (k := 6) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k06_n04_008) (D := D_k06_n04_008)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k06_n04_008 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 26585679086164871256306898543577304610252800000000000000) (A := fun i => ExtD.bitHeight 6 383 3 3 100000 (z_k06_n04_008 i)) (Z := z_k06_n04_008) (D := D_k06_n04_008) (t := plan_k06_n04_008)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n04_008 htracks
  exact hp.trans (price_k06_n04_008 hdet)

#print axioms rows_k06_n04_008

#print axioms normalized_k06_n04_008

#print axioms height_k06_n04_008

#print axioms evaluate_k06_n04_008

#print axioms chopped_k06_n04_008

#print axioms price_k06_n04_008

#print axioms sheet_k06_n04_008

def z_k06_n04_009 : intRows 4 := ![![39304,39304,44786,76606],![31820,39304,44786,84090],![35562,35562,44786,84090],![37155,37155,41600,84090]]

def a_k06_n04_009 : digs 4 := ![734700840000000,608520600000000,608520600000000,608520600000000]

def plan_k06_n04_009 : MidPlan 4 4 := (.node 0 1 (.node 1 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k06_n04_009 : ∀ i, ∑ j, z_k06_n04_009 i j = 200000 := by
  decide +kernel

theorem normalized_k06_n04_009 : normalized (scaleRows 200000 z_k06_n04_009) :=
  normalized_of_rows (by decide) rows_k06_n04_009

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n04_009 : a_k06_n04_009 = fun i => ExtD.bitHeight 6 383 3 3 200000 (z_k06_n04_009 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n04_009 : wideNumer (10^18) plan_k06_n04_009 200000 z_k06_n04_009 a_k06_n04_009 = some 109775919941993764858628208006263448236851200000000000000 := by
  decide +kernel

theorem chopped_k06_n04_009 : Chopped (scaleRows 200000 z_k06_n04_009) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 6 383 3 3 200000 (z_k06_n04_009 i))) ((109775919941993764858628208006263448236851200000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k06_n04_009]
  exact run_wide (by decide) (by decide) evaluate_k06_n04_009

theorem price_k06_n04_009 (hdet : (fullMatrix (scaleRows 200000 z_k06_n04_009)).det = (17844867561600000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k06_n04_009) * (normVol 3 * ((109775919941993764858628208006263448236851200000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (28830056615:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n04_009 hdet (by decide +kernel)

theorem sheet_k06_n04_009 (hf : FiniteKK 6 3) {D_k06_n04_009 : Set (cube 3)} (hmeas : MeasurableSet D_k06_n04_009)
    (hasc : D_k06_n04_009 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k06_n04_009, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 6) (finish x) 3 ∧ readsCut 6 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k06_n04_009)).det = (17844867561600000:ℤ) / (200000^4:ℤ)) :
    sheet 6 (shell (scaleRows 200000 z_k06_n04_009) ∩ D_k06_n04_009) ≤ (28830056615:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n04_009 200000 z_k06_n04_009 (fun i => ExtD.bitHeight 6 383 3 3 200000 (z_k06_n04_009 i)) = some 109775919941993764858628208006263448236851200000000000000 := by
    rw [←height_k06_n04_009]
    exact evaluate_k06_n04_009
  have htracks : tracks 6 D_k06_n04_009 (scaleRows 200000 z_k06_n04_009) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 6 383 3 3 200000 (z_k06_n04_009 i))) := by
    exact ExtD.family4_tracks (k := 6) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k06_n04_009) (D := D_k06_n04_009)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k06_n04_009 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 109775919941993764858628208006263448236851200000000000000) (A := fun i => ExtD.bitHeight 6 383 3 3 200000 (z_k06_n04_009 i)) (Z := z_k06_n04_009) (D := D_k06_n04_009) (t := plan_k06_n04_009)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n04_009 htracks
  exact hp.trans (price_k06_n04_009 hdet)

#print axioms rows_k06_n04_009

#print axioms normalized_k06_n04_009

#print axioms height_k06_n04_009

#print axioms evaluate_k06_n04_009

#print axioms chopped_k06_n04_009

#print axioms price_k06_n04_009

#print axioms sheet_k06_n04_009

def z_k06_n04_010 : intRows 4 := ![![39304,39304,44786,76606],![31820,39304,44786,84090],![32710,41600,41600,84090],![37155,37155,41600,84090]]

def a_k06_n04_010 : digs 4 := ![734700840000000,608520600000000,608520600000000,608520600000000]

def plan_k06_n04_010 : MidPlan 4 4 := (.node 0 2 (.node 1 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k06_n04_010 : ∀ i, ∑ j, z_k06_n04_010 i j = 200000 := by
  decide +kernel

theorem normalized_k06_n04_010 : normalized (scaleRows 200000 z_k06_n04_010) :=
  normalized_of_rows (by decide) rows_k06_n04_010

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n04_010 : a_k06_n04_010 = fun i => ExtD.bitHeight 6 383 3 3 200000 (z_k06_n04_010 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n04_010 : wideNumer (10^18) plan_k06_n04_010 200000 z_k06_n04_010 a_k06_n04_010 = some 104520064770491688057355503220785593801318400000000000000 := by
  decide +kernel

theorem chopped_k06_n04_010 : Chopped (scaleRows 200000 z_k06_n04_010) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 6 383 3 3 200000 (z_k06_n04_010 i))) ((104520064770491688057355503220785593801318400000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k06_n04_010]
  exact run_wide (by decide) (by decide) evaluate_k06_n04_010

theorem price_k06_n04_010 (hdet : (fullMatrix (scaleRows 200000 z_k06_n04_010)).det = (-21197337336000000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k06_n04_010) * (normVol 3 * ((104520064770491688057355503220785593801318400000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (32606641030:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n04_010 hdet (by decide +kernel)

theorem sheet_k06_n04_010 (hf : FiniteKK 6 3) {D_k06_n04_010 : Set (cube 3)} (hmeas : MeasurableSet D_k06_n04_010)
    (hasc : D_k06_n04_010 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k06_n04_010, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 6) (finish x) 3 ∧ readsCut 6 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k06_n04_010)).det = (-21197337336000000:ℤ) / (200000^4:ℤ)) :
    sheet 6 (shell (scaleRows 200000 z_k06_n04_010) ∩ D_k06_n04_010) ≤ (32606641030:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n04_010 200000 z_k06_n04_010 (fun i => ExtD.bitHeight 6 383 3 3 200000 (z_k06_n04_010 i)) = some 104520064770491688057355503220785593801318400000000000000 := by
    rw [←height_k06_n04_010]
    exact evaluate_k06_n04_010
  have htracks : tracks 6 D_k06_n04_010 (scaleRows 200000 z_k06_n04_010) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 6 383 3 3 200000 (z_k06_n04_010 i))) := by
    exact ExtD.family4_tracks (k := 6) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k06_n04_010) (D := D_k06_n04_010)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k06_n04_010 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 104520064770491688057355503220785593801318400000000000000) (A := fun i => ExtD.bitHeight 6 383 3 3 200000 (z_k06_n04_010 i)) (Z := z_k06_n04_010) (D := D_k06_n04_010) (t := plan_k06_n04_010)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n04_010 htracks
  exact hp.trans (price_k06_n04_010 hdet)

#print axioms rows_k06_n04_010

#print axioms normalized_k06_n04_010

#print axioms height_k06_n04_010

#print axioms evaluate_k06_n04_010

#print axioms chopped_k06_n04_010

#print axioms price_k06_n04_010

#print axioms sheet_k06_n04_010

def z_k06_n04_011 : intRows 4 := ![![23182,23182,23182,50454],![24960,24960,24960,45120],![19626,24960,24960,50454],![22293,22293,24960,50454]]

def a_k06_n04_011 : digs 4 := ![365112360000000,455043600000000,365112360000000,365112360000000]

def plan_k06_n04_011 : MidPlan 4 4 := (.node 1 2 (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k06_n04_011 : ∀ i, ∑ j, z_k06_n04_011 i j = 120000 := by
  decide +kernel

theorem normalized_k06_n04_011 : normalized (scaleRows 120000 z_k06_n04_011) :=
  normalized_of_rows (by decide) rows_k06_n04_011

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n04_011 : a_k06_n04_011 = fun i => ExtD.bitHeight 6 383 3 3 120000 (z_k06_n04_011 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n04_011 : wideNumer (10^18) plan_k06_n04_011 120000 z_k06_n04_011 a_k06_n04_011 = some 33766387041763073681550998436549906596505600000000000000 := by
  decide +kernel

theorem chopped_k06_n04_011 : Chopped (scaleRows 120000 z_k06_n04_011) (scaleVec 720000000000000 (fun i => ExtD.bitHeight 6 383 3 3 120000 (z_k06_n04_011 i))) ((33766387041763073681550998436549906596505600000000000000:ℝ) / treeDenom 4 4 (10^18) 720000000000000) := by
  rw [←height_k06_n04_011]
  exact run_wide (by decide) (by decide) evaluate_k06_n04_011

theorem price_k06_n04_011 (hdet : (fullMatrix (scaleRows 120000 z_k06_n04_011)).det = (-3035211994080000:ℤ) / (120000^4:ℤ)) :
    jac (scaleRows 120000 z_k06_n04_011) * (normVol 3 * ((33766387041763073681550998436549906596505600000000000000:ℝ) / treeDenom 4 4 (10^18) 720000000000000)) ≤
      (32328920441:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n04_011 hdet (by decide +kernel)

theorem sheet_k06_n04_011 (hf : FiniteKK 6 3) {D_k06_n04_011 : Set (cube 3)} (hmeas : MeasurableSet D_k06_n04_011)
    (hasc : D_k06_n04_011 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k06_n04_011, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 6) (finish x) 3 ∧ readsCut 6 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 120000 z_k06_n04_011)).det = (-3035211994080000:ℤ) / (120000^4:ℤ)) :
    sheet 6 (shell (scaleRows 120000 z_k06_n04_011) ∩ D_k06_n04_011) ≤ (32328920441:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n04_011 120000 z_k06_n04_011 (fun i => ExtD.bitHeight 6 383 3 3 120000 (z_k06_n04_011 i)) = some 33766387041763073681550998436549906596505600000000000000 := by
    rw [←height_k06_n04_011]
    exact evaluate_k06_n04_011
  have htracks : tracks 6 D_k06_n04_011 (scaleRows 120000 z_k06_n04_011) (scaleVec 720000000000000 (fun i => ExtD.bitHeight 6 383 3 3 120000 (z_k06_n04_011 i))) := by
    exact ExtD.family4_tracks (k := 6) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 120000) (Z := z_k06_n04_011) (D := D_k06_n04_011)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k06_n04_011 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 120000) (e := 720000000000000)
    (c := 33766387041763073681550998436549906596505600000000000000) (A := fun i => ExtD.bitHeight 6 383 3 3 120000 (z_k06_n04_011 i)) (Z := z_k06_n04_011) (D := D_k06_n04_011) (t := plan_k06_n04_011)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n04_011 htracks
  exact hp.trans (price_k06_n04_011 hdet)

#print axioms rows_k06_n04_011

#print axioms normalized_k06_n04_011

#print axioms height_k06_n04_011

#print axioms evaluate_k06_n04_011

#print axioms chopped_k06_n04_011

#print axioms price_k06_n04_011

#print axioms sheet_k06_n04_011

set_option maxRecDepth 16384 in
theorem units_k06_n04 : (84361120480+44491411+1019605497+1071184546+1007196332+5474320894+5153481098+35150810304+4786945634+28830056615+32606641030+32328920441) = rate 6 2 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k06_n04
    (hdet_k06_n04_000 : (fullMatrix (scaleRows 100000 z_k06_n04_000)).det = (2619879724400000:ℤ) / (100000^4:ℤ))
    (hdet_k06_n04_001 : (fullMatrix (scaleRows 40000 z_k06_n04_001)).det = (-56397520000:ℤ) / (40000^4:ℤ))
    (hdet_k06_n04_002 : (fullMatrix (scaleRows 40000 z_k06_n04_002)).det = (1239478080000:ℤ) / (40000^4:ℤ))
    (hdet_k06_n04_003 : (fullMatrix (scaleRows 40000 z_k06_n04_003)).det = (-1239478080000:ℤ) / (40000^4:ℤ))
    (hdet_k06_n04_004 : (fullMatrix (scaleRows 40000 z_k06_n04_004)).det = (1126683040000:ℤ) / (40000^4:ℤ))
    (hdet_k06_n04_005 : (fullMatrix (scaleRows 100000 z_k06_n04_005)).det = (249810540000000:ℤ) / (100000^4:ℤ))
    (hdet_k06_n04_006 : (fullMatrix (scaleRows 100000 z_k06_n04_006)).det = (-227077270000000:ℤ) / (100000^4:ℤ))
    (hdet_k06_n04_007 : (fullMatrix (scaleRows 200000 z_k06_n04_007)).det = (25179627060000000:ℤ) / (200000^4:ℤ))
    (hdet_k06_n04_008 : (fullMatrix (scaleRows 100000 z_k06_n04_008)).det = (191163812000000:ℤ) / (100000^4:ℤ))
    (hdet_k06_n04_009 : (fullMatrix (scaleRows 200000 z_k06_n04_009)).det = (17844867561600000:ℤ) / (200000^4:ℤ))
    (hdet_k06_n04_010 : (fullMatrix (scaleRows 200000 z_k06_n04_010)).det = (-21197337336000000:ℤ) / (200000^4:ℤ))
    (hdet_k06_n04_011 : (fullMatrix (scaleRows 120000 z_k06_n04_011)).det = (-3035211994080000:ℤ) / (120000^4:ℤ)) :
    (jac (scaleRows 100000 z_k06_n04_000) * (normVol 3 * ((34186601587733924176621012264943468744448000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 40000 z_k06_n04_001) * (normVol 3 * ((3430607684075791298797791581416923572851200000000000000:ℝ) / treeDenom 4 4 (10^18) 240000000000000))+jac (scaleRows 40000 z_k06_n04_002) * (normVol 3 * ((3577241089013781165191264532363523319577600000000000000:ℝ) / treeDenom 4 4 (10^18) 240000000000000))+jac (scaleRows 40000 z_k06_n04_003) * (normVol 3 * ((3758203916013786612136183896135908258764800000000000000:ℝ) / treeDenom 4 4 (10^18) 240000000000000))+jac (scaleRows 40000 z_k06_n04_004) * (normVol 3 * ((3887471975864869343706073386094365151449600000000000000:ℝ) / treeDenom 4 4 (10^18) 240000000000000))+jac (scaleRows 100000 z_k06_n04_005) * (normVol 3 * ((23265609706119671460320916252892578674227200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k06_n04_006) * (normVol 3 * ((24094724685548879545335257801542454208153600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 200000 z_k06_n04_007) * (normVol 3 * ((94855161251184378845326598039604560216524800000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 100000 z_k06_n04_008) * (normVol 3 * ((26585679086164871256306898543577304610252800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 200000 z_k06_n04_009) * (normVol 3 * ((109775919941993764858628208006263448236851200000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k06_n04_010) * (normVol 3 * ((104520064770491688057355503220785593801318400000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 120000 z_k06_n04_011) * (normVol 3 * ((33766387041763073681550998436549906596505600000000000000:ℝ) / treeDenom 4 4 (10^18) 720000000000000))) ≤ (rate 6 2:ℝ) / 10^14 := by
  calc
    _ ≤ ((84361120480:ℝ) / 10^14+(44491411:ℝ) / 10^14+(1019605497:ℝ) / 10^14+(1071184546:ℝ) / 10^14+(1007196332:ℝ) / 10^14+(5474320894:ℝ) / 10^14+(5153481098:ℝ) / 10^14+(35150810304:ℝ) / 10^14+(4786945634:ℝ) / 10^14+(28830056615:ℝ) / 10^14+(32606641030:ℝ) / 10^14+(32328920441:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k06_n04_000 hdet_k06_n04_000) (price_k06_n04_001 hdet_k06_n04_001)) (price_k06_n04_002 hdet_k06_n04_002)) (price_k06_n04_003 hdet_k06_n04_003)) (price_k06_n04_004 hdet_k06_n04_004)) (price_k06_n04_005 hdet_k06_n04_005)) (price_k06_n04_006 hdet_k06_n04_006)) (price_k06_n04_007 hdet_k06_n04_007)) (price_k06_n04_008 hdet_k06_n04_008)) (price_k06_n04_009 hdet_k06_n04_009)) (price_k06_n04_010 hdet_k06_n04_010)) (price_k06_n04_011 hdet_k06_n04_011)
    _ = _ := by rw [←units_k06_n04]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k06_n04

#print axioms price_group_k06_n04

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k06_n04
    (hf : FiniteKK 6 3)
    {D_k06_n04_000 : Set (cube 3)}
    (hmeas_k06_n04_000 : MeasurableSet D_k06_n04_000)
    (hasc_k06_n04_000 : D_k06_n04_000 ⊆ ascending 3)
    (hgeom_k06_n04_000 : ∀ x ∈ D_k06_n04_000, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 6) (finish x) 2 ∧ readsCut 6 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k06_n04_000 : (fullMatrix (scaleRows 100000 z_k06_n04_000)).det = (2619879724400000:ℤ) / (100000^4:ℤ))
    {D_k06_n04_001 : Set (cube 3)}
    (hmeas_k06_n04_001 : MeasurableSet D_k06_n04_001)
    (hasc_k06_n04_001 : D_k06_n04_001 ⊆ ascending 3)
    (hgeom_k06_n04_001 : ∀ x ∈ D_k06_n04_001, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 6) (finish x) 3 ∧ readsCut 6 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k06_n04_001 : (fullMatrix (scaleRows 40000 z_k06_n04_001)).det = (-56397520000:ℤ) / (40000^4:ℤ))
    {D_k06_n04_002 : Set (cube 3)}
    (hmeas_k06_n04_002 : MeasurableSet D_k06_n04_002)
    (hasc_k06_n04_002 : D_k06_n04_002 ⊆ ascending 3)
    (hgeom_k06_n04_002 : ∀ x ∈ D_k06_n04_002, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 6) (finish x) 3 ∧ readsCut 6 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k06_n04_002 : (fullMatrix (scaleRows 40000 z_k06_n04_002)).det = (1239478080000:ℤ) / (40000^4:ℤ))
    {D_k06_n04_003 : Set (cube 3)}
    (hmeas_k06_n04_003 : MeasurableSet D_k06_n04_003)
    (hasc_k06_n04_003 : D_k06_n04_003 ⊆ ascending 3)
    (hgeom_k06_n04_003 : ∀ x ∈ D_k06_n04_003, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 6) (finish x) 3 ∧ readsCut 6 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k06_n04_003 : (fullMatrix (scaleRows 40000 z_k06_n04_003)).det = (-1239478080000:ℤ) / (40000^4:ℤ))
    {D_k06_n04_004 : Set (cube 3)}
    (hmeas_k06_n04_004 : MeasurableSet D_k06_n04_004)
    (hasc_k06_n04_004 : D_k06_n04_004 ⊆ ascending 3)
    (hgeom_k06_n04_004 : ∀ x ∈ D_k06_n04_004, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 6) (finish x) 3 ∧ readsCut 6 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k06_n04_004 : (fullMatrix (scaleRows 40000 z_k06_n04_004)).det = (1126683040000:ℤ) / (40000^4:ℤ))
    {D_k06_n04_005 : Set (cube 3)}
    (hmeas_k06_n04_005 : MeasurableSet D_k06_n04_005)
    (hasc_k06_n04_005 : D_k06_n04_005 ⊆ ascending 3)
    (hgeom_k06_n04_005 : ∀ x ∈ D_k06_n04_005, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 6) (finish x) 3 ∧ readsCut 6 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k06_n04_005 : (fullMatrix (scaleRows 100000 z_k06_n04_005)).det = (249810540000000:ℤ) / (100000^4:ℤ))
    {D_k06_n04_006 : Set (cube 3)}
    (hmeas_k06_n04_006 : MeasurableSet D_k06_n04_006)
    (hasc_k06_n04_006 : D_k06_n04_006 ⊆ ascending 3)
    (hgeom_k06_n04_006 : ∀ x ∈ D_k06_n04_006, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 6) (finish x) 3 ∧ readsCut 6 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k06_n04_006 : (fullMatrix (scaleRows 100000 z_k06_n04_006)).det = (-227077270000000:ℤ) / (100000^4:ℤ))
    {D_k06_n04_007 : Set (cube 3)}
    (hmeas_k06_n04_007 : MeasurableSet D_k06_n04_007)
    (hasc_k06_n04_007 : D_k06_n04_007 ⊆ ascending 3)
    (hgeom_k06_n04_007 : ∀ x ∈ D_k06_n04_007, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 6) (finish x) 3 ∧ readsCut 6 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k06_n04_007 : (fullMatrix (scaleRows 200000 z_k06_n04_007)).det = (25179627060000000:ℤ) / (200000^4:ℤ))
    {D_k06_n04_008 : Set (cube 3)}
    (hmeas_k06_n04_008 : MeasurableSet D_k06_n04_008)
    (hasc_k06_n04_008 : D_k06_n04_008 ⊆ ascending 3)
    (hgeom_k06_n04_008 : ∀ x ∈ D_k06_n04_008, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 6) (finish x) 3 ∧ readsCut 6 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k06_n04_008 : (fullMatrix (scaleRows 100000 z_k06_n04_008)).det = (191163812000000:ℤ) / (100000^4:ℤ))
    {D_k06_n04_009 : Set (cube 3)}
    (hmeas_k06_n04_009 : MeasurableSet D_k06_n04_009)
    (hasc_k06_n04_009 : D_k06_n04_009 ⊆ ascending 3)
    (hgeom_k06_n04_009 : ∀ x ∈ D_k06_n04_009, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 6) (finish x) 3 ∧ readsCut 6 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k06_n04_009 : (fullMatrix (scaleRows 200000 z_k06_n04_009)).det = (17844867561600000:ℤ) / (200000^4:ℤ))
    {D_k06_n04_010 : Set (cube 3)}
    (hmeas_k06_n04_010 : MeasurableSet D_k06_n04_010)
    (hasc_k06_n04_010 : D_k06_n04_010 ⊆ ascending 3)
    (hgeom_k06_n04_010 : ∀ x ∈ D_k06_n04_010, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 6) (finish x) 3 ∧ readsCut 6 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k06_n04_010 : (fullMatrix (scaleRows 200000 z_k06_n04_010)).det = (-21197337336000000:ℤ) / (200000^4:ℤ))
    {D_k06_n04_011 : Set (cube 3)}
    (hmeas_k06_n04_011 : MeasurableSet D_k06_n04_011)
    (hasc_k06_n04_011 : D_k06_n04_011 ⊆ ascending 3)
    (hgeom_k06_n04_011 : ∀ x ∈ D_k06_n04_011, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 6) (finish x) 3 ∧ readsCut 6 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k06_n04_011 : (fullMatrix (scaleRows 120000 z_k06_n04_011)).det = (-3035211994080000:ℤ) / (120000^4:ℤ)) :
    (sheet 6 (shell (scaleRows 100000 z_k06_n04_000) ∩ D_k06_n04_000)+sheet 6 (shell (scaleRows 40000 z_k06_n04_001) ∩ D_k06_n04_001)+sheet 6 (shell (scaleRows 40000 z_k06_n04_002) ∩ D_k06_n04_002)+sheet 6 (shell (scaleRows 40000 z_k06_n04_003) ∩ D_k06_n04_003)+sheet 6 (shell (scaleRows 40000 z_k06_n04_004) ∩ D_k06_n04_004)+sheet 6 (shell (scaleRows 100000 z_k06_n04_005) ∩ D_k06_n04_005)+sheet 6 (shell (scaleRows 100000 z_k06_n04_006) ∩ D_k06_n04_006)+sheet 6 (shell (scaleRows 200000 z_k06_n04_007) ∩ D_k06_n04_007)+sheet 6 (shell (scaleRows 100000 z_k06_n04_008) ∩ D_k06_n04_008)+sheet 6 (shell (scaleRows 200000 z_k06_n04_009) ∩ D_k06_n04_009)+sheet 6 (shell (scaleRows 200000 z_k06_n04_010) ∩ D_k06_n04_010)+sheet 6 (shell (scaleRows 120000 z_k06_n04_011) ∩ D_k06_n04_011)) ≤ (rate 6 2:ℝ) / 10^14 := by
  calc
    _ ≤ ((84361120480:ℝ) / 10^14+(44491411:ℝ) / 10^14+(1019605497:ℝ) / 10^14+(1071184546:ℝ) / 10^14+(1007196332:ℝ) / 10^14+(5474320894:ℝ) / 10^14+(5153481098:ℝ) / 10^14+(35150810304:ℝ) / 10^14+(4786945634:ℝ) / 10^14+(28830056615:ℝ) / 10^14+(32606641030:ℝ) / 10^14+(32328920441:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k06_n04_000 hf hmeas_k06_n04_000 hasc_k06_n04_000 hgeom_k06_n04_000 hdet_k06_n04_000) (sheet_k06_n04_001 hf hmeas_k06_n04_001 hasc_k06_n04_001 hgeom_k06_n04_001 hdet_k06_n04_001)) (sheet_k06_n04_002 hf hmeas_k06_n04_002 hasc_k06_n04_002 hgeom_k06_n04_002 hdet_k06_n04_002)) (sheet_k06_n04_003 hf hmeas_k06_n04_003 hasc_k06_n04_003 hgeom_k06_n04_003 hdet_k06_n04_003)) (sheet_k06_n04_004 hf hmeas_k06_n04_004 hasc_k06_n04_004 hgeom_k06_n04_004 hdet_k06_n04_004)) (sheet_k06_n04_005 hf hmeas_k06_n04_005 hasc_k06_n04_005 hgeom_k06_n04_005 hdet_k06_n04_005)) (sheet_k06_n04_006 hf hmeas_k06_n04_006 hasc_k06_n04_006 hgeom_k06_n04_006 hdet_k06_n04_006)) (sheet_k06_n04_007 hf hmeas_k06_n04_007 hasc_k06_n04_007 hgeom_k06_n04_007 hdet_k06_n04_007)) (sheet_k06_n04_008 hf hmeas_k06_n04_008 hasc_k06_n04_008 hgeom_k06_n04_008 hdet_k06_n04_008)) (sheet_k06_n04_009 hf hmeas_k06_n04_009 hasc_k06_n04_009 hgeom_k06_n04_009 hdet_k06_n04_009)) (sheet_k06_n04_010 hf hmeas_k06_n04_010 hasc_k06_n04_010 hgeom_k06_n04_010 hdet_k06_n04_010)) (sheet_k06_n04_011 hf hmeas_k06_n04_011 hasc_k06_n04_011 hgeom_k06_n04_011 hdet_k06_n04_011)
    _ = _ := by rw [←units_k06_n04]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k06_n04

end
end PrimeGap37.ExtM

import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k10_n04_000 : intRows 4 := ![![42665,42665,42665,72005],![42546,42665,42665,72124],![42546,42546,42784,72124],![42546,42546,42546,72362]]

def a_k10_n04_000 : digs 4 := ![5061921150000000,5060982240000000,5060982240000000,5059104420000000]

def plan_k10_n04_000 : MidPlan 4 4 := (.node 0 3 (.node 2 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 0 2 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k10_n04_000 : ∀ i, ∑ j, z_k10_n04_000 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n04_000 : normalized (scaleRows 200000 z_k10_n04_000) :=
  normalized_of_rows (by decide) rows_k10_n04_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_000 : a_k10_n04_000 = fun i => ExtD.bitHeight 10 383 0 3 200000 (z_k10_n04_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_000 : wideNumer (10^18) plan_k10_n04_000 200000 z_k10_n04_000 a_k10_n04_000 = some 3606888078108307753398494690911208285596329600000000000000 := by
  decide +kernel

theorem chopped_k10_n04_000 : Chopped (scaleRows 200000 z_k10_n04_000) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 383 0 3 200000 (z_k10_n04_000 i))) ((3606888078108307753398494690911208285596329600000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k10_n04_000]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_000

theorem price_k10_n04_000 (hdet : (fullMatrix (scaleRows 200000 z_k10_n04_000)).det = (674063600000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k10_n04_000) * (normVol 3 * ((3606888078108307753398494690911208285596329600000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (35781507:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_000 hdet (by decide +kernel)

theorem sheet_k10_n04_000 (hf : FiniteKK 10 3) {D_k10_n04_000 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_000)
    (hasc : D_k10_n04_000 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_000, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 0 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n04_000)).det = (674063600000:ℤ) / (200000^4:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n04_000) ∩ D_k10_n04_000) ≤ (35781507:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_000 200000 z_k10_n04_000 (fun i => ExtD.bitHeight 10 383 0 3 200000 (z_k10_n04_000 i)) = some 3606888078108307753398494690911208285596329600000000000000 := by
    rw [←height_k10_n04_000]
    exact evaluate_k10_n04_000
  have htracks : tracks 10 D_k10_n04_000 (scaleRows 200000 z_k10_n04_000) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 383 0 3 200000 (z_k10_n04_000 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 0) (r := 3)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k10_n04_000) (D := D_k10_n04_000)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_000 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 3606888078108307753398494690911208285596329600000000000000) (A := fun i => ExtD.bitHeight 10 383 0 3 200000 (z_k10_n04_000 i)) (Z := z_k10_n04_000) (D := D_k10_n04_000) (t := plan_k10_n04_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_000 htracks
  exact hp.trans (price_k10_n04_000 hdet)

#print axioms rows_k10_n04_000

#print axioms normalized_k10_n04_000

#print axioms height_k10_n04_000

#print axioms evaluate_k10_n04_000

#print axioms chopped_k10_n04_000

#print axioms price_k10_n04_000

#print axioms sheet_k10_n04_000

def z_k10_n04_001 : intRows 4 := ![![42546,42665,42665,72124],![42546,42546,42784,72124],![42546,42546,42546,72362],![41600,42546,42546,73308]]

def a_k10_n04_001 : digs 4 := ![746982240000000,746982240000000,745104420000000,737640480000000]

def plan_k10_n04_001 : MidPlan 4 4 := (.node 1 3 (.node 0 3 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf))))

theorem rows_k10_n04_001 : ∀ i, ∑ j, z_k10_n04_001 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n04_001 : normalized (scaleRows 200000 z_k10_n04_001) :=
  normalized_of_rows (by decide) rows_k10_n04_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_001 : a_k10_n04_001 = fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_001 : wideNumer (10^18) plan_k10_n04_001 200000 z_k10_n04_001 a_k10_n04_001 = some 78241602898705563059897796759827286796915200000000000000 := by
  decide +kernel

theorem chopped_k10_n04_001 : Chopped (scaleRows 200000 z_k10_n04_001) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_001 i))) ((78241602898705563059897796759827286796915200000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k10_n04_001]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_001

theorem price_k10_n04_001 (hdet : (fullMatrix (scaleRows 200000 z_k10_n04_001)).det = (5358522400000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k10_n04_001) * (normVol 3 * ((78241602898705563059897796759827286796915200000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (6170323:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_001 hdet (by decide +kernel)

theorem sheet_k10_n04_001 (hf : FiniteKK 10 3) {D_k10_n04_001 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_001)
    (hasc : D_k10_n04_001 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_001, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 1 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n04_001)).det = (5358522400000:ℤ) / (200000^4:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n04_001) ∩ D_k10_n04_001) ≤ (6170323:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_001 200000 z_k10_n04_001 (fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_001 i)) = some 78241602898705563059897796759827286796915200000000000000 := by
    rw [←height_k10_n04_001]
    exact evaluate_k10_n04_001
  have htracks : tracks 10 D_k10_n04_001 (scaleRows 200000 z_k10_n04_001) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_001 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k10_n04_001) (D := D_k10_n04_001)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_001 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 78241602898705563059897796759827286796915200000000000000) (A := fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_001 i)) (Z := z_k10_n04_001) (D := D_k10_n04_001) (t := plan_k10_n04_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_001 htracks
  exact hp.trans (price_k10_n04_001 hdet)

#print axioms rows_k10_n04_001

#print axioms normalized_k10_n04_001

#print axioms height_k10_n04_001

#print axioms evaluate_k10_n04_001

#print axioms chopped_k10_n04_001

#print axioms price_k10_n04_001

#print axioms sheet_k10_n04_001

def z_k10_n04_002 : intRows 4 := ![![42546,42665,42665,72124],![42546,42546,42784,72124],![41600,42546,42784,73070],![41600,42546,42546,73308]]

def a_k10_n04_002 : digs 4 := ![746982240000000,746982240000000,739518300000000,737640480000000]

def plan_k10_n04_002 : MidPlan 4 4 := (.node 1 3 (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k10_n04_002 : ∀ i, ∑ j, z_k10_n04_002 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n04_002 : normalized (scaleRows 200000 z_k10_n04_002) :=
  normalized_of_rows (by decide) rows_k10_n04_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_002 : a_k10_n04_002 = fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_002 : wideNumer (10^18) plan_k10_n04_002 200000 z_k10_n04_002 a_k10_n04_002 = some 78086934583609215265850024966127675025152000000000000000 := by
  decide +kernel

theorem chopped_k10_n04_002 : Chopped (scaleRows 200000 z_k10_n04_002) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_002 i))) ((78086934583609215265850024966127675025152000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k10_n04_002]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_002

theorem price_k10_n04_002 (hdet : (fullMatrix (scaleRows 200000 z_k10_n04_002)).det = (-5358522400000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k10_n04_002) * (normVol 3 * ((78086934583609215265850024966127675025152000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (6158126:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_002 hdet (by decide +kernel)

theorem sheet_k10_n04_002 (hf : FiniteKK 10 3) {D_k10_n04_002 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_002)
    (hasc : D_k10_n04_002 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_002, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 1 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n04_002)).det = (-5358522400000:ℤ) / (200000^4:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n04_002) ∩ D_k10_n04_002) ≤ (6158126:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_002 200000 z_k10_n04_002 (fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_002 i)) = some 78086934583609215265850024966127675025152000000000000000 := by
    rw [←height_k10_n04_002]
    exact evaluate_k10_n04_002
  have htracks : tracks 10 D_k10_n04_002 (scaleRows 200000 z_k10_n04_002) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_002 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k10_n04_002) (D := D_k10_n04_002)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_002 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 78086934583609215265850024966127675025152000000000000000) (A := fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_002 i)) (Z := z_k10_n04_002) (D := D_k10_n04_002) (t := plan_k10_n04_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_002 htracks
  exact hp.trans (price_k10_n04_002 hdet)

#print axioms rows_k10_n04_002

#print axioms normalized_k10_n04_002

#print axioms height_k10_n04_002

#print axioms evaluate_k10_n04_002

#print axioms chopped_k10_n04_002

#print axioms price_k10_n04_002

#print axioms sheet_k10_n04_002

def z_k10_n04_003 : intRows 4 := ![![42546,42665,42665,72124],![41600,42665,42665,73070],![41600,42546,42784,73070],![41600,42546,42546,73308]]

def a_k10_n04_003 : digs 4 := ![746982240000000,739518300000000,739518300000000,737640480000000]

def plan_k10_n04_003 : MidPlan 4 4 := (.node 0 3 (.node 0 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 0 1 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k10_n04_003 : ∀ i, ∑ j, z_k10_n04_003 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n04_003 : normalized (scaleRows 200000 z_k10_n04_003) :=
  normalized_of_rows (by decide) rows_k10_n04_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_003 : a_k10_n04_003 = fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_003 : wideNumer (10^18) plan_k10_n04_003 200000 z_k10_n04_003 a_k10_n04_003 = some 77880154622821137971877380977979261510515200000000000000 := by
  decide +kernel

theorem chopped_k10_n04_003 : Chopped (scaleRows 200000 z_k10_n04_003) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_003 i))) ((77880154622821137971877380977979261510515200000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k10_n04_003]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_003

theorem price_k10_n04_003 (hdet : (fullMatrix (scaleRows 200000 z_k10_n04_003)).det = (5358522400000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k10_n04_003) * (normVol 3 * ((77880154622821137971877380977979261510515200000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (6141818:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_003 hdet (by decide +kernel)

theorem sheet_k10_n04_003 (hf : FiniteKK 10 3) {D_k10_n04_003 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_003)
    (hasc : D_k10_n04_003 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_003, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 1 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n04_003)).det = (5358522400000:ℤ) / (200000^4:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n04_003) ∩ D_k10_n04_003) ≤ (6141818:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_003 200000 z_k10_n04_003 (fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_003 i)) = some 77880154622821137971877380977979261510515200000000000000 := by
    rw [←height_k10_n04_003]
    exact evaluate_k10_n04_003
  have htracks : tracks 10 D_k10_n04_003 (scaleRows 200000 z_k10_n04_003) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_003 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k10_n04_003) (D := D_k10_n04_003)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_003 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 77880154622821137971877380977979261510515200000000000000) (A := fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_003 i)) (Z := z_k10_n04_003) (D := D_k10_n04_003) (t := plan_k10_n04_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_003 htracks
  exact hp.trans (price_k10_n04_003 hdet)

#print axioms rows_k10_n04_003

#print axioms normalized_k10_n04_003

#print axioms height_k10_n04_003

#print axioms evaluate_k10_n04_003

#print axioms chopped_k10_n04_003

#print axioms price_k10_n04_003

#print axioms sheet_k10_n04_003

def z_k10_n04_004 : intRows 4 := ![![29340,42665,42665,85330],![29340,42546,42784,85330],![29578,42546,42546,85330],![41600,42546,42546,73308]]

def a_k10_n04_004 : digs 4 := ![642786900000000,642786900000000,642786900000000,737640480000000]

def plan_k10_n04_004 : MidPlan 4 4 := (.node 1 3 (.node 0 3 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k10_n04_004 : ∀ i, ∑ j, z_k10_n04_004 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n04_004 : normalized (scaleRows 200000 z_k10_n04_004) :=
  normalized_of_rows (by decide) rows_k10_n04_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_004 : a_k10_n04_004 = fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_004 : wideNumer (10^18) plan_k10_n04_004 200000 z_k10_n04_004 a_k10_n04_004 = some 120681752446979317901891061031881672461484000000000000000 := by
  decide +kernel

theorem chopped_k10_n04_004 : Chopped (scaleRows 200000 z_k10_n04_004) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_004 i))) ((120681752446979317901891061031881672461484000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k10_n04_004]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_004

theorem price_k10_n04_004 (hdet : (fullMatrix (scaleRows 200000 z_k10_n04_004)).det = (-68097416800000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k10_n04_004) * (normVol 3 * ((120681752446979317901891061031881672461484000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (120947620:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_004 hdet (by decide +kernel)

theorem sheet_k10_n04_004 (hf : FiniteKK 10 3) {D_k10_n04_004 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_004)
    (hasc : D_k10_n04_004 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_004, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 1 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n04_004)).det = (-68097416800000:ℤ) / (200000^4:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n04_004) ∩ D_k10_n04_004) ≤ (120947620:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_004 200000 z_k10_n04_004 (fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_004 i)) = some 120681752446979317901891061031881672461484000000000000000 := by
    rw [←height_k10_n04_004]
    exact evaluate_k10_n04_004
  have htracks : tracks 10 D_k10_n04_004 (scaleRows 200000 z_k10_n04_004) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_004 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k10_n04_004) (D := D_k10_n04_004)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_004 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 120681752446979317901891061031881672461484000000000000000) (A := fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_004 i)) (Z := z_k10_n04_004) (D := D_k10_n04_004) (t := plan_k10_n04_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_004 htracks
  exact hp.trans (price_k10_n04_004 hdet)

#print axioms rows_k10_n04_004

#print axioms normalized_k10_n04_004

#print axioms height_k10_n04_004

#print axioms evaluate_k10_n04_004

#print axioms chopped_k10_n04_004

#print axioms price_k10_n04_004

#print axioms sheet_k10_n04_004

def z_k10_n04_005 : intRows 4 := ![![29340,42665,42665,85330],![29340,42546,42784,85330],![41600,42546,42784,73070],![41600,42546,42546,73308]]

def a_k10_n04_005 : digs 4 := ![642786900000000,642786900000000,739518300000000,737640480000000]

def plan_k10_n04_005 : MidPlan 4 4 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 1 3 (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k10_n04_005 : ∀ i, ∑ j, z_k10_n04_005 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n04_005 : normalized (scaleRows 200000 z_k10_n04_005) :=
  normalized_of_rows (by decide) rows_k10_n04_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_005 : a_k10_n04_005 = fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_005 : wideNumer (10^18) plan_k10_n04_005 200000 z_k10_n04_005 a_k10_n04_005 = some 103911435500176450850375345022131956348492800000000000000 := by
  decide +kernel

theorem chopped_k10_n04_005 : Chopped (scaleRows 200000 z_k10_n04_005) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_005 i))) ((103911435500176450850375345022131956348492800000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k10_n04_005]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_005

theorem price_k10_n04_005 (hdet : (fullMatrix (scaleRows 200000 z_k10_n04_005)).det = (69445544000000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k10_n04_005) * (normVol 3 * ((103911435500176450850375345022131956348492800000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (106202028:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_005 hdet (by decide +kernel)

theorem sheet_k10_n04_005 (hf : FiniteKK 10 3) {D_k10_n04_005 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_005)
    (hasc : D_k10_n04_005 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_005, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 1 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n04_005)).det = (69445544000000:ℤ) / (200000^4:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n04_005) ∩ D_k10_n04_005) ≤ (106202028:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_005 200000 z_k10_n04_005 (fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_005 i)) = some 103911435500176450850375345022131956348492800000000000000 := by
    rw [←height_k10_n04_005]
    exact evaluate_k10_n04_005
  have htracks : tracks 10 D_k10_n04_005 (scaleRows 200000 z_k10_n04_005) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_005 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k10_n04_005) (D := D_k10_n04_005)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_005 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 103911435500176450850375345022131956348492800000000000000) (A := fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_005 i)) (Z := z_k10_n04_005) (D := D_k10_n04_005) (t := plan_k10_n04_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_005 htracks
  exact hp.trans (price_k10_n04_005 hdet)

#print axioms rows_k10_n04_005

#print axioms normalized_k10_n04_005

#print axioms height_k10_n04_005

#print axioms evaluate_k10_n04_005

#print axioms chopped_k10_n04_005

#print axioms price_k10_n04_005

#print axioms sheet_k10_n04_005

def z_k10_n04_006 : intRows 4 := ![![29340,42665,42665,85330],![41600,42665,42665,73070],![41600,42546,42784,73070],![41600,42546,42546,73308]]

def a_k10_n04_006 : digs 4 := ![642786900000000,739518300000000,739518300000000,737640480000000]

def plan_k10_n04_006 : MidPlan 4 4 := (.node 0 2 (.node 0 1 (.node 0 2 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k10_n04_006 : ∀ i, ∑ j, z_k10_n04_006 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n04_006 : normalized (scaleRows 200000 z_k10_n04_006) :=
  normalized_of_rows (by decide) rows_k10_n04_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_006 : a_k10_n04_006 = fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_006 : wideNumer (10^18) plan_k10_n04_006 200000 z_k10_n04_006 a_k10_n04_006 = some 89364958748788878275313278166859617251270400000000000000 := by
  decide +kernel

theorem chopped_k10_n04_006 : Chopped (scaleRows 200000 z_k10_n04_006) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_006 i))) ((89364958748788878275313278166859617251270400000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k10_n04_006]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_006

theorem price_k10_n04_006 (hdet : (fullMatrix (scaleRows 200000 z_k10_n04_006)).det = (-69445544000000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k10_n04_006) * (normVol 3 * ((89364958748788878275313278166859617251270400000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (91334894:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_006 hdet (by decide +kernel)

theorem sheet_k10_n04_006 (hf : FiniteKK 10 3) {D_k10_n04_006 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_006)
    (hasc : D_k10_n04_006 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_006, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 1 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n04_006)).det = (-69445544000000:ℤ) / (200000^4:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n04_006) ∩ D_k10_n04_006) ≤ (91334894:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_006 200000 z_k10_n04_006 (fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_006 i)) = some 89364958748788878275313278166859617251270400000000000000 := by
    rw [←height_k10_n04_006]
    exact evaluate_k10_n04_006
  have htracks : tracks 10 D_k10_n04_006 (scaleRows 200000 z_k10_n04_006) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_006 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k10_n04_006) (D := D_k10_n04_006)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_006 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 89364958748788878275313278166859617251270400000000000000) (A := fun i => ExtD.bitHeight 10 383 1 3 200000 (z_k10_n04_006 i)) (Z := z_k10_n04_006) (D := D_k10_n04_006) (t := plan_k10_n04_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_006 htracks
  exact hp.trans (price_k10_n04_006 hdet)

#print axioms rows_k10_n04_006

#print axioms normalized_k10_n04_006

#print axioms height_k10_n04_006

#print axioms evaluate_k10_n04_006

#print axioms chopped_k10_n04_006

#print axioms price_k10_n04_006

#print axioms sheet_k10_n04_006

def z_k10_n04_007 : intRows 4 := ![![21273,21273,21392,36062],![21273,21273,21273,36181],![20800,21273,21273,36654],![20800,20800,21273,37127]]

def a_k10_n04_007 : digs 4 := ![337491120000000,336552210000000,332820240000000,329088270000000]

def plan_k10_n04_007 : MidPlan 4 4 := (.node 0 3 (.node 1 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k10_n04_007 : ∀ i, ∑ j, z_k10_n04_007 i j = 100000 := by
  decide +kernel

theorem normalized_k10_n04_007 : normalized (scaleRows 100000 z_k10_n04_007) :=
  normalized_of_rows (by decide) rows_k10_n04_007

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_007 : a_k10_n04_007 = fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_007 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_007 : wideNumer (10^18) plan_k10_n04_007 100000 z_k10_n04_007 a_k10_n04_007 = some 15843175264273298775429618399459605645606400000000000000 := by
  decide +kernel

theorem chopped_k10_n04_007 : Chopped (scaleRows 100000 z_k10_n04_007) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_007 i))) ((15843175264273298775429618399459605645606400000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k10_n04_007]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_007

theorem price_k10_n04_007 (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_007)).det = (2662375100000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k10_n04_007) * (normVol 3 * ((15843175264273298775429618399459605645606400000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (39729814:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_007 hdet (by decide +kernel)

theorem sheet_k10_n04_007 (hf : FiniteKK 10 3) {D_k10_n04_007 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_007)
    (hasc : D_k10_n04_007 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_007, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_007)).det = (2662375100000:ℤ) / (100000^4:ℤ)) :
    sheet 10 (shell (scaleRows 100000 z_k10_n04_007) ∩ D_k10_n04_007) ≤ (39729814:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_007 100000 z_k10_n04_007 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_007 i)) = some 15843175264273298775429618399459605645606400000000000000 := by
    rw [←height_k10_n04_007]
    exact evaluate_k10_n04_007
  have htracks : tracks 10 D_k10_n04_007 (scaleRows 100000 z_k10_n04_007) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_007 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k10_n04_007) (D := D_k10_n04_007)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_007 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 15843175264273298775429618399459605645606400000000000000) (A := fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_007 i)) (Z := z_k10_n04_007) (D := D_k10_n04_007) (t := plan_k10_n04_007)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_007 htracks
  exact hp.trans (price_k10_n04_007 hdet)

#print axioms rows_k10_n04_007

#print axioms normalized_k10_n04_007

#print axioms height_k10_n04_007

#print axioms evaluate_k10_n04_007

#print axioms chopped_k10_n04_007

#print axioms price_k10_n04_007

#print axioms sheet_k10_n04_007

def z_k10_n04_008 : intRows 4 := ![![21273,21273,21392,36062],![20800,20800,21865,36535],![20800,21273,21392,36535],![20800,21273,21273,36654]]

def a_k10_n04_008 : digs 4 := ![337491120000000,333759150000000,333759150000000,332820240000000]

def plan_k10_n04_008 : MidPlan 4 4 := (.node 0 1 (.node 1 3 (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k10_n04_008 : ∀ i, ∑ j, z_k10_n04_008 i j = 100000 := by
  decide +kernel

theorem normalized_k10_n04_008 : normalized (scaleRows 100000 z_k10_n04_008) :=
  normalized_of_rows (by decide) rows_k10_n04_008

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_008 : a_k10_n04_008 = fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_008 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_008 : wideNumer (10^18) plan_k10_n04_008 100000 z_k10_n04_008 a_k10_n04_008 = some 15871252906173704770800607268303783598873600000000000000 := by
  decide +kernel

theorem chopped_k10_n04_008 : Chopped (scaleRows 100000 z_k10_n04_008) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_008 i))) ((15871252906173704770800607268303783598873600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k10_n04_008]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_008

theorem price_k10_n04_008 (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_008)).det = (-2662375100000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k10_n04_008) * (normVol 3 * ((15871252906173704770800607268303783598873600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (39800224:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_008 hdet (by decide +kernel)

theorem sheet_k10_n04_008 (hf : FiniteKK 10 3) {D_k10_n04_008 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_008)
    (hasc : D_k10_n04_008 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_008, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_008)).det = (-2662375100000:ℤ) / (100000^4:ℤ)) :
    sheet 10 (shell (scaleRows 100000 z_k10_n04_008) ∩ D_k10_n04_008) ≤ (39800224:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_008 100000 z_k10_n04_008 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_008 i)) = some 15871252906173704770800607268303783598873600000000000000 := by
    rw [←height_k10_n04_008]
    exact evaluate_k10_n04_008
  have htracks : tracks 10 D_k10_n04_008 (scaleRows 100000 z_k10_n04_008) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_008 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k10_n04_008) (D := D_k10_n04_008)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_008 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 15871252906173704770800607268303783598873600000000000000) (A := fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_008 i)) (Z := z_k10_n04_008) (D := D_k10_n04_008) (t := plan_k10_n04_008)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_008 htracks
  exact hp.trans (price_k10_n04_008 hdet)

#print axioms rows_k10_n04_008

#print axioms normalized_k10_n04_008

#print axioms height_k10_n04_008

#print axioms evaluate_k10_n04_008

#print axioms chopped_k10_n04_008

#print axioms price_k10_n04_008

#print axioms sheet_k10_n04_008

def z_k10_n04_009 : intRows 4 := ![![21273,21273,21392,36062],![20800,20800,21865,36535],![20800,21273,21273,36654],![20800,20800,21273,37127]]

def a_k10_n04_009 : digs 4 := ![337491120000000,333759150000000,332820240000000,329088270000000]

def plan_k10_n04_009 : MidPlan 4 4 := (.node 0 3 (.node 1 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k10_n04_009 : ∀ i, ∑ j, z_k10_n04_009 i j = 100000 := by
  decide +kernel

theorem normalized_k10_n04_009 : normalized (scaleRows 100000 z_k10_n04_009) :=
  normalized_of_rows (by decide) rows_k10_n04_009

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_009 : a_k10_n04_009 = fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_009 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_009 : wideNumer (10^18) plan_k10_n04_009 100000 z_k10_n04_009 a_k10_n04_009 = some 15807351959026976886321388873882497171724800000000000000 := by
  decide +kernel

theorem chopped_k10_n04_009 : Chopped (scaleRows 100000 z_k10_n04_009) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_009 i))) ((15807351959026976886321388873882497171724800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k10_n04_009]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_009

theorem price_k10_n04_009 (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_009)).det = (-13244756800000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k10_n04_009) * (normVol 3 * ((15807351959026976886321388873882497171724800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (197200571:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_009 hdet (by decide +kernel)

theorem sheet_k10_n04_009 (hf : FiniteKK 10 3) {D_k10_n04_009 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_009)
    (hasc : D_k10_n04_009 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_009, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_009)).det = (-13244756800000:ℤ) / (100000^4:ℤ)) :
    sheet 10 (shell (scaleRows 100000 z_k10_n04_009) ∩ D_k10_n04_009) ≤ (197200571:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_009 100000 z_k10_n04_009 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_009 i)) = some 15807351959026976886321388873882497171724800000000000000 := by
    rw [←height_k10_n04_009]
    exact evaluate_k10_n04_009
  have htracks : tracks 10 D_k10_n04_009 (scaleRows 100000 z_k10_n04_009) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_009 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k10_n04_009) (D := D_k10_n04_009)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_009 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 15807351959026976886321388873882497171724800000000000000) (A := fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_009 i)) (Z := z_k10_n04_009) (D := D_k10_n04_009) (t := plan_k10_n04_009)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_009 htracks
  exact hp.trans (price_k10_n04_009 hdet)

#print axioms rows_k10_n04_009

#print axioms normalized_k10_n04_009

#print axioms height_k10_n04_009

#print axioms evaluate_k10_n04_009

#print axioms chopped_k10_n04_009

#print axioms price_k10_n04_009

#print axioms sheet_k10_n04_009

def z_k10_n04_010 : intRows 4 := ![![14670,21273,21392,42665],![20800,20800,21865,36535],![20800,21273,21392,36535],![20800,21273,21273,36654]]

def a_k10_n04_010 : digs 4 := ![285393450000000,333759150000000,333759150000000,332820240000000]

def plan_k10_n04_010 : MidPlan 4 4 := (.node 0 1 (.node 0 1 (.node 0 2 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k10_n04_010 : ∀ i, ∑ j, z_k10_n04_010 i j = 100000 := by
  decide +kernel

theorem normalized_k10_n04_010 : normalized (scaleRows 100000 z_k10_n04_010) :=
  normalized_of_rows (by decide) rows_k10_n04_010

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_010 : a_k10_n04_010 = fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_010 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_010 : wideNumer (10^18) plan_k10_n04_010 100000 z_k10_n04_010 a_k10_n04_010 = some 18054123095903148623651080990857595927329600000000000000 := by
  decide +kernel

theorem chopped_k10_n04_010 : Chopped (scaleRows 100000 z_k10_n04_010) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_010 i))) ((18054123095903148623651080990857595927329600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k10_n04_010]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_010

theorem price_k10_n04_010 (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_010)).det = (34503931000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k10_n04_010) * (normVol 3 * ((18054123095903148623651080990857595927329600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (586745856:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_010 hdet (by decide +kernel)

theorem sheet_k10_n04_010 (hf : FiniteKK 10 3) {D_k10_n04_010 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_010)
    (hasc : D_k10_n04_010 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_010, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_010)).det = (34503931000000:ℤ) / (100000^4:ℤ)) :
    sheet 10 (shell (scaleRows 100000 z_k10_n04_010) ∩ D_k10_n04_010) ≤ (586745856:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_010 100000 z_k10_n04_010 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_010 i)) = some 18054123095903148623651080990857595927329600000000000000 := by
    rw [←height_k10_n04_010]
    exact evaluate_k10_n04_010
  have htracks : tracks 10 D_k10_n04_010 (scaleRows 100000 z_k10_n04_010) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_010 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k10_n04_010) (D := D_k10_n04_010)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_010 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 18054123095903148623651080990857595927329600000000000000) (A := fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_010 i)) (Z := z_k10_n04_010) (D := D_k10_n04_010) (t := plan_k10_n04_010)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_010 htracks
  exact hp.trans (price_k10_n04_010 hdet)

#print axioms rows_k10_n04_010

#print axioms normalized_k10_n04_010

#print axioms height_k10_n04_010

#print axioms evaluate_k10_n04_010

#print axioms chopped_k10_n04_010

#print axioms price_k10_n04_010

#print axioms sheet_k10_n04_010

def z_k10_n04_011 : intRows 4 := ![![14670,21273,21392,42665],![20800,20800,21865,36535],![20800,21273,21273,36654],![20800,20800,21273,37127]]

def a_k10_n04_011 : digs 4 := ![285393450000000,333759150000000,332820240000000,329088270000000]

def plan_k10_n04_011 : MidPlan 4 4 := (.node 0 1 (.node 0 1 (.node 0 1 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 0 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k10_n04_011 : ∀ i, ∑ j, z_k10_n04_011 i j = 100000 := by
  decide +kernel

theorem normalized_k10_n04_011 : normalized (scaleRows 100000 z_k10_n04_011) :=
  normalized_of_rows (by decide) rows_k10_n04_011

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_011 : a_k10_n04_011 = fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_011 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_011 : wideNumer (10^18) plan_k10_n04_011 100000 z_k10_n04_011 a_k10_n04_011 = some 17977617250104762513919969907709926384762400000000000000 := by
  decide +kernel

theorem chopped_k10_n04_011 : Chopped (scaleRows 100000 z_k10_n04_011) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_011 i))) ((17977617250104762513919969907709926384762400000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k10_n04_011]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_011

theorem price_k10_n04_011 (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_011)).det = (171649808000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k10_n04_011) * (normVol 3 * ((17977617250104762513919969907709926384762400000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (2906568127:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_011 hdet (by decide +kernel)

theorem sheet_k10_n04_011 (hf : FiniteKK 10 3) {D_k10_n04_011 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_011)
    (hasc : D_k10_n04_011 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_011, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_011)).det = (171649808000000:ℤ) / (100000^4:ℤ)) :
    sheet 10 (shell (scaleRows 100000 z_k10_n04_011) ∩ D_k10_n04_011) ≤ (2906568127:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_011 100000 z_k10_n04_011 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_011 i)) = some 17977617250104762513919969907709926384762400000000000000 := by
    rw [←height_k10_n04_011]
    exact evaluate_k10_n04_011
  have htracks : tracks 10 D_k10_n04_011 (scaleRows 100000 z_k10_n04_011) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_011 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k10_n04_011) (D := D_k10_n04_011)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_011 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 17977617250104762513919969907709926384762400000000000000) (A := fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_011 i)) (Z := z_k10_n04_011) (D := D_k10_n04_011) (t := plan_k10_n04_011)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_011 htracks
  exact hp.trans (price_k10_n04_011 hdet)

#print axioms rows_k10_n04_011

#print axioms normalized_k10_n04_011

#print axioms height_k10_n04_011

#print axioms evaluate_k10_n04_011

#print axioms chopped_k10_n04_011

#print axioms price_k10_n04_011

#print axioms sheet_k10_n04_011

def z_k10_n04_012 : intRows 4 := ![![14670,21273,21392,42665],![14789,21273,21273,42665],![20800,21273,21273,36654],![20800,20800,21273,37127]]

def a_k10_n04_012 : digs 4 := ![285393450000000,285393450000000,332820240000000,329088270000000]

def plan_k10_n04_012 : MidPlan 4 4 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 1 3 .leaf .leaf) (.node 1 2 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k10_n04_012 : ∀ i, ∑ j, z_k10_n04_012 i j = 100000 := by
  decide +kernel

theorem normalized_k10_n04_012 : normalized (scaleRows 100000 z_k10_n04_012) :=
  normalized_of_rows (by decide) rows_k10_n04_012

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_012 : a_k10_n04_012 = fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_012 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_012 : wideNumer (10^18) plan_k10_n04_012 100000 z_k10_n04_012 a_k10_n04_012 = some 20632389942169684746238929108755732725305600000000000000 := by
  decide +kernel

theorem chopped_k10_n04_012 : Chopped (scaleRows 100000 z_k10_n04_012) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_012 i))) ((20632389942169684746238929108755732725305600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k10_n04_012]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_012

theorem price_k10_n04_012 (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_012)).det = (-33834115700000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k10_n04_012) * (normVol 3 * ((20632389942169684746238929108755732725305600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (657520689:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_012 hdet (by decide +kernel)

theorem sheet_k10_n04_012 (hf : FiniteKK 10 3) {D_k10_n04_012 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_012)
    (hasc : D_k10_n04_012 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_012, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_012)).det = (-33834115700000:ℤ) / (100000^4:ℤ)) :
    sheet 10 (shell (scaleRows 100000 z_k10_n04_012) ∩ D_k10_n04_012) ≤ (657520689:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_012 100000 z_k10_n04_012 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_012 i)) = some 20632389942169684746238929108755732725305600000000000000 := by
    rw [←height_k10_n04_012]
    exact evaluate_k10_n04_012
  have htracks : tracks 10 D_k10_n04_012 (scaleRows 100000 z_k10_n04_012) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_012 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k10_n04_012) (D := D_k10_n04_012)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_012 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 20632389942169684746238929108755732725305600000000000000) (A := fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_012 i)) (Z := z_k10_n04_012) (D := D_k10_n04_012) (t := plan_k10_n04_012)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_012 htracks
  exact hp.trans (price_k10_n04_012 hdet)

#print axioms rows_k10_n04_012

#print axioms normalized_k10_n04_012

#print axioms height_k10_n04_012

#print axioms evaluate_k10_n04_012

#print axioms chopped_k10_n04_012

#print axioms price_k10_n04_012

#print axioms sheet_k10_n04_012

def z_k10_n04_013 : intRows 4 := ![![14670,21273,21392,42665],![14789,21273,21273,42665],![20800,20800,21273,37127],![15262,20800,21273,42665]]

def a_k10_n04_013 : digs 4 := ![285393450000000,285393450000000,329088270000000,285393450000000]

def plan_k10_n04_013 : MidPlan 4 4 := (.node 0 2 (.node 1 2 (.node 2 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k10_n04_013 : ∀ i, ∑ j, z_k10_n04_013 i j = 100000 := by
  decide +kernel

theorem normalized_k10_n04_013 : normalized (scaleRows 100000 z_k10_n04_013) :=
  normalized_of_rows (by decide) rows_k10_n04_013

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_013 : a_k10_n04_013 = fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_013 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_013 : wideNumer (10^18) plan_k10_n04_013 100000 z_k10_n04_013 a_k10_n04_013 = some 23349958810287777072847443805963055987443200000000000000 := by
  decide +kernel

theorem chopped_k10_n04_013 : Chopped (scaleRows 100000 z_k10_n04_013) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_013 i))) ((23349958810287777072847443805963055987443200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k10_n04_013]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_013

theorem price_k10_n04_013 (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_013)).det = (-31171740600000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k10_n04_013) * (normVol 3 * ((23349958810287777072847443805963055987443200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (685570667:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_013 hdet (by decide +kernel)

theorem sheet_k10_n04_013 (hf : FiniteKK 10 3) {D_k10_n04_013 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_013)
    (hasc : D_k10_n04_013 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_013, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_013)).det = (-31171740600000:ℤ) / (100000^4:ℤ)) :
    sheet 10 (shell (scaleRows 100000 z_k10_n04_013) ∩ D_k10_n04_013) ≤ (685570667:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_013 100000 z_k10_n04_013 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_013 i)) = some 23349958810287777072847443805963055987443200000000000000 := by
    rw [←height_k10_n04_013]
    exact evaluate_k10_n04_013
  have htracks : tracks 10 D_k10_n04_013 (scaleRows 100000 z_k10_n04_013) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_013 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k10_n04_013) (D := D_k10_n04_013)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_013 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 23349958810287777072847443805963055987443200000000000000) (A := fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_013 i)) (Z := z_k10_n04_013) (D := D_k10_n04_013) (t := plan_k10_n04_013)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_013 htracks
  exact hp.trans (price_k10_n04_013 hdet)

#print axioms rows_k10_n04_013

#print axioms normalized_k10_n04_013

#print axioms height_k10_n04_013

#print axioms evaluate_k10_n04_013

#print axioms chopped_k10_n04_013

#print axioms price_k10_n04_013

#print axioms sheet_k10_n04_013

def z_k10_n04_014 : intRows 4 := ![![14670,21273,21392,42665],![20800,20800,21865,36535],![20800,20800,21273,37127],![15262,20800,21273,42665]]

def a_k10_n04_014 : digs 4 := ![285393450000000,333759150000000,329088270000000,285393450000000]

def plan_k10_n04_014 : MidPlan 4 4 := (.node 0 1 (.node 1 3 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k10_n04_014 : ∀ i, ∑ j, z_k10_n04_014 i j = 100000 := by
  decide +kernel

theorem normalized_k10_n04_014 : normalized (scaleRows 100000 z_k10_n04_014) :=
  normalized_of_rows (by decide) rows_k10_n04_014

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_014 : a_k10_n04_014 = fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_014 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_014 : wideNumer (10^18) plan_k10_n04_014 100000 z_k10_n04_014 a_k10_n04_014 = some 20280281361076833712981253418168207449856000000000000000 := by
  decide +kernel

theorem chopped_k10_n04_014 : Chopped (scaleRows 100000 z_k10_n04_014) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_014 i))) ((20280281361076833712981253418168207449856000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k10_n04_014]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_014

theorem price_k10_n04_014 (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_014)).det = (155072860800000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k10_n04_014) * (normVol 3 * ((20280281361076833712981253418168207449856000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (2962203084:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_014 hdet (by decide +kernel)

theorem sheet_k10_n04_014 (hf : FiniteKK 10 3) {D_k10_n04_014 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_014)
    (hasc : D_k10_n04_014 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_014, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_014)).det = (155072860800000:ℤ) / (100000^4:ℤ)) :
    sheet 10 (shell (scaleRows 100000 z_k10_n04_014) ∩ D_k10_n04_014) ≤ (2962203084:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_014 100000 z_k10_n04_014 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_014 i)) = some 20280281361076833712981253418168207449856000000000000000 := by
    rw [←height_k10_n04_014]
    exact evaluate_k10_n04_014
  have htracks : tracks 10 D_k10_n04_014 (scaleRows 100000 z_k10_n04_014) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_014 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k10_n04_014) (D := D_k10_n04_014)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_014 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 20280281361076833712981253418168207449856000000000000000) (A := fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_014 i)) (Z := z_k10_n04_014) (D := D_k10_n04_014) (t := plan_k10_n04_014)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_014 htracks
  exact hp.trans (price_k10_n04_014 hdet)

#print axioms rows_k10_n04_014

#print axioms normalized_k10_n04_014

#print axioms height_k10_n04_014

#print axioms evaluate_k10_n04_014

#print axioms chopped_k10_n04_014

#print axioms price_k10_n04_014

#print axioms sheet_k10_n04_014

def z_k10_n04_015 : intRows 4 := ![![14670,21273,21392,42665],![20800,20800,21865,36535],![14670,20800,21865,42665],![15262,20800,21273,42665]]

def a_k10_n04_015 : digs 4 := ![285393450000000,333759150000000,285393450000000,285393450000000]

def plan_k10_n04_015 : MidPlan 4 4 := (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 2 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k10_n04_015 : ∀ i, ∑ j, z_k10_n04_015 i j = 100000 := by
  decide +kernel

theorem normalized_k10_n04_015 : normalized (scaleRows 100000 z_k10_n04_015) :=
  normalized_of_rows (by decide) rows_k10_n04_015

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_015 : a_k10_n04_015 = fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_015 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_015 : wideNumer (10^18) plan_k10_n04_015 100000 z_k10_n04_015 a_k10_n04_015 = some 23558683456628081811136119381411639504420000000000000000 := by
  decide +kernel

theorem chopped_k10_n04_015 : Chopped (scaleRows 100000 z_k10_n04_015) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_015 i))) ((23558683456628081811136119381411639504420000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k10_n04_015]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_015

theorem price_k10_n04_015 (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_015)).det = (-171649808000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k10_n04_015) * (normVol 3 * ((23558683456628081811136119381411639504420000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (3808898448:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_015 hdet (by decide +kernel)

theorem sheet_k10_n04_015 (hf : FiniteKK 10 3) {D_k10_n04_015 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_015)
    (hasc : D_k10_n04_015 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_015, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_015)).det = (-171649808000000:ℤ) / (100000^4:ℤ)) :
    sheet 10 (shell (scaleRows 100000 z_k10_n04_015) ∩ D_k10_n04_015) ≤ (3808898448:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_015 100000 z_k10_n04_015 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_015 i)) = some 23558683456628081811136119381411639504420000000000000000 := by
    rw [←height_k10_n04_015]
    exact evaluate_k10_n04_015
  have htracks : tracks 10 D_k10_n04_015 (scaleRows 100000 z_k10_n04_015) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_015 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k10_n04_015) (D := D_k10_n04_015)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_015 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 23558683456628081811136119381411639504420000000000000000) (A := fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_015 i)) (Z := z_k10_n04_015) (D := D_k10_n04_015) (t := plan_k10_n04_015)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_015 htracks
  exact hp.trans (price_k10_n04_015 hdet)

#print axioms rows_k10_n04_015

#print axioms normalized_k10_n04_015

#print axioms height_k10_n04_015

#print axioms evaluate_k10_n04_015

#print axioms chopped_k10_n04_015

#print axioms price_k10_n04_015

#print axioms sheet_k10_n04_015

def z_k10_n04_016 : intRows 4 := ![![5868,5868,11198,17066],![6033,6033,10868,17066],![6198,6198,10868,16736],![5868,6198,10868,17066]]

def a_k10_n04_016 : digs 4 := ![-298537920000000,-301042620000000,-298438920000000,-301042620000000]

def plan_k10_n04_016 : MidPlan 4 4 := (.node 0 2 (.node 2 3 (.node 0 3 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 3 (.node 2 3 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k10_n04_016 : ∀ i, ∑ j, z_k10_n04_016 i j = 40000 := by
  decide +kernel

theorem normalized_k10_n04_016 : normalized (scaleRows 40000 z_k10_n04_016) :=
  normalized_of_rows (by decide) rows_k10_n04_016

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_016 : a_k10_n04_016 = fun i => ExtD.bitHeight 10 383 2 2 40000 (z_k10_n04_016 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_016 : wideNumer (10^18) plan_k10_n04_016 40000 z_k10_n04_016 a_k10_n04_016 = some 81450598942703768362467163171716601340928000000000000000 := by
  decide +kernel

theorem chopped_k10_n04_016 : Chopped (scaleRows 40000 z_k10_n04_016) (scaleVec 240000000000000 (fun i => ExtD.bitHeight 10 383 2 2 40000 (z_k10_n04_016 i))) ((81450598942703768362467163171716601340928000000000000000:ℝ) / treeDenom 4 4 (10^18) 240000000000000) := by
  rw [←height_k10_n04_016]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_016

theorem price_k10_n04_016 (hdet : (fullMatrix (scaleRows 40000 z_k10_n04_016)).det = (718740000000:ℤ) / (40000^4:ℤ)) :
    jac (scaleRows 40000 z_k10_n04_016) * (normVol 3 * ((81450598942703768362467163171716601340928000000000000000:ℝ) / treeDenom 4 4 (10^18) 240000000000000)) ≤
      (13462050159:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_016 hdet (by decide +kernel)

theorem sheet_k10_n04_016 (hf : FiniteKK 10 3) {D_k10_n04_016 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_016)
    (hasc : D_k10_n04_016 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_016, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 2))
    (hdet : (fullMatrix (scaleRows 40000 z_k10_n04_016)).det = (718740000000:ℤ) / (40000^4:ℤ)) :
    sheet 10 (shell (scaleRows 40000 z_k10_n04_016) ∩ D_k10_n04_016) ≤ (13462050159:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_016 40000 z_k10_n04_016 (fun i => ExtD.bitHeight 10 383 2 2 40000 (z_k10_n04_016 i)) = some 81450598942703768362467163171716601340928000000000000000 := by
    rw [←height_k10_n04_016]
    exact evaluate_k10_n04_016
  have htracks : tracks 10 D_k10_n04_016 (scaleRows 40000 z_k10_n04_016) (scaleVec 240000000000000 (fun i => ExtD.bitHeight 10 383 2 2 40000 (z_k10_n04_016 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 2) (r := 2)
      (P := ExtD.parents4_0) (d := 40000) (Z := z_k10_n04_016) (D := D_k10_n04_016)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_016 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 40000) (e := 240000000000000)
    (c := 81450598942703768362467163171716601340928000000000000000) (A := fun i => ExtD.bitHeight 10 383 2 2 40000 (z_k10_n04_016 i)) (Z := z_k10_n04_016) (D := D_k10_n04_016) (t := plan_k10_n04_016)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_016 htracks
  exact hp.trans (price_k10_n04_016 hdet)

#print axioms rows_k10_n04_016

#print axioms normalized_k10_n04_016

#print axioms height_k10_n04_016

#print axioms evaluate_k10_n04_016

#print axioms chopped_k10_n04_016

#print axioms price_k10_n04_016

#print axioms sheet_k10_n04_016

def z_k10_n04_017 : intRows 4 := ![![18031,18031,21273,42665],![20800,20800,21865,36535],![20800,20800,21273,37127],![15262,20800,21273,42665]]

def a_k10_n04_017 : digs 4 := ![285393450000000,333759150000000,329088270000000,285393450000000]

def plan_k10_n04_017 : MidPlan 4 4 := (.node 1 3 (.node 2 3 (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 1 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k10_n04_017 : ∀ i, ∑ j, z_k10_n04_017 i j = 100000 := by
  decide +kernel

theorem normalized_k10_n04_017 : normalized (scaleRows 100000 z_k10_n04_017) :=
  normalized_of_rows (by decide) rows_k10_n04_017

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_017 : a_k10_n04_017 = fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_017 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_017 : wideNumer (10^18) plan_k10_n04_017 100000 z_k10_n04_017 a_k10_n04_017 = some 19799579818904691201499899473434142941324800000000000000 := by
  decide +kernel

theorem chopped_k10_n04_017 : Chopped (scaleRows 100000 z_k10_n04_017) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_017 i))) ((19799579818904691201499899473434142941324800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k10_n04_017]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_017

theorem price_k10_n04_017 (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_017)).det = (-907815542400000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k10_n04_017) * (normVol 3 * ((19799579818904691201499899473434142941324800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (16930065667:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_017 hdet (by decide +kernel)

theorem sheet_k10_n04_017 (hf : FiniteKK 10 3) {D_k10_n04_017 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_017)
    (hasc : D_k10_n04_017 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_017, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_017)).det = (-907815542400000:ℤ) / (100000^4:ℤ)) :
    sheet 10 (shell (scaleRows 100000 z_k10_n04_017) ∩ D_k10_n04_017) ≤ (16930065667:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_017 100000 z_k10_n04_017 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_017 i)) = some 19799579818904691201499899473434142941324800000000000000 := by
    rw [←height_k10_n04_017]
    exact evaluate_k10_n04_017
  have htracks : tracks 10 D_k10_n04_017 (scaleRows 100000 z_k10_n04_017) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_017 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k10_n04_017) (D := D_k10_n04_017)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_017 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 19799579818904691201499899473434142941324800000000000000) (A := fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_017 i)) (Z := z_k10_n04_017) (D := D_k10_n04_017) (t := plan_k10_n04_017)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_017 htracks
  exact hp.trans (price_k10_n04_017 hdet)

#print axioms rows_k10_n04_017

#print axioms normalized_k10_n04_017

#print axioms height_k10_n04_017

#print axioms evaluate_k10_n04_017

#print axioms chopped_k10_n04_017

#print axioms price_k10_n04_017

#print axioms sheet_k10_n04_017

def z_k10_n04_018 : intRows 4 := ![![18031,18031,21273,42665],![20800,20800,21865,36535],![14670,20800,21865,42665],![15262,20800,21273,42665]]

def a_k10_n04_018 : digs 4 := ![285393450000000,333759150000000,285393450000000,285393450000000]

def plan_k10_n04_018 : MidPlan 4 4 := (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 1 3 (.node 0 2 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k10_n04_018 : ∀ i, ∑ j, z_k10_n04_018 i j = 100000 := by
  decide +kernel

theorem normalized_k10_n04_018 : normalized (scaleRows 100000 z_k10_n04_018) :=
  normalized_of_rows (by decide) rows_k10_n04_018

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_018 : a_k10_n04_018 = fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_018 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_018 : wideNumer (10^18) plan_k10_n04_018 100000 z_k10_n04_018 a_k10_n04_018 = some 22967155293294153496625478485265910150080000000000000000 := by
  decide +kernel

theorem chopped_k10_n04_018 : Chopped (scaleRows 100000 z_k10_n04_018) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_018 i))) ((22967155293294153496625478485265910150080000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k10_n04_018]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_018

theorem price_k10_n04_018 (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_018)).det = (1004859024000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k10_n04_018) * (normVol 3 * ((22967155293294153496625478485265910150080000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (21737890599:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_018 hdet (by decide +kernel)

theorem sheet_k10_n04_018 (hf : FiniteKK 10 3) {D_k10_n04_018 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_018)
    (hasc : D_k10_n04_018 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_018, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_018)).det = (1004859024000000:ℤ) / (100000^4:ℤ)) :
    sheet 10 (shell (scaleRows 100000 z_k10_n04_018) ∩ D_k10_n04_018) ≤ (21737890599:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_018 100000 z_k10_n04_018 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_018 i)) = some 22967155293294153496625478485265910150080000000000000000 := by
    rw [←height_k10_n04_018]
    exact evaluate_k10_n04_018
  have htracks : tracks 10 D_k10_n04_018 (scaleRows 100000 z_k10_n04_018) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_018 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k10_n04_018) (D := D_k10_n04_018)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_018 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 22967155293294153496625478485265910150080000000000000000) (A := fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_018 i)) (Z := z_k10_n04_018) (D := D_k10_n04_018) (t := plan_k10_n04_018)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_018 htracks
  exact hp.trans (price_k10_n04_018 hdet)

#print axioms rows_k10_n04_018

#print axioms normalized_k10_n04_018

#print axioms height_k10_n04_018

#print axioms evaluate_k10_n04_018

#print axioms chopped_k10_n04_018

#print axioms price_k10_n04_018

#print axioms sheet_k10_n04_018

def z_k10_n04_019 : intRows 4 := ![![18031,18031,21273,42665],![20800,20800,21865,36535],![14670,20800,21865,42665],![14670,15495,27170,42665]]

def a_k10_n04_019 : digs 4 := ![285393450000000,333759150000000,285393450000000,285393450000000]

def plan_k10_n04_019 : MidPlan 4 4 := (.node 1 3 (.node 2 3 (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 2 (.node 0 3 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 1 2 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k10_n04_019 : ∀ i, ∑ j, z_k10_n04_019 i j = 100000 := by
  decide +kernel

theorem normalized_k10_n04_019 : normalized (scaleRows 100000 z_k10_n04_019) :=
  normalized_of_rows (by decide) rows_k10_n04_019

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_019 : a_k10_n04_019 = fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_019 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_019 : wideNumer (10^18) plan_k10_n04_019 100000 z_k10_n04_019 a_k10_n04_019 = some 29401147033443544355887824062579585793600000000000000000 := by
  decide +kernel

theorem chopped_k10_n04_019 : Chopped (scaleRows 100000 z_k10_n04_019) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_019 i))) ((29401147033443544355887824062579585793600000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k10_n04_019]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_019

theorem price_k10_n04_019 (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_019)).det = (-10929854365000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k10_n04_019) * (normVol 3 * ((29401147033443544355887824062579585793600000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (302679985178:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_019 hdet (by decide +kernel)

theorem sheet_k10_n04_019 (hf : FiniteKK 10 3) {D_k10_n04_019 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_019)
    (hasc : D_k10_n04_019 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_019, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_019)).det = (-10929854365000000:ℤ) / (100000^4:ℤ)) :
    sheet 10 (shell (scaleRows 100000 z_k10_n04_019) ∩ D_k10_n04_019) ≤ (302679985178:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_019 100000 z_k10_n04_019 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_019 i)) = some 29401147033443544355887824062579585793600000000000000000 := by
    rw [←height_k10_n04_019]
    exact evaluate_k10_n04_019
  have htracks : tracks 10 D_k10_n04_019 (scaleRows 100000 z_k10_n04_019) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_019 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k10_n04_019) (D := D_k10_n04_019)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_019 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 29401147033443544355887824062579585793600000000000000000) (A := fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_019 i)) (Z := z_k10_n04_019) (D := D_k10_n04_019) (t := plan_k10_n04_019)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_019 htracks
  exact hp.trans (price_k10_n04_019 hdet)

#print axioms rows_k10_n04_019

#print axioms normalized_k10_n04_019

#print axioms height_k10_n04_019

#print axioms evaluate_k10_n04_019

#print axioms chopped_k10_n04_019

#print axioms price_k10_n04_019

#print axioms sheet_k10_n04_019

def z_k10_n04_020 : intRows 4 := ![![18031,18031,21273,42665],![20800,20800,21865,36535],![15495,15495,27170,41840],![14670,15495,27170,42665]]

def a_k10_n04_020 : digs 4 := ![285393450000000,333759150000000,291902700000000,285393450000000]

def plan_k10_n04_020 : MidPlan 4 4 := (.node 1 3 (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k10_n04_020 : ∀ i, ∑ j, z_k10_n04_020 i j = 100000 := by
  decide +kernel

theorem normalized_k10_n04_020 : normalized (scaleRows 100000 z_k10_n04_020) :=
  normalized_of_rows (by decide) rows_k10_n04_020

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_020 : a_k10_n04_020 = fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_020 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_020 : wideNumer (10^18) plan_k10_n04_020 100000 z_k10_n04_020 a_k10_n04_020 = some 35843696490163417761149058350016820866240000000000000000 := by
  decide +kernel

theorem chopped_k10_n04_020 : Chopped (scaleRows 100000 z_k10_n04_020) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_020 i))) ((35843696490163417761149058350016820866240000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k10_n04_020]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_020

theorem price_k10_n04_020 (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_020)).det = (1470983662500000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k10_n04_020) * (normVol 3 * ((35843696490163417761149058350016820866240000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (49662170355:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_020 hdet (by decide +kernel)

theorem sheet_k10_n04_020 (hf : FiniteKK 10 3) {D_k10_n04_020 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_020)
    (hasc : D_k10_n04_020 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_020, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_020)).det = (1470983662500000:ℤ) / (100000^4:ℤ)) :
    sheet 10 (shell (scaleRows 100000 z_k10_n04_020) ∩ D_k10_n04_020) ≤ (49662170355:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_020 100000 z_k10_n04_020 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_020 i)) = some 35843696490163417761149058350016820866240000000000000000 := by
    rw [←height_k10_n04_020]
    exact evaluate_k10_n04_020
  have htracks : tracks 10 D_k10_n04_020 (scaleRows 100000 z_k10_n04_020) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_020 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k10_n04_020) (D := D_k10_n04_020)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_020 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 35843696490163417761149058350016820866240000000000000000) (A := fun i => ExtD.bitHeight 10 383 2 3 100000 (z_k10_n04_020 i)) (Z := z_k10_n04_020) (D := D_k10_n04_020) (t := plan_k10_n04_020)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_020 htracks
  exact hp.trans (price_k10_n04_020 hdet)

#print axioms rows_k10_n04_020

#print axioms normalized_k10_n04_020

#print axioms height_k10_n04_020

#print axioms evaluate_k10_n04_020

#print axioms chopped_k10_n04_020

#print axioms price_k10_n04_020

#print axioms sheet_k10_n04_020

def z_k10_n04_021 : intRows 4 := ![![36062,36062,42546,85330],![30165,30165,54340,85330],![30990,30990,54340,83680],![29340,30990,54340,85330]]

def a_k10_n04_021 : digs 4 := ![570786900000000,570786900000000,583805400000000,570786900000000]

def plan_k10_n04_021 : MidPlan 4 4 := (.node 0 3 (.node 0 1 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 0 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k10_n04_021 : ∀ i, ∑ j, z_k10_n04_021 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n04_021 : normalized (scaleRows 200000 z_k10_n04_021) :=
  normalized_of_rows (by decide) rows_k10_n04_021

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_021 : a_k10_n04_021 = fun i => ExtD.bitHeight 10 383 2 3 200000 (z_k10_n04_021 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_021 : wideNumer (10^18) plan_k10_n04_021 200000 z_k10_n04_021 a_k10_n04_021 = some 214211846519428847259196519012034451691200000000000000000 := by
  decide +kernel

theorem chopped_k10_n04_021 : Chopped (scaleRows 200000 z_k10_n04_021) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 383 2 3 200000 (z_k10_n04_021 i))) ((214211846519428847259196519012034451691200000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k10_n04_021]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_021

theorem price_k10_n04_021 (hdet : (fullMatrix (scaleRows 200000 z_k10_n04_021)).det = (-3210916500000000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k10_n04_021) * (normVol 3 * ((214211846519428847259196519012034451691200000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (10122728238:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_021 hdet (by decide +kernel)

theorem sheet_k10_n04_021 (hf : FiniteKK 10 3) {D_k10_n04_021 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_021)
    (hasc : D_k10_n04_021 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_021, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n04_021)).det = (-3210916500000000:ℤ) / (200000^4:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n04_021) ∩ D_k10_n04_021) ≤ (10122728238:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_021 200000 z_k10_n04_021 (fun i => ExtD.bitHeight 10 383 2 3 200000 (z_k10_n04_021 i)) = some 214211846519428847259196519012034451691200000000000000000 := by
    rw [←height_k10_n04_021]
    exact evaluate_k10_n04_021
  have htracks : tracks 10 D_k10_n04_021 (scaleRows 200000 z_k10_n04_021) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 383 2 3 200000 (z_k10_n04_021 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k10_n04_021) (D := D_k10_n04_021)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_021 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 214211846519428847259196519012034451691200000000000000000) (A := fun i => ExtD.bitHeight 10 383 2 3 200000 (z_k10_n04_021 i)) (Z := z_k10_n04_021) (D := D_k10_n04_021) (t := plan_k10_n04_021)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_021 htracks
  exact hp.trans (price_k10_n04_021 hdet)

#print axioms rows_k10_n04_021

#print axioms normalized_k10_n04_021

#print axioms height_k10_n04_021

#print axioms evaluate_k10_n04_021

#print axioms chopped_k10_n04_021

#print axioms price_k10_n04_021

#print axioms sheet_k10_n04_021

def z_k10_n04_022 : intRows 4 := ![![21273,21273,21273,36181],![20800,20800,20800,37600],![20800,21273,21273,36654],![20800,20800,21273,37127]]

def a_k10_n04_022 : digs 4 := ![300552210000000,289356300000000,296820240000000,293088270000000]

def plan_k10_n04_022 : MidPlan 4 4 := (.node 0 1 (.node 1 2 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 0 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k10_n04_022 : ∀ i, ∑ j, z_k10_n04_022 i j = 100000 := by
  decide +kernel

theorem normalized_k10_n04_022 : normalized (scaleRows 100000 z_k10_n04_022) :=
  normalized_of_rows (by decide) rows_k10_n04_022

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_022 : a_k10_n04_022 = fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_022 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_022 : wideNumer (10^18) plan_k10_n04_022 100000 z_k10_n04_022 a_k10_n04_022 = some 12452594986940603562633527482394472965193600000000000000 := by
  decide +kernel

theorem chopped_k10_n04_022 : Chopped (scaleRows 100000 z_k10_n04_022) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_022 i))) ((12452594986940603562633527482394472965193600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k10_n04_022]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_022

theorem price_k10_n04_022 (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_022)).det = (10582381700000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k10_n04_022) * (normVol 3 * ((12452594986940603562633527482394472965193600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (124121879:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_022 hdet (by decide +kernel)

theorem sheet_k10_n04_022 (hf : FiniteKK 10 3) {D_k10_n04_022 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_022)
    (hasc : D_k10_n04_022 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_022, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_022)).det = (10582381700000:ℤ) / (100000^4:ℤ)) :
    sheet 10 (shell (scaleRows 100000 z_k10_n04_022) ∩ D_k10_n04_022) ≤ (124121879:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_022 100000 z_k10_n04_022 (fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_022 i)) = some 12452594986940603562633527482394472965193600000000000000 := by
    rw [←height_k10_n04_022]
    exact evaluate_k10_n04_022
  have htracks : tracks 10 D_k10_n04_022 (scaleRows 100000 z_k10_n04_022) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_022 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k10_n04_022) (D := D_k10_n04_022)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_022 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 12452594986940603562633527482394472965193600000000000000) (A := fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_022 i)) (Z := z_k10_n04_022) (D := D_k10_n04_022) (t := plan_k10_n04_022)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_022 htracks
  exact hp.trans (price_k10_n04_022 hdet)

#print axioms rows_k10_n04_022

#print axioms normalized_k10_n04_022

#print axioms height_k10_n04_022

#print axioms evaluate_k10_n04_022

#print axioms chopped_k10_n04_022

#print axioms price_k10_n04_022

#print axioms sheet_k10_n04_022

def z_k10_n04_023 : intRows 4 := ![![14789,21273,21273,42665],![20800,20800,20800,37600],![20800,21273,21273,36654],![20800,20800,21273,37127]]

def a_k10_n04_023 : digs 4 := ![249393450000000,289356300000000,296820240000000,293088270000000]

def plan_k10_n04_023 : MidPlan 4 4 := (.node 0 2 (.node 0 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 0 1 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k10_n04_023 : ∀ i, ∑ j, z_k10_n04_023 i j = 100000 := by
  decide +kernel

theorem normalized_k10_n04_023 : normalized (scaleRows 100000 z_k10_n04_023) :=
  normalized_of_rows (by decide) rows_k10_n04_023

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_023 : a_k10_n04_023 = fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_023 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_023 : wideNumer (10^18) plan_k10_n04_023 100000 z_k10_n04_023 a_k10_n04_023 = some 13962890704301606464815601923299202054556800000000000000 := by
  decide +kernel

theorem chopped_k10_n04_023 : Chopped (scaleRows 100000 z_k10_n04_023) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_023 i))) ((13962890704301606464815601923299202054556800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k10_n04_023]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_023

theorem price_k10_n04_023 (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_023)).det = (-134483501900000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k10_n04_023) * (normVol 3 * ((13962890704301606464815601923299202054556800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (1768680562:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_023 hdet (by decide +kernel)

theorem sheet_k10_n04_023 (hf : FiniteKK 10 3) {D_k10_n04_023 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_023)
    (hasc : D_k10_n04_023 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_023, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_023)).det = (-134483501900000:ℤ) / (100000^4:ℤ)) :
    sheet 10 (shell (scaleRows 100000 z_k10_n04_023) ∩ D_k10_n04_023) ≤ (1768680562:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_023 100000 z_k10_n04_023 (fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_023 i)) = some 13962890704301606464815601923299202054556800000000000000 := by
    rw [←height_k10_n04_023]
    exact evaluate_k10_n04_023
  have htracks : tracks 10 D_k10_n04_023 (scaleRows 100000 z_k10_n04_023) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_023 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k10_n04_023) (D := D_k10_n04_023)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_023 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 13962890704301606464815601923299202054556800000000000000) (A := fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_023 i)) (Z := z_k10_n04_023) (D := D_k10_n04_023) (t := plan_k10_n04_023)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_023 htracks
  exact hp.trans (price_k10_n04_023 hdet)

#print axioms rows_k10_n04_023

#print axioms normalized_k10_n04_023

#print axioms height_k10_n04_023

#print axioms evaluate_k10_n04_023

#print axioms chopped_k10_n04_023

#print axioms price_k10_n04_023

#print axioms sheet_k10_n04_023

def z_k10_n04_024 : intRows 4 := ![![14789,21273,21273,42665],![20800,20800,20800,37600],![20800,20800,21273,37127],![15262,20800,21273,42665]]

def a_k10_n04_024 : digs 4 := ![249393450000000,289356300000000,293088270000000,249393450000000]

def plan_k10_n04_024 : MidPlan 4 4 := (.node 0 2 (.node 2 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 1 (.node 1 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k10_n04_024 : ∀ i, ∑ j, z_k10_n04_024 i j = 100000 := by
  decide +kernel

theorem normalized_k10_n04_024 : normalized (scaleRows 100000 z_k10_n04_024) :=
  normalized_of_rows (by decide) rows_k10_n04_024

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_024 : a_k10_n04_024 = fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_024 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_024 : wideNumer (10^18) plan_k10_n04_024 100000 z_k10_n04_024 a_k10_n04_024 = some 15591026486533172186337506594397022643971200000000000000 := by
  decide +kernel

theorem chopped_k10_n04_024 : Chopped (scaleRows 100000 z_k10_n04_024) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_024 i))) ((15591026486533172186337506594397022643971200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k10_n04_024]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_024

theorem price_k10_n04_024 (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_024)).det = (-123901120200000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k10_n04_024) * (normVol 3 * ((15591026486533172186337506594397022643971200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (1819512306:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_024 hdet (by decide +kernel)

theorem sheet_k10_n04_024 (hf : FiniteKK 10 3) {D_k10_n04_024 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_024)
    (hasc : D_k10_n04_024 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_024, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_024)).det = (-123901120200000:ℤ) / (100000^4:ℤ)) :
    sheet 10 (shell (scaleRows 100000 z_k10_n04_024) ∩ D_k10_n04_024) ≤ (1819512306:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_024 100000 z_k10_n04_024 (fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_024 i)) = some 15591026486533172186337506594397022643971200000000000000 := by
    rw [←height_k10_n04_024]
    exact evaluate_k10_n04_024
  have htracks : tracks 10 D_k10_n04_024 (scaleRows 100000 z_k10_n04_024) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_024 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k10_n04_024) (D := D_k10_n04_024)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_024 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 15591026486533172186337506594397022643971200000000000000) (A := fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_024 i)) (Z := z_k10_n04_024) (D := D_k10_n04_024) (t := plan_k10_n04_024)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_024 htracks
  exact hp.trans (price_k10_n04_024 hdet)

#print axioms rows_k10_n04_024

#print axioms normalized_k10_n04_024

#print axioms height_k10_n04_024

#print axioms evaluate_k10_n04_024

#print axioms chopped_k10_n04_024

#print axioms price_k10_n04_024

#print axioms sheet_k10_n04_024

def z_k10_n04_025 : intRows 4 := ![![14789,21273,21273,42665],![20800,20800,20800,37600],![15735,20800,20800,42665],![15262,20800,21273,42665]]

def a_k10_n04_025 : digs 4 := ![249393450000000,289356300000000,249393450000000,249393450000000]

def plan_k10_n04_025 : MidPlan 4 4 := (.node 0 1 (.node 1 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 1 (.node 1 3 (.node 1 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k10_n04_025 : ∀ i, ∑ j, z_k10_n04_025 i j = 100000 := by
  decide +kernel

theorem normalized_k10_n04_025 : normalized (scaleRows 100000 z_k10_n04_025) :=
  normalized_of_rows (by decide) rows_k10_n04_025

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_025 : a_k10_n04_025 = fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_025 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_025 : wideNumer (10^18) plan_k10_n04_025 100000 z_k10_n04_025 a_k10_n04_025 = some 17242213719580743459580497306037956563280000000000000000 := by
  decide +kernel

theorem chopped_k10_n04_025 : Chopped (scaleRows 100000 z_k10_n04_025) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_025 i))) ((17242213719580743459580497306037956563280000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k10_n04_025]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_025

theorem price_k10_n04_025 (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_025)).det = (113318738500000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k10_n04_025) * (normVol 3 * ((17242213719580743459580497306037956563280000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (1840347392:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_025 hdet (by decide +kernel)

theorem sheet_k10_n04_025 (hf : FiniteKK 10 3) {D_k10_n04_025 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_025)
    (hasc : D_k10_n04_025 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_025, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_025)).det = (113318738500000:ℤ) / (100000^4:ℤ)) :
    sheet 10 (shell (scaleRows 100000 z_k10_n04_025) ∩ D_k10_n04_025) ≤ (1840347392:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_025 100000 z_k10_n04_025 (fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_025 i)) = some 17242213719580743459580497306037956563280000000000000000 := by
    rw [←height_k10_n04_025]
    exact evaluate_k10_n04_025
  have htracks : tracks 10 D_k10_n04_025 (scaleRows 100000 z_k10_n04_025) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_025 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k10_n04_025) (D := D_k10_n04_025)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_025 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 17242213719580743459580497306037956563280000000000000000) (A := fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_025 i)) (Z := z_k10_n04_025) (D := D_k10_n04_025) (t := plan_k10_n04_025)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_025 htracks
  exact hp.trans (price_k10_n04_025 hdet)

#print axioms rows_k10_n04_025

#print axioms normalized_k10_n04_025

#print axioms height_k10_n04_025

#print axioms evaluate_k10_n04_025

#print axioms chopped_k10_n04_025

#print axioms price_k10_n04_025

#print axioms sheet_k10_n04_025

def z_k10_n04_026 : intRows 4 := ![![18031,18031,21273,42665],![20800,20800,20800,37600],![20800,20800,21273,37127],![15262,20800,21273,42665]]

def a_k10_n04_026 : digs 4 := ![249393450000000,289356300000000,293088270000000,249393450000000]

def plan_k10_n04_026 : MidPlan 4 4 := (.node 2 3 (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k10_n04_026 : ∀ i, ∑ j, z_k10_n04_026 i j = 100000 := by
  decide +kernel

theorem normalized_k10_n04_026 : normalized (scaleRows 100000 z_k10_n04_026) :=
  normalized_of_rows (by decide) rows_k10_n04_026

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_026 : a_k10_n04_026 = fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_026 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_026 : wideNumer (10^18) plan_k10_n04_026 100000 z_k10_n04_026 a_k10_n04_026 = some 15296914516008497428822934487135500619926400000000000000 := by
  decide +kernel

theorem chopped_k10_n04_026 : Chopped (scaleRows 100000 z_k10_n04_026) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_026 i))) ((15296914516008497428822934487135500619926400000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k10_n04_026]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_026

theorem price_k10_n04_026 (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_026)).det = (725332350600000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k10_n04_026) * (normVol 3 * ((15296914516008497428822934487135500619926400000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (10450713512:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_026 hdet (by decide +kernel)

theorem sheet_k10_n04_026 (hf : FiniteKK 10 3) {D_k10_n04_026 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_026)
    (hasc : D_k10_n04_026 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_026, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_026)).det = (725332350600000:ℤ) / (100000^4:ℤ)) :
    sheet 10 (shell (scaleRows 100000 z_k10_n04_026) ∩ D_k10_n04_026) ≤ (10450713512:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_026 100000 z_k10_n04_026 (fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_026 i)) = some 15296914516008497428822934487135500619926400000000000000 := by
    rw [←height_k10_n04_026]
    exact evaluate_k10_n04_026
  have htracks : tracks 10 D_k10_n04_026 (scaleRows 100000 z_k10_n04_026) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_026 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k10_n04_026) (D := D_k10_n04_026)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_026 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 15296914516008497428822934487135500619926400000000000000) (A := fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_026 i)) (Z := z_k10_n04_026) (D := D_k10_n04_026) (t := plan_k10_n04_026)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_026 htracks
  exact hp.trans (price_k10_n04_026 hdet)

#print axioms rows_k10_n04_026

#print axioms normalized_k10_n04_026

#print axioms height_k10_n04_026

#print axioms evaluate_k10_n04_026

#print axioms chopped_k10_n04_026

#print axioms price_k10_n04_026

#print axioms sheet_k10_n04_026

def z_k10_n04_027 : intRows 4 := ![![18031,18031,21273,42665],![20800,20800,20800,37600],![15735,20800,20800,42665],![15262,20800,21273,42665]]

def a_k10_n04_027 : digs 4 := ![249393450000000,289356300000000,249393450000000,249393450000000]

def plan_k10_n04_027 : MidPlan 4 4 := (.node 1 3 (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 1 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k10_n04_027 : ∀ i, ∑ j, z_k10_n04_027 i j = 100000 := by
  decide +kernel

theorem normalized_k10_n04_027 : normalized (scaleRows 100000 z_k10_n04_027) :=
  normalized_of_rows (by decide) rows_k10_n04_027

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_027 : a_k10_n04_027 = fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_027 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_027 : wideNumer (10^18) plan_k10_n04_027 100000 z_k10_n04_027 a_k10_n04_027 = some 16904310748544092798002384796153543500960000000000000000 := by
  decide +kernel

theorem chopped_k10_n04_027 : Chopped (scaleRows 100000 z_k10_n04_027) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_027 i))) ((16904310748544092798002384796153543500960000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k10_n04_027]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_027

theorem price_k10_n04_027 (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_027)).det = (-663381790500000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k10_n04_027) * (normVol 3 * ((16904310748544092798002384796153543500960000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (10562484112:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_027 hdet (by decide +kernel)

theorem sheet_k10_n04_027 (hf : FiniteKK 10 3) {D_k10_n04_027 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_027)
    (hasc : D_k10_n04_027 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_027, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k10_n04_027)).det = (-663381790500000:ℤ) / (100000^4:ℤ)) :
    sheet 10 (shell (scaleRows 100000 z_k10_n04_027) ∩ D_k10_n04_027) ≤ (10562484112:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_027 100000 z_k10_n04_027 (fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_027 i)) = some 16904310748544092798002384796153543500960000000000000000 := by
    rw [←height_k10_n04_027]
    exact evaluate_k10_n04_027
  have htracks : tracks 10 D_k10_n04_027 (scaleRows 100000 z_k10_n04_027) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_027 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k10_n04_027) (D := D_k10_n04_027)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_027 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 16904310748544092798002384796153543500960000000000000000) (A := fun i => ExtD.bitHeight 10 383 3 3 100000 (z_k10_n04_027 i)) (Z := z_k10_n04_027) (D := D_k10_n04_027) (t := plan_k10_n04_027)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_027 htracks
  exact hp.trans (price_k10_n04_027 hdet)

#print axioms rows_k10_n04_027

#print axioms normalized_k10_n04_027

#print axioms height_k10_n04_027

#print axioms evaluate_k10_n04_027

#print axioms chopped_k10_n04_027

#print axioms price_k10_n04_027

#print axioms sheet_k10_n04_027

def z_k10_n04_028 : intRows 4 := ![![36062,36062,42546,85330],![41600,41600,41600,75200],![31470,41600,41600,85330],![36535,36535,41600,85330]]

def a_k10_n04_028 : digs 4 := ![498786900000000,578712600000000,498786900000000,498786900000000]

def plan_k10_n04_028 : MidPlan 4 4 := (.node 1 2 (.node 0 1 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 1 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k10_n04_028 : ∀ i, ∑ j, z_k10_n04_028 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n04_028 : normalized (scaleRows 200000 z_k10_n04_028) :=
  normalized_of_rows (by decide) rows_k10_n04_028

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_028 : a_k10_n04_028 = fun i => ExtD.bitHeight 10 383 3 3 200000 (z_k10_n04_028 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_028 : wideNumer (10^18) plan_k10_n04_028 200000 z_k10_n04_028 a_k10_n04_028 = some 66148903374590387913135587557456444469280000000000000000 := by
  decide +kernel

theorem chopped_k10_n04_028 : Chopped (scaleRows 200000 z_k10_n04_028) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 383 3 3 200000 (z_k10_n04_028 i))) ((66148903374590387913135587557456444469280000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k10_n04_028]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_028

theorem price_k10_n04_028 (hdet : (fullMatrix (scaleRows 200000 z_k10_n04_028)).det = (9707558740000000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k10_n04_028) * (normVol 3 * ((66148903374590387913135587557456444469280000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (9450564637:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_028 hdet (by decide +kernel)

theorem sheet_k10_n04_028 (hf : FiniteKK 10 3) {D_k10_n04_028 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_028)
    (hasc : D_k10_n04_028 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_028, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n04_028)).det = (9707558740000000:ℤ) / (200000^4:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n04_028) ∩ D_k10_n04_028) ≤ (9450564637:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_028 200000 z_k10_n04_028 (fun i => ExtD.bitHeight 10 383 3 3 200000 (z_k10_n04_028 i)) = some 66148903374590387913135587557456444469280000000000000000 := by
    rw [←height_k10_n04_028]
    exact evaluate_k10_n04_028
  have htracks : tracks 10 D_k10_n04_028 (scaleRows 200000 z_k10_n04_028) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 383 3 3 200000 (z_k10_n04_028 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k10_n04_028) (D := D_k10_n04_028)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_028 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 66148903374590387913135587557456444469280000000000000000) (A := fun i => ExtD.bitHeight 10 383 3 3 200000 (z_k10_n04_028 i)) (Z := z_k10_n04_028) (D := D_k10_n04_028) (t := plan_k10_n04_028)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_028 htracks
  exact hp.trans (price_k10_n04_028 hdet)

#print axioms rows_k10_n04_028

#print axioms normalized_k10_n04_028

#print axioms height_k10_n04_028

#print axioms evaluate_k10_n04_028

#print axioms chopped_k10_n04_028

#print axioms price_k10_n04_028

#print axioms sheet_k10_n04_028

def z_k10_n04_029 : intRows 4 := ![![22934,22934,22934,51198],![24960,24960,24960,45120],![18882,24960,24960,51198],![21921,21921,24960,51198]]

def a_k10_n04_029 : digs 4 := ![299272140000000,347227560000000,299272140000000,299272140000000]

def plan_k10_n04_029 : MidPlan 4 4 := (.node 1 2 (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k10_n04_029 : ∀ i, ∑ j, z_k10_n04_029 i j = 120000 := by
  decide +kernel

theorem normalized_k10_n04_029 : normalized (scaleRows 120000 z_k10_n04_029) :=
  normalized_of_rows (by decide) rows_k10_n04_029

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n04_029 : a_k10_n04_029 = fun i => ExtD.bitHeight 10 383 3 3 120000 (z_k10_n04_029 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n04_029 : wideNumer (10^18) plan_k10_n04_029 120000 z_k10_n04_029 a_k10_n04_029 = some 23437111006623167370794776397668996068374400000000000000 := by
  decide +kernel

theorem chopped_k10_n04_029 : Chopped (scaleRows 120000 z_k10_n04_029) (scaleVec 720000000000000 (fun i => ExtD.bitHeight 10 383 3 3 120000 (z_k10_n04_029 i))) ((23437111006623167370794776397668996068374400000000000000:ℝ) / treeDenom 4 4 (10^18) 720000000000000) := by
  rw [←height_k10_n04_029]
  exact run_wide (by decide) (by decide) evaluate_k10_n04_029

theorem price_k10_n04_029 (hdet : (fullMatrix (scaleRows 120000 z_k10_n04_029)).det = (-4490679731040000:ℤ) / (120000^4:ℤ)) :
    jac (scaleRows 120000 z_k10_n04_029) * (normVol 3 * ((23437111006623167370794776397668996068374400000000000000:ℝ) / treeDenom 4 4 (10^18) 720000000000000)) ≤
      (33199667825:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n04_029 hdet (by decide +kernel)

theorem sheet_k10_n04_029 (hf : FiniteKK 10 3) {D_k10_n04_029 : Set (cube 3)} (hmeas : MeasurableSet D_k10_n04_029)
    (hasc : D_k10_n04_029 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k10_n04_029, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 120000 z_k10_n04_029)).det = (-4490679731040000:ℤ) / (120000^4:ℤ)) :
    sheet 10 (shell (scaleRows 120000 z_k10_n04_029) ∩ D_k10_n04_029) ≤ (33199667825:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n04_029 120000 z_k10_n04_029 (fun i => ExtD.bitHeight 10 383 3 3 120000 (z_k10_n04_029 i)) = some 23437111006623167370794776397668996068374400000000000000 := by
    rw [←height_k10_n04_029]
    exact evaluate_k10_n04_029
  have htracks : tracks 10 D_k10_n04_029 (scaleRows 120000 z_k10_n04_029) (scaleVec 720000000000000 (fun i => ExtD.bitHeight 10 383 3 3 120000 (z_k10_n04_029 i))) := by
    exact ExtD.family4_tracks (k := 10) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 120000) (Z := z_k10_n04_029) (D := D_k10_n04_029)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k10_n04_029 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 120000) (e := 720000000000000)
    (c := 23437111006623167370794776397668996068374400000000000000) (A := fun i => ExtD.bitHeight 10 383 3 3 120000 (z_k10_n04_029 i)) (Z := z_k10_n04_029) (D := D_k10_n04_029) (t := plan_k10_n04_029)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n04_029 htracks
  exact hp.trans (price_k10_n04_029 hdet)

#print axioms rows_k10_n04_029

#print axioms normalized_k10_n04_029

#print axioms height_k10_n04_029

#print axioms evaluate_k10_n04_029

#print axioms chopped_k10_n04_029

#print axioms price_k10_n04_029

#print axioms sheet_k10_n04_029

set_option maxRecDepth 16384 in
theorem units_k10_n04 : (35781507+6170323+6158126+6141818+120947620+106202028+91334894+39729814+39800224+197200571+586745856+2906568127+657520689+685570667+2962203084+3808898448+13462050159+16930065667+21737890599+302679985178+49662170355+10122728238+124121879+1768680562+1819512306+1840347392+10450713512+10562484112+9450564637+33199667825) = rate 10 2 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k10_n04
    (hdet_k10_n04_000 : (fullMatrix (scaleRows 200000 z_k10_n04_000)).det = (674063600000:ℤ) / (200000^4:ℤ))
    (hdet_k10_n04_001 : (fullMatrix (scaleRows 200000 z_k10_n04_001)).det = (5358522400000:ℤ) / (200000^4:ℤ))
    (hdet_k10_n04_002 : (fullMatrix (scaleRows 200000 z_k10_n04_002)).det = (-5358522400000:ℤ) / (200000^4:ℤ))
    (hdet_k10_n04_003 : (fullMatrix (scaleRows 200000 z_k10_n04_003)).det = (5358522400000:ℤ) / (200000^4:ℤ))
    (hdet_k10_n04_004 : (fullMatrix (scaleRows 200000 z_k10_n04_004)).det = (-68097416800000:ℤ) / (200000^4:ℤ))
    (hdet_k10_n04_005 : (fullMatrix (scaleRows 200000 z_k10_n04_005)).det = (69445544000000:ℤ) / (200000^4:ℤ))
    (hdet_k10_n04_006 : (fullMatrix (scaleRows 200000 z_k10_n04_006)).det = (-69445544000000:ℤ) / (200000^4:ℤ))
    (hdet_k10_n04_007 : (fullMatrix (scaleRows 100000 z_k10_n04_007)).det = (2662375100000:ℤ) / (100000^4:ℤ))
    (hdet_k10_n04_008 : (fullMatrix (scaleRows 100000 z_k10_n04_008)).det = (-2662375100000:ℤ) / (100000^4:ℤ))
    (hdet_k10_n04_009 : (fullMatrix (scaleRows 100000 z_k10_n04_009)).det = (-13244756800000:ℤ) / (100000^4:ℤ))
    (hdet_k10_n04_010 : (fullMatrix (scaleRows 100000 z_k10_n04_010)).det = (34503931000000:ℤ) / (100000^4:ℤ))
    (hdet_k10_n04_011 : (fullMatrix (scaleRows 100000 z_k10_n04_011)).det = (171649808000000:ℤ) / (100000^4:ℤ))
    (hdet_k10_n04_012 : (fullMatrix (scaleRows 100000 z_k10_n04_012)).det = (-33834115700000:ℤ) / (100000^4:ℤ))
    (hdet_k10_n04_013 : (fullMatrix (scaleRows 100000 z_k10_n04_013)).det = (-31171740600000:ℤ) / (100000^4:ℤ))
    (hdet_k10_n04_014 : (fullMatrix (scaleRows 100000 z_k10_n04_014)).det = (155072860800000:ℤ) / (100000^4:ℤ))
    (hdet_k10_n04_015 : (fullMatrix (scaleRows 100000 z_k10_n04_015)).det = (-171649808000000:ℤ) / (100000^4:ℤ))
    (hdet_k10_n04_016 : (fullMatrix (scaleRows 40000 z_k10_n04_016)).det = (718740000000:ℤ) / (40000^4:ℤ))
    (hdet_k10_n04_017 : (fullMatrix (scaleRows 100000 z_k10_n04_017)).det = (-907815542400000:ℤ) / (100000^4:ℤ))
    (hdet_k10_n04_018 : (fullMatrix (scaleRows 100000 z_k10_n04_018)).det = (1004859024000000:ℤ) / (100000^4:ℤ))
    (hdet_k10_n04_019 : (fullMatrix (scaleRows 100000 z_k10_n04_019)).det = (-10929854365000000:ℤ) / (100000^4:ℤ))
    (hdet_k10_n04_020 : (fullMatrix (scaleRows 100000 z_k10_n04_020)).det = (1470983662500000:ℤ) / (100000^4:ℤ))
    (hdet_k10_n04_021 : (fullMatrix (scaleRows 200000 z_k10_n04_021)).det = (-3210916500000000:ℤ) / (200000^4:ℤ))
    (hdet_k10_n04_022 : (fullMatrix (scaleRows 100000 z_k10_n04_022)).det = (10582381700000:ℤ) / (100000^4:ℤ))
    (hdet_k10_n04_023 : (fullMatrix (scaleRows 100000 z_k10_n04_023)).det = (-134483501900000:ℤ) / (100000^4:ℤ))
    (hdet_k10_n04_024 : (fullMatrix (scaleRows 100000 z_k10_n04_024)).det = (-123901120200000:ℤ) / (100000^4:ℤ))
    (hdet_k10_n04_025 : (fullMatrix (scaleRows 100000 z_k10_n04_025)).det = (113318738500000:ℤ) / (100000^4:ℤ))
    (hdet_k10_n04_026 : (fullMatrix (scaleRows 100000 z_k10_n04_026)).det = (725332350600000:ℤ) / (100000^4:ℤ))
    (hdet_k10_n04_027 : (fullMatrix (scaleRows 100000 z_k10_n04_027)).det = (-663381790500000:ℤ) / (100000^4:ℤ))
    (hdet_k10_n04_028 : (fullMatrix (scaleRows 200000 z_k10_n04_028)).det = (9707558740000000:ℤ) / (200000^4:ℤ))
    (hdet_k10_n04_029 : (fullMatrix (scaleRows 120000 z_k10_n04_029)).det = (-4490679731040000:ℤ) / (120000^4:ℤ)) :
    (jac (scaleRows 200000 z_k10_n04_000) * (normVol 3 * ((3606888078108307753398494690911208285596329600000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n04_001) * (normVol 3 * ((78241602898705563059897796759827286796915200000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n04_002) * (normVol 3 * ((78086934583609215265850024966127675025152000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n04_003) * (normVol 3 * ((77880154622821137971877380977979261510515200000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n04_004) * (normVol 3 * ((120681752446979317901891061031881672461484000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n04_005) * (normVol 3 * ((103911435500176450850375345022131956348492800000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n04_006) * (normVol 3 * ((89364958748788878275313278166859617251270400000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 100000 z_k10_n04_007) * (normVol 3 * ((15843175264273298775429618399459605645606400000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k10_n04_008) * (normVol 3 * ((15871252906173704770800607268303783598873600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k10_n04_009) * (normVol 3 * ((15807351959026976886321388873882497171724800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k10_n04_010) * (normVol 3 * ((18054123095903148623651080990857595927329600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k10_n04_011) * (normVol 3 * ((17977617250104762513919969907709926384762400000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k10_n04_012) * (normVol 3 * ((20632389942169684746238929108755732725305600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k10_n04_013) * (normVol 3 * ((23349958810287777072847443805963055987443200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k10_n04_014) * (normVol 3 * ((20280281361076833712981253418168207449856000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k10_n04_015) * (normVol 3 * ((23558683456628081811136119381411639504420000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 40000 z_k10_n04_016) * (normVol 3 * ((81450598942703768362467163171716601340928000000000000000:ℝ) / treeDenom 4 4 (10^18) 240000000000000))+jac (scaleRows 100000 z_k10_n04_017) * (normVol 3 * ((19799579818904691201499899473434142941324800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k10_n04_018) * (normVol 3 * ((22967155293294153496625478485265910150080000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k10_n04_019) * (normVol 3 * ((29401147033443544355887824062579585793600000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k10_n04_020) * (normVol 3 * ((35843696490163417761149058350016820866240000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 200000 z_k10_n04_021) * (normVol 3 * ((214211846519428847259196519012034451691200000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 100000 z_k10_n04_022) * (normVol 3 * ((12452594986940603562633527482394472965193600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k10_n04_023) * (normVol 3 * ((13962890704301606464815601923299202054556800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k10_n04_024) * (normVol 3 * ((15591026486533172186337506594397022643971200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k10_n04_025) * (normVol 3 * ((17242213719580743459580497306037956563280000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k10_n04_026) * (normVol 3 * ((15296914516008497428822934487135500619926400000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k10_n04_027) * (normVol 3 * ((16904310748544092798002384796153543500960000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 200000 z_k10_n04_028) * (normVol 3 * ((66148903374590387913135587557456444469280000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 120000 z_k10_n04_029) * (normVol 3 * ((23437111006623167370794776397668996068374400000000000000:ℝ) / treeDenom 4 4 (10^18) 720000000000000))) ≤ (rate 10 2:ℝ) / 10^14 := by
  calc
    _ ≤ ((35781507:ℝ) / 10^14+(6170323:ℝ) / 10^14+(6158126:ℝ) / 10^14+(6141818:ℝ) / 10^14+(120947620:ℝ) / 10^14+(106202028:ℝ) / 10^14+(91334894:ℝ) / 10^14+(39729814:ℝ) / 10^14+(39800224:ℝ) / 10^14+(197200571:ℝ) / 10^14+(586745856:ℝ) / 10^14+(2906568127:ℝ) / 10^14+(657520689:ℝ) / 10^14+(685570667:ℝ) / 10^14+(2962203084:ℝ) / 10^14+(3808898448:ℝ) / 10^14+(13462050159:ℝ) / 10^14+(16930065667:ℝ) / 10^14+(21737890599:ℝ) / 10^14+(302679985178:ℝ) / 10^14+(49662170355:ℝ) / 10^14+(10122728238:ℝ) / 10^14+(124121879:ℝ) / 10^14+(1768680562:ℝ) / 10^14+(1819512306:ℝ) / 10^14+(1840347392:ℝ) / 10^14+(10450713512:ℝ) / 10^14+(10562484112:ℝ) / 10^14+(9450564637:ℝ) / 10^14+(33199667825:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k10_n04_000 hdet_k10_n04_000) (price_k10_n04_001 hdet_k10_n04_001)) (price_k10_n04_002 hdet_k10_n04_002)) (price_k10_n04_003 hdet_k10_n04_003)) (price_k10_n04_004 hdet_k10_n04_004)) (price_k10_n04_005 hdet_k10_n04_005)) (price_k10_n04_006 hdet_k10_n04_006)) (price_k10_n04_007 hdet_k10_n04_007)) (price_k10_n04_008 hdet_k10_n04_008)) (price_k10_n04_009 hdet_k10_n04_009)) (price_k10_n04_010 hdet_k10_n04_010)) (price_k10_n04_011 hdet_k10_n04_011)) (price_k10_n04_012 hdet_k10_n04_012)) (price_k10_n04_013 hdet_k10_n04_013)) (price_k10_n04_014 hdet_k10_n04_014)) (price_k10_n04_015 hdet_k10_n04_015)) (price_k10_n04_016 hdet_k10_n04_016)) (price_k10_n04_017 hdet_k10_n04_017)) (price_k10_n04_018 hdet_k10_n04_018)) (price_k10_n04_019 hdet_k10_n04_019)) (price_k10_n04_020 hdet_k10_n04_020)) (price_k10_n04_021 hdet_k10_n04_021)) (price_k10_n04_022 hdet_k10_n04_022)) (price_k10_n04_023 hdet_k10_n04_023)) (price_k10_n04_024 hdet_k10_n04_024)) (price_k10_n04_025 hdet_k10_n04_025)) (price_k10_n04_026 hdet_k10_n04_026)) (price_k10_n04_027 hdet_k10_n04_027)) (price_k10_n04_028 hdet_k10_n04_028)) (price_k10_n04_029 hdet_k10_n04_029)
    _ = _ := by rw [←units_k10_n04]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k10_n04

#print axioms price_group_k10_n04

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k10_n04
    (hf : FiniteKK 10 3)
    {D_k10_n04_000 : Set (cube 3)}
    (hmeas_k10_n04_000 : MeasurableSet D_k10_n04_000)
    (hasc_k10_n04_000 : D_k10_n04_000 ⊆ ascending 3)
    (hgeom_k10_n04_000 : ∀ x ∈ D_k10_n04_000, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 0 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_000 : (fullMatrix (scaleRows 200000 z_k10_n04_000)).det = (674063600000:ℤ) / (200000^4:ℤ))
    {D_k10_n04_001 : Set (cube 3)}
    (hmeas_k10_n04_001 : MeasurableSet D_k10_n04_001)
    (hasc_k10_n04_001 : D_k10_n04_001 ⊆ ascending 3)
    (hgeom_k10_n04_001 : ∀ x ∈ D_k10_n04_001, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 1 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_001 : (fullMatrix (scaleRows 200000 z_k10_n04_001)).det = (5358522400000:ℤ) / (200000^4:ℤ))
    {D_k10_n04_002 : Set (cube 3)}
    (hmeas_k10_n04_002 : MeasurableSet D_k10_n04_002)
    (hasc_k10_n04_002 : D_k10_n04_002 ⊆ ascending 3)
    (hgeom_k10_n04_002 : ∀ x ∈ D_k10_n04_002, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 1 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_002 : (fullMatrix (scaleRows 200000 z_k10_n04_002)).det = (-5358522400000:ℤ) / (200000^4:ℤ))
    {D_k10_n04_003 : Set (cube 3)}
    (hmeas_k10_n04_003 : MeasurableSet D_k10_n04_003)
    (hasc_k10_n04_003 : D_k10_n04_003 ⊆ ascending 3)
    (hgeom_k10_n04_003 : ∀ x ∈ D_k10_n04_003, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 1 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_003 : (fullMatrix (scaleRows 200000 z_k10_n04_003)).det = (5358522400000:ℤ) / (200000^4:ℤ))
    {D_k10_n04_004 : Set (cube 3)}
    (hmeas_k10_n04_004 : MeasurableSet D_k10_n04_004)
    (hasc_k10_n04_004 : D_k10_n04_004 ⊆ ascending 3)
    (hgeom_k10_n04_004 : ∀ x ∈ D_k10_n04_004, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 1 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_004 : (fullMatrix (scaleRows 200000 z_k10_n04_004)).det = (-68097416800000:ℤ) / (200000^4:ℤ))
    {D_k10_n04_005 : Set (cube 3)}
    (hmeas_k10_n04_005 : MeasurableSet D_k10_n04_005)
    (hasc_k10_n04_005 : D_k10_n04_005 ⊆ ascending 3)
    (hgeom_k10_n04_005 : ∀ x ∈ D_k10_n04_005, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 1 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_005 : (fullMatrix (scaleRows 200000 z_k10_n04_005)).det = (69445544000000:ℤ) / (200000^4:ℤ))
    {D_k10_n04_006 : Set (cube 3)}
    (hmeas_k10_n04_006 : MeasurableSet D_k10_n04_006)
    (hasc_k10_n04_006 : D_k10_n04_006 ⊆ ascending 3)
    (hgeom_k10_n04_006 : ∀ x ∈ D_k10_n04_006, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 1 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_006 : (fullMatrix (scaleRows 200000 z_k10_n04_006)).det = (-69445544000000:ℤ) / (200000^4:ℤ))
    {D_k10_n04_007 : Set (cube 3)}
    (hmeas_k10_n04_007 : MeasurableSet D_k10_n04_007)
    (hasc_k10_n04_007 : D_k10_n04_007 ⊆ ascending 3)
    (hgeom_k10_n04_007 : ∀ x ∈ D_k10_n04_007, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_007 : (fullMatrix (scaleRows 100000 z_k10_n04_007)).det = (2662375100000:ℤ) / (100000^4:ℤ))
    {D_k10_n04_008 : Set (cube 3)}
    (hmeas_k10_n04_008 : MeasurableSet D_k10_n04_008)
    (hasc_k10_n04_008 : D_k10_n04_008 ⊆ ascending 3)
    (hgeom_k10_n04_008 : ∀ x ∈ D_k10_n04_008, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_008 : (fullMatrix (scaleRows 100000 z_k10_n04_008)).det = (-2662375100000:ℤ) / (100000^4:ℤ))
    {D_k10_n04_009 : Set (cube 3)}
    (hmeas_k10_n04_009 : MeasurableSet D_k10_n04_009)
    (hasc_k10_n04_009 : D_k10_n04_009 ⊆ ascending 3)
    (hgeom_k10_n04_009 : ∀ x ∈ D_k10_n04_009, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_009 : (fullMatrix (scaleRows 100000 z_k10_n04_009)).det = (-13244756800000:ℤ) / (100000^4:ℤ))
    {D_k10_n04_010 : Set (cube 3)}
    (hmeas_k10_n04_010 : MeasurableSet D_k10_n04_010)
    (hasc_k10_n04_010 : D_k10_n04_010 ⊆ ascending 3)
    (hgeom_k10_n04_010 : ∀ x ∈ D_k10_n04_010, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_010 : (fullMatrix (scaleRows 100000 z_k10_n04_010)).det = (34503931000000:ℤ) / (100000^4:ℤ))
    {D_k10_n04_011 : Set (cube 3)}
    (hmeas_k10_n04_011 : MeasurableSet D_k10_n04_011)
    (hasc_k10_n04_011 : D_k10_n04_011 ⊆ ascending 3)
    (hgeom_k10_n04_011 : ∀ x ∈ D_k10_n04_011, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_011 : (fullMatrix (scaleRows 100000 z_k10_n04_011)).det = (171649808000000:ℤ) / (100000^4:ℤ))
    {D_k10_n04_012 : Set (cube 3)}
    (hmeas_k10_n04_012 : MeasurableSet D_k10_n04_012)
    (hasc_k10_n04_012 : D_k10_n04_012 ⊆ ascending 3)
    (hgeom_k10_n04_012 : ∀ x ∈ D_k10_n04_012, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_012 : (fullMatrix (scaleRows 100000 z_k10_n04_012)).det = (-33834115700000:ℤ) / (100000^4:ℤ))
    {D_k10_n04_013 : Set (cube 3)}
    (hmeas_k10_n04_013 : MeasurableSet D_k10_n04_013)
    (hasc_k10_n04_013 : D_k10_n04_013 ⊆ ascending 3)
    (hgeom_k10_n04_013 : ∀ x ∈ D_k10_n04_013, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_013 : (fullMatrix (scaleRows 100000 z_k10_n04_013)).det = (-31171740600000:ℤ) / (100000^4:ℤ))
    {D_k10_n04_014 : Set (cube 3)}
    (hmeas_k10_n04_014 : MeasurableSet D_k10_n04_014)
    (hasc_k10_n04_014 : D_k10_n04_014 ⊆ ascending 3)
    (hgeom_k10_n04_014 : ∀ x ∈ D_k10_n04_014, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_014 : (fullMatrix (scaleRows 100000 z_k10_n04_014)).det = (155072860800000:ℤ) / (100000^4:ℤ))
    {D_k10_n04_015 : Set (cube 3)}
    (hmeas_k10_n04_015 : MeasurableSet D_k10_n04_015)
    (hasc_k10_n04_015 : D_k10_n04_015 ⊆ ascending 3)
    (hgeom_k10_n04_015 : ∀ x ∈ D_k10_n04_015, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_015 : (fullMatrix (scaleRows 100000 z_k10_n04_015)).det = (-171649808000000:ℤ) / (100000^4:ℤ))
    {D_k10_n04_016 : Set (cube 3)}
    (hmeas_k10_n04_016 : MeasurableSet D_k10_n04_016)
    (hasc_k10_n04_016 : D_k10_n04_016 ⊆ ascending 3)
    (hgeom_k10_n04_016 : ∀ x ∈ D_k10_n04_016, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 2))
    (hdet_k10_n04_016 : (fullMatrix (scaleRows 40000 z_k10_n04_016)).det = (718740000000:ℤ) / (40000^4:ℤ))
    {D_k10_n04_017 : Set (cube 3)}
    (hmeas_k10_n04_017 : MeasurableSet D_k10_n04_017)
    (hasc_k10_n04_017 : D_k10_n04_017 ⊆ ascending 3)
    (hgeom_k10_n04_017 : ∀ x ∈ D_k10_n04_017, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_017 : (fullMatrix (scaleRows 100000 z_k10_n04_017)).det = (-907815542400000:ℤ) / (100000^4:ℤ))
    {D_k10_n04_018 : Set (cube 3)}
    (hmeas_k10_n04_018 : MeasurableSet D_k10_n04_018)
    (hasc_k10_n04_018 : D_k10_n04_018 ⊆ ascending 3)
    (hgeom_k10_n04_018 : ∀ x ∈ D_k10_n04_018, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_018 : (fullMatrix (scaleRows 100000 z_k10_n04_018)).det = (1004859024000000:ℤ) / (100000^4:ℤ))
    {D_k10_n04_019 : Set (cube 3)}
    (hmeas_k10_n04_019 : MeasurableSet D_k10_n04_019)
    (hasc_k10_n04_019 : D_k10_n04_019 ⊆ ascending 3)
    (hgeom_k10_n04_019 : ∀ x ∈ D_k10_n04_019, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_019 : (fullMatrix (scaleRows 100000 z_k10_n04_019)).det = (-10929854365000000:ℤ) / (100000^4:ℤ))
    {D_k10_n04_020 : Set (cube 3)}
    (hmeas_k10_n04_020 : MeasurableSet D_k10_n04_020)
    (hasc_k10_n04_020 : D_k10_n04_020 ⊆ ascending 3)
    (hgeom_k10_n04_020 : ∀ x ∈ D_k10_n04_020, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_020 : (fullMatrix (scaleRows 100000 z_k10_n04_020)).det = (1470983662500000:ℤ) / (100000^4:ℤ))
    {D_k10_n04_021 : Set (cube 3)}
    (hmeas_k10_n04_021 : MeasurableSet D_k10_n04_021)
    (hasc_k10_n04_021 : D_k10_n04_021 ⊆ ascending 3)
    (hgeom_k10_n04_021 : ∀ x ∈ D_k10_n04_021, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_021 : (fullMatrix (scaleRows 200000 z_k10_n04_021)).det = (-3210916500000000:ℤ) / (200000^4:ℤ))
    {D_k10_n04_022 : Set (cube 3)}
    (hmeas_k10_n04_022 : MeasurableSet D_k10_n04_022)
    (hasc_k10_n04_022 : D_k10_n04_022 ⊆ ascending 3)
    (hgeom_k10_n04_022 : ∀ x ∈ D_k10_n04_022, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_022 : (fullMatrix (scaleRows 100000 z_k10_n04_022)).det = (10582381700000:ℤ) / (100000^4:ℤ))
    {D_k10_n04_023 : Set (cube 3)}
    (hmeas_k10_n04_023 : MeasurableSet D_k10_n04_023)
    (hasc_k10_n04_023 : D_k10_n04_023 ⊆ ascending 3)
    (hgeom_k10_n04_023 : ∀ x ∈ D_k10_n04_023, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_023 : (fullMatrix (scaleRows 100000 z_k10_n04_023)).det = (-134483501900000:ℤ) / (100000^4:ℤ))
    {D_k10_n04_024 : Set (cube 3)}
    (hmeas_k10_n04_024 : MeasurableSet D_k10_n04_024)
    (hasc_k10_n04_024 : D_k10_n04_024 ⊆ ascending 3)
    (hgeom_k10_n04_024 : ∀ x ∈ D_k10_n04_024, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_024 : (fullMatrix (scaleRows 100000 z_k10_n04_024)).det = (-123901120200000:ℤ) / (100000^4:ℤ))
    {D_k10_n04_025 : Set (cube 3)}
    (hmeas_k10_n04_025 : MeasurableSet D_k10_n04_025)
    (hasc_k10_n04_025 : D_k10_n04_025 ⊆ ascending 3)
    (hgeom_k10_n04_025 : ∀ x ∈ D_k10_n04_025, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_025 : (fullMatrix (scaleRows 100000 z_k10_n04_025)).det = (113318738500000:ℤ) / (100000^4:ℤ))
    {D_k10_n04_026 : Set (cube 3)}
    (hmeas_k10_n04_026 : MeasurableSet D_k10_n04_026)
    (hasc_k10_n04_026 : D_k10_n04_026 ⊆ ascending 3)
    (hgeom_k10_n04_026 : ∀ x ∈ D_k10_n04_026, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_026 : (fullMatrix (scaleRows 100000 z_k10_n04_026)).det = (725332350600000:ℤ) / (100000^4:ℤ))
    {D_k10_n04_027 : Set (cube 3)}
    (hmeas_k10_n04_027 : MeasurableSet D_k10_n04_027)
    (hasc_k10_n04_027 : D_k10_n04_027 ⊆ ascending 3)
    (hgeom_k10_n04_027 : ∀ x ∈ D_k10_n04_027, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_027 : (fullMatrix (scaleRows 100000 z_k10_n04_027)).det = (-663381790500000:ℤ) / (100000^4:ℤ))
    {D_k10_n04_028 : Set (cube 3)}
    (hmeas_k10_n04_028 : MeasurableSet D_k10_n04_028)
    (hasc_k10_n04_028 : D_k10_n04_028 ⊆ ascending 3)
    (hgeom_k10_n04_028 : ∀ x ∈ D_k10_n04_028, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_028 : (fullMatrix (scaleRows 200000 z_k10_n04_028)).det = (9707558740000000:ℤ) / (200000^4:ℤ))
    {D_k10_n04_029 : Set (cube 3)}
    (hmeas_k10_n04_029 : MeasurableSet D_k10_n04_029)
    (hasc_k10_n04_029 : D_k10_n04_029 ⊆ ascending 3)
    (hgeom_k10_n04_029 : ∀ x ∈ D_k10_n04_029, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k10_n04_029 : (fullMatrix (scaleRows 120000 z_k10_n04_029)).det = (-4490679731040000:ℤ) / (120000^4:ℤ)) :
    (sheet 10 (shell (scaleRows 200000 z_k10_n04_000) ∩ D_k10_n04_000)+sheet 10 (shell (scaleRows 200000 z_k10_n04_001) ∩ D_k10_n04_001)+sheet 10 (shell (scaleRows 200000 z_k10_n04_002) ∩ D_k10_n04_002)+sheet 10 (shell (scaleRows 200000 z_k10_n04_003) ∩ D_k10_n04_003)+sheet 10 (shell (scaleRows 200000 z_k10_n04_004) ∩ D_k10_n04_004)+sheet 10 (shell (scaleRows 200000 z_k10_n04_005) ∩ D_k10_n04_005)+sheet 10 (shell (scaleRows 200000 z_k10_n04_006) ∩ D_k10_n04_006)+sheet 10 (shell (scaleRows 100000 z_k10_n04_007) ∩ D_k10_n04_007)+sheet 10 (shell (scaleRows 100000 z_k10_n04_008) ∩ D_k10_n04_008)+sheet 10 (shell (scaleRows 100000 z_k10_n04_009) ∩ D_k10_n04_009)+sheet 10 (shell (scaleRows 100000 z_k10_n04_010) ∩ D_k10_n04_010)+sheet 10 (shell (scaleRows 100000 z_k10_n04_011) ∩ D_k10_n04_011)+sheet 10 (shell (scaleRows 100000 z_k10_n04_012) ∩ D_k10_n04_012)+sheet 10 (shell (scaleRows 100000 z_k10_n04_013) ∩ D_k10_n04_013)+sheet 10 (shell (scaleRows 100000 z_k10_n04_014) ∩ D_k10_n04_014)+sheet 10 (shell (scaleRows 100000 z_k10_n04_015) ∩ D_k10_n04_015)+sheet 10 (shell (scaleRows 40000 z_k10_n04_016) ∩ D_k10_n04_016)+sheet 10 (shell (scaleRows 100000 z_k10_n04_017) ∩ D_k10_n04_017)+sheet 10 (shell (scaleRows 100000 z_k10_n04_018) ∩ D_k10_n04_018)+sheet 10 (shell (scaleRows 100000 z_k10_n04_019) ∩ D_k10_n04_019)+sheet 10 (shell (scaleRows 100000 z_k10_n04_020) ∩ D_k10_n04_020)+sheet 10 (shell (scaleRows 200000 z_k10_n04_021) ∩ D_k10_n04_021)+sheet 10 (shell (scaleRows 100000 z_k10_n04_022) ∩ D_k10_n04_022)+sheet 10 (shell (scaleRows 100000 z_k10_n04_023) ∩ D_k10_n04_023)+sheet 10 (shell (scaleRows 100000 z_k10_n04_024) ∩ D_k10_n04_024)+sheet 10 (shell (scaleRows 100000 z_k10_n04_025) ∩ D_k10_n04_025)+sheet 10 (shell (scaleRows 100000 z_k10_n04_026) ∩ D_k10_n04_026)+sheet 10 (shell (scaleRows 100000 z_k10_n04_027) ∩ D_k10_n04_027)+sheet 10 (shell (scaleRows 200000 z_k10_n04_028) ∩ D_k10_n04_028)+sheet 10 (shell (scaleRows 120000 z_k10_n04_029) ∩ D_k10_n04_029)) ≤ (rate 10 2:ℝ) / 10^14 := by
  calc
    _ ≤ ((35781507:ℝ) / 10^14+(6170323:ℝ) / 10^14+(6158126:ℝ) / 10^14+(6141818:ℝ) / 10^14+(120947620:ℝ) / 10^14+(106202028:ℝ) / 10^14+(91334894:ℝ) / 10^14+(39729814:ℝ) / 10^14+(39800224:ℝ) / 10^14+(197200571:ℝ) / 10^14+(586745856:ℝ) / 10^14+(2906568127:ℝ) / 10^14+(657520689:ℝ) / 10^14+(685570667:ℝ) / 10^14+(2962203084:ℝ) / 10^14+(3808898448:ℝ) / 10^14+(13462050159:ℝ) / 10^14+(16930065667:ℝ) / 10^14+(21737890599:ℝ) / 10^14+(302679985178:ℝ) / 10^14+(49662170355:ℝ) / 10^14+(10122728238:ℝ) / 10^14+(124121879:ℝ) / 10^14+(1768680562:ℝ) / 10^14+(1819512306:ℝ) / 10^14+(1840347392:ℝ) / 10^14+(10450713512:ℝ) / 10^14+(10562484112:ℝ) / 10^14+(9450564637:ℝ) / 10^14+(33199667825:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k10_n04_000 hf hmeas_k10_n04_000 hasc_k10_n04_000 hgeom_k10_n04_000 hdet_k10_n04_000) (sheet_k10_n04_001 hf hmeas_k10_n04_001 hasc_k10_n04_001 hgeom_k10_n04_001 hdet_k10_n04_001)) (sheet_k10_n04_002 hf hmeas_k10_n04_002 hasc_k10_n04_002 hgeom_k10_n04_002 hdet_k10_n04_002)) (sheet_k10_n04_003 hf hmeas_k10_n04_003 hasc_k10_n04_003 hgeom_k10_n04_003 hdet_k10_n04_003)) (sheet_k10_n04_004 hf hmeas_k10_n04_004 hasc_k10_n04_004 hgeom_k10_n04_004 hdet_k10_n04_004)) (sheet_k10_n04_005 hf hmeas_k10_n04_005 hasc_k10_n04_005 hgeom_k10_n04_005 hdet_k10_n04_005)) (sheet_k10_n04_006 hf hmeas_k10_n04_006 hasc_k10_n04_006 hgeom_k10_n04_006 hdet_k10_n04_006)) (sheet_k10_n04_007 hf hmeas_k10_n04_007 hasc_k10_n04_007 hgeom_k10_n04_007 hdet_k10_n04_007)) (sheet_k10_n04_008 hf hmeas_k10_n04_008 hasc_k10_n04_008 hgeom_k10_n04_008 hdet_k10_n04_008)) (sheet_k10_n04_009 hf hmeas_k10_n04_009 hasc_k10_n04_009 hgeom_k10_n04_009 hdet_k10_n04_009)) (sheet_k10_n04_010 hf hmeas_k10_n04_010 hasc_k10_n04_010 hgeom_k10_n04_010 hdet_k10_n04_010)) (sheet_k10_n04_011 hf hmeas_k10_n04_011 hasc_k10_n04_011 hgeom_k10_n04_011 hdet_k10_n04_011)) (sheet_k10_n04_012 hf hmeas_k10_n04_012 hasc_k10_n04_012 hgeom_k10_n04_012 hdet_k10_n04_012)) (sheet_k10_n04_013 hf hmeas_k10_n04_013 hasc_k10_n04_013 hgeom_k10_n04_013 hdet_k10_n04_013)) (sheet_k10_n04_014 hf hmeas_k10_n04_014 hasc_k10_n04_014 hgeom_k10_n04_014 hdet_k10_n04_014)) (sheet_k10_n04_015 hf hmeas_k10_n04_015 hasc_k10_n04_015 hgeom_k10_n04_015 hdet_k10_n04_015)) (sheet_k10_n04_016 hf hmeas_k10_n04_016 hasc_k10_n04_016 hgeom_k10_n04_016 hdet_k10_n04_016)) (sheet_k10_n04_017 hf hmeas_k10_n04_017 hasc_k10_n04_017 hgeom_k10_n04_017 hdet_k10_n04_017)) (sheet_k10_n04_018 hf hmeas_k10_n04_018 hasc_k10_n04_018 hgeom_k10_n04_018 hdet_k10_n04_018)) (sheet_k10_n04_019 hf hmeas_k10_n04_019 hasc_k10_n04_019 hgeom_k10_n04_019 hdet_k10_n04_019)) (sheet_k10_n04_020 hf hmeas_k10_n04_020 hasc_k10_n04_020 hgeom_k10_n04_020 hdet_k10_n04_020)) (sheet_k10_n04_021 hf hmeas_k10_n04_021 hasc_k10_n04_021 hgeom_k10_n04_021 hdet_k10_n04_021)) (sheet_k10_n04_022 hf hmeas_k10_n04_022 hasc_k10_n04_022 hgeom_k10_n04_022 hdet_k10_n04_022)) (sheet_k10_n04_023 hf hmeas_k10_n04_023 hasc_k10_n04_023 hgeom_k10_n04_023 hdet_k10_n04_023)) (sheet_k10_n04_024 hf hmeas_k10_n04_024 hasc_k10_n04_024 hgeom_k10_n04_024 hdet_k10_n04_024)) (sheet_k10_n04_025 hf hmeas_k10_n04_025 hasc_k10_n04_025 hgeom_k10_n04_025 hdet_k10_n04_025)) (sheet_k10_n04_026 hf hmeas_k10_n04_026 hasc_k10_n04_026 hgeom_k10_n04_026 hdet_k10_n04_026)) (sheet_k10_n04_027 hf hmeas_k10_n04_027 hasc_k10_n04_027 hgeom_k10_n04_027 hdet_k10_n04_027)) (sheet_k10_n04_028 hf hmeas_k10_n04_028 hasc_k10_n04_028 hgeom_k10_n04_028 hdet_k10_n04_028)) (sheet_k10_n04_029 hf hmeas_k10_n04_029 hasc_k10_n04_029 hgeom_k10_n04_029 hdet_k10_n04_029)
    _ = _ := by rw [←units_k10_n04]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k10_n04

end
end PrimeGap37.ExtM

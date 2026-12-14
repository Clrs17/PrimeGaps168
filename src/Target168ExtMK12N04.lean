import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k12_n04_000 : intRows 4 := ![![43057,43057,43057,70829],![41600,43057,43057,72286],![41600,41600,44514,72286],![41600,41600,41600,75200]]

def a_k12_n04_000 : digs 4 := ![4013732970000000,4017885420000000,4017885420000000,4026190320000000]

def plan_k12_n04_000 : MidPlan 4 4 := (.node 0 3 (.node 2 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 0 2 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k12_n04_000 : ∀ i, ∑ j, z_k12_n04_000 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n04_000 : normalized (scaleRows 200000 z_k12_n04_000) :=
  normalized_of_rows (by decide) rows_k12_n04_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_000 : a_k12_n04_000 = fun i => ExtD.bitHeight 12 383 0 3 200000 (z_k12_n04_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_000 : wideNumer (10^18) plan_k12_n04_000 200000 z_k12_n04_000 a_k12_n04_000 = some 2286723719694282225253143555546806995052784000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_000 : Chopped (scaleRows 200000 z_k12_n04_000) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 0 3 200000 (z_k12_n04_000 i))) ((2286723719694282225253143555546806995052784000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k12_n04_000]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_000

theorem price_k12_n04_000 (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_000)).det = (1237196397200000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k12_n04_000) * (normVol 3 * ((2286723719694282225253143555546806995052784000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (41636807645:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_000 hdet (by decide +kernel)

theorem sheet_k12_n04_000 (hf : FiniteKK 12 3) {D_k12_n04_000 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_000)
    (hasc : D_k12_n04_000 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_000, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 0 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_000)).det = (1237196397200000:ℤ) / (200000^4:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n04_000) ∩ D_k12_n04_000) ≤ (41636807645:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_000 200000 z_k12_n04_000 (fun i => ExtD.bitHeight 12 383 0 3 200000 (z_k12_n04_000 i)) = some 2286723719694282225253143555546806995052784000000000000000 := by
    rw [←height_k12_n04_000]
    exact evaluate_k12_n04_000
  have htracks : tracks 12 D_k12_n04_000 (scaleRows 200000 z_k12_n04_000) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 0 3 200000 (z_k12_n04_000 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 0) (r := 3)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k12_n04_000) (D := D_k12_n04_000)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_000 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 2286723719694282225253143555546806995052784000000000000000) (A := fun i => ExtD.bitHeight 12 383 0 3 200000 (z_k12_n04_000 i)) (Z := z_k12_n04_000) (D := D_k12_n04_000) (t := plan_k12_n04_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_000 htracks
  exact hp.trans (price_k12_n04_000 hdet)

#print axioms rows_k12_n04_000

#print axioms normalized_k12_n04_000

#print axioms height_k12_n04_000

#print axioms evaluate_k12_n04_000

#print axioms chopped_k12_n04_000

#print axioms price_k12_n04_000

#print axioms sheet_k12_n04_000

def z_k12_n04_001 : intRows 4 := ![![41082,43057,43057,72804],![41600,43057,43057,72286],![41600,41600,44514,72286],![41600,41600,41600,75200]]

def a_k12_n04_001 : digs 4 := ![4019361720000000,4017885420000000,4017885420000000,4026190320000000]

def plan_k12_n04_001 : MidPlan 4 4 := (.node 2 3 (.node 1 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k12_n04_001 : ∀ i, ∑ j, z_k12_n04_001 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n04_001 : normalized (scaleRows 200000 z_k12_n04_001) :=
  normalized_of_rows (by decide) rows_k12_n04_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_001 : a_k12_n04_001 = fun i => ExtD.bitHeight 12 383 0 3 200000 (z_k12_n04_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_001 : wideNumer (10^18) plan_k12_n04_001 200000 z_k12_n04_001 a_k12_n04_001 = some 2314162147707779062495307039375914468123200000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_001 : Chopped (scaleRows 200000 z_k12_n04_001) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 0 3 200000 (z_k12_n04_001 i))) ((2314162147707779062495307039375914468123200000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k12_n04_001]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_001

theorem price_k12_n04_001 (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_001)).det = (-439854312800000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k12_n04_001) * (normVol 3 * ((2314162147707779062495307039375914468123200000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (14980548712:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_001 hdet (by decide +kernel)

theorem sheet_k12_n04_001 (hf : FiniteKK 12 3) {D_k12_n04_001 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_001)
    (hasc : D_k12_n04_001 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_001, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 0 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_001)).det = (-439854312800000:ℤ) / (200000^4:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n04_001) ∩ D_k12_n04_001) ≤ (14980548712:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_001 200000 z_k12_n04_001 (fun i => ExtD.bitHeight 12 383 0 3 200000 (z_k12_n04_001 i)) = some 2314162147707779062495307039375914468123200000000000000000 := by
    rw [←height_k12_n04_001]
    exact evaluate_k12_n04_001
  have htracks : tracks 12 D_k12_n04_001 (scaleRows 200000 z_k12_n04_001) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 0 3 200000 (z_k12_n04_001 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 0) (r := 3)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k12_n04_001) (D := D_k12_n04_001)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_001 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 2314162147707779062495307039375914468123200000000000000000) (A := fun i => ExtD.bitHeight 12 383 0 3 200000 (z_k12_n04_001 i)) (Z := z_k12_n04_001) (D := D_k12_n04_001) (t := plan_k12_n04_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_001 htracks
  exact hp.trans (price_k12_n04_001 hdet)

#print axioms rows_k12_n04_001

#print axioms normalized_k12_n04_001

#print axioms height_k12_n04_001

#print axioms evaluate_k12_n04_001

#print axioms chopped_k12_n04_001

#print axioms price_k12_n04_001

#print axioms sheet_k12_n04_001

def z_k12_n04_002 : intRows 4 := ![![41082,43057,43057,72804],![41600,41600,44514,72286],![41600,41600,41600,75200],![41082,41600,41600,75718]]

def a_k12_n04_002 : digs 4 := ![4019361720000000,4017885420000000,4026190320000000,4027666620000000]

def plan_k12_n04_002 : MidPlan 4 4 := (.node 1 3 (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k12_n04_002 : ∀ i, ∑ j, z_k12_n04_002 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n04_002 : normalized (scaleRows 200000 z_k12_n04_002) :=
  normalized_of_rows (by decide) rows_k12_n04_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_002 : a_k12_n04_002 = fun i => ExtD.bitHeight 12 383 0 3 200000 (z_k12_n04_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_002 : wideNumer (10^18) plan_k12_n04_002 200000 z_k12_n04_002 a_k12_n04_002 = some 2351770540190532916982593509466799409584448000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_002 : Chopped (scaleRows 200000 z_k12_n04_002) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 0 3 200000 (z_k12_n04_002 i))) ((2351770540190532916982593509466799409584448000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k12_n04_002]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_002

theorem price_k12_n04_002 (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_002)).det = (439854312800000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k12_n04_002) * (normVol 3 * ((2351770540190532916982593509466799409584448000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (15224003716:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_002 hdet (by decide +kernel)

theorem sheet_k12_n04_002 (hf : FiniteKK 12 3) {D_k12_n04_002 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_002)
    (hasc : D_k12_n04_002 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_002, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 0 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_002)).det = (439854312800000:ℤ) / (200000^4:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n04_002) ∩ D_k12_n04_002) ≤ (15224003716:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_002 200000 z_k12_n04_002 (fun i => ExtD.bitHeight 12 383 0 3 200000 (z_k12_n04_002 i)) = some 2351770540190532916982593509466799409584448000000000000000 := by
    rw [←height_k12_n04_002]
    exact evaluate_k12_n04_002
  have htracks : tracks 12 D_k12_n04_002 (scaleRows 200000 z_k12_n04_002) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 0 3 200000 (z_k12_n04_002 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 0) (r := 3)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k12_n04_002) (D := D_k12_n04_002)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_002 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 2351770540190532916982593509466799409584448000000000000000) (A := fun i => ExtD.bitHeight 12 383 0 3 200000 (z_k12_n04_002 i)) (Z := z_k12_n04_002) (D := D_k12_n04_002) (t := plan_k12_n04_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_002 htracks
  exact hp.trans (price_k12_n04_002 hdet)

#print axioms rows_k12_n04_002

#print axioms normalized_k12_n04_002

#print axioms height_k12_n04_002

#print axioms evaluate_k12_n04_002

#print axioms chopped_k12_n04_002

#print axioms price_k12_n04_002

#print axioms sheet_k12_n04_002

def z_k12_n04_003 : intRows 4 := ![![41082,43057,43057,72804],![41600,41600,44514,72286],![41082,41600,44514,72804],![41082,41600,41600,75718]]

def a_k12_n04_003 : digs 4 := ![4019361720000000,4017885420000000,4019361720000000,4027666620000000]

def plan_k12_n04_003 : MidPlan 4 4 := (.node 1 3 (.node 2 3 (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k12_n04_003 : ∀ i, ∑ j, z_k12_n04_003 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n04_003 : normalized (scaleRows 200000 z_k12_n04_003) :=
  normalized_of_rows (by decide) rows_k12_n04_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_003 : a_k12_n04_003 = fun i => ExtD.bitHeight 12 383 0 3 200000 (z_k12_n04_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_003 : wideNumer (10^18) plan_k12_n04_003 200000 z_k12_n04_003 a_k12_n04_003 = some 2351129223940754304290556201448300620264000000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_003 : Chopped (scaleRows 200000 z_k12_n04_003) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 0 3 200000 (z_k12_n04_003 i))) ((2351129223940754304290556201448300620264000000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k12_n04_003]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_003

theorem price_k12_n04_003 (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_003)).det = (-439854312800000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k12_n04_003) * (normVol 3 * ((2351129223940754304290556201448300620264000000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (15219852205:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_003 hdet (by decide +kernel)

theorem sheet_k12_n04_003 (hf : FiniteKK 12 3) {D_k12_n04_003 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_003)
    (hasc : D_k12_n04_003 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_003, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 0 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_003)).det = (-439854312800000:ℤ) / (200000^4:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n04_003) ∩ D_k12_n04_003) ≤ (15219852205:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_003 200000 z_k12_n04_003 (fun i => ExtD.bitHeight 12 383 0 3 200000 (z_k12_n04_003 i)) = some 2351129223940754304290556201448300620264000000000000000000 := by
    rw [←height_k12_n04_003]
    exact evaluate_k12_n04_003
  have htracks : tracks 12 D_k12_n04_003 (scaleRows 200000 z_k12_n04_003) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 0 3 200000 (z_k12_n04_003 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 0) (r := 3)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k12_n04_003) (D := D_k12_n04_003)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_003 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 2351129223940754304290556201448300620264000000000000000000) (A := fun i => ExtD.bitHeight 12 383 0 3 200000 (z_k12_n04_003 i)) (Z := z_k12_n04_003) (D := D_k12_n04_003) (t := plan_k12_n04_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_003 htracks
  exact hp.trans (price_k12_n04_003 hdet)

#print axioms rows_k12_n04_003

#print axioms normalized_k12_n04_003

#print axioms height_k12_n04_003

#print axioms evaluate_k12_n04_003

#print axioms chopped_k12_n04_003

#print axioms price_k12_n04_003

#print axioms sheet_k12_n04_003

def z_k12_n04_004 : intRows 4 := ![![20541,20541,22516,36402],![20800,20800,22257,36143],![20800,20800,20800,37600],![20541,20800,20800,37859]]

def a_k12_n04_004 : digs 4 := ![2009680860000000,2008942710000000,2013095160000000,2013833310000000]

def plan_k12_n04_004 : MidPlan 4 4 := (.node 0 3 (.node 1 3 (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k12_n04_004 : ∀ i, ∑ j, z_k12_n04_004 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n04_004 : normalized (scaleRows 100000 z_k12_n04_004) :=
  normalized_of_rows (by decide) rows_k12_n04_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_004 : a_k12_n04_004 = fun i => ExtD.bitHeight 12 383 0 3 100000 (z_k12_n04_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_004 : wideNumer (10^18) plan_k12_n04_004 100000 z_k12_n04_004 a_k12_n04_004 = some 591916291995090648691808622779736467393712000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_004 : Chopped (scaleRows 100000 z_k12_n04_004) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 0 3 100000 (z_k12_n04_004 i))) ((591916291995090648691808622779736467393712000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k12_n04_004]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_004

theorem price_k12_n04_004 (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_004)).det = (-9773701700000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k12_n04_004) * (normVol 3 * ((591916291995090648691808622779736467393712000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (5449095615:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_004 hdet (by decide +kernel)

theorem sheet_k12_n04_004 (hf : FiniteKK 12 3) {D_k12_n04_004 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_004)
    (hasc : D_k12_n04_004 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_004, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 0 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_004)).det = (-9773701700000:ℤ) / (100000^4:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n04_004) ∩ D_k12_n04_004) ≤ (5449095615:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_004 100000 z_k12_n04_004 (fun i => ExtD.bitHeight 12 383 0 3 100000 (z_k12_n04_004 i)) = some 591916291995090648691808622779736467393712000000000000000 := by
    rw [←height_k12_n04_004]
    exact evaluate_k12_n04_004
  have htracks : tracks 12 D_k12_n04_004 (scaleRows 100000 z_k12_n04_004) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 0 3 100000 (z_k12_n04_004 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 0) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k12_n04_004) (D := D_k12_n04_004)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_004 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 591916291995090648691808622779736467393712000000000000000) (A := fun i => ExtD.bitHeight 12 383 0 3 100000 (z_k12_n04_004 i)) (Z := z_k12_n04_004) (D := D_k12_n04_004) (t := plan_k12_n04_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_004 htracks
  exact hp.trans (price_k12_n04_004 hdet)

#print axioms rows_k12_n04_004

#print axioms normalized_k12_n04_004

#print axioms height_k12_n04_004

#print axioms evaluate_k12_n04_004

#print axioms chopped_k12_n04_004

#print axioms price_k12_n04_004

#print axioms sheet_k12_n04_004

def z_k12_n04_005 : intRows 4 := ![![20541,20541,22516,36402],![20800,20800,22257,36143],![20541,20800,22257,36402],![20541,20800,20800,37859]]

def a_k12_n04_005 : digs 4 := ![2009680860000000,2008942710000000,2009680860000000,2013833310000000]

def plan_k12_n04_005 : MidPlan 4 4 := (.node 0 3 (.node 1 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 1 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k12_n04_005 : ∀ i, ∑ j, z_k12_n04_005 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n04_005 : normalized (scaleRows 100000 z_k12_n04_005) :=
  normalized_of_rows (by decide) rows_k12_n04_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_005 : a_k12_n04_005 = fun i => ExtD.bitHeight 12 383 0 3 100000 (z_k12_n04_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_005 : wideNumer (10^18) plan_k12_n04_005 100000 z_k12_n04_005 a_k12_n04_005 = some 591810172283101379717308131423691371969912000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_005 : Chopped (scaleRows 100000 z_k12_n04_005) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 0 3 100000 (z_k12_n04_005 i))) ((591810172283101379717308131423691371969912000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k12_n04_005]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_005

theorem price_k12_n04_005 (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_005)).det = (9773701700000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k12_n04_005) * (normVol 3 * ((591810172283101379717308131423691371969912000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (5448118693:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_005 hdet (by decide +kernel)

theorem sheet_k12_n04_005 (hf : FiniteKK 12 3) {D_k12_n04_005 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_005)
    (hasc : D_k12_n04_005 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_005, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 0 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_005)).det = (9773701700000:ℤ) / (100000^4:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n04_005) ∩ D_k12_n04_005) ≤ (5448118693:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_005 100000 z_k12_n04_005 (fun i => ExtD.bitHeight 12 383 0 3 100000 (z_k12_n04_005 i)) = some 591810172283101379717308131423691371969912000000000000000 := by
    rw [←height_k12_n04_005]
    exact evaluate_k12_n04_005
  have htracks : tracks 12 D_k12_n04_005 (scaleRows 100000 z_k12_n04_005) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 0 3 100000 (z_k12_n04_005 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 0) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k12_n04_005) (D := D_k12_n04_005)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_005 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 591810172283101379717308131423691371969912000000000000000) (A := fun i => ExtD.bitHeight 12 383 0 3 100000 (z_k12_n04_005 i)) (Z := z_k12_n04_005) (D := D_k12_n04_005) (t := plan_k12_n04_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_005 htracks
  exact hp.trans (price_k12_n04_005 hdet)

#print axioms rows_k12_n04_005

#print axioms normalized_k12_n04_005

#print axioms height_k12_n04_005

#print axioms evaluate_k12_n04_005

#print axioms chopped_k12_n04_005

#print axioms price_k12_n04_005

#print axioms sheet_k12_n04_005

def z_k12_n04_006 : intRows 4 := ![![20541,20541,22516,36402],![20800,20800,20800,37600],![20541,20800,20800,37859],![20541,20541,20800,38118]]

def a_k12_n04_006 : digs 4 := ![2009680860000000,2013095160000000,2013833310000000,2014571460000000]

def plan_k12_n04_006 : MidPlan 4 4 := (.node 0 3 (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 0 1 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k12_n04_006 : ∀ i, ∑ j, z_k12_n04_006 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n04_006 : normalized (scaleRows 100000 z_k12_n04_006) :=
  normalized_of_rows (by decide) rows_k12_n04_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_006 : a_k12_n04_006 = fun i => ExtD.bitHeight 12 383 0 3 100000 (z_k12_n04_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_006 : wideNumer (10^18) plan_k12_n04_006 100000 z_k12_n04_006 a_k12_n04_006 = some 606246191017315531307095931616925816051824000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_006 : Chopped (scaleRows 100000 z_k12_n04_006) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 0 3 100000 (z_k12_n04_006 i))) ((606246191017315531307095931616925816051824000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k12_n04_006]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_006

theorem price_k12_n04_006 (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_006)).det = (11511099600000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k12_n04_006) * (normVol 3 * ((606246191017315531307095931616925816051824000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (6573109839:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_006 hdet (by decide +kernel)

theorem sheet_k12_n04_006 (hf : FiniteKK 12 3) {D_k12_n04_006 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_006)
    (hasc : D_k12_n04_006 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_006, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 0 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_006)).det = (11511099600000:ℤ) / (100000^4:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n04_006) ∩ D_k12_n04_006) ≤ (6573109839:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_006 100000 z_k12_n04_006 (fun i => ExtD.bitHeight 12 383 0 3 100000 (z_k12_n04_006 i)) = some 606246191017315531307095931616925816051824000000000000000 := by
    rw [←height_k12_n04_006]
    exact evaluate_k12_n04_006
  have htracks : tracks 12 D_k12_n04_006 (scaleRows 100000 z_k12_n04_006) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 0 3 100000 (z_k12_n04_006 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 0) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k12_n04_006) (D := D_k12_n04_006)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_006 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 606246191017315531307095931616925816051824000000000000000) (A := fun i => ExtD.bitHeight 12 383 0 3 100000 (z_k12_n04_006 i)) (Z := z_k12_n04_006) (D := D_k12_n04_006) (t := plan_k12_n04_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_006 htracks
  exact hp.trans (price_k12_n04_006 hdet)

#print axioms rows_k12_n04_006

#print axioms normalized_k12_n04_006

#print axioms height_k12_n04_006

#print axioms evaluate_k12_n04_006

#print axioms chopped_k12_n04_006

#print axioms price_k12_n04_006

#print axioms sheet_k12_n04_006

def z_k12_n04_007 : intRows 4 := ![![20541,20541,20541,38377],![20800,20800,20800,37600],![20541,20800,20800,37859],![20541,20541,20800,38118]]

def a_k12_n04_007 : digs 4 := ![2015309610000000,2013095160000000,2013833310000000,2014571460000000]

def plan_k12_n04_007 : MidPlan 4 4 := (.node 0 1 (.node 1 3 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k12_n04_007 : ∀ i, ∑ j, z_k12_n04_007 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n04_007 : normalized (scaleRows 100000 z_k12_n04_007) :=
  normalized_of_rows (by decide) rows_k12_n04_007

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_007 : a_k12_n04_007 = fun i => ExtD.bitHeight 12 383 0 3 100000 (z_k12_n04_007 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_007 : wideNumer (10^18) plan_k12_n04_007 100000 z_k12_n04_007 a_k12_n04_007 = some 617236679806154963444651529960316672840656000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_007 : Chopped (scaleRows 100000 z_k12_n04_007) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 0 3 100000 (z_k12_n04_007 i))) ((617236679806154963444651529960316672840656000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k12_n04_007]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_007

theorem price_k12_n04_007 (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_007)).det = (-1737397900000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k12_n04_007) * (normVol 3 * ((617236679806154963444651529960316672840656000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (1010080702:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_007 hdet (by decide +kernel)

theorem sheet_k12_n04_007 (hf : FiniteKK 12 3) {D_k12_n04_007 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_007)
    (hasc : D_k12_n04_007 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_007, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 0 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_007)).det = (-1737397900000:ℤ) / (100000^4:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n04_007) ∩ D_k12_n04_007) ≤ (1010080702:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_007 100000 z_k12_n04_007 (fun i => ExtD.bitHeight 12 383 0 3 100000 (z_k12_n04_007 i)) = some 617236679806154963444651529960316672840656000000000000000 := by
    rw [←height_k12_n04_007]
    exact evaluate_k12_n04_007
  have htracks : tracks 12 D_k12_n04_007 (scaleRows 100000 z_k12_n04_007) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 0 3 100000 (z_k12_n04_007 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 0) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k12_n04_007) (D := D_k12_n04_007)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_007 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 617236679806154963444651529960316672840656000000000000000) (A := fun i => ExtD.bitHeight 12 383 0 3 100000 (z_k12_n04_007 i)) (Z := z_k12_n04_007) (D := D_k12_n04_007) (t := plan_k12_n04_007)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_007 htracks
  exact hp.trans (price_k12_n04_007 hdet)

#print axioms rows_k12_n04_007

#print axioms normalized_k12_n04_007

#print axioms height_k12_n04_007

#print axioms evaluate_k12_n04_007

#print axioms chopped_k12_n04_007

#print axioms price_k12_n04_007

#print axioms sheet_k12_n04_007

def z_k12_n04_008 : intRows 4 := ![![27772,43057,43057,86114],![41082,43057,43057,72804],![41082,41600,44514,72804],![41082,41600,41600,75718]]

def a_k12_n04_008 : digs 4 := ![637295220000000,599361720000000,599361720000000,607666620000000]

def plan_k12_n04_008 : MidPlan 4 4 := (.node 0 2 (.node 0 1 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k12_n04_008 : ∀ i, ∑ j, z_k12_n04_008 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n04_008 : normalized (scaleRows 200000 z_k12_n04_008) :=
  normalized_of_rows (by decide) rows_k12_n04_008

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_008 : a_k12_n04_008 = fun i => ExtD.bitHeight 12 383 1 3 200000 (z_k12_n04_008 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_008 : wideNumer (10^18) plan_k12_n04_008 200000 z_k12_n04_008 a_k12_n04_008 = some 69944335554641752085451193653669969718320000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_008 : Chopped (scaleRows 200000 z_k12_n04_008) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 1 3 200000 (z_k12_n04_008 i))) ((69944335554641752085451193653669969718320000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k12_n04_008]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_008

theorem price_k12_n04_008 (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_008)).det = (-11302048076000000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k12_n04_008) * (normVol 3 * ((69944335554641752085451193653669969718320000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (11634153247:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_008 hdet (by decide +kernel)

theorem sheet_k12_n04_008 (hf : FiniteKK 12 3) {D_k12_n04_008 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_008)
    (hasc : D_k12_n04_008 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_008, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_008)).det = (-11302048076000000:ℤ) / (200000^4:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n04_008) ∩ D_k12_n04_008) ≤ (11634153247:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_008 200000 z_k12_n04_008 (fun i => ExtD.bitHeight 12 383 1 3 200000 (z_k12_n04_008 i)) = some 69944335554641752085451193653669969718320000000000000000 := by
    rw [←height_k12_n04_008]
    exact evaluate_k12_n04_008
  have htracks : tracks 12 D_k12_n04_008 (scaleRows 200000 z_k12_n04_008) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 1 3 200000 (z_k12_n04_008 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k12_n04_008) (D := D_k12_n04_008)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_008 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 69944335554641752085451193653669969718320000000000000000) (A := fun i => ExtD.bitHeight 12 383 1 3 200000 (z_k12_n04_008 i)) (Z := z_k12_n04_008) (D := D_k12_n04_008) (t := plan_k12_n04_008)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_008 htracks
  exact hp.trans (price_k12_n04_008 hdet)

#print axioms rows_k12_n04_008

#print axioms normalized_k12_n04_008

#print axioms height_k12_n04_008

#print axioms evaluate_k12_n04_008

#print axioms chopped_k12_n04_008

#print axioms price_k12_n04_008

#print axioms sheet_k12_n04_008

def z_k12_n04_009 : intRows 4 := ![![27772,43057,43057,86114],![41082,41600,44514,72804],![41082,41600,41600,75718],![30686,41600,41600,86114]]

def a_k12_n04_009 : digs 4 := ![637295220000000,599361720000000,607666620000000,637295220000000]

def plan_k12_n04_009 : MidPlan 4 4 := (.node 0 1 (.node 1 3 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k12_n04_009 : ∀ i, ∑ j, z_k12_n04_009 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n04_009 : normalized (scaleRows 200000 z_k12_n04_009) :=
  normalized_of_rows (by decide) rows_k12_n04_009

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_009 : a_k12_n04_009 = fun i => ExtD.bitHeight 12 383 1 3 200000 (z_k12_n04_009 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_009 : wideNumer (10^18) plan_k12_n04_009 200000 z_k12_n04_009 a_k12_n04_009 = some 87399494486872017814047358456235024743296000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_009 : Chopped (scaleRows 200000 z_k12_n04_009) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 1 3 200000 (z_k12_n04_009 i))) ((87399494486872017814047358456235024743296000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k12_n04_009]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_009

theorem price_k12_n04_009 (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_009)).det = (8827655281600000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k12_n04_009) * (normVol 3 * ((87399494486872017814047358456235024743296000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (11354796815:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_009 hdet (by decide +kernel)

theorem sheet_k12_n04_009 (hf : FiniteKK 12 3) {D_k12_n04_009 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_009)
    (hasc : D_k12_n04_009 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_009, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_009)).det = (8827655281600000:ℤ) / (200000^4:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n04_009) ∩ D_k12_n04_009) ≤ (11354796815:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_009 200000 z_k12_n04_009 (fun i => ExtD.bitHeight 12 383 1 3 200000 (z_k12_n04_009 i)) = some 87399494486872017814047358456235024743296000000000000000 := by
    rw [←height_k12_n04_009]
    exact evaluate_k12_n04_009
  have htracks : tracks 12 D_k12_n04_009 (scaleRows 200000 z_k12_n04_009) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 1 3 200000 (z_k12_n04_009 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k12_n04_009) (D := D_k12_n04_009)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_009 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 87399494486872017814047358456235024743296000000000000000) (A := fun i => ExtD.bitHeight 12 383 1 3 200000 (z_k12_n04_009 i)) (Z := z_k12_n04_009) (D := D_k12_n04_009) (t := plan_k12_n04_009)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_009 htracks
  exact hp.trans (price_k12_n04_009 hdet)

#print axioms rows_k12_n04_009

#print axioms normalized_k12_n04_009

#print axioms height_k12_n04_009

#print axioms evaluate_k12_n04_009

#print axioms chopped_k12_n04_009

#print axioms price_k12_n04_009

#print axioms sheet_k12_n04_009

def z_k12_n04_010 : intRows 4 := ![![27772,43057,43057,86114],![41082,41600,44514,72804],![27772,41600,44514,86114],![30686,41600,41600,86114]]

def a_k12_n04_010 : digs 4 := ![637295220000000,599361720000000,637295220000000,637295220000000]

def plan_k12_n04_010 : MidPlan 4 4 := (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k12_n04_010 : ∀ i, ∑ j, z_k12_n04_010 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n04_010 : normalized (scaleRows 200000 z_k12_n04_010) :=
  normalized_of_rows (by decide) rows_k12_n04_010

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_010 : a_k12_n04_010 = fun i => ExtD.bitHeight 12 383 1 3 200000 (z_k12_n04_010 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_010 : wideNumer (10^18) plan_k12_n04_010 200000 z_k12_n04_010 a_k12_n04_010 = some 114223267892065177450556296556821623812736000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_010 : Chopped (scaleRows 200000 z_k12_n04_010) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 1 3 200000 (z_k12_n04_010 i))) ((114223267892065177450556296556821623812736000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k12_n04_010]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_010

theorem price_k12_n04_010 (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_010)).det = (-11302048076000000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k12_n04_010) * (normVol 3 * ((114223267892065177450556296556821623812736000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (18999265523:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_010 hdet (by decide +kernel)

theorem sheet_k12_n04_010 (hf : FiniteKK 12 3) {D_k12_n04_010 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_010)
    (hasc : D_k12_n04_010 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_010, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_010)).det = (-11302048076000000:ℤ) / (200000^4:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n04_010) ∩ D_k12_n04_010) ≤ (18999265523:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_010 200000 z_k12_n04_010 (fun i => ExtD.bitHeight 12 383 1 3 200000 (z_k12_n04_010 i)) = some 114223267892065177450556296556821623812736000000000000000 := by
    rw [←height_k12_n04_010]
    exact evaluate_k12_n04_010
  have htracks : tracks 12 D_k12_n04_010 (scaleRows 200000 z_k12_n04_010) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 1 3 200000 (z_k12_n04_010 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k12_n04_010) (D := D_k12_n04_010)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_010 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 114223267892065177450556296556821623812736000000000000000) (A := fun i => ExtD.bitHeight 12 383 1 3 200000 (z_k12_n04_010 i)) (Z := z_k12_n04_010) (D := D_k12_n04_010) (t := plan_k12_n04_010)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_010 htracks
  exact hp.trans (price_k12_n04_010 hdet)

#print axioms rows_k12_n04_010

#print axioms normalized_k12_n04_010

#print axioms height_k12_n04_010

#print axioms evaluate_k12_n04_010

#print axioms chopped_k12_n04_010

#print axioms price_k12_n04_010

#print axioms sheet_k12_n04_010

def z_k12_n04_011 : intRows 4 := ![![20541,20541,22516,36402],![20541,20800,22257,36402],![20541,20800,20800,37859],![15343,20800,20800,43057]]

def a_k12_n04_011 : digs 4 := ![299680860000000,299680860000000,303833310000000,318647610000000]

def plan_k12_n04_011 : MidPlan 4 4 := (.node 0 3 (.node 1 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k12_n04_011 : ∀ i, ∑ j, z_k12_n04_011 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n04_011 : normalized (scaleRows 100000 z_k12_n04_011) :=
  normalized_of_rows (by decide) rows_k12_n04_011

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_011 : a_k12_n04_011 = fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_011 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_011 : wideNumer (10^18) plan_k12_n04_011 100000 z_k12_n04_011 a_k12_n04_011 = some 16678448329190655867596432446071361012668000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_011 : Chopped (scaleRows 100000 z_k12_n04_011) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_011 i))) ((16678448329190655867596432446071361012668000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k12_n04_011]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_011

theorem price_k12_n04_011 (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_011)).det = (-196153287400000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k12_n04_011) * (normVol 3 * ((16678448329190655867596432446071361012668000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (3081458263:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_011 hdet (by decide +kernel)

theorem sheet_k12_n04_011 (hf : FiniteKK 12 3) {D_k12_n04_011 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_011)
    (hasc : D_k12_n04_011 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_011, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_011)).det = (-196153287400000:ℤ) / (100000^4:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n04_011) ∩ D_k12_n04_011) ≤ (3081458263:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_011 100000 z_k12_n04_011 (fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_011 i)) = some 16678448329190655867596432446071361012668000000000000000 := by
    rw [←height_k12_n04_011]
    exact evaluate_k12_n04_011
  have htracks : tracks 12 D_k12_n04_011 (scaleRows 100000 z_k12_n04_011) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_011 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k12_n04_011) (D := D_k12_n04_011)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_011 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 16678448329190655867596432446071361012668000000000000000) (A := fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_011 i)) (Z := z_k12_n04_011) (D := D_k12_n04_011) (t := plan_k12_n04_011)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_011 htracks
  exact hp.trans (price_k12_n04_011 hdet)

#print axioms rows_k12_n04_011

#print axioms normalized_k12_n04_011

#print axioms height_k12_n04_011

#print axioms evaluate_k12_n04_011

#print axioms chopped_k12_n04_011

#print axioms price_k12_n04_011

#print axioms sheet_k12_n04_011

def z_k12_n04_012 : intRows 4 := ![![20541,20541,22516,36402],![20541,20800,22257,36402],![13886,20800,22257,43057],![15343,20800,20800,43057]]

def a_k12_n04_012 : digs 4 := ![299680860000000,299680860000000,318647610000000,318647610000000]

def plan_k12_n04_012 : MidPlan 4 4 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k12_n04_012 : ∀ i, ∑ j, z_k12_n04_012 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n04_012 : normalized (scaleRows 100000 z_k12_n04_012) :=
  normalized_of_rows (by decide) rows_k12_n04_012

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_012 : a_k12_n04_012 = fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_012 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_012 : wideNumer (10^18) plan_k12_n04_012 100000 z_k12_n04_012 a_k12_n04_012 = some 21726483574114393513006638334276955257776000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_012 : Chopped (scaleRows 100000 z_k12_n04_012) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_012 i))) ((21726483574114393513006638334276955257776000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k12_n04_012]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_012

theorem price_k12_n04_012 (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_012)).det = (251135076500000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k12_n04_012) * (normVol 3 * ((21726483574114393513006638334276955257776000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (5139275176:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_012 hdet (by decide +kernel)

theorem sheet_k12_n04_012 (hf : FiniteKK 12 3) {D_k12_n04_012 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_012)
    (hasc : D_k12_n04_012 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_012, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_012)).det = (251135076500000:ℤ) / (100000^4:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n04_012) ∩ D_k12_n04_012) ≤ (5139275176:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_012 100000 z_k12_n04_012 (fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_012 i)) = some 21726483574114393513006638334276955257776000000000000000 := by
    rw [←height_k12_n04_012]
    exact evaluate_k12_n04_012
  have htracks : tracks 12 D_k12_n04_012 (scaleRows 100000 z_k12_n04_012) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_012 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k12_n04_012) (D := D_k12_n04_012)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_012 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 21726483574114393513006638334276955257776000000000000000) (A := fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_012 i)) (Z := z_k12_n04_012) (D := D_k12_n04_012) (t := plan_k12_n04_012)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_012 htracks
  exact hp.trans (price_k12_n04_012 hdet)

#print axioms rows_k12_n04_012

#print axioms normalized_k12_n04_012

#print axioms height_k12_n04_012

#print axioms evaluate_k12_n04_012

#print axioms chopped_k12_n04_012

#print axioms price_k12_n04_012

#print axioms sheet_k12_n04_012

def z_k12_n04_013 : intRows 4 := ![![20541,20541,22516,36402],![13886,20541,22516,43057],![13886,20800,22257,43057],![15343,20800,20800,43057]]

def a_k12_n04_013 : digs 4 := ![299680860000000,318647610000000,318647610000000,318647610000000]

def plan_k12_n04_013 : MidPlan 4 4 := (.node 0 2 (.node 0 1 (.node 0 2 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k12_n04_013 : ∀ i, ∑ j, z_k12_n04_013 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n04_013 : normalized (scaleRows 100000 z_k12_n04_013) :=
  normalized_of_rows (by decide) rows_k12_n04_013

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_013 : a_k12_n04_013 = fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_013 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_013 : wideNumer (10^18) plan_k12_n04_013 100000 z_k12_n04_013 a_k12_n04_013 = some 29050782588027281713909766165988355065060000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_013 : Chopped (scaleRows 100000 z_k12_n04_013) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_013 i))) ((29050782588027281713909766165988355065060000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k12_n04_013]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_013

theorem price_k12_n04_013 (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_013)).det = (-251135076500000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k12_n04_013) * (normVol 3 * ((29050782588027281713909766165988355065060000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (6871796133:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_013 hdet (by decide +kernel)

theorem sheet_k12_n04_013 (hf : FiniteKK 12 3) {D_k12_n04_013 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_013)
    (hasc : D_k12_n04_013 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_013, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_013)).det = (-251135076500000:ℤ) / (100000^4:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n04_013) ∩ D_k12_n04_013) ≤ (6871796133:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_013 100000 z_k12_n04_013 (fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_013 i)) = some 29050782588027281713909766165988355065060000000000000000 := by
    rw [←height_k12_n04_013]
    exact evaluate_k12_n04_013
  have htracks : tracks 12 D_k12_n04_013 (scaleRows 100000 z_k12_n04_013) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_013 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k12_n04_013) (D := D_k12_n04_013)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_013 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 29050782588027281713909766165988355065060000000000000000) (A := fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_013 i)) (Z := z_k12_n04_013) (D := D_k12_n04_013) (t := plan_k12_n04_013)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_013 htracks
  exact hp.trans (price_k12_n04_013 hdet)

#print axioms rows_k12_n04_013

#print axioms normalized_k12_n04_013

#print axioms height_k12_n04_013

#print axioms evaluate_k12_n04_013

#print axioms chopped_k12_n04_013

#print axioms price_k12_n04_013

#print axioms sheet_k12_n04_013

def z_k12_n04_014 : intRows 4 := ![![20541,20541,22516,36402],![13886,20541,22516,43057],![15343,20800,20800,43057],![15602,20541,20800,43057]]

def a_k12_n04_014 : digs 4 := ![299680860000000,318647610000000,318647610000000,318647610000000]

def plan_k12_n04_014 : MidPlan 4 4 := (.node 0 1 (.node 0 1 (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 0 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k12_n04_014 : ∀ i, ∑ j, z_k12_n04_014 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n04_014 : normalized (scaleRows 100000 z_k12_n04_014) :=
  normalized_of_rows (by decide) rows_k12_n04_014

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_014 : a_k12_n04_014 = fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_014 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_014 : wideNumer (10^18) plan_k12_n04_014 100000 z_k12_n04_014 a_k12_n04_014 = some 27411190257798237172238330815736271100260000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_014 : Chopped (scaleRows 100000 z_k12_n04_014) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_014 i))) ((27411190257798237172238330815736271100260000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k12_n04_014]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_014

theorem price_k12_n04_014 (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_014)).det = (-295777482000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k12_n04_014) * (normVol 3 * ((27411190257798237172238330815736271100260000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (7636565063:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_014 hdet (by decide +kernel)

theorem sheet_k12_n04_014 (hf : FiniteKK 12 3) {D_k12_n04_014 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_014)
    (hasc : D_k12_n04_014 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_014, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_014)).det = (-295777482000000:ℤ) / (100000^4:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n04_014) ∩ D_k12_n04_014) ≤ (7636565063:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_014 100000 z_k12_n04_014 (fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_014 i)) = some 27411190257798237172238330815736271100260000000000000000 := by
    rw [←height_k12_n04_014]
    exact evaluate_k12_n04_014
  have htracks : tracks 12 D_k12_n04_014 (scaleRows 100000 z_k12_n04_014) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_014 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k12_n04_014) (D := D_k12_n04_014)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_014 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 27411190257798237172238330815736271100260000000000000000) (A := fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_014 i)) (Z := z_k12_n04_014) (D := D_k12_n04_014) (t := plan_k12_n04_014)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_014 htracks
  exact hp.trans (price_k12_n04_014 hdet)

#print axioms rows_k12_n04_014

#print axioms normalized_k12_n04_014

#print axioms height_k12_n04_014

#print axioms evaluate_k12_n04_014

#print axioms chopped_k12_n04_014

#print axioms price_k12_n04_014

#print axioms sheet_k12_n04_014

def z_k12_n04_015 : intRows 4 := ![![20541,20541,22516,36402],![20541,20800,20800,37859],![15343,20800,20800,43057],![15602,20541,20800,43057]]

def a_k12_n04_015 : digs 4 := ![299680860000000,303833310000000,318647610000000,318647610000000]

def plan_k12_n04_015 : MidPlan 4 4 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k12_n04_015 : ∀ i, ∑ j, z_k12_n04_015 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n04_015 : normalized (scaleRows 100000 z_k12_n04_015) :=
  normalized_of_rows (by decide) rows_k12_n04_015

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_015 : a_k12_n04_015 = fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_015 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_015 : wideNumer (10^18) plan_k12_n04_015 100000 z_k12_n04_015 a_k12_n04_015 = some 20864538724568534343940377202771345081776000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_015 : Chopped (scaleRows 100000 z_k12_n04_015) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_015 i))) ((20864538724568534343940377202771345081776000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k12_n04_015]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_015

theorem price_k12_n04_015 (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_015)).det = (231021991200000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k12_n04_015) * (normVol 3 * ((20864538724568534343940377202771345081776000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (4540118260:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_015 hdet (by decide +kernel)

theorem sheet_k12_n04_015 (hf : FiniteKK 12 3) {D_k12_n04_015 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_015)
    (hasc : D_k12_n04_015 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_015, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_015)).det = (231021991200000:ℤ) / (100000^4:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n04_015) ∩ D_k12_n04_015) ≤ (4540118260:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_015 100000 z_k12_n04_015 (fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_015 i)) = some 20864538724568534343940377202771345081776000000000000000 := by
    rw [←height_k12_n04_015]
    exact evaluate_k12_n04_015
  have htracks : tracks 12 D_k12_n04_015 (scaleRows 100000 z_k12_n04_015) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_015 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k12_n04_015) (D := D_k12_n04_015)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_015 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 20864538724568534343940377202771345081776000000000000000) (A := fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_015 i)) (Z := z_k12_n04_015) (D := D_k12_n04_015) (t := plan_k12_n04_015)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_015 htracks
  exact hp.trans (price_k12_n04_015 hdet)

#print axioms rows_k12_n04_015

#print axioms normalized_k12_n04_015

#print axioms height_k12_n04_015

#print axioms evaluate_k12_n04_015

#print axioms chopped_k12_n04_015

#print axioms price_k12_n04_015

#print axioms sheet_k12_n04_015

def z_k12_n04_016 : intRows 4 := ![![20541,20541,22516,36402],![20541,20800,20800,37859],![20541,20541,20800,38118],![15602,20541,20800,43057]]

def a_k12_n04_016 : digs 4 := ![299680860000000,303833310000000,304571460000000,318647610000000]

def plan_k12_n04_016 : MidPlan 4 4 := (.node 0 3 (.node 1 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k12_n04_016 : ∀ i, ∑ j, z_k12_n04_016 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n04_016 : normalized (scaleRows 100000 z_k12_n04_016) :=
  normalized_of_rows (by decide) rows_k12_n04_016

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_016 : a_k12_n04_016 = fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_016 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_016 : wideNumer (10^18) plan_k12_n04_016 100000 z_k12_n04_016 a_k12_n04_016 = some 17040672835339367646165877190697527703072000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_016 : Chopped (scaleRows 100000 z_k12_n04_016) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_016 i))) ((17040672835339367646165877190697527703072000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k12_n04_016]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_016

theorem price_k12_n04_016 (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_016)).det = (-219510891600000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k12_n04_016) * (normVol 3 * ((17040672835339367646165877190697527703072000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (3523285749:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_016 hdet (by decide +kernel)

theorem sheet_k12_n04_016 (hf : FiniteKK 12 3) {D_k12_n04_016 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_016)
    (hasc : D_k12_n04_016 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_016, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_016)).det = (-219510891600000:ℤ) / (100000^4:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n04_016) ∩ D_k12_n04_016) ≤ (3523285749:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_016 100000 z_k12_n04_016 (fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_016 i)) = some 17040672835339367646165877190697527703072000000000000000 := by
    rw [←height_k12_n04_016]
    exact evaluate_k12_n04_016
  have htracks : tracks 12 D_k12_n04_016 (scaleRows 100000 z_k12_n04_016) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_016 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k12_n04_016) (D := D_k12_n04_016)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_016 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 17040672835339367646165877190697527703072000000000000000) (A := fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_016 i)) (Z := z_k12_n04_016) (D := D_k12_n04_016) (t := plan_k12_n04_016)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_016 htracks
  exact hp.trans (price_k12_n04_016 hdet)

#print axioms rows_k12_n04_016

#print axioms normalized_k12_n04_016

#print axioms height_k12_n04_016

#print axioms evaluate_k12_n04_016

#print axioms chopped_k12_n04_016

#print axioms price_k12_n04_016

#print axioms sheet_k12_n04_016

def z_k12_n04_017 : intRows 4 := ![![20541,20541,20541,38377],![15861,20541,20541,43057],![15343,20800,20800,43057],![15602,20541,20800,43057]]

def a_k12_n04_017 : digs 4 := ![305309610000000,318647610000000,318647610000000,318647610000000]

def plan_k12_n04_017 : MidPlan 4 4 := (.node 0 2 (.node 0 2 (.node 0 2 (.node 0 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 0 1 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k12_n04_017 : ∀ i, ∑ j, z_k12_n04_017 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n04_017 : normalized (scaleRows 100000 z_k12_n04_017) :=
  normalized_of_rows (by decide) rows_k12_n04_017

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_017 : a_k12_n04_017 = fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_017 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_017 : wideNumer (10^18) plan_k12_n04_017 100000 z_k12_n04_017 a_k12_n04_017 = some 26289976039372404638113799056626123725376000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_017 : Chopped (scaleRows 100000 z_k12_n04_017) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_017 i))) ((26289976039372404638113799056626123725376000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k12_n04_017]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_017

theorem price_k12_n04_017 (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_017)).det = (31393908000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k12_n04_017) * (normVol 3 * ((26289976039372404638113799056626123725376000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (777393002:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_017 hdet (by decide +kernel)

theorem sheet_k12_n04_017 (hf : FiniteKK 12 3) {D_k12_n04_017 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_017)
    (hasc : D_k12_n04_017 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_017, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_017)).det = (31393908000000:ℤ) / (100000^4:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n04_017) ∩ D_k12_n04_017) ≤ (777393002:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_017 100000 z_k12_n04_017 (fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_017 i)) = some 26289976039372404638113799056626123725376000000000000000 := by
    rw [←height_k12_n04_017]
    exact evaluate_k12_n04_017
  have htracks : tracks 12 D_k12_n04_017 (scaleRows 100000 z_k12_n04_017) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_017 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k12_n04_017) (D := D_k12_n04_017)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_017 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 26289976039372404638113799056626123725376000000000000000) (A := fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_017 i)) (Z := z_k12_n04_017) (D := D_k12_n04_017) (t := plan_k12_n04_017)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_017 htracks
  exact hp.trans (price_k12_n04_017 hdet)

#print axioms rows_k12_n04_017

#print axioms normalized_k12_n04_017

#print axioms height_k12_n04_017

#print axioms evaluate_k12_n04_017

#print axioms chopped_k12_n04_017

#print axioms price_k12_n04_017

#print axioms sheet_k12_n04_017

def z_k12_n04_018 : intRows 4 := ![![20541,20541,20541,38377],![20541,20800,20800,37859],![15343,20800,20800,43057],![15602,20541,20800,43057]]

def a_k12_n04_018 : digs 4 := ![305309610000000,303833310000000,318647610000000,318647610000000]

def plan_k12_n04_018 : MidPlan 4 4 := (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 1 3 (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf))))

theorem rows_k12_n04_018 : ∀ i, ∑ j, z_k12_n04_018 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n04_018 : normalized (scaleRows 100000 z_k12_n04_018) :=
  normalized_of_rows (by decide) rows_k12_n04_018

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_018 : a_k12_n04_018 = fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_018 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_018 : wideNumer (10^18) plan_k12_n04_018 100000 z_k12_n04_018 a_k12_n04_018 = some 21359522982712987946592689542694327494080000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_018 : Chopped (scaleRows 100000 z_k12_n04_018) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_018 i))) ((21359522982712987946592689542694327494080000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k12_n04_018]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_018

theorem price_k12_n04_018 (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_018)).det = (-34868703800000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k12_n04_018) * (normVol 3 * ((21359522982712987946592689542694327494080000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (701507644:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_018 hdet (by decide +kernel)

theorem sheet_k12_n04_018 (hf : FiniteKK 12 3) {D_k12_n04_018 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_018)
    (hasc : D_k12_n04_018 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_018, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_018)).det = (-34868703800000:ℤ) / (100000^4:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n04_018) ∩ D_k12_n04_018) ≤ (701507644:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_018 100000 z_k12_n04_018 (fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_018 i)) = some 21359522982712987946592689542694327494080000000000000000 := by
    rw [←height_k12_n04_018]
    exact evaluate_k12_n04_018
  have htracks : tracks 12 D_k12_n04_018 (scaleRows 100000 z_k12_n04_018) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_018 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k12_n04_018) (D := D_k12_n04_018)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_018 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 21359522982712987946592689542694327494080000000000000000) (A := fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_018 i)) (Z := z_k12_n04_018) (D := D_k12_n04_018) (t := plan_k12_n04_018)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_018 htracks
  exact hp.trans (price_k12_n04_018 hdet)

#print axioms rows_k12_n04_018

#print axioms normalized_k12_n04_018

#print axioms height_k12_n04_018

#print axioms evaluate_k12_n04_018

#print axioms chopped_k12_n04_018

#print axioms price_k12_n04_018

#print axioms sheet_k12_n04_018

def z_k12_n04_019 : intRows 4 := ![![20541,20541,20541,38377],![20541,20800,20800,37859],![20541,20541,20800,38118],![15602,20541,20800,43057]]

def a_k12_n04_019 : digs 4 := ![305309610000000,303833310000000,304571460000000,318647610000000]

def plan_k12_n04_019 : MidPlan 4 4 := (.node 1 3 (.node 2 3 (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 2 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf))) (.node 1 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf))))

theorem rows_k12_n04_019 : ∀ i, ∑ j, z_k12_n04_019 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n04_019 : normalized (scaleRows 100000 z_k12_n04_019) :=
  normalized_of_rows (by decide) rows_k12_n04_019

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_019 : a_k12_n04_019 = fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_019 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_019 : wideNumer (10^18) plan_k12_n04_019 100000 z_k12_n04_019 a_k12_n04_019 = some 17461900454881520213647419533545873631772000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_019 : Chopped (scaleRows 100000 z_k12_n04_019) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_019 i))) ((17461900454881520213647419533545873631772000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k12_n04_019]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_019

theorem price_k12_n04_019 (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_019)).det = (33131305900000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k12_n04_019) * (normVol 3 * ((17461900454881520213647419533545873631772000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (544922973:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_019 hdet (by decide +kernel)

theorem sheet_k12_n04_019 (hf : FiniteKK 12 3) {D_k12_n04_019 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_019)
    (hasc : D_k12_n04_019 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_019, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_019)).det = (33131305900000:ℤ) / (100000^4:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n04_019) ∩ D_k12_n04_019) ≤ (544922973:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_019 100000 z_k12_n04_019 (fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_019 i)) = some 17461900454881520213647419533545873631772000000000000000 := by
    rw [←height_k12_n04_019]
    exact evaluate_k12_n04_019
  have htracks : tracks 12 D_k12_n04_019 (scaleRows 100000 z_k12_n04_019) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_019 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k12_n04_019) (D := D_k12_n04_019)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_019 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 17461900454881520213647419533545873631772000000000000000) (A := fun i => ExtD.bitHeight 12 383 1 3 100000 (z_k12_n04_019 i)) (Z := z_k12_n04_019) (D := D_k12_n04_019) (t := plan_k12_n04_019)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_019 htracks
  exact hp.trans (price_k12_n04_019 hdet)

#print axioms rows_k12_n04_019

#print axioms normalized_k12_n04_019

#print axioms height_k12_n04_019

#print axioms evaluate_k12_n04_019

#print axioms chopped_k12_n04_019

#print axioms price_k12_n04_019

#print axioms sheet_k12_n04_019

def z_k12_n04_020 : intRows 4 := ![![27772,27772,58342,86114],![33802,33802,52312,80084],![27772,33802,52312,86114],![30787,30787,52312,86114]]

def a_k12_n04_020 : digs 4 := ![-969276480000000,-1020290280000000,-1003104780000000,-1003104780000000]

def plan_k12_n04_020 : MidPlan 4 4 := (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k12_n04_020 : ∀ i, ∑ j, z_k12_n04_020 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n04_020 : normalized (scaleRows 200000 z_k12_n04_020) :=
  normalized_of_rows (by decide) rows_k12_n04_020

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_020 : a_k12_n04_020 = fun i => ExtD.bitHeight 12 383 2 2 200000 (z_k12_n04_020 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_020 : wideNumer (10^18) plan_k12_n04_020 200000 z_k12_n04_020 a_k12_n04_020 = some 813278759136460119587507701964847337332288000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_020 : Chopped (scaleRows 200000 z_k12_n04_020) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 2 2 200000 (z_k12_n04_020 i))) ((813278759136460119587507701964847337332288000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k12_n04_020]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_020

theorem price_k12_n04_020 (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_020)).det = (21925622700000000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k12_n04_020) * (normVol 3 * ((813278759136460119587507701964847337332288000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (262431792606:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_020 hdet (by decide +kernel)

theorem sheet_k12_n04_020 (hf : FiniteKK 12 3) {D_k12_n04_020 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_020)
    (hasc : D_k12_n04_020 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_020, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 2))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_020)).det = (21925622700000000:ℤ) / (200000^4:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n04_020) ∩ D_k12_n04_020) ≤ (262431792606:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_020 200000 z_k12_n04_020 (fun i => ExtD.bitHeight 12 383 2 2 200000 (z_k12_n04_020 i)) = some 813278759136460119587507701964847337332288000000000000000 := by
    rw [←height_k12_n04_020]
    exact evaluate_k12_n04_020
  have htracks : tracks 12 D_k12_n04_020 (scaleRows 200000 z_k12_n04_020) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 2 2 200000 (z_k12_n04_020 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 2) (r := 2)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k12_n04_020) (D := D_k12_n04_020)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_020 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 813278759136460119587507701964847337332288000000000000000) (A := fun i => ExtD.bitHeight 12 383 2 2 200000 (z_k12_n04_020 i)) (Z := z_k12_n04_020) (D := D_k12_n04_020) (t := plan_k12_n04_020)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_020 htracks
  exact hp.trans (price_k12_n04_020 hdet)

#print axioms rows_k12_n04_020

#print axioms normalized_k12_n04_020

#print axioms height_k12_n04_020

#print axioms evaluate_k12_n04_020

#print axioms chopped_k12_n04_020

#print axioms price_k12_n04_020

#print axioms sheet_k12_n04_020

def z_k12_n04_021 : intRows 4 := ![![41082,41082,45032,72804],![41082,41082,41600,76236],![31204,41082,41600,86114],![36143,36143,41600,86114]]

def a_k12_n04_021 : digs 4 := ![574161720000000,583942920000000,612095220000000,612095220000000]

def plan_k12_n04_021 : MidPlan 4 4 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k12_n04_021 : ∀ i, ∑ j, z_k12_n04_021 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n04_021 : normalized (scaleRows 200000 z_k12_n04_021) :=
  normalized_of_rows (by decide) rows_k12_n04_021

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_021 : a_k12_n04_021 = fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_021 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_021 : wideNumer (10^18) plan_k12_n04_021 200000 z_k12_n04_021 a_k12_n04_021 = some 77107693576252849437814111468968171575040000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_021 : Chopped (scaleRows 200000 z_k12_n04_021) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_021 i))) ((77107693576252849437814111468968171575040000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k12_n04_021]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_021

theorem price_k12_n04_021 (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_021)).det = (33487700188800000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k12_n04_021) * (normVol 3 * ((77107693576252849437814111468968171575040000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (38002145508:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_021 hdet (by decide +kernel)

theorem sheet_k12_n04_021 (hf : FiniteKK 12 3) {D_k12_n04_021 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_021)
    (hasc : D_k12_n04_021 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_021, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_021)).det = (33487700188800000:ℤ) / (200000^4:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n04_021) ∩ D_k12_n04_021) ≤ (38002145508:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_021 200000 z_k12_n04_021 (fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_021 i)) = some 77107693576252849437814111468968171575040000000000000000 := by
    rw [←height_k12_n04_021]
    exact evaluate_k12_n04_021
  have htracks : tracks 12 D_k12_n04_021 (scaleRows 200000 z_k12_n04_021) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_021 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k12_n04_021) (D := D_k12_n04_021)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_021 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 77107693576252849437814111468968171575040000000000000000) (A := fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_021 i)) (Z := z_k12_n04_021) (D := D_k12_n04_021) (t := plan_k12_n04_021)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_021 htracks
  exact hp.trans (price_k12_n04_021 hdet)

#print axioms rows_k12_n04_021

#print axioms normalized_k12_n04_021

#print axioms height_k12_n04_021

#print axioms evaluate_k12_n04_021

#print axioms chopped_k12_n04_021

#print axioms price_k12_n04_021

#print axioms sheet_k12_n04_021

def z_k12_n04_022 : intRows 4 := ![![41082,41082,45032,72804],![27772,41082,45032,86114],![31204,41082,41600,86114],![36143,36143,41600,86114]]

def a_k12_n04_022 : digs 4 := ![574161720000000,612095220000000,612095220000000,612095220000000]

def plan_k12_n04_022 : MidPlan 4 4 := (.node 0 1 (.node 1 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k12_n04_022 : ∀ i, ∑ j, z_k12_n04_022 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n04_022 : normalized (scaleRows 200000 z_k12_n04_022) :=
  normalized_of_rows (by decide) rows_k12_n04_022

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_022 : a_k12_n04_022 = fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_022 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_022 : wideNumer (10^18) plan_k12_n04_022 200000 z_k12_n04_022 a_k12_n04_022 = some 100573691543102773349817286110562234745280000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_022 : Chopped (scaleRows 200000 z_k12_n04_022) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_022 i))) ((100573691543102773349817286110562234745280000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k12_n04_022]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_022

theorem price_k12_n04_022 (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_022)).det = (-45122624976000000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k12_n04_022) * (normVol 3 * ((100573691543102773349817286110562234745280000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (66788828903:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_022 hdet (by decide +kernel)

theorem sheet_k12_n04_022 (hf : FiniteKK 12 3) {D_k12_n04_022 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_022)
    (hasc : D_k12_n04_022 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_022, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_022)).det = (-45122624976000000:ℤ) / (200000^4:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n04_022) ∩ D_k12_n04_022) ≤ (66788828903:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_022 200000 z_k12_n04_022 (fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_022 i)) = some 100573691543102773349817286110562234745280000000000000000 := by
    rw [←height_k12_n04_022]
    exact evaluate_k12_n04_022
  have htracks : tracks 12 D_k12_n04_022 (scaleRows 200000 z_k12_n04_022) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_022 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k12_n04_022) (D := D_k12_n04_022)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_022 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 100573691543102773349817286110562234745280000000000000000) (A := fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_022 i)) (Z := z_k12_n04_022) (D := D_k12_n04_022) (t := plan_k12_n04_022)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_022 htracks
  exact hp.trans (price_k12_n04_022 hdet)

#print axioms rows_k12_n04_022

#print axioms normalized_k12_n04_022

#print axioms height_k12_n04_022

#print axioms evaluate_k12_n04_022

#print axioms chopped_k12_n04_022

#print axioms price_k12_n04_022

#print axioms sheet_k12_n04_022

def z_k12_n04_023 : intRows 4 := ![![41082,41082,45032,72804],![27772,41082,45032,86114],![36143,36143,41600,86114],![30787,30787,52312,86114]]

def a_k12_n04_023 : digs 4 := ![574161720000000,612095220000000,612095220000000,612095220000000]

def plan_k12_n04_023 : MidPlan 4 4 := (.node 0 3 (.node 2 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k12_n04_023 : ∀ i, ∑ j, z_k12_n04_023 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n04_023 : normalized (scaleRows 200000 z_k12_n04_023) :=
  normalized_of_rows (by decide) rows_k12_n04_023

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_023 : a_k12_n04_023 = fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_023 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_023 : wideNumer (10^18) plan_k12_n04_023 200000 z_k12_n04_023 a_k12_n04_023 = some 126026220734166465096756917321783620240704000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_023 : Chopped (scaleRows 200000 z_k12_n04_023) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_023 i))) ((126026220734166465096756917321783620240704000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k12_n04_023]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_023

theorem price_k12_n04_023 (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_023)).det = (-189769614320000000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k12_n04_023) * (normVol 3 * ((126026220734166465096756917321783620240704000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (351975689743:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_023 hdet (by decide +kernel)

theorem sheet_k12_n04_023 (hf : FiniteKK 12 3) {D_k12_n04_023 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_023)
    (hasc : D_k12_n04_023 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_023, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_023)).det = (-189769614320000000:ℤ) / (200000^4:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n04_023) ∩ D_k12_n04_023) ≤ (351975689743:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_023 200000 z_k12_n04_023 (fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_023 i)) = some 126026220734166465096756917321783620240704000000000000000 := by
    rw [←height_k12_n04_023]
    exact evaluate_k12_n04_023
  have htracks : tracks 12 D_k12_n04_023 (scaleRows 200000 z_k12_n04_023) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_023 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k12_n04_023) (D := D_k12_n04_023)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_023 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 126026220734166465096756917321783620240704000000000000000) (A := fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_023 i)) (Z := z_k12_n04_023) (D := D_k12_n04_023) (t := plan_k12_n04_023)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_023 htracks
  exact hp.trans (price_k12_n04_023 hdet)

#print axioms rows_k12_n04_023

#print axioms normalized_k12_n04_023

#print axioms height_k12_n04_023

#print axioms evaluate_k12_n04_023

#print axioms chopped_k12_n04_023

#print axioms price_k12_n04_023

#print axioms sheet_k12_n04_023

def z_k12_n04_024 : intRows 4 := ![![41082,41082,45032,72804],![27772,41082,45032,86114],![27772,33802,52312,86114],![30787,30787,52312,86114]]

def a_k12_n04_024 : digs 4 := ![574161720000000,612095220000000,612095220000000,612095220000000]

def plan_k12_n04_024 : MidPlan 4 4 := (.node 0 2 (.node 1 3 (.node 0 2 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k12_n04_024 : ∀ i, ∑ j, z_k12_n04_024 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n04_024 : normalized (scaleRows 200000 z_k12_n04_024) :=
  normalized_of_rows (by decide) rows_k12_n04_024

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_024 : a_k12_n04_024 = fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_024 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_024 : wideNumer (10^18) plan_k12_n04_024 200000 z_k12_n04_024 a_k12_n04_024 = some 161434343737592603699570799798896268991488000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_024 : Chopped (scaleRows 200000 z_k12_n04_024) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_024 i))) ((161434343737592603699570799798896268991488000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k12_n04_024]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_024

theorem price_k12_n04_024 (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_024)).det = (58428770400000000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k12_n04_024) * (normVol 3 * ((161434343737592603699570799798896268991488000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (138818632010:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_024 hdet (by decide +kernel)

theorem sheet_k12_n04_024 (hf : FiniteKK 12 3) {D_k12_n04_024 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_024)
    (hasc : D_k12_n04_024 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_024, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_024)).det = (58428770400000000:ℤ) / (200000^4:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n04_024) ∩ D_k12_n04_024) ≤ (138818632010:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_024 200000 z_k12_n04_024 (fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_024 i)) = some 161434343737592603699570799798896268991488000000000000000 := by
    rw [←height_k12_n04_024]
    exact evaluate_k12_n04_024
  have htracks : tracks 12 D_k12_n04_024 (scaleRows 200000 z_k12_n04_024) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_024 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k12_n04_024) (D := D_k12_n04_024)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_024 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 161434343737592603699570799798896268991488000000000000000) (A := fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_024 i)) (Z := z_k12_n04_024) (D := D_k12_n04_024) (t := plan_k12_n04_024)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_024 htracks
  exact hp.trans (price_k12_n04_024 hdet)

#print axioms rows_k12_n04_024

#print axioms normalized_k12_n04_024

#print axioms height_k12_n04_024

#print axioms evaluate_k12_n04_024

#print axioms chopped_k12_n04_024

#print axioms price_k12_n04_024

#print axioms sheet_k12_n04_024

def z_k12_n04_025 : intRows 4 := ![![41082,41082,45032,72804],![33802,33802,52312,80084],![27772,33802,52312,86114],![30787,30787,52312,86114]]

def a_k12_n04_025 : digs 4 := ![574161720000000,594909720000000,612095220000000,612095220000000]

def plan_k12_n04_025 : MidPlan 4 4 := (.node 0 2 (.node 0 2 (.node 1 2 (.node 0 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 0 1 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k12_n04_025 : ∀ i, ∑ j, z_k12_n04_025 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n04_025 : normalized (scaleRows 200000 z_k12_n04_025) :=
  normalized_of_rows (by decide) rows_k12_n04_025

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_025 : a_k12_n04_025 = fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_025 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_025 : wideNumer (10^18) plan_k12_n04_025 200000 z_k12_n04_025 a_k12_n04_025 = some 157890075764724288204140966173851836185200000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_025 : Chopped (scaleRows 200000 z_k12_n04_025) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_025 i))) ((157890075764724288204140966173851836185200000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k12_n04_025]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_025

theorem price_k12_n04_025 (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_025)).det = (-26470735200000000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k12_n04_025) * (normVol 3 * ((157890075764724288204140966173851836185200000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (61510026989:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_025 hdet (by decide +kernel)

theorem sheet_k12_n04_025 (hf : FiniteKK 12 3) {D_k12_n04_025 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_025)
    (hasc : D_k12_n04_025 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_025, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_025)).det = (-26470735200000000:ℤ) / (200000^4:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n04_025) ∩ D_k12_n04_025) ≤ (61510026989:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_025 200000 z_k12_n04_025 (fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_025 i)) = some 157890075764724288204140966173851836185200000000000000000 := by
    rw [←height_k12_n04_025]
    exact evaluate_k12_n04_025
  have htracks : tracks 12 D_k12_n04_025 (scaleRows 200000 z_k12_n04_025) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_025 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k12_n04_025) (D := D_k12_n04_025)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_025 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 157890075764724288204140966173851836185200000000000000000) (A := fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_025 i)) (Z := z_k12_n04_025) (D := D_k12_n04_025) (t := plan_k12_n04_025)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_025 htracks
  exact hp.trans (price_k12_n04_025 hdet)

#print axioms rows_k12_n04_025

#print axioms normalized_k12_n04_025

#print axioms height_k12_n04_025

#print axioms evaluate_k12_n04_025

#print axioms chopped_k12_n04_025

#print axioms price_k12_n04_025

#print axioms sheet_k12_n04_025

def z_k12_n04_026 : intRows 4 := ![![41082,41082,41082,76754],![31722,41082,41082,86114],![36402,36402,41082,86114],![36143,36143,41600,86114]]

def a_k12_n04_026 : digs 4 := ![585419220000000,612095220000000,612095220000000,612095220000000]

def plan_k12_n04_026 : MidPlan 4 4 := (.node 0 1 (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k12_n04_026 : ∀ i, ∑ j, z_k12_n04_026 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n04_026 : normalized (scaleRows 200000 z_k12_n04_026) :=
  normalized_of_rows (by decide) rows_k12_n04_026

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_026 : a_k12_n04_026 = fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_026 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_026 : wideNumer (10^18) plan_k12_n04_026 200000 z_k12_n04_026 a_k12_n04_026 = some 95993671422595801968959350670668929641472000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_026 : Chopped (scaleRows 200000 z_k12_n04_026) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_026 i))) ((95993671422595801968959350670668929641472000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k12_n04_026]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_026

theorem price_k12_n04_026 (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_026)).det = (-4538177280000000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k12_n04_026) * (normVol 3 * ((95993671422595801968959350670668929641472000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (6411344898:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_026 hdet (by decide +kernel)

theorem sheet_k12_n04_026 (hf : FiniteKK 12 3) {D_k12_n04_026 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_026)
    (hasc : D_k12_n04_026 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_026, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_026)).det = (-4538177280000000:ℤ) / (200000^4:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n04_026) ∩ D_k12_n04_026) ≤ (6411344898:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_026 200000 z_k12_n04_026 (fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_026 i)) = some 95993671422595801968959350670668929641472000000000000000 := by
    rw [←height_k12_n04_026]
    exact evaluate_k12_n04_026
  have htracks : tracks 12 D_k12_n04_026 (scaleRows 200000 z_k12_n04_026) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_026 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k12_n04_026) (D := D_k12_n04_026)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_026 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 95993671422595801968959350670668929641472000000000000000) (A := fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_026 i)) (Z := z_k12_n04_026) (D := D_k12_n04_026) (t := plan_k12_n04_026)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_026 htracks
  exact hp.trans (price_k12_n04_026 hdet)

#print axioms rows_k12_n04_026

#print axioms normalized_k12_n04_026

#print axioms height_k12_n04_026

#print axioms evaluate_k12_n04_026

#print axioms chopped_k12_n04_026

#print axioms price_k12_n04_026

#print axioms sheet_k12_n04_026

def z_k12_n04_027 : intRows 4 := ![![41082,41082,41082,76754],![31722,41082,41082,86114],![31204,41082,41600,86114],![36143,36143,41600,86114]]

def a_k12_n04_027 : digs 4 := ![585419220000000,612095220000000,612095220000000,612095220000000]

def plan_k12_n04_027 : MidPlan 4 4 := (.node 0 2 (.node 2 3 (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 1 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k12_n04_027 : ∀ i, ∑ j, z_k12_n04_027 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n04_027 : normalized (scaleRows 200000 z_k12_n04_027) :=
  normalized_of_rows (by decide) rows_k12_n04_027

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_027 : a_k12_n04_027 = fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_027 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_027 : wideNumer (10^18) plan_k12_n04_027 200000 z_k12_n04_027 a_k12_n04_027 = some 96501475484167176140474126690358444684288000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_027 : Chopped (scaleRows 200000 z_k12_n04_027) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_027 i))) ((96501475484167176140474126690358444684288000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k12_n04_027]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_027

theorem price_k12_n04_027 (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_027)).det = (4789328544000000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k12_n04_027) * (normVol 3 * ((96501475484167176140474126690358444684288000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (6801953597:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_027 hdet (by decide +kernel)

theorem sheet_k12_n04_027 (hf : FiniteKK 12 3) {D_k12_n04_027 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_027)
    (hasc : D_k12_n04_027 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_027, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_027)).det = (4789328544000000:ℤ) / (200000^4:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n04_027) ∩ D_k12_n04_027) ≤ (6801953597:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_027 200000 z_k12_n04_027 (fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_027 i)) = some 96501475484167176140474126690358444684288000000000000000 := by
    rw [←height_k12_n04_027]
    exact evaluate_k12_n04_027
  have htracks : tracks 12 D_k12_n04_027 (scaleRows 200000 z_k12_n04_027) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_027 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k12_n04_027) (D := D_k12_n04_027)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_027 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 96501475484167176140474126690358444684288000000000000000) (A := fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_027 i)) (Z := z_k12_n04_027) (D := D_k12_n04_027) (t := plan_k12_n04_027)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_027 htracks
  exact hp.trans (price_k12_n04_027 hdet)

#print axioms rows_k12_n04_027

#print axioms normalized_k12_n04_027

#print axioms height_k12_n04_027

#print axioms evaluate_k12_n04_027

#print axioms chopped_k12_n04_027

#print axioms price_k12_n04_027

#print axioms sheet_k12_n04_027

def z_k12_n04_028 : intRows 4 := ![![41082,41082,41082,76754],![41082,41082,41600,76236],![31204,41082,41600,86114],![36143,36143,41600,86114]]

def a_k12_n04_028 : digs 4 := ![585419220000000,583942920000000,612095220000000,612095220000000]

def plan_k12_n04_028 : MidPlan 4 4 := (.node 1 2 (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 1 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf))))

theorem rows_k12_n04_028 : ∀ i, ∑ j, z_k12_n04_028 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n04_028 : normalized (scaleRows 200000 z_k12_n04_028) :=
  normalized_of_rows (by decide) rows_k12_n04_028

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_028 : a_k12_n04_028 = fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_028 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_028 : wideNumer (10^18) plan_k12_n04_028 200000 z_k12_n04_028 a_k12_n04_028 = some 79091104524246813619679684934766889113920000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_028 : Chopped (scaleRows 200000 z_k12_n04_028) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_028 i))) ((79091104524246813619679684934766889113920000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000) := by
  rw [←height_k12_n04_028]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_028

theorem price_k12_n04_028 (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_028)).det = (-5054378991200000:ℤ) / (200000^4:ℤ)) :
    jac (scaleRows 200000 z_k12_n04_028) * (normVol 3 * ((79091104524246813619679684934766889113920000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000)) ≤
      (5883293639:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_028 hdet (by decide +kernel)

theorem sheet_k12_n04_028 (hf : FiniteKK 12 3) {D_k12_n04_028 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_028)
    (hasc : D_k12_n04_028 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_028, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n04_028)).det = (-5054378991200000:ℤ) / (200000^4:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n04_028) ∩ D_k12_n04_028) ≤ (5883293639:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_028 200000 z_k12_n04_028 (fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_028 i)) = some 79091104524246813619679684934766889113920000000000000000 := by
    rw [←height_k12_n04_028]
    exact evaluate_k12_n04_028
  have htracks : tracks 12 D_k12_n04_028 (scaleRows 200000 z_k12_n04_028) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_028 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 200000) (Z := z_k12_n04_028) (D := D_k12_n04_028)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_028 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 79091104524246813619679684934766889113920000000000000000) (A := fun i => ExtD.bitHeight 12 383 2 3 200000 (z_k12_n04_028 i)) (Z := z_k12_n04_028) (D := D_k12_n04_028) (t := plan_k12_n04_028)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_028 htracks
  exact hp.trans (price_k12_n04_028 hdet)

#print axioms rows_k12_n04_028

#print axioms normalized_k12_n04_028

#print axioms height_k12_n04_028

#print axioms evaluate_k12_n04_028

#print axioms chopped_k12_n04_028

#print axioms price_k12_n04_028

#print axioms sheet_k12_n04_028

def z_k12_n04_029 : intRows 4 := ![![18981,18981,18981,43057],![20541,20541,20541,38377],![15861,20541,20541,43057],![18201,18201,20541,43057]]

def a_k12_n04_029 : digs 4 := ![293447610000000,280109610000000,293447610000000,293447610000000]

def plan_k12_n04_029 : MidPlan 4 4 := (.node 1 2 (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k12_n04_029 : ∀ i, ∑ j, z_k12_n04_029 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n04_029 : normalized (scaleRows 100000 z_k12_n04_029) :=
  normalized_of_rows (by decide) rows_k12_n04_029

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_029 : a_k12_n04_029 = fun i => ExtD.bitHeight 12 383 3 3 100000 (z_k12_n04_029 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_029 : wideNumer (10^18) plan_k12_n04_029 100000 z_k12_n04_029 a_k12_n04_029 = some 22016145963279974682853512744058241538048000000000000000 := by
  decide +kernel

theorem chopped_k12_n04_029 : Chopped (scaleRows 100000 z_k12_n04_029) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 3 3 100000 (z_k12_n04_029 i))) ((22016145963279974682853512744058241538048000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k12_n04_029]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_029

theorem price_k12_n04_029 (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_029)).det = (-1708387200000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k12_n04_029) * (normVol 3 * ((22016145963279974682853512744058241538048000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (35426859875:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_029 hdet (by decide +kernel)

theorem sheet_k12_n04_029 (hf : FiniteKK 12 3) {D_k12_n04_029 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_029)
    (hasc : D_k12_n04_029 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_029, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n04_029)).det = (-1708387200000000:ℤ) / (100000^4:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n04_029) ∩ D_k12_n04_029) ≤ (35426859875:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_029 100000 z_k12_n04_029 (fun i => ExtD.bitHeight 12 383 3 3 100000 (z_k12_n04_029 i)) = some 22016145963279974682853512744058241538048000000000000000 := by
    rw [←height_k12_n04_029]
    exact evaluate_k12_n04_029
  have htracks : tracks 12 D_k12_n04_029 (scaleRows 100000 z_k12_n04_029) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 383 3 3 100000 (z_k12_n04_029 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k12_n04_029) (D := D_k12_n04_029)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k12_n04_029 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 22016145963279974682853512744058241538048000000000000000) (A := fun i => ExtD.bitHeight 12 383 3 3 100000 (z_k12_n04_029 i)) (Z := z_k12_n04_029) (D := D_k12_n04_029) (t := plan_k12_n04_029)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_029 htracks
  exact hp.trans (price_k12_n04_029 hdet)

#print axioms rows_k12_n04_029

#print axioms normalized_k12_n04_029

#print axioms height_k12_n04_029

#print axioms evaluate_k12_n04_029

#print axioms chopped_k12_n04_029

#print axioms price_k12_n04_029

#print axioms sheet_k12_n04_029

def z_k12_n04_030 : intRows 4 := ![![83316,172228,172228,172228],![87513,170829,170829,170829],![83316,166632,175026,175026],![83316,170829,170829,175026]]

def a_k12_n04_030 : digs 4 := ![-89253360000000,-124759980000000,-89253360000000,-89253360000000]

def plan_k12_n04_030 : MidPlan 4 4 := (.node 1 2 (.node 0 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k12_n04_030 : ∀ i, ∑ j, z_k12_n04_030 i j = 600000 := by
  decide +kernel

theorem normalized_k12_n04_030 : normalized (scaleRows 600000 z_k12_n04_030) :=
  normalized_of_rows (by decide) rows_k12_n04_030

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n04_030 : a_k12_n04_030 = fun i => ExtD.bitHeight 12 831 1 1 600000 (z_k12_n04_030 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n04_030 : wideNumer (10^18) plan_k12_n04_030 600000 z_k12_n04_030 a_k12_n04_030 = some 3125822197773063349886570699494615984742400000000000000 := by
  decide +kernel

theorem chopped_k12_n04_030 : Chopped (scaleRows 600000 z_k12_n04_030) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 12 831 1 1 600000 (z_k12_n04_030 i))) ((3125822197773063349886570699494615984742400000000000000:ℝ) / treeDenom 4 4 (10^18) 3600000000000000) := by
  rw [←height_k12_n04_030]
  exact run_wide (by decide) (by decide) evaluate_k12_n04_030

theorem price_k12_n04_030 (hdet : (fullMatrix (scaleRows 600000 z_k12_n04_030)).det = (-29571741349200000:ℤ) / (600000^4:ℤ)) :
    jac (scaleRows 600000 z_k12_n04_030) * (normVol 3 * ((3125822197773063349886570699494615984742400000000000000:ℝ) / treeDenom 4 4 (10^18) 3600000000000000)) ≤
      (1866117:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n04_030 hdet (by decide +kernel)

theorem sheet_k12_n04_030 (hf : FiniteKK 12 3) {D_k12_n04_030 : Set (cube 3)} (hmeas : MeasurableSet D_k12_n04_030)
    (hasc : D_k12_n04_030 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k12_n04_030, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_1 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 1))
    (hdet : (fullMatrix (scaleRows 600000 z_k12_n04_030)).det = (-29571741349200000:ℤ) / (600000^4:ℤ)) :
    sheet 12 (shell (scaleRows 600000 z_k12_n04_030) ∩ D_k12_n04_030) ≤ (1866117:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n04_030 600000 z_k12_n04_030 (fun i => ExtD.bitHeight 12 831 1 1 600000 (z_k12_n04_030 i)) = some 3125822197773063349886570699494615984742400000000000000 := by
    rw [←height_k12_n04_030]
    exact evaluate_k12_n04_030
  have htracks : tracks 12 D_k12_n04_030 (scaleRows 600000 z_k12_n04_030) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 12 831 1 1 600000 (z_k12_n04_030 i))) := by
    exact ExtD.family4_tracks (k := 12) (T := 831) (q := 1) (r := 1)
      (P := ExtD.parents4_1) (d := 600000) (Z := z_k12_n04_030) (D := D_k12_n04_030)
      (by decide) (by decide) (by decide) ExtD.parents4_1_link
      (by decide) normalized_k12_n04_030 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 3125822197773063349886570699494615984742400000000000000) (A := fun i => ExtD.bitHeight 12 831 1 1 600000 (z_k12_n04_030 i)) (Z := z_k12_n04_030) (D := D_k12_n04_030) (t := plan_k12_n04_030)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n04_030 htracks
  exact hp.trans (price_k12_n04_030 hdet)

#print axioms rows_k12_n04_030

#print axioms normalized_k12_n04_030

#print axioms height_k12_n04_030

#print axioms evaluate_k12_n04_030

#print axioms chopped_k12_n04_030

#print axioms price_k12_n04_030

#print axioms sheet_k12_n04_030

set_option maxRecDepth 16384 in
theorem units_k12_n04 : (41636807645+14980548712+15224003716+15219852205+5449095615+5448118693+6573109839+1010080702+11634153247+11354796815+18999265523+3081458263+5139275176+6871796133+7636565063+4540118260+3523285749+777393002+701507644+544922973+262431792606+38002145508+66788828903+351975689743+138818632010+61510026989+6411344898+6801953597+5883293639+35426859875+1866117) = rate 12 2 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k12_n04
    (hdet_k12_n04_000 : (fullMatrix (scaleRows 200000 z_k12_n04_000)).det = (1237196397200000:ℤ) / (200000^4:ℤ))
    (hdet_k12_n04_001 : (fullMatrix (scaleRows 200000 z_k12_n04_001)).det = (-439854312800000:ℤ) / (200000^4:ℤ))
    (hdet_k12_n04_002 : (fullMatrix (scaleRows 200000 z_k12_n04_002)).det = (439854312800000:ℤ) / (200000^4:ℤ))
    (hdet_k12_n04_003 : (fullMatrix (scaleRows 200000 z_k12_n04_003)).det = (-439854312800000:ℤ) / (200000^4:ℤ))
    (hdet_k12_n04_004 : (fullMatrix (scaleRows 100000 z_k12_n04_004)).det = (-9773701700000:ℤ) / (100000^4:ℤ))
    (hdet_k12_n04_005 : (fullMatrix (scaleRows 100000 z_k12_n04_005)).det = (9773701700000:ℤ) / (100000^4:ℤ))
    (hdet_k12_n04_006 : (fullMatrix (scaleRows 100000 z_k12_n04_006)).det = (11511099600000:ℤ) / (100000^4:ℤ))
    (hdet_k12_n04_007 : (fullMatrix (scaleRows 100000 z_k12_n04_007)).det = (-1737397900000:ℤ) / (100000^4:ℤ))
    (hdet_k12_n04_008 : (fullMatrix (scaleRows 200000 z_k12_n04_008)).det = (-11302048076000000:ℤ) / (200000^4:ℤ))
    (hdet_k12_n04_009 : (fullMatrix (scaleRows 200000 z_k12_n04_009)).det = (8827655281600000:ℤ) / (200000^4:ℤ))
    (hdet_k12_n04_010 : (fullMatrix (scaleRows 200000 z_k12_n04_010)).det = (-11302048076000000:ℤ) / (200000^4:ℤ))
    (hdet_k12_n04_011 : (fullMatrix (scaleRows 100000 z_k12_n04_011)).det = (-196153287400000:ℤ) / (100000^4:ℤ))
    (hdet_k12_n04_012 : (fullMatrix (scaleRows 100000 z_k12_n04_012)).det = (251135076500000:ℤ) / (100000^4:ℤ))
    (hdet_k12_n04_013 : (fullMatrix (scaleRows 100000 z_k12_n04_013)).det = (-251135076500000:ℤ) / (100000^4:ℤ))
    (hdet_k12_n04_014 : (fullMatrix (scaleRows 100000 z_k12_n04_014)).det = (-295777482000000:ℤ) / (100000^4:ℤ))
    (hdet_k12_n04_015 : (fullMatrix (scaleRows 100000 z_k12_n04_015)).det = (231021991200000:ℤ) / (100000^4:ℤ))
    (hdet_k12_n04_016 : (fullMatrix (scaleRows 100000 z_k12_n04_016)).det = (-219510891600000:ℤ) / (100000^4:ℤ))
    (hdet_k12_n04_017 : (fullMatrix (scaleRows 100000 z_k12_n04_017)).det = (31393908000000:ℤ) / (100000^4:ℤ))
    (hdet_k12_n04_018 : (fullMatrix (scaleRows 100000 z_k12_n04_018)).det = (-34868703800000:ℤ) / (100000^4:ℤ))
    (hdet_k12_n04_019 : (fullMatrix (scaleRows 100000 z_k12_n04_019)).det = (33131305900000:ℤ) / (100000^4:ℤ))
    (hdet_k12_n04_020 : (fullMatrix (scaleRows 200000 z_k12_n04_020)).det = (21925622700000000:ℤ) / (200000^4:ℤ))
    (hdet_k12_n04_021 : (fullMatrix (scaleRows 200000 z_k12_n04_021)).det = (33487700188800000:ℤ) / (200000^4:ℤ))
    (hdet_k12_n04_022 : (fullMatrix (scaleRows 200000 z_k12_n04_022)).det = (-45122624976000000:ℤ) / (200000^4:ℤ))
    (hdet_k12_n04_023 : (fullMatrix (scaleRows 200000 z_k12_n04_023)).det = (-189769614320000000:ℤ) / (200000^4:ℤ))
    (hdet_k12_n04_024 : (fullMatrix (scaleRows 200000 z_k12_n04_024)).det = (58428770400000000:ℤ) / (200000^4:ℤ))
    (hdet_k12_n04_025 : (fullMatrix (scaleRows 200000 z_k12_n04_025)).det = (-26470735200000000:ℤ) / (200000^4:ℤ))
    (hdet_k12_n04_026 : (fullMatrix (scaleRows 200000 z_k12_n04_026)).det = (-4538177280000000:ℤ) / (200000^4:ℤ))
    (hdet_k12_n04_027 : (fullMatrix (scaleRows 200000 z_k12_n04_027)).det = (4789328544000000:ℤ) / (200000^4:ℤ))
    (hdet_k12_n04_028 : (fullMatrix (scaleRows 200000 z_k12_n04_028)).det = (-5054378991200000:ℤ) / (200000^4:ℤ))
    (hdet_k12_n04_029 : (fullMatrix (scaleRows 100000 z_k12_n04_029)).det = (-1708387200000000:ℤ) / (100000^4:ℤ))
    (hdet_k12_n04_030 : (fullMatrix (scaleRows 600000 z_k12_n04_030)).det = (-29571741349200000:ℤ) / (600000^4:ℤ)) :
    (jac (scaleRows 200000 z_k12_n04_000) * (normVol 3 * ((2286723719694282225253143555546806995052784000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n04_001) * (normVol 3 * ((2314162147707779062495307039375914468123200000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n04_002) * (normVol 3 * ((2351770540190532916982593509466799409584448000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n04_003) * (normVol 3 * ((2351129223940754304290556201448300620264000000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 100000 z_k12_n04_004) * (normVol 3 * ((591916291995090648691808622779736467393712000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k12_n04_005) * (normVol 3 * ((591810172283101379717308131423691371969912000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k12_n04_006) * (normVol 3 * ((606246191017315531307095931616925816051824000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k12_n04_007) * (normVol 3 * ((617236679806154963444651529960316672840656000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 200000 z_k12_n04_008) * (normVol 3 * ((69944335554641752085451193653669969718320000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n04_009) * (normVol 3 * ((87399494486872017814047358456235024743296000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n04_010) * (normVol 3 * ((114223267892065177450556296556821623812736000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 100000 z_k12_n04_011) * (normVol 3 * ((16678448329190655867596432446071361012668000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k12_n04_012) * (normVol 3 * ((21726483574114393513006638334276955257776000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k12_n04_013) * (normVol 3 * ((29050782588027281713909766165988355065060000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k12_n04_014) * (normVol 3 * ((27411190257798237172238330815736271100260000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k12_n04_015) * (normVol 3 * ((20864538724568534343940377202771345081776000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k12_n04_016) * (normVol 3 * ((17040672835339367646165877190697527703072000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k12_n04_017) * (normVol 3 * ((26289976039372404638113799056626123725376000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k12_n04_018) * (normVol 3 * ((21359522982712987946592689542694327494080000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k12_n04_019) * (normVol 3 * ((17461900454881520213647419533545873631772000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 200000 z_k12_n04_020) * (normVol 3 * ((813278759136460119587507701964847337332288000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n04_021) * (normVol 3 * ((77107693576252849437814111468968171575040000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n04_022) * (normVol 3 * ((100573691543102773349817286110562234745280000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n04_023) * (normVol 3 * ((126026220734166465096756917321783620240704000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n04_024) * (normVol 3 * ((161434343737592603699570799798896268991488000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n04_025) * (normVol 3 * ((157890075764724288204140966173851836185200000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n04_026) * (normVol 3 * ((95993671422595801968959350670668929641472000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n04_027) * (normVol 3 * ((96501475484167176140474126690358444684288000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n04_028) * (normVol 3 * ((79091104524246813619679684934766889113920000000000000000:ℝ) / treeDenom 4 4 (10^18) 1200000000000000))+jac (scaleRows 100000 z_k12_n04_029) * (normVol 3 * ((22016145963279974682853512744058241538048000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 600000 z_k12_n04_030) * (normVol 3 * ((3125822197773063349886570699494615984742400000000000000:ℝ) / treeDenom 4 4 (10^18) 3600000000000000))) ≤ (rate 12 2:ℝ) / 10^14 := by
  calc
    _ ≤ ((41636807645:ℝ) / 10^14+(14980548712:ℝ) / 10^14+(15224003716:ℝ) / 10^14+(15219852205:ℝ) / 10^14+(5449095615:ℝ) / 10^14+(5448118693:ℝ) / 10^14+(6573109839:ℝ) / 10^14+(1010080702:ℝ) / 10^14+(11634153247:ℝ) / 10^14+(11354796815:ℝ) / 10^14+(18999265523:ℝ) / 10^14+(3081458263:ℝ) / 10^14+(5139275176:ℝ) / 10^14+(6871796133:ℝ) / 10^14+(7636565063:ℝ) / 10^14+(4540118260:ℝ) / 10^14+(3523285749:ℝ) / 10^14+(777393002:ℝ) / 10^14+(701507644:ℝ) / 10^14+(544922973:ℝ) / 10^14+(262431792606:ℝ) / 10^14+(38002145508:ℝ) / 10^14+(66788828903:ℝ) / 10^14+(351975689743:ℝ) / 10^14+(138818632010:ℝ) / 10^14+(61510026989:ℝ) / 10^14+(6411344898:ℝ) / 10^14+(6801953597:ℝ) / 10^14+(5883293639:ℝ) / 10^14+(35426859875:ℝ) / 10^14+(1866117:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k12_n04_000 hdet_k12_n04_000) (price_k12_n04_001 hdet_k12_n04_001)) (price_k12_n04_002 hdet_k12_n04_002)) (price_k12_n04_003 hdet_k12_n04_003)) (price_k12_n04_004 hdet_k12_n04_004)) (price_k12_n04_005 hdet_k12_n04_005)) (price_k12_n04_006 hdet_k12_n04_006)) (price_k12_n04_007 hdet_k12_n04_007)) (price_k12_n04_008 hdet_k12_n04_008)) (price_k12_n04_009 hdet_k12_n04_009)) (price_k12_n04_010 hdet_k12_n04_010)) (price_k12_n04_011 hdet_k12_n04_011)) (price_k12_n04_012 hdet_k12_n04_012)) (price_k12_n04_013 hdet_k12_n04_013)) (price_k12_n04_014 hdet_k12_n04_014)) (price_k12_n04_015 hdet_k12_n04_015)) (price_k12_n04_016 hdet_k12_n04_016)) (price_k12_n04_017 hdet_k12_n04_017)) (price_k12_n04_018 hdet_k12_n04_018)) (price_k12_n04_019 hdet_k12_n04_019)) (price_k12_n04_020 hdet_k12_n04_020)) (price_k12_n04_021 hdet_k12_n04_021)) (price_k12_n04_022 hdet_k12_n04_022)) (price_k12_n04_023 hdet_k12_n04_023)) (price_k12_n04_024 hdet_k12_n04_024)) (price_k12_n04_025 hdet_k12_n04_025)) (price_k12_n04_026 hdet_k12_n04_026)) (price_k12_n04_027 hdet_k12_n04_027)) (price_k12_n04_028 hdet_k12_n04_028)) (price_k12_n04_029 hdet_k12_n04_029)) (price_k12_n04_030 hdet_k12_n04_030)
    _ = _ := by rw [←units_k12_n04]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k12_n04

#print axioms price_group_k12_n04

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k12_n04
    (hf : FiniteKK 12 3)
    {D_k12_n04_000 : Set (cube 3)}
    (hmeas_k12_n04_000 : MeasurableSet D_k12_n04_000)
    (hasc_k12_n04_000 : D_k12_n04_000 ⊆ ascending 3)
    (hgeom_k12_n04_000 : ∀ x ∈ D_k12_n04_000, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 0 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_000 : (fullMatrix (scaleRows 200000 z_k12_n04_000)).det = (1237196397200000:ℤ) / (200000^4:ℤ))
    {D_k12_n04_001 : Set (cube 3)}
    (hmeas_k12_n04_001 : MeasurableSet D_k12_n04_001)
    (hasc_k12_n04_001 : D_k12_n04_001 ⊆ ascending 3)
    (hgeom_k12_n04_001 : ∀ x ∈ D_k12_n04_001, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 0 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_001 : (fullMatrix (scaleRows 200000 z_k12_n04_001)).det = (-439854312800000:ℤ) / (200000^4:ℤ))
    {D_k12_n04_002 : Set (cube 3)}
    (hmeas_k12_n04_002 : MeasurableSet D_k12_n04_002)
    (hasc_k12_n04_002 : D_k12_n04_002 ⊆ ascending 3)
    (hgeom_k12_n04_002 : ∀ x ∈ D_k12_n04_002, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 0 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_002 : (fullMatrix (scaleRows 200000 z_k12_n04_002)).det = (439854312800000:ℤ) / (200000^4:ℤ))
    {D_k12_n04_003 : Set (cube 3)}
    (hmeas_k12_n04_003 : MeasurableSet D_k12_n04_003)
    (hasc_k12_n04_003 : D_k12_n04_003 ⊆ ascending 3)
    (hgeom_k12_n04_003 : ∀ x ∈ D_k12_n04_003, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 0 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_003 : (fullMatrix (scaleRows 200000 z_k12_n04_003)).det = (-439854312800000:ℤ) / (200000^4:ℤ))
    {D_k12_n04_004 : Set (cube 3)}
    (hmeas_k12_n04_004 : MeasurableSet D_k12_n04_004)
    (hasc_k12_n04_004 : D_k12_n04_004 ⊆ ascending 3)
    (hgeom_k12_n04_004 : ∀ x ∈ D_k12_n04_004, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 0 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_004 : (fullMatrix (scaleRows 100000 z_k12_n04_004)).det = (-9773701700000:ℤ) / (100000^4:ℤ))
    {D_k12_n04_005 : Set (cube 3)}
    (hmeas_k12_n04_005 : MeasurableSet D_k12_n04_005)
    (hasc_k12_n04_005 : D_k12_n04_005 ⊆ ascending 3)
    (hgeom_k12_n04_005 : ∀ x ∈ D_k12_n04_005, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 0 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_005 : (fullMatrix (scaleRows 100000 z_k12_n04_005)).det = (9773701700000:ℤ) / (100000^4:ℤ))
    {D_k12_n04_006 : Set (cube 3)}
    (hmeas_k12_n04_006 : MeasurableSet D_k12_n04_006)
    (hasc_k12_n04_006 : D_k12_n04_006 ⊆ ascending 3)
    (hgeom_k12_n04_006 : ∀ x ∈ D_k12_n04_006, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 0 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_006 : (fullMatrix (scaleRows 100000 z_k12_n04_006)).det = (11511099600000:ℤ) / (100000^4:ℤ))
    {D_k12_n04_007 : Set (cube 3)}
    (hmeas_k12_n04_007 : MeasurableSet D_k12_n04_007)
    (hasc_k12_n04_007 : D_k12_n04_007 ⊆ ascending 3)
    (hgeom_k12_n04_007 : ∀ x ∈ D_k12_n04_007, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 0 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_007 : (fullMatrix (scaleRows 100000 z_k12_n04_007)).det = (-1737397900000:ℤ) / (100000^4:ℤ))
    {D_k12_n04_008 : Set (cube 3)}
    (hmeas_k12_n04_008 : MeasurableSet D_k12_n04_008)
    (hasc_k12_n04_008 : D_k12_n04_008 ⊆ ascending 3)
    (hgeom_k12_n04_008 : ∀ x ∈ D_k12_n04_008, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_008 : (fullMatrix (scaleRows 200000 z_k12_n04_008)).det = (-11302048076000000:ℤ) / (200000^4:ℤ))
    {D_k12_n04_009 : Set (cube 3)}
    (hmeas_k12_n04_009 : MeasurableSet D_k12_n04_009)
    (hasc_k12_n04_009 : D_k12_n04_009 ⊆ ascending 3)
    (hgeom_k12_n04_009 : ∀ x ∈ D_k12_n04_009, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_009 : (fullMatrix (scaleRows 200000 z_k12_n04_009)).det = (8827655281600000:ℤ) / (200000^4:ℤ))
    {D_k12_n04_010 : Set (cube 3)}
    (hmeas_k12_n04_010 : MeasurableSet D_k12_n04_010)
    (hasc_k12_n04_010 : D_k12_n04_010 ⊆ ascending 3)
    (hgeom_k12_n04_010 : ∀ x ∈ D_k12_n04_010, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_010 : (fullMatrix (scaleRows 200000 z_k12_n04_010)).det = (-11302048076000000:ℤ) / (200000^4:ℤ))
    {D_k12_n04_011 : Set (cube 3)}
    (hmeas_k12_n04_011 : MeasurableSet D_k12_n04_011)
    (hasc_k12_n04_011 : D_k12_n04_011 ⊆ ascending 3)
    (hgeom_k12_n04_011 : ∀ x ∈ D_k12_n04_011, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_011 : (fullMatrix (scaleRows 100000 z_k12_n04_011)).det = (-196153287400000:ℤ) / (100000^4:ℤ))
    {D_k12_n04_012 : Set (cube 3)}
    (hmeas_k12_n04_012 : MeasurableSet D_k12_n04_012)
    (hasc_k12_n04_012 : D_k12_n04_012 ⊆ ascending 3)
    (hgeom_k12_n04_012 : ∀ x ∈ D_k12_n04_012, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_012 : (fullMatrix (scaleRows 100000 z_k12_n04_012)).det = (251135076500000:ℤ) / (100000^4:ℤ))
    {D_k12_n04_013 : Set (cube 3)}
    (hmeas_k12_n04_013 : MeasurableSet D_k12_n04_013)
    (hasc_k12_n04_013 : D_k12_n04_013 ⊆ ascending 3)
    (hgeom_k12_n04_013 : ∀ x ∈ D_k12_n04_013, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_013 : (fullMatrix (scaleRows 100000 z_k12_n04_013)).det = (-251135076500000:ℤ) / (100000^4:ℤ))
    {D_k12_n04_014 : Set (cube 3)}
    (hmeas_k12_n04_014 : MeasurableSet D_k12_n04_014)
    (hasc_k12_n04_014 : D_k12_n04_014 ⊆ ascending 3)
    (hgeom_k12_n04_014 : ∀ x ∈ D_k12_n04_014, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_014 : (fullMatrix (scaleRows 100000 z_k12_n04_014)).det = (-295777482000000:ℤ) / (100000^4:ℤ))
    {D_k12_n04_015 : Set (cube 3)}
    (hmeas_k12_n04_015 : MeasurableSet D_k12_n04_015)
    (hasc_k12_n04_015 : D_k12_n04_015 ⊆ ascending 3)
    (hgeom_k12_n04_015 : ∀ x ∈ D_k12_n04_015, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_015 : (fullMatrix (scaleRows 100000 z_k12_n04_015)).det = (231021991200000:ℤ) / (100000^4:ℤ))
    {D_k12_n04_016 : Set (cube 3)}
    (hmeas_k12_n04_016 : MeasurableSet D_k12_n04_016)
    (hasc_k12_n04_016 : D_k12_n04_016 ⊆ ascending 3)
    (hgeom_k12_n04_016 : ∀ x ∈ D_k12_n04_016, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_016 : (fullMatrix (scaleRows 100000 z_k12_n04_016)).det = (-219510891600000:ℤ) / (100000^4:ℤ))
    {D_k12_n04_017 : Set (cube 3)}
    (hmeas_k12_n04_017 : MeasurableSet D_k12_n04_017)
    (hasc_k12_n04_017 : D_k12_n04_017 ⊆ ascending 3)
    (hgeom_k12_n04_017 : ∀ x ∈ D_k12_n04_017, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_017 : (fullMatrix (scaleRows 100000 z_k12_n04_017)).det = (31393908000000:ℤ) / (100000^4:ℤ))
    {D_k12_n04_018 : Set (cube 3)}
    (hmeas_k12_n04_018 : MeasurableSet D_k12_n04_018)
    (hasc_k12_n04_018 : D_k12_n04_018 ⊆ ascending 3)
    (hgeom_k12_n04_018 : ∀ x ∈ D_k12_n04_018, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_018 : (fullMatrix (scaleRows 100000 z_k12_n04_018)).det = (-34868703800000:ℤ) / (100000^4:ℤ))
    {D_k12_n04_019 : Set (cube 3)}
    (hmeas_k12_n04_019 : MeasurableSet D_k12_n04_019)
    (hasc_k12_n04_019 : D_k12_n04_019 ⊆ ascending 3)
    (hgeom_k12_n04_019 : ∀ x ∈ D_k12_n04_019, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_019 : (fullMatrix (scaleRows 100000 z_k12_n04_019)).det = (33131305900000:ℤ) / (100000^4:ℤ))
    {D_k12_n04_020 : Set (cube 3)}
    (hmeas_k12_n04_020 : MeasurableSet D_k12_n04_020)
    (hasc_k12_n04_020 : D_k12_n04_020 ⊆ ascending 3)
    (hgeom_k12_n04_020 : ∀ x ∈ D_k12_n04_020, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 2))
    (hdet_k12_n04_020 : (fullMatrix (scaleRows 200000 z_k12_n04_020)).det = (21925622700000000:ℤ) / (200000^4:ℤ))
    {D_k12_n04_021 : Set (cube 3)}
    (hmeas_k12_n04_021 : MeasurableSet D_k12_n04_021)
    (hasc_k12_n04_021 : D_k12_n04_021 ⊆ ascending 3)
    (hgeom_k12_n04_021 : ∀ x ∈ D_k12_n04_021, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_021 : (fullMatrix (scaleRows 200000 z_k12_n04_021)).det = (33487700188800000:ℤ) / (200000^4:ℤ))
    {D_k12_n04_022 : Set (cube 3)}
    (hmeas_k12_n04_022 : MeasurableSet D_k12_n04_022)
    (hasc_k12_n04_022 : D_k12_n04_022 ⊆ ascending 3)
    (hgeom_k12_n04_022 : ∀ x ∈ D_k12_n04_022, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_022 : (fullMatrix (scaleRows 200000 z_k12_n04_022)).det = (-45122624976000000:ℤ) / (200000^4:ℤ))
    {D_k12_n04_023 : Set (cube 3)}
    (hmeas_k12_n04_023 : MeasurableSet D_k12_n04_023)
    (hasc_k12_n04_023 : D_k12_n04_023 ⊆ ascending 3)
    (hgeom_k12_n04_023 : ∀ x ∈ D_k12_n04_023, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_023 : (fullMatrix (scaleRows 200000 z_k12_n04_023)).det = (-189769614320000000:ℤ) / (200000^4:ℤ))
    {D_k12_n04_024 : Set (cube 3)}
    (hmeas_k12_n04_024 : MeasurableSet D_k12_n04_024)
    (hasc_k12_n04_024 : D_k12_n04_024 ⊆ ascending 3)
    (hgeom_k12_n04_024 : ∀ x ∈ D_k12_n04_024, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_024 : (fullMatrix (scaleRows 200000 z_k12_n04_024)).det = (58428770400000000:ℤ) / (200000^4:ℤ))
    {D_k12_n04_025 : Set (cube 3)}
    (hmeas_k12_n04_025 : MeasurableSet D_k12_n04_025)
    (hasc_k12_n04_025 : D_k12_n04_025 ⊆ ascending 3)
    (hgeom_k12_n04_025 : ∀ x ∈ D_k12_n04_025, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_025 : (fullMatrix (scaleRows 200000 z_k12_n04_025)).det = (-26470735200000000:ℤ) / (200000^4:ℤ))
    {D_k12_n04_026 : Set (cube 3)}
    (hmeas_k12_n04_026 : MeasurableSet D_k12_n04_026)
    (hasc_k12_n04_026 : D_k12_n04_026 ⊆ ascending 3)
    (hgeom_k12_n04_026 : ∀ x ∈ D_k12_n04_026, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_026 : (fullMatrix (scaleRows 200000 z_k12_n04_026)).det = (-4538177280000000:ℤ) / (200000^4:ℤ))
    {D_k12_n04_027 : Set (cube 3)}
    (hmeas_k12_n04_027 : MeasurableSet D_k12_n04_027)
    (hasc_k12_n04_027 : D_k12_n04_027 ⊆ ascending 3)
    (hgeom_k12_n04_027 : ∀ x ∈ D_k12_n04_027, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_027 : (fullMatrix (scaleRows 200000 z_k12_n04_027)).det = (4789328544000000:ℤ) / (200000^4:ℤ))
    {D_k12_n04_028 : Set (cube 3)}
    (hmeas_k12_n04_028 : MeasurableSet D_k12_n04_028)
    (hasc_k12_n04_028 : D_k12_n04_028 ⊆ ascending 3)
    (hgeom_k12_n04_028 : ∀ x ∈ D_k12_n04_028, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_028 : (fullMatrix (scaleRows 200000 z_k12_n04_028)).det = (-5054378991200000:ℤ) / (200000^4:ℤ))
    {D_k12_n04_029 : Set (cube 3)}
    (hmeas_k12_n04_029 : MeasurableSet D_k12_n04_029)
    (hasc_k12_n04_029 : D_k12_n04_029 ⊆ ascending 3)
    (hgeom_k12_n04_029 : ∀ x ∈ D_k12_n04_029, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k12_n04_029 : (fullMatrix (scaleRows 100000 z_k12_n04_029)).det = (-1708387200000000:ℤ) / (100000^4:ℤ))
    {D_k12_n04_030 : Set (cube 3)}
    (hmeas_k12_n04_030 : MeasurableSet D_k12_n04_030)
    (hasc_k12_n04_030 : D_k12_n04_030 ⊆ ascending 3)
    (hgeom_k12_n04_030 : ∀ x ∈ D_k12_n04_030, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents4_1 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 4 1))
    (hdet_k12_n04_030 : (fullMatrix (scaleRows 600000 z_k12_n04_030)).det = (-29571741349200000:ℤ) / (600000^4:ℤ)) :
    (sheet 12 (shell (scaleRows 200000 z_k12_n04_000) ∩ D_k12_n04_000)+sheet 12 (shell (scaleRows 200000 z_k12_n04_001) ∩ D_k12_n04_001)+sheet 12 (shell (scaleRows 200000 z_k12_n04_002) ∩ D_k12_n04_002)+sheet 12 (shell (scaleRows 200000 z_k12_n04_003) ∩ D_k12_n04_003)+sheet 12 (shell (scaleRows 100000 z_k12_n04_004) ∩ D_k12_n04_004)+sheet 12 (shell (scaleRows 100000 z_k12_n04_005) ∩ D_k12_n04_005)+sheet 12 (shell (scaleRows 100000 z_k12_n04_006) ∩ D_k12_n04_006)+sheet 12 (shell (scaleRows 100000 z_k12_n04_007) ∩ D_k12_n04_007)+sheet 12 (shell (scaleRows 200000 z_k12_n04_008) ∩ D_k12_n04_008)+sheet 12 (shell (scaleRows 200000 z_k12_n04_009) ∩ D_k12_n04_009)+sheet 12 (shell (scaleRows 200000 z_k12_n04_010) ∩ D_k12_n04_010)+sheet 12 (shell (scaleRows 100000 z_k12_n04_011) ∩ D_k12_n04_011)+sheet 12 (shell (scaleRows 100000 z_k12_n04_012) ∩ D_k12_n04_012)+sheet 12 (shell (scaleRows 100000 z_k12_n04_013) ∩ D_k12_n04_013)+sheet 12 (shell (scaleRows 100000 z_k12_n04_014) ∩ D_k12_n04_014)+sheet 12 (shell (scaleRows 100000 z_k12_n04_015) ∩ D_k12_n04_015)+sheet 12 (shell (scaleRows 100000 z_k12_n04_016) ∩ D_k12_n04_016)+sheet 12 (shell (scaleRows 100000 z_k12_n04_017) ∩ D_k12_n04_017)+sheet 12 (shell (scaleRows 100000 z_k12_n04_018) ∩ D_k12_n04_018)+sheet 12 (shell (scaleRows 100000 z_k12_n04_019) ∩ D_k12_n04_019)+sheet 12 (shell (scaleRows 200000 z_k12_n04_020) ∩ D_k12_n04_020)+sheet 12 (shell (scaleRows 200000 z_k12_n04_021) ∩ D_k12_n04_021)+sheet 12 (shell (scaleRows 200000 z_k12_n04_022) ∩ D_k12_n04_022)+sheet 12 (shell (scaleRows 200000 z_k12_n04_023) ∩ D_k12_n04_023)+sheet 12 (shell (scaleRows 200000 z_k12_n04_024) ∩ D_k12_n04_024)+sheet 12 (shell (scaleRows 200000 z_k12_n04_025) ∩ D_k12_n04_025)+sheet 12 (shell (scaleRows 200000 z_k12_n04_026) ∩ D_k12_n04_026)+sheet 12 (shell (scaleRows 200000 z_k12_n04_027) ∩ D_k12_n04_027)+sheet 12 (shell (scaleRows 200000 z_k12_n04_028) ∩ D_k12_n04_028)+sheet 12 (shell (scaleRows 100000 z_k12_n04_029) ∩ D_k12_n04_029)+sheet 12 (shell (scaleRows 600000 z_k12_n04_030) ∩ D_k12_n04_030)) ≤ (rate 12 2:ℝ) / 10^14 := by
  calc
    _ ≤ ((41636807645:ℝ) / 10^14+(14980548712:ℝ) / 10^14+(15224003716:ℝ) / 10^14+(15219852205:ℝ) / 10^14+(5449095615:ℝ) / 10^14+(5448118693:ℝ) / 10^14+(6573109839:ℝ) / 10^14+(1010080702:ℝ) / 10^14+(11634153247:ℝ) / 10^14+(11354796815:ℝ) / 10^14+(18999265523:ℝ) / 10^14+(3081458263:ℝ) / 10^14+(5139275176:ℝ) / 10^14+(6871796133:ℝ) / 10^14+(7636565063:ℝ) / 10^14+(4540118260:ℝ) / 10^14+(3523285749:ℝ) / 10^14+(777393002:ℝ) / 10^14+(701507644:ℝ) / 10^14+(544922973:ℝ) / 10^14+(262431792606:ℝ) / 10^14+(38002145508:ℝ) / 10^14+(66788828903:ℝ) / 10^14+(351975689743:ℝ) / 10^14+(138818632010:ℝ) / 10^14+(61510026989:ℝ) / 10^14+(6411344898:ℝ) / 10^14+(6801953597:ℝ) / 10^14+(5883293639:ℝ) / 10^14+(35426859875:ℝ) / 10^14+(1866117:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k12_n04_000 hf hmeas_k12_n04_000 hasc_k12_n04_000 hgeom_k12_n04_000 hdet_k12_n04_000) (sheet_k12_n04_001 hf hmeas_k12_n04_001 hasc_k12_n04_001 hgeom_k12_n04_001 hdet_k12_n04_001)) (sheet_k12_n04_002 hf hmeas_k12_n04_002 hasc_k12_n04_002 hgeom_k12_n04_002 hdet_k12_n04_002)) (sheet_k12_n04_003 hf hmeas_k12_n04_003 hasc_k12_n04_003 hgeom_k12_n04_003 hdet_k12_n04_003)) (sheet_k12_n04_004 hf hmeas_k12_n04_004 hasc_k12_n04_004 hgeom_k12_n04_004 hdet_k12_n04_004)) (sheet_k12_n04_005 hf hmeas_k12_n04_005 hasc_k12_n04_005 hgeom_k12_n04_005 hdet_k12_n04_005)) (sheet_k12_n04_006 hf hmeas_k12_n04_006 hasc_k12_n04_006 hgeom_k12_n04_006 hdet_k12_n04_006)) (sheet_k12_n04_007 hf hmeas_k12_n04_007 hasc_k12_n04_007 hgeom_k12_n04_007 hdet_k12_n04_007)) (sheet_k12_n04_008 hf hmeas_k12_n04_008 hasc_k12_n04_008 hgeom_k12_n04_008 hdet_k12_n04_008)) (sheet_k12_n04_009 hf hmeas_k12_n04_009 hasc_k12_n04_009 hgeom_k12_n04_009 hdet_k12_n04_009)) (sheet_k12_n04_010 hf hmeas_k12_n04_010 hasc_k12_n04_010 hgeom_k12_n04_010 hdet_k12_n04_010)) (sheet_k12_n04_011 hf hmeas_k12_n04_011 hasc_k12_n04_011 hgeom_k12_n04_011 hdet_k12_n04_011)) (sheet_k12_n04_012 hf hmeas_k12_n04_012 hasc_k12_n04_012 hgeom_k12_n04_012 hdet_k12_n04_012)) (sheet_k12_n04_013 hf hmeas_k12_n04_013 hasc_k12_n04_013 hgeom_k12_n04_013 hdet_k12_n04_013)) (sheet_k12_n04_014 hf hmeas_k12_n04_014 hasc_k12_n04_014 hgeom_k12_n04_014 hdet_k12_n04_014)) (sheet_k12_n04_015 hf hmeas_k12_n04_015 hasc_k12_n04_015 hgeom_k12_n04_015 hdet_k12_n04_015)) (sheet_k12_n04_016 hf hmeas_k12_n04_016 hasc_k12_n04_016 hgeom_k12_n04_016 hdet_k12_n04_016)) (sheet_k12_n04_017 hf hmeas_k12_n04_017 hasc_k12_n04_017 hgeom_k12_n04_017 hdet_k12_n04_017)) (sheet_k12_n04_018 hf hmeas_k12_n04_018 hasc_k12_n04_018 hgeom_k12_n04_018 hdet_k12_n04_018)) (sheet_k12_n04_019 hf hmeas_k12_n04_019 hasc_k12_n04_019 hgeom_k12_n04_019 hdet_k12_n04_019)) (sheet_k12_n04_020 hf hmeas_k12_n04_020 hasc_k12_n04_020 hgeom_k12_n04_020 hdet_k12_n04_020)) (sheet_k12_n04_021 hf hmeas_k12_n04_021 hasc_k12_n04_021 hgeom_k12_n04_021 hdet_k12_n04_021)) (sheet_k12_n04_022 hf hmeas_k12_n04_022 hasc_k12_n04_022 hgeom_k12_n04_022 hdet_k12_n04_022)) (sheet_k12_n04_023 hf hmeas_k12_n04_023 hasc_k12_n04_023 hgeom_k12_n04_023 hdet_k12_n04_023)) (sheet_k12_n04_024 hf hmeas_k12_n04_024 hasc_k12_n04_024 hgeom_k12_n04_024 hdet_k12_n04_024)) (sheet_k12_n04_025 hf hmeas_k12_n04_025 hasc_k12_n04_025 hgeom_k12_n04_025 hdet_k12_n04_025)) (sheet_k12_n04_026 hf hmeas_k12_n04_026 hasc_k12_n04_026 hgeom_k12_n04_026 hdet_k12_n04_026)) (sheet_k12_n04_027 hf hmeas_k12_n04_027 hasc_k12_n04_027 hgeom_k12_n04_027 hdet_k12_n04_027)) (sheet_k12_n04_028 hf hmeas_k12_n04_028 hasc_k12_n04_028 hgeom_k12_n04_028 hdet_k12_n04_028)) (sheet_k12_n04_029 hf hmeas_k12_n04_029 hasc_k12_n04_029 hgeom_k12_n04_029 hdet_k12_n04_029)) (sheet_k12_n04_030 hf hmeas_k12_n04_030 hasc_k12_n04_030 hgeom_k12_n04_030 hdet_k12_n04_030)
    _ = _ := by rw [←units_k12_n04]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k12_n04

end
end PrimeGap37.ExtM

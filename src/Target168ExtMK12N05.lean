import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k12_n05_000 : intRows 5 := ![![172228,172228,172228,172228,511088],![166632,172228,172228,172228,516684],![166632,166632,175026,175026,516684],![166632,166632,166632,183420,516684],![170829,170829,170829,170829,516684]]

def a_k12_n05_000 : digs 5 := ![56418240000000,25024680000000,25024680000000,25024680000000,25024680000000]

def plan_k12_n05_000 : MidPlan 5 3 := (.node 0 3 (.node 3 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k12_n05_000 : ∀ i, ∑ j, z_k12_n05_000 i j = 1200000 := by
  decide +kernel

theorem normalized_k12_n05_000 : normalized (scaleRows 1200000 z_k12_n05_000) :=
  normalized_of_rows (by decide) rows_k12_n05_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_000 : a_k12_n05_000 = fun i => ExtD.bitHeight 12 98303 4 4 1200000 (z_k12_n05_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_000 : wideNumer (10^18) plan_k12_n05_000 1200000 z_k12_n05_000 a_k12_n05_000 = some 152187294414575850185318928576456140522956800000000000000 := by
  decide +kernel

theorem chopped_k12_n05_000 : Chopped (scaleRows 1200000 z_k12_n05_000) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 12 98303 4 4 1200000 (z_k12_n05_000 i))) ((152187294414575850185318928576456140522956800000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000) := by
  rw [←height_k12_n05_000]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_000

theorem price_k12_n05_000 (hdet : (fullMatrix (scaleRows 1200000 z_k12_n05_000)).det = (1323867716720985600000:ℤ) / (1200000^5:ℤ)) :
    jac (scaleRows 1200000 z_k12_n05_000) * (normVol 4 * ((152187294414575850185318928576456140522956800000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000)) ≤
      (60528:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_000 hdet (by decide +kernel)

theorem sheet_k12_n05_000 (hf : FiniteKK 12 4) {D_k12_n05_000 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_000)
    (hasc : D_k12_n05_000 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_000, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 12) (finish x) 4 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 4))
    (hdet : (fullMatrix (scaleRows 1200000 z_k12_n05_000)).det = (1323867716720985600000:ℤ) / (1200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 1200000 z_k12_n05_000) ∩ D_k12_n05_000) ≤ (60528:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_000 1200000 z_k12_n05_000 (fun i => ExtD.bitHeight 12 98303 4 4 1200000 (z_k12_n05_000 i)) = some 152187294414575850185318928576456140522956800000000000000 := by
    rw [←height_k12_n05_000]
    exact evaluate_k12_n05_000
  have htracks : tracks 12 D_k12_n05_000 (scaleRows 1200000 z_k12_n05_000) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 12 98303 4 4 1200000 (z_k12_n05_000 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 98303) (q := 4) (r := 4)
      (P := ExtD.parents5_0) (d := 1200000) (Z := z_k12_n05_000) (D := D_k12_n05_000)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k12_n05_000 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 1200000) (e := 7200000000000000)
    (c := 152187294414575850185318928576456140522956800000000000000) (A := fun i => ExtD.bitHeight 12 98303 4 4 1200000 (z_k12_n05_000 i)) (Z := z_k12_n05_000) (D := D_k12_n05_000) (t := plan_k12_n05_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_000 htracks
  exact hp.trans (price_k12_n05_000 hdet)

#print axioms rows_k12_n05_000

#print axioms normalized_k12_n05_000

#print axioms height_k12_n05_000

#print axioms evaluate_k12_n05_000

#print axioms chopped_k12_n05_000

#print axioms price_k12_n05_000

#print axioms sheet_k12_n05_000

def z_k12_n05_001 : intRows 5 := ![![166632,166632,166632,350052,350052],![172228,172228,172228,341658,341658],![166632,175026,175026,341658,341658],![170829,170829,175026,341658,341658],![172228,172228,172228,338860,344456]]

def a_k12_n05_001 : digs 5 := ![-59041720800000000,-59230082160000000,-59230082160000000,-59230082160000000,-59230082160000000]

def plan_k12_n05_001 : MidPlan 5 3 := (.node 0 2 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k12_n05_001 : ∀ i, ∑ j, z_k12_n05_001 i j = 1200000 := by
  decide +kernel

theorem normalized_k12_n05_001 : normalized (scaleRows 1200000 z_k12_n05_001) :=
  normalized_of_rows (by decide) rows_k12_n05_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_001 : a_k12_n05_001 = fun i => ExtD.bitHeight 12 1513471 3 3 1200000 (z_k12_n05_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_001 : wideNumer (10^18) plan_k12_n05_001 1200000 z_k12_n05_001 a_k12_n05_001 = some 396971507423355281248629356342533392581075930265600000000000000 := by
  decide +kernel

theorem chopped_k12_n05_001 : Chopped (scaleRows 1200000 z_k12_n05_001) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 12 1513471 3 3 1200000 (z_k12_n05_001 i))) ((396971507423355281248629356342533392581075930265600000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000) := by
  rw [←height_k12_n05_001]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_001

theorem price_k12_n05_001 (hdet : (fullMatrix (scaleRows 1200000 z_k12_n05_001)).det = (-661933858360492800000:ℤ) / (1200000^5:ℤ)) :
    jac (scaleRows 1200000 z_k12_n05_001) * (normVol 4 * ((396971507423355281248629356342533392581075930265600000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000)) ≤
      (78940925192:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_001 hdet (by decide +kernel)

theorem sheet_k12_n05_001 (hf : FiniteKK 12 4) {D_k12_n05_001 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_001)
    (hasc : D_k12_n05_001 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_001, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 3))
    (hdet : (fullMatrix (scaleRows 1200000 z_k12_n05_001)).det = (-661933858360492800000:ℤ) / (1200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 1200000 z_k12_n05_001) ∩ D_k12_n05_001) ≤ (78940925192:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_001 1200000 z_k12_n05_001 (fun i => ExtD.bitHeight 12 1513471 3 3 1200000 (z_k12_n05_001 i)) = some 396971507423355281248629356342533392581075930265600000000000000 := by
    rw [←height_k12_n05_001]
    exact evaluate_k12_n05_001
  have htracks : tracks 12 D_k12_n05_001 (scaleRows 1200000 z_k12_n05_001) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 12 1513471 3 3 1200000 (z_k12_n05_001 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 1513471) (q := 3) (r := 3)
      (P := ExtD.parents5_2) (d := 1200000) (Z := z_k12_n05_001) (D := D_k12_n05_001)
      (by decide) (by decide) (by decide) ExtD.parents5_2_link
      (by decide) normalized_k12_n05_001 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 1200000) (e := 7200000000000000)
    (c := 396971507423355281248629356342533392581075930265600000000000000) (A := fun i => ExtD.bitHeight 12 1513471 3 3 1200000 (z_k12_n05_001 i)) (Z := z_k12_n05_001) (D := D_k12_n05_001) (t := plan_k12_n05_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_001 htracks
  exact hp.trans (price_k12_n05_001 hdet)

#print axioms rows_k12_n05_001

#print axioms normalized_k12_n05_001

#print axioms height_k12_n05_001

#print axioms evaluate_k12_n05_001

#print axioms chopped_k12_n05_001

#print axioms price_k12_n05_001

#print axioms sheet_k12_n05_001

def z_k12_n05_002 : intRows 5 := ![![27772,43057,43057,43057,43057],![33600,41600,41600,41600,41600],![29229,41600,43057,43057,43057],![30686,41600,41600,43057,43057],![30686,41600,41600,41600,44514]]

def a_k12_n05_002 : digs 5 := ![4912200000000000,4912200000000000,4912200000000000,4912200000000000,4912200000000000]

def plan_k12_n05_002 : MidPlan 5 3 := (.node 0 1 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k12_n05_002 : ∀ i, ∑ j, z_k12_n05_002 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_002 : normalized (scaleRows 200000 z_k12_n05_002) :=
  normalized_of_rows (by decide) rows_k12_n05_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_002 : a_k12_n05_002 = fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_002 : wideNumer (10^18) plan_k12_n05_002 200000 z_k12_n05_002 a_k12_n05_002 = some 15856936213798730903097349289325127680000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_002 : Chopped (scaleRows 200000 z_k12_n05_002) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_002 i))) ((15856936213798730903097349289325127680000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_002]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_002

theorem price_k12_n05_002 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_002)).det = (-1802595150720400000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_002) * (normVol 4 * ((15856936213798730903097349289325127680000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (2403834201:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_002 hdet (by decide +kernel)

theorem sheet_k12_n05_002 (hf : FiniteKK 12 4) {D_k12_n05_002 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_002)
    (hasc : D_k12_n05_002 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_002, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_002)).det = (-1802595150720400000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_002) ∩ D_k12_n05_002) ≤ (2403834201:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_002 200000 z_k12_n05_002 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_002 i)) = some 15856936213798730903097349289325127680000000000000000000000 := by
    rw [←height_k12_n05_002]
    exact evaluate_k12_n05_002
  have htracks : tracks 12 D_k12_n05_002 (scaleRows 200000 z_k12_n05_002) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_002 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_002) (D := D_k12_n05_002)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_002 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 15856936213798730903097349289325127680000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_002 i)) (Z := z_k12_n05_002) (D := D_k12_n05_002) (t := plan_k12_n05_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_002 htracks
  exact hp.trans (price_k12_n05_002 hdet)

#print axioms rows_k12_n05_002

#print axioms normalized_k12_n05_002

#print axioms height_k12_n05_002

#print axioms evaluate_k12_n05_002

#print axioms chopped_k12_n05_002

#print axioms price_k12_n05_002

#print axioms sheet_k12_n05_002

def z_k12_n05_003 : intRows 5 := ![![29747,41082,43057,43057,43057],![33600,41600,41600,41600,41600],![29229,41600,43057,43057,43057],![30686,41600,41600,43057,43057],![30686,41600,41600,41600,44514]]

def a_k12_n05_003 : digs 5 := ![4912200000000000,4912200000000000,4912200000000000,4912200000000000,4912200000000000]

def plan_k12_n05_003 : MidPlan 5 3 := (.node 1 2 (.node 2 4 (.node 0 4 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k12_n05_003 : ∀ i, ∑ j, z_k12_n05_003 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_003 : normalized (scaleRows 200000 z_k12_n05_003) :=
  normalized_of_rows (by decide) rows_k12_n05_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_003 : a_k12_n05_003 = fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_003 : wideNumer (10^18) plan_k12_n05_003 200000 z_k12_n05_003 a_k12_n05_003 = some 15485572722350608018949824001549383680000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_003 : Chopped (scaleRows 200000 z_k12_n05_003) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_003 i))) ((15485572722350608018949824001549383680000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_003]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_003

theorem price_k12_n05_003 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_003)).det = (640867733749600000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_003) * (normVol 4 * ((15485572722350608018949824001549383680000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (834608322:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_003 hdet (by decide +kernel)

theorem sheet_k12_n05_003 (hf : FiniteKK 12 4) {D_k12_n05_003 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_003)
    (hasc : D_k12_n05_003 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_003, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_003)).det = (640867733749600000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_003) ∩ D_k12_n05_003) ≤ (834608322:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_003 200000 z_k12_n05_003 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_003 i)) = some 15485572722350608018949824001549383680000000000000000000000 := by
    rw [←height_k12_n05_003]
    exact evaluate_k12_n05_003
  have htracks : tracks 12 D_k12_n05_003 (scaleRows 200000 z_k12_n05_003) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_003 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_003) (D := D_k12_n05_003)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_003 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 15485572722350608018949824001549383680000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_003 i)) (Z := z_k12_n05_003) (D := D_k12_n05_003) (t := plan_k12_n05_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_003 htracks
  exact hp.trans (price_k12_n05_003 hdet)

#print axioms rows_k12_n05_003

#print axioms normalized_k12_n05_003

#print axioms height_k12_n05_003

#print axioms evaluate_k12_n05_003

#print axioms chopped_k12_n05_003

#print axioms price_k12_n05_003

#print axioms sheet_k12_n05_003

def z_k12_n05_004 : intRows 5 := ![![29747,41082,43057,43057,43057],![33600,41600,41600,41600,41600],![30686,41600,41600,43057,43057],![30686,41600,41600,41600,44514],![31204,41082,41600,41600,44514]]

def a_k12_n05_004 : digs 5 := ![4912200000000000,4912200000000000,4912200000000000,4912200000000000,4912200000000000]

def plan_k12_n05_004 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 4 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k12_n05_004 : ∀ i, ∑ j, z_k12_n05_004 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_004 : normalized (scaleRows 200000 z_k12_n05_004) :=
  normalized_of_rows (by decide) rows_k12_n05_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_004 : a_k12_n05_004 = fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_004 : wideNumer (10^18) plan_k12_n05_004 200000 z_k12_n05_004 a_k12_n05_004 = some 15137978843239830586754636468314705920000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_004 : Chopped (scaleRows 200000 z_k12_n05_004) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_004 i))) ((15137978843239830586754636468314705920000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_004]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_004

theorem price_k12_n05_004 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_004)).det = (-640867733749600000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_004) * (normVol 4 * ((15137978843239830586754636468314705920000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (815874450:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_004 hdet (by decide +kernel)

theorem sheet_k12_n05_004 (hf : FiniteKK 12 4) {D_k12_n05_004 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_004)
    (hasc : D_k12_n05_004 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_004, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_004)).det = (-640867733749600000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_004) ∩ D_k12_n05_004) ≤ (815874450:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_004 200000 z_k12_n05_004 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_004 i)) = some 15137978843239830586754636468314705920000000000000000000000 := by
    rw [←height_k12_n05_004]
    exact evaluate_k12_n05_004
  have htracks : tracks 12 D_k12_n05_004 (scaleRows 200000 z_k12_n05_004) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_004 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_004) (D := D_k12_n05_004)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_004 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 15137978843239830586754636468314705920000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_004 i)) (Z := z_k12_n05_004) (D := D_k12_n05_004) (t := plan_k12_n05_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_004 htracks
  exact hp.trans (price_k12_n05_004 hdet)

#print axioms rows_k12_n05_004

#print axioms normalized_k12_n05_004

#print axioms height_k12_n05_004

#print axioms evaluate_k12_n05_004

#print axioms chopped_k12_n05_004

#print axioms price_k12_n05_004

#print axioms sheet_k12_n05_004

def z_k12_n05_005 : intRows 5 := ![![29747,41082,43057,43057,43057],![33600,41600,41600,41600,41600],![30686,41600,41600,43057,43057],![31204,41082,41600,43057,43057],![31204,41082,41600,41600,44514]]

def a_k12_n05_005 : digs 5 := ![4912200000000000,4912200000000000,4912200000000000,4912200000000000,4912200000000000]

def plan_k12_n05_005 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k12_n05_005 : ∀ i, ∑ j, z_k12_n05_005 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_005 : normalized (scaleRows 200000 z_k12_n05_005) :=
  normalized_of_rows (by decide) rows_k12_n05_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_005 : a_k12_n05_005 = fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_005 : wideNumer (10^18) plan_k12_n05_005 200000 z_k12_n05_005 a_k12_n05_005 = some 15120318527951772290352490587414758400000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_005 : Chopped (scaleRows 200000 z_k12_n05_005) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_005 i))) ((15120318527951772290352490587414758400000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_005]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_005

theorem price_k12_n05_005 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_005)).det = (640867733749600000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_005) * (normVol 4 * ((15120318527951772290352490587414758400000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (814922632:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_005 hdet (by decide +kernel)

theorem sheet_k12_n05_005 (hf : FiniteKK 12 4) {D_k12_n05_005 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_005)
    (hasc : D_k12_n05_005 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_005, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_005)).det = (640867733749600000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_005) ∩ D_k12_n05_005) ≤ (814922632:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_005 200000 z_k12_n05_005 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_005 i)) = some 15120318527951772290352490587414758400000000000000000000000 := by
    rw [←height_k12_n05_005]
    exact evaluate_k12_n05_005
  have htracks : tracks 12 D_k12_n05_005 (scaleRows 200000 z_k12_n05_005) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_005 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_005) (D := D_k12_n05_005)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_005 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 15120318527951772290352490587414758400000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_005 i)) (Z := z_k12_n05_005) (D := D_k12_n05_005) (t := plan_k12_n05_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_005 htracks
  exact hp.trans (price_k12_n05_005 hdet)

#print axioms rows_k12_n05_005

#print axioms normalized_k12_n05_005

#print axioms height_k12_n05_005

#print axioms evaluate_k12_n05_005

#print axioms chopped_k12_n05_005

#print axioms price_k12_n05_005

#print axioms sheet_k12_n05_005

def z_k12_n05_006 : intRows 5 := ![![29747,41082,43057,43057,43057],![33600,41600,41600,41600,41600],![34118,41082,41600,41600,41600],![31204,41082,41600,43057,43057],![31204,41082,41600,41600,44514]]

def a_k12_n05_006 : digs 5 := ![4912200000000000,4912200000000000,4912200000000000,4912200000000000,4912200000000000]

def plan_k12_n05_006 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k12_n05_006 : ∀ i, ∑ j, z_k12_n05_006 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_006 : normalized (scaleRows 200000 z_k12_n05_006) :=
  normalized_of_rows (by decide) rows_k12_n05_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_006 : a_k12_n05_006 = fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_006 : wideNumer (10^18) plan_k12_n05_006 200000 z_k12_n05_006 a_k12_n05_006 = some 14513961782259040853822599606000896000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_006 : Chopped (scaleRows 200000 z_k12_n05_006) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_006 i))) ((14513961782259040853822599606000896000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_006]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_006

theorem price_k12_n05_006 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_006)).det = (-640867733749600000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_006) * (normVol 4 * ((14513961782259040853822599606000896000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (782242511:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_006 hdet (by decide +kernel)

theorem sheet_k12_n05_006 (hf : FiniteKK 12 4) {D_k12_n05_006 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_006)
    (hasc : D_k12_n05_006 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_006, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_006)).det = (-640867733749600000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_006) ∩ D_k12_n05_006) ≤ (782242511:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_006 200000 z_k12_n05_006 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_006 i)) = some 14513961782259040853822599606000896000000000000000000000000 := by
    rw [←height_k12_n05_006]
    exact evaluate_k12_n05_006
  have htracks : tracks 12 D_k12_n05_006 (scaleRows 200000 z_k12_n05_006) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_006 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_006) (D := D_k12_n05_006)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_006 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 14513961782259040853822599606000896000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_006 i)) (Z := z_k12_n05_006) (D := D_k12_n05_006) (t := plan_k12_n05_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_006 htracks
  exact hp.trans (price_k12_n05_006 hdet)

#print axioms rows_k12_n05_006

#print axioms normalized_k12_n05_006

#print axioms height_k12_n05_006

#print axioms evaluate_k12_n05_006

#print axioms chopped_k12_n05_006

#print axioms price_k12_n05_006

#print axioms sheet_k12_n05_006

def z_k12_n05_007 : intRows 5 := ![![31722,41082,41082,43057,43057],![33600,41600,41600,41600,41600],![30686,41600,41600,43057,43057],![30686,41600,41600,41600,44514],![31204,41082,41600,41600,44514]]

def a_k12_n05_007 : digs 5 := ![4912200000000000,4912200000000000,4912200000000000,4912200000000000,4912200000000000]

def plan_k12_n05_007 : MidPlan 5 3 := (.node 1 3 (.node 0 3 (.node 2 4 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 1 4 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)))

theorem rows_k12_n05_007 : ∀ i, ∑ j, z_k12_n05_007 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_007 : normalized (scaleRows 200000 z_k12_n05_007) :=
  normalized_of_rows (by decide) rows_k12_n05_007

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_007 : a_k12_n05_007 = fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_007 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_007 : wideNumer (10^18) plan_k12_n05_007 200000 z_k12_n05_007 a_k12_n05_007 = some 14805281323440963761997083927291827200000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_007 : Chopped (scaleRows 200000 z_k12_n05_007) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_007 i))) ((14805281323440963761997083927291827200000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_007]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_007

theorem price_k12_n05_007 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_007)).det = (227844534030400000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_007) * (normVol 4 * ((14805281323440963761997083927291827200000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (283688879:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_007 hdet (by decide +kernel)

theorem sheet_k12_n05_007 (hf : FiniteKK 12 4) {D_k12_n05_007 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_007)
    (hasc : D_k12_n05_007 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_007, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_007)).det = (227844534030400000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_007) ∩ D_k12_n05_007) ≤ (283688879:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_007 200000 z_k12_n05_007 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_007 i)) = some 14805281323440963761997083927291827200000000000000000000000 := by
    rw [←height_k12_n05_007]
    exact evaluate_k12_n05_007
  have htracks : tracks 12 D_k12_n05_007 (scaleRows 200000 z_k12_n05_007) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_007 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_007) (D := D_k12_n05_007)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_007 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 14805281323440963761997083927291827200000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_007 i)) (Z := z_k12_n05_007) (D := D_k12_n05_007) (t := plan_k12_n05_007)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_007 htracks
  exact hp.trans (price_k12_n05_007 hdet)

#print axioms rows_k12_n05_007

#print axioms normalized_k12_n05_007

#print axioms height_k12_n05_007

#print axioms evaluate_k12_n05_007

#print axioms chopped_k12_n05_007

#print axioms price_k12_n05_007

#print axioms sheet_k12_n05_007

def z_k12_n05_008 : intRows 5 := ![![31722,41082,41082,43057,43057],![33600,41600,41600,41600,41600],![30686,41600,41600,43057,43057],![31204,41082,41600,43057,43057],![31204,41082,41600,41600,44514]]

def a_k12_n05_008 : digs 5 := ![4912200000000000,4912200000000000,4912200000000000,4912200000000000,4912200000000000]

def plan_k12_n05_008 : MidPlan 5 3 := (.node 1 4 (.node 1 2 (.node 0 4 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)))

theorem rows_k12_n05_008 : ∀ i, ∑ j, z_k12_n05_008 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_008 : normalized (scaleRows 200000 z_k12_n05_008) :=
  normalized_of_rows (by decide) rows_k12_n05_008

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_008 : a_k12_n05_008 = fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_008 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_008 : wideNumer (10^18) plan_k12_n05_008 200000 z_k12_n05_008 a_k12_n05_008 = some 14787533011198694921475327961721256960000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_008 : Chopped (scaleRows 200000 z_k12_n05_008) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_008 i))) ((14787533011198694921475327961721256960000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_008]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_008

theorem price_k12_n05_008 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_008)).det = (-227844534030400000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_008) * (normVol 4 * ((14787533011198694921475327961721256960000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (283348798:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_008 hdet (by decide +kernel)

theorem sheet_k12_n05_008 (hf : FiniteKK 12 4) {D_k12_n05_008 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_008)
    (hasc : D_k12_n05_008 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_008, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_008)).det = (-227844534030400000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_008) ∩ D_k12_n05_008) ≤ (283348798:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_008 200000 z_k12_n05_008 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_008 i)) = some 14787533011198694921475327961721256960000000000000000000000 := by
    rw [←height_k12_n05_008]
    exact evaluate_k12_n05_008
  have htracks : tracks 12 D_k12_n05_008 (scaleRows 200000 z_k12_n05_008) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_008 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_008) (D := D_k12_n05_008)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_008 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 14787533011198694921475327961721256960000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_008 i)) (Z := z_k12_n05_008) (D := D_k12_n05_008) (t := plan_k12_n05_008)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_008 htracks
  exact hp.trans (price_k12_n05_008 hdet)

#print axioms rows_k12_n05_008

#print axioms normalized_k12_n05_008

#print axioms height_k12_n05_008

#print axioms evaluate_k12_n05_008

#print axioms chopped_k12_n05_008

#print axioms price_k12_n05_008

#print axioms sheet_k12_n05_008

def z_k12_n05_009 : intRows 5 := ![![31722,41082,41082,43057,43057],![33600,41600,41600,41600,41600],![34118,41082,41600,41600,41600],![31204,41082,41600,43057,43057],![31204,41082,41600,41600,44514]]

def a_k12_n05_009 : digs 5 := ![4912200000000000,4912200000000000,4912200000000000,4912200000000000,4912200000000000]

def plan_k12_n05_009 : MidPlan 5 3 := (.node 2 4 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_009 : ∀ i, ∑ j, z_k12_n05_009 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_009 : normalized (scaleRows 200000 z_k12_n05_009) :=
  normalized_of_rows (by decide) rows_k12_n05_009

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_009 : a_k12_n05_009 = fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_009 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_009 : wideNumer (10^18) plan_k12_n05_009 200000 z_k12_n05_009 a_k12_n05_009 = some 14197503119557482880207242928971770880000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_009 : Chopped (scaleRows 200000 z_k12_n05_009) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_009 i))) ((14197503119557482880207242928971770880000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_009]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_009

theorem price_k12_n05_009 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_009)).det = (227844534030400000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_009) * (normVol 4 * ((14197503119557482880207242928971770880000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (272043040:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_009 hdet (by decide +kernel)

theorem sheet_k12_n05_009 (hf : FiniteKK 12 4) {D_k12_n05_009 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_009)
    (hasc : D_k12_n05_009 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_009, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_009)).det = (227844534030400000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_009) ∩ D_k12_n05_009) ≤ (272043040:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_009 200000 z_k12_n05_009 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_009 i)) = some 14197503119557482880207242928971770880000000000000000000000 := by
    rw [←height_k12_n05_009]
    exact evaluate_k12_n05_009
  have htracks : tracks 12 D_k12_n05_009 (scaleRows 200000 z_k12_n05_009) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_009 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_009) (D := D_k12_n05_009)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_009 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 14197503119557482880207242928971770880000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_009 i)) (Z := z_k12_n05_009) (D := D_k12_n05_009) (t := plan_k12_n05_009)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_009 htracks
  exact hp.trans (price_k12_n05_009 hdet)

#print axioms rows_k12_n05_009

#print axioms normalized_k12_n05_009

#print axioms height_k12_n05_009

#print axioms evaluate_k12_n05_009

#print axioms chopped_k12_n05_009

#print axioms price_k12_n05_009

#print axioms sheet_k12_n05_009

def z_k12_n05_010 : intRows 5 := ![![31722,41082,41082,43057,43057],![33600,41600,41600,41600,41600],![30686,41600,41600,41600,44514],![31204,41082,41600,41600,44514],![31722,41082,41082,41600,44514]]

def a_k12_n05_010 : digs 5 := ![4912200000000000,4912200000000000,4912200000000000,4912200000000000,4912200000000000]

def plan_k12_n05_010 : MidPlan 5 3 := (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k12_n05_010 : ∀ i, ∑ j, z_k12_n05_010 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_010 : normalized (scaleRows 200000 z_k12_n05_010) :=
  normalized_of_rows (by decide) rows_k12_n05_010

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_010 : a_k12_n05_010 = fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_010 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_010 : wideNumer (10^18) plan_k12_n05_010 200000 z_k12_n05_010 a_k12_n05_010 = some 14784302766225758595496101517967539200000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_010 : Chopped (scaleRows 200000 z_k12_n05_010) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_010 i))) ((14784302766225758595496101517967539200000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_010]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_010

theorem price_k12_n05_010 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_010)).det = (-227844534030400000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_010) * (normVol 4 * ((14784302766225758595496101517967539200000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (283286902:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_010 hdet (by decide +kernel)

theorem sheet_k12_n05_010 (hf : FiniteKK 12 4) {D_k12_n05_010 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_010)
    (hasc : D_k12_n05_010 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_010, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_010)).det = (-227844534030400000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_010) ∩ D_k12_n05_010) ≤ (283286902:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_010 200000 z_k12_n05_010 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_010 i)) = some 14784302766225758595496101517967539200000000000000000000000 := by
    rw [←height_k12_n05_010]
    exact evaluate_k12_n05_010
  have htracks : tracks 12 D_k12_n05_010 (scaleRows 200000 z_k12_n05_010) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_010 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_010) (D := D_k12_n05_010)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_010 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 14784302766225758595496101517967539200000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_010 i)) (Z := z_k12_n05_010) (D := D_k12_n05_010) (t := plan_k12_n05_010)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_010 htracks
  exact hp.trans (price_k12_n05_010 hdet)

#print axioms rows_k12_n05_010

#print axioms normalized_k12_n05_010

#print axioms height_k12_n05_010

#print axioms evaluate_k12_n05_010

#print axioms chopped_k12_n05_010

#print axioms price_k12_n05_010

#print axioms sheet_k12_n05_010

def z_k12_n05_011 : intRows 5 := ![![31722,41082,41082,43057,43057],![33600,41600,41600,41600,41600],![34118,41082,41600,41600,41600],![31204,41082,41600,41600,44514],![31722,41082,41082,41600,44514]]

def a_k12_n05_011 : digs 5 := ![4912200000000000,4912200000000000,4912200000000000,4912200000000000,4912200000000000]

def plan_k12_n05_011 : MidPlan 5 3 := (.node 2 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 2 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_011 : ∀ i, ∑ j, z_k12_n05_011 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_011 : normalized (scaleRows 200000 z_k12_n05_011) :=
  normalized_of_rows (by decide) rows_k12_n05_011

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_011 : a_k12_n05_011 = fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_011 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_011 : wideNumer (10^18) plan_k12_n05_011 200000 z_k12_n05_011 a_k12_n05_011 = some 14189368760799792970881690064234368000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_011 : Chopped (scaleRows 200000 z_k12_n05_011) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_011 i))) ((14189368760799792970881690064234368000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_011]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_011

theorem price_k12_n05_011 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_011)).det = (227844534030400000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_011) * (normVol 4 * ((14189368760799792970881690064234368000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (271887175:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_011 hdet (by decide +kernel)

theorem sheet_k12_n05_011 (hf : FiniteKK 12 4) {D_k12_n05_011 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_011)
    (hasc : D_k12_n05_011 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_011, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_011)).det = (227844534030400000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_011) ∩ D_k12_n05_011) ≤ (271887175:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_011 200000 z_k12_n05_011 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_011 i)) = some 14189368760799792970881690064234368000000000000000000000000 := by
    rw [←height_k12_n05_011]
    exact evaluate_k12_n05_011
  have htracks : tracks 12 D_k12_n05_011 (scaleRows 200000 z_k12_n05_011) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_011 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_011) (D := D_k12_n05_011)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_011 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 14189368760799792970881690064234368000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_011 i)) (Z := z_k12_n05_011) (D := D_k12_n05_011) (t := plan_k12_n05_011)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_011 htracks
  exact hp.trans (price_k12_n05_011 hdet)

#print axioms rows_k12_n05_011

#print axioms normalized_k12_n05_011

#print axioms height_k12_n05_011

#print axioms evaluate_k12_n05_011

#print axioms chopped_k12_n05_011

#print axioms price_k12_n05_011

#print axioms sheet_k12_n05_011

def z_k12_n05_012 : intRows 5 := ![![31722,41082,41082,43057,43057],![33600,41600,41600,41600,41600],![34118,41082,41600,41600,41600],![34636,41082,41082,41600,41600],![31722,41082,41082,41600,44514]]

def a_k12_n05_012 : digs 5 := ![4912200000000000,4912200000000000,4912200000000000,4912200000000000,4912200000000000]

def plan_k12_n05_012 : MidPlan 5 3 := (.node 3 4 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_012 : ∀ i, ∑ j, z_k12_n05_012 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_012 : normalized (scaleRows 200000 z_k12_n05_012) :=
  normalized_of_rows (by decide) rows_k12_n05_012

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_012 : a_k12_n05_012 = fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_012 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_012 : wideNumer (10^18) plan_k12_n05_012 200000 z_k12_n05_012 a_k12_n05_012 = some 13619515148301204609042783976825512960000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_012 : Chopped (scaleRows 200000 z_k12_n05_012) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_012 i))) ((13619515148301204609042783976825512960000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_012]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_012

theorem price_k12_n05_012 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_012)).det = (-227844534030400000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_012) * (normVol 4 * ((13619515148301204609042783976825512960000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (260968022:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_012 hdet (by decide +kernel)

theorem sheet_k12_n05_012 (hf : FiniteKK 12 4) {D_k12_n05_012 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_012)
    (hasc : D_k12_n05_012 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_012, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_012)).det = (-227844534030400000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_012) ∩ D_k12_n05_012) ≤ (260968022:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_012 200000 z_k12_n05_012 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_012 i)) = some 13619515148301204609042783976825512960000000000000000000000 := by
    rw [←height_k12_n05_012]
    exact evaluate_k12_n05_012
  have htracks : tracks 12 D_k12_n05_012 (scaleRows 200000 z_k12_n05_012) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_012 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_012) (D := D_k12_n05_012)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_012 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 13619515148301204609042783976825512960000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 1 5 200000 (z_k12_n05_012 i)) (Z := z_k12_n05_012) (D := D_k12_n05_012) (t := plan_k12_n05_012)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_012 htracks
  exact hp.trans (price_k12_n05_012 hdet)

#print axioms rows_k12_n05_012

#print axioms normalized_k12_n05_012

#print axioms height_k12_n05_012

#print axioms evaluate_k12_n05_012

#print axioms chopped_k12_n05_012

#print axioms price_k12_n05_012

#print axioms sheet_k12_n05_012

def z_k12_n05_013 : intRows 5 := ![![15861,20541,20541,20541,22516],![16800,20800,20800,20800,20800],![15343,20800,20800,20800,22257],![15602,20541,20800,20800,22257],![15861,20541,20541,20800,22257]]

def a_k12_n05_013 : digs 5 := ![2456100000000000,2456100000000000,2456100000000000,2456100000000000,2456100000000000]

def plan_k12_n05_013 : MidPlan 5 3 := (.node 1 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_013 : ∀ i, ∑ j, z_k12_n05_013 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n05_013 : normalized (scaleRows 100000 z_k12_n05_013) :=
  normalized_of_rows (by decide) rows_k12_n05_013

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_013 : a_k12_n05_013 = fun i => ExtD.bitHeight 12 18290559 1 5 100000 (z_k12_n05_013 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_013 : wideNumer (10^18) plan_k12_n05_013 100000 z_k12_n05_013 a_k12_n05_013 = some 3721379316779026596515033101757817600000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_013 : Chopped (scaleRows 100000 z_k12_n05_013) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 100000 (z_k12_n05_013 i))) ((3721379316779026596515033101757817600000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k12_n05_013]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_013

theorem price_k12_n05_013 (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_013)).det = (2531388740300000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k12_n05_013) * (normVol 4 * ((3721379316779026596515033101757817600000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (101405098:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_013 hdet (by decide +kernel)

theorem sheet_k12_n05_013 (hf : FiniteKK 12 4) {D_k12_n05_013 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_013)
    (hasc : D_k12_n05_013 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_013, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_013)).det = (2531388740300000:ℤ) / (100000^5:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n05_013) ∩ D_k12_n05_013) ≤ (101405098:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_013 100000 z_k12_n05_013 (fun i => ExtD.bitHeight 12 18290559 1 5 100000 (z_k12_n05_013 i)) = some 3721379316779026596515033101757817600000000000000000000000 := by
    rw [←height_k12_n05_013]
    exact evaluate_k12_n05_013
  have htracks : tracks 12 D_k12_n05_013 (scaleRows 100000 z_k12_n05_013) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 100000 (z_k12_n05_013 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k12_n05_013) (D := D_k12_n05_013)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_013 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 3721379316779026596515033101757817600000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 1 5 100000 (z_k12_n05_013 i)) (Z := z_k12_n05_013) (D := D_k12_n05_013) (t := plan_k12_n05_013)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_013 htracks
  exact hp.trans (price_k12_n05_013 hdet)

#print axioms rows_k12_n05_013

#print axioms normalized_k12_n05_013

#print axioms height_k12_n05_013

#print axioms evaluate_k12_n05_013

#print axioms chopped_k12_n05_013

#print axioms price_k12_n05_013

#print axioms sheet_k12_n05_013

def z_k12_n05_014 : intRows 5 := ![![15861,20541,20541,20541,22516],![16800,20800,20800,20800,20800],![17059,20541,20800,20800,20800],![15602,20541,20800,20800,22257],![15861,20541,20541,20800,22257]]

def a_k12_n05_014 : digs 5 := ![2456100000000000,2456100000000000,2456100000000000,2456100000000000,2456100000000000]

def plan_k12_n05_014 : MidPlan 5 3 := (.node 0 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_014 : ∀ i, ∑ j, z_k12_n05_014 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n05_014 : normalized (scaleRows 100000 z_k12_n05_014) :=
  normalized_of_rows (by decide) rows_k12_n05_014

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_014 : a_k12_n05_014 = fun i => ExtD.bitHeight 12 18290559 1 5 100000 (z_k12_n05_014 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_014 : wideNumer (10^18) plan_k12_n05_014 100000 z_k12_n05_014 a_k12_n05_014 = some 3571741588875430148847353596575283200000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_014 : Chopped (scaleRows 100000 z_k12_n05_014) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 100000 (z_k12_n05_014 i))) ((3571741588875430148847353596575283200000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k12_n05_014]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_014

theorem price_k12_n05_014 (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_014)).det = (-2531388740300000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k12_n05_014) * (normVol 4 * ((3571741588875430148847353596575283200000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (97327570:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_014 hdet (by decide +kernel)

theorem sheet_k12_n05_014 (hf : FiniteKK 12 4) {D_k12_n05_014 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_014)
    (hasc : D_k12_n05_014 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_014, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_014)).det = (-2531388740300000:ℤ) / (100000^5:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n05_014) ∩ D_k12_n05_014) ≤ (97327570:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_014 100000 z_k12_n05_014 (fun i => ExtD.bitHeight 12 18290559 1 5 100000 (z_k12_n05_014 i)) = some 3571741588875430148847353596575283200000000000000000000000 := by
    rw [←height_k12_n05_014]
    exact evaluate_k12_n05_014
  have htracks : tracks 12 D_k12_n05_014 (scaleRows 100000 z_k12_n05_014) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 100000 (z_k12_n05_014 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k12_n05_014) (D := D_k12_n05_014)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_014 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 3571741588875430148847353596575283200000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 1 5 100000 (z_k12_n05_014 i)) (Z := z_k12_n05_014) (D := D_k12_n05_014) (t := plan_k12_n05_014)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_014 htracks
  exact hp.trans (price_k12_n05_014 hdet)

#print axioms rows_k12_n05_014

#print axioms normalized_k12_n05_014

#print axioms height_k12_n05_014

#print axioms evaluate_k12_n05_014

#print axioms chopped_k12_n05_014

#print axioms price_k12_n05_014

#print axioms sheet_k12_n05_014

def z_k12_n05_015 : intRows 5 := ![![15861,20541,20541,20541,22516],![16800,20800,20800,20800,20800],![17059,20541,20800,20800,20800],![17318,20541,20541,20800,20800],![15861,20541,20541,20800,22257]]

def a_k12_n05_015 : digs 5 := ![2456100000000000,2456100000000000,2456100000000000,2456100000000000,2456100000000000]

def plan_k12_n05_015 : MidPlan 5 3 := (.node 0 3 (.node 3 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k12_n05_015 : ∀ i, ∑ j, z_k12_n05_015 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n05_015 : normalized (scaleRows 100000 z_k12_n05_015) :=
  normalized_of_rows (by decide) rows_k12_n05_015

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_015 : a_k12_n05_015 = fun i => ExtD.bitHeight 12 18290559 1 5 100000 (z_k12_n05_015 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_015 : wideNumer (10^18) plan_k12_n05_015 100000 z_k12_n05_015 a_k12_n05_015 = some 3428722547543444297858960638892705280000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_015 : Chopped (scaleRows 100000 z_k12_n05_015) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 100000 (z_k12_n05_015 i))) ((3428722547543444297858960638892705280000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k12_n05_015]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_015

theorem price_k12_n05_015 (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_015)).det = (2531388740300000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k12_n05_015) * (normVol 4 * ((3428722547543444297858960638892705280000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (93430396:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_015 hdet (by decide +kernel)

theorem sheet_k12_n05_015 (hf : FiniteKK 12 4) {D_k12_n05_015 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_015)
    (hasc : D_k12_n05_015 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_015, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_015)).det = (2531388740300000:ℤ) / (100000^5:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n05_015) ∩ D_k12_n05_015) ≤ (93430396:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_015 100000 z_k12_n05_015 (fun i => ExtD.bitHeight 12 18290559 1 5 100000 (z_k12_n05_015 i)) = some 3428722547543444297858960638892705280000000000000000000000 := by
    rw [←height_k12_n05_015]
    exact evaluate_k12_n05_015
  have htracks : tracks 12 D_k12_n05_015 (scaleRows 100000 z_k12_n05_015) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 100000 (z_k12_n05_015 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k12_n05_015) (D := D_k12_n05_015)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_015 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 3428722547543444297858960638892705280000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 1 5 100000 (z_k12_n05_015 i)) (Z := z_k12_n05_015) (D := D_k12_n05_015) (t := plan_k12_n05_015)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_015 htracks
  exact hp.trans (price_k12_n05_015 hdet)

#print axioms rows_k12_n05_015

#print axioms normalized_k12_n05_015

#print axioms height_k12_n05_015

#print axioms evaluate_k12_n05_015

#print axioms chopped_k12_n05_015

#print axioms price_k12_n05_015

#print axioms sheet_k12_n05_015

def z_k12_n05_016 : intRows 5 := ![![15861,20541,20541,20541,22516],![16800,20800,20800,20800,20800],![17059,20541,20800,20800,20800],![17318,20541,20541,20800,20800],![17577,20541,20541,20541,20800]]

def a_k12_n05_016 : digs 5 := ![2456100000000000,2456100000000000,2456100000000000,2456100000000000,2456100000000000]

def plan_k12_n05_016 : MidPlan 5 3 := (.node 0 4 (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_016 : ∀ i, ∑ j, z_k12_n05_016 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n05_016 : normalized (scaleRows 100000 z_k12_n05_016) :=
  normalized_of_rows (by decide) rows_k12_n05_016

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_016 : a_k12_n05_016 = fun i => ExtD.bitHeight 12 18290559 1 5 100000 (z_k12_n05_016 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_016 : wideNumer (10^18) plan_k12_n05_016 100000 z_k12_n05_016 a_k12_n05_016 = some 3291856981499827141764526357968533760000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_016 : Chopped (scaleRows 100000 z_k12_n05_016) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 100000 (z_k12_n05_016 i))) ((3291856981499827141764526357968533760000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k12_n05_016]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_016

theorem price_k12_n05_016 (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_016)).det = (-2981374796400000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k12_n05_016) * (normVol 4 * ((3291856981499827141764526357968533760000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (105646360:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_016 hdet (by decide +kernel)

theorem sheet_k12_n05_016 (hf : FiniteKK 12 4) {D_k12_n05_016 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_016)
    (hasc : D_k12_n05_016 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_016, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_016)).det = (-2981374796400000:ℤ) / (100000^5:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n05_016) ∩ D_k12_n05_016) ≤ (105646360:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_016 100000 z_k12_n05_016 (fun i => ExtD.bitHeight 12 18290559 1 5 100000 (z_k12_n05_016 i)) = some 3291856981499827141764526357968533760000000000000000000000 := by
    rw [←height_k12_n05_016]
    exact evaluate_k12_n05_016
  have htracks : tracks 12 D_k12_n05_016 (scaleRows 100000 z_k12_n05_016) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 100000 (z_k12_n05_016 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k12_n05_016) (D := D_k12_n05_016)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_016 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 3291856981499827141764526357968533760000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 1 5 100000 (z_k12_n05_016 i)) (Z := z_k12_n05_016) (D := D_k12_n05_016) (t := plan_k12_n05_016)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_016 htracks
  exact hp.trans (price_k12_n05_016 hdet)

#print axioms rows_k12_n05_016

#print axioms normalized_k12_n05_016

#print axioms height_k12_n05_016

#print axioms evaluate_k12_n05_016

#print axioms chopped_k12_n05_016

#print axioms price_k12_n05_016

#print axioms sheet_k12_n05_016

def z_k12_n05_017 : intRows 5 := ![![17836,20541,20541,20541,20541],![16800,20800,20800,20800,20800],![17059,20541,20800,20800,20800],![17318,20541,20541,20800,20800],![17577,20541,20541,20541,20800]]

def a_k12_n05_017 : digs 5 := ![2456100000000000,2456100000000000,2456100000000000,2456100000000000,2456100000000000]

def plan_k12_n05_017 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k12_n05_017 : ∀ i, ∑ j, z_k12_n05_017 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n05_017 : normalized (scaleRows 100000 z_k12_n05_017) :=
  normalized_of_rows (by decide) rows_k12_n05_017

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_017 : a_k12_n05_017 = fun i => ExtD.bitHeight 12 18290559 1 5 100000 (z_k12_n05_017 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_017 : wideNumer (10^18) plan_k12_n05_017 100000 z_k12_n05_017 a_k12_n05_017 = some 3138406860158923996756198552517084160000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_017 : Chopped (scaleRows 100000 z_k12_n05_017) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 100000 (z_k12_n05_017 i))) ((3138406860158923996756198552517084160000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k12_n05_017]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_017

theorem price_k12_n05_017 (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_017)).det = (449986056100000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k12_n05_017) * (normVol 4 * ((3138406860158923996756198552517084160000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (15202161:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_017 hdet (by decide +kernel)

theorem sheet_k12_n05_017 (hf : FiniteKK 12 4) {D_k12_n05_017 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_017)
    (hasc : D_k12_n05_017 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_017, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_017)).det = (449986056100000:ℤ) / (100000^5:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n05_017) ∩ D_k12_n05_017) ≤ (15202161:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_017 100000 z_k12_n05_017 (fun i => ExtD.bitHeight 12 18290559 1 5 100000 (z_k12_n05_017 i)) = some 3138406860158923996756198552517084160000000000000000000000 := by
    rw [←height_k12_n05_017]
    exact evaluate_k12_n05_017
  have htracks : tracks 12 D_k12_n05_017 (scaleRows 100000 z_k12_n05_017) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 1 5 100000 (z_k12_n05_017 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k12_n05_017) (D := D_k12_n05_017)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_017 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 3138406860158923996756198552517084160000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 1 5 100000 (z_k12_n05_017 i)) (Z := z_k12_n05_017) (D := D_k12_n05_017) (t := plan_k12_n05_017)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_017 htracks
  exact hp.trans (price_k12_n05_017 hdet)

#print axioms rows_k12_n05_017

#print axioms normalized_k12_n05_017

#print axioms height_k12_n05_017

#print axioms evaluate_k12_n05_017

#print axioms chopped_k12_n05_017

#print axioms price_k12_n05_017

#print axioms sheet_k12_n05_017

def z_k12_n05_018 : intRows 5 := ![![70829,70829,86114,86114,86114],![59494,82164,86114,86114,86114],![68236,82164,83200,83200,83200],![62408,82164,83200,86114,86114],![62408,82164,83200,83200,89028]]

def a_k12_n05_018 : digs 5 := ![-10544400000000000,-10544400000000000,-10544400000000000,-10544400000000000,-10544400000000000]

def plan_k12_n05_018 : MidPlan 5 3 := (.node 0 1 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k12_n05_018 : ∀ i, ∑ j, z_k12_n05_018 i j = 400000 := by
  decide +kernel

theorem normalized_k12_n05_018 : normalized (scaleRows 400000 z_k12_n05_018) :=
  normalized_of_rows (by decide) rows_k12_n05_018

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_018 : a_k12_n05_018 = fun i => ExtD.bitHeight 12 18290559 2 5 400000 (z_k12_n05_018 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_018 : wideNumer (10^18) plan_k12_n05_018 400000 z_k12_n05_018 a_k12_n05_018 = some 70828832002352781070985535139369697280000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_018 : Chopped (scaleRows 400000 z_k12_n05_018) (scaleVec 2400000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 400000 (z_k12_n05_018 i))) ((70828832002352781070985535139369697280000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000) := by
  rw [←height_k12_n05_018]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_018

theorem price_k12_n05_018 (hdet : (fullMatrix (scaleRows 400000 z_k12_n05_018)).det = (-224377938596192000000:ℤ) / (400000^5:ℤ)) :
    jac (scaleRows 400000 z_k12_n05_018) * (normVol 4 * ((70828832002352781070985535139369697280000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000)) ≤
      (10441605875:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_018 hdet (by decide +kernel)

theorem sheet_k12_n05_018 (hf : FiniteKK 12 4) {D_k12_n05_018 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_018)
    (hasc : D_k12_n05_018 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_018, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 400000 z_k12_n05_018)).det = (-224377938596192000000:ℤ) / (400000^5:ℤ)) :
    sheet 12 (shell (scaleRows 400000 z_k12_n05_018) ∩ D_k12_n05_018) ≤ (10441605875:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_018 400000 z_k12_n05_018 (fun i => ExtD.bitHeight 12 18290559 2 5 400000 (z_k12_n05_018 i)) = some 70828832002352781070985535139369697280000000000000000000000 := by
    rw [←height_k12_n05_018]
    exact evaluate_k12_n05_018
  have htracks : tracks 12 D_k12_n05_018 (scaleRows 400000 z_k12_n05_018) (scaleVec 2400000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 400000 (z_k12_n05_018 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 400000) (Z := z_k12_n05_018) (D := D_k12_n05_018)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_018 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 400000) (e := 2400000000000000)
    (c := 70828832002352781070985535139369697280000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 400000 (z_k12_n05_018 i)) (Z := z_k12_n05_018) (D := D_k12_n05_018) (t := plan_k12_n05_018)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_018 htracks
  exact hp.trans (price_k12_n05_018 hdet)

#print axioms rows_k12_n05_018

#print axioms normalized_k12_n05_018

#print axioms height_k12_n05_018

#print axioms evaluate_k12_n05_018

#print axioms chopped_k12_n05_018

#print axioms price_k12_n05_018

#print axioms sheet_k12_n05_018

def z_k12_n05_019 : intRows 5 := ![![70829,70829,86114,86114,86114],![68236,82164,83200,83200,83200],![62408,82164,83200,86114,86114],![62408,82164,83200,83200,89028],![72286,72286,83200,83200,89028]]

def a_k12_n05_019 : digs 5 := ![-10544400000000000,-10544400000000000,-10544400000000000,-10544400000000000,-10544400000000000]

def plan_k12_n05_019 : MidPlan 5 3 := (.node 0 3 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 2 4 (.node 0 1 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_019 : ∀ i, ∑ j, z_k12_n05_019 i j = 400000 := by
  decide +kernel

theorem normalized_k12_n05_019 : normalized (scaleRows 400000 z_k12_n05_019) :=
  normalized_of_rows (by decide) rows_k12_n05_019

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_019 : a_k12_n05_019 = fun i => ExtD.bitHeight 12 18290559 2 5 400000 (z_k12_n05_019 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_019 : wideNumer (10^18) plan_k12_n05_019 400000 z_k12_n05_019 a_k12_n05_019 = some 69009654525625695151966281417435340800000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_019 : Chopped (scaleRows 400000 z_k12_n05_019) (scaleVec 2400000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 400000 (z_k12_n05_019 i))) ((69009654525625695151966281417435340800000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000) := by
  rw [←height_k12_n05_019]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_019

theorem price_k12_n05_019 (hdet : (fullMatrix (scaleRows 400000 z_k12_n05_019)).det = (-195536416184665600000:ℤ) / (400000^5:ℤ)) :
    jac (scaleRows 400000 z_k12_n05_019) * (normVol 4 * ((69009654525625695151966281417435340800000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000)) ≤
      (8865731345:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_019 hdet (by decide +kernel)

theorem sheet_k12_n05_019 (hf : FiniteKK 12 4) {D_k12_n05_019 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_019)
    (hasc : D_k12_n05_019 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_019, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 400000 z_k12_n05_019)).det = (-195536416184665600000:ℤ) / (400000^5:ℤ)) :
    sheet 12 (shell (scaleRows 400000 z_k12_n05_019) ∩ D_k12_n05_019) ≤ (8865731345:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_019 400000 z_k12_n05_019 (fun i => ExtD.bitHeight 12 18290559 2 5 400000 (z_k12_n05_019 i)) = some 69009654525625695151966281417435340800000000000000000000000 := by
    rw [←height_k12_n05_019]
    exact evaluate_k12_n05_019
  have htracks : tracks 12 D_k12_n05_019 (scaleRows 400000 z_k12_n05_019) (scaleVec 2400000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 400000 (z_k12_n05_019 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 400000) (Z := z_k12_n05_019) (D := D_k12_n05_019)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_019 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 400000) (e := 2400000000000000)
    (c := 69009654525625695151966281417435340800000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 400000 (z_k12_n05_019 i)) (Z := z_k12_n05_019) (D := D_k12_n05_019) (t := plan_k12_n05_019)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_019 htracks
  exact hp.trans (price_k12_n05_019 hdet)

#print axioms rows_k12_n05_019

#print axioms normalized_k12_n05_019

#print axioms height_k12_n05_019

#print axioms evaluate_k12_n05_019

#print axioms chopped_k12_n05_019

#print axioms price_k12_n05_019

#print axioms sheet_k12_n05_019

def z_k12_n05_020 : intRows 5 := ![![70829,70829,86114,86114,86114],![68236,82164,83200,83200,83200],![62408,82164,83200,86114,86114],![72286,72286,83200,86114,86114],![72286,72286,83200,83200,89028]]

def a_k12_n05_020 : digs 5 := ![-10544400000000000,-10544400000000000,-10544400000000000,-10544400000000000,-10544400000000000]

def plan_k12_n05_020 : MidPlan 5 3 := (.node 2 4 (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k12_n05_020 : ∀ i, ∑ j, z_k12_n05_020 i j = 400000 := by
  decide +kernel

theorem normalized_k12_n05_020 : normalized (scaleRows 400000 z_k12_n05_020) :=
  normalized_of_rows (by decide) rows_k12_n05_020

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_020 : a_k12_n05_020 = fun i => ExtD.bitHeight 12 18290559 2 5 400000 (z_k12_n05_020 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_020 : wideNumer (10^18) plan_k12_n05_020 400000 z_k12_n05_020 a_k12_n05_020 = some 68667695373529245428082467256734760960000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_020 : Chopped (scaleRows 400000 z_k12_n05_020) (scaleVec 2400000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 400000 (z_k12_n05_020 i))) ((68667695373529245428082467256734760960000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000) := by
  rw [←height_k12_n05_020]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_020

theorem price_k12_n05_020 (hdet : (fullMatrix (scaleRows 400000 z_k12_n05_020)).det = (195536416184665600000:ℤ) / (400000^5:ℤ)) :
    jac (scaleRows 400000 z_k12_n05_020) * (normVol 4 * ((68667695373529245428082467256734760960000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000)) ≤
      (8821799551:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_020 hdet (by decide +kernel)

theorem sheet_k12_n05_020 (hf : FiniteKK 12 4) {D_k12_n05_020 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_020)
    (hasc : D_k12_n05_020 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_020, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 400000 z_k12_n05_020)).det = (195536416184665600000:ℤ) / (400000^5:ℤ)) :
    sheet 12 (shell (scaleRows 400000 z_k12_n05_020) ∩ D_k12_n05_020) ≤ (8821799551:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_020 400000 z_k12_n05_020 (fun i => ExtD.bitHeight 12 18290559 2 5 400000 (z_k12_n05_020 i)) = some 68667695373529245428082467256734760960000000000000000000000 := by
    rw [←height_k12_n05_020]
    exact evaluate_k12_n05_020
  have htracks : tracks 12 D_k12_n05_020 (scaleRows 400000 z_k12_n05_020) (scaleVec 2400000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 400000 (z_k12_n05_020 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 400000) (Z := z_k12_n05_020) (D := D_k12_n05_020)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_020 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 400000) (e := 2400000000000000)
    (c := 68667695373529245428082467256734760960000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 400000 (z_k12_n05_020 i)) (Z := z_k12_n05_020) (D := D_k12_n05_020) (t := plan_k12_n05_020)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_020 htracks
  exact hp.trans (price_k12_n05_020 hdet)

#print axioms rows_k12_n05_020

#print axioms normalized_k12_n05_020

#print axioms height_k12_n05_020

#print axioms evaluate_k12_n05_020

#print axioms chopped_k12_n05_020

#print axioms price_k12_n05_020

#print axioms sheet_k12_n05_020

def z_k12_n05_021 : intRows 5 := ![![70829,70829,86114,86114,86114],![68236,82164,83200,83200,83200],![75200,75200,83200,83200,83200],![72286,72286,83200,86114,86114],![72286,72286,83200,83200,89028]]

def a_k12_n05_021 : digs 5 := ![-10544400000000000,-10544400000000000,-10544400000000000,-10544400000000000,-10544400000000000]

def plan_k12_n05_021 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k12_n05_021 : ∀ i, ∑ j, z_k12_n05_021 i j = 400000 := by
  decide +kernel

theorem normalized_k12_n05_021 : normalized (scaleRows 400000 z_k12_n05_021) :=
  normalized_of_rows (by decide) rows_k12_n05_021

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_021 : a_k12_n05_021 = fun i => ExtD.bitHeight 12 18290559 2 5 400000 (z_k12_n05_021 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_021 : wideNumer (10^18) plan_k12_n05_021 400000 z_k12_n05_021 a_k12_n05_021 = some 65854541190646958436357873954108456960000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_021 : Chopped (scaleRows 400000 z_k12_n05_021) (scaleVec 2400000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 400000 (z_k12_n05_021 i))) ((65854541190646958436357873954108456960000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000) := by
  rw [←height_k12_n05_021]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_021

theorem price_k12_n05_021 (hdet : (fullMatrix (scaleRows 400000 z_k12_n05_021)).det = (-137853371361612800000:ℤ) / (400000^5:ℤ)) :
    jac (scaleRows 400000 z_k12_n05_021) * (normVol 4 * ((65854541190646958436357873954108456960000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000)) ≤
      (5964584322:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_021 hdet (by decide +kernel)

theorem sheet_k12_n05_021 (hf : FiniteKK 12 4) {D_k12_n05_021 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_021)
    (hasc : D_k12_n05_021 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_021, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 400000 z_k12_n05_021)).det = (-137853371361612800000:ℤ) / (400000^5:ℤ)) :
    sheet 12 (shell (scaleRows 400000 z_k12_n05_021) ∩ D_k12_n05_021) ≤ (5964584322:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_021 400000 z_k12_n05_021 (fun i => ExtD.bitHeight 12 18290559 2 5 400000 (z_k12_n05_021 i)) = some 65854541190646958436357873954108456960000000000000000000000 := by
    rw [←height_k12_n05_021]
    exact evaluate_k12_n05_021
  have htracks : tracks 12 D_k12_n05_021 (scaleRows 400000 z_k12_n05_021) (scaleVec 2400000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 400000 (z_k12_n05_021 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 400000) (Z := z_k12_n05_021) (D := D_k12_n05_021)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_021 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 400000) (e := 2400000000000000)
    (c := 65854541190646958436357873954108456960000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 400000 (z_k12_n05_021 i)) (Z := z_k12_n05_021) (D := D_k12_n05_021) (t := plan_k12_n05_021)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_021 htracks
  exact hp.trans (price_k12_n05_021 hdet)

#print axioms rows_k12_n05_021

#print axioms normalized_k12_n05_021

#print axioms height_k12_n05_021

#print axioms evaluate_k12_n05_021

#print axioms chopped_k12_n05_021

#print axioms price_k12_n05_021

#print axioms sheet_k12_n05_021

def z_k12_n05_022 : intRows 5 := ![![31722,41082,41082,43057,43057],![34118,41082,41600,41600,41600],![31204,41082,41600,43057,43057],![31204,41082,41600,41600,44514],![36143,36143,41600,41600,44514]]

def a_k12_n05_022 : digs 5 := ![-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000]

def plan_k12_n05_022 : MidPlan 5 3 := (.node 2 4 (.node 3 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 3 (.node 2 4 .leaf .leaf) (.node 2 4 .leaf .leaf)))

theorem rows_k12_n05_022 : ∀ i, ∑ j, z_k12_n05_022 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_022 : normalized (scaleRows 200000 z_k12_n05_022) :=
  normalized_of_rows (by decide) rows_k12_n05_022

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_022 : a_k12_n05_022 = fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_022 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_022 : wideNumer (10^18) plan_k12_n05_022 200000 z_k12_n05_022 a_k12_n05_022 = some 16949199277334234208010822754430643200000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_022 : Chopped (scaleRows 200000 z_k12_n05_022) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_022 i))) ((16949199277334234208010822754430643200000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_022]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_022

theorem price_k12_n05_022 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_022)).det = (2172440450919200000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_022) * (normVol 4 * ((16949199277334234208010822754430643200000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (3096592794:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_022 hdet (by decide +kernel)

theorem sheet_k12_n05_022 (hf : FiniteKK 12 4) {D_k12_n05_022 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_022)
    (hasc : D_k12_n05_022 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_022, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_022)).det = (2172440450919200000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_022) ∩ D_k12_n05_022) ≤ (3096592794:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_022 200000 z_k12_n05_022 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_022 i)) = some 16949199277334234208010822754430643200000000000000000000000 := by
    rw [←height_k12_n05_022]
    exact evaluate_k12_n05_022
  have htracks : tracks 12 D_k12_n05_022 (scaleRows 200000 z_k12_n05_022) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_022 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_022) (D := D_k12_n05_022)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_022 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 16949199277334234208010822754430643200000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_022 i)) (Z := z_k12_n05_022) (D := D_k12_n05_022) (t := plan_k12_n05_022)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_022 htracks
  exact hp.trans (price_k12_n05_022 hdet)

#print axioms rows_k12_n05_022

#print axioms normalized_k12_n05_022

#print axioms height_k12_n05_022

#print axioms evaluate_k12_n05_022

#print axioms chopped_k12_n05_022

#print axioms price_k12_n05_022

#print axioms sheet_k12_n05_022

def z_k12_n05_023 : intRows 5 := ![![31722,41082,41082,43057,43057],![34118,41082,41600,41600,41600],![31204,41082,41600,43057,43057],![36143,36143,41600,43057,43057],![36143,36143,41600,41600,44514]]

def a_k12_n05_023 : digs 5 := ![-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000]

def plan_k12_n05_023 : MidPlan 5 3 := (.node 2 4 (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 2 3 (.node 0 3 .leaf .leaf) (.node 2 4 .leaf .leaf)))

theorem rows_k12_n05_023 : ∀ i, ∑ j, z_k12_n05_023 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_023 : normalized (scaleRows 200000 z_k12_n05_023) :=
  normalized_of_rows (by decide) rows_k12_n05_023

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_023 : a_k12_n05_023 = fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_023 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_023 : wideNumer (10^18) plan_k12_n05_023 200000 z_k12_n05_023 a_k12_n05_023 = some 16882325431327568374755370528004029440000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_023 : Chopped (scaleRows 200000 z_k12_n05_023) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_023 i))) ((16882325431327568374755370528004029440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_023]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_023

theorem price_k12_n05_023 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_023)).det = (-2172440450919200000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_023) * (normVol 4 * ((16882325431327568374755370528004029440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (3084375045:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_023 hdet (by decide +kernel)

theorem sheet_k12_n05_023 (hf : FiniteKK 12 4) {D_k12_n05_023 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_023)
    (hasc : D_k12_n05_023 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_023, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_023)).det = (-2172440450919200000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_023) ∩ D_k12_n05_023) ≤ (3084375045:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_023 200000 z_k12_n05_023 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_023 i)) = some 16882325431327568374755370528004029440000000000000000000000 := by
    rw [←height_k12_n05_023]
    exact evaluate_k12_n05_023
  have htracks : tracks 12 D_k12_n05_023 (scaleRows 200000 z_k12_n05_023) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_023 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_023) (D := D_k12_n05_023)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_023 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 16882325431327568374755370528004029440000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_023 i)) (Z := z_k12_n05_023) (D := D_k12_n05_023) (t := plan_k12_n05_023)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_023 htracks
  exact hp.trans (price_k12_n05_023 hdet)

#print axioms rows_k12_n05_023

#print axioms normalized_k12_n05_023

#print axioms height_k12_n05_023

#print axioms evaluate_k12_n05_023

#print axioms chopped_k12_n05_023

#print axioms price_k12_n05_023

#print axioms sheet_k12_n05_023

def z_k12_n05_024 : intRows 5 := ![![31722,41082,41082,43057,43057],![34118,41082,41600,41600,41600],![37600,37600,41600,41600,41600],![36143,36143,41600,43057,43057],![36143,36143,41600,41600,44514]]

def a_k12_n05_024 : digs 5 := ![-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000]

def plan_k12_n05_024 : MidPlan 5 3 := (.node 0 2 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k12_n05_024 : ∀ i, ∑ j, z_k12_n05_024 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_024 : normalized (scaleRows 200000 z_k12_n05_024) :=
  normalized_of_rows (by decide) rows_k12_n05_024

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_024 : a_k12_n05_024 = fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_024 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_024 : wideNumer (10^18) plan_k12_n05_024 200000 z_k12_n05_024 a_k12_n05_024 = some 16181083310355293356988414168296734720000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_024 : Chopped (scaleRows 200000 z_k12_n05_024) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_024 i))) ((16181083310355293356988414168296734720000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_024]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_024

theorem price_k12_n05_024 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_024)).det = (1531572717169600000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_024) * (normVol 4 * ((16181083310355293356988414168296734720000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (2084165716:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_024 hdet (by decide +kernel)

theorem sheet_k12_n05_024 (hf : FiniteKK 12 4) {D_k12_n05_024 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_024)
    (hasc : D_k12_n05_024 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_024, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_024)).det = (1531572717169600000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_024) ∩ D_k12_n05_024) ≤ (2084165716:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_024 200000 z_k12_n05_024 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_024 i)) = some 16181083310355293356988414168296734720000000000000000000000 := by
    rw [←height_k12_n05_024]
    exact evaluate_k12_n05_024
  have htracks : tracks 12 D_k12_n05_024 (scaleRows 200000 z_k12_n05_024) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_024 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_024) (D := D_k12_n05_024)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_024 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 16181083310355293356988414168296734720000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_024 i)) (Z := z_k12_n05_024) (D := D_k12_n05_024) (t := plan_k12_n05_024)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_024 htracks
  exact hp.trans (price_k12_n05_024 hdet)

#print axioms rows_k12_n05_024

#print axioms normalized_k12_n05_024

#print axioms height_k12_n05_024

#print axioms evaluate_k12_n05_024

#print axioms chopped_k12_n05_024

#print axioms price_k12_n05_024

#print axioms sheet_k12_n05_024

def z_k12_n05_025 : intRows 5 := ![![31722,41082,41082,43057,43057],![36402,36402,41082,43057,43057],![37600,37600,41600,41600,41600],![36143,36143,41600,43057,43057],![36143,36143,41600,41600,44514]]

def a_k12_n05_025 : digs 5 := ![-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000]

def plan_k12_n05_025 : MidPlan 5 3 := (.node 0 2 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k12_n05_025 : ∀ i, ∑ j, z_k12_n05_025 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_025 : normalized (scaleRows 200000 z_k12_n05_025) :=
  normalized_of_rows (by decide) rows_k12_n05_025

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_025 : a_k12_n05_025 = fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_025 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_025 : wideNumer (10^18) plan_k12_n05_025 200000 z_k12_n05_025 a_k12_n05_025 = some 16768578915128077606236525771818741760000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_025 : Chopped (scaleRows 200000 z_k12_n05_025) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_025 i))) ((16768578915128077606236525771818741760000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_025]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_025

theorem price_k12_n05_025 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_025)).det = (-2058518183904000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_025) * (normVol 4 * ((16768578915128077606236525771818741760000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (2902939595:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_025 hdet (by decide +kernel)

theorem sheet_k12_n05_025 (hf : FiniteKK 12 4) {D_k12_n05_025 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_025)
    (hasc : D_k12_n05_025 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_025, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_025)).det = (-2058518183904000000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_025) ∩ D_k12_n05_025) ≤ (2902939595:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_025 200000 z_k12_n05_025 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_025 i)) = some 16768578915128077606236525771818741760000000000000000000000 := by
    rw [←height_k12_n05_025]
    exact evaluate_k12_n05_025
  have htracks : tracks 12 D_k12_n05_025 (scaleRows 200000 z_k12_n05_025) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_025 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_025) (D := D_k12_n05_025)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_025 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 16768578915128077606236525771818741760000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_025 i)) (Z := z_k12_n05_025) (D := D_k12_n05_025) (t := plan_k12_n05_025)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_025 htracks
  exact hp.trans (price_k12_n05_025 hdet)

#print axioms rows_k12_n05_025

#print axioms normalized_k12_n05_025

#print axioms height_k12_n05_025

#print axioms evaluate_k12_n05_025

#print axioms chopped_k12_n05_025

#print axioms price_k12_n05_025

#print axioms sheet_k12_n05_025

def z_k12_n05_026 : intRows 5 := ![![31722,41082,41082,43057,43057],![36402,36402,41082,43057,43057],![37600,37600,41600,41600,41600],![36143,36143,41600,41600,44514],![36402,36402,41082,41600,44514]]

def a_k12_n05_026 : digs 5 := ![-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000]

def plan_k12_n05_026 : MidPlan 5 3 := (.node 0 2 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k12_n05_026 : ∀ i, ∑ j, z_k12_n05_026 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_026 : normalized (scaleRows 200000 z_k12_n05_026) :=
  normalized_of_rows (by decide) rows_k12_n05_026

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_026 : a_k12_n05_026 = fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_026 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_026 : wideNumer (10^18) plan_k12_n05_026 200000 z_k12_n05_026 a_k12_n05_026 = some 16766059372146043893962982489955184640000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_026 : Chopped (scaleRows 200000 z_k12_n05_026) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_026 i))) ((16766059372146043893962982489955184640000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_026]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_026

theorem price_k12_n05_026 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_026)).det = (-2058518183904000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_026) * (normVol 4 * ((16766059372146043893962982489955184640000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (2902503417:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_026 hdet (by decide +kernel)

theorem sheet_k12_n05_026 (hf : FiniteKK 12 4) {D_k12_n05_026 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_026)
    (hasc : D_k12_n05_026 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_026, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_026)).det = (-2058518183904000000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_026) ∩ D_k12_n05_026) ≤ (2902503417:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_026 200000 z_k12_n05_026 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_026 i)) = some 16766059372146043893962982489955184640000000000000000000000 := by
    rw [←height_k12_n05_026]
    exact evaluate_k12_n05_026
  have htracks : tracks 12 D_k12_n05_026 (scaleRows 200000 z_k12_n05_026) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_026 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_026) (D := D_k12_n05_026)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_026 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 16766059372146043893962982489955184640000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_026 i)) (Z := z_k12_n05_026) (D := D_k12_n05_026) (t := plan_k12_n05_026)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_026 htracks
  exact hp.trans (price_k12_n05_026 hdet)

#print axioms rows_k12_n05_026

#print axioms normalized_k12_n05_026

#print axioms height_k12_n05_026

#print axioms evaluate_k12_n05_026

#print axioms chopped_k12_n05_026

#print axioms price_k12_n05_026

#print axioms sheet_k12_n05_026

def z_k12_n05_027 : intRows 5 := ![![31722,41082,41082,43057,43057],![36402,36402,41082,43057,43057],![37600,37600,41600,41600,41600],![37859,37859,41082,41600,41600],![36402,36402,41082,41600,44514]]

def a_k12_n05_027 : digs 5 := ![-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000]

def plan_k12_n05_027 : MidPlan 5 3 := (.node 0 3 (.node 0 4 (.node 3 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 3 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k12_n05_027 : ∀ i, ∑ j, z_k12_n05_027 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_027 : normalized (scaleRows 200000 z_k12_n05_027) :=
  normalized_of_rows (by decide) rows_k12_n05_027

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_027 : a_k12_n05_027 = fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_027 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_027 : wideNumer (10^18) plan_k12_n05_027 200000 z_k12_n05_027 a_k12_n05_027 = some 16144030883000657630988795596300789760000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_027 : Chopped (scaleRows 200000 z_k12_n05_027) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_027 i))) ((16144030883000657630988795596300789760000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_027]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_027

theorem price_k12_n05_027 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_027)).det = (2058518183904000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_027) * (normVol 4 * ((16144030883000657630988795596300789760000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (2794819210:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_027 hdet (by decide +kernel)

theorem sheet_k12_n05_027 (hf : FiniteKK 12 4) {D_k12_n05_027 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_027)
    (hasc : D_k12_n05_027 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_027, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_027)).det = (2058518183904000000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_027) ∩ D_k12_n05_027) ≤ (2794819210:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_027 200000 z_k12_n05_027 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_027 i)) = some 16144030883000657630988795596300789760000000000000000000000 := by
    rw [←height_k12_n05_027]
    exact evaluate_k12_n05_027
  have htracks : tracks 12 D_k12_n05_027 (scaleRows 200000 z_k12_n05_027) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_027 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_027) (D := D_k12_n05_027)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_027 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 16144030883000657630988795596300789760000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_027 i)) (Z := z_k12_n05_027) (D := D_k12_n05_027) (t := plan_k12_n05_027)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_027 htracks
  exact hp.trans (price_k12_n05_027 hdet)

#print axioms rows_k12_n05_027

#print axioms normalized_k12_n05_027

#print axioms height_k12_n05_027

#print axioms evaluate_k12_n05_027

#print axioms chopped_k12_n05_027

#print axioms price_k12_n05_027

#print axioms sheet_k12_n05_027

def z_k12_n05_028 : intRows 5 := ![![31722,41082,41082,43057,43057],![34118,41082,41600,41600,41600],![31204,41082,41600,41600,44514],![36143,36143,41600,41600,44514],![36402,36402,41082,41600,44514]]

def a_k12_n05_028 : digs 5 := ![-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000]

def plan_k12_n05_028 : MidPlan 5 3 := (.node 2 4 (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 2 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)))

theorem rows_k12_n05_028 : ∀ i, ∑ j, z_k12_n05_028 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_028 : normalized (scaleRows 200000 z_k12_n05_028) :=
  normalized_of_rows (by decide) rows_k12_n05_028

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_028 : a_k12_n05_028 = fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_028 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_028 : wideNumer (10^18) plan_k12_n05_028 200000 z_k12_n05_028 a_k12_n05_028 = some 16878695844023814357583712193827773440000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_028 : Chopped (scaleRows 200000 z_k12_n05_028) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_028 i))) ((16878695844023814357583712193827773440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_028]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_028

theorem price_k12_n05_028 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_028)).det = (-2172440450919200000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_028) * (normVol 4 * ((16878695844023814357583712193827773440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (3083711925:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_028 hdet (by decide +kernel)

theorem sheet_k12_n05_028 (hf : FiniteKK 12 4) {D_k12_n05_028 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_028)
    (hasc : D_k12_n05_028 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_028, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_028)).det = (-2172440450919200000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_028) ∩ D_k12_n05_028) ≤ (3083711925:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_028 200000 z_k12_n05_028 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_028 i)) = some 16878695844023814357583712193827773440000000000000000000000 := by
    rw [←height_k12_n05_028]
    exact evaluate_k12_n05_028
  have htracks : tracks 12 D_k12_n05_028 (scaleRows 200000 z_k12_n05_028) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_028 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_028) (D := D_k12_n05_028)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_028 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 16878695844023814357583712193827773440000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_028 i)) (Z := z_k12_n05_028) (D := D_k12_n05_028) (t := plan_k12_n05_028)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_028 htracks
  exact hp.trans (price_k12_n05_028 hdet)

#print axioms rows_k12_n05_028

#print axioms normalized_k12_n05_028

#print axioms height_k12_n05_028

#print axioms evaluate_k12_n05_028

#print axioms chopped_k12_n05_028

#print axioms price_k12_n05_028

#print axioms sheet_k12_n05_028

def z_k12_n05_029 : intRows 5 := ![![31722,41082,41082,43057,43057],![34118,41082,41600,41600,41600],![31204,41082,41600,41600,44514],![31722,41082,41082,41600,44514],![36402,36402,41082,41600,44514]]

def a_k12_n05_029 : digs 5 := ![-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000]

def plan_k12_n05_029 : MidPlan 5 3 := (.node 2 4 (.node 0 4 (.node 3 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 2 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)))

theorem rows_k12_n05_029 : ∀ i, ∑ j, z_k12_n05_029 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_029 : normalized (scaleRows 200000 z_k12_n05_029) :=
  normalized_of_rows (by decide) rows_k12_n05_029

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_029 : a_k12_n05_029 = fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_029 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_029 : wideNumer (10^18) plan_k12_n05_029 200000 z_k12_n05_029 a_k12_n05_029 = some 16929821862715590478116367868637250560000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_029 : Chopped (scaleRows 200000 z_k12_n05_029) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_029 i))) ((16929821862715590478116367868637250560000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_029]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_029

theorem price_k12_n05_029 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_029)).det = (2058518183904000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_029) * (normVol 4 * ((16929821862715590478116367868637250560000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (2930853620:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_029 hdet (by decide +kernel)

theorem sheet_k12_n05_029 (hf : FiniteKK 12 4) {D_k12_n05_029 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_029)
    (hasc : D_k12_n05_029 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_029, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_029)).det = (2058518183904000000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_029) ∩ D_k12_n05_029) ≤ (2930853620:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_029 200000 z_k12_n05_029 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_029 i)) = some 16929821862715590478116367868637250560000000000000000000000 := by
    rw [←height_k12_n05_029]
    exact evaluate_k12_n05_029
  have htracks : tracks 12 D_k12_n05_029 (scaleRows 200000 z_k12_n05_029) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_029 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_029) (D := D_k12_n05_029)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_029 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 16929821862715590478116367868637250560000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_029 i)) (Z := z_k12_n05_029) (D := D_k12_n05_029) (t := plan_k12_n05_029)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_029 htracks
  exact hp.trans (price_k12_n05_029 hdet)

#print axioms rows_k12_n05_029

#print axioms normalized_k12_n05_029

#print axioms height_k12_n05_029

#print axioms evaluate_k12_n05_029

#print axioms chopped_k12_n05_029

#print axioms price_k12_n05_029

#print axioms sheet_k12_n05_029

def z_k12_n05_030 : intRows 5 := ![![31722,41082,41082,43057,43057],![34118,41082,41600,41600,41600],![37600,37600,41600,41600,41600],![36143,36143,41600,41600,44514],![36402,36402,41082,41600,44514]]

def a_k12_n05_030 : digs 5 := ![-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000]

def plan_k12_n05_030 : MidPlan 5 3 := (.node 0 2 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k12_n05_030 : ∀ i, ∑ j, z_k12_n05_030 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_030 : normalized (scaleRows 200000 z_k12_n05_030) :=
  normalized_of_rows (by decide) rows_k12_n05_030

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_030 : a_k12_n05_030 = fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_030 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_030 : wideNumer (10^18) plan_k12_n05_030 200000 z_k12_n05_030 a_k12_n05_030 = some 16178610547769580714033320751416770560000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_030 : Chopped (scaleRows 200000 z_k12_n05_030) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_030 i))) ((16178610547769580714033320751416770560000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_030]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_030

theorem price_k12_n05_030 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_030)).det = (1531572717169600000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_030) * (normVol 4 * ((16178610547769580714033320751416770560000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (2083847218:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_030 hdet (by decide +kernel)

theorem sheet_k12_n05_030 (hf : FiniteKK 12 4) {D_k12_n05_030 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_030)
    (hasc : D_k12_n05_030 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_030, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_030)).det = (1531572717169600000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_030) ∩ D_k12_n05_030) ≤ (2083847218:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_030 200000 z_k12_n05_030 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_030 i)) = some 16178610547769580714033320751416770560000000000000000000000 := by
    rw [←height_k12_n05_030]
    exact evaluate_k12_n05_030
  have htracks : tracks 12 D_k12_n05_030 (scaleRows 200000 z_k12_n05_030) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_030 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_030) (D := D_k12_n05_030)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_030 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 16178610547769580714033320751416770560000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_030 i)) (Z := z_k12_n05_030) (D := D_k12_n05_030) (t := plan_k12_n05_030)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_030 htracks
  exact hp.trans (price_k12_n05_030 hdet)

#print axioms rows_k12_n05_030

#print axioms normalized_k12_n05_030

#print axioms height_k12_n05_030

#print axioms evaluate_k12_n05_030

#print axioms chopped_k12_n05_030

#print axioms price_k12_n05_030

#print axioms sheet_k12_n05_030

def z_k12_n05_031 : intRows 5 := ![![31722,41082,41082,43057,43057],![34118,41082,41600,41600,41600],![37600,37600,41600,41600,41600],![37859,37859,41082,41600,41600],![36402,36402,41082,41600,44514]]

def a_k12_n05_031 : digs 5 := ![-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000]

def plan_k12_n05_031 : MidPlan 5 3 := (.node 0 3 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k12_n05_031 : ∀ i, ∑ j, z_k12_n05_031 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_031 : normalized (scaleRows 200000 z_k12_n05_031) :=
  normalized_of_rows (by decide) rows_k12_n05_031

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_031 : a_k12_n05_031 = fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_031 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_031 : wideNumer (10^18) plan_k12_n05_031 200000 z_k12_n05_031 a_k12_n05_031 = some 15562210333660604764046787957984046080000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_031 : Chopped (scaleRows 200000 z_k12_n05_031) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_031 i))) ((15562210333660604764046787957984046080000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_031]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_031

theorem price_k12_n05_031 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_031)).det = (-1531572717169600000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_031) * (normVol 4 * ((15562210333660604764046787957984046080000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (2004453263:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_031 hdet (by decide +kernel)

theorem sheet_k12_n05_031 (hf : FiniteKK 12 4) {D_k12_n05_031 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_031)
    (hasc : D_k12_n05_031 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_031, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_031)).det = (-1531572717169600000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_031) ∩ D_k12_n05_031) ≤ (2004453263:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_031 200000 z_k12_n05_031 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_031 i)) = some 15562210333660604764046787957984046080000000000000000000000 := by
    rw [←height_k12_n05_031]
    exact evaluate_k12_n05_031
  have htracks : tracks 12 D_k12_n05_031 (scaleRows 200000 z_k12_n05_031) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_031 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_031) (D := D_k12_n05_031)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_031 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 15562210333660604764046787957984046080000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_031 i)) (Z := z_k12_n05_031) (D := D_k12_n05_031) (t := plan_k12_n05_031)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_031 htracks
  exact hp.trans (price_k12_n05_031 hdet)

#print axioms rows_k12_n05_031

#print axioms normalized_k12_n05_031

#print axioms height_k12_n05_031

#print axioms evaluate_k12_n05_031

#print axioms chopped_k12_n05_031

#print axioms price_k12_n05_031

#print axioms sheet_k12_n05_031

def z_k12_n05_032 : intRows 5 := ![![31722,41082,41082,43057,43057],![34118,41082,41600,41600,41600],![34636,41082,41082,41600,41600],![31722,41082,41082,41600,44514],![36402,36402,41082,41600,44514]]

def a_k12_n05_032 : digs 5 := ![-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000]

def plan_k12_n05_032 : MidPlan 5 3 := (.node 0 4 (.node 3 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_032 : ∀ i, ∑ j, z_k12_n05_032 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_032 : normalized (scaleRows 200000 z_k12_n05_032) :=
  normalized_of_rows (by decide) rows_k12_n05_032

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_032 : a_k12_n05_032 = fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_032 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_032 : wideNumer (10^18) plan_k12_n05_032 200000 z_k12_n05_032 a_k12_n05_032 = some 16266817679499983974898797651791406080000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_032 : Chopped (scaleRows 200000 z_k12_n05_032) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_032 i))) ((16266817679499983974898797651791406080000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_032]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_032

theorem price_k12_n05_032 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_032)).det = (-2058518183904000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_032) * (normVol 4 * ((16266817679499983974898797651791406080000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (2816075790:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_032 hdet (by decide +kernel)

theorem sheet_k12_n05_032 (hf : FiniteKK 12 4) {D_k12_n05_032 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_032)
    (hasc : D_k12_n05_032 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_032, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_032)).det = (-2058518183904000000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_032) ∩ D_k12_n05_032) ≤ (2816075790:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_032 200000 z_k12_n05_032 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_032 i)) = some 16266817679499983974898797651791406080000000000000000000000 := by
    rw [←height_k12_n05_032]
    exact evaluate_k12_n05_032
  have htracks : tracks 12 D_k12_n05_032 (scaleRows 200000 z_k12_n05_032) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_032 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_032) (D := D_k12_n05_032)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_032 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 16266817679499983974898797651791406080000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_032 i)) (Z := z_k12_n05_032) (D := D_k12_n05_032) (t := plan_k12_n05_032)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_032 htracks
  exact hp.trans (price_k12_n05_032 hdet)

#print axioms rows_k12_n05_032

#print axioms normalized_k12_n05_032

#print axioms height_k12_n05_032

#print axioms evaluate_k12_n05_032

#print axioms chopped_k12_n05_032

#print axioms price_k12_n05_032

#print axioms sheet_k12_n05_032

def z_k12_n05_033 : intRows 5 := ![![31722,41082,41082,43057,43057],![34118,41082,41600,41600,41600],![34636,41082,41082,41600,41600],![37859,37859,41082,41600,41600],![36402,36402,41082,41600,44514]]

def a_k12_n05_033 : digs 5 := ![-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000]

def plan_k12_n05_033 : MidPlan 5 3 := (.node 0 3 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k12_n05_033 : ∀ i, ∑ j, z_k12_n05_033 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_033 : normalized (scaleRows 200000 z_k12_n05_033) :=
  normalized_of_rows (by decide) rows_k12_n05_033

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_033 : a_k12_n05_033 = fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_033 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_033 : wideNumer (10^18) plan_k12_n05_033 200000 z_k12_n05_033 a_k12_n05_033 = some 15587809867586563246781932063044925440000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_033 : Chopped (scaleRows 200000 z_k12_n05_033) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_033 i))) ((15587809867586563246781932063044925440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_033]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_033

theorem price_k12_n05_033 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_033)).det = (1417650450154400000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_033) * (normVol 4 * ((15587809867586563246781932063044925440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (1858408967:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_033 hdet (by decide +kernel)

theorem sheet_k12_n05_033 (hf : FiniteKK 12 4) {D_k12_n05_033 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_033)
    (hasc : D_k12_n05_033 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_033, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_033)).det = (1417650450154400000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_033) ∩ D_k12_n05_033) ≤ (1858408967:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_033 200000 z_k12_n05_033 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_033 i)) = some 15587809867586563246781932063044925440000000000000000000000 := by
    rw [←height_k12_n05_033]
    exact evaluate_k12_n05_033
  have htracks : tracks 12 D_k12_n05_033 (scaleRows 200000 z_k12_n05_033) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_033 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_033) (D := D_k12_n05_033)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_033 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 15587809867586563246781932063044925440000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_033 i)) (Z := z_k12_n05_033) (D := D_k12_n05_033) (t := plan_k12_n05_033)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_033 htracks
  exact hp.trans (price_k12_n05_033 hdet)

#print axioms rows_k12_n05_033

#print axioms normalized_k12_n05_033

#print axioms height_k12_n05_033

#print axioms evaluate_k12_n05_033

#print axioms chopped_k12_n05_033

#print axioms price_k12_n05_033

#print axioms sheet_k12_n05_033

def z_k12_n05_034 : intRows 5 := ![![31722,41082,41082,41082,45032],![34118,41082,41600,41600,41600],![31204,41082,41600,41600,44514],![36143,36143,41600,41600,44514],![36402,36402,41082,41600,44514]]

def a_k12_n05_034 : digs 5 := ![-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000]

def plan_k12_n05_034 : MidPlan 5 3 := (.node 2 4 (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 2 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k12_n05_034 : ∀ i, ∑ j, z_k12_n05_034 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_034 : normalized (scaleRows 200000 z_k12_n05_034) :=
  normalized_of_rows (by decide) rows_k12_n05_034

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_034 : a_k12_n05_034 = fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_034 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_034 : wideNumer (10^18) plan_k12_n05_034 200000 z_k12_n05_034 a_k12_n05_034 = some 17004970848903807850733290978782812160000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_034 : Chopped (scaleRows 200000 z_k12_n05_034) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_034 i))) ((17004970848903807850733290978782812160000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_034]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_034

theorem price_k12_n05_034 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_034)).det = (772357003140800000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_034) * (normVol 4 * ((17004970848903807850733290978782812160000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (1104538893:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_034 hdet (by decide +kernel)

theorem sheet_k12_n05_034 (hf : FiniteKK 12 4) {D_k12_n05_034 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_034)
    (hasc : D_k12_n05_034 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_034, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_034)).det = (772357003140800000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_034) ∩ D_k12_n05_034) ≤ (1104538893:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_034 200000 z_k12_n05_034 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_034 i)) = some 17004970848903807850733290978782812160000000000000000000000 := by
    rw [←height_k12_n05_034]
    exact evaluate_k12_n05_034
  have htracks : tracks 12 D_k12_n05_034 (scaleRows 200000 z_k12_n05_034) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_034 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_034) (D := D_k12_n05_034)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_034 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 17004970848903807850733290978782812160000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_034 i)) (Z := z_k12_n05_034) (D := D_k12_n05_034) (t := plan_k12_n05_034)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_034 htracks
  exact hp.trans (price_k12_n05_034 hdet)

#print axioms rows_k12_n05_034

#print axioms normalized_k12_n05_034

#print axioms height_k12_n05_034

#print axioms evaluate_k12_n05_034

#print axioms chopped_k12_n05_034

#print axioms price_k12_n05_034

#print axioms sheet_k12_n05_034

def z_k12_n05_035 : intRows 5 := ![![15861,20541,20541,20541,22516],![17059,20541,20800,20800,20800],![15602,20541,20800,20800,22257],![15861,20541,20541,20800,22257],![18201,18201,20541,20800,22257]]

def a_k12_n05_035 : digs 5 := ![-2636100000000000,-2636100000000000,-2636100000000000,-2636100000000000,-2636100000000000]

def plan_k12_n05_035 : MidPlan 5 3 := (.node 2 4 (.node 0 4 (.node 3 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 2 4 .leaf .leaf)))

theorem rows_k12_n05_035 : ∀ i, ∑ j, z_k12_n05_035 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n05_035 : normalized (scaleRows 100000 z_k12_n05_035) :=
  normalized_of_rows (by decide) rows_k12_n05_035

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_035 : a_k12_n05_035 = fun i => ExtD.bitHeight 12 18290559 2 5 100000 (z_k12_n05_035 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_035 : wideNumer (10^18) plan_k12_n05_035 100000 z_k12_n05_035 a_k12_n05_035 = some 4262848273493982868445509734431331840000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_035 : Chopped (scaleRows 100000 z_k12_n05_035) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 100000 (z_k12_n05_035 i))) ((4262848273493982868445509734431331840000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k12_n05_035]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_035

theorem price_k12_n05_035 (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_035)).det = (-22870461978000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k12_n05_035) * (normVol 4 * ((4262848273493982868445509734431331840000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (1049474316:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_035 hdet (by decide +kernel)

theorem sheet_k12_n05_035 (hf : FiniteKK 12 4) {D_k12_n05_035 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_035)
    (hasc : D_k12_n05_035 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_035, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_035)).det = (-22870461978000000:ℤ) / (100000^5:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n05_035) ∩ D_k12_n05_035) ≤ (1049474316:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_035 100000 z_k12_n05_035 (fun i => ExtD.bitHeight 12 18290559 2 5 100000 (z_k12_n05_035 i)) = some 4262848273493982868445509734431331840000000000000000000000 := by
    rw [←height_k12_n05_035]
    exact evaluate_k12_n05_035
  have htracks : tracks 12 D_k12_n05_035 (scaleRows 100000 z_k12_n05_035) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 100000 (z_k12_n05_035 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k12_n05_035) (D := D_k12_n05_035)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_035 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 4262848273493982868445509734431331840000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 100000 (z_k12_n05_035 i)) (Z := z_k12_n05_035) (D := D_k12_n05_035) (t := plan_k12_n05_035)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_035 htracks
  exact hp.trans (price_k12_n05_035 hdet)

#print axioms rows_k12_n05_035

#print axioms normalized_k12_n05_035

#print axioms height_k12_n05_035

#print axioms evaluate_k12_n05_035

#print axioms chopped_k12_n05_035

#print axioms price_k12_n05_035

#print axioms sheet_k12_n05_035

def z_k12_n05_036 : intRows 5 := ![![31722,41082,41082,41082,45032],![34118,41082,41600,41600,41600],![37600,37600,41600,41600,41600],![36143,36143,41600,41600,44514],![36402,36402,41082,41600,44514]]

def a_k12_n05_036 : digs 5 := ![-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000]

def plan_k12_n05_036 : MidPlan 5 3 := (.node 0 2 (.node 1 3 (.node 0 2 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k12_n05_036 : ∀ i, ∑ j, z_k12_n05_036 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_036 : normalized (scaleRows 200000 z_k12_n05_036) :=
  normalized_of_rows (by decide) rows_k12_n05_036

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_036 : a_k12_n05_036 = fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_036 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_036 : wideNumer (10^18) plan_k12_n05_036 200000 z_k12_n05_036 a_k12_n05_036 = some 16295532952243502409568980054164305920000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_036 : Chopped (scaleRows 200000 z_k12_n05_036) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_036 i))) ((16295532952243502409568980054164305920000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_036]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_036

theorem price_k12_n05_036 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_036)).det = (-544512469110400000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_036) * (normVol 4 * ((16295532952243502409568980054164305920000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (746214065:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_036 hdet (by decide +kernel)

theorem sheet_k12_n05_036 (hf : FiniteKK 12 4) {D_k12_n05_036 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_036)
    (hasc : D_k12_n05_036 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_036, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_036)).det = (-544512469110400000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_036) ∩ D_k12_n05_036) ≤ (746214065:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_036 200000 z_k12_n05_036 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_036 i)) = some 16295532952243502409568980054164305920000000000000000000000 := by
    rw [←height_k12_n05_036]
    exact evaluate_k12_n05_036
  have htracks : tracks 12 D_k12_n05_036 (scaleRows 200000 z_k12_n05_036) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_036 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_036) (D := D_k12_n05_036)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_036 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 16295532952243502409568980054164305920000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_036 i)) (Z := z_k12_n05_036) (D := D_k12_n05_036) (t := plan_k12_n05_036)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_036 htracks
  exact hp.trans (price_k12_n05_036 hdet)

#print axioms rows_k12_n05_036

#print axioms normalized_k12_n05_036

#print axioms height_k12_n05_036

#print axioms evaluate_k12_n05_036

#print axioms chopped_k12_n05_036

#print axioms price_k12_n05_036

#print axioms sheet_k12_n05_036

def z_k12_n05_037 : intRows 5 := ![![31722,41082,41082,41082,45032],![34118,41082,41600,41600,41600],![37600,37600,41600,41600,41600],![37859,37859,41082,41600,41600],![36402,36402,41082,41600,44514]]

def a_k12_n05_037 : digs 5 := ![-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000]

def plan_k12_n05_037 : MidPlan 5 3 := (.node 0 3 (.node 1 4 (.node 0 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k12_n05_037 : ∀ i, ∑ j, z_k12_n05_037 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_037 : normalized (scaleRows 200000 z_k12_n05_037) :=
  normalized_of_rows (by decide) rows_k12_n05_037

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_037 : a_k12_n05_037 = fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_037 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_037 : wideNumer (10^18) plan_k12_n05_037 200000 z_k12_n05_037 a_k12_n05_037 = some 15673584254721879491740616689202088960000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_037 : Chopped (scaleRows 200000 z_k12_n05_037) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_037 i))) ((15673584254721879491740616689202088960000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_037]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_037

theorem price_k12_n05_037 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_037)).det = (544512469110400000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_037) * (normVol 4 * ((15673584254721879491740616689202088960000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (717733446:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_037 hdet (by decide +kernel)

theorem sheet_k12_n05_037 (hf : FiniteKK 12 4) {D_k12_n05_037 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_037)
    (hasc : D_k12_n05_037 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_037, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_037)).det = (544512469110400000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_037) ∩ D_k12_n05_037) ≤ (717733446:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_037 200000 z_k12_n05_037 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_037 i)) = some 15673584254721879491740616689202088960000000000000000000000 := by
    rw [←height_k12_n05_037]
    exact evaluate_k12_n05_037
  have htracks : tracks 12 D_k12_n05_037 (scaleRows 200000 z_k12_n05_037) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_037 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_037) (D := D_k12_n05_037)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_037 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 15673584254721879491740616689202088960000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_037 i)) (Z := z_k12_n05_037) (D := D_k12_n05_037) (t := plan_k12_n05_037)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_037 htracks
  exact hp.trans (price_k12_n05_037 hdet)

#print axioms rows_k12_n05_037

#print axioms normalized_k12_n05_037

#print axioms height_k12_n05_037

#print axioms evaluate_k12_n05_037

#print axioms chopped_k12_n05_037

#print axioms price_k12_n05_037

#print axioms sheet_k12_n05_037

def z_k12_n05_038 : intRows 5 := ![![15861,20541,20541,20541,22516],![17059,20541,20800,20800,20800],![17318,20541,20541,20800,20800],![15861,20541,20541,20800,22257],![18201,18201,20541,20800,22257]]

def a_k12_n05_038 : digs 5 := ![-2636100000000000,-2636100000000000,-2636100000000000,-2636100000000000,-2636100000000000]

def plan_k12_n05_038 : MidPlan 5 3 := (.node 0 4 (.node 3 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k12_n05_038 : ∀ i, ∑ j, z_k12_n05_038 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n05_038 : normalized (scaleRows 100000 z_k12_n05_038) :=
  normalized_of_rows (by decide) rows_k12_n05_038

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_038 : a_k12_n05_038 = fun i => ExtD.bitHeight 12 18290559 2 5 100000 (z_k12_n05_038 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_038 : wideNumer (10^18) plan_k12_n05_038 100000 z_k12_n05_038 a_k12_n05_038 = some 4096830307218421922413254566546342400000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_038 : Chopped (scaleRows 100000 z_k12_n05_038) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 100000 (z_k12_n05_038 i))) ((4096830307218421922413254566546342400000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k12_n05_038]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_038

theorem price_k12_n05_038 (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_038)).det = (22870461978000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k12_n05_038) * (normVol 4 * ((4096830307218421922413254566546342400000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (1008602209:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_038 hdet (by decide +kernel)

theorem sheet_k12_n05_038 (hf : FiniteKK 12 4) {D_k12_n05_038 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_038)
    (hasc : D_k12_n05_038 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_038, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_038)).det = (22870461978000000:ℤ) / (100000^5:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n05_038) ∩ D_k12_n05_038) ≤ (1008602209:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_038 100000 z_k12_n05_038 (fun i => ExtD.bitHeight 12 18290559 2 5 100000 (z_k12_n05_038 i)) = some 4096830307218421922413254566546342400000000000000000000000 := by
    rw [←height_k12_n05_038]
    exact evaluate_k12_n05_038
  have htracks : tracks 12 D_k12_n05_038 (scaleRows 100000 z_k12_n05_038) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 100000 (z_k12_n05_038 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k12_n05_038) (D := D_k12_n05_038)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_038 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 4096830307218421922413254566546342400000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 100000 (z_k12_n05_038 i)) (Z := z_k12_n05_038) (D := D_k12_n05_038) (t := plan_k12_n05_038)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_038 htracks
  exact hp.trans (price_k12_n05_038 hdet)

#print axioms rows_k12_n05_038

#print axioms normalized_k12_n05_038

#print axioms height_k12_n05_038

#print axioms evaluate_k12_n05_038

#print axioms chopped_k12_n05_038

#print axioms price_k12_n05_038

#print axioms sheet_k12_n05_038

def z_k12_n05_039 : intRows 5 := ![![31722,41082,41082,41082,45032],![34118,41082,41600,41600,41600],![34636,41082,41082,41600,41600],![37859,37859,41082,41600,41600],![36402,36402,41082,41600,44514]]

def a_k12_n05_039 : digs 5 := ![-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000]

def plan_k12_n05_039 : MidPlan 5 3 := (.node 0 3 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_039 : ∀ i, ∑ j, z_k12_n05_039 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_039 : normalized (scaleRows 200000 z_k12_n05_039) :=
  normalized_of_rows (by decide) rows_k12_n05_039

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_039 : a_k12_n05_039 = fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_039 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_039 : wideNumer (10^18) plan_k12_n05_039 200000 z_k12_n05_039 a_k12_n05_039 = some 15698386924711057540931271320279669760000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_039 : Chopped (scaleRows 200000 z_k12_n05_039) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_039 i))) ((15698386924711057540931271320279669760000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_039]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_039

theorem price_k12_n05_039 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_039)).det = (-504010249265600000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_039) * (normVol 4 * ((15698386924711057540931271320279669760000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (665397906:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_039 hdet (by decide +kernel)

theorem sheet_k12_n05_039 (hf : FiniteKK 12 4) {D_k12_n05_039 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_039)
    (hasc : D_k12_n05_039 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_039, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_039)).det = (-504010249265600000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_039) ∩ D_k12_n05_039) ≤ (665397906:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_039 200000 z_k12_n05_039 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_039 i)) = some 15698386924711057540931271320279669760000000000000000000000 := by
    rw [←height_k12_n05_039]
    exact evaluate_k12_n05_039
  have htracks : tracks 12 D_k12_n05_039 (scaleRows 200000 z_k12_n05_039) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_039 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_039) (D := D_k12_n05_039)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_039 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 15698386924711057540931271320279669760000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_039 i)) (Z := z_k12_n05_039) (D := D_k12_n05_039) (t := plan_k12_n05_039)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_039 htracks
  exact hp.trans (price_k12_n05_039 hdet)

#print axioms rows_k12_n05_039

#print axioms normalized_k12_n05_039

#print axioms height_k12_n05_039

#print axioms evaluate_k12_n05_039

#print axioms chopped_k12_n05_039

#print axioms price_k12_n05_039

#print axioms sheet_k12_n05_039

def z_k12_n05_040 : intRows 5 := ![![31722,41082,41082,41082,45032],![36402,36402,41082,41082,45032],![37600,37600,41600,41600,41600],![36143,36143,41600,41600,44514],![36402,36402,41082,41600,44514]]

def a_k12_n05_040 : digs 5 := ![-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000]

def plan_k12_n05_040 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 2 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k12_n05_040 : ∀ i, ∑ j, z_k12_n05_040 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_040 : normalized (scaleRows 200000 z_k12_n05_040) :=
  normalized_of_rows (by decide) rows_k12_n05_040

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_040 : a_k12_n05_040 = fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_040 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_040 : wideNumer (10^18) plan_k12_n05_040 200000 z_k12_n05_040 a_k12_n05_040 = some 17001081241453889557934312128924892160000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_040 : Chopped (scaleRows 200000 z_k12_n05_040) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_040 i))) ((17001081241453889557934312128924892160000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_040]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_040

theorem price_k12_n05_040 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_040)).det = (731854783296000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_040) * (normVol 4 * ((17001081241453889557934312128924892160000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (1046377737:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_040 hdet (by decide +kernel)

theorem sheet_k12_n05_040 (hf : FiniteKK 12 4) {D_k12_n05_040 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_040)
    (hasc : D_k12_n05_040 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_040, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_040)).det = (731854783296000000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_040) ∩ D_k12_n05_040) ≤ (1046377737:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_040 200000 z_k12_n05_040 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_040 i)) = some 17001081241453889557934312128924892160000000000000000000000 := by
    rw [←height_k12_n05_040]
    exact evaluate_k12_n05_040
  have htracks : tracks 12 D_k12_n05_040 (scaleRows 200000 z_k12_n05_040) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_040 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_040) (D := D_k12_n05_040)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_040 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 17001081241453889557934312128924892160000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_040 i)) (Z := z_k12_n05_040) (D := D_k12_n05_040) (t := plan_k12_n05_040)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_040 htracks
  exact hp.trans (price_k12_n05_040 hdet)

#print axioms rows_k12_n05_040

#print axioms normalized_k12_n05_040

#print axioms height_k12_n05_040

#print axioms evaluate_k12_n05_040

#print axioms chopped_k12_n05_040

#print axioms price_k12_n05_040

#print axioms sheet_k12_n05_040

def z_k12_n05_041 : intRows 5 := ![![31722,41082,41082,41082,45032],![36402,36402,41082,41082,45032],![37600,37600,41600,41600,41600],![37859,37859,41082,41600,41600],![36402,36402,41082,41600,44514]]

def a_k12_n05_041 : digs 5 := ![-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000]

def plan_k12_n05_041 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k12_n05_041 : ∀ i, ∑ j, z_k12_n05_041 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_041 : normalized (scaleRows 200000 z_k12_n05_041) :=
  normalized_of_rows (by decide) rows_k12_n05_041

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_041 : a_k12_n05_041 = fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_041 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_041 : wideNumer (10^18) plan_k12_n05_041 200000 z_k12_n05_041 a_k12_n05_041 = some 16362475827535230411444729575688622080000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_041 : Chopped (scaleRows 200000 z_k12_n05_041) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_041 i))) ((16362475827535230411444729575688622080000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_041]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_041

theorem price_k12_n05_041 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_041)).det = (-731854783296000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_041) * (normVol 4 * ((16362475827535230411444729575688622080000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (1007073031:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_041 hdet (by decide +kernel)

theorem sheet_k12_n05_041 (hf : FiniteKK 12 4) {D_k12_n05_041 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_041)
    (hasc : D_k12_n05_041 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_041, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_041)).det = (-731854783296000000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_041) ∩ D_k12_n05_041) ≤ (1007073031:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_041 200000 z_k12_n05_041 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_041 i)) = some 16362475827535230411444729575688622080000000000000000000000 := by
    rw [←height_k12_n05_041]
    exact evaluate_k12_n05_041
  have htracks : tracks 12 D_k12_n05_041 (scaleRows 200000 z_k12_n05_041) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_041 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_041) (D := D_k12_n05_041)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_041 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 16362475827535230411444729575688622080000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_041 i)) (Z := z_k12_n05_041) (D := D_k12_n05_041) (t := plan_k12_n05_041)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_041 htracks
  exact hp.trans (price_k12_n05_041 hdet)

#print axioms rows_k12_n05_041

#print axioms normalized_k12_n05_041

#print axioms height_k12_n05_041

#print axioms evaluate_k12_n05_041

#print axioms chopped_k12_n05_041

#print axioms price_k12_n05_041

#print axioms sheet_k12_n05_041

def z_k12_n05_042 : intRows 5 := ![![31722,41082,41082,41082,45032],![36402,36402,41082,41082,45032],![37600,37600,41600,41600,41600],![37859,37859,41082,41600,41600],![38118,38118,41082,41082,41600]]

def a_k12_n05_042 : digs 5 := ![-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000]

def plan_k12_n05_042 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_042 : ∀ i, ∑ j, z_k12_n05_042 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_042 : normalized (scaleRows 200000 z_k12_n05_042) :=
  normalized_of_rows (by decide) rows_k12_n05_042

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_042 : a_k12_n05_042 = fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_042 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_042 : wideNumer (10^18) plan_k12_n05_042 200000 z_k12_n05_042 a_k12_n05_042 = some 15744975869648212693955739249467719680000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_042 : Chopped (scaleRows 200000 z_k12_n05_042) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_042 i))) ((15744975869648212693955739249467719680000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_042]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_042

theorem price_k12_n05_042 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_042)).det = (861951138048000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_042) * (normVol 4 * ((15744975869648212693955739249467719680000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (1141331173:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_042 hdet (by decide +kernel)

theorem sheet_k12_n05_042 (hf : FiniteKK 12 4) {D_k12_n05_042 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_042)
    (hasc : D_k12_n05_042 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_042, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_042)).det = (861951138048000000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_042) ∩ D_k12_n05_042) ≤ (1141331173:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_042 200000 z_k12_n05_042 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_042 i)) = some 15744975869648212693955739249467719680000000000000000000000 := by
    rw [←height_k12_n05_042]
    exact evaluate_k12_n05_042
  have htracks : tracks 12 D_k12_n05_042 (scaleRows 200000 z_k12_n05_042) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_042 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_042) (D := D_k12_n05_042)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_042 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 15744975869648212693955739249467719680000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_042 i)) (Z := z_k12_n05_042) (D := D_k12_n05_042) (t := plan_k12_n05_042)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_042 htracks
  exact hp.trans (price_k12_n05_042 hdet)

#print axioms rows_k12_n05_042

#print axioms normalized_k12_n05_042

#print axioms height_k12_n05_042

#print axioms evaluate_k12_n05_042

#print axioms chopped_k12_n05_042

#print axioms price_k12_n05_042

#print axioms sheet_k12_n05_042

def z_k12_n05_043 : intRows 5 := ![![31722,41082,41082,41082,45032],![34118,41082,41600,41600,41600],![37600,37600,41600,41600,41600],![37859,37859,41082,41600,41600],![38118,38118,41082,41082,41600]]

def a_k12_n05_043 : digs 5 := ![-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000]

def plan_k12_n05_043 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_043 : ∀ i, ∑ j, z_k12_n05_043 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_043 : normalized (scaleRows 200000 z_k12_n05_043) :=
  normalized_of_rows (by decide) rows_k12_n05_043

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_043 : a_k12_n05_043 = fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_043 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_043 : wideNumer (10^18) plan_k12_n05_043 200000 z_k12_n05_043 a_k12_n05_043 = some 15073302131111601361410991636360826880000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_043 : Chopped (scaleRows 200000 z_k12_n05_043) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_043 i))) ((15073302131111601361410991636360826880000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_043]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_043

theorem price_k12_n05_043 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_043)).det = (-641306380915200000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_043) * (normVol 4 * ((15073302131111601361410991636360826880000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (812944688:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_043 hdet (by decide +kernel)

theorem sheet_k12_n05_043 (hf : FiniteKK 12 4) {D_k12_n05_043 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_043)
    (hasc : D_k12_n05_043 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_043, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_043)).det = (-641306380915200000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_043) ∩ D_k12_n05_043) ≤ (812944688:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_043 200000 z_k12_n05_043 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_043 i)) = some 15073302131111601361410991636360826880000000000000000000000 := by
    rw [←height_k12_n05_043]
    exact evaluate_k12_n05_043
  have htracks : tracks 12 D_k12_n05_043 (scaleRows 200000 z_k12_n05_043) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_043 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_043) (D := D_k12_n05_043)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_043 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 15073302131111601361410991636360826880000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_043 i)) (Z := z_k12_n05_043) (D := D_k12_n05_043) (t := plan_k12_n05_043)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_043 htracks
  exact hp.trans (price_k12_n05_043 hdet)

#print axioms rows_k12_n05_043

#print axioms normalized_k12_n05_043

#print axioms height_k12_n05_043

#print axioms evaluate_k12_n05_043

#print axioms chopped_k12_n05_043

#print axioms price_k12_n05_043

#print axioms sheet_k12_n05_043

def z_k12_n05_044 : intRows 5 := ![![31722,41082,41082,41082,45032],![34118,41082,41600,41600,41600],![34636,41082,41082,41600,41600],![37859,37859,41082,41600,41600],![38118,38118,41082,41082,41600]]

def a_k12_n05_044 : digs 5 := ![-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000]

def plan_k12_n05_044 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_044 : ∀ i, ∑ j, z_k12_n05_044 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_044 : normalized (scaleRows 200000 z_k12_n05_044) :=
  normalized_of_rows (by decide) rows_k12_n05_044

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_044 : a_k12_n05_044 = fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_044 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_044 : wideNumer (10^18) plan_k12_n05_044 200000 z_k12_n05_044 a_k12_n05_044 = some 15095414812632923978385799075429939200000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_044 : Chopped (scaleRows 200000 z_k12_n05_044) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_044 i))) ((15095414812632923978385799075429939200000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_044]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_044

theorem price_k12_n05_044 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_044)).det = (593604384172800000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_044) * (normVol 4 * ((15095414812632923978385799075429939200000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (753579688:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_044 hdet (by decide +kernel)

theorem sheet_k12_n05_044 (hf : FiniteKK 12 4) {D_k12_n05_044 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_044)
    (hasc : D_k12_n05_044 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_044, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_044)).det = (593604384172800000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_044) ∩ D_k12_n05_044) ≤ (753579688:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_044 200000 z_k12_n05_044 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_044 i)) = some 15095414812632923978385799075429939200000000000000000000000 := by
    rw [←height_k12_n05_044]
    exact evaluate_k12_n05_044
  have htracks : tracks 12 D_k12_n05_044 (scaleRows 200000 z_k12_n05_044) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_044 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_044) (D := D_k12_n05_044)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_044 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 15095414812632923978385799075429939200000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_044 i)) (Z := z_k12_n05_044) (D := D_k12_n05_044) (t := plan_k12_n05_044)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_044 htracks
  exact hp.trans (price_k12_n05_044 hdet)

#print axioms rows_k12_n05_044

#print axioms normalized_k12_n05_044

#print axioms height_k12_n05_044

#print axioms evaluate_k12_n05_044

#print axioms chopped_k12_n05_044

#print axioms price_k12_n05_044

#print axioms sheet_k12_n05_044

def z_k12_n05_045 : intRows 5 := ![![15861,20541,20541,20541,22516],![17059,20541,20800,20800,20800],![17318,20541,20541,20800,20800],![17577,20541,20541,20541,20800],![19059,19059,20541,20541,20800]]

def a_k12_n05_045 : digs 5 := ![-2636100000000000,-2636100000000000,-2636100000000000,-2636100000000000,-2636100000000000]

def plan_k12_n05_045 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 3 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_045 : ∀ i, ∑ j, z_k12_n05_045 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n05_045 : normalized (scaleRows 100000 z_k12_n05_045) :=
  normalized_of_rows (by decide) rows_k12_n05_045

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_045 : a_k12_n05_045 = fun i => ExtD.bitHeight 12 18290559 2 5 100000 (z_k12_n05_045 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_045 : wideNumer (10^18) plan_k12_n05_045 100000 z_k12_n05_045 a_k12_n05_045 = some 3779138313941691469961948807255904000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_045 : Chopped (scaleRows 100000 z_k12_n05_045) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 100000 (z_k12_n05_045 i))) ((3779138313941691469961948807255904000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k12_n05_045]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_045

theorem price_k12_n05_045 (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_045)).det = (-17059449607200000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k12_n05_045) * (normVol 4 * ((3779138313941691469961948807255904000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (693992544:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_045 hdet (by decide +kernel)

theorem sheet_k12_n05_045 (hf : FiniteKK 12 4) {D_k12_n05_045 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_045)
    (hasc : D_k12_n05_045 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_045, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_045)).det = (-17059449607200000:ℤ) / (100000^5:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n05_045) ∩ D_k12_n05_045) ≤ (693992544:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_045 100000 z_k12_n05_045 (fun i => ExtD.bitHeight 12 18290559 2 5 100000 (z_k12_n05_045 i)) = some 3779138313941691469961948807255904000000000000000000000000 := by
    rw [←height_k12_n05_045]
    exact evaluate_k12_n05_045
  have htracks : tracks 12 D_k12_n05_045 (scaleRows 100000 z_k12_n05_045) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 100000 (z_k12_n05_045 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k12_n05_045) (D := D_k12_n05_045)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_045 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 3779138313941691469961948807255904000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 100000 (z_k12_n05_045 i)) (Z := z_k12_n05_045) (D := D_k12_n05_045) (t := plan_k12_n05_045)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_045 htracks
  exact hp.trans (price_k12_n05_045 hdet)

#print axioms rows_k12_n05_045

#print axioms normalized_k12_n05_045

#print axioms height_k12_n05_045

#print axioms evaluate_k12_n05_045

#print axioms chopped_k12_n05_045

#print axioms price_k12_n05_045

#print axioms sheet_k12_n05_045

def z_k12_n05_046 : intRows 5 := ![![35672,41082,41082,41082,41082],![38377,38377,41082,41082,41082],![37600,37600,41600,41600,41600],![37859,37859,41082,41600,41600],![38118,38118,41082,41082,41600]]

def a_k12_n05_046 : digs 5 := ![-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000]

def plan_k12_n05_046 : MidPlan 5 3 := (.node 0 2 (.node 0 1 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 3 (.node 1 2 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k12_n05_046 : ∀ i, ∑ j, z_k12_n05_046 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_046 : normalized (scaleRows 200000 z_k12_n05_046) :=
  normalized_of_rows (by decide) rows_k12_n05_046

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_046 : a_k12_n05_046 = fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_046 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_046 : wideNumer (10^18) plan_k12_n05_046 200000 z_k12_n05_046 a_k12_n05_046 = some 14350358556681940173561287091132718080000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_046 : Chopped (scaleRows 200000 z_k12_n05_046) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_046 i))) ((14350358556681940173561287091132718080000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_046]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_046

theorem price_k12_n05_046 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_046)).det = (-75194581112000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_046) * (normVol 4 * ((14350358556681940173561287091132718080000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (90747847:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_046 hdet (by decide +kernel)

theorem sheet_k12_n05_046 (hf : FiniteKK 12 4) {D_k12_n05_046 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_046)
    (hasc : D_k12_n05_046 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_046, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_046)).det = (-75194581112000000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_046) ∩ D_k12_n05_046) ≤ (90747847:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_046 200000 z_k12_n05_046 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_046 i)) = some 14350358556681940173561287091132718080000000000000000000000 := by
    rw [←height_k12_n05_046]
    exact evaluate_k12_n05_046
  have htracks : tracks 12 D_k12_n05_046 (scaleRows 200000 z_k12_n05_046) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_046 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_046) (D := D_k12_n05_046)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_046 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 14350358556681940173561287091132718080000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_046 i)) (Z := z_k12_n05_046) (D := D_k12_n05_046) (t := plan_k12_n05_046)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_046 htracks
  exact hp.trans (price_k12_n05_046 hdet)

#print axioms rows_k12_n05_046

#print axioms normalized_k12_n05_046

#print axioms height_k12_n05_046

#print axioms evaluate_k12_n05_046

#print axioms chopped_k12_n05_046

#print axioms price_k12_n05_046

#print axioms sheet_k12_n05_046

def z_k12_n05_047 : intRows 5 := ![![35672,41082,41082,41082,41082],![34118,41082,41600,41600,41600],![37600,37600,41600,41600,41600],![37859,37859,41082,41600,41600],![38118,38118,41082,41082,41600]]

def a_k12_n05_047 : digs 5 := ![-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000]

def plan_k12_n05_047 : MidPlan 5 3 := (.node 1 4 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 0 2 .leaf .leaf) (.node 1 2 .leaf .leaf)))

theorem rows_k12_n05_047 : ∀ i, ∑ j, z_k12_n05_047 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_047 : normalized (scaleRows 200000 z_k12_n05_047) :=
  normalized_of_rows (by decide) rows_k12_n05_047

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_047 : a_k12_n05_047 = fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_047 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_047 : wideNumer (10^18) plan_k12_n05_047 200000 z_k12_n05_047 a_k12_n05_047 = some 14377006738183960534747975041228503040000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_047 : Chopped (scaleRows 200000 z_k12_n05_047) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_047 i))) ((14377006738183960534747975041228503040000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_047]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_047

theorem price_k12_n05_047 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_047)).det = (96793911804800000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_047) * (normVol 4 * ((14377006738183960534747975041228503040000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (117031710:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_047 hdet (by decide +kernel)

theorem sheet_k12_n05_047 (hf : FiniteKK 12 4) {D_k12_n05_047 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_047)
    (hasc : D_k12_n05_047 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_047, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_047)).det = (96793911804800000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_047) ∩ D_k12_n05_047) ≤ (117031710:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_047 200000 z_k12_n05_047 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_047 i)) = some 14377006738183960534747975041228503040000000000000000000000 := by
    rw [←height_k12_n05_047]
    exact evaluate_k12_n05_047
  have htracks : tracks 12 D_k12_n05_047 (scaleRows 200000 z_k12_n05_047) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_047 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_047) (D := D_k12_n05_047)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_047 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 14377006738183960534747975041228503040000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_047 i)) (Z := z_k12_n05_047) (D := D_k12_n05_047) (t := plan_k12_n05_047)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_047 htracks
  exact hp.trans (price_k12_n05_047 hdet)

#print axioms rows_k12_n05_047

#print axioms normalized_k12_n05_047

#print axioms height_k12_n05_047

#print axioms evaluate_k12_n05_047

#print axioms chopped_k12_n05_047

#print axioms price_k12_n05_047

#print axioms sheet_k12_n05_047

def z_k12_n05_048 : intRows 5 := ![![35672,41082,41082,41082,41082],![34118,41082,41600,41600,41600],![34636,41082,41082,41600,41600],![37859,37859,41082,41600,41600],![38118,38118,41082,41082,41600]]

def a_k12_n05_048 : digs 5 := ![-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000,-5272200000000000]

def plan_k12_n05_048 : MidPlan 5 3 := (.node 1 4 (.node 2 4 (.node 0 3 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k12_n05_048 : ∀ i, ∑ j, z_k12_n05_048 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_048 : normalized (scaleRows 200000 z_k12_n05_048) :=
  normalized_of_rows (by decide) rows_k12_n05_048

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_048 : a_k12_n05_048 = fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_048 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_048 : wideNumer (10^18) plan_k12_n05_048 200000 z_k12_n05_048 a_k12_n05_048 = some 14393707553591364045229067263772298240000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_048 : Chopped (scaleRows 200000 z_k12_n05_048) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_048 i))) ((14393707553591364045229067263772298240000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_048]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_048

theorem price_k12_n05_048 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_048)).det = (-89594134907200000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_048) * (normVol 4 * ((14393707553591364045229067263772298240000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (108452430:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_048 hdet (by decide +kernel)

theorem sheet_k12_n05_048 (hf : FiniteKK 12 4) {D_k12_n05_048 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_048)
    (hasc : D_k12_n05_048 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_048, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_048)).det = (-89594134907200000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_048) ∩ D_k12_n05_048) ≤ (108452430:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_048 200000 z_k12_n05_048 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_048 i)) = some 14393707553591364045229067263772298240000000000000000000000 := by
    rw [←height_k12_n05_048]
    exact evaluate_k12_n05_048
  have htracks : tracks 12 D_k12_n05_048 (scaleRows 200000 z_k12_n05_048) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_048 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_048) (D := D_k12_n05_048)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_048 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 14393707553591364045229067263772298240000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 200000 (z_k12_n05_048 i)) (Z := z_k12_n05_048) (D := D_k12_n05_048) (t := plan_k12_n05_048)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_048 htracks
  exact hp.trans (price_k12_n05_048 hdet)

#print axioms rows_k12_n05_048

#print axioms normalized_k12_n05_048

#print axioms height_k12_n05_048

#print axioms evaluate_k12_n05_048

#print axioms chopped_k12_n05_048

#print axioms price_k12_n05_048

#print axioms sheet_k12_n05_048

def z_k12_n05_049 : intRows 5 := ![![17836,20541,20541,20541,20541],![17059,20541,20800,20800,20800],![17318,20541,20541,20800,20800],![17577,20541,20541,20541,20800],![19059,19059,20541,20541,20800]]

def a_k12_n05_049 : digs 5 := ![-2636100000000000,-2636100000000000,-2636100000000000,-2636100000000000,-2636100000000000]

def plan_k12_n05_049 : MidPlan 5 3 := (.node 1 4 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k12_n05_049 : ∀ i, ∑ j, z_k12_n05_049 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n05_049 : normalized (scaleRows 100000 z_k12_n05_049) :=
  normalized_of_rows (by decide) rows_k12_n05_049

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_049 : a_k12_n05_049 = fun i => ExtD.bitHeight 12 18290559 2 5 100000 (z_k12_n05_049 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_049 : wideNumer (10^18) plan_k12_n05_049 100000 z_k12_n05_049 a_k12_n05_049 = some 3603093913760033248897913640072264960000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_049 : Chopped (scaleRows 100000 z_k12_n05_049) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 100000 (z_k12_n05_049 i))) ((3603093913760033248897913640072264960000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k12_n05_049]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_049

theorem price_k12_n05_049 (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_049)).det = (2574823687800000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k12_n05_049) * (normVol 4 * ((3603093913760033248897913640072264960000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (99866558:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_049 hdet (by decide +kernel)

theorem sheet_k12_n05_049 (hf : FiniteKK 12 4) {D_k12_n05_049 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_049)
    (hasc : D_k12_n05_049 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_049, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_049)).det = (2574823687800000:ℤ) / (100000^5:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n05_049) ∩ D_k12_n05_049) ≤ (99866558:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_049 100000 z_k12_n05_049 (fun i => ExtD.bitHeight 12 18290559 2 5 100000 (z_k12_n05_049 i)) = some 3603093913760033248897913640072264960000000000000000000000 := by
    rw [←height_k12_n05_049]
    exact evaluate_k12_n05_049
  have htracks : tracks 12 D_k12_n05_049 (scaleRows 100000 z_k12_n05_049) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 2 5 100000 (z_k12_n05_049 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k12_n05_049) (D := D_k12_n05_049)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_049 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 3603093913760033248897913640072264960000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 2 5 100000 (z_k12_n05_049 i)) (Z := z_k12_n05_049) (D := D_k12_n05_049) (t := plan_k12_n05_049)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_049 htracks
  exact hp.trans (price_k12_n05_049 hdet)

#print axioms rows_k12_n05_049

#print axioms normalized_k12_n05_049

#print axioms height_k12_n05_049

#print axioms evaluate_k12_n05_049

#print axioms chopped_k12_n05_049

#print axioms price_k12_n05_049

#print axioms sheet_k12_n05_049

def z_k12_n05_050 : intRows 5 := ![![37962,37962,37962,43057,43057],![31722,41082,41082,43057,43057],![36402,36402,41082,43057,43057],![37859,37859,41082,41600,41600],![36402,36402,41082,41600,44514]]

def a_k12_n05_050 : digs 5 := ![-8667000000000000,-8667000000000000,-8667000000000000,-8667000000000000,-8667000000000000]

def plan_k12_n05_050 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 0 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 1 3 .leaf .leaf)))

theorem rows_k12_n05_050 : ∀ i, ∑ j, z_k12_n05_050 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_050 : normalized (scaleRows 200000 z_k12_n05_050) :=
  normalized_of_rows (by decide) rows_k12_n05_050

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_050 : a_k12_n05_050 = fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_050 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_050 : wideNumer (10^18) plan_k12_n05_050 200000 z_k12_n05_050 a_k12_n05_050 = some 45258560958329410525696941691592448000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_050 : Chopped (scaleRows 200000 z_k12_n05_050) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_050 i))) ((45258560958329410525696941691592448000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_050]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_050

theorem price_k12_n05_050 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_050)).det = (-12398796783360000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_050) * (normVol 4 * ((45258560958329410525696941691592448000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (47191883945:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_050 hdet (by decide +kernel)

theorem sheet_k12_n05_050 (hf : FiniteKK 12 4) {D_k12_n05_050 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_050)
    (hasc : D_k12_n05_050 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_050, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_050)).det = (-12398796783360000000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_050) ∩ D_k12_n05_050) ≤ (47191883945:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_050 200000 z_k12_n05_050 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_050 i)) = some 45258560958329410525696941691592448000000000000000000000000 := by
    rw [←height_k12_n05_050]
    exact evaluate_k12_n05_050
  have htracks : tracks 12 D_k12_n05_050 (scaleRows 200000 z_k12_n05_050) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_050 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_050) (D := D_k12_n05_050)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_050 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 45258560958329410525696941691592448000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_050 i)) (Z := z_k12_n05_050) (D := D_k12_n05_050) (t := plan_k12_n05_050)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_050 htracks
  exact hp.trans (price_k12_n05_050 hdet)

#print axioms rows_k12_n05_050

#print axioms normalized_k12_n05_050

#print axioms height_k12_n05_050

#print axioms evaluate_k12_n05_050

#print axioms chopped_k12_n05_050

#print axioms price_k12_n05_050

#print axioms sheet_k12_n05_050

def z_k12_n05_051 : intRows 5 := ![![37962,37962,37962,43057,43057],![31722,41082,41082,43057,43057],![34636,41082,41082,41600,41600],![31722,41082,41082,41600,44514],![36402,36402,41082,41600,44514]]

def a_k12_n05_051 : digs 5 := ![-8667000000000000,-8667000000000000,-8667000000000000,-8667000000000000,-8667000000000000]

def plan_k12_n05_051 : MidPlan 5 3 := (.node 0 3 (.node 1 4 (.node 3 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_051 : ∀ i, ∑ j, z_k12_n05_051 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_051 : normalized (scaleRows 200000 z_k12_n05_051) :=
  normalized_of_rows (by decide) rows_k12_n05_051

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_051 : a_k12_n05_051 = fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_051 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_051 : wideNumer (10^18) plan_k12_n05_051 200000 z_k12_n05_051 a_k12_n05_051 = some 45470624015426797752594153106203648000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_051 : Chopped (scaleRows 200000 z_k12_n05_051) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_051 i))) ((45470624015426797752594153106203648000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_051]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_051

theorem price_k12_n05_051 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_051)).det = (-12398796783360000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_051) * (normVol 4 * ((45470624015426797752594153106203648000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (47413005760:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_051 hdet (by decide +kernel)

theorem sheet_k12_n05_051 (hf : FiniteKK 12 4) {D_k12_n05_051 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_051)
    (hasc : D_k12_n05_051 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_051, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_051)).det = (-12398796783360000000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_051) ∩ D_k12_n05_051) ≤ (47413005760:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_051 200000 z_k12_n05_051 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_051 i)) = some 45470624015426797752594153106203648000000000000000000000000 := by
    rw [←height_k12_n05_051]
    exact evaluate_k12_n05_051
  have htracks : tracks 12 D_k12_n05_051 (scaleRows 200000 z_k12_n05_051) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_051 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_051) (D := D_k12_n05_051)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_051 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 45470624015426797752594153106203648000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_051 i)) (Z := z_k12_n05_051) (D := D_k12_n05_051) (t := plan_k12_n05_051)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_051 htracks
  exact hp.trans (price_k12_n05_051 hdet)

#print axioms rows_k12_n05_051

#print axioms normalized_k12_n05_051

#print axioms height_k12_n05_051

#print axioms evaluate_k12_n05_051

#print axioms chopped_k12_n05_051

#print axioms price_k12_n05_051

#print axioms sheet_k12_n05_051

def z_k12_n05_052 : intRows 5 := ![![37962,37962,37962,43057,43057],![31722,41082,41082,43057,43057],![34636,41082,41082,41600,41600],![37859,37859,41082,41600,41600],![36402,36402,41082,41600,44514]]

def a_k12_n05_052 : digs 5 := ![-8667000000000000,-8667000000000000,-8667000000000000,-8667000000000000,-8667000000000000]

def plan_k12_n05_052 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k12_n05_052 : ∀ i, ∑ j, z_k12_n05_052 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_052 : normalized (scaleRows 200000 z_k12_n05_052) :=
  normalized_of_rows (by decide) rows_k12_n05_052

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_052 : a_k12_n05_052 = fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_052 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_052 : wideNumer (10^18) plan_k12_n05_052 200000 z_k12_n05_052 a_k12_n05_052 = some 43644921089441509680722666788425984000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_052 : Chopped (scaleRows 200000 z_k12_n05_052) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_052 i))) ((43644921089441509680722666788425984000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_052]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_052

theorem price_k12_n05_052 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_052)).det = (8538744024096000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_052) * (normVol 4 * ((43644921089441509680722666788425984000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (31341136376:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_052 hdet (by decide +kernel)

theorem sheet_k12_n05_052 (hf : FiniteKK 12 4) {D_k12_n05_052 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_052)
    (hasc : D_k12_n05_052 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_052, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_052)).det = (8538744024096000000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_052) ∩ D_k12_n05_052) ≤ (31341136376:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_052 200000 z_k12_n05_052 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_052 i)) = some 43644921089441509680722666788425984000000000000000000000000 := by
    rw [←height_k12_n05_052]
    exact evaluate_k12_n05_052
  have htracks : tracks 12 D_k12_n05_052 (scaleRows 200000 z_k12_n05_052) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_052 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_052) (D := D_k12_n05_052)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_052 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 43644921089441509680722666788425984000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_052 i)) (Z := z_k12_n05_052) (D := D_k12_n05_052) (t := plan_k12_n05_052)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_052 htracks
  exact hp.trans (price_k12_n05_052 hdet)

#print axioms rows_k12_n05_052

#print axioms normalized_k12_n05_052

#print axioms height_k12_n05_052

#print axioms evaluate_k12_n05_052

#print axioms chopped_k12_n05_052

#print axioms price_k12_n05_052

#print axioms sheet_k12_n05_052

def z_k12_n05_053 : intRows 5 := ![![37962,37962,37962,43057,43057],![34636,41082,41082,41600,41600],![31722,41082,41082,41600,44514],![36402,36402,41082,41600,44514],![37962,37962,37962,41600,44514]]

def a_k12_n05_053 : digs 5 := ![-8667000000000000,-8667000000000000,-8667000000000000,-8667000000000000,-8667000000000000]

def plan_k12_n05_053 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 4 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k12_n05_053 : ∀ i, ∑ j, z_k12_n05_053 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_053 : normalized (scaleRows 200000 z_k12_n05_053) :=
  normalized_of_rows (by decide) rows_k12_n05_053

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_053 : a_k12_n05_053 = fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_053 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_053 : wideNumer (10^18) plan_k12_n05_053 200000 z_k12_n05_053 a_k12_n05_053 = some 45265454051190891015500912488271616000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_053 : Chopped (scaleRows 200000 z_k12_n05_053) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_053 i))) ((45265454051190891015500912488271616000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_053]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_053

theorem price_k12_n05_053 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_053)).det = (-12398796783360000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_053) * (normVol 4 * ((45265454051190891015500912488271616000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (47199071492:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_053 hdet (by decide +kernel)

theorem sheet_k12_n05_053 (hf : FiniteKK 12 4) {D_k12_n05_053 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_053)
    (hasc : D_k12_n05_053 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_053, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_053)).det = (-12398796783360000000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_053) ∩ D_k12_n05_053) ≤ (47199071492:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_053 200000 z_k12_n05_053 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_053 i)) = some 45265454051190891015500912488271616000000000000000000000000 := by
    rw [←height_k12_n05_053]
    exact evaluate_k12_n05_053
  have htracks : tracks 12 D_k12_n05_053 (scaleRows 200000 z_k12_n05_053) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_053 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_053) (D := D_k12_n05_053)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_053 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 45265454051190891015500912488271616000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_053 i)) (Z := z_k12_n05_053) (D := D_k12_n05_053) (t := plan_k12_n05_053)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_053 htracks
  exact hp.trans (price_k12_n05_053 hdet)

#print axioms rows_k12_n05_053

#print axioms normalized_k12_n05_053

#print axioms height_k12_n05_053

#print axioms evaluate_k12_n05_053

#print axioms chopped_k12_n05_053

#print axioms price_k12_n05_053

#print axioms sheet_k12_n05_053

def z_k12_n05_054 : intRows 5 := ![![37962,37962,37962,43057,43057],![34636,41082,41082,41600,41600],![37859,37859,41082,41600,41600],![36402,36402,41082,41600,44514],![37962,37962,37962,41600,44514]]

def a_k12_n05_054 : digs 5 := ![-8667000000000000,-8667000000000000,-8667000000000000,-8667000000000000,-8667000000000000]

def plan_k12_n05_054 : MidPlan 5 3 := (.node 1 4 (.node 0 3 (.node 2 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k12_n05_054 : ∀ i, ∑ j, z_k12_n05_054 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_054 : normalized (scaleRows 200000 z_k12_n05_054) :=
  normalized_of_rows (by decide) rows_k12_n05_054

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_054 : a_k12_n05_054 = fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_054 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_054 : wideNumer (10^18) plan_k12_n05_054 200000 z_k12_n05_054 a_k12_n05_054 = some 43469478535767261111583414473763584000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_054 : Chopped (scaleRows 200000 z_k12_n05_054) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_054 i))) ((43469478535767261111583414473763584000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_054]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_054

theorem price_k12_n05_054 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_054)).det = (8538744024096000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_054) * (normVol 4 * ((43469478535767261111583414473763584000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (31215152209:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_054 hdet (by decide +kernel)

theorem sheet_k12_n05_054 (hf : FiniteKK 12 4) {D_k12_n05_054 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_054)
    (hasc : D_k12_n05_054 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_054, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_054)).det = (8538744024096000000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_054) ∩ D_k12_n05_054) ≤ (31215152209:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_054 200000 z_k12_n05_054 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_054 i)) = some 43469478535767261111583414473763584000000000000000000000000 := by
    rw [←height_k12_n05_054]
    exact evaluate_k12_n05_054
  have htracks : tracks 12 D_k12_n05_054 (scaleRows 200000 z_k12_n05_054) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_054 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_054) (D := D_k12_n05_054)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_054 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 43469478535767261111583414473763584000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_054 i)) (Z := z_k12_n05_054) (D := D_k12_n05_054) (t := plan_k12_n05_054)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_054 htracks
  exact hp.trans (price_k12_n05_054 hdet)

#print axioms rows_k12_n05_054

#print axioms normalized_k12_n05_054

#print axioms height_k12_n05_054

#print axioms evaluate_k12_n05_054

#print axioms chopped_k12_n05_054

#print axioms price_k12_n05_054

#print axioms sheet_k12_n05_054

def z_k12_n05_055 : intRows 5 := ![![113886,113886,113886,129171,129171],![103908,123246,123246,124800,124800],![113577,113577,123246,124800,124800],![116800,116800,116800,124800,124800],![113886,113886,113886,124800,133542]]

def a_k12_n05_055 : digs 5 := ![-26001000000000000,-26001000000000000,-26001000000000000,-26001000000000000,-26001000000000000]

def plan_k12_n05_055 : MidPlan 5 3 := (.node 1 4 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_055 : ∀ i, ∑ j, z_k12_n05_055 i j = 600000 := by
  decide +kernel

theorem normalized_k12_n05_055 : normalized (scaleRows 600000 z_k12_n05_055) :=
  normalized_of_rows (by decide) rows_k12_n05_055

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_055 : a_k12_n05_055 = fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_055 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_055 : wideNumer (10^18) plan_k12_n05_055 600000 z_k12_n05_055 a_k12_n05_055 = some 376175057041642987218407185970446464000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_055 : Chopped (scaleRows 600000 z_k12_n05_055) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_055 i))) ((376175057041642987218407185970446464000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k12_n05_055]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_055

theorem price_k12_n05_055 (hdet : (fullMatrix (scaleRows 600000 z_k12_n05_055)).det = (-1428942391770880800000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k12_n05_055) * (normVol 4 * ((376175057041642987218407185970446464000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (20670118436:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_055 hdet (by decide +kernel)

theorem sheet_k12_n05_055 (hf : FiniteKK 12 4) {D_k12_n05_055 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_055)
    (hasc : D_k12_n05_055 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_055, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k12_n05_055)).det = (-1428942391770880800000:ℤ) / (600000^5:ℤ)) :
    sheet 12 (shell (scaleRows 600000 z_k12_n05_055) ∩ D_k12_n05_055) ≤ (20670118436:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_055 600000 z_k12_n05_055 (fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_055 i)) = some 376175057041642987218407185970446464000000000000000000000000 := by
    rw [←height_k12_n05_055]
    exact evaluate_k12_n05_055
  have htracks : tracks 12 D_k12_n05_055 (scaleRows 600000 z_k12_n05_055) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_055 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k12_n05_055) (D := D_k12_n05_055)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_055 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 376175057041642987218407185970446464000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_055 i)) (Z := z_k12_n05_055) (D := D_k12_n05_055) (t := plan_k12_n05_055)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_055 htracks
  exact hp.trans (price_k12_n05_055 hdet)

#print axioms rows_k12_n05_055

#print axioms normalized_k12_n05_055

#print axioms height_k12_n05_055

#print axioms evaluate_k12_n05_055

#print axioms chopped_k12_n05_055

#print axioms price_k12_n05_055

#print axioms sheet_k12_n05_055

def z_k12_n05_056 : intRows 5 := ![![15861,20541,20541,20541,22516],![17318,20541,20541,20800,20800],![15861,20541,20541,20800,22257],![18201,18201,20541,20800,22257],![18981,18981,18981,20800,22257]]

def a_k12_n05_056 : digs 5 := ![-4333500000000000,-4333500000000000,-4333500000000000,-4333500000000000,-4333500000000000]

def plan_k12_n05_056 : MidPlan 5 3 := (.node 0 4 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k12_n05_056 : ∀ i, ∑ j, z_k12_n05_056 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n05_056 : normalized (scaleRows 100000 z_k12_n05_056) :=
  normalized_of_rows (by decide) rows_k12_n05_056

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_056 : a_k12_n05_056 = fun i => ExtD.bitHeight 12 18290559 3 5 100000 (z_k12_n05_056 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_056 : wideNumer (10^18) plan_k12_n05_056 100000 z_k12_n05_056 a_k12_n05_056 = some 11454916790931651244427348651120640000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_056 : Chopped (scaleRows 100000 z_k12_n05_056) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 100000 (z_k12_n05_056 i))) ((11454916790931651244427348651120640000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k12_n05_056]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_056

theorem price_k12_n05_056 (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_056)).det = (137752589520000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k12_n05_056) * (normVol 4 * ((11454916790931651244427348651120640000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (16985905839:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_056 hdet (by decide +kernel)

theorem sheet_k12_n05_056 (hf : FiniteKK 12 4) {D_k12_n05_056 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_056)
    (hasc : D_k12_n05_056 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_056, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_056)).det = (137752589520000000:ℤ) / (100000^5:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n05_056) ∩ D_k12_n05_056) ≤ (16985905839:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_056 100000 z_k12_n05_056 (fun i => ExtD.bitHeight 12 18290559 3 5 100000 (z_k12_n05_056 i)) = some 11454916790931651244427348651120640000000000000000000000000 := by
    rw [←height_k12_n05_056]
    exact evaluate_k12_n05_056
  have htracks : tracks 12 D_k12_n05_056 (scaleRows 100000 z_k12_n05_056) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 100000 (z_k12_n05_056 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k12_n05_056) (D := D_k12_n05_056)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_056 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 11454916790931651244427348651120640000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 3 5 100000 (z_k12_n05_056 i)) (Z := z_k12_n05_056) (D := D_k12_n05_056) (t := plan_k12_n05_056)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_056 htracks
  exact hp.trans (price_k12_n05_056 hdet)

#print axioms rows_k12_n05_056

#print axioms normalized_k12_n05_056

#print axioms height_k12_n05_056

#print axioms evaluate_k12_n05_056

#print axioms chopped_k12_n05_056

#print axioms price_k12_n05_056

#print axioms sheet_k12_n05_056

def z_k12_n05_057 : intRows 5 := ![![31722,41082,41082,41082,45032],![34636,41082,41082,41600,41600],![37859,37859,41082,41600,41600],![36402,36402,41082,41600,44514],![37962,37962,37962,41600,44514]]

def a_k12_n05_057 : digs 5 := ![-8667000000000000,-8667000000000000,-8667000000000000,-8667000000000000,-8667000000000000]

def plan_k12_n05_057 : MidPlan 5 3 := (.node 0 2 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k12_n05_057 : ∀ i, ∑ j, z_k12_n05_057 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_057 : normalized (scaleRows 200000 z_k12_n05_057) :=
  normalized_of_rows (by decide) rows_k12_n05_057

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_057 : a_k12_n05_057 = fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_057 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_057 : wideNumer (10^18) plan_k12_n05_057 200000 z_k12_n05_057 a_k12_n05_057 = some 43938133647661845810739434747818880000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_057 : Chopped (scaleRows 200000 z_k12_n05_057) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_057 i))) ((43938133647661845810739434747818880000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_057]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_057

theorem price_k12_n05_057 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_057)).det = (-3035737408704000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_057) * (normVol 4 * ((43938133647661845810739434747818880000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (11217416362:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_057 hdet (by decide +kernel)

theorem sheet_k12_n05_057 (hf : FiniteKK 12 4) {D_k12_n05_057 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_057)
    (hasc : D_k12_n05_057 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_057, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_057)).det = (-3035737408704000000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_057) ∩ D_k12_n05_057) ≤ (11217416362:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_057 200000 z_k12_n05_057 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_057 i)) = some 43938133647661845810739434747818880000000000000000000000000 := by
    rw [←height_k12_n05_057]
    exact evaluate_k12_n05_057
  have htracks : tracks 12 D_k12_n05_057 (scaleRows 200000 z_k12_n05_057) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_057 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_057) (D := D_k12_n05_057)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_057 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 43938133647661845810739434747818880000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_057 i)) (Z := z_k12_n05_057) (D := D_k12_n05_057) (t := plan_k12_n05_057)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_057 htracks
  exact hp.trans (price_k12_n05_057 hdet)

#print axioms rows_k12_n05_057

#print axioms normalized_k12_n05_057

#print axioms height_k12_n05_057

#print axioms evaluate_k12_n05_057

#print axioms chopped_k12_n05_057

#print axioms price_k12_n05_057

#print axioms sheet_k12_n05_057

def z_k12_n05_058 : intRows 5 := ![![95166,123246,123246,123246,135096],![103908,123246,123246,124800,124800],![113577,113577,123246,124800,124800],![116800,116800,116800,124800,124800],![113886,113886,113886,124800,133542]]

def a_k12_n05_058 : digs 5 := ![-26001000000000000,-26001000000000000,-26001000000000000,-26001000000000000,-26001000000000000]

def plan_k12_n05_058 : MidPlan 5 3 := (.node 0 3 (.node 1 4 (.node 0 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k12_n05_058 : ∀ i, ∑ j, z_k12_n05_058 i j = 600000 := by
  decide +kernel

theorem normalized_k12_n05_058 : normalized (scaleRows 600000 z_k12_n05_058) :=
  normalized_of_rows (by decide) rows_k12_n05_058

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_058 : a_k12_n05_058 = fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_058 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_058 : wideNumer (10^18) plan_k12_n05_058 600000 z_k12_n05_058 a_k12_n05_058 = some 380217659197758289063372032402612096000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_058 : Chopped (scaleRows 600000 z_k12_n05_058) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_058 i))) ((380217659197758289063372032402612096000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k12_n05_058]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_058

theorem price_k12_n05_058 (hdet : (fullMatrix (scaleRows 600000 z_k12_n05_058)).det = (508024817390059200000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k12_n05_058) * (normVol 4 * ((380217659197758289063372032402612096000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (7427718930:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_058 hdet (by decide +kernel)

theorem sheet_k12_n05_058 (hf : FiniteKK 12 4) {D_k12_n05_058 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_058)
    (hasc : D_k12_n05_058 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_058, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k12_n05_058)).det = (508024817390059200000:ℤ) / (600000^5:ℤ)) :
    sheet 12 (shell (scaleRows 600000 z_k12_n05_058) ∩ D_k12_n05_058) ≤ (7427718930:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_058 600000 z_k12_n05_058 (fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_058 i)) = some 380217659197758289063372032402612096000000000000000000000000 := by
    rw [←height_k12_n05_058]
    exact evaluate_k12_n05_058
  have htracks : tracks 12 D_k12_n05_058 (scaleRows 600000 z_k12_n05_058) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_058 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k12_n05_058) (D := D_k12_n05_058)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_058 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 380217659197758289063372032402612096000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_058 i)) (Z := z_k12_n05_058) (D := D_k12_n05_058) (t := plan_k12_n05_058)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_058 htracks
  exact hp.trans (price_k12_n05_058 hdet)

#print axioms rows_k12_n05_058

#print axioms normalized_k12_n05_058

#print axioms height_k12_n05_058

#print axioms evaluate_k12_n05_058

#print axioms chopped_k12_n05_058

#print axioms price_k12_n05_058

#print axioms sheet_k12_n05_058

def z_k12_n05_059 : intRows 5 := ![![31722,41082,41082,41082,45032],![36402,36402,41082,41082,45032],![37859,37859,41082,41600,41600],![36402,36402,41082,41600,44514],![37962,37962,37962,41600,44514]]

def a_k12_n05_059 : digs 5 := ![-8667000000000000,-8667000000000000,-8667000000000000,-8667000000000000,-8667000000000000]

def plan_k12_n05_059 : MidPlan 5 3 := (.node 0 2 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k12_n05_059 : ∀ i, ∑ j, z_k12_n05_059 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_059 : normalized (scaleRows 200000 z_k12_n05_059) :=
  normalized_of_rows (by decide) rows_k12_n05_059

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_059 : a_k12_n05_059 = fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_059 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_059 : wideNumer (10^18) plan_k12_n05_059 200000 z_k12_n05_059 a_k12_n05_059 = some 45872056643410734213015738198163584000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_059 : Chopped (scaleRows 200000 z_k12_n05_059) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_059 i))) ((45872056643410734213015738198163584000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_059]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_059

theorem price_k12_n05_059 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_059)).det = (4408082864640000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_059) * (normVol 4 * ((45872056643410734213015738198163584000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (17005327253:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_059 hdet (by decide +kernel)

theorem sheet_k12_n05_059 (hf : FiniteKK 12 4) {D_k12_n05_059 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_059)
    (hasc : D_k12_n05_059 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_059, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_059)).det = (4408082864640000000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_059) ∩ D_k12_n05_059) ≤ (17005327253:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_059 200000 z_k12_n05_059 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_059 i)) = some 45872056643410734213015738198163584000000000000000000000000 := by
    rw [←height_k12_n05_059]
    exact evaluate_k12_n05_059
  have htracks : tracks 12 D_k12_n05_059 (scaleRows 200000 z_k12_n05_059) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_059 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_059) (D := D_k12_n05_059)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_059 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 45872056643410734213015738198163584000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_059 i)) (Z := z_k12_n05_059) (D := D_k12_n05_059) (t := plan_k12_n05_059)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_059 htracks
  exact hp.trans (price_k12_n05_059 hdet)

#print axioms rows_k12_n05_059

#print axioms normalized_k12_n05_059

#print axioms height_k12_n05_059

#print axioms evaluate_k12_n05_059

#print axioms chopped_k12_n05_059

#print axioms price_k12_n05_059

#print axioms sheet_k12_n05_059

def z_k12_n05_060 : intRows 5 := ![![95166,123246,123246,123246,135096],![109206,109206,123246,123246,135096],![113577,113577,123246,124800,124800],![116800,116800,116800,124800,124800],![113886,113886,113886,124800,133542]]

def a_k12_n05_060 : digs 5 := ![-26001000000000000,-26001000000000000,-26001000000000000,-26001000000000000,-26001000000000000]

def plan_k12_n05_060 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 0 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k12_n05_060 : ∀ i, ∑ j, z_k12_n05_060 i j = 600000 := by
  decide +kernel

theorem normalized_k12_n05_060 : normalized (scaleRows 600000 z_k12_n05_060) :=
  normalized_of_rows (by decide) rows_k12_n05_060

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_060 : a_k12_n05_060 = fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_060 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_060 : wideNumer (10^18) plan_k12_n05_060 600000 z_k12_n05_060 a_k12_n05_060 = some 397370883938278713262167020494988160000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_060 : Chopped (scaleRows 600000 z_k12_n05_060) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_060 i))) ((397370883938278713262167020494988160000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k12_n05_060]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_060

theorem price_k12_n05_060 (hdet : (fullMatrix (scaleRows 600000 z_k12_n05_060)).det = (-737684190315072000000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k12_n05_060) * (normVol 4 * ((397370883938278713262167020494988160000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (11272098302:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_060 hdet (by decide +kernel)

theorem sheet_k12_n05_060 (hf : FiniteKK 12 4) {D_k12_n05_060 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_060)
    (hasc : D_k12_n05_060 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_060, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k12_n05_060)).det = (-737684190315072000000:ℤ) / (600000^5:ℤ)) :
    sheet 12 (shell (scaleRows 600000 z_k12_n05_060) ∩ D_k12_n05_060) ≤ (11272098302:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_060 600000 z_k12_n05_060 (fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_060 i)) = some 397370883938278713262167020494988160000000000000000000000000 := by
    rw [←height_k12_n05_060]
    exact evaluate_k12_n05_060
  have htracks : tracks 12 D_k12_n05_060 (scaleRows 600000 z_k12_n05_060) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_060 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k12_n05_060) (D := D_k12_n05_060)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_060 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 397370883938278713262167020494988160000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_060 i)) (Z := z_k12_n05_060) (D := D_k12_n05_060) (t := plan_k12_n05_060)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_060 htracks
  exact hp.trans (price_k12_n05_060 hdet)

#print axioms rows_k12_n05_060

#print axioms normalized_k12_n05_060

#print axioms height_k12_n05_060

#print axioms evaluate_k12_n05_060

#print axioms chopped_k12_n05_060

#print axioms price_k12_n05_060

#print axioms sheet_k12_n05_060

def z_k12_n05_061 : intRows 5 := ![![47583,61623,61623,61623,67548],![54603,54603,61623,61623,67548],![56943,56943,56943,61623,67548],![58400,58400,58400,62400,62400],![56943,56943,56943,62400,66771]]

def a_k12_n05_061 : digs 5 := ![-13000500000000000,-13000500000000000,-13000500000000000,-13000500000000000,-13000500000000000]

def plan_k12_n05_061 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 4 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_061 : ∀ i, ∑ j, z_k12_n05_061 i j = 300000 := by
  decide +kernel

theorem normalized_k12_n05_061 : normalized (scaleRows 300000 z_k12_n05_061) :=
  normalized_of_rows (by decide) rows_k12_n05_061

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_061 : a_k12_n05_061 = fun i => ExtD.bitHeight 12 18290559 3 5 300000 (z_k12_n05_061 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_061 : wideNumer (10^18) plan_k12_n05_061 300000 z_k12_n05_061 a_k12_n05_061 = some 103741009573900248319010295392479008000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_061 : Chopped (scaleRows 300000 z_k12_n05_061) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 300000 (z_k12_n05_061 i))) ((103741009573900248319010295392479008000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k12_n05_061]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_061

theorem price_k12_n05_061 (hdet : (fullMatrix (scaleRows 300000 z_k12_n05_061)).det = (33473879253360000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k12_n05_061) * (normVol 4 * ((103741009573900248319010295392479008000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (17092466370:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_061 hdet (by decide +kernel)

theorem sheet_k12_n05_061 (hf : FiniteKK 12 4) {D_k12_n05_061 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_061)
    (hasc : D_k12_n05_061 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_061, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k12_n05_061)).det = (33473879253360000000:ℤ) / (300000^5:ℤ)) :
    sheet 12 (shell (scaleRows 300000 z_k12_n05_061) ∩ D_k12_n05_061) ≤ (17092466370:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_061 300000 z_k12_n05_061 (fun i => ExtD.bitHeight 12 18290559 3 5 300000 (z_k12_n05_061 i)) = some 103741009573900248319010295392479008000000000000000000000000 := by
    rw [←height_k12_n05_061]
    exact evaluate_k12_n05_061
  have htracks : tracks 12 D_k12_n05_061 (scaleRows 300000 z_k12_n05_061) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 300000 (z_k12_n05_061 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k12_n05_061) (D := D_k12_n05_061)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_061 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 103741009573900248319010295392479008000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 3 5 300000 (z_k12_n05_061 i)) (Z := z_k12_n05_061) (D := D_k12_n05_061) (t := plan_k12_n05_061)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_061 htracks
  exact hp.trans (price_k12_n05_061 hdet)

#print axioms rows_k12_n05_061

#print axioms normalized_k12_n05_061

#print axioms height_k12_n05_061

#print axioms evaluate_k12_n05_061

#print axioms chopped_k12_n05_061

#print axioms price_k12_n05_061

#print axioms sheet_k12_n05_061

def z_k12_n05_062 : intRows 5 := ![![47583,61623,61623,61623,67548],![54603,54603,61623,61623,67548],![56943,56943,56943,61623,67548],![58400,58400,58400,62400,62400],![58659,58659,58659,61623,62400]]

def a_k12_n05_062 : digs 5 := ![-13000500000000000,-13000500000000000,-13000500000000000,-13000500000000000,-13000500000000000]

def plan_k12_n05_062 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_062 : ∀ i, ∑ j, z_k12_n05_062 i j = 300000 := by
  decide +kernel

theorem normalized_k12_n05_062 : normalized (scaleRows 300000 z_k12_n05_062) :=
  normalized_of_rows (by decide) rows_k12_n05_062

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_062 : a_k12_n05_062 = fun i => ExtD.bitHeight 12 18290559 3 5 300000 (z_k12_n05_062 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_062 : wideNumer (10^18) plan_k12_n05_062 300000 z_k12_n05_062 a_k12_n05_062 = some 99939522080036945178421719681176064000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_062 : Chopped (scaleRows 300000 z_k12_n05_062) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 300000 (z_k12_n05_062 i))) ((99939522080036945178421719681176064000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k12_n05_062]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_062

theorem price_k12_n05_062 (hdet : (fullMatrix (scaleRows 300000 z_k12_n05_062)).det = (-39424280575680000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k12_n05_062) * (normVol 4 * ((99939522080036945178421719681176064000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (19393190520:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_062 hdet (by decide +kernel)

theorem sheet_k12_n05_062 (hf : FiniteKK 12 4) {D_k12_n05_062 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_062)
    (hasc : D_k12_n05_062 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_062, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k12_n05_062)).det = (-39424280575680000000:ℤ) / (300000^5:ℤ)) :
    sheet 12 (shell (scaleRows 300000 z_k12_n05_062) ∩ D_k12_n05_062) ≤ (19393190520:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_062 300000 z_k12_n05_062 (fun i => ExtD.bitHeight 12 18290559 3 5 300000 (z_k12_n05_062 i)) = some 99939522080036945178421719681176064000000000000000000000000 := by
    rw [←height_k12_n05_062]
    exact evaluate_k12_n05_062
  have htracks : tracks 12 D_k12_n05_062 (scaleRows 300000 z_k12_n05_062) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 300000 (z_k12_n05_062 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k12_n05_062) (D := D_k12_n05_062)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_062 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 99939522080036945178421719681176064000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 3 5 300000 (z_k12_n05_062 i)) (Z := z_k12_n05_062) (D := D_k12_n05_062) (t := plan_k12_n05_062)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_062 htracks
  exact hp.trans (price_k12_n05_062 hdet)

#print axioms rows_k12_n05_062

#print axioms normalized_k12_n05_062

#print axioms height_k12_n05_062

#print axioms evaluate_k12_n05_062

#print axioms chopped_k12_n05_062

#print axioms price_k12_n05_062

#print axioms sheet_k12_n05_062

def z_k12_n05_063 : intRows 5 := ![![95166,123246,123246,123246,135096],![109206,109206,123246,123246,135096],![113577,113577,123246,124800,124800],![116800,116800,116800,124800,124800],![117318,117318,117318,123246,124800]]

def a_k12_n05_063 : digs 5 := ![-26001000000000000,-26001000000000000,-26001000000000000,-26001000000000000,-26001000000000000]

def plan_k12_n05_063 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_063 : ∀ i, ∑ j, z_k12_n05_063 i j = 600000 := by
  decide +kernel

theorem normalized_k12_n05_063 : normalized (scaleRows 600000 z_k12_n05_063) :=
  normalized_of_rows (by decide) rows_k12_n05_063

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_063 : a_k12_n05_063 = fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_063 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_063 : wideNumer (10^18) plan_k12_n05_063 600000 z_k12_n05_063 a_k12_n05_063 = some 382324054304311833148032496230097920000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_063 : Chopped (scaleRows 600000 z_k12_n05_063) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_063 i))) ((382324054304311833148032496230097920000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k12_n05_063]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_063

theorem price_k12_n05_063 (hdet : (fullMatrix (scaleRows 600000 z_k12_n05_063)).det = (868816795182336000000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k12_n05_063) * (normVol 4 * ((382324054304311833148032496230097920000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (12773151986:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_063 hdet (by decide +kernel)

theorem sheet_k12_n05_063 (hf : FiniteKK 12 4) {D_k12_n05_063 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_063)
    (hasc : D_k12_n05_063 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_063, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k12_n05_063)).det = (868816795182336000000:ℤ) / (600000^5:ℤ)) :
    sheet 12 (shell (scaleRows 600000 z_k12_n05_063) ∩ D_k12_n05_063) ≤ (12773151986:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_063 600000 z_k12_n05_063 (fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_063 i)) = some 382324054304311833148032496230097920000000000000000000000000 := by
    rw [←height_k12_n05_063]
    exact evaluate_k12_n05_063
  have htracks : tracks 12 D_k12_n05_063 (scaleRows 600000 z_k12_n05_063) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_063 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k12_n05_063) (D := D_k12_n05_063)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_063 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 382324054304311833148032496230097920000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_063 i)) (Z := z_k12_n05_063) (D := D_k12_n05_063) (t := plan_k12_n05_063)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_063 htracks
  exact hp.trans (price_k12_n05_063 hdet)

#print axioms rows_k12_n05_063

#print axioms normalized_k12_n05_063

#print axioms height_k12_n05_063

#print axioms evaluate_k12_n05_063

#print axioms chopped_k12_n05_063

#print axioms price_k12_n05_063

#print axioms sheet_k12_n05_063

def z_k12_n05_064 : intRows 5 := ![![31722,41082,41082,41082,45032],![36402,36402,41082,41082,45032],![37859,37859,41082,41600,41600],![38118,38118,41082,41082,41600],![39106,39106,39106,41082,41600]]

def a_k12_n05_064 : digs 5 := ![-8667000000000000,-8667000000000000,-8667000000000000,-8667000000000000,-8667000000000000]

def plan_k12_n05_064 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_064 : ∀ i, ∑ j, z_k12_n05_064 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_064 : normalized (scaleRows 200000 z_k12_n05_064) :=
  normalized_of_rows (by decide) rows_k12_n05_064

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_064 : a_k12_n05_064 = fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_064 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_064 : wideNumer (10^18) plan_k12_n05_064 200000 z_k12_n05_064 a_k12_n05_064 = some 42526507453159609322036189297178624000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_064 : Chopped (scaleRows 200000 z_k12_n05_064) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_064 i))) ((42526507453159609322036189297178624000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_064]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_064

theorem price_k12_n05_064 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_064)).det = (-3288060711936000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_064) * (normVol 4 * ((42526507453159609322036189297178624000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (11759438286:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_064 hdet (by decide +kernel)

theorem sheet_k12_n05_064 (hf : FiniteKK 12 4) {D_k12_n05_064 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_064)
    (hasc : D_k12_n05_064 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_064, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_064)).det = (-3288060711936000000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_064) ∩ D_k12_n05_064) ≤ (11759438286:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_064 200000 z_k12_n05_064 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_064 i)) = some 42526507453159609322036189297178624000000000000000000000000 := by
    rw [←height_k12_n05_064]
    exact evaluate_k12_n05_064
  have htracks : tracks 12 D_k12_n05_064 (scaleRows 200000 z_k12_n05_064) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_064 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_064) (D := D_k12_n05_064)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_064 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 42526507453159609322036189297178624000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_064 i)) (Z := z_k12_n05_064) (D := D_k12_n05_064) (t := plan_k12_n05_064)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_064 htracks
  exact hp.trans (price_k12_n05_064 hdet)

#print axioms rows_k12_n05_064

#print axioms normalized_k12_n05_064

#print axioms height_k12_n05_064

#print axioms evaluate_k12_n05_064

#print axioms chopped_k12_n05_064

#print axioms price_k12_n05_064

#print axioms sheet_k12_n05_064

def z_k12_n05_065 : intRows 5 := ![![95166,123246,123246,123246,135096],![103908,123246,123246,124800,124800],![113577,113577,123246,124800,124800],![116800,116800,116800,124800,124800],![117318,117318,117318,123246,124800]]

def a_k12_n05_065 : digs 5 := ![-26001000000000000,-26001000000000000,-26001000000000000,-26001000000000000,-26001000000000000]

def plan_k12_n05_065 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_065 : ∀ i, ∑ j, z_k12_n05_065 i j = 600000 := by
  decide +kernel

theorem normalized_k12_n05_065 : normalized (scaleRows 600000 z_k12_n05_065) :=
  normalized_of_rows (by decide) rows_k12_n05_065

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_065 : a_k12_n05_065 = fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_065 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_065 : wideNumer (10^18) plan_k12_n05_065 600000 z_k12_n05_065 a_k12_n05_065 = some 365887192919473395492048672133547520000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_065 : Chopped (scaleRows 600000 z_k12_n05_065) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_065 i))) ((365887192919473395492048672133547520000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k12_n05_065]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_065

theorem price_k12_n05_065 (hdet : (fullMatrix (scaleRows 600000 z_k12_n05_065)).det = (-598332592066809600000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k12_n05_065) * (normVol 4 * ((365887192919473395492048672133547520000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (8418372090:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_065 hdet (by decide +kernel)

theorem sheet_k12_n05_065 (hf : FiniteKK 12 4) {D_k12_n05_065 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_065)
    (hasc : D_k12_n05_065 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_065, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k12_n05_065)).det = (-598332592066809600000:ℤ) / (600000^5:ℤ)) :
    sheet 12 (shell (scaleRows 600000 z_k12_n05_065) ∩ D_k12_n05_065) ≤ (8418372090:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_065 600000 z_k12_n05_065 (fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_065 i)) = some 365887192919473395492048672133547520000000000000000000000000 := by
    rw [←height_k12_n05_065]
    exact evaluate_k12_n05_065
  have htracks : tracks 12 D_k12_n05_065 (scaleRows 600000 z_k12_n05_065) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_065 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k12_n05_065) (D := D_k12_n05_065)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_065 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 365887192919473395492048672133547520000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_065 i)) (Z := z_k12_n05_065) (D := D_k12_n05_065) (t := plan_k12_n05_065)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_065 htracks
  exact hp.trans (price_k12_n05_065 hdet)

#print axioms rows_k12_n05_065

#print axioms normalized_k12_n05_065

#print axioms height_k12_n05_065

#print axioms evaluate_k12_n05_065

#print axioms chopped_k12_n05_065

#print axioms price_k12_n05_065

#print axioms sheet_k12_n05_065

def z_k12_n05_066 : intRows 5 := ![![31722,41082,41082,41082,45032],![34636,41082,41082,41600,41600],![37859,37859,41082,41600,41600],![38118,38118,41082,41082,41600],![39106,39106,39106,41082,41600]]

def a_k12_n05_066 : digs 5 := ![-8667000000000000,-8667000000000000,-8667000000000000,-8667000000000000,-8667000000000000]

def plan_k12_n05_066 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_066 : ∀ i, ∑ j, z_k12_n05_066 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_066 : normalized (scaleRows 200000 z_k12_n05_066) :=
  normalized_of_rows (by decide) rows_k12_n05_066

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_066 : a_k12_n05_066 = fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_066 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_066 : wideNumer (10^18) plan_k12_n05_066 200000 z_k12_n05_066 a_k12_n05_066 = some 40670029519796587445858816939109888000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_066 : Chopped (scaleRows 200000 z_k12_n05_066) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_066 i))) ((40670029519796587445858816939109888000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_066]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_066

theorem price_k12_n05_066 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_066)).det = (2264405913369600000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_066) * (normVol 4 * ((40670029519796587445858816939109888000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (7744899742:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_066 hdet (by decide +kernel)

theorem sheet_k12_n05_066 (hf : FiniteKK 12 4) {D_k12_n05_066 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_066)
    (hasc : D_k12_n05_066 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_066, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_066)).det = (2264405913369600000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_066) ∩ D_k12_n05_066) ≤ (7744899742:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_066 200000 z_k12_n05_066 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_066 i)) = some 40670029519796587445858816939109888000000000000000000000000 := by
    rw [←height_k12_n05_066]
    exact evaluate_k12_n05_066
  have htracks : tracks 12 D_k12_n05_066 (scaleRows 200000 z_k12_n05_066) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_066 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_066) (D := D_k12_n05_066)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_066 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 40670029519796587445858816939109888000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_066 i)) (Z := z_k12_n05_066) (D := D_k12_n05_066) (t := plan_k12_n05_066)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_066 htracks
  exact hp.trans (price_k12_n05_066 hdet)

#print axioms rows_k12_n05_066

#print axioms normalized_k12_n05_066

#print axioms height_k12_n05_066

#print axioms evaluate_k12_n05_066

#print axioms chopped_k12_n05_066

#print axioms price_k12_n05_066

#print axioms sheet_k12_n05_066

def z_k12_n05_067 : intRows 5 := ![![15861,20541,20541,20541,22516],![17318,20541,20541,20800,20800],![17577,20541,20541,20541,20800],![19059,19059,20541,20541,20800],![19553,19553,19553,20541,20800]]

def a_k12_n05_067 : digs 5 := ![-4333500000000000,-4333500000000000,-4333500000000000,-4333500000000000,-4333500000000000]

def plan_k12_n05_067 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_067 : ∀ i, ∑ j, z_k12_n05_067 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n05_067 : normalized (scaleRows 100000 z_k12_n05_067) :=
  normalized_of_rows (by decide) rows_k12_n05_067

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_067 : a_k12_n05_067 = fun i => ExtD.bitHeight 12 18290559 3 5 100000 (z_k12_n05_067 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_067 : wideNumer (10^18) plan_k12_n05_067 100000 z_k12_n05_067 a_k12_n05_067 = some 10180155506388336297195313151392992000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_067 : Chopped (scaleRows 100000 z_k12_n05_067) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 100000 (z_k12_n05_067 i))) ((10180155506388336297195313151392992000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k12_n05_067]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_067

theorem price_k12_n05_067 (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_067)).det = (-65076201590400000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k12_n05_067) * (normVol 4 * ((10180155506388336297195313151392992000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (7131380510:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_067 hdet (by decide +kernel)

theorem sheet_k12_n05_067 (hf : FiniteKK 12 4) {D_k12_n05_067 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_067)
    (hasc : D_k12_n05_067 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_067, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_067)).det = (-65076201590400000:ℤ) / (100000^5:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n05_067) ∩ D_k12_n05_067) ≤ (7131380510:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_067 100000 z_k12_n05_067 (fun i => ExtD.bitHeight 12 18290559 3 5 100000 (z_k12_n05_067 i)) = some 10180155506388336297195313151392992000000000000000000000000 := by
    rw [←height_k12_n05_067]
    exact evaluate_k12_n05_067
  have htracks : tracks 12 D_k12_n05_067 (scaleRows 100000 z_k12_n05_067) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 100000 (z_k12_n05_067 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k12_n05_067) (D := D_k12_n05_067)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_067 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 10180155506388336297195313151392992000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 3 5 100000 (z_k12_n05_067 i)) (Z := z_k12_n05_067) (D := D_k12_n05_067) (t := plan_k12_n05_067)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_067 htracks
  exact hp.trans (price_k12_n05_067 hdet)

#print axioms rows_k12_n05_067

#print axioms normalized_k12_n05_067

#print axioms height_k12_n05_067

#print axioms evaluate_k12_n05_067

#print axioms chopped_k12_n05_067

#print axioms price_k12_n05_067

#print axioms sheet_k12_n05_067

def z_k12_n05_068 : intRows 5 := ![![107016,123246,123246,123246,123246],![115131,115131,123246,123246,123246],![117836,117836,117836,123246,123246],![116800,116800,116800,124800,124800],![117318,117318,117318,123246,124800]]

def a_k12_n05_068 : digs 5 := ![-26001000000000000,-26001000000000000,-26001000000000000,-26001000000000000,-26001000000000000]

def plan_k12_n05_068 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 0 2 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_068 : ∀ i, ∑ j, z_k12_n05_068 i j = 600000 := by
  decide +kernel

theorem normalized_k12_n05_068 : normalized (scaleRows 600000 z_k12_n05_068) :=
  normalized_of_rows (by decide) rows_k12_n05_068

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_068 : a_k12_n05_068 = fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_068 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_068 : wideNumer (10^18) plan_k12_n05_068 600000 z_k12_n05_068 a_k12_n05_068 = some 348346779922270972189008557654492160000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_068 : Chopped (scaleRows 600000 z_k12_n05_068) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_068 i))) ((348346779922270972189008557654492160000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k12_n05_068]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_068

theorem price_k12_n05_068 (hdet : (fullMatrix (scaleRows 600000 z_k12_n05_068)).det = (63612002681640000000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k12_n05_068) * (normVol 4 * ((348346779922270972189008557654492160000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (852097161:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_068 hdet (by decide +kernel)

theorem sheet_k12_n05_068 (hf : FiniteKK 12 4) {D_k12_n05_068 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_068)
    (hasc : D_k12_n05_068 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_068, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k12_n05_068)).det = (63612002681640000000:ℤ) / (600000^5:ℤ)) :
    sheet 12 (shell (scaleRows 600000 z_k12_n05_068) ∩ D_k12_n05_068) ≤ (852097161:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_068 600000 z_k12_n05_068 (fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_068 i)) = some 348346779922270972189008557654492160000000000000000000000000 := by
    rw [←height_k12_n05_068]
    exact evaluate_k12_n05_068
  have htracks : tracks 12 D_k12_n05_068 (scaleRows 600000 z_k12_n05_068) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_068 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k12_n05_068) (D := D_k12_n05_068)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_068 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 348346779922270972189008557654492160000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_068 i)) (Z := z_k12_n05_068) (D := D_k12_n05_068) (t := plan_k12_n05_068)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_068 htracks
  exact hp.trans (price_k12_n05_068 hdet)

#print axioms rows_k12_n05_068

#print axioms normalized_k12_n05_068

#print axioms height_k12_n05_068

#print axioms evaluate_k12_n05_068

#print axioms chopped_k12_n05_068

#print axioms price_k12_n05_068

#print axioms sheet_k12_n05_068

def z_k12_n05_069 : intRows 5 := ![![107016,123246,123246,123246,123246],![115131,115131,123246,123246,123246],![113577,113577,123246,124800,124800],![116800,116800,116800,124800,124800],![117318,117318,117318,123246,124800]]

def a_k12_n05_069 : digs 5 := ![-26001000000000000,-26001000000000000,-26001000000000000,-26001000000000000,-26001000000000000]

def plan_k12_n05_069 : MidPlan 5 3 := (.node 0 3 (.node 2 4 (.node 1 3 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_069 : ∀ i, ∑ j, z_k12_n05_069 i j = 600000 := by
  decide +kernel

theorem normalized_k12_n05_069 : normalized (scaleRows 600000 z_k12_n05_069) :=
  normalized_of_rows (by decide) rows_k12_n05_069

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_069 : a_k12_n05_069 = fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_069 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_069 : wideNumer (10^18) plan_k12_n05_069 600000 z_k12_n05_069 a_k12_n05_069 = some 348598415886704609686185231939111552000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_069 : Chopped (scaleRows 600000 z_k12_n05_069) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_069 i))) ((348598415886704609686185231939111552000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k12_n05_069]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_069

theorem price_k12_n05_069 (hdet : (fullMatrix (scaleRows 600000 z_k12_n05_069)).det = (-75793524821784000000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k12_n05_069) * (normVol 4 * ((348598415886704609686185231939111552000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (1016004808:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_069 hdet (by decide +kernel)

theorem sheet_k12_n05_069 (hf : FiniteKK 12 4) {D_k12_n05_069 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_069)
    (hasc : D_k12_n05_069 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_069, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k12_n05_069)).det = (-75793524821784000000:ℤ) / (600000^5:ℤ)) :
    sheet 12 (shell (scaleRows 600000 z_k12_n05_069) ∩ D_k12_n05_069) ≤ (1016004808:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_069 600000 z_k12_n05_069 (fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_069 i)) = some 348598415886704609686185231939111552000000000000000000000000 := by
    rw [←height_k12_n05_069]
    exact evaluate_k12_n05_069
  have htracks : tracks 12 D_k12_n05_069 (scaleRows 600000 z_k12_n05_069) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_069 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k12_n05_069) (D := D_k12_n05_069)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_069 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 348598415886704609686185231939111552000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_069 i)) (Z := z_k12_n05_069) (D := D_k12_n05_069) (t := plan_k12_n05_069)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_069 htracks
  exact hp.trans (price_k12_n05_069 hdet)

#print axioms rows_k12_n05_069

#print axioms normalized_k12_n05_069

#print axioms height_k12_n05_069

#print axioms evaluate_k12_n05_069

#print axioms chopped_k12_n05_069

#print axioms price_k12_n05_069

#print axioms sheet_k12_n05_069

def z_k12_n05_070 : intRows 5 := ![![35672,41082,41082,41082,41082],![38377,38377,41082,41082,41082],![37859,37859,41082,41600,41600],![38118,38118,41082,41082,41600],![39106,39106,39106,41082,41600]]

def a_k12_n05_070 : digs 5 := ![-8667000000000000,-8667000000000000,-8667000000000000,-8667000000000000,-8667000000000000]

def plan_k12_n05_070 : MidPlan 5 3 := (.node 0 4 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k12_n05_070 : ∀ i, ∑ j, z_k12_n05_070 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_070 : normalized (scaleRows 200000 z_k12_n05_070) :=
  normalized_of_rows (by decide) rows_k12_n05_070

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_070 : a_k12_n05_070 = fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_070 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_070 : wideNumer (10^18) plan_k12_n05_070 200000 z_k12_n05_070 a_k12_n05_070 = some 38743890441188970496360400338976640000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_070 : Chopped (scaleRows 200000 z_k12_n05_070) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_070 i))) ((38743890441188970496360400338976640000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_070]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_070

theorem price_k12_n05_070 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_070)).det = (286842649184000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_070) * (normVol 4 * ((38743890441188970496360400338976640000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (934617665:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_070 hdet (by decide +kernel)

theorem sheet_k12_n05_070 (hf : FiniteKK 12 4) {D_k12_n05_070 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_070)
    (hasc : D_k12_n05_070 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_070, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_070)).det = (286842649184000000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_070) ∩ D_k12_n05_070) ≤ (934617665:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_070 200000 z_k12_n05_070 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_070 i)) = some 38743890441188970496360400338976640000000000000000000000000 := by
    rw [←height_k12_n05_070]
    exact evaluate_k12_n05_070
  have htracks : tracks 12 D_k12_n05_070 (scaleRows 200000 z_k12_n05_070) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_070 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_070) (D := D_k12_n05_070)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_070 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 38743890441188970496360400338976640000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_070 i)) (Z := z_k12_n05_070) (D := D_k12_n05_070) (t := plan_k12_n05_070)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_070 htracks
  exact hp.trans (price_k12_n05_070 hdet)

#print axioms rows_k12_n05_070

#print axioms normalized_k12_n05_070

#print axioms height_k12_n05_070

#print axioms evaluate_k12_n05_070

#print axioms chopped_k12_n05_070

#print axioms price_k12_n05_070

#print axioms sheet_k12_n05_070

def z_k12_n05_071 : intRows 5 := ![![107016,123246,123246,123246,123246],![103908,123246,123246,124800,124800],![113577,113577,123246,124800,124800],![116800,116800,116800,124800,124800],![117318,117318,117318,123246,124800]]

def a_k12_n05_071 : digs 5 := ![-26001000000000000,-26001000000000000,-26001000000000000,-26001000000000000,-26001000000000000]

def plan_k12_n05_071 : MidPlan 5 3 := (.node 1 4 (.node 0 3 (.node 2 4 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)))

theorem rows_k12_n05_071 : ∀ i, ∑ j, z_k12_n05_071 i j = 600000 := by
  decide +kernel

theorem normalized_k12_n05_071 : normalized (scaleRows 600000 z_k12_n05_071) :=
  normalized_of_rows (by decide) rows_k12_n05_071

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_071 : a_k12_n05_071 = fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_071 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_071 : wideNumer (10^18) plan_k12_n05_071 600000 z_k12_n05_071 a_k12_n05_071 = some 349085719935122261304341004999437952000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_071 : Chopped (scaleRows 600000 z_k12_n05_071) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_071 i))) ((349085719935122261304341004999437952000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k12_n05_071]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_071

theorem price_k12_n05_071 (hdet : (fullMatrix (scaleRows 600000 z_k12_n05_071)).det = (90307774676750400000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k12_n05_071) * (normVol 4 * ((349085719935122261304341004999437952000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (1212259158:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_071 hdet (by decide +kernel)

theorem sheet_k12_n05_071 (hf : FiniteKK 12 4) {D_k12_n05_071 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_071)
    (hasc : D_k12_n05_071 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_071, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k12_n05_071)).det = (90307774676750400000:ℤ) / (600000^5:ℤ)) :
    sheet 12 (shell (scaleRows 600000 z_k12_n05_071) ∩ D_k12_n05_071) ≤ (1212259158:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_071 600000 z_k12_n05_071 (fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_071 i)) = some 349085719935122261304341004999437952000000000000000000000000 := by
    rw [←height_k12_n05_071]
    exact evaluate_k12_n05_071
  have htracks : tracks 12 D_k12_n05_071 (scaleRows 600000 z_k12_n05_071) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_071 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k12_n05_071) (D := D_k12_n05_071)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_071 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 349085719935122261304341004999437952000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 3 5 600000 (z_k12_n05_071 i)) (Z := z_k12_n05_071) (D := D_k12_n05_071) (t := plan_k12_n05_071)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_071 htracks
  exact hp.trans (price_k12_n05_071 hdet)

#print axioms rows_k12_n05_071

#print axioms normalized_k12_n05_071

#print axioms height_k12_n05_071

#print axioms evaluate_k12_n05_071

#print axioms chopped_k12_n05_071

#print axioms price_k12_n05_071

#print axioms sheet_k12_n05_071

def z_k12_n05_072 : intRows 5 := ![![35672,41082,41082,41082,41082],![34636,41082,41082,41600,41600],![37859,37859,41082,41600,41600],![38118,38118,41082,41082,41600],![39106,39106,39106,41082,41600]]

def a_k12_n05_072 : digs 5 := ![-8667000000000000,-8667000000000000,-8667000000000000,-8667000000000000,-8667000000000000]

def plan_k12_n05_072 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 3 (.node 0 2 .leaf .leaf) (.node 1 2 .leaf .leaf)))

theorem rows_k12_n05_072 : ∀ i, ∑ j, z_k12_n05_072 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_072 : normalized (scaleRows 200000 z_k12_n05_072) :=
  normalized_of_rows (by decide) rows_k12_n05_072

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_072 : a_k12_n05_072 = fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_072 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_072 : wideNumer (10^18) plan_k12_n05_072 200000 z_k12_n05_072 a_k12_n05_072 = some 38799940945280850849249143316018432000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_072 : Chopped (scaleRows 200000 z_k12_n05_072) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_072 i))) ((38799940945280850849249143316018432000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_072]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_072

theorem price_k12_n05_072 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_072)).det = (-341772221190400000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_072) * (normVol 4 * ((38799940945280850849249143316018432000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (1115205385:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_072 hdet (by decide +kernel)

theorem sheet_k12_n05_072 (hf : FiniteKK 12 4) {D_k12_n05_072 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_072)
    (hasc : D_k12_n05_072 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_072, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_072)).det = (-341772221190400000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_072) ∩ D_k12_n05_072) ≤ (1115205385:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_072 200000 z_k12_n05_072 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_072 i)) = some 38799940945280850849249143316018432000000000000000000000000 := by
    rw [←height_k12_n05_072]
    exact evaluate_k12_n05_072
  have htracks : tracks 12 D_k12_n05_072 (scaleRows 200000 z_k12_n05_072) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_072 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_072) (D := D_k12_n05_072)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_072 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 38799940945280850849249143316018432000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 3 5 200000 (z_k12_n05_072 i)) (Z := z_k12_n05_072) (D := D_k12_n05_072) (t := plan_k12_n05_072)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_072 htracks
  exact hp.trans (price_k12_n05_072 hdet)

#print axioms rows_k12_n05_072

#print axioms normalized_k12_n05_072

#print axioms height_k12_n05_072

#print axioms evaluate_k12_n05_072

#print axioms chopped_k12_n05_072

#print axioms price_k12_n05_072

#print axioms sheet_k12_n05_072

def z_k12_n05_073 : intRows 5 := ![![17836,20541,20541,20541,20541],![17318,20541,20541,20800,20800],![17577,20541,20541,20541,20800],![19059,19059,20541,20541,20800],![19553,19553,19553,20541,20800]]

def a_k12_n05_073 : digs 5 := ![-4333500000000000,-4333500000000000,-4333500000000000,-4333500000000000,-4333500000000000]

def plan_k12_n05_073 : MidPlan 5 3 := (.node 1 4 (.node 2 4 (.node 0 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k12_n05_073 : ∀ i, ∑ j, z_k12_n05_073 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n05_073 : normalized (scaleRows 100000 z_k12_n05_073) :=
  normalized_of_rows (by decide) rows_k12_n05_073

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_073 : a_k12_n05_073 = fun i => ExtD.bitHeight 12 18290559 3 5 100000 (z_k12_n05_073 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_073 : wideNumer (10^18) plan_k12_n05_073 100000 z_k12_n05_073 a_k12_n05_073 = some 9709130385839008964875089361095936000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_073 : Chopped (scaleRows 100000 z_k12_n05_073) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 100000 (z_k12_n05_073 i))) ((9709130385839008964875089361095936000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k12_n05_073]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_073

theorem price_k12_n05_073 (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_073)).det = (9822107349600000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k12_n05_073) * (normVol 4 * ((9709130385839008964875089361095936000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (1026554502:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_073 hdet (by decide +kernel)

theorem sheet_k12_n05_073 (hf : FiniteKK 12 4) {D_k12_n05_073 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_073)
    (hasc : D_k12_n05_073 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_073, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_073)).det = (9822107349600000:ℤ) / (100000^5:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n05_073) ∩ D_k12_n05_073) ≤ (1026554502:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_073 100000 z_k12_n05_073 (fun i => ExtD.bitHeight 12 18290559 3 5 100000 (z_k12_n05_073 i)) = some 9709130385839008964875089361095936000000000000000000000000 := by
    rw [←height_k12_n05_073]
    exact evaluate_k12_n05_073
  have htracks : tracks 12 D_k12_n05_073 (scaleRows 100000 z_k12_n05_073) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 3 5 100000 (z_k12_n05_073 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k12_n05_073) (D := D_k12_n05_073)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_073 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 9709130385839008964875089361095936000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 3 5 100000 (z_k12_n05_073 i)) (Z := z_k12_n05_073) (D := D_k12_n05_073) (t := plan_k12_n05_073)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_073 htracks
  exact hp.trans (price_k12_n05_073 hdet)

#print axioms rows_k12_n05_073

#print axioms normalized_k12_n05_073

#print axioms height_k12_n05_073

#print axioms evaluate_k12_n05_073

#print axioms chopped_k12_n05_073

#print axioms price_k12_n05_073

#print axioms sheet_k12_n05_073

def z_k12_n05_074 : intRows 5 := ![![18981,18981,18981,18981,24076],![15861,20541,20541,20541,22516],![18201,18201,20541,20541,22516],![18981,18981,18981,20541,22516],![19553,19553,19553,20541,20800]]

def a_k12_n05_074 : digs 5 := ![-4333500000000000,-4333500000000000,-4333500000000000,-4333500000000000,-4333500000000000]

def plan_k12_n05_074 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_074 : ∀ i, ∑ j, z_k12_n05_074 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n05_074 : normalized (scaleRows 100000 z_k12_n05_074) :=
  normalized_of_rows (by decide) rows_k12_n05_074

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_074 : a_k12_n05_074 = fun i => ExtD.bitHeight 12 18290559 4 5 100000 (z_k12_n05_074 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_074 : wideNumer (10^18) plan_k12_n05_074 100000 z_k12_n05_074 a_k12_n05_074 = some 12147413057934723031521260336369760000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_074 : Chopped (scaleRows 100000 z_k12_n05_074) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 4 5 100000 (z_k12_n05_074 i))) ((12147413057934723031521260336369760000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k12_n05_074]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_074

theorem price_k12_n05_074 (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_074)).det = (-977197478400000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k12_n05_074) * (normVol 4 * ((12147413057934723031521260336369760000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (127780075039:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_074 hdet (by decide +kernel)

theorem sheet_k12_n05_074 (hf : FiniteKK 12 4) {D_k12_n05_074 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_074)
    (hasc : D_k12_n05_074 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_074, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 4 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_074)).det = (-977197478400000000:ℤ) / (100000^5:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n05_074) ∩ D_k12_n05_074) ≤ (127780075039:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_074 100000 z_k12_n05_074 (fun i => ExtD.bitHeight 12 18290559 4 5 100000 (z_k12_n05_074 i)) = some 12147413057934723031521260336369760000000000000000000000000 := by
    rw [←height_k12_n05_074]
    exact evaluate_k12_n05_074
  have htracks : tracks 12 D_k12_n05_074 (scaleRows 100000 z_k12_n05_074) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 4 5 100000 (z_k12_n05_074 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k12_n05_074) (D := D_k12_n05_074)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_074 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 12147413057934723031521260336369760000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 4 5 100000 (z_k12_n05_074 i)) (Z := z_k12_n05_074) (D := D_k12_n05_074) (t := plan_k12_n05_074)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_074 htracks
  exact hp.trans (price_k12_n05_074 hdet)

#print axioms rows_k12_n05_074

#print axioms normalized_k12_n05_074

#print axioms height_k12_n05_074

#print axioms evaluate_k12_n05_074

#print axioms chopped_k12_n05_074

#print axioms price_k12_n05_074

#print axioms sheet_k12_n05_074

def z_k12_n05_075 : intRows 5 := ![![18981,18981,18981,18981,24076],![15861,20541,20541,20541,22516],![18201,18201,20541,20541,22516],![19059,19059,20541,20541,20800],![19553,19553,19553,20541,20800]]

def a_k12_n05_075 : digs 5 := ![-4333500000000000,-4333500000000000,-4333500000000000,-4333500000000000,-4333500000000000]

def plan_k12_n05_075 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k12_n05_075 : ∀ i, ∑ j, z_k12_n05_075 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n05_075 : normalized (scaleRows 100000 z_k12_n05_075) :=
  normalized_of_rows (by decide) rows_k12_n05_075

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_075 : a_k12_n05_075 = fun i => ExtD.bitHeight 12 18290559 4 5 100000 (z_k12_n05_075 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_075 : wideNumer (10^18) plan_k12_n05_075 100000 z_k12_n05_075 a_k12_n05_075 = some 11643542740524733789023448366576896000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_075 : Chopped (scaleRows 100000 z_k12_n05_075) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 4 5 100000 (z_k12_n05_075 i))) ((11643542740524733789023448366576896000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k12_n05_075]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_075

theorem price_k12_n05_075 (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_075)).det = (618891736320000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k12_n05_075) * (normVol 4 * ((11643542740524733789023448366576896000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (77570542255:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_075 hdet (by decide +kernel)

theorem sheet_k12_n05_075 (hf : FiniteKK 12 4) {D_k12_n05_075 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_075)
    (hasc : D_k12_n05_075 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_075, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 4 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_075)).det = (618891736320000000:ℤ) / (100000^5:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n05_075) ∩ D_k12_n05_075) ≤ (77570542255:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_075 100000 z_k12_n05_075 (fun i => ExtD.bitHeight 12 18290559 4 5 100000 (z_k12_n05_075 i)) = some 11643542740524733789023448366576896000000000000000000000000 := by
    rw [←height_k12_n05_075]
    exact evaluate_k12_n05_075
  have htracks : tracks 12 D_k12_n05_075 (scaleRows 100000 z_k12_n05_075) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 4 5 100000 (z_k12_n05_075 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k12_n05_075) (D := D_k12_n05_075)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_075 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 11643542740524733789023448366576896000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 4 5 100000 (z_k12_n05_075 i)) (Z := z_k12_n05_075) (D := D_k12_n05_075) (t := plan_k12_n05_075)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_075 htracks
  exact hp.trans (price_k12_n05_075 hdet)

#print axioms rows_k12_n05_075

#print axioms normalized_k12_n05_075

#print axioms height_k12_n05_075

#print axioms evaluate_k12_n05_075

#print axioms chopped_k12_n05_075

#print axioms price_k12_n05_075

#print axioms sheet_k12_n05_075

def z_k12_n05_076 : intRows 5 := ![![18981,18981,18981,18981,24076],![15861,20541,20541,20541,22516],![17577,20541,20541,20541,20800],![19059,19059,20541,20541,20800],![19553,19553,19553,20541,20800]]

def a_k12_n05_076 : digs 5 := ![-4333500000000000,-4333500000000000,-4333500000000000,-4333500000000000,-4333500000000000]

def plan_k12_n05_076 : MidPlan 5 3 := (.node 0 2 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k12_n05_076 : ∀ i, ∑ j, z_k12_n05_076 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n05_076 : normalized (scaleRows 100000 z_k12_n05_076) :=
  normalized_of_rows (by decide) rows_k12_n05_076

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_076 : a_k12_n05_076 = fun i => ExtD.bitHeight 12 18290559 4 5 100000 (z_k12_n05_076 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_076 : wideNumer (10^18) plan_k12_n05_076 100000 z_k12_n05_076 a_k12_n05_076 = some 11147672262264301449279309053145024000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_076 : Chopped (scaleRows 100000 z_k12_n05_076) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 4 5 100000 (z_k12_n05_076 i))) ((11147672262264301449279309053145024000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k12_n05_076]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_076

theorem price_k12_n05_076 (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_076)).det = (-391964766336000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k12_n05_076) * (normVol 4 * ((11147672262264301449279309053145024000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (47035766316:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_076 hdet (by decide +kernel)

theorem sheet_k12_n05_076 (hf : FiniteKK 12 4) {D_k12_n05_076 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_076)
    (hasc : D_k12_n05_076 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_076, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 4 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_076)).det = (-391964766336000000:ℤ) / (100000^5:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n05_076) ∩ D_k12_n05_076) ≤ (47035766316:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_076 100000 z_k12_n05_076 (fun i => ExtD.bitHeight 12 18290559 4 5 100000 (z_k12_n05_076 i)) = some 11147672262264301449279309053145024000000000000000000000000 := by
    rw [←height_k12_n05_076]
    exact evaluate_k12_n05_076
  have htracks : tracks 12 D_k12_n05_076 (scaleRows 100000 z_k12_n05_076) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 4 5 100000 (z_k12_n05_076 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k12_n05_076) (D := D_k12_n05_076)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_076 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 11147672262264301449279309053145024000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 4 5 100000 (z_k12_n05_076 i)) (Z := z_k12_n05_076) (D := D_k12_n05_076) (t := plan_k12_n05_076)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_076 htracks
  exact hp.trans (price_k12_n05_076 hdet)

#print axioms rows_k12_n05_076

#print axioms normalized_k12_n05_076

#print axioms height_k12_n05_076

#print axioms evaluate_k12_n05_076

#print axioms chopped_k12_n05_076

#print axioms price_k12_n05_076

#print axioms sheet_k12_n05_076

def z_k12_n05_077 : intRows 5 := ![![18981,18981,18981,18981,24076],![17577,20541,20541,20541,20800],![19059,19059,20541,20541,20800],![19553,19553,19553,20541,20800],![19800,19800,19800,19800,20800]]

def a_k12_n05_077 : digs 5 := ![-4333500000000000,-4333500000000000,-4333500000000000,-4333500000000000,-4333500000000000]

def plan_k12_n05_077 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k12_n05_077 : ∀ i, ∑ j, z_k12_n05_077 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n05_077 : normalized (scaleRows 100000 z_k12_n05_077) :=
  normalized_of_rows (by decide) rows_k12_n05_077

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_077 : a_k12_n05_077 = fun i => ExtD.bitHeight 12 18290559 4 5 100000 (z_k12_n05_077 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_077 : wideNumer (10^18) plan_k12_n05_077 100000 z_k12_n05_077 a_k12_n05_077 = some 10603359397151949859673028965002944000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_077 : Chopped (scaleRows 100000 z_k12_n05_077) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 4 5 100000 (z_k12_n05_077 i))) ((10603359397151949859673028965002944000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k12_n05_077]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_077

theorem price_k12_n05_077 (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_077)).det = (-355440776745600000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k12_n05_077) * (normVol 4 * ((10603359397151949859673028965002944000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (40570254590:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_077 hdet (by decide +kernel)

theorem sheet_k12_n05_077 (hf : FiniteKK 12 4) {D_k12_n05_077 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_077)
    (hasc : D_k12_n05_077 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_077, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 4 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_077)).det = (-355440776745600000:ℤ) / (100000^5:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n05_077) ∩ D_k12_n05_077) ≤ (40570254590:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_077 100000 z_k12_n05_077 (fun i => ExtD.bitHeight 12 18290559 4 5 100000 (z_k12_n05_077 i)) = some 10603359397151949859673028965002944000000000000000000000000 := by
    rw [←height_k12_n05_077]
    exact evaluate_k12_n05_077
  have htracks : tracks 12 D_k12_n05_077 (scaleRows 100000 z_k12_n05_077) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 4 5 100000 (z_k12_n05_077 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k12_n05_077) (D := D_k12_n05_077)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_077 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 10603359397151949859673028965002944000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 4 5 100000 (z_k12_n05_077 i)) (Z := z_k12_n05_077) (D := D_k12_n05_077) (t := plan_k12_n05_077)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_077 htracks
  exact hp.trans (price_k12_n05_077 hdet)

#print axioms rows_k12_n05_077

#print axioms normalized_k12_n05_077

#print axioms height_k12_n05_077

#print axioms evaluate_k12_n05_077

#print axioms chopped_k12_n05_077

#print axioms price_k12_n05_077

#print axioms sheet_k12_n05_077

def z_k12_n05_078 : intRows 5 := ![![214032,246492,246492,246492,246492],![230262,230262,246492,246492,246492],![235672,235672,235672,246492,246492],![238377,238377,238377,238377,246492],![237600,237600,237600,237600,249600]]

def a_k12_n05_078 : digs 5 := ![-52002000000000000,-52002000000000000,-52002000000000000,-52002000000000000,-52002000000000000]

def plan_k12_n05_078 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_078 : ∀ i, ∑ j, z_k12_n05_078 i j = 1200000 := by
  decide +kernel

theorem normalized_k12_n05_078 : normalized (scaleRows 1200000 z_k12_n05_078) :=
  normalized_of_rows (by decide) rows_k12_n05_078

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_078 : a_k12_n05_078 = fun i => ExtD.bitHeight 12 18290559 4 5 1200000 (z_k12_n05_078 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_078 : wideNumer (10^18) plan_k12_n05_078 1200000 z_k12_n05_078 a_k12_n05_078 = some 1392399971329304974814891960763119616000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_078 : Chopped (scaleRows 1200000 z_k12_n05_078) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 12 18290559 4 5 1200000 (z_k12_n05_078 i))) ((1392399971329304974814891960763119616000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000) := by
  rw [←height_k12_n05_078]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_078

theorem price_k12_n05_078 (hdet : (fullMatrix (scaleRows 1200000 z_k12_n05_078)).det = (-5314917907454400000000:ℤ) / (1200000^5:ℤ)) :
    jac (scaleRows 1200000 z_k12_n05_078) * (normVol 4 * ((1392399971329304974814891960763119616000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000)) ≤
      (2223252791:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_078 hdet (by decide +kernel)

theorem sheet_k12_n05_078 (hf : FiniteKK 12 4) {D_k12_n05_078 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_078)
    (hasc : D_k12_n05_078 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_078, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 4 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 1200000 z_k12_n05_078)).det = (-5314917907454400000000:ℤ) / (1200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 1200000 z_k12_n05_078) ∩ D_k12_n05_078) ≤ (2223252791:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_078 1200000 z_k12_n05_078 (fun i => ExtD.bitHeight 12 18290559 4 5 1200000 (z_k12_n05_078 i)) = some 1392399971329304974814891960763119616000000000000000000000000 := by
    rw [←height_k12_n05_078]
    exact evaluate_k12_n05_078
  have htracks : tracks 12 D_k12_n05_078 (scaleRows 1200000 z_k12_n05_078) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 12 18290559 4 5 1200000 (z_k12_n05_078 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 1200000) (Z := z_k12_n05_078) (D := D_k12_n05_078)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_078 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 1200000) (e := 7200000000000000)
    (c := 1392399971329304974814891960763119616000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 4 5 1200000 (z_k12_n05_078 i)) (Z := z_k12_n05_078) (D := D_k12_n05_078) (t := plan_k12_n05_078)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_078 htracks
  exact hp.trans (price_k12_n05_078 hdet)

#print axioms rows_k12_n05_078

#print axioms normalized_k12_n05_078

#print axioms height_k12_n05_078

#print axioms evaluate_k12_n05_078

#print axioms chopped_k12_n05_078

#print axioms price_k12_n05_078

#print axioms sheet_k12_n05_078

def z_k12_n05_079 : intRows 5 := ![![107016,123246,123246,123246,123246],![115131,115131,123246,123246,123246],![117836,117836,117836,123246,123246],![117318,117318,117318,123246,124800],![118800,118800,118800,118800,124800]]

def a_k12_n05_079 : digs 5 := ![-26001000000000000,-26001000000000000,-26001000000000000,-26001000000000000,-26001000000000000]

def plan_k12_n05_079 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 0 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_079 : ∀ i, ∑ j, z_k12_n05_079 i j = 600000 := by
  decide +kernel

theorem normalized_k12_n05_079 : normalized (scaleRows 600000 z_k12_n05_079) :=
  normalized_of_rows (by decide) rows_k12_n05_079

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_079 : a_k12_n05_079 = fun i => ExtD.bitHeight 12 18290559 4 5 600000 (z_k12_n05_079 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_079 : wideNumer (10^18) plan_k12_n05_079 600000 z_k12_n05_079 a_k12_n05_079 = some 348210771684895189962954712640801664000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_079 : Chopped (scaleRows 600000 z_k12_n05_079) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 12 18290559 4 5 600000 (z_k12_n05_079 i))) ((348210771684895189962954712640801664000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k12_n05_079]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_079

theorem price_k12_n05_079 (hdet : (fullMatrix (scaleRows 600000 z_k12_n05_079)).det = (181994185278360000000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k12_n05_079) * (normVol 4 * ((348210771684895189962954712640801664000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (2436901433:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_079 hdet (by decide +kernel)

theorem sheet_k12_n05_079 (hf : FiniteKK 12 4) {D_k12_n05_079 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_079)
    (hasc : D_k12_n05_079 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_079, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 4 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k12_n05_079)).det = (181994185278360000000:ℤ) / (600000^5:ℤ)) :
    sheet 12 (shell (scaleRows 600000 z_k12_n05_079) ∩ D_k12_n05_079) ≤ (2436901433:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_079 600000 z_k12_n05_079 (fun i => ExtD.bitHeight 12 18290559 4 5 600000 (z_k12_n05_079 i)) = some 348210771684895189962954712640801664000000000000000000000000 := by
    rw [←height_k12_n05_079]
    exact evaluate_k12_n05_079
  have htracks : tracks 12 D_k12_n05_079 (scaleRows 600000 z_k12_n05_079) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 12 18290559 4 5 600000 (z_k12_n05_079 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k12_n05_079) (D := D_k12_n05_079)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_079 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 348210771684895189962954712640801664000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 4 5 600000 (z_k12_n05_079 i)) (Z := z_k12_n05_079) (D := D_k12_n05_079) (t := plan_k12_n05_079)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_079 htracks
  exact hp.trans (price_k12_n05_079 hdet)

#print axioms rows_k12_n05_079

#print axioms normalized_k12_n05_079

#print axioms height_k12_n05_079

#print axioms evaluate_k12_n05_079

#print axioms chopped_k12_n05_079

#print axioms price_k12_n05_079

#print axioms sheet_k12_n05_079

def z_k12_n05_080 : intRows 5 := ![![35672,41082,41082,41082,41082],![38377,38377,41082,41082,41082],![38118,38118,41082,41082,41600],![39106,39106,39106,41082,41600],![39600,39600,39600,39600,41600]]

def a_k12_n05_080 : digs 5 := ![-8667000000000000,-8667000000000000,-8667000000000000,-8667000000000000,-8667000000000000]

def plan_k12_n05_080 : MidPlan 5 3 := (.node 0 4 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 3 (.node 2 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k12_n05_080 : ∀ i, ∑ j, z_k12_n05_080 i j = 200000 := by
  decide +kernel

theorem normalized_k12_n05_080 : normalized (scaleRows 200000 z_k12_n05_080) :=
  normalized_of_rows (by decide) rows_k12_n05_080

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_080 : a_k12_n05_080 = fun i => ExtD.bitHeight 12 18290559 4 5 200000 (z_k12_n05_080 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_080 : wideNumer (10^18) plan_k12_n05_080 200000 z_k12_n05_080 a_k12_n05_080 = some 38709965282290103318987410530605568000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_080 : Chopped (scaleRows 200000 z_k12_n05_080) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 4 5 200000 (z_k12_n05_080 i))) ((38709965282290103318987410530605568000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k12_n05_080]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_080

theorem price_k12_n05_080 (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_080)).det = (-820657926816000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k12_n05_080) * (normVol 4 * ((38709965282290103318987410530605568000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (2671603371:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_080 hdet (by decide +kernel)

theorem sheet_k12_n05_080 (hf : FiniteKK 12 4) {D_k12_n05_080 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_080)
    (hasc : D_k12_n05_080 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_080, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 4 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k12_n05_080)).det = (-820657926816000000:ℤ) / (200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 200000 z_k12_n05_080) ∩ D_k12_n05_080) ≤ (2671603371:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_080 200000 z_k12_n05_080 (fun i => ExtD.bitHeight 12 18290559 4 5 200000 (z_k12_n05_080 i)) = some 38709965282290103318987410530605568000000000000000000000000 := by
    rw [←height_k12_n05_080]
    exact evaluate_k12_n05_080
  have htracks : tracks 12 D_k12_n05_080 (scaleRows 200000 z_k12_n05_080) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 12 18290559 4 5 200000 (z_k12_n05_080 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k12_n05_080) (D := D_k12_n05_080)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_080 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 38709965282290103318987410530605568000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 4 5 200000 (z_k12_n05_080 i)) (Z := z_k12_n05_080) (D := D_k12_n05_080) (t := plan_k12_n05_080)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_080 htracks
  exact hp.trans (price_k12_n05_080 hdet)

#print axioms rows_k12_n05_080

#print axioms normalized_k12_n05_080

#print axioms height_k12_n05_080

#print axioms evaluate_k12_n05_080

#print axioms chopped_k12_n05_080

#print axioms price_k12_n05_080

#print axioms sheet_k12_n05_080

def z_k12_n05_081 : intRows 5 := ![![17836,20541,20541,20541,20541],![17577,20541,20541,20541,20800],![19059,19059,20541,20541,20800],![19553,19553,19553,20541,20800],![19800,19800,19800,19800,20800]]

def a_k12_n05_081 : digs 5 := ![-4333500000000000,-4333500000000000,-4333500000000000,-4333500000000000,-4333500000000000]

def plan_k12_n05_081 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)))

theorem rows_k12_n05_081 : ∀ i, ∑ j, z_k12_n05_081 i j = 100000 := by
  decide +kernel

theorem normalized_k12_n05_081 : normalized (scaleRows 100000 z_k12_n05_081) :=
  normalized_of_rows (by decide) rows_k12_n05_081

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_081 : a_k12_n05_081 = fun i => ExtD.bitHeight 12 18290559 4 5 100000 (z_k12_n05_081 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_081 : wideNumer (10^18) plan_k12_n05_081 100000 z_k12_n05_081 a_k12_n05_081 = some 9687670340093551041924156936711552000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_081 : Chopped (scaleRows 100000 z_k12_n05_081) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 4 5 100000 (z_k12_n05_081 i))) ((9687670340093551041924156936711552000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k12_n05_081]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_081

theorem price_k12_n05_081 (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_081)).det = (28101087050400000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k12_n05_081) * (normVol 4 * ((9687670340093551041924156936711552000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (2930484806:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_081 hdet (by decide +kernel)

theorem sheet_k12_n05_081 (hf : FiniteKK 12 4) {D_k12_n05_081 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_081)
    (hasc : D_k12_n05_081 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_081, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 4 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k12_n05_081)).det = (28101087050400000:ℤ) / (100000^5:ℤ)) :
    sheet 12 (shell (scaleRows 100000 z_k12_n05_081) ∩ D_k12_n05_081) ≤ (2930484806:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_081 100000 z_k12_n05_081 (fun i => ExtD.bitHeight 12 18290559 4 5 100000 (z_k12_n05_081 i)) = some 9687670340093551041924156936711552000000000000000000000000 := by
    rw [←height_k12_n05_081]
    exact evaluate_k12_n05_081
  have htracks : tracks 12 D_k12_n05_081 (scaleRows 100000 z_k12_n05_081) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 12 18290559 4 5 100000 (z_k12_n05_081 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k12_n05_081) (D := D_k12_n05_081)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_081 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 9687670340093551041924156936711552000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 4 5 100000 (z_k12_n05_081 i)) (Z := z_k12_n05_081) (D := D_k12_n05_081) (t := plan_k12_n05_081)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_081 htracks
  exact hp.trans (price_k12_n05_081 hdet)

#print axioms rows_k12_n05_081

#print axioms normalized_k12_n05_081

#print axioms height_k12_n05_081

#print axioms evaluate_k12_n05_081

#print axioms chopped_k12_n05_081

#print axioms price_k12_n05_081

#print axioms sheet_k12_n05_081

def z_k12_n05_082 : intRows 5 := ![![240000,240000,240000,240000,240000],![214032,246492,246492,246492,246492],![230262,230262,246492,246492,246492],![235672,235672,235672,246492,246492],![238377,238377,238377,238377,246492]]

def a_k12_n05_082 : digs 5 := ![-52002000000000000,-52002000000000000,-52002000000000000,-52002000000000000,-52002000000000000]

def plan_k12_n05_082 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k12_n05_082 : ∀ i, ∑ j, z_k12_n05_082 i j = 1200000 := by
  decide +kernel

theorem normalized_k12_n05_082 : normalized (scaleRows 1200000 z_k12_n05_082) :=
  normalized_of_rows (by decide) rows_k12_n05_082

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n05_082 : a_k12_n05_082 = fun i => ExtD.bitHeight 12 18290559 5 5 1200000 (z_k12_n05_082 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n05_082 : wideNumer (10^18) plan_k12_n05_082 1200000 z_k12_n05_082 a_k12_n05_082 = some 1392083074669008600943878019118137344000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n05_082 : Chopped (scaleRows 1200000 z_k12_n05_082) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 12 18290559 5 5 1200000 (z_k12_n05_082 i))) ((1392083074669008600943878019118137344000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000) := by
  rw [←height_k12_n05_082]
  exact run_wide (by decide) (by decide) evaluate_k12_n05_082

theorem price_k12_n05_082 (hdet : (fullMatrix (scaleRows 1200000 z_k12_n05_082)).det = (11101816941825600000000:ℤ) / (1200000^5:ℤ)) :
    jac (scaleRows 1200000 z_k12_n05_082) * (normVol 4 * ((1392083074669008600943878019118137344000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000)) ≤
      (4642880382:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n05_082 hdet (by decide +kernel)

theorem sheet_k12_n05_082 (hf : FiniteKK 12 4) {D_k12_n05_082 : Set (cube 4)} (hmeas : MeasurableSet D_k12_n05_082)
    (hasc : D_k12_n05_082 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k12_n05_082, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 5 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 1200000 z_k12_n05_082)).det = (11101816941825600000000:ℤ) / (1200000^5:ℤ)) :
    sheet 12 (shell (scaleRows 1200000 z_k12_n05_082) ∩ D_k12_n05_082) ≤ (4642880382:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n05_082 1200000 z_k12_n05_082 (fun i => ExtD.bitHeight 12 18290559 5 5 1200000 (z_k12_n05_082 i)) = some 1392083074669008600943878019118137344000000000000000000000000 := by
    rw [←height_k12_n05_082]
    exact evaluate_k12_n05_082
  have htracks : tracks 12 D_k12_n05_082 (scaleRows 1200000 z_k12_n05_082) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 12 18290559 5 5 1200000 (z_k12_n05_082 i))) := by
    exact ExtD.family5_tracks (k := 12) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 1200000) (Z := z_k12_n05_082) (D := D_k12_n05_082)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k12_n05_082 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 1200000) (e := 7200000000000000)
    (c := 1392083074669008600943878019118137344000000000000000000000000) (A := fun i => ExtD.bitHeight 12 18290559 5 5 1200000 (z_k12_n05_082 i)) (Z := z_k12_n05_082) (D := D_k12_n05_082) (t := plan_k12_n05_082)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n05_082 htracks
  exact hp.trans (price_k12_n05_082 hdet)

#print axioms rows_k12_n05_082

#print axioms normalized_k12_n05_082

#print axioms height_k12_n05_082

#print axioms evaluate_k12_n05_082

#print axioms chopped_k12_n05_082

#print axioms price_k12_n05_082

#print axioms sheet_k12_n05_082

set_option maxRecDepth 16384 in
theorem units_k12_n05 : (60528+78940925192+2403834201+834608322+815874450+814922632+782242511+283688879+283348798+272043040+283286902+271887175+260968022+101405098+97327570+93430396+105646360+15202161+10441605875+8865731345+8821799551+5964584322+3096592794+3084375045+2084165716+2902939595+2902503417+2794819210+3083711925+2930853620+2083847218+2004453263+2816075790+1858408967+1104538893+1049474316+746214065+717733446+1008602209+665397906+1046377737+1007073031+1141331173+812944688+753579688+693992544+90747847+117031710+108452430+99866558+47191883945+47413005760+31341136376+47199071492+31215152209+20670118436+16985905839+11217416362+7427718930+17005327253+11272098302+17092466370+19393190520+12773151986+11759438286+8418372090+7744899742+7131380510+852097161+1016004808+934617665+1212259158+1115205385+1026554502+127780075039+77570542255+47035766316+40570254590+2223252791+2436901433+2671603371+2930484806+4642880382) = rate 12 3 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k12_n05
    (hdet_k12_n05_000 : (fullMatrix (scaleRows 1200000 z_k12_n05_000)).det = (1323867716720985600000:ℤ) / (1200000^5:ℤ))
    (hdet_k12_n05_001 : (fullMatrix (scaleRows 1200000 z_k12_n05_001)).det = (-661933858360492800000:ℤ) / (1200000^5:ℤ))
    (hdet_k12_n05_002 : (fullMatrix (scaleRows 200000 z_k12_n05_002)).det = (-1802595150720400000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_003 : (fullMatrix (scaleRows 200000 z_k12_n05_003)).det = (640867733749600000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_004 : (fullMatrix (scaleRows 200000 z_k12_n05_004)).det = (-640867733749600000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_005 : (fullMatrix (scaleRows 200000 z_k12_n05_005)).det = (640867733749600000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_006 : (fullMatrix (scaleRows 200000 z_k12_n05_006)).det = (-640867733749600000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_007 : (fullMatrix (scaleRows 200000 z_k12_n05_007)).det = (227844534030400000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_008 : (fullMatrix (scaleRows 200000 z_k12_n05_008)).det = (-227844534030400000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_009 : (fullMatrix (scaleRows 200000 z_k12_n05_009)).det = (227844534030400000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_010 : (fullMatrix (scaleRows 200000 z_k12_n05_010)).det = (-227844534030400000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_011 : (fullMatrix (scaleRows 200000 z_k12_n05_011)).det = (227844534030400000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_012 : (fullMatrix (scaleRows 200000 z_k12_n05_012)).det = (-227844534030400000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_013 : (fullMatrix (scaleRows 100000 z_k12_n05_013)).det = (2531388740300000:ℤ) / (100000^5:ℤ))
    (hdet_k12_n05_014 : (fullMatrix (scaleRows 100000 z_k12_n05_014)).det = (-2531388740300000:ℤ) / (100000^5:ℤ))
    (hdet_k12_n05_015 : (fullMatrix (scaleRows 100000 z_k12_n05_015)).det = (2531388740300000:ℤ) / (100000^5:ℤ))
    (hdet_k12_n05_016 : (fullMatrix (scaleRows 100000 z_k12_n05_016)).det = (-2981374796400000:ℤ) / (100000^5:ℤ))
    (hdet_k12_n05_017 : (fullMatrix (scaleRows 100000 z_k12_n05_017)).det = (449986056100000:ℤ) / (100000^5:ℤ))
    (hdet_k12_n05_018 : (fullMatrix (scaleRows 400000 z_k12_n05_018)).det = (-224377938596192000000:ℤ) / (400000^5:ℤ))
    (hdet_k12_n05_019 : (fullMatrix (scaleRows 400000 z_k12_n05_019)).det = (-195536416184665600000:ℤ) / (400000^5:ℤ))
    (hdet_k12_n05_020 : (fullMatrix (scaleRows 400000 z_k12_n05_020)).det = (195536416184665600000:ℤ) / (400000^5:ℤ))
    (hdet_k12_n05_021 : (fullMatrix (scaleRows 400000 z_k12_n05_021)).det = (-137853371361612800000:ℤ) / (400000^5:ℤ))
    (hdet_k12_n05_022 : (fullMatrix (scaleRows 200000 z_k12_n05_022)).det = (2172440450919200000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_023 : (fullMatrix (scaleRows 200000 z_k12_n05_023)).det = (-2172440450919200000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_024 : (fullMatrix (scaleRows 200000 z_k12_n05_024)).det = (1531572717169600000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_025 : (fullMatrix (scaleRows 200000 z_k12_n05_025)).det = (-2058518183904000000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_026 : (fullMatrix (scaleRows 200000 z_k12_n05_026)).det = (-2058518183904000000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_027 : (fullMatrix (scaleRows 200000 z_k12_n05_027)).det = (2058518183904000000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_028 : (fullMatrix (scaleRows 200000 z_k12_n05_028)).det = (-2172440450919200000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_029 : (fullMatrix (scaleRows 200000 z_k12_n05_029)).det = (2058518183904000000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_030 : (fullMatrix (scaleRows 200000 z_k12_n05_030)).det = (1531572717169600000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_031 : (fullMatrix (scaleRows 200000 z_k12_n05_031)).det = (-1531572717169600000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_032 : (fullMatrix (scaleRows 200000 z_k12_n05_032)).det = (-2058518183904000000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_033 : (fullMatrix (scaleRows 200000 z_k12_n05_033)).det = (1417650450154400000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_034 : (fullMatrix (scaleRows 200000 z_k12_n05_034)).det = (772357003140800000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_035 : (fullMatrix (scaleRows 100000 z_k12_n05_035)).det = (-22870461978000000:ℤ) / (100000^5:ℤ))
    (hdet_k12_n05_036 : (fullMatrix (scaleRows 200000 z_k12_n05_036)).det = (-544512469110400000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_037 : (fullMatrix (scaleRows 200000 z_k12_n05_037)).det = (544512469110400000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_038 : (fullMatrix (scaleRows 100000 z_k12_n05_038)).det = (22870461978000000:ℤ) / (100000^5:ℤ))
    (hdet_k12_n05_039 : (fullMatrix (scaleRows 200000 z_k12_n05_039)).det = (-504010249265600000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_040 : (fullMatrix (scaleRows 200000 z_k12_n05_040)).det = (731854783296000000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_041 : (fullMatrix (scaleRows 200000 z_k12_n05_041)).det = (-731854783296000000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_042 : (fullMatrix (scaleRows 200000 z_k12_n05_042)).det = (861951138048000000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_043 : (fullMatrix (scaleRows 200000 z_k12_n05_043)).det = (-641306380915200000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_044 : (fullMatrix (scaleRows 200000 z_k12_n05_044)).det = (593604384172800000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_045 : (fullMatrix (scaleRows 100000 z_k12_n05_045)).det = (-17059449607200000:ℤ) / (100000^5:ℤ))
    (hdet_k12_n05_046 : (fullMatrix (scaleRows 200000 z_k12_n05_046)).det = (-75194581112000000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_047 : (fullMatrix (scaleRows 200000 z_k12_n05_047)).det = (96793911804800000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_048 : (fullMatrix (scaleRows 200000 z_k12_n05_048)).det = (-89594134907200000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_049 : (fullMatrix (scaleRows 100000 z_k12_n05_049)).det = (2574823687800000:ℤ) / (100000^5:ℤ))
    (hdet_k12_n05_050 : (fullMatrix (scaleRows 200000 z_k12_n05_050)).det = (-12398796783360000000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_051 : (fullMatrix (scaleRows 200000 z_k12_n05_051)).det = (-12398796783360000000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_052 : (fullMatrix (scaleRows 200000 z_k12_n05_052)).det = (8538744024096000000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_053 : (fullMatrix (scaleRows 200000 z_k12_n05_053)).det = (-12398796783360000000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_054 : (fullMatrix (scaleRows 200000 z_k12_n05_054)).det = (8538744024096000000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_055 : (fullMatrix (scaleRows 600000 z_k12_n05_055)).det = (-1428942391770880800000:ℤ) / (600000^5:ℤ))
    (hdet_k12_n05_056 : (fullMatrix (scaleRows 100000 z_k12_n05_056)).det = (137752589520000000:ℤ) / (100000^5:ℤ))
    (hdet_k12_n05_057 : (fullMatrix (scaleRows 200000 z_k12_n05_057)).det = (-3035737408704000000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_058 : (fullMatrix (scaleRows 600000 z_k12_n05_058)).det = (508024817390059200000:ℤ) / (600000^5:ℤ))
    (hdet_k12_n05_059 : (fullMatrix (scaleRows 200000 z_k12_n05_059)).det = (4408082864640000000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_060 : (fullMatrix (scaleRows 600000 z_k12_n05_060)).det = (-737684190315072000000:ℤ) / (600000^5:ℤ))
    (hdet_k12_n05_061 : (fullMatrix (scaleRows 300000 z_k12_n05_061)).det = (33473879253360000000:ℤ) / (300000^5:ℤ))
    (hdet_k12_n05_062 : (fullMatrix (scaleRows 300000 z_k12_n05_062)).det = (-39424280575680000000:ℤ) / (300000^5:ℤ))
    (hdet_k12_n05_063 : (fullMatrix (scaleRows 600000 z_k12_n05_063)).det = (868816795182336000000:ℤ) / (600000^5:ℤ))
    (hdet_k12_n05_064 : (fullMatrix (scaleRows 200000 z_k12_n05_064)).det = (-3288060711936000000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_065 : (fullMatrix (scaleRows 600000 z_k12_n05_065)).det = (-598332592066809600000:ℤ) / (600000^5:ℤ))
    (hdet_k12_n05_066 : (fullMatrix (scaleRows 200000 z_k12_n05_066)).det = (2264405913369600000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_067 : (fullMatrix (scaleRows 100000 z_k12_n05_067)).det = (-65076201590400000:ℤ) / (100000^5:ℤ))
    (hdet_k12_n05_068 : (fullMatrix (scaleRows 600000 z_k12_n05_068)).det = (63612002681640000000:ℤ) / (600000^5:ℤ))
    (hdet_k12_n05_069 : (fullMatrix (scaleRows 600000 z_k12_n05_069)).det = (-75793524821784000000:ℤ) / (600000^5:ℤ))
    (hdet_k12_n05_070 : (fullMatrix (scaleRows 200000 z_k12_n05_070)).det = (286842649184000000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_071 : (fullMatrix (scaleRows 600000 z_k12_n05_071)).det = (90307774676750400000:ℤ) / (600000^5:ℤ))
    (hdet_k12_n05_072 : (fullMatrix (scaleRows 200000 z_k12_n05_072)).det = (-341772221190400000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_073 : (fullMatrix (scaleRows 100000 z_k12_n05_073)).det = (9822107349600000:ℤ) / (100000^5:ℤ))
    (hdet_k12_n05_074 : (fullMatrix (scaleRows 100000 z_k12_n05_074)).det = (-977197478400000000:ℤ) / (100000^5:ℤ))
    (hdet_k12_n05_075 : (fullMatrix (scaleRows 100000 z_k12_n05_075)).det = (618891736320000000:ℤ) / (100000^5:ℤ))
    (hdet_k12_n05_076 : (fullMatrix (scaleRows 100000 z_k12_n05_076)).det = (-391964766336000000:ℤ) / (100000^5:ℤ))
    (hdet_k12_n05_077 : (fullMatrix (scaleRows 100000 z_k12_n05_077)).det = (-355440776745600000:ℤ) / (100000^5:ℤ))
    (hdet_k12_n05_078 : (fullMatrix (scaleRows 1200000 z_k12_n05_078)).det = (-5314917907454400000000:ℤ) / (1200000^5:ℤ))
    (hdet_k12_n05_079 : (fullMatrix (scaleRows 600000 z_k12_n05_079)).det = (181994185278360000000:ℤ) / (600000^5:ℤ))
    (hdet_k12_n05_080 : (fullMatrix (scaleRows 200000 z_k12_n05_080)).det = (-820657926816000000:ℤ) / (200000^5:ℤ))
    (hdet_k12_n05_081 : (fullMatrix (scaleRows 100000 z_k12_n05_081)).det = (28101087050400000:ℤ) / (100000^5:ℤ))
    (hdet_k12_n05_082 : (fullMatrix (scaleRows 1200000 z_k12_n05_082)).det = (11101816941825600000000:ℤ) / (1200000^5:ℤ)) :
    (jac (scaleRows 1200000 z_k12_n05_000) * (normVol 4 * ((152187294414575850185318928576456140522956800000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000))+jac (scaleRows 1200000 z_k12_n05_001) * (normVol 4 * ((396971507423355281248629356342533392581075930265600000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000))+jac (scaleRows 200000 z_k12_n05_002) * (normVol 4 * ((15856936213798730903097349289325127680000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_003) * (normVol 4 * ((15485572722350608018949824001549383680000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_004) * (normVol 4 * ((15137978843239830586754636468314705920000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_005) * (normVol 4 * ((15120318527951772290352490587414758400000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_006) * (normVol 4 * ((14513961782259040853822599606000896000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_007) * (normVol 4 * ((14805281323440963761997083927291827200000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_008) * (normVol 4 * ((14787533011198694921475327961721256960000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_009) * (normVol 4 * ((14197503119557482880207242928971770880000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_010) * (normVol 4 * ((14784302766225758595496101517967539200000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_011) * (normVol 4 * ((14189368760799792970881690064234368000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_012) * (normVol 4 * ((13619515148301204609042783976825512960000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 100000 z_k12_n05_013) * (normVol 4 * ((3721379316779026596515033101757817600000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k12_n05_014) * (normVol 4 * ((3571741588875430148847353596575283200000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k12_n05_015) * (normVol 4 * ((3428722547543444297858960638892705280000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k12_n05_016) * (normVol 4 * ((3291856981499827141764526357968533760000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k12_n05_017) * (normVol 4 * ((3138406860158923996756198552517084160000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 400000 z_k12_n05_018) * (normVol 4 * ((70828832002352781070985535139369697280000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000))+jac (scaleRows 400000 z_k12_n05_019) * (normVol 4 * ((69009654525625695151966281417435340800000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000))+jac (scaleRows 400000 z_k12_n05_020) * (normVol 4 * ((68667695373529245428082467256734760960000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000))+jac (scaleRows 400000 z_k12_n05_021) * (normVol 4 * ((65854541190646958436357873954108456960000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000))+jac (scaleRows 200000 z_k12_n05_022) * (normVol 4 * ((16949199277334234208010822754430643200000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_023) * (normVol 4 * ((16882325431327568374755370528004029440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_024) * (normVol 4 * ((16181083310355293356988414168296734720000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_025) * (normVol 4 * ((16768578915128077606236525771818741760000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_026) * (normVol 4 * ((16766059372146043893962982489955184640000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_027) * (normVol 4 * ((16144030883000657630988795596300789760000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_028) * (normVol 4 * ((16878695844023814357583712193827773440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_029) * (normVol 4 * ((16929821862715590478116367868637250560000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_030) * (normVol 4 * ((16178610547769580714033320751416770560000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_031) * (normVol 4 * ((15562210333660604764046787957984046080000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_032) * (normVol 4 * ((16266817679499983974898797651791406080000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_033) * (normVol 4 * ((15587809867586563246781932063044925440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_034) * (normVol 4 * ((17004970848903807850733290978782812160000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 100000 z_k12_n05_035) * (normVol 4 * ((4262848273493982868445509734431331840000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 200000 z_k12_n05_036) * (normVol 4 * ((16295532952243502409568980054164305920000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_037) * (normVol 4 * ((15673584254721879491740616689202088960000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 100000 z_k12_n05_038) * (normVol 4 * ((4096830307218421922413254566546342400000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 200000 z_k12_n05_039) * (normVol 4 * ((15698386924711057540931271320279669760000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_040) * (normVol 4 * ((17001081241453889557934312128924892160000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_041) * (normVol 4 * ((16362475827535230411444729575688622080000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_042) * (normVol 4 * ((15744975869648212693955739249467719680000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_043) * (normVol 4 * ((15073302131111601361410991636360826880000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_044) * (normVol 4 * ((15095414812632923978385799075429939200000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 100000 z_k12_n05_045) * (normVol 4 * ((3779138313941691469961948807255904000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 200000 z_k12_n05_046) * (normVol 4 * ((14350358556681940173561287091132718080000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_047) * (normVol 4 * ((14377006738183960534747975041228503040000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_048) * (normVol 4 * ((14393707553591364045229067263772298240000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 100000 z_k12_n05_049) * (normVol 4 * ((3603093913760033248897913640072264960000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 200000 z_k12_n05_050) * (normVol 4 * ((45258560958329410525696941691592448000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_051) * (normVol 4 * ((45470624015426797752594153106203648000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_052) * (normVol 4 * ((43644921089441509680722666788425984000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_053) * (normVol 4 * ((45265454051190891015500912488271616000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k12_n05_054) * (normVol 4 * ((43469478535767261111583414473763584000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 600000 z_k12_n05_055) * (normVol 4 * ((376175057041642987218407185970446464000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 100000 z_k12_n05_056) * (normVol 4 * ((11454916790931651244427348651120640000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 200000 z_k12_n05_057) * (normVol 4 * ((43938133647661845810739434747818880000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 600000 z_k12_n05_058) * (normVol 4 * ((380217659197758289063372032402612096000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 200000 z_k12_n05_059) * (normVol 4 * ((45872056643410734213015738198163584000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 600000 z_k12_n05_060) * (normVol 4 * ((397370883938278713262167020494988160000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 300000 z_k12_n05_061) * (normVol 4 * ((103741009573900248319010295392479008000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k12_n05_062) * (normVol 4 * ((99939522080036945178421719681176064000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 600000 z_k12_n05_063) * (normVol 4 * ((382324054304311833148032496230097920000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 200000 z_k12_n05_064) * (normVol 4 * ((42526507453159609322036189297178624000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 600000 z_k12_n05_065) * (normVol 4 * ((365887192919473395492048672133547520000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 200000 z_k12_n05_066) * (normVol 4 * ((40670029519796587445858816939109888000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 100000 z_k12_n05_067) * (normVol 4 * ((10180155506388336297195313151392992000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 600000 z_k12_n05_068) * (normVol 4 * ((348346779922270972189008557654492160000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k12_n05_069) * (normVol 4 * ((348598415886704609686185231939111552000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 200000 z_k12_n05_070) * (normVol 4 * ((38743890441188970496360400338976640000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 600000 z_k12_n05_071) * (normVol 4 * ((349085719935122261304341004999437952000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 200000 z_k12_n05_072) * (normVol 4 * ((38799940945280850849249143316018432000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 100000 z_k12_n05_073) * (normVol 4 * ((9709130385839008964875089361095936000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k12_n05_074) * (normVol 4 * ((12147413057934723031521260336369760000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k12_n05_075) * (normVol 4 * ((11643542740524733789023448366576896000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k12_n05_076) * (normVol 4 * ((11147672262264301449279309053145024000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k12_n05_077) * (normVol 4 * ((10603359397151949859673028965002944000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 1200000 z_k12_n05_078) * (normVol 4 * ((1392399971329304974814891960763119616000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000))+jac (scaleRows 600000 z_k12_n05_079) * (normVol 4 * ((348210771684895189962954712640801664000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 200000 z_k12_n05_080) * (normVol 4 * ((38709965282290103318987410530605568000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 100000 z_k12_n05_081) * (normVol 4 * ((9687670340093551041924156936711552000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 1200000 z_k12_n05_082) * (normVol 4 * ((1392083074669008600943878019118137344000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000))) ≤ (rate 12 3:ℝ) / 10^14 := by
  calc
    _ ≤ ((60528:ℝ) / 10^14+(78940925192:ℝ) / 10^14+(2403834201:ℝ) / 10^14+(834608322:ℝ) / 10^14+(815874450:ℝ) / 10^14+(814922632:ℝ) / 10^14+(782242511:ℝ) / 10^14+(283688879:ℝ) / 10^14+(283348798:ℝ) / 10^14+(272043040:ℝ) / 10^14+(283286902:ℝ) / 10^14+(271887175:ℝ) / 10^14+(260968022:ℝ) / 10^14+(101405098:ℝ) / 10^14+(97327570:ℝ) / 10^14+(93430396:ℝ) / 10^14+(105646360:ℝ) / 10^14+(15202161:ℝ) / 10^14+(10441605875:ℝ) / 10^14+(8865731345:ℝ) / 10^14+(8821799551:ℝ) / 10^14+(5964584322:ℝ) / 10^14+(3096592794:ℝ) / 10^14+(3084375045:ℝ) / 10^14+(2084165716:ℝ) / 10^14+(2902939595:ℝ) / 10^14+(2902503417:ℝ) / 10^14+(2794819210:ℝ) / 10^14+(3083711925:ℝ) / 10^14+(2930853620:ℝ) / 10^14+(2083847218:ℝ) / 10^14+(2004453263:ℝ) / 10^14+(2816075790:ℝ) / 10^14+(1858408967:ℝ) / 10^14+(1104538893:ℝ) / 10^14+(1049474316:ℝ) / 10^14+(746214065:ℝ) / 10^14+(717733446:ℝ) / 10^14+(1008602209:ℝ) / 10^14+(665397906:ℝ) / 10^14+(1046377737:ℝ) / 10^14+(1007073031:ℝ) / 10^14+(1141331173:ℝ) / 10^14+(812944688:ℝ) / 10^14+(753579688:ℝ) / 10^14+(693992544:ℝ) / 10^14+(90747847:ℝ) / 10^14+(117031710:ℝ) / 10^14+(108452430:ℝ) / 10^14+(99866558:ℝ) / 10^14+(47191883945:ℝ) / 10^14+(47413005760:ℝ) / 10^14+(31341136376:ℝ) / 10^14+(47199071492:ℝ) / 10^14+(31215152209:ℝ) / 10^14+(20670118436:ℝ) / 10^14+(16985905839:ℝ) / 10^14+(11217416362:ℝ) / 10^14+(7427718930:ℝ) / 10^14+(17005327253:ℝ) / 10^14+(11272098302:ℝ) / 10^14+(17092466370:ℝ) / 10^14+(19393190520:ℝ) / 10^14+(12773151986:ℝ) / 10^14+(11759438286:ℝ) / 10^14+(8418372090:ℝ) / 10^14+(7744899742:ℝ) / 10^14+(7131380510:ℝ) / 10^14+(852097161:ℝ) / 10^14+(1016004808:ℝ) / 10^14+(934617665:ℝ) / 10^14+(1212259158:ℝ) / 10^14+(1115205385:ℝ) / 10^14+(1026554502:ℝ) / 10^14+(127780075039:ℝ) / 10^14+(77570542255:ℝ) / 10^14+(47035766316:ℝ) / 10^14+(40570254590:ℝ) / 10^14+(2223252791:ℝ) / 10^14+(2436901433:ℝ) / 10^14+(2671603371:ℝ) / 10^14+(2930484806:ℝ) / 10^14+(4642880382:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k12_n05_000 hdet_k12_n05_000) (price_k12_n05_001 hdet_k12_n05_001)) (price_k12_n05_002 hdet_k12_n05_002)) (price_k12_n05_003 hdet_k12_n05_003)) (price_k12_n05_004 hdet_k12_n05_004)) (price_k12_n05_005 hdet_k12_n05_005)) (price_k12_n05_006 hdet_k12_n05_006)) (price_k12_n05_007 hdet_k12_n05_007)) (price_k12_n05_008 hdet_k12_n05_008)) (price_k12_n05_009 hdet_k12_n05_009)) (price_k12_n05_010 hdet_k12_n05_010)) (price_k12_n05_011 hdet_k12_n05_011)) (price_k12_n05_012 hdet_k12_n05_012)) (price_k12_n05_013 hdet_k12_n05_013)) (price_k12_n05_014 hdet_k12_n05_014)) (price_k12_n05_015 hdet_k12_n05_015)) (price_k12_n05_016 hdet_k12_n05_016)) (price_k12_n05_017 hdet_k12_n05_017)) (price_k12_n05_018 hdet_k12_n05_018)) (price_k12_n05_019 hdet_k12_n05_019)) (price_k12_n05_020 hdet_k12_n05_020)) (price_k12_n05_021 hdet_k12_n05_021)) (price_k12_n05_022 hdet_k12_n05_022)) (price_k12_n05_023 hdet_k12_n05_023)) (price_k12_n05_024 hdet_k12_n05_024)) (price_k12_n05_025 hdet_k12_n05_025)) (price_k12_n05_026 hdet_k12_n05_026)) (price_k12_n05_027 hdet_k12_n05_027)) (price_k12_n05_028 hdet_k12_n05_028)) (price_k12_n05_029 hdet_k12_n05_029)) (price_k12_n05_030 hdet_k12_n05_030)) (price_k12_n05_031 hdet_k12_n05_031)) (price_k12_n05_032 hdet_k12_n05_032)) (price_k12_n05_033 hdet_k12_n05_033)) (price_k12_n05_034 hdet_k12_n05_034)) (price_k12_n05_035 hdet_k12_n05_035)) (price_k12_n05_036 hdet_k12_n05_036)) (price_k12_n05_037 hdet_k12_n05_037)) (price_k12_n05_038 hdet_k12_n05_038)) (price_k12_n05_039 hdet_k12_n05_039)) (price_k12_n05_040 hdet_k12_n05_040)) (price_k12_n05_041 hdet_k12_n05_041)) (price_k12_n05_042 hdet_k12_n05_042)) (price_k12_n05_043 hdet_k12_n05_043)) (price_k12_n05_044 hdet_k12_n05_044)) (price_k12_n05_045 hdet_k12_n05_045)) (price_k12_n05_046 hdet_k12_n05_046)) (price_k12_n05_047 hdet_k12_n05_047)) (price_k12_n05_048 hdet_k12_n05_048)) (price_k12_n05_049 hdet_k12_n05_049)) (price_k12_n05_050 hdet_k12_n05_050)) (price_k12_n05_051 hdet_k12_n05_051)) (price_k12_n05_052 hdet_k12_n05_052)) (price_k12_n05_053 hdet_k12_n05_053)) (price_k12_n05_054 hdet_k12_n05_054)) (price_k12_n05_055 hdet_k12_n05_055)) (price_k12_n05_056 hdet_k12_n05_056)) (price_k12_n05_057 hdet_k12_n05_057)) (price_k12_n05_058 hdet_k12_n05_058)) (price_k12_n05_059 hdet_k12_n05_059)) (price_k12_n05_060 hdet_k12_n05_060)) (price_k12_n05_061 hdet_k12_n05_061)) (price_k12_n05_062 hdet_k12_n05_062)) (price_k12_n05_063 hdet_k12_n05_063)) (price_k12_n05_064 hdet_k12_n05_064)) (price_k12_n05_065 hdet_k12_n05_065)) (price_k12_n05_066 hdet_k12_n05_066)) (price_k12_n05_067 hdet_k12_n05_067)) (price_k12_n05_068 hdet_k12_n05_068)) (price_k12_n05_069 hdet_k12_n05_069)) (price_k12_n05_070 hdet_k12_n05_070)) (price_k12_n05_071 hdet_k12_n05_071)) (price_k12_n05_072 hdet_k12_n05_072)) (price_k12_n05_073 hdet_k12_n05_073)) (price_k12_n05_074 hdet_k12_n05_074)) (price_k12_n05_075 hdet_k12_n05_075)) (price_k12_n05_076 hdet_k12_n05_076)) (price_k12_n05_077 hdet_k12_n05_077)) (price_k12_n05_078 hdet_k12_n05_078)) (price_k12_n05_079 hdet_k12_n05_079)) (price_k12_n05_080 hdet_k12_n05_080)) (price_k12_n05_081 hdet_k12_n05_081)) (price_k12_n05_082 hdet_k12_n05_082)
    _ = _ := by rw [←units_k12_n05]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k12_n05

#print axioms price_group_k12_n05

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k12_n05
    (hf : FiniteKK 12 4)
    {D_k12_n05_000 : Set (cube 4)}
    (hmeas_k12_n05_000 : MeasurableSet D_k12_n05_000)
    (hasc_k12_n05_000 : D_k12_n05_000 ⊆ ascending 4)
    (hgeom_k12_n05_000 : ∀ x ∈ D_k12_n05_000, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 12) (finish x) 4 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 4))
    (hdet_k12_n05_000 : (fullMatrix (scaleRows 1200000 z_k12_n05_000)).det = (1323867716720985600000:ℤ) / (1200000^5:ℤ))
    {D_k12_n05_001 : Set (cube 4)}
    (hmeas_k12_n05_001 : MeasurableSet D_k12_n05_001)
    (hasc_k12_n05_001 : D_k12_n05_001 ⊆ ascending 4)
    (hgeom_k12_n05_001 : ∀ x ∈ D_k12_n05_001, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 3))
    (hdet_k12_n05_001 : (fullMatrix (scaleRows 1200000 z_k12_n05_001)).det = (-661933858360492800000:ℤ) / (1200000^5:ℤ))
    {D_k12_n05_002 : Set (cube 4)}
    (hmeas_k12_n05_002 : MeasurableSet D_k12_n05_002)
    (hasc_k12_n05_002 : D_k12_n05_002 ⊆ ascending 4)
    (hgeom_k12_n05_002 : ∀ x ∈ D_k12_n05_002, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_002 : (fullMatrix (scaleRows 200000 z_k12_n05_002)).det = (-1802595150720400000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_003 : Set (cube 4)}
    (hmeas_k12_n05_003 : MeasurableSet D_k12_n05_003)
    (hasc_k12_n05_003 : D_k12_n05_003 ⊆ ascending 4)
    (hgeom_k12_n05_003 : ∀ x ∈ D_k12_n05_003, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_003 : (fullMatrix (scaleRows 200000 z_k12_n05_003)).det = (640867733749600000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_004 : Set (cube 4)}
    (hmeas_k12_n05_004 : MeasurableSet D_k12_n05_004)
    (hasc_k12_n05_004 : D_k12_n05_004 ⊆ ascending 4)
    (hgeom_k12_n05_004 : ∀ x ∈ D_k12_n05_004, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_004 : (fullMatrix (scaleRows 200000 z_k12_n05_004)).det = (-640867733749600000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_005 : Set (cube 4)}
    (hmeas_k12_n05_005 : MeasurableSet D_k12_n05_005)
    (hasc_k12_n05_005 : D_k12_n05_005 ⊆ ascending 4)
    (hgeom_k12_n05_005 : ∀ x ∈ D_k12_n05_005, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_005 : (fullMatrix (scaleRows 200000 z_k12_n05_005)).det = (640867733749600000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_006 : Set (cube 4)}
    (hmeas_k12_n05_006 : MeasurableSet D_k12_n05_006)
    (hasc_k12_n05_006 : D_k12_n05_006 ⊆ ascending 4)
    (hgeom_k12_n05_006 : ∀ x ∈ D_k12_n05_006, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_006 : (fullMatrix (scaleRows 200000 z_k12_n05_006)).det = (-640867733749600000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_007 : Set (cube 4)}
    (hmeas_k12_n05_007 : MeasurableSet D_k12_n05_007)
    (hasc_k12_n05_007 : D_k12_n05_007 ⊆ ascending 4)
    (hgeom_k12_n05_007 : ∀ x ∈ D_k12_n05_007, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_007 : (fullMatrix (scaleRows 200000 z_k12_n05_007)).det = (227844534030400000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_008 : Set (cube 4)}
    (hmeas_k12_n05_008 : MeasurableSet D_k12_n05_008)
    (hasc_k12_n05_008 : D_k12_n05_008 ⊆ ascending 4)
    (hgeom_k12_n05_008 : ∀ x ∈ D_k12_n05_008, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_008 : (fullMatrix (scaleRows 200000 z_k12_n05_008)).det = (-227844534030400000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_009 : Set (cube 4)}
    (hmeas_k12_n05_009 : MeasurableSet D_k12_n05_009)
    (hasc_k12_n05_009 : D_k12_n05_009 ⊆ ascending 4)
    (hgeom_k12_n05_009 : ∀ x ∈ D_k12_n05_009, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_009 : (fullMatrix (scaleRows 200000 z_k12_n05_009)).det = (227844534030400000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_010 : Set (cube 4)}
    (hmeas_k12_n05_010 : MeasurableSet D_k12_n05_010)
    (hasc_k12_n05_010 : D_k12_n05_010 ⊆ ascending 4)
    (hgeom_k12_n05_010 : ∀ x ∈ D_k12_n05_010, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_010 : (fullMatrix (scaleRows 200000 z_k12_n05_010)).det = (-227844534030400000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_011 : Set (cube 4)}
    (hmeas_k12_n05_011 : MeasurableSet D_k12_n05_011)
    (hasc_k12_n05_011 : D_k12_n05_011 ⊆ ascending 4)
    (hgeom_k12_n05_011 : ∀ x ∈ D_k12_n05_011, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_011 : (fullMatrix (scaleRows 200000 z_k12_n05_011)).det = (227844534030400000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_012 : Set (cube 4)}
    (hmeas_k12_n05_012 : MeasurableSet D_k12_n05_012)
    (hasc_k12_n05_012 : D_k12_n05_012 ⊆ ascending 4)
    (hgeom_k12_n05_012 : ∀ x ∈ D_k12_n05_012, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_012 : (fullMatrix (scaleRows 200000 z_k12_n05_012)).det = (-227844534030400000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_013 : Set (cube 4)}
    (hmeas_k12_n05_013 : MeasurableSet D_k12_n05_013)
    (hasc_k12_n05_013 : D_k12_n05_013 ⊆ ascending 4)
    (hgeom_k12_n05_013 : ∀ x ∈ D_k12_n05_013, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_013 : (fullMatrix (scaleRows 100000 z_k12_n05_013)).det = (2531388740300000:ℤ) / (100000^5:ℤ))
    {D_k12_n05_014 : Set (cube 4)}
    (hmeas_k12_n05_014 : MeasurableSet D_k12_n05_014)
    (hasc_k12_n05_014 : D_k12_n05_014 ⊆ ascending 4)
    (hgeom_k12_n05_014 : ∀ x ∈ D_k12_n05_014, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_014 : (fullMatrix (scaleRows 100000 z_k12_n05_014)).det = (-2531388740300000:ℤ) / (100000^5:ℤ))
    {D_k12_n05_015 : Set (cube 4)}
    (hmeas_k12_n05_015 : MeasurableSet D_k12_n05_015)
    (hasc_k12_n05_015 : D_k12_n05_015 ⊆ ascending 4)
    (hgeom_k12_n05_015 : ∀ x ∈ D_k12_n05_015, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_015 : (fullMatrix (scaleRows 100000 z_k12_n05_015)).det = (2531388740300000:ℤ) / (100000^5:ℤ))
    {D_k12_n05_016 : Set (cube 4)}
    (hmeas_k12_n05_016 : MeasurableSet D_k12_n05_016)
    (hasc_k12_n05_016 : D_k12_n05_016 ⊆ ascending 4)
    (hgeom_k12_n05_016 : ∀ x ∈ D_k12_n05_016, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_016 : (fullMatrix (scaleRows 100000 z_k12_n05_016)).det = (-2981374796400000:ℤ) / (100000^5:ℤ))
    {D_k12_n05_017 : Set (cube 4)}
    (hmeas_k12_n05_017 : MeasurableSet D_k12_n05_017)
    (hasc_k12_n05_017 : D_k12_n05_017 ⊆ ascending 4)
    (hgeom_k12_n05_017 : ∀ x ∈ D_k12_n05_017, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 1 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_017 : (fullMatrix (scaleRows 100000 z_k12_n05_017)).det = (449986056100000:ℤ) / (100000^5:ℤ))
    {D_k12_n05_018 : Set (cube 4)}
    (hmeas_k12_n05_018 : MeasurableSet D_k12_n05_018)
    (hasc_k12_n05_018 : D_k12_n05_018 ⊆ ascending 4)
    (hgeom_k12_n05_018 : ∀ x ∈ D_k12_n05_018, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_018 : (fullMatrix (scaleRows 400000 z_k12_n05_018)).det = (-224377938596192000000:ℤ) / (400000^5:ℤ))
    {D_k12_n05_019 : Set (cube 4)}
    (hmeas_k12_n05_019 : MeasurableSet D_k12_n05_019)
    (hasc_k12_n05_019 : D_k12_n05_019 ⊆ ascending 4)
    (hgeom_k12_n05_019 : ∀ x ∈ D_k12_n05_019, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_019 : (fullMatrix (scaleRows 400000 z_k12_n05_019)).det = (-195536416184665600000:ℤ) / (400000^5:ℤ))
    {D_k12_n05_020 : Set (cube 4)}
    (hmeas_k12_n05_020 : MeasurableSet D_k12_n05_020)
    (hasc_k12_n05_020 : D_k12_n05_020 ⊆ ascending 4)
    (hgeom_k12_n05_020 : ∀ x ∈ D_k12_n05_020, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_020 : (fullMatrix (scaleRows 400000 z_k12_n05_020)).det = (195536416184665600000:ℤ) / (400000^5:ℤ))
    {D_k12_n05_021 : Set (cube 4)}
    (hmeas_k12_n05_021 : MeasurableSet D_k12_n05_021)
    (hasc_k12_n05_021 : D_k12_n05_021 ⊆ ascending 4)
    (hgeom_k12_n05_021 : ∀ x ∈ D_k12_n05_021, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_021 : (fullMatrix (scaleRows 400000 z_k12_n05_021)).det = (-137853371361612800000:ℤ) / (400000^5:ℤ))
    {D_k12_n05_022 : Set (cube 4)}
    (hmeas_k12_n05_022 : MeasurableSet D_k12_n05_022)
    (hasc_k12_n05_022 : D_k12_n05_022 ⊆ ascending 4)
    (hgeom_k12_n05_022 : ∀ x ∈ D_k12_n05_022, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_022 : (fullMatrix (scaleRows 200000 z_k12_n05_022)).det = (2172440450919200000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_023 : Set (cube 4)}
    (hmeas_k12_n05_023 : MeasurableSet D_k12_n05_023)
    (hasc_k12_n05_023 : D_k12_n05_023 ⊆ ascending 4)
    (hgeom_k12_n05_023 : ∀ x ∈ D_k12_n05_023, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_023 : (fullMatrix (scaleRows 200000 z_k12_n05_023)).det = (-2172440450919200000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_024 : Set (cube 4)}
    (hmeas_k12_n05_024 : MeasurableSet D_k12_n05_024)
    (hasc_k12_n05_024 : D_k12_n05_024 ⊆ ascending 4)
    (hgeom_k12_n05_024 : ∀ x ∈ D_k12_n05_024, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_024 : (fullMatrix (scaleRows 200000 z_k12_n05_024)).det = (1531572717169600000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_025 : Set (cube 4)}
    (hmeas_k12_n05_025 : MeasurableSet D_k12_n05_025)
    (hasc_k12_n05_025 : D_k12_n05_025 ⊆ ascending 4)
    (hgeom_k12_n05_025 : ∀ x ∈ D_k12_n05_025, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_025 : (fullMatrix (scaleRows 200000 z_k12_n05_025)).det = (-2058518183904000000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_026 : Set (cube 4)}
    (hmeas_k12_n05_026 : MeasurableSet D_k12_n05_026)
    (hasc_k12_n05_026 : D_k12_n05_026 ⊆ ascending 4)
    (hgeom_k12_n05_026 : ∀ x ∈ D_k12_n05_026, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_026 : (fullMatrix (scaleRows 200000 z_k12_n05_026)).det = (-2058518183904000000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_027 : Set (cube 4)}
    (hmeas_k12_n05_027 : MeasurableSet D_k12_n05_027)
    (hasc_k12_n05_027 : D_k12_n05_027 ⊆ ascending 4)
    (hgeom_k12_n05_027 : ∀ x ∈ D_k12_n05_027, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_027 : (fullMatrix (scaleRows 200000 z_k12_n05_027)).det = (2058518183904000000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_028 : Set (cube 4)}
    (hmeas_k12_n05_028 : MeasurableSet D_k12_n05_028)
    (hasc_k12_n05_028 : D_k12_n05_028 ⊆ ascending 4)
    (hgeom_k12_n05_028 : ∀ x ∈ D_k12_n05_028, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_028 : (fullMatrix (scaleRows 200000 z_k12_n05_028)).det = (-2172440450919200000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_029 : Set (cube 4)}
    (hmeas_k12_n05_029 : MeasurableSet D_k12_n05_029)
    (hasc_k12_n05_029 : D_k12_n05_029 ⊆ ascending 4)
    (hgeom_k12_n05_029 : ∀ x ∈ D_k12_n05_029, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_029 : (fullMatrix (scaleRows 200000 z_k12_n05_029)).det = (2058518183904000000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_030 : Set (cube 4)}
    (hmeas_k12_n05_030 : MeasurableSet D_k12_n05_030)
    (hasc_k12_n05_030 : D_k12_n05_030 ⊆ ascending 4)
    (hgeom_k12_n05_030 : ∀ x ∈ D_k12_n05_030, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_030 : (fullMatrix (scaleRows 200000 z_k12_n05_030)).det = (1531572717169600000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_031 : Set (cube 4)}
    (hmeas_k12_n05_031 : MeasurableSet D_k12_n05_031)
    (hasc_k12_n05_031 : D_k12_n05_031 ⊆ ascending 4)
    (hgeom_k12_n05_031 : ∀ x ∈ D_k12_n05_031, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_031 : (fullMatrix (scaleRows 200000 z_k12_n05_031)).det = (-1531572717169600000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_032 : Set (cube 4)}
    (hmeas_k12_n05_032 : MeasurableSet D_k12_n05_032)
    (hasc_k12_n05_032 : D_k12_n05_032 ⊆ ascending 4)
    (hgeom_k12_n05_032 : ∀ x ∈ D_k12_n05_032, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_032 : (fullMatrix (scaleRows 200000 z_k12_n05_032)).det = (-2058518183904000000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_033 : Set (cube 4)}
    (hmeas_k12_n05_033 : MeasurableSet D_k12_n05_033)
    (hasc_k12_n05_033 : D_k12_n05_033 ⊆ ascending 4)
    (hgeom_k12_n05_033 : ∀ x ∈ D_k12_n05_033, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_033 : (fullMatrix (scaleRows 200000 z_k12_n05_033)).det = (1417650450154400000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_034 : Set (cube 4)}
    (hmeas_k12_n05_034 : MeasurableSet D_k12_n05_034)
    (hasc_k12_n05_034 : D_k12_n05_034 ⊆ ascending 4)
    (hgeom_k12_n05_034 : ∀ x ∈ D_k12_n05_034, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_034 : (fullMatrix (scaleRows 200000 z_k12_n05_034)).det = (772357003140800000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_035 : Set (cube 4)}
    (hmeas_k12_n05_035 : MeasurableSet D_k12_n05_035)
    (hasc_k12_n05_035 : D_k12_n05_035 ⊆ ascending 4)
    (hgeom_k12_n05_035 : ∀ x ∈ D_k12_n05_035, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_035 : (fullMatrix (scaleRows 100000 z_k12_n05_035)).det = (-22870461978000000:ℤ) / (100000^5:ℤ))
    {D_k12_n05_036 : Set (cube 4)}
    (hmeas_k12_n05_036 : MeasurableSet D_k12_n05_036)
    (hasc_k12_n05_036 : D_k12_n05_036 ⊆ ascending 4)
    (hgeom_k12_n05_036 : ∀ x ∈ D_k12_n05_036, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_036 : (fullMatrix (scaleRows 200000 z_k12_n05_036)).det = (-544512469110400000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_037 : Set (cube 4)}
    (hmeas_k12_n05_037 : MeasurableSet D_k12_n05_037)
    (hasc_k12_n05_037 : D_k12_n05_037 ⊆ ascending 4)
    (hgeom_k12_n05_037 : ∀ x ∈ D_k12_n05_037, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_037 : (fullMatrix (scaleRows 200000 z_k12_n05_037)).det = (544512469110400000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_038 : Set (cube 4)}
    (hmeas_k12_n05_038 : MeasurableSet D_k12_n05_038)
    (hasc_k12_n05_038 : D_k12_n05_038 ⊆ ascending 4)
    (hgeom_k12_n05_038 : ∀ x ∈ D_k12_n05_038, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_038 : (fullMatrix (scaleRows 100000 z_k12_n05_038)).det = (22870461978000000:ℤ) / (100000^5:ℤ))
    {D_k12_n05_039 : Set (cube 4)}
    (hmeas_k12_n05_039 : MeasurableSet D_k12_n05_039)
    (hasc_k12_n05_039 : D_k12_n05_039 ⊆ ascending 4)
    (hgeom_k12_n05_039 : ∀ x ∈ D_k12_n05_039, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_039 : (fullMatrix (scaleRows 200000 z_k12_n05_039)).det = (-504010249265600000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_040 : Set (cube 4)}
    (hmeas_k12_n05_040 : MeasurableSet D_k12_n05_040)
    (hasc_k12_n05_040 : D_k12_n05_040 ⊆ ascending 4)
    (hgeom_k12_n05_040 : ∀ x ∈ D_k12_n05_040, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_040 : (fullMatrix (scaleRows 200000 z_k12_n05_040)).det = (731854783296000000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_041 : Set (cube 4)}
    (hmeas_k12_n05_041 : MeasurableSet D_k12_n05_041)
    (hasc_k12_n05_041 : D_k12_n05_041 ⊆ ascending 4)
    (hgeom_k12_n05_041 : ∀ x ∈ D_k12_n05_041, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_041 : (fullMatrix (scaleRows 200000 z_k12_n05_041)).det = (-731854783296000000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_042 : Set (cube 4)}
    (hmeas_k12_n05_042 : MeasurableSet D_k12_n05_042)
    (hasc_k12_n05_042 : D_k12_n05_042 ⊆ ascending 4)
    (hgeom_k12_n05_042 : ∀ x ∈ D_k12_n05_042, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_042 : (fullMatrix (scaleRows 200000 z_k12_n05_042)).det = (861951138048000000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_043 : Set (cube 4)}
    (hmeas_k12_n05_043 : MeasurableSet D_k12_n05_043)
    (hasc_k12_n05_043 : D_k12_n05_043 ⊆ ascending 4)
    (hgeom_k12_n05_043 : ∀ x ∈ D_k12_n05_043, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_043 : (fullMatrix (scaleRows 200000 z_k12_n05_043)).det = (-641306380915200000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_044 : Set (cube 4)}
    (hmeas_k12_n05_044 : MeasurableSet D_k12_n05_044)
    (hasc_k12_n05_044 : D_k12_n05_044 ⊆ ascending 4)
    (hgeom_k12_n05_044 : ∀ x ∈ D_k12_n05_044, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_044 : (fullMatrix (scaleRows 200000 z_k12_n05_044)).det = (593604384172800000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_045 : Set (cube 4)}
    (hmeas_k12_n05_045 : MeasurableSet D_k12_n05_045)
    (hasc_k12_n05_045 : D_k12_n05_045 ⊆ ascending 4)
    (hgeom_k12_n05_045 : ∀ x ∈ D_k12_n05_045, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_045 : (fullMatrix (scaleRows 100000 z_k12_n05_045)).det = (-17059449607200000:ℤ) / (100000^5:ℤ))
    {D_k12_n05_046 : Set (cube 4)}
    (hmeas_k12_n05_046 : MeasurableSet D_k12_n05_046)
    (hasc_k12_n05_046 : D_k12_n05_046 ⊆ ascending 4)
    (hgeom_k12_n05_046 : ∀ x ∈ D_k12_n05_046, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_046 : (fullMatrix (scaleRows 200000 z_k12_n05_046)).det = (-75194581112000000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_047 : Set (cube 4)}
    (hmeas_k12_n05_047 : MeasurableSet D_k12_n05_047)
    (hasc_k12_n05_047 : D_k12_n05_047 ⊆ ascending 4)
    (hgeom_k12_n05_047 : ∀ x ∈ D_k12_n05_047, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_047 : (fullMatrix (scaleRows 200000 z_k12_n05_047)).det = (96793911804800000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_048 : Set (cube 4)}
    (hmeas_k12_n05_048 : MeasurableSet D_k12_n05_048)
    (hasc_k12_n05_048 : D_k12_n05_048 ⊆ ascending 4)
    (hgeom_k12_n05_048 : ∀ x ∈ D_k12_n05_048, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_048 : (fullMatrix (scaleRows 200000 z_k12_n05_048)).det = (-89594134907200000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_049 : Set (cube 4)}
    (hmeas_k12_n05_049 : MeasurableSet D_k12_n05_049)
    (hasc_k12_n05_049 : D_k12_n05_049 ⊆ ascending 4)
    (hgeom_k12_n05_049 : ∀ x ∈ D_k12_n05_049, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 2 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_049 : (fullMatrix (scaleRows 100000 z_k12_n05_049)).det = (2574823687800000:ℤ) / (100000^5:ℤ))
    {D_k12_n05_050 : Set (cube 4)}
    (hmeas_k12_n05_050 : MeasurableSet D_k12_n05_050)
    (hasc_k12_n05_050 : D_k12_n05_050 ⊆ ascending 4)
    (hgeom_k12_n05_050 : ∀ x ∈ D_k12_n05_050, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_050 : (fullMatrix (scaleRows 200000 z_k12_n05_050)).det = (-12398796783360000000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_051 : Set (cube 4)}
    (hmeas_k12_n05_051 : MeasurableSet D_k12_n05_051)
    (hasc_k12_n05_051 : D_k12_n05_051 ⊆ ascending 4)
    (hgeom_k12_n05_051 : ∀ x ∈ D_k12_n05_051, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_051 : (fullMatrix (scaleRows 200000 z_k12_n05_051)).det = (-12398796783360000000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_052 : Set (cube 4)}
    (hmeas_k12_n05_052 : MeasurableSet D_k12_n05_052)
    (hasc_k12_n05_052 : D_k12_n05_052 ⊆ ascending 4)
    (hgeom_k12_n05_052 : ∀ x ∈ D_k12_n05_052, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_052 : (fullMatrix (scaleRows 200000 z_k12_n05_052)).det = (8538744024096000000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_053 : Set (cube 4)}
    (hmeas_k12_n05_053 : MeasurableSet D_k12_n05_053)
    (hasc_k12_n05_053 : D_k12_n05_053 ⊆ ascending 4)
    (hgeom_k12_n05_053 : ∀ x ∈ D_k12_n05_053, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_053 : (fullMatrix (scaleRows 200000 z_k12_n05_053)).det = (-12398796783360000000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_054 : Set (cube 4)}
    (hmeas_k12_n05_054 : MeasurableSet D_k12_n05_054)
    (hasc_k12_n05_054 : D_k12_n05_054 ⊆ ascending 4)
    (hgeom_k12_n05_054 : ∀ x ∈ D_k12_n05_054, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_054 : (fullMatrix (scaleRows 200000 z_k12_n05_054)).det = (8538744024096000000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_055 : Set (cube 4)}
    (hmeas_k12_n05_055 : MeasurableSet D_k12_n05_055)
    (hasc_k12_n05_055 : D_k12_n05_055 ⊆ ascending 4)
    (hgeom_k12_n05_055 : ∀ x ∈ D_k12_n05_055, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_055 : (fullMatrix (scaleRows 600000 z_k12_n05_055)).det = (-1428942391770880800000:ℤ) / (600000^5:ℤ))
    {D_k12_n05_056 : Set (cube 4)}
    (hmeas_k12_n05_056 : MeasurableSet D_k12_n05_056)
    (hasc_k12_n05_056 : D_k12_n05_056 ⊆ ascending 4)
    (hgeom_k12_n05_056 : ∀ x ∈ D_k12_n05_056, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_056 : (fullMatrix (scaleRows 100000 z_k12_n05_056)).det = (137752589520000000:ℤ) / (100000^5:ℤ))
    {D_k12_n05_057 : Set (cube 4)}
    (hmeas_k12_n05_057 : MeasurableSet D_k12_n05_057)
    (hasc_k12_n05_057 : D_k12_n05_057 ⊆ ascending 4)
    (hgeom_k12_n05_057 : ∀ x ∈ D_k12_n05_057, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_057 : (fullMatrix (scaleRows 200000 z_k12_n05_057)).det = (-3035737408704000000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_058 : Set (cube 4)}
    (hmeas_k12_n05_058 : MeasurableSet D_k12_n05_058)
    (hasc_k12_n05_058 : D_k12_n05_058 ⊆ ascending 4)
    (hgeom_k12_n05_058 : ∀ x ∈ D_k12_n05_058, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_058 : (fullMatrix (scaleRows 600000 z_k12_n05_058)).det = (508024817390059200000:ℤ) / (600000^5:ℤ))
    {D_k12_n05_059 : Set (cube 4)}
    (hmeas_k12_n05_059 : MeasurableSet D_k12_n05_059)
    (hasc_k12_n05_059 : D_k12_n05_059 ⊆ ascending 4)
    (hgeom_k12_n05_059 : ∀ x ∈ D_k12_n05_059, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_059 : (fullMatrix (scaleRows 200000 z_k12_n05_059)).det = (4408082864640000000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_060 : Set (cube 4)}
    (hmeas_k12_n05_060 : MeasurableSet D_k12_n05_060)
    (hasc_k12_n05_060 : D_k12_n05_060 ⊆ ascending 4)
    (hgeom_k12_n05_060 : ∀ x ∈ D_k12_n05_060, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_060 : (fullMatrix (scaleRows 600000 z_k12_n05_060)).det = (-737684190315072000000:ℤ) / (600000^5:ℤ))
    {D_k12_n05_061 : Set (cube 4)}
    (hmeas_k12_n05_061 : MeasurableSet D_k12_n05_061)
    (hasc_k12_n05_061 : D_k12_n05_061 ⊆ ascending 4)
    (hgeom_k12_n05_061 : ∀ x ∈ D_k12_n05_061, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_061 : (fullMatrix (scaleRows 300000 z_k12_n05_061)).det = (33473879253360000000:ℤ) / (300000^5:ℤ))
    {D_k12_n05_062 : Set (cube 4)}
    (hmeas_k12_n05_062 : MeasurableSet D_k12_n05_062)
    (hasc_k12_n05_062 : D_k12_n05_062 ⊆ ascending 4)
    (hgeom_k12_n05_062 : ∀ x ∈ D_k12_n05_062, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_062 : (fullMatrix (scaleRows 300000 z_k12_n05_062)).det = (-39424280575680000000:ℤ) / (300000^5:ℤ))
    {D_k12_n05_063 : Set (cube 4)}
    (hmeas_k12_n05_063 : MeasurableSet D_k12_n05_063)
    (hasc_k12_n05_063 : D_k12_n05_063 ⊆ ascending 4)
    (hgeom_k12_n05_063 : ∀ x ∈ D_k12_n05_063, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_063 : (fullMatrix (scaleRows 600000 z_k12_n05_063)).det = (868816795182336000000:ℤ) / (600000^5:ℤ))
    {D_k12_n05_064 : Set (cube 4)}
    (hmeas_k12_n05_064 : MeasurableSet D_k12_n05_064)
    (hasc_k12_n05_064 : D_k12_n05_064 ⊆ ascending 4)
    (hgeom_k12_n05_064 : ∀ x ∈ D_k12_n05_064, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_064 : (fullMatrix (scaleRows 200000 z_k12_n05_064)).det = (-3288060711936000000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_065 : Set (cube 4)}
    (hmeas_k12_n05_065 : MeasurableSet D_k12_n05_065)
    (hasc_k12_n05_065 : D_k12_n05_065 ⊆ ascending 4)
    (hgeom_k12_n05_065 : ∀ x ∈ D_k12_n05_065, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_065 : (fullMatrix (scaleRows 600000 z_k12_n05_065)).det = (-598332592066809600000:ℤ) / (600000^5:ℤ))
    {D_k12_n05_066 : Set (cube 4)}
    (hmeas_k12_n05_066 : MeasurableSet D_k12_n05_066)
    (hasc_k12_n05_066 : D_k12_n05_066 ⊆ ascending 4)
    (hgeom_k12_n05_066 : ∀ x ∈ D_k12_n05_066, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_066 : (fullMatrix (scaleRows 200000 z_k12_n05_066)).det = (2264405913369600000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_067 : Set (cube 4)}
    (hmeas_k12_n05_067 : MeasurableSet D_k12_n05_067)
    (hasc_k12_n05_067 : D_k12_n05_067 ⊆ ascending 4)
    (hgeom_k12_n05_067 : ∀ x ∈ D_k12_n05_067, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_067 : (fullMatrix (scaleRows 100000 z_k12_n05_067)).det = (-65076201590400000:ℤ) / (100000^5:ℤ))
    {D_k12_n05_068 : Set (cube 4)}
    (hmeas_k12_n05_068 : MeasurableSet D_k12_n05_068)
    (hasc_k12_n05_068 : D_k12_n05_068 ⊆ ascending 4)
    (hgeom_k12_n05_068 : ∀ x ∈ D_k12_n05_068, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_068 : (fullMatrix (scaleRows 600000 z_k12_n05_068)).det = (63612002681640000000:ℤ) / (600000^5:ℤ))
    {D_k12_n05_069 : Set (cube 4)}
    (hmeas_k12_n05_069 : MeasurableSet D_k12_n05_069)
    (hasc_k12_n05_069 : D_k12_n05_069 ⊆ ascending 4)
    (hgeom_k12_n05_069 : ∀ x ∈ D_k12_n05_069, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_069 : (fullMatrix (scaleRows 600000 z_k12_n05_069)).det = (-75793524821784000000:ℤ) / (600000^5:ℤ))
    {D_k12_n05_070 : Set (cube 4)}
    (hmeas_k12_n05_070 : MeasurableSet D_k12_n05_070)
    (hasc_k12_n05_070 : D_k12_n05_070 ⊆ ascending 4)
    (hgeom_k12_n05_070 : ∀ x ∈ D_k12_n05_070, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_070 : (fullMatrix (scaleRows 200000 z_k12_n05_070)).det = (286842649184000000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_071 : Set (cube 4)}
    (hmeas_k12_n05_071 : MeasurableSet D_k12_n05_071)
    (hasc_k12_n05_071 : D_k12_n05_071 ⊆ ascending 4)
    (hgeom_k12_n05_071 : ∀ x ∈ D_k12_n05_071, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_071 : (fullMatrix (scaleRows 600000 z_k12_n05_071)).det = (90307774676750400000:ℤ) / (600000^5:ℤ))
    {D_k12_n05_072 : Set (cube 4)}
    (hmeas_k12_n05_072 : MeasurableSet D_k12_n05_072)
    (hasc_k12_n05_072 : D_k12_n05_072 ⊆ ascending 4)
    (hgeom_k12_n05_072 : ∀ x ∈ D_k12_n05_072, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_072 : (fullMatrix (scaleRows 200000 z_k12_n05_072)).det = (-341772221190400000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_073 : Set (cube 4)}
    (hmeas_k12_n05_073 : MeasurableSet D_k12_n05_073)
    (hasc_k12_n05_073 : D_k12_n05_073 ⊆ ascending 4)
    (hgeom_k12_n05_073 : ∀ x ∈ D_k12_n05_073, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 3 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_073 : (fullMatrix (scaleRows 100000 z_k12_n05_073)).det = (9822107349600000:ℤ) / (100000^5:ℤ))
    {D_k12_n05_074 : Set (cube 4)}
    (hmeas_k12_n05_074 : MeasurableSet D_k12_n05_074)
    (hasc_k12_n05_074 : D_k12_n05_074 ⊆ ascending 4)
    (hgeom_k12_n05_074 : ∀ x ∈ D_k12_n05_074, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 4 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_074 : (fullMatrix (scaleRows 100000 z_k12_n05_074)).det = (-977197478400000000:ℤ) / (100000^5:ℤ))
    {D_k12_n05_075 : Set (cube 4)}
    (hmeas_k12_n05_075 : MeasurableSet D_k12_n05_075)
    (hasc_k12_n05_075 : D_k12_n05_075 ⊆ ascending 4)
    (hgeom_k12_n05_075 : ∀ x ∈ D_k12_n05_075, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 4 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_075 : (fullMatrix (scaleRows 100000 z_k12_n05_075)).det = (618891736320000000:ℤ) / (100000^5:ℤ))
    {D_k12_n05_076 : Set (cube 4)}
    (hmeas_k12_n05_076 : MeasurableSet D_k12_n05_076)
    (hasc_k12_n05_076 : D_k12_n05_076 ⊆ ascending 4)
    (hgeom_k12_n05_076 : ∀ x ∈ D_k12_n05_076, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 4 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_076 : (fullMatrix (scaleRows 100000 z_k12_n05_076)).det = (-391964766336000000:ℤ) / (100000^5:ℤ))
    {D_k12_n05_077 : Set (cube 4)}
    (hmeas_k12_n05_077 : MeasurableSet D_k12_n05_077)
    (hasc_k12_n05_077 : D_k12_n05_077 ⊆ ascending 4)
    (hgeom_k12_n05_077 : ∀ x ∈ D_k12_n05_077, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 4 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_077 : (fullMatrix (scaleRows 100000 z_k12_n05_077)).det = (-355440776745600000:ℤ) / (100000^5:ℤ))
    {D_k12_n05_078 : Set (cube 4)}
    (hmeas_k12_n05_078 : MeasurableSet D_k12_n05_078)
    (hasc_k12_n05_078 : D_k12_n05_078 ⊆ ascending 4)
    (hgeom_k12_n05_078 : ∀ x ∈ D_k12_n05_078, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 4 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_078 : (fullMatrix (scaleRows 1200000 z_k12_n05_078)).det = (-5314917907454400000000:ℤ) / (1200000^5:ℤ))
    {D_k12_n05_079 : Set (cube 4)}
    (hmeas_k12_n05_079 : MeasurableSet D_k12_n05_079)
    (hasc_k12_n05_079 : D_k12_n05_079 ⊆ ascending 4)
    (hgeom_k12_n05_079 : ∀ x ∈ D_k12_n05_079, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 4 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_079 : (fullMatrix (scaleRows 600000 z_k12_n05_079)).det = (181994185278360000000:ℤ) / (600000^5:ℤ))
    {D_k12_n05_080 : Set (cube 4)}
    (hmeas_k12_n05_080 : MeasurableSet D_k12_n05_080)
    (hasc_k12_n05_080 : D_k12_n05_080 ⊆ ascending 4)
    (hgeom_k12_n05_080 : ∀ x ∈ D_k12_n05_080, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 4 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_080 : (fullMatrix (scaleRows 200000 z_k12_n05_080)).det = (-820657926816000000:ℤ) / (200000^5:ℤ))
    {D_k12_n05_081 : Set (cube 4)}
    (hmeas_k12_n05_081 : MeasurableSet D_k12_n05_081)
    (hasc_k12_n05_081 : D_k12_n05_081 ⊆ ascending 4)
    (hgeom_k12_n05_081 : ∀ x ∈ D_k12_n05_081, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 4 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_081 : (fullMatrix (scaleRows 100000 z_k12_n05_081)).det = (28101087050400000:ℤ) / (100000^5:ℤ))
    {D_k12_n05_082 : Set (cube 4)}
    (hmeas_k12_n05_082 : MeasurableSet D_k12_n05_082)
    (hasc_k12_n05_082 : D_k12_n05_082 ⊆ ascending 4)
    (hgeom_k12_n05_082 : ∀ x ∈ D_k12_n05_082, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 12) (finish x) 5 ∧ readsCut 12 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k12_n05_082 : (fullMatrix (scaleRows 1200000 z_k12_n05_082)).det = (11101816941825600000000:ℤ) / (1200000^5:ℤ)) :
    (sheet 12 (shell (scaleRows 1200000 z_k12_n05_000) ∩ D_k12_n05_000)+sheet 12 (shell (scaleRows 1200000 z_k12_n05_001) ∩ D_k12_n05_001)+sheet 12 (shell (scaleRows 200000 z_k12_n05_002) ∩ D_k12_n05_002)+sheet 12 (shell (scaleRows 200000 z_k12_n05_003) ∩ D_k12_n05_003)+sheet 12 (shell (scaleRows 200000 z_k12_n05_004) ∩ D_k12_n05_004)+sheet 12 (shell (scaleRows 200000 z_k12_n05_005) ∩ D_k12_n05_005)+sheet 12 (shell (scaleRows 200000 z_k12_n05_006) ∩ D_k12_n05_006)+sheet 12 (shell (scaleRows 200000 z_k12_n05_007) ∩ D_k12_n05_007)+sheet 12 (shell (scaleRows 200000 z_k12_n05_008) ∩ D_k12_n05_008)+sheet 12 (shell (scaleRows 200000 z_k12_n05_009) ∩ D_k12_n05_009)+sheet 12 (shell (scaleRows 200000 z_k12_n05_010) ∩ D_k12_n05_010)+sheet 12 (shell (scaleRows 200000 z_k12_n05_011) ∩ D_k12_n05_011)+sheet 12 (shell (scaleRows 200000 z_k12_n05_012) ∩ D_k12_n05_012)+sheet 12 (shell (scaleRows 100000 z_k12_n05_013) ∩ D_k12_n05_013)+sheet 12 (shell (scaleRows 100000 z_k12_n05_014) ∩ D_k12_n05_014)+sheet 12 (shell (scaleRows 100000 z_k12_n05_015) ∩ D_k12_n05_015)+sheet 12 (shell (scaleRows 100000 z_k12_n05_016) ∩ D_k12_n05_016)+sheet 12 (shell (scaleRows 100000 z_k12_n05_017) ∩ D_k12_n05_017)+sheet 12 (shell (scaleRows 400000 z_k12_n05_018) ∩ D_k12_n05_018)+sheet 12 (shell (scaleRows 400000 z_k12_n05_019) ∩ D_k12_n05_019)+sheet 12 (shell (scaleRows 400000 z_k12_n05_020) ∩ D_k12_n05_020)+sheet 12 (shell (scaleRows 400000 z_k12_n05_021) ∩ D_k12_n05_021)+sheet 12 (shell (scaleRows 200000 z_k12_n05_022) ∩ D_k12_n05_022)+sheet 12 (shell (scaleRows 200000 z_k12_n05_023) ∩ D_k12_n05_023)+sheet 12 (shell (scaleRows 200000 z_k12_n05_024) ∩ D_k12_n05_024)+sheet 12 (shell (scaleRows 200000 z_k12_n05_025) ∩ D_k12_n05_025)+sheet 12 (shell (scaleRows 200000 z_k12_n05_026) ∩ D_k12_n05_026)+sheet 12 (shell (scaleRows 200000 z_k12_n05_027) ∩ D_k12_n05_027)+sheet 12 (shell (scaleRows 200000 z_k12_n05_028) ∩ D_k12_n05_028)+sheet 12 (shell (scaleRows 200000 z_k12_n05_029) ∩ D_k12_n05_029)+sheet 12 (shell (scaleRows 200000 z_k12_n05_030) ∩ D_k12_n05_030)+sheet 12 (shell (scaleRows 200000 z_k12_n05_031) ∩ D_k12_n05_031)+sheet 12 (shell (scaleRows 200000 z_k12_n05_032) ∩ D_k12_n05_032)+sheet 12 (shell (scaleRows 200000 z_k12_n05_033) ∩ D_k12_n05_033)+sheet 12 (shell (scaleRows 200000 z_k12_n05_034) ∩ D_k12_n05_034)+sheet 12 (shell (scaleRows 100000 z_k12_n05_035) ∩ D_k12_n05_035)+sheet 12 (shell (scaleRows 200000 z_k12_n05_036) ∩ D_k12_n05_036)+sheet 12 (shell (scaleRows 200000 z_k12_n05_037) ∩ D_k12_n05_037)+sheet 12 (shell (scaleRows 100000 z_k12_n05_038) ∩ D_k12_n05_038)+sheet 12 (shell (scaleRows 200000 z_k12_n05_039) ∩ D_k12_n05_039)+sheet 12 (shell (scaleRows 200000 z_k12_n05_040) ∩ D_k12_n05_040)+sheet 12 (shell (scaleRows 200000 z_k12_n05_041) ∩ D_k12_n05_041)+sheet 12 (shell (scaleRows 200000 z_k12_n05_042) ∩ D_k12_n05_042)+sheet 12 (shell (scaleRows 200000 z_k12_n05_043) ∩ D_k12_n05_043)+sheet 12 (shell (scaleRows 200000 z_k12_n05_044) ∩ D_k12_n05_044)+sheet 12 (shell (scaleRows 100000 z_k12_n05_045) ∩ D_k12_n05_045)+sheet 12 (shell (scaleRows 200000 z_k12_n05_046) ∩ D_k12_n05_046)+sheet 12 (shell (scaleRows 200000 z_k12_n05_047) ∩ D_k12_n05_047)+sheet 12 (shell (scaleRows 200000 z_k12_n05_048) ∩ D_k12_n05_048)+sheet 12 (shell (scaleRows 100000 z_k12_n05_049) ∩ D_k12_n05_049)+sheet 12 (shell (scaleRows 200000 z_k12_n05_050) ∩ D_k12_n05_050)+sheet 12 (shell (scaleRows 200000 z_k12_n05_051) ∩ D_k12_n05_051)+sheet 12 (shell (scaleRows 200000 z_k12_n05_052) ∩ D_k12_n05_052)+sheet 12 (shell (scaleRows 200000 z_k12_n05_053) ∩ D_k12_n05_053)+sheet 12 (shell (scaleRows 200000 z_k12_n05_054) ∩ D_k12_n05_054)+sheet 12 (shell (scaleRows 600000 z_k12_n05_055) ∩ D_k12_n05_055)+sheet 12 (shell (scaleRows 100000 z_k12_n05_056) ∩ D_k12_n05_056)+sheet 12 (shell (scaleRows 200000 z_k12_n05_057) ∩ D_k12_n05_057)+sheet 12 (shell (scaleRows 600000 z_k12_n05_058) ∩ D_k12_n05_058)+sheet 12 (shell (scaleRows 200000 z_k12_n05_059) ∩ D_k12_n05_059)+sheet 12 (shell (scaleRows 600000 z_k12_n05_060) ∩ D_k12_n05_060)+sheet 12 (shell (scaleRows 300000 z_k12_n05_061) ∩ D_k12_n05_061)+sheet 12 (shell (scaleRows 300000 z_k12_n05_062) ∩ D_k12_n05_062)+sheet 12 (shell (scaleRows 600000 z_k12_n05_063) ∩ D_k12_n05_063)+sheet 12 (shell (scaleRows 200000 z_k12_n05_064) ∩ D_k12_n05_064)+sheet 12 (shell (scaleRows 600000 z_k12_n05_065) ∩ D_k12_n05_065)+sheet 12 (shell (scaleRows 200000 z_k12_n05_066) ∩ D_k12_n05_066)+sheet 12 (shell (scaleRows 100000 z_k12_n05_067) ∩ D_k12_n05_067)+sheet 12 (shell (scaleRows 600000 z_k12_n05_068) ∩ D_k12_n05_068)+sheet 12 (shell (scaleRows 600000 z_k12_n05_069) ∩ D_k12_n05_069)+sheet 12 (shell (scaleRows 200000 z_k12_n05_070) ∩ D_k12_n05_070)+sheet 12 (shell (scaleRows 600000 z_k12_n05_071) ∩ D_k12_n05_071)+sheet 12 (shell (scaleRows 200000 z_k12_n05_072) ∩ D_k12_n05_072)+sheet 12 (shell (scaleRows 100000 z_k12_n05_073) ∩ D_k12_n05_073)+sheet 12 (shell (scaleRows 100000 z_k12_n05_074) ∩ D_k12_n05_074)+sheet 12 (shell (scaleRows 100000 z_k12_n05_075) ∩ D_k12_n05_075)+sheet 12 (shell (scaleRows 100000 z_k12_n05_076) ∩ D_k12_n05_076)+sheet 12 (shell (scaleRows 100000 z_k12_n05_077) ∩ D_k12_n05_077)+sheet 12 (shell (scaleRows 1200000 z_k12_n05_078) ∩ D_k12_n05_078)+sheet 12 (shell (scaleRows 600000 z_k12_n05_079) ∩ D_k12_n05_079)+sheet 12 (shell (scaleRows 200000 z_k12_n05_080) ∩ D_k12_n05_080)+sheet 12 (shell (scaleRows 100000 z_k12_n05_081) ∩ D_k12_n05_081)+sheet 12 (shell (scaleRows 1200000 z_k12_n05_082) ∩ D_k12_n05_082)) ≤ (rate 12 3:ℝ) / 10^14 := by
  calc
    _ ≤ ((60528:ℝ) / 10^14+(78940925192:ℝ) / 10^14+(2403834201:ℝ) / 10^14+(834608322:ℝ) / 10^14+(815874450:ℝ) / 10^14+(814922632:ℝ) / 10^14+(782242511:ℝ) / 10^14+(283688879:ℝ) / 10^14+(283348798:ℝ) / 10^14+(272043040:ℝ) / 10^14+(283286902:ℝ) / 10^14+(271887175:ℝ) / 10^14+(260968022:ℝ) / 10^14+(101405098:ℝ) / 10^14+(97327570:ℝ) / 10^14+(93430396:ℝ) / 10^14+(105646360:ℝ) / 10^14+(15202161:ℝ) / 10^14+(10441605875:ℝ) / 10^14+(8865731345:ℝ) / 10^14+(8821799551:ℝ) / 10^14+(5964584322:ℝ) / 10^14+(3096592794:ℝ) / 10^14+(3084375045:ℝ) / 10^14+(2084165716:ℝ) / 10^14+(2902939595:ℝ) / 10^14+(2902503417:ℝ) / 10^14+(2794819210:ℝ) / 10^14+(3083711925:ℝ) / 10^14+(2930853620:ℝ) / 10^14+(2083847218:ℝ) / 10^14+(2004453263:ℝ) / 10^14+(2816075790:ℝ) / 10^14+(1858408967:ℝ) / 10^14+(1104538893:ℝ) / 10^14+(1049474316:ℝ) / 10^14+(746214065:ℝ) / 10^14+(717733446:ℝ) / 10^14+(1008602209:ℝ) / 10^14+(665397906:ℝ) / 10^14+(1046377737:ℝ) / 10^14+(1007073031:ℝ) / 10^14+(1141331173:ℝ) / 10^14+(812944688:ℝ) / 10^14+(753579688:ℝ) / 10^14+(693992544:ℝ) / 10^14+(90747847:ℝ) / 10^14+(117031710:ℝ) / 10^14+(108452430:ℝ) / 10^14+(99866558:ℝ) / 10^14+(47191883945:ℝ) / 10^14+(47413005760:ℝ) / 10^14+(31341136376:ℝ) / 10^14+(47199071492:ℝ) / 10^14+(31215152209:ℝ) / 10^14+(20670118436:ℝ) / 10^14+(16985905839:ℝ) / 10^14+(11217416362:ℝ) / 10^14+(7427718930:ℝ) / 10^14+(17005327253:ℝ) / 10^14+(11272098302:ℝ) / 10^14+(17092466370:ℝ) / 10^14+(19393190520:ℝ) / 10^14+(12773151986:ℝ) / 10^14+(11759438286:ℝ) / 10^14+(8418372090:ℝ) / 10^14+(7744899742:ℝ) / 10^14+(7131380510:ℝ) / 10^14+(852097161:ℝ) / 10^14+(1016004808:ℝ) / 10^14+(934617665:ℝ) / 10^14+(1212259158:ℝ) / 10^14+(1115205385:ℝ) / 10^14+(1026554502:ℝ) / 10^14+(127780075039:ℝ) / 10^14+(77570542255:ℝ) / 10^14+(47035766316:ℝ) / 10^14+(40570254590:ℝ) / 10^14+(2223252791:ℝ) / 10^14+(2436901433:ℝ) / 10^14+(2671603371:ℝ) / 10^14+(2930484806:ℝ) / 10^14+(4642880382:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k12_n05_000 hf hmeas_k12_n05_000 hasc_k12_n05_000 hgeom_k12_n05_000 hdet_k12_n05_000) (sheet_k12_n05_001 hf hmeas_k12_n05_001 hasc_k12_n05_001 hgeom_k12_n05_001 hdet_k12_n05_001)) (sheet_k12_n05_002 hf hmeas_k12_n05_002 hasc_k12_n05_002 hgeom_k12_n05_002 hdet_k12_n05_002)) (sheet_k12_n05_003 hf hmeas_k12_n05_003 hasc_k12_n05_003 hgeom_k12_n05_003 hdet_k12_n05_003)) (sheet_k12_n05_004 hf hmeas_k12_n05_004 hasc_k12_n05_004 hgeom_k12_n05_004 hdet_k12_n05_004)) (sheet_k12_n05_005 hf hmeas_k12_n05_005 hasc_k12_n05_005 hgeom_k12_n05_005 hdet_k12_n05_005)) (sheet_k12_n05_006 hf hmeas_k12_n05_006 hasc_k12_n05_006 hgeom_k12_n05_006 hdet_k12_n05_006)) (sheet_k12_n05_007 hf hmeas_k12_n05_007 hasc_k12_n05_007 hgeom_k12_n05_007 hdet_k12_n05_007)) (sheet_k12_n05_008 hf hmeas_k12_n05_008 hasc_k12_n05_008 hgeom_k12_n05_008 hdet_k12_n05_008)) (sheet_k12_n05_009 hf hmeas_k12_n05_009 hasc_k12_n05_009 hgeom_k12_n05_009 hdet_k12_n05_009)) (sheet_k12_n05_010 hf hmeas_k12_n05_010 hasc_k12_n05_010 hgeom_k12_n05_010 hdet_k12_n05_010)) (sheet_k12_n05_011 hf hmeas_k12_n05_011 hasc_k12_n05_011 hgeom_k12_n05_011 hdet_k12_n05_011)) (sheet_k12_n05_012 hf hmeas_k12_n05_012 hasc_k12_n05_012 hgeom_k12_n05_012 hdet_k12_n05_012)) (sheet_k12_n05_013 hf hmeas_k12_n05_013 hasc_k12_n05_013 hgeom_k12_n05_013 hdet_k12_n05_013)) (sheet_k12_n05_014 hf hmeas_k12_n05_014 hasc_k12_n05_014 hgeom_k12_n05_014 hdet_k12_n05_014)) (sheet_k12_n05_015 hf hmeas_k12_n05_015 hasc_k12_n05_015 hgeom_k12_n05_015 hdet_k12_n05_015)) (sheet_k12_n05_016 hf hmeas_k12_n05_016 hasc_k12_n05_016 hgeom_k12_n05_016 hdet_k12_n05_016)) (sheet_k12_n05_017 hf hmeas_k12_n05_017 hasc_k12_n05_017 hgeom_k12_n05_017 hdet_k12_n05_017)) (sheet_k12_n05_018 hf hmeas_k12_n05_018 hasc_k12_n05_018 hgeom_k12_n05_018 hdet_k12_n05_018)) (sheet_k12_n05_019 hf hmeas_k12_n05_019 hasc_k12_n05_019 hgeom_k12_n05_019 hdet_k12_n05_019)) (sheet_k12_n05_020 hf hmeas_k12_n05_020 hasc_k12_n05_020 hgeom_k12_n05_020 hdet_k12_n05_020)) (sheet_k12_n05_021 hf hmeas_k12_n05_021 hasc_k12_n05_021 hgeom_k12_n05_021 hdet_k12_n05_021)) (sheet_k12_n05_022 hf hmeas_k12_n05_022 hasc_k12_n05_022 hgeom_k12_n05_022 hdet_k12_n05_022)) (sheet_k12_n05_023 hf hmeas_k12_n05_023 hasc_k12_n05_023 hgeom_k12_n05_023 hdet_k12_n05_023)) (sheet_k12_n05_024 hf hmeas_k12_n05_024 hasc_k12_n05_024 hgeom_k12_n05_024 hdet_k12_n05_024)) (sheet_k12_n05_025 hf hmeas_k12_n05_025 hasc_k12_n05_025 hgeom_k12_n05_025 hdet_k12_n05_025)) (sheet_k12_n05_026 hf hmeas_k12_n05_026 hasc_k12_n05_026 hgeom_k12_n05_026 hdet_k12_n05_026)) (sheet_k12_n05_027 hf hmeas_k12_n05_027 hasc_k12_n05_027 hgeom_k12_n05_027 hdet_k12_n05_027)) (sheet_k12_n05_028 hf hmeas_k12_n05_028 hasc_k12_n05_028 hgeom_k12_n05_028 hdet_k12_n05_028)) (sheet_k12_n05_029 hf hmeas_k12_n05_029 hasc_k12_n05_029 hgeom_k12_n05_029 hdet_k12_n05_029)) (sheet_k12_n05_030 hf hmeas_k12_n05_030 hasc_k12_n05_030 hgeom_k12_n05_030 hdet_k12_n05_030)) (sheet_k12_n05_031 hf hmeas_k12_n05_031 hasc_k12_n05_031 hgeom_k12_n05_031 hdet_k12_n05_031)) (sheet_k12_n05_032 hf hmeas_k12_n05_032 hasc_k12_n05_032 hgeom_k12_n05_032 hdet_k12_n05_032)) (sheet_k12_n05_033 hf hmeas_k12_n05_033 hasc_k12_n05_033 hgeom_k12_n05_033 hdet_k12_n05_033)) (sheet_k12_n05_034 hf hmeas_k12_n05_034 hasc_k12_n05_034 hgeom_k12_n05_034 hdet_k12_n05_034)) (sheet_k12_n05_035 hf hmeas_k12_n05_035 hasc_k12_n05_035 hgeom_k12_n05_035 hdet_k12_n05_035)) (sheet_k12_n05_036 hf hmeas_k12_n05_036 hasc_k12_n05_036 hgeom_k12_n05_036 hdet_k12_n05_036)) (sheet_k12_n05_037 hf hmeas_k12_n05_037 hasc_k12_n05_037 hgeom_k12_n05_037 hdet_k12_n05_037)) (sheet_k12_n05_038 hf hmeas_k12_n05_038 hasc_k12_n05_038 hgeom_k12_n05_038 hdet_k12_n05_038)) (sheet_k12_n05_039 hf hmeas_k12_n05_039 hasc_k12_n05_039 hgeom_k12_n05_039 hdet_k12_n05_039)) (sheet_k12_n05_040 hf hmeas_k12_n05_040 hasc_k12_n05_040 hgeom_k12_n05_040 hdet_k12_n05_040)) (sheet_k12_n05_041 hf hmeas_k12_n05_041 hasc_k12_n05_041 hgeom_k12_n05_041 hdet_k12_n05_041)) (sheet_k12_n05_042 hf hmeas_k12_n05_042 hasc_k12_n05_042 hgeom_k12_n05_042 hdet_k12_n05_042)) (sheet_k12_n05_043 hf hmeas_k12_n05_043 hasc_k12_n05_043 hgeom_k12_n05_043 hdet_k12_n05_043)) (sheet_k12_n05_044 hf hmeas_k12_n05_044 hasc_k12_n05_044 hgeom_k12_n05_044 hdet_k12_n05_044)) (sheet_k12_n05_045 hf hmeas_k12_n05_045 hasc_k12_n05_045 hgeom_k12_n05_045 hdet_k12_n05_045)) (sheet_k12_n05_046 hf hmeas_k12_n05_046 hasc_k12_n05_046 hgeom_k12_n05_046 hdet_k12_n05_046)) (sheet_k12_n05_047 hf hmeas_k12_n05_047 hasc_k12_n05_047 hgeom_k12_n05_047 hdet_k12_n05_047)) (sheet_k12_n05_048 hf hmeas_k12_n05_048 hasc_k12_n05_048 hgeom_k12_n05_048 hdet_k12_n05_048)) (sheet_k12_n05_049 hf hmeas_k12_n05_049 hasc_k12_n05_049 hgeom_k12_n05_049 hdet_k12_n05_049)) (sheet_k12_n05_050 hf hmeas_k12_n05_050 hasc_k12_n05_050 hgeom_k12_n05_050 hdet_k12_n05_050)) (sheet_k12_n05_051 hf hmeas_k12_n05_051 hasc_k12_n05_051 hgeom_k12_n05_051 hdet_k12_n05_051)) (sheet_k12_n05_052 hf hmeas_k12_n05_052 hasc_k12_n05_052 hgeom_k12_n05_052 hdet_k12_n05_052)) (sheet_k12_n05_053 hf hmeas_k12_n05_053 hasc_k12_n05_053 hgeom_k12_n05_053 hdet_k12_n05_053)) (sheet_k12_n05_054 hf hmeas_k12_n05_054 hasc_k12_n05_054 hgeom_k12_n05_054 hdet_k12_n05_054)) (sheet_k12_n05_055 hf hmeas_k12_n05_055 hasc_k12_n05_055 hgeom_k12_n05_055 hdet_k12_n05_055)) (sheet_k12_n05_056 hf hmeas_k12_n05_056 hasc_k12_n05_056 hgeom_k12_n05_056 hdet_k12_n05_056)) (sheet_k12_n05_057 hf hmeas_k12_n05_057 hasc_k12_n05_057 hgeom_k12_n05_057 hdet_k12_n05_057)) (sheet_k12_n05_058 hf hmeas_k12_n05_058 hasc_k12_n05_058 hgeom_k12_n05_058 hdet_k12_n05_058)) (sheet_k12_n05_059 hf hmeas_k12_n05_059 hasc_k12_n05_059 hgeom_k12_n05_059 hdet_k12_n05_059)) (sheet_k12_n05_060 hf hmeas_k12_n05_060 hasc_k12_n05_060 hgeom_k12_n05_060 hdet_k12_n05_060)) (sheet_k12_n05_061 hf hmeas_k12_n05_061 hasc_k12_n05_061 hgeom_k12_n05_061 hdet_k12_n05_061)) (sheet_k12_n05_062 hf hmeas_k12_n05_062 hasc_k12_n05_062 hgeom_k12_n05_062 hdet_k12_n05_062)) (sheet_k12_n05_063 hf hmeas_k12_n05_063 hasc_k12_n05_063 hgeom_k12_n05_063 hdet_k12_n05_063)) (sheet_k12_n05_064 hf hmeas_k12_n05_064 hasc_k12_n05_064 hgeom_k12_n05_064 hdet_k12_n05_064)) (sheet_k12_n05_065 hf hmeas_k12_n05_065 hasc_k12_n05_065 hgeom_k12_n05_065 hdet_k12_n05_065)) (sheet_k12_n05_066 hf hmeas_k12_n05_066 hasc_k12_n05_066 hgeom_k12_n05_066 hdet_k12_n05_066)) (sheet_k12_n05_067 hf hmeas_k12_n05_067 hasc_k12_n05_067 hgeom_k12_n05_067 hdet_k12_n05_067)) (sheet_k12_n05_068 hf hmeas_k12_n05_068 hasc_k12_n05_068 hgeom_k12_n05_068 hdet_k12_n05_068)) (sheet_k12_n05_069 hf hmeas_k12_n05_069 hasc_k12_n05_069 hgeom_k12_n05_069 hdet_k12_n05_069)) (sheet_k12_n05_070 hf hmeas_k12_n05_070 hasc_k12_n05_070 hgeom_k12_n05_070 hdet_k12_n05_070)) (sheet_k12_n05_071 hf hmeas_k12_n05_071 hasc_k12_n05_071 hgeom_k12_n05_071 hdet_k12_n05_071)) (sheet_k12_n05_072 hf hmeas_k12_n05_072 hasc_k12_n05_072 hgeom_k12_n05_072 hdet_k12_n05_072)) (sheet_k12_n05_073 hf hmeas_k12_n05_073 hasc_k12_n05_073 hgeom_k12_n05_073 hdet_k12_n05_073)) (sheet_k12_n05_074 hf hmeas_k12_n05_074 hasc_k12_n05_074 hgeom_k12_n05_074 hdet_k12_n05_074)) (sheet_k12_n05_075 hf hmeas_k12_n05_075 hasc_k12_n05_075 hgeom_k12_n05_075 hdet_k12_n05_075)) (sheet_k12_n05_076 hf hmeas_k12_n05_076 hasc_k12_n05_076 hgeom_k12_n05_076 hdet_k12_n05_076)) (sheet_k12_n05_077 hf hmeas_k12_n05_077 hasc_k12_n05_077 hgeom_k12_n05_077 hdet_k12_n05_077)) (sheet_k12_n05_078 hf hmeas_k12_n05_078 hasc_k12_n05_078 hgeom_k12_n05_078 hdet_k12_n05_078)) (sheet_k12_n05_079 hf hmeas_k12_n05_079 hasc_k12_n05_079 hgeom_k12_n05_079 hdet_k12_n05_079)) (sheet_k12_n05_080 hf hmeas_k12_n05_080 hasc_k12_n05_080 hgeom_k12_n05_080 hdet_k12_n05_080)) (sheet_k12_n05_081 hf hmeas_k12_n05_081 hasc_k12_n05_081 hgeom_k12_n05_081 hdet_k12_n05_081)) (sheet_k12_n05_082 hf hmeas_k12_n05_082 hasc_k12_n05_082 hgeom_k12_n05_082 hdet_k12_n05_082)
    _ = _ := by rw [←units_k12_n05]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k12_n05

end
end PrimeGap37.ExtM

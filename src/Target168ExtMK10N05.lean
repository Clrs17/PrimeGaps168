import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k10_n05_000 : intRows 5 := ![![29340,42665,42665,42665,42665],![29816,42546,42546,42546,42546],![29459,42546,42665,42665,42665],![29578,42546,42546,42665,42665],![29578,42546,42546,42546,42784]]

def a_k10_n05_000 : digs 5 := ![5175000000000000,5175000000000000,5175000000000000,5175000000000000,5175000000000000]

def plan_k10_n05_000 : MidPlan 5 3 := (.node 0 1 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k10_n05_000 : ∀ i, ∑ j, z_k10_n05_000 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_000 : normalized (scaleRows 200000 z_k10_n05_000) :=
  normalized_of_rows (by decide) rows_k10_n05_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_000 : a_k10_n05_000 = fun i => ExtD.bitHeight 10 18290559 1 5 200000 (z_k10_n05_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_000 : wideNumer (10^18) plan_k10_n05_000 200000 z_k10_n05_000 a_k10_n05_000 = some 18663734827388983420269550141920000000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_000 : Chopped (scaleRows 200000 z_k10_n05_000) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 1 5 200000 (z_k10_n05_000 i))) ((18663734827388983420269550141920000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_000]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_000

theorem price_k10_n05_000 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_000)).det = (-80213568400000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_000) * (normVol 4 * ((18663734827388983420269550141920000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (125903:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_000 hdet (by decide +kernel)

theorem sheet_k10_n05_000 (hf : FiniteKK 10 4) {D_k10_n05_000 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_000)
    (hasc : D_k10_n05_000 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_000, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 1 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_000)).det = (-80213568400000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_000) ∩ D_k10_n05_000) ≤ (125903:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_000 200000 z_k10_n05_000 (fun i => ExtD.bitHeight 10 18290559 1 5 200000 (z_k10_n05_000 i)) = some 18663734827388983420269550141920000000000000000000000000000 := by
    rw [←height_k10_n05_000]
    exact evaluate_k10_n05_000
  have htracks : tracks 10 D_k10_n05_000 (scaleRows 200000 z_k10_n05_000) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 1 5 200000 (z_k10_n05_000 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_000) (D := D_k10_n05_000)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_000 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 18663734827388983420269550141920000000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 1 5 200000 (z_k10_n05_000 i)) (Z := z_k10_n05_000) (D := D_k10_n05_000) (t := plan_k10_n05_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_000 htracks
  exact hp.trans (price_k10_n05_000 hdet)

#print axioms rows_k10_n05_000

#print axioms normalized_k10_n05_000

#print axioms height_k10_n05_000

#print axioms evaluate_k10_n05_000

#print axioms chopped_k10_n05_000

#print axioms price_k10_n05_000

#print axioms sheet_k10_n05_000

def z_k10_n05_001 : intRows 5 := ![![29816,42546,42546,42546,42546],![29459,42546,42665,42665,42665],![29578,42546,42546,42665,42665],![29578,42546,42546,42546,42784],![30524,41600,42546,42546,42784]]

def a_k10_n05_001 : digs 5 := ![-7551000000000000,-7551000000000000,-7551000000000000,-7551000000000000,-7551000000000000]

def plan_k10_n05_001 : MidPlan 5 3 := (.node 1 4 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k10_n05_001 : ∀ i, ∑ j, z_k10_n05_001 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_001 : normalized (scaleRows 200000 z_k10_n05_001) :=
  normalized_of_rows (by decide) rows_k10_n05_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_001 : a_k10_n05_001 = fun i => ExtD.bitHeight 10 18290559 2 5 200000 (z_k10_n05_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_001 : wideNumer (10^18) plan_k10_n05_001 200000 z_k10_n05_001 a_k10_n05_001 = some 39025074063181342240910880783934848000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_001 : Chopped (scaleRows 200000 z_k10_n05_001) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 2 5 200000 (z_k10_n05_001 i))) ((39025074063181342240910880783934848000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_001]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_001

theorem price_k10_n05_001 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_001)).det = (637664165600000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_001) * (normVol 4 * ((39025074063181342240910880783934848000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (2092777:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_001 hdet (by decide +kernel)

theorem sheet_k10_n05_001 (hf : FiniteKK 10 4) {D_k10_n05_001 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_001)
    (hasc : D_k10_n05_001 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_001, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_001)).det = (637664165600000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_001) ∩ D_k10_n05_001) ≤ (2092777:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_001 200000 z_k10_n05_001 (fun i => ExtD.bitHeight 10 18290559 2 5 200000 (z_k10_n05_001 i)) = some 39025074063181342240910880783934848000000000000000000000000 := by
    rw [←height_k10_n05_001]
    exact evaluate_k10_n05_001
  have htracks : tracks 10 D_k10_n05_001 (scaleRows 200000 z_k10_n05_001) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 2 5 200000 (z_k10_n05_001 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_001) (D := D_k10_n05_001)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_001 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 39025074063181342240910880783934848000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 2 5 200000 (z_k10_n05_001 i)) (Z := z_k10_n05_001) (D := D_k10_n05_001) (t := plan_k10_n05_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_001 htracks
  exact hp.trans (price_k10_n05_001 hdet)

#print axioms rows_k10_n05_001

#print axioms normalized_k10_n05_001

#print axioms height_k10_n05_001

#print axioms evaluate_k10_n05_001

#print axioms chopped_k10_n05_001

#print axioms price_k10_n05_001

#print axioms sheet_k10_n05_001

def z_k10_n05_002 : intRows 5 := ![![29816,42546,42546,42546,42546],![29459,42546,42665,42665,42665],![29578,42546,42546,42665,42665],![30524,41600,42546,42665,42665],![30524,41600,42546,42546,42784]]

def a_k10_n05_002 : digs 5 := ![-7551000000000000,-7551000000000000,-7551000000000000,-7551000000000000,-7551000000000000]

def plan_k10_n05_002 : MidPlan 5 3 := (.node 1 4 (.node 2 4 (.node 0 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k10_n05_002 : ∀ i, ∑ j, z_k10_n05_002 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_002 : normalized (scaleRows 200000 z_k10_n05_002) :=
  normalized_of_rows (by decide) rows_k10_n05_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_002 : a_k10_n05_002 = fun i => ExtD.bitHeight 10 18290559 2 5 200000 (z_k10_n05_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_002 : wideNumer (10^18) plan_k10_n05_002 200000 z_k10_n05_002 a_k10_n05_002 = some 38471320534322322563107592840044032000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_002 : Chopped (scaleRows 200000 z_k10_n05_002) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 2 5 200000 (z_k10_n05_002 i))) ((38471320534322322563107592840044032000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_002]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_002

theorem price_k10_n05_002 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_002)).det = (-637664165600000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_002) * (normVol 4 * ((38471320534322322563107592840044032000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (2063081:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_002 hdet (by decide +kernel)

theorem sheet_k10_n05_002 (hf : FiniteKK 10 4) {D_k10_n05_002 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_002)
    (hasc : D_k10_n05_002 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_002, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_002)).det = (-637664165600000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_002) ∩ D_k10_n05_002) ≤ (2063081:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_002 200000 z_k10_n05_002 (fun i => ExtD.bitHeight 10 18290559 2 5 200000 (z_k10_n05_002 i)) = some 38471320534322322563107592840044032000000000000000000000000 := by
    rw [←height_k10_n05_002]
    exact evaluate_k10_n05_002
  have htracks : tracks 10 D_k10_n05_002 (scaleRows 200000 z_k10_n05_002) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 2 5 200000 (z_k10_n05_002 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_002) (D := D_k10_n05_002)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_002 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 38471320534322322563107592840044032000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 2 5 200000 (z_k10_n05_002 i)) (Z := z_k10_n05_002) (D := D_k10_n05_002) (t := plan_k10_n05_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_002 htracks
  exact hp.trans (price_k10_n05_002 hdet)

#print axioms rows_k10_n05_002

#print axioms normalized_k10_n05_002

#print axioms height_k10_n05_002

#print axioms evaluate_k10_n05_002

#print axioms chopped_k10_n05_002

#print axioms price_k10_n05_002

#print axioms sheet_k10_n05_002

def z_k10_n05_003 : intRows 5 := ![![29816,42546,42546,42546,42546],![29459,42546,42665,42665,42665],![30405,41600,42665,42665,42665],![30524,41600,42546,42665,42665],![30524,41600,42546,42546,42784]]

def a_k10_n05_003 : digs 5 := ![-7551000000000000,-7551000000000000,-7551000000000000,-7551000000000000,-7551000000000000]

def plan_k10_n05_003 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)))

theorem rows_k10_n05_003 : ∀ i, ∑ j, z_k10_n05_003 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_003 : normalized (scaleRows 200000 z_k10_n05_003) :=
  normalized_of_rows (by decide) rows_k10_n05_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_003 : a_k10_n05_003 = fun i => ExtD.bitHeight 10 18290559 2 5 200000 (z_k10_n05_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_003 : wideNumer (10^18) plan_k10_n05_003 200000 z_k10_n05_003 a_k10_n05_003 = some 37992495833925230697851686936804992000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_003 : Chopped (scaleRows 200000 z_k10_n05_003) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 2 5 200000 (z_k10_n05_003 i))) ((37992495833925230697851686936804992000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_003]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_003

theorem price_k10_n05_003 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_003)).det = (637664165600000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_003) * (normVol 4 * ((37992495833925230697851686936804992000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (2037403:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_003 hdet (by decide +kernel)

theorem sheet_k10_n05_003 (hf : FiniteKK 10 4) {D_k10_n05_003 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_003)
    (hasc : D_k10_n05_003 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_003, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_003)).det = (637664165600000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_003) ∩ D_k10_n05_003) ≤ (2037403:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_003 200000 z_k10_n05_003 (fun i => ExtD.bitHeight 10 18290559 2 5 200000 (z_k10_n05_003 i)) = some 37992495833925230697851686936804992000000000000000000000000 := by
    rw [←height_k10_n05_003]
    exact evaluate_k10_n05_003
  have htracks : tracks 10 D_k10_n05_003 (scaleRows 200000 z_k10_n05_003) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 2 5 200000 (z_k10_n05_003 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_003) (D := D_k10_n05_003)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_003 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 37992495833925230697851686936804992000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 2 5 200000 (z_k10_n05_003 i)) (Z := z_k10_n05_003) (D := D_k10_n05_003) (t := plan_k10_n05_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_003 htracks
  exact hp.trans (price_k10_n05_003 hdet)

#print axioms rows_k10_n05_003

#print axioms normalized_k10_n05_003

#print axioms height_k10_n05_003

#print axioms evaluate_k10_n05_003

#print axioms chopped_k10_n05_003

#print axioms price_k10_n05_003

#print axioms sheet_k10_n05_003

def z_k10_n05_004 : intRows 5 := ![![29816,42546,42546,42546,42546],![30405,41600,42665,42665,42665],![30762,41600,42546,42546,42546],![30524,41600,42546,42665,42665],![30524,41600,42546,42546,42784]]

def a_k10_n05_004 : digs 5 := ![-7551000000000000,-7551000000000000,-7551000000000000,-7551000000000000,-7551000000000000]

def plan_k10_n05_004 : MidPlan 5 3 := (.node 0 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 0 4 (.node 0 3 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k10_n05_004 : ∀ i, ∑ j, z_k10_n05_004 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_004 : normalized (scaleRows 200000 z_k10_n05_004) :=
  normalized_of_rows (by decide) rows_k10_n05_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_004 : a_k10_n05_004 = fun i => ExtD.bitHeight 10 18290559 2 5 200000 (z_k10_n05_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_004 : wideNumer (10^18) plan_k10_n05_004 200000 z_k10_n05_004 a_k10_n05_004 = some 37252687002478310780779616439865344000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_004 : Chopped (scaleRows 200000 z_k10_n05_004) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 2 5 200000 (z_k10_n05_004 i))) ((37252687002478310780779616439865344000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_004]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_004

theorem price_k10_n05_004 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_004)).det = (637664165600000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_004) * (normVol 4 * ((37252687002478310780779616439865344000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (1997730:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_004 hdet (by decide +kernel)

theorem sheet_k10_n05_004 (hf : FiniteKK 10 4) {D_k10_n05_004 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_004)
    (hasc : D_k10_n05_004 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_004, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_004)).det = (637664165600000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_004) ∩ D_k10_n05_004) ≤ (1997730:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_004 200000 z_k10_n05_004 (fun i => ExtD.bitHeight 10 18290559 2 5 200000 (z_k10_n05_004 i)) = some 37252687002478310780779616439865344000000000000000000000000 := by
    rw [←height_k10_n05_004]
    exact evaluate_k10_n05_004
  have htracks : tracks 10 D_k10_n05_004 (scaleRows 200000 z_k10_n05_004) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 2 5 200000 (z_k10_n05_004 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_004) (D := D_k10_n05_004)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_004 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 37252687002478310780779616439865344000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 2 5 200000 (z_k10_n05_004 i)) (Z := z_k10_n05_004) (D := D_k10_n05_004) (t := plan_k10_n05_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_004 htracks
  exact hp.trans (price_k10_n05_004 hdet)

#print axioms rows_k10_n05_004

#print axioms normalized_k10_n05_004

#print axioms height_k10_n05_004

#print axioms evaluate_k10_n05_004

#print axioms chopped_k10_n05_004

#print axioms price_k10_n05_004

#print axioms sheet_k10_n05_004

def z_k10_n05_005 : intRows 5 := ![![72005,72005,85330,85330,85330],![72362,72362,85092,85092,85092],![72124,72124,85092,85330,85330],![72124,72124,85092,85092,85568],![61048,83200,85092,85092,85568]]

def a_k10_n05_005 : digs 5 := ![-15102000000000000,-15102000000000000,-15102000000000000,-15102000000000000,-15102000000000000]

def plan_k10_n05_005 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k10_n05_005 : ∀ i, ∑ j, z_k10_n05_005 i j = 400000 := by
  decide +kernel

theorem normalized_k10_n05_005 : normalized (scaleRows 400000 z_k10_n05_005) :=
  normalized_of_rows (by decide) rows_k10_n05_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_005 : a_k10_n05_005 = fun i => ExtD.bitHeight 10 18290559 2 5 400000 (z_k10_n05_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_005 : wideNumer (10^18) plan_k10_n05_005 400000 z_k10_n05_005 a_k10_n05_005 = some 144325896763653680060020478545589760000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_005 : Chopped (scaleRows 400000 z_k10_n05_005) (scaleVec 2400000000000000 (fun i => ExtD.bitHeight 10 18290559 2 5 400000 (z_k10_n05_005 i))) ((144325896763653680060020478545589760000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000) := by
  rw [←height_k10_n05_005]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_005

theorem price_k10_n05_005 (hdet : (fullMatrix (scaleRows 400000 z_k10_n05_005)).det = (119454854937600000:ℤ) / (400000^5:ℤ)) :
    jac (scaleRows 400000 z_k10_n05_005) * (normVol 4 * ((144325896763653680060020478545589760000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000)) ≤
      (11327267:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_005 hdet (by decide +kernel)

theorem sheet_k10_n05_005 (hf : FiniteKK 10 4) {D_k10_n05_005 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_005)
    (hasc : D_k10_n05_005 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_005, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 400000 z_k10_n05_005)).det = (119454854937600000:ℤ) / (400000^5:ℤ)) :
    sheet 10 (shell (scaleRows 400000 z_k10_n05_005) ∩ D_k10_n05_005) ≤ (11327267:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_005 400000 z_k10_n05_005 (fun i => ExtD.bitHeight 10 18290559 2 5 400000 (z_k10_n05_005 i)) = some 144325896763653680060020478545589760000000000000000000000000 := by
    rw [←height_k10_n05_005]
    exact evaluate_k10_n05_005
  have htracks : tracks 10 D_k10_n05_005 (scaleRows 400000 z_k10_n05_005) (scaleVec 2400000000000000 (fun i => ExtD.bitHeight 10 18290559 2 5 400000 (z_k10_n05_005 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 400000) (Z := z_k10_n05_005) (D := D_k10_n05_005)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_005 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 400000) (e := 2400000000000000)
    (c := 144325896763653680060020478545589760000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 2 5 400000 (z_k10_n05_005 i)) (Z := z_k10_n05_005) (D := D_k10_n05_005) (t := plan_k10_n05_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_005 htracks
  exact hp.trans (price_k10_n05_005 hdet)

#print axioms rows_k10_n05_005

#print axioms normalized_k10_n05_005

#print axioms height_k10_n05_005

#print axioms evaluate_k10_n05_005

#print axioms chopped_k10_n05_005

#print axioms price_k10_n05_005

#print axioms sheet_k10_n05_005

def z_k10_n05_006 : intRows 5 := ![![72005,72005,85330,85330,85330],![72362,72362,85092,85092,85092],![72124,72124,85092,85330,85330],![61048,83200,85092,85330,85330],![61048,83200,85092,85092,85568]]

def a_k10_n05_006 : digs 5 := ![-15102000000000000,-15102000000000000,-15102000000000000,-15102000000000000,-15102000000000000]

def plan_k10_n05_006 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k10_n05_006 : ∀ i, ∑ j, z_k10_n05_006 i j = 400000 := by
  decide +kernel

theorem normalized_k10_n05_006 : normalized (scaleRows 400000 z_k10_n05_006) :=
  normalized_of_rows (by decide) rows_k10_n05_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_006 : a_k10_n05_006 = fun i => ExtD.bitHeight 10 18290559 2 5 400000 (z_k10_n05_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_006 : wideNumer (10^18) plan_k10_n05_006 400000 z_k10_n05_006 a_k10_n05_006 = some 144879229496733998147752386262828032000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_006 : Chopped (scaleRows 400000 z_k10_n05_006) (scaleVec 2400000000000000 (fun i => ExtD.bitHeight 10 18290559 2 5 400000 (z_k10_n05_006 i))) ((144879229496733998147752386262828032000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000) := by
  rw [←height_k10_n05_006]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_006

theorem price_k10_n05_006 (hdet : (fullMatrix (scaleRows 400000 z_k10_n05_006)).det = (-119454854937600000:ℤ) / (400000^5:ℤ)) :
    jac (scaleRows 400000 z_k10_n05_006) * (normVol 4 * ((144879229496733998147752386262828032000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000)) ≤
      (11370695:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_006 hdet (by decide +kernel)

theorem sheet_k10_n05_006 (hf : FiniteKK 10 4) {D_k10_n05_006 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_006)
    (hasc : D_k10_n05_006 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_006, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 400000 z_k10_n05_006)).det = (-119454854937600000:ℤ) / (400000^5:ℤ)) :
    sheet 10 (shell (scaleRows 400000 z_k10_n05_006) ∩ D_k10_n05_006) ≤ (11370695:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_006 400000 z_k10_n05_006 (fun i => ExtD.bitHeight 10 18290559 2 5 400000 (z_k10_n05_006 i)) = some 144879229496733998147752386262828032000000000000000000000000 := by
    rw [←height_k10_n05_006]
    exact evaluate_k10_n05_006
  have htracks : tracks 10 D_k10_n05_006 (scaleRows 400000 z_k10_n05_006) (scaleVec 2400000000000000 (fun i => ExtD.bitHeight 10 18290559 2 5 400000 (z_k10_n05_006 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 400000) (Z := z_k10_n05_006) (D := D_k10_n05_006)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_006 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 400000) (e := 2400000000000000)
    (c := 144879229496733998147752386262828032000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 2 5 400000 (z_k10_n05_006 i)) (Z := z_k10_n05_006) (D := D_k10_n05_006) (t := plan_k10_n05_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_006 htracks
  exact hp.trans (price_k10_n05_006 hdet)

#print axioms rows_k10_n05_006

#print axioms normalized_k10_n05_006

#print axioms height_k10_n05_006

#print axioms evaluate_k10_n05_006

#print axioms chopped_k10_n05_006

#print axioms price_k10_n05_006

#print axioms sheet_k10_n05_006

def z_k10_n05_007 : intRows 5 := ![![72005,72005,85330,85330,85330],![72362,72362,85092,85092,85092],![61524,83200,85092,85092,85092],![61048,83200,85092,85330,85330],![61048,83200,85092,85092,85568]]

def a_k10_n05_007 : digs 5 := ![-15102000000000000,-15102000000000000,-15102000000000000,-15102000000000000,-15102000000000000]

def plan_k10_n05_007 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k10_n05_007 : ∀ i, ∑ j, z_k10_n05_007 i j = 400000 := by
  decide +kernel

theorem normalized_k10_n05_007 : normalized (scaleRows 400000 z_k10_n05_007) :=
  normalized_of_rows (by decide) rows_k10_n05_007

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_007 : a_k10_n05_007 = fun i => ExtD.bitHeight 10 18290559 2 5 400000 (z_k10_n05_007 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_007 : wideNumer (10^18) plan_k10_n05_007 400000 z_k10_n05_007 a_k10_n05_007 = some 145062255331207616535450989380283904000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_007 : Chopped (scaleRows 400000 z_k10_n05_007) (scaleVec 2400000000000000 (fun i => ExtD.bitHeight 10 18290559 2 5 400000 (z_k10_n05_007 i))) ((145062255331207616535450989380283904000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000) := by
  rw [←height_k10_n05_007]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_007

theorem price_k10_n05_007 (hdet : (fullMatrix (scaleRows 400000 z_k10_n05_007)).det = (116888020748800000:ℤ) / (400000^5:ℤ)) :
    jac (scaleRows 400000 z_k10_n05_007) * (normVol 4 * ((145062255331207616535450989380283904000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000)) ≤
      (11140419:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_007 hdet (by decide +kernel)

theorem sheet_k10_n05_007 (hf : FiniteKK 10 4) {D_k10_n05_007 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_007)
    (hasc : D_k10_n05_007 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_007, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 400000 z_k10_n05_007)).det = (116888020748800000:ℤ) / (400000^5:ℤ)) :
    sheet 10 (shell (scaleRows 400000 z_k10_n05_007) ∩ D_k10_n05_007) ≤ (11140419:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_007 400000 z_k10_n05_007 (fun i => ExtD.bitHeight 10 18290559 2 5 400000 (z_k10_n05_007 i)) = some 145062255331207616535450989380283904000000000000000000000000 := by
    rw [←height_k10_n05_007]
    exact evaluate_k10_n05_007
  have htracks : tracks 10 D_k10_n05_007 (scaleRows 400000 z_k10_n05_007) (scaleVec 2400000000000000 (fun i => ExtD.bitHeight 10 18290559 2 5 400000 (z_k10_n05_007 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 400000) (Z := z_k10_n05_007) (D := D_k10_n05_007)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_007 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 400000) (e := 2400000000000000)
    (c := 145062255331207616535450989380283904000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 2 5 400000 (z_k10_n05_007 i)) (Z := z_k10_n05_007) (D := D_k10_n05_007) (t := plan_k10_n05_007)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_007 htracks
  exact hp.trans (price_k10_n05_007 hdet)

#print axioms rows_k10_n05_007

#print axioms normalized_k10_n05_007

#print axioms height_k10_n05_007

#print axioms evaluate_k10_n05_007

#print axioms chopped_k10_n05_007

#print axioms price_k10_n05_007

#print axioms sheet_k10_n05_007

def z_k10_n05_008 : intRows 5 := ![![72005,72005,85330,85330,85330],![60810,83200,85330,85330,85330],![61524,83200,85092,85092,85092],![61048,83200,85092,85330,85330],![61048,83200,85092,85092,85568]]

def a_k10_n05_008 : digs 5 := ![-15102000000000000,-15102000000000000,-15102000000000000,-15102000000000000,-15102000000000000]

def plan_k10_n05_008 : MidPlan 5 3 := (.node 0 1 (.node 0 1 (.node 0 1 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 0 4 (.node 0 3 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k10_n05_008 : ∀ i, ∑ j, z_k10_n05_008 i j = 400000 := by
  decide +kernel

theorem normalized_k10_n05_008 : normalized (scaleRows 400000 z_k10_n05_008) :=
  normalized_of_rows (by decide) rows_k10_n05_008

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_008 : a_k10_n05_008 = fun i => ExtD.bitHeight 10 18290559 2 5 400000 (z_k10_n05_008 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_008 : wideNumer (10^18) plan_k10_n05_008 400000 z_k10_n05_008 a_k10_n05_008 = some 146627873748033778120806462852306432000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_008 : Chopped (scaleRows 400000 z_k10_n05_008) (scaleVec 2400000000000000 (fun i => ExtD.bitHeight 10 18290559 2 5 400000 (z_k10_n05_008 i))) ((146627873748033778120806462852306432000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000) := by
  rw [←height_k10_n05_008]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_008

theorem price_k10_n05_008 (hdet : (fullMatrix (scaleRows 400000 z_k10_n05_008)).det = (-120738272032000000:ℤ) / (400000^5:ℤ)) :
    jac (scaleRows 400000 z_k10_n05_008) * (normVol 4 * ((146627873748033778120806462852306432000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000)) ≤
      (11631576:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_008 hdet (by decide +kernel)

theorem sheet_k10_n05_008 (hf : FiniteKK 10 4) {D_k10_n05_008 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_008)
    (hasc : D_k10_n05_008 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_008, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 400000 z_k10_n05_008)).det = (-120738272032000000:ℤ) / (400000^5:ℤ)) :
    sheet 10 (shell (scaleRows 400000 z_k10_n05_008) ∩ D_k10_n05_008) ≤ (11631576:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_008 400000 z_k10_n05_008 (fun i => ExtD.bitHeight 10 18290559 2 5 400000 (z_k10_n05_008 i)) = some 146627873748033778120806462852306432000000000000000000000000 := by
    rw [←height_k10_n05_008]
    exact evaluate_k10_n05_008
  have htracks : tracks 10 D_k10_n05_008 (scaleRows 400000 z_k10_n05_008) (scaleVec 2400000000000000 (fun i => ExtD.bitHeight 10 18290559 2 5 400000 (z_k10_n05_008 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 400000) (Z := z_k10_n05_008) (D := D_k10_n05_008)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_008 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 400000) (e := 2400000000000000)
    (c := 146627873748033778120806462852306432000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 2 5 400000 (z_k10_n05_008 i)) (Z := z_k10_n05_008) (D := D_k10_n05_008) (t := plan_k10_n05_008)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_008 htracks
  exact hp.trans (price_k10_n05_008 hdet)

#print axioms rows_k10_n05_008

#print axioms normalized_k10_n05_008

#print axioms height_k10_n05_008

#print axioms evaluate_k10_n05_008

#print axioms chopped_k10_n05_008

#print axioms price_k10_n05_008

#print axioms sheet_k10_n05_008

def z_k10_n05_009 : intRows 5 := ![![29816,42546,42546,42546,42546],![29578,42546,42546,42665,42665],![29578,42546,42546,42546,42784],![30524,41600,42546,42546,42784],![31470,41600,41600,42546,42784]]

def a_k10_n05_009 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_009 : MidPlan 5 3 := (.node 1 4 (.node 2 4 (.node 0 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k10_n05_009 : ∀ i, ∑ j, z_k10_n05_009 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_009 : normalized (scaleRows 200000 z_k10_n05_009) :=
  normalized_of_rows (by decide) rows_k10_n05_009

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_009 : a_k10_n05_009 = fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_009 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_009 : wideNumer (10^18) plan_k10_n05_009 200000 z_k10_n05_009 a_k10_n05_009 = some 92378903757206586662963989339016832000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_009 : Chopped (scaleRows 200000 z_k10_n05_009) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_009 i))) ((92378903757206586662963989339016832000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_009]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_009

theorem price_k10_n05_009 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_009)).det = (5069162190400000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_009) * (normVol 4 * ((92378903757206586662963989339016832000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (39381842:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_009 hdet (by decide +kernel)

theorem sheet_k10_n05_009 (hf : FiniteKK 10 4) {D_k10_n05_009 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_009)
    (hasc : D_k10_n05_009 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_009, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_009)).det = (5069162190400000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_009) ∩ D_k10_n05_009) ≤ (39381842:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_009 200000 z_k10_n05_009 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_009 i)) = some 92378903757206586662963989339016832000000000000000000000000 := by
    rw [←height_k10_n05_009]
    exact evaluate_k10_n05_009
  have htracks : tracks 10 D_k10_n05_009 (scaleRows 200000 z_k10_n05_009) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_009 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_009) (D := D_k10_n05_009)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_009 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 92378903757206586662963989339016832000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_009 i)) (Z := z_k10_n05_009) (D := D_k10_n05_009) (t := plan_k10_n05_009)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_009 htracks
  exact hp.trans (price_k10_n05_009 hdet)

#print axioms rows_k10_n05_009

#print axioms normalized_k10_n05_009

#print axioms height_k10_n05_009

#print axioms evaluate_k10_n05_009

#print axioms chopped_k10_n05_009

#print axioms price_k10_n05_009

#print axioms sheet_k10_n05_009

def z_k10_n05_010 : intRows 5 := ![![29816,42546,42546,42546,42546],![29578,42546,42546,42665,42665],![31470,41600,41600,42665,42665],![30524,41600,42546,42665,42665],![30524,41600,42546,42546,42784]]

def a_k10_n05_010 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_010 : MidPlan 5 3 := (.node 1 2 (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)))

theorem rows_k10_n05_010 : ∀ i, ∑ j, z_k10_n05_010 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_010 : normalized (scaleRows 200000 z_k10_n05_010) :=
  normalized_of_rows (by decide) rows_k10_n05_010

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_010 : a_k10_n05_010 = fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_010 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_010 : wideNumer (10^18) plan_k10_n05_010 200000 z_k10_n05_010 a_k10_n05_010 = some 91066044788961095878063736597139456000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_010 : Chopped (scaleRows 200000 z_k10_n05_010) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_010 i))) ((91066044788961095878063736597139456000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_010]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_010

theorem price_k10_n05_010 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_010)).det = (-5069162190400000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_010) * (normVol 4 * ((91066044788961095878063736597139456000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (38822160:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_010 hdet (by decide +kernel)

theorem sheet_k10_n05_010 (hf : FiniteKK 10 4) {D_k10_n05_010 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_010)
    (hasc : D_k10_n05_010 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_010, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_010)).det = (-5069162190400000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_010) ∩ D_k10_n05_010) ≤ (38822160:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_010 200000 z_k10_n05_010 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_010 i)) = some 91066044788961095878063736597139456000000000000000000000000 := by
    rw [←height_k10_n05_010]
    exact evaluate_k10_n05_010
  have htracks : tracks 10 D_k10_n05_010 (scaleRows 200000 z_k10_n05_010) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_010 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_010) (D := D_k10_n05_010)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_010 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 91066044788961095878063736597139456000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_010 i)) (Z := z_k10_n05_010) (D := D_k10_n05_010) (t := plan_k10_n05_010)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_010 htracks
  exact hp.trans (price_k10_n05_010 hdet)

#print axioms rows_k10_n05_010

#print axioms normalized_k10_n05_010

#print axioms height_k10_n05_010

#print axioms evaluate_k10_n05_010

#print axioms chopped_k10_n05_010

#print axioms price_k10_n05_010

#print axioms sheet_k10_n05_010

def z_k10_n05_011 : intRows 5 := ![![29816,42546,42546,42546,42546],![29578,42546,42546,42665,42665],![31470,41600,41600,42665,42665],![30524,41600,42546,42546,42784],![31470,41600,41600,42546,42784]]

def a_k10_n05_011 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_011 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)))

theorem rows_k10_n05_011 : ∀ i, ∑ j, z_k10_n05_011 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_011 : normalized (scaleRows 200000 z_k10_n05_011) :=
  normalized_of_rows (by decide) rows_k10_n05_011

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_011 : a_k10_n05_011 = fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_011 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_011 : wideNumer (10^18) plan_k10_n05_011 200000 z_k10_n05_011 a_k10_n05_011 = some 89823481184841473090832208947537408000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_011 : Chopped (scaleRows 200000 z_k10_n05_011) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_011 i))) ((89823481184841473090832208947537408000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_011]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_011

theorem price_k10_n05_011 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_011)).det = (-5069162190400000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_011) * (normVol 4 * ((89823481184841473090832208947537408000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (38292446:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_011 hdet (by decide +kernel)

theorem sheet_k10_n05_011 (hf : FiniteKK 10 4) {D_k10_n05_011 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_011)
    (hasc : D_k10_n05_011 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_011, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_011)).det = (-5069162190400000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_011) ∩ D_k10_n05_011) ≤ (38292446:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_011 200000 z_k10_n05_011 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_011 i)) = some 89823481184841473090832208947537408000000000000000000000000 := by
    rw [←height_k10_n05_011]
    exact evaluate_k10_n05_011
  have htracks : tracks 10 D_k10_n05_011 (scaleRows 200000 z_k10_n05_011) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_011 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_011) (D := D_k10_n05_011)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_011 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 89823481184841473090832208947537408000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_011 i)) (Z := z_k10_n05_011) (D := D_k10_n05_011) (t := plan_k10_n05_011)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_011 htracks
  exact hp.trans (price_k10_n05_011 hdet)

#print axioms rows_k10_n05_011

#print axioms normalized_k10_n05_011

#print axioms height_k10_n05_011

#print axioms evaluate_k10_n05_011

#print axioms chopped_k10_n05_011

#print axioms price_k10_n05_011

#print axioms sheet_k10_n05_011

def z_k10_n05_012 : intRows 5 := ![![29816,42546,42546,42546,42546],![31470,41600,41600,42665,42665],![30762,41600,42546,42546,42546],![30524,41600,42546,42665,42665],![30524,41600,42546,42546,42784]]

def a_k10_n05_012 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_012 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k10_n05_012 : ∀ i, ∑ j, z_k10_n05_012 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_012 : normalized (scaleRows 200000 z_k10_n05_012) :=
  normalized_of_rows (by decide) rows_k10_n05_012

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_012 : a_k10_n05_012 = fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_012 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_012 : wideNumer (10^18) plan_k10_n05_012 200000 z_k10_n05_012 a_k10_n05_012 = some 89460957651566447972061700601245056000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_012 : Chopped (scaleRows 200000 z_k10_n05_012) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_012 i))) ((89460957651566447972061700601245056000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_012]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_012

theorem price_k10_n05_012 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_012)).det = (-5069162190400000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_012) * (normVol 4 * ((89460957651566447972061700601245056000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (38137899:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_012 hdet (by decide +kernel)

theorem sheet_k10_n05_012 (hf : FiniteKK 10 4) {D_k10_n05_012 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_012)
    (hasc : D_k10_n05_012 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_012, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_012)).det = (-5069162190400000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_012) ∩ D_k10_n05_012) ≤ (38137899:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_012 200000 z_k10_n05_012 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_012 i)) = some 89460957651566447972061700601245056000000000000000000000000 := by
    rw [←height_k10_n05_012]
    exact evaluate_k10_n05_012
  have htracks : tracks 10 D_k10_n05_012 (scaleRows 200000 z_k10_n05_012) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_012 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_012) (D := D_k10_n05_012)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_012 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 89460957651566447972061700601245056000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_012 i)) (Z := z_k10_n05_012) (D := D_k10_n05_012) (t := plan_k10_n05_012)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_012 htracks
  exact hp.trans (price_k10_n05_012 hdet)

#print axioms rows_k10_n05_012

#print axioms normalized_k10_n05_012

#print axioms height_k10_n05_012

#print axioms evaluate_k10_n05_012

#print axioms chopped_k10_n05_012

#print axioms price_k10_n05_012

#print axioms sheet_k10_n05_012

def z_k10_n05_013 : intRows 5 := ![![29816,42546,42546,42546,42546],![31470,41600,41600,42665,42665],![30762,41600,42546,42546,42546],![30524,41600,42546,42546,42784],![31470,41600,41600,42546,42784]]

def a_k10_n05_013 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_013 : MidPlan 5 3 := (.node 0 4 (.node 1 3 (.node 3 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k10_n05_013 : ∀ i, ∑ j, z_k10_n05_013 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_013 : normalized (scaleRows 200000 z_k10_n05_013) :=
  normalized_of_rows (by decide) rows_k10_n05_013

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_013 : a_k10_n05_013 = fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_013 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_013 : wideNumer (10^18) plan_k10_n05_013 200000 z_k10_n05_013 a_k10_n05_013 = some 88240024015065389076035642183044224000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_013 : Chopped (scaleRows 200000 z_k10_n05_013) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_013 i))) ((88240024015065389076035642183044224000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_013]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_013

theorem price_k10_n05_013 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_013)).det = (-5069162190400000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_013) * (normVol 4 * ((88240024015065389076035642183044224000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (37617406:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_013 hdet (by decide +kernel)

theorem sheet_k10_n05_013 (hf : FiniteKK 10 4) {D_k10_n05_013 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_013)
    (hasc : D_k10_n05_013 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_013, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_013)).det = (-5069162190400000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_013) ∩ D_k10_n05_013) ≤ (37617406:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_013 200000 z_k10_n05_013 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_013 i)) = some 88240024015065389076035642183044224000000000000000000000000 := by
    rw [←height_k10_n05_013]
    exact evaluate_k10_n05_013
  have htracks : tracks 10 D_k10_n05_013 (scaleRows 200000 z_k10_n05_013) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_013 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_013) (D := D_k10_n05_013)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_013 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 88240024015065389076035642183044224000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_013 i)) (Z := z_k10_n05_013) (D := D_k10_n05_013) (t := plan_k10_n05_013)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_013 htracks
  exact hp.trans (price_k10_n05_013 hdet)

#print axioms rows_k10_n05_013

#print axioms normalized_k10_n05_013

#print axioms height_k10_n05_013

#print axioms evaluate_k10_n05_013

#print axioms chopped_k10_n05_013

#print axioms price_k10_n05_013

#print axioms sheet_k10_n05_013

def z_k10_n05_014 : intRows 5 := ![![29816,42546,42546,42546,42546],![31470,41600,41600,42665,42665],![30762,41600,42546,42546,42546],![31708,41600,41600,42546,42546],![31470,41600,41600,42546,42784]]

def a_k10_n05_014 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_014 : MidPlan 5 3 := (.node 0 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k10_n05_014 : ∀ i, ∑ j, z_k10_n05_014 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_014 : normalized (scaleRows 200000 z_k10_n05_014) :=
  normalized_of_rows (by decide) rows_k10_n05_014

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_014 : a_k10_n05_014 = fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_014 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_014 : wideNumer (10^18) plan_k10_n05_014 200000 z_k10_n05_014 a_k10_n05_014 = some 86741479884553755073118387907275520000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_014 : Chopped (scaleRows 200000 z_k10_n05_014) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_014 i))) ((86741479884553755073118387907275520000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_014]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_014

theorem price_k10_n05_014 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_014)).det = (5069162190400000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_014) * (normVol 4 * ((86741479884553755073118387907275520000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (36978565:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_014 hdet (by decide +kernel)

theorem sheet_k10_n05_014 (hf : FiniteKK 10 4) {D_k10_n05_014 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_014)
    (hasc : D_k10_n05_014 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_014, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_014)).det = (5069162190400000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_014) ∩ D_k10_n05_014) ≤ (36978565:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_014 200000 z_k10_n05_014 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_014 i)) = some 86741479884553755073118387907275520000000000000000000000000 := by
    rw [←height_k10_n05_014]
    exact evaluate_k10_n05_014
  have htracks : tracks 10 D_k10_n05_014 (scaleRows 200000 z_k10_n05_014) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_014 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_014) (D := D_k10_n05_014)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_014 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 86741479884553755073118387907275520000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_014 i)) (Z := z_k10_n05_014) (D := D_k10_n05_014) (t := plan_k10_n05_014)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_014 htracks
  exact hp.trans (price_k10_n05_014 hdet)

#print axioms rows_k10_n05_014

#print axioms normalized_k10_n05_014

#print axioms height_k10_n05_014

#print axioms evaluate_k10_n05_014

#print axioms chopped_k10_n05_014

#print axioms price_k10_n05_014

#print axioms sheet_k10_n05_014

def z_k10_n05_015 : intRows 5 := ![![36181,36181,42546,42546,42546],![31470,41600,41600,42665,42665],![30762,41600,42546,42546,42546],![30524,41600,42546,42665,42665],![30524,41600,42546,42546,42784]]

def a_k10_n05_015 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_015 : MidPlan 5 3 := (.node 0 4 (.node 0 3 (.node 0 4 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k10_n05_015 : ∀ i, ∑ j, z_k10_n05_015 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_015 : normalized (scaleRows 200000 z_k10_n05_015) :=
  normalized_of_rows (by decide) rows_k10_n05_015

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_015 : a_k10_n05_015 = fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_015 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_015 : wideNumer (10^18) plan_k10_n05_015 200000 z_k10_n05_015 a_k10_n05_015 = some 87625406529440181028678633993224576000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_015 : Chopped (scaleRows 200000 z_k10_n05_015) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_015 i))) ((87625406529440181028678633993224576000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_015]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_015

theorem price_k10_n05_015 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_015)).det = (29037832885600000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_015) * (normVol 4 * ((87625406529440181028678633993224576000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (213983990:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_015 hdet (by decide +kernel)

theorem sheet_k10_n05_015 (hf : FiniteKK 10 4) {D_k10_n05_015 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_015)
    (hasc : D_k10_n05_015 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_015, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_015)).det = (29037832885600000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_015) ∩ D_k10_n05_015) ≤ (213983990:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_015 200000 z_k10_n05_015 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_015 i)) = some 87625406529440181028678633993224576000000000000000000000000 := by
    rw [←height_k10_n05_015]
    exact evaluate_k10_n05_015
  have htracks : tracks 10 D_k10_n05_015 (scaleRows 200000 z_k10_n05_015) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_015 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_015) (D := D_k10_n05_015)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_015 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 87625406529440181028678633993224576000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_015 i)) (Z := z_k10_n05_015) (D := D_k10_n05_015) (t := plan_k10_n05_015)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_015 htracks
  exact hp.trans (price_k10_n05_015 hdet)

#print axioms rows_k10_n05_015

#print axioms normalized_k10_n05_015

#print axioms height_k10_n05_015

#print axioms evaluate_k10_n05_015

#print axioms chopped_k10_n05_015

#print axioms price_k10_n05_015

#print axioms sheet_k10_n05_015

def z_k10_n05_016 : intRows 5 := ![![36181,36181,42546,42546,42546],![31470,41600,41600,42665,42665],![30762,41600,42546,42546,42546],![30524,41600,42546,42546,42784],![31470,41600,41600,42546,42784]]

def a_k10_n05_016 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_016 : MidPlan 5 3 := (.node 0 3 (.node 0 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 0 2 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k10_n05_016 : ∀ i, ∑ j, z_k10_n05_016 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_016 : normalized (scaleRows 200000 z_k10_n05_016) :=
  normalized_of_rows (by decide) rows_k10_n05_016

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_016 : a_k10_n05_016 = fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_016 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_016 : wideNumer (10^18) plan_k10_n05_016 200000 z_k10_n05_016 a_k10_n05_016 = some 86440362295121156683479146047931520000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_016 : Chopped (scaleRows 200000 z_k10_n05_016) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_016 i))) ((86440362295121156683479146047931520000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_016]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_016

theorem price_k10_n05_016 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_016)).det = (29037832885600000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_016) * (normVol 4 * ((86440362295121156683479146047931520000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (211090075:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_016 hdet (by decide +kernel)

theorem sheet_k10_n05_016 (hf : FiniteKK 10 4) {D_k10_n05_016 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_016)
    (hasc : D_k10_n05_016 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_016, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_016)).det = (29037832885600000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_016) ∩ D_k10_n05_016) ≤ (211090075:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_016 200000 z_k10_n05_016 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_016 i)) = some 86440362295121156683479146047931520000000000000000000000000 := by
    rw [←height_k10_n05_016]
    exact evaluate_k10_n05_016
  have htracks : tracks 10 D_k10_n05_016 (scaleRows 200000 z_k10_n05_016) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_016 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_016) (D := D_k10_n05_016)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_016 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 86440362295121156683479146047931520000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_016 i)) (Z := z_k10_n05_016) (D := D_k10_n05_016) (t := plan_k10_n05_016)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_016 htracks
  exact hp.trans (price_k10_n05_016 hdet)

#print axioms rows_k10_n05_016

#print axioms normalized_k10_n05_016

#print axioms height_k10_n05_016

#print axioms evaluate_k10_n05_016

#print axioms chopped_k10_n05_016

#print axioms price_k10_n05_016

#print axioms sheet_k10_n05_016

def z_k10_n05_017 : intRows 5 := ![![36181,36181,42546,42546,42546],![31470,41600,41600,42665,42665],![30762,41600,42546,42546,42546],![31708,41600,41600,42546,42546],![31470,41600,41600,42546,42784]]

def a_k10_n05_017 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_017 : MidPlan 5 3 := (.node 0 2 (.node 0 2 (.node 0 2 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 0 4 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k10_n05_017 : ∀ i, ∑ j, z_k10_n05_017 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_017 : normalized (scaleRows 200000 z_k10_n05_017) :=
  normalized_of_rows (by decide) rows_k10_n05_017

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_017 : a_k10_n05_017 = fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_017 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_017 : wideNumer (10^18) plan_k10_n05_017 200000 z_k10_n05_017 a_k10_n05_017 = some 84982192221301957137642228243069696000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_017 : Chopped (scaleRows 200000 z_k10_n05_017) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_017 i))) ((84982192221301957137642228243069696000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_017]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_017

theorem price_k10_n05_017 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_017)).det = (-29037832885600000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_017) * (normVol 4 * ((84982192221301957137642228243069696000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (207529177:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_017 hdet (by decide +kernel)

theorem sheet_k10_n05_017 (hf : FiniteKK 10 4) {D_k10_n05_017 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_017)
    (hasc : D_k10_n05_017 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_017, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_017)).det = (-29037832885600000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_017) ∩ D_k10_n05_017) ≤ (207529177:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_017 200000 z_k10_n05_017 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_017 i)) = some 84982192221301957137642228243069696000000000000000000000000 := by
    rw [←height_k10_n05_017]
    exact evaluate_k10_n05_017
  have htracks : tracks 10 D_k10_n05_017 (scaleRows 200000 z_k10_n05_017) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_017 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_017) (D := D_k10_n05_017)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_017 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 84982192221301957137642228243069696000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_017 i)) (Z := z_k10_n05_017) (D := D_k10_n05_017) (t := plan_k10_n05_017)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_017 htracks
  exact hp.trans (price_k10_n05_017 hdet)

#print axioms rows_k10_n05_017

#print axioms normalized_k10_n05_017

#print axioms height_k10_n05_017

#print axioms evaluate_k10_n05_017

#print axioms chopped_k10_n05_017

#print axioms price_k10_n05_017

#print axioms sheet_k10_n05_017

def z_k10_n05_018 : intRows 5 := ![![36181,36181,42546,42546,42546],![36062,36062,42546,42665,42665],![31470,41600,41600,42665,42665],![30524,41600,42546,42665,42665],![30524,41600,42546,42546,42784]]

def a_k10_n05_018 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_018 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 0 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 1 2 .leaf .leaf)))

theorem rows_k10_n05_018 : ∀ i, ∑ j, z_k10_n05_018 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_018 : normalized (scaleRows 200000 z_k10_n05_018) :=
  normalized_of_rows (by decide) rows_k10_n05_018

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_018 : a_k10_n05_018 = fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_018 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_018 : wideNumer (10^18) plan_k10_n05_018 200000 z_k10_n05_018 a_k10_n05_018 = some 87432509316590940761245766013655680000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_018 : Chopped (scaleRows 200000 z_k10_n05_018) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_018 i))) ((87432509316590940761245766013655680000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_018]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_018

theorem price_k10_n05_018 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_018)).det = (29675497051200000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_018) * (normVol 4 * ((87432509316590940761245766013655680000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (218201624:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_018 hdet (by decide +kernel)

theorem sheet_k10_n05_018 (hf : FiniteKK 10 4) {D_k10_n05_018 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_018)
    (hasc : D_k10_n05_018 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_018, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_018)).det = (29675497051200000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_018) ∩ D_k10_n05_018) ≤ (218201624:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_018 200000 z_k10_n05_018 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_018 i)) = some 87432509316590940761245766013655680000000000000000000000000 := by
    rw [←height_k10_n05_018]
    exact evaluate_k10_n05_018
  have htracks : tracks 10 D_k10_n05_018 (scaleRows 200000 z_k10_n05_018) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_018 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_018) (D := D_k10_n05_018)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_018 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 87432509316590940761245766013655680000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_018 i)) (Z := z_k10_n05_018) (D := D_k10_n05_018) (t := plan_k10_n05_018)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_018 htracks
  exact hp.trans (price_k10_n05_018 hdet)

#print axioms rows_k10_n05_018

#print axioms normalized_k10_n05_018

#print axioms height_k10_n05_018

#print axioms evaluate_k10_n05_018

#print axioms chopped_k10_n05_018

#print axioms price_k10_n05_018

#print axioms sheet_k10_n05_018

def z_k10_n05_019 : intRows 5 := ![![36181,36181,42546,42546,42546],![36062,36062,42546,42665,42665],![31470,41600,41600,42665,42665],![30524,41600,42546,42546,42784],![31470,41600,41600,42546,42784]]

def a_k10_n05_019 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_019 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 2 .leaf .leaf)))

theorem rows_k10_n05_019 : ∀ i, ∑ j, z_k10_n05_019 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_019 : normalized (scaleRows 200000 z_k10_n05_019) :=
  normalized_of_rows (by decide) rows_k10_n05_019

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_019 : a_k10_n05_019 = fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_019 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_019 : wideNumer (10^18) plan_k10_n05_019 200000 z_k10_n05_019 a_k10_n05_019 = some 86255277071247658064159295515918208000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_019 : Chopped (scaleRows 200000 z_k10_n05_019) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_019 i))) ((86255277071247658064159295515918208000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_019]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_019

theorem price_k10_n05_019 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_019)).det = (29675497051200000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_019) * (normVol 4 * ((86255277071247658064159295515918208000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (215263655:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_019 hdet (by decide +kernel)

theorem sheet_k10_n05_019 (hf : FiniteKK 10 4) {D_k10_n05_019 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_019)
    (hasc : D_k10_n05_019 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_019, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_019)).det = (29675497051200000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_019) ∩ D_k10_n05_019) ≤ (215263655:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_019 200000 z_k10_n05_019 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_019 i)) = some 86255277071247658064159295515918208000000000000000000000000 := by
    rw [←height_k10_n05_019]
    exact evaluate_k10_n05_019
  have htracks : tracks 10 D_k10_n05_019 (scaleRows 200000 z_k10_n05_019) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_019 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_019) (D := D_k10_n05_019)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_019 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 86255277071247658064159295515918208000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_019 i)) (Z := z_k10_n05_019) (D := D_k10_n05_019) (t := plan_k10_n05_019)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_019 htracks
  exact hp.trans (price_k10_n05_019 hdet)

#print axioms rows_k10_n05_019

#print axioms normalized_k10_n05_019

#print axioms height_k10_n05_019

#print axioms evaluate_k10_n05_019

#print axioms chopped_k10_n05_019

#print axioms price_k10_n05_019

#print axioms sheet_k10_n05_019

def z_k10_n05_020 : intRows 5 := ![![36181,36181,42546,42546,42546],![36062,36062,42546,42665,42665],![36062,36062,42546,42546,42784],![30524,41600,42546,42546,42784],![31470,41600,41600,42546,42784]]

def a_k10_n05_020 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_020 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k10_n05_020 : ∀ i, ∑ j, z_k10_n05_020 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_020 : normalized (scaleRows 200000 z_k10_n05_020) :=
  normalized_of_rows (by decide) rows_k10_n05_020

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_020 : a_k10_n05_020 = fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_020 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_020 : wideNumer (10^18) plan_k10_n05_020 200000 z_k10_n05_020 a_k10_n05_020 = some 87021188212170833527362611116429440000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_020 : Chopped (scaleRows 200000 z_k10_n05_020) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_020 i))) ((87021188212170833527362611116429440000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_020]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_020

theorem price_k10_n05_020 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_020)).det = (-29675497051200000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_020) * (normVol 4 * ((87021188212170833527362611116429440000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (217175107:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_020 hdet (by decide +kernel)

theorem sheet_k10_n05_020 (hf : FiniteKK 10 4) {D_k10_n05_020 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_020)
    (hasc : D_k10_n05_020 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_020, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_020)).det = (-29675497051200000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_020) ∩ D_k10_n05_020) ≤ (217175107:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_020 200000 z_k10_n05_020 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_020 i)) = some 87021188212170833527362611116429440000000000000000000000000 := by
    rw [←height_k10_n05_020]
    exact evaluate_k10_n05_020
  have htracks : tracks 10 D_k10_n05_020 (scaleRows 200000 z_k10_n05_020) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_020 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_020) (D := D_k10_n05_020)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_020 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 87021188212170833527362611116429440000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_020 i)) (Z := z_k10_n05_020) (D := D_k10_n05_020) (t := plan_k10_n05_020)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_020 htracks
  exact hp.trans (price_k10_n05_020 hdet)

#print axioms rows_k10_n05_020

#print axioms normalized_k10_n05_020

#print axioms height_k10_n05_020

#print axioms evaluate_k10_n05_020

#print axioms chopped_k10_n05_020

#print axioms price_k10_n05_020

#print axioms sheet_k10_n05_020

def z_k10_n05_021 : intRows 5 := ![![36181,36181,42546,42546,42546],![36062,36062,42546,42665,42665],![36062,36062,42546,42546,42784],![31470,41600,41600,42546,42784],![36535,36535,41600,42546,42784]]

def a_k10_n05_021 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_021 : MidPlan 5 3 := (.node 1 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 3 (.node 2 3 .leaf .leaf) (.node 3 4 .leaf .leaf)))

theorem rows_k10_n05_021 : ∀ i, ∑ j, z_k10_n05_021 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_021 : normalized (scaleRows 200000 z_k10_n05_021) :=
  normalized_of_rows (by decide) rows_k10_n05_021

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_021 : a_k10_n05_021 = fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_021 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_021 : wideNumer (10^18) plan_k10_n05_021 200000 z_k10_n05_021 a_k10_n05_021 = some 85605001787022501052958429975375232000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_021 : Chopped (scaleRows 200000 z_k10_n05_021) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_021 i))) ((85605001787022501052958429975375232000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_021]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_021

theorem price_k10_n05_021 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_021)).det = (-27140915956000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_021) * (normVol 4 * ((85605001787022501052958429975375232000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (195393753:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_021 hdet (by decide +kernel)

theorem sheet_k10_n05_021 (hf : FiniteKK 10 4) {D_k10_n05_021 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_021)
    (hasc : D_k10_n05_021 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_021, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_021)).det = (-27140915956000000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_021) ∩ D_k10_n05_021) ≤ (195393753:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_021 200000 z_k10_n05_021 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_021 i)) = some 85605001787022501052958429975375232000000000000000000000000 := by
    rw [←height_k10_n05_021]
    exact evaluate_k10_n05_021
  have htracks : tracks 10 D_k10_n05_021 (scaleRows 200000 z_k10_n05_021) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_021 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_021) (D := D_k10_n05_021)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_021 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 85605001787022501052958429975375232000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_021 i)) (Z := z_k10_n05_021) (D := D_k10_n05_021) (t := plan_k10_n05_021)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_021 htracks
  exact hp.trans (price_k10_n05_021 hdet)

#print axioms rows_k10_n05_021

#print axioms normalized_k10_n05_021

#print axioms height_k10_n05_021

#print axioms evaluate_k10_n05_021

#print axioms chopped_k10_n05_021

#print axioms price_k10_n05_021

#print axioms sheet_k10_n05_021

def z_k10_n05_022 : intRows 5 := ![![36181,36181,42546,42546,42546],![36062,36062,42546,42665,42665],![31470,41600,41600,42665,42665],![31470,41600,41600,42546,42784],![36535,36535,41600,42546,42784]]

def a_k10_n05_022 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_022 : MidPlan 5 3 := (.node 1 3 (.node 0 3 (.node 2 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 2 4 .leaf .leaf)))

theorem rows_k10_n05_022 : ∀ i, ∑ j, z_k10_n05_022 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_022 : normalized (scaleRows 200000 z_k10_n05_022) :=
  normalized_of_rows (by decide) rows_k10_n05_022

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_022 : a_k10_n05_022 = fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_022 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_022 : wideNumer (10^18) plan_k10_n05_022 200000 z_k10_n05_022 a_k10_n05_022 = some 84769722080178220569977490710514816000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_022 : Chopped (scaleRows 200000 z_k10_n05_022) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_022 i))) ((84769722080178220569977490710514816000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_022]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_022

theorem price_k10_n05_022 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_022)).det = (27140915956000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_022) * (normVol 4 * ((84769722080178220569977490710514816000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (193487224:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_022 hdet (by decide +kernel)

theorem sheet_k10_n05_022 (hf : FiniteKK 10 4) {D_k10_n05_022 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_022)
    (hasc : D_k10_n05_022 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_022, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_022)).det = (27140915956000000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_022) ∩ D_k10_n05_022) ≤ (193487224:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_022 200000 z_k10_n05_022 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_022 i)) = some 84769722080178220569977490710514816000000000000000000000000 := by
    rw [←height_k10_n05_022]
    exact evaluate_k10_n05_022
  have htracks : tracks 10 D_k10_n05_022 (scaleRows 200000 z_k10_n05_022) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_022 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_022) (D := D_k10_n05_022)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_022 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 84769722080178220569977490710514816000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_022 i)) (Z := z_k10_n05_022) (D := D_k10_n05_022) (t := plan_k10_n05_022)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_022 htracks
  exact hp.trans (price_k10_n05_022 hdet)

#print axioms rows_k10_n05_022

#print axioms normalized_k10_n05_022

#print axioms height_k10_n05_022

#print axioms evaluate_k10_n05_022

#print axioms chopped_k10_n05_022

#print axioms price_k10_n05_022

#print axioms sheet_k10_n05_022

def z_k10_n05_023 : intRows 5 := ![![36181,36181,42546,42546,42546],![36062,36062,42546,42665,42665],![31470,41600,41600,42665,42665],![36535,36535,41600,42665,42665],![36535,36535,41600,42546,42784]]

def a_k10_n05_023 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_023 : MidPlan 5 3 := (.node 1 2 (.node 0 2 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 2 4 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)))

theorem rows_k10_n05_023 : ∀ i, ∑ j, z_k10_n05_023 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_023 : normalized (scaleRows 200000 z_k10_n05_023) :=
  normalized_of_rows (by decide) rows_k10_n05_023

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_023 : a_k10_n05_023 = fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_023 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_023 : wideNumer (10^18) plan_k10_n05_023 200000 z_k10_n05_023 a_k10_n05_023 = some 84514879310903518620060215674814592000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_023 : Chopped (scaleRows 200000 z_k10_n05_023) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_023 i))) ((84514879310903518620060215674814592000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_023]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_023

theorem price_k10_n05_023 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_023)).det = (-27140915956000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_023) * (normVol 4 * ((84514879310903518620060215674814592000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (192905544:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_023 hdet (by decide +kernel)

theorem sheet_k10_n05_023 (hf : FiniteKK 10 4) {D_k10_n05_023 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_023)
    (hasc : D_k10_n05_023 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_023, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_023)).det = (-27140915956000000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_023) ∩ D_k10_n05_023) ≤ (192905544:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_023 200000 z_k10_n05_023 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_023 i)) = some 84514879310903518620060215674814592000000000000000000000000 := by
    rw [←height_k10_n05_023]
    exact evaluate_k10_n05_023
  have htracks : tracks 10 D_k10_n05_023 (scaleRows 200000 z_k10_n05_023) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_023 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_023) (D := D_k10_n05_023)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_023 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 84514879310903518620060215674814592000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_023 i)) (Z := z_k10_n05_023) (D := D_k10_n05_023) (t := plan_k10_n05_023)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_023 htracks
  exact hp.trans (price_k10_n05_023 hdet)

#print axioms rows_k10_n05_023

#print axioms normalized_k10_n05_023

#print axioms height_k10_n05_023

#print axioms evaluate_k10_n05_023

#print axioms chopped_k10_n05_023

#print axioms price_k10_n05_023

#print axioms sheet_k10_n05_023

def z_k10_n05_024 : intRows 5 := ![![36181,36181,42546,42546,42546],![31470,41600,41600,42665,42665],![31708,41600,41600,42546,42546],![31470,41600,41600,42546,42784],![36535,36535,41600,42546,42784]]

def a_k10_n05_024 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_024 : MidPlan 5 3 := (.node 0 3 (.node 1 4 (.node 3 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k10_n05_024 : ∀ i, ∑ j, z_k10_n05_024 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_024 : normalized (scaleRows 200000 z_k10_n05_024) :=
  normalized_of_rows (by decide) rows_k10_n05_024

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_024 : a_k10_n05_024 = fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_024 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_024 : wideNumer (10^18) plan_k10_n05_024 200000 z_k10_n05_024 a_k10_n05_024 = some 83730441309250494543518417861165184000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_024 : Chopped (scaleRows 200000 z_k10_n05_024) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_024 i))) ((83730441309250494543518417861165184000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_024]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_024

theorem price_k10_n05_024 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_024)).det = (27140915956000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_024) * (normVol 4 * ((83730441309250494543518417861165184000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (191115061:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_024 hdet (by decide +kernel)

theorem sheet_k10_n05_024 (hf : FiniteKK 10 4) {D_k10_n05_024 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_024)
    (hasc : D_k10_n05_024 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_024, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_024)).det = (27140915956000000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_024) ∩ D_k10_n05_024) ≤ (191115061:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_024 200000 z_k10_n05_024 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_024 i)) = some 83730441309250494543518417861165184000000000000000000000000 := by
    rw [←height_k10_n05_024]
    exact evaluate_k10_n05_024
  have htracks : tracks 10 D_k10_n05_024 (scaleRows 200000 z_k10_n05_024) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_024 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_024) (D := D_k10_n05_024)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_024 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 83730441309250494543518417861165184000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_024 i)) (Z := z_k10_n05_024) (D := D_k10_n05_024) (t := plan_k10_n05_024)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_024 htracks
  exact hp.trans (price_k10_n05_024 hdet)

#print axioms rows_k10_n05_024

#print axioms normalized_k10_n05_024

#print axioms height_k10_n05_024

#print axioms evaluate_k10_n05_024

#print axioms chopped_k10_n05_024

#print axioms price_k10_n05_024

#print axioms sheet_k10_n05_024

def z_k10_n05_025 : intRows 5 := ![![36181,36181,42546,42546,42546],![31470,41600,41600,42665,42665],![31708,41600,41600,42546,42546],![36654,36654,41600,42546,42546],![36535,36535,41600,42546,42784]]

def a_k10_n05_025 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_025 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)))

theorem rows_k10_n05_025 : ∀ i, ∑ j, z_k10_n05_025 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_025 : normalized (scaleRows 200000 z_k10_n05_025) :=
  normalized_of_rows (by decide) rows_k10_n05_025

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_025 : a_k10_n05_025 = fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_025 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_025 : wideNumer (10^18) plan_k10_n05_025 200000 z_k10_n05_025 a_k10_n05_025 = some 83149595367194658464708164948869120000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_025 : Chopped (scaleRows 200000 z_k10_n05_025) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_025 i))) ((83149595367194658464708164948869120000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_025]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_025

theorem price_k10_n05_025 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_025)).det = (-26503251790400000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_025) * (normVol 4 * ((83149595367194658464708164948869120000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (185330260:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_025 hdet (by decide +kernel)

theorem sheet_k10_n05_025 (hf : FiniteKK 10 4) {D_k10_n05_025 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_025)
    (hasc : D_k10_n05_025 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_025, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_025)).det = (-26503251790400000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_025) ∩ D_k10_n05_025) ≤ (185330260:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_025 200000 z_k10_n05_025 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_025 i)) = some 83149595367194658464708164948869120000000000000000000000000 := by
    rw [←height_k10_n05_025]
    exact evaluate_k10_n05_025
  have htracks : tracks 10 D_k10_n05_025 (scaleRows 200000 z_k10_n05_025) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_025 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_025) (D := D_k10_n05_025)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_025 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 83149595367194658464708164948869120000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_025 i)) (Z := z_k10_n05_025) (D := D_k10_n05_025) (t := plan_k10_n05_025)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_025 htracks
  exact hp.trans (price_k10_n05_025 hdet)

#print axioms rows_k10_n05_025

#print axioms normalized_k10_n05_025

#print axioms height_k10_n05_025

#print axioms evaluate_k10_n05_025

#print axioms chopped_k10_n05_025

#print axioms price_k10_n05_025

#print axioms sheet_k10_n05_025

def z_k10_n05_026 : intRows 5 := ![![36181,36181,42546,42546,42546],![31470,41600,41600,42665,42665],![36535,36535,41600,42665,42665],![36654,36654,41600,42546,42546],![36535,36535,41600,42546,42784]]

def a_k10_n05_026 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_026 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 1 3 (.node 0 1 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k10_n05_026 : ∀ i, ∑ j, z_k10_n05_026 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_026 : normalized (scaleRows 200000 z_k10_n05_026) :=
  normalized_of_rows (by decide) rows_k10_n05_026

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_026 : a_k10_n05_026 = fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_026 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_026 : wideNumer (10^18) plan_k10_n05_026 200000 z_k10_n05_026 a_k10_n05_026 = some 83168118474734448483277440887182080000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_026 : Chopped (scaleRows 200000 z_k10_n05_026) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_026 i))) ((83168118474734448483277440887182080000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_026]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_026

theorem price_k10_n05_026 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_026)).det = (27140915956000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_026) * (normVol 4 * ((83168118474734448483277440887182080000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (189831557:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_026 hdet (by decide +kernel)

theorem sheet_k10_n05_026 (hf : FiniteKK 10 4) {D_k10_n05_026 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_026)
    (hasc : D_k10_n05_026 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_026, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_026)).det = (27140915956000000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_026) ∩ D_k10_n05_026) ≤ (189831557:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_026 200000 z_k10_n05_026 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_026 i)) = some 83168118474734448483277440887182080000000000000000000000000 := by
    rw [←height_k10_n05_026]
    exact evaluate_k10_n05_026
  have htracks : tracks 10 D_k10_n05_026 (scaleRows 200000 z_k10_n05_026) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_026 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_026) (D := D_k10_n05_026)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_026 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 83168118474734448483277440887182080000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 3 5 200000 (z_k10_n05_026 i)) (Z := z_k10_n05_026) (D := D_k10_n05_026) (t := plan_k10_n05_026)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_026 htracks
  exact hp.trans (price_k10_n05_026 hdet)

#print axioms rows_k10_n05_026

#print axioms normalized_k10_n05_026

#print axioms height_k10_n05_026

#print axioms evaluate_k10_n05_026

#print axioms chopped_k10_n05_026

#print axioms price_k10_n05_026

#print axioms sheet_k10_n05_026

def z_k10_n05_027 : intRows 5 := ![![114670,114670,114670,127995,127995],![114908,114908,114908,127638,127638],![114670,114670,114670,127638,128352],![94410,124800,124800,127638,128352],![109605,109605,124800,127638,128352]]

def a_k10_n05_027 : digs 5 := ![-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000]

def plan_k10_n05_027 : MidPlan 5 3 := (.node 1 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 1 4 (.node 0 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k10_n05_027 : ∀ i, ∑ j, z_k10_n05_027 i j = 600000 := by
  decide +kernel

theorem normalized_k10_n05_027 : normalized (scaleRows 600000 z_k10_n05_027) :=
  normalized_of_rows (by decide) rows_k10_n05_027

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_027 : a_k10_n05_027 = fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_027 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_027 : wideNumer (10^18) plan_k10_n05_027 600000 z_k10_n05_027 a_k10_n05_027 = some 738381451731105386420695344562712064000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_027 : Chopped (scaleRows 600000 z_k10_n05_027) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_027 i))) ((738381451731105386420695344562712064000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k10_n05_027]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_027

theorem price_k10_n05_027 (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_027)).det = (-23541158318580000000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k10_n05_027) * (normVol 4 * ((738381451731105386420695344562712064000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (668416029:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_027 hdet (by decide +kernel)

theorem sheet_k10_n05_027 (hf : FiniteKK 10 4) {D_k10_n05_027 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_027)
    (hasc : D_k10_n05_027 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_027, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_027)).det = (-23541158318580000000:ℤ) / (600000^5:ℤ)) :
    sheet 10 (shell (scaleRows 600000 z_k10_n05_027) ∩ D_k10_n05_027) ≤ (668416029:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_027 600000 z_k10_n05_027 (fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_027 i)) = some 738381451731105386420695344562712064000000000000000000000000 := by
    rw [←height_k10_n05_027]
    exact evaluate_k10_n05_027
  have htracks : tracks 10 D_k10_n05_027 (scaleRows 600000 z_k10_n05_027) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_027 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k10_n05_027) (D := D_k10_n05_027)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_027 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 738381451731105386420695344562712064000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_027 i)) (Z := z_k10_n05_027) (D := D_k10_n05_027) (t := plan_k10_n05_027)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_027 htracks
  exact hp.trans (price_k10_n05_027 hdet)

#print axioms rows_k10_n05_027

#print axioms normalized_k10_n05_027

#print axioms height_k10_n05_027

#print axioms evaluate_k10_n05_027

#print axioms chopped_k10_n05_027

#print axioms price_k10_n05_027

#print axioms sheet_k10_n05_027

def z_k10_n05_028 : intRows 5 := ![![114670,114670,114670,127995,127995],![114908,114908,114908,127638,127638],![95124,124800,124800,127638,127638],![94410,124800,124800,127638,128352],![109605,109605,124800,127638,128352]]

def a_k10_n05_028 : digs 5 := ![-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000]

def plan_k10_n05_028 : MidPlan 5 3 := (.node 1 3 (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k10_n05_028 : ∀ i, ∑ j, z_k10_n05_028 i j = 600000 := by
  decide +kernel

theorem normalized_k10_n05_028 : normalized (scaleRows 600000 z_k10_n05_028) :=
  normalized_of_rows (by decide) rows_k10_n05_028

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_028 : a_k10_n05_028 = fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_028 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_028 : wideNumer (10^18) plan_k10_n05_028 600000 z_k10_n05_028 a_k10_n05_028 = some 738958092536661313401773361089700480000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_028 : Chopped (scaleRows 600000 z_k10_n05_028) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_028 i))) ((738958092536661313401773361089700480000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k10_n05_028]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_028

theorem price_k10_n05_028 (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_028)).det = (22988068912872000000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k10_n05_028) * (normVol 4 * ((738958092536661313401773361089700480000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (653221619:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_028 hdet (by decide +kernel)

theorem sheet_k10_n05_028 (hf : FiniteKK 10 4) {D_k10_n05_028 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_028)
    (hasc : D_k10_n05_028 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_028, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_028)).det = (22988068912872000000:ℤ) / (600000^5:ℤ)) :
    sheet 10 (shell (scaleRows 600000 z_k10_n05_028) ∩ D_k10_n05_028) ≤ (653221619:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_028 600000 z_k10_n05_028 (fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_028 i)) = some 738958092536661313401773361089700480000000000000000000000000 := by
    rw [←height_k10_n05_028]
    exact evaluate_k10_n05_028
  have htracks : tracks 10 D_k10_n05_028 (scaleRows 600000 z_k10_n05_028) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_028 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k10_n05_028) (D := D_k10_n05_028)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_028 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 738958092536661313401773361089700480000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_028 i)) (Z := z_k10_n05_028) (D := D_k10_n05_028) (t := plan_k10_n05_028)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_028 htracks
  exact hp.trans (price_k10_n05_028 hdet)

#print axioms rows_k10_n05_028

#print axioms normalized_k10_n05_028

#print axioms height_k10_n05_028

#print axioms evaluate_k10_n05_028

#print axioms chopped_k10_n05_028

#print axioms price_k10_n05_028

#print axioms sheet_k10_n05_028

def z_k10_n05_029 : intRows 5 := ![![114670,114670,114670,127995,127995],![114908,114908,114908,127638,127638],![95124,124800,124800,127638,127638],![109962,109962,124800,127638,127638],![109605,109605,124800,127638,128352]]

def a_k10_n05_029 : digs 5 := ![-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000]

def plan_k10_n05_029 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 1 4 (.node 0 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k10_n05_029 : ∀ i, ∑ j, z_k10_n05_029 i j = 600000 := by
  decide +kernel

theorem normalized_k10_n05_029 : normalized (scaleRows 600000 z_k10_n05_029) :=
  normalized_of_rows (by decide) rows_k10_n05_029

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_029 : a_k10_n05_029 = fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_029 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_029 : wideNumer (10^18) plan_k10_n05_029 600000 z_k10_n05_029 a_k10_n05_029 = some 734542045339537071801435455768094336000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_029 : Chopped (scaleRows 600000 z_k10_n05_029) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_029 i))) ((734542045339537071801435455768094336000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k10_n05_029]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_029

theorem price_k10_n05_029 (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_029)).det = (-22447974105244800000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k10_n05_029) * (normVol 4 * ((734542045339537071801435455768094336000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (634062490:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_029 hdet (by decide +kernel)

theorem sheet_k10_n05_029 (hf : FiniteKK 10 4) {D_k10_n05_029 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_029)
    (hasc : D_k10_n05_029 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_029, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_029)).det = (-22447974105244800000:ℤ) / (600000^5:ℤ)) :
    sheet 10 (shell (scaleRows 600000 z_k10_n05_029) ∩ D_k10_n05_029) ≤ (634062490:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_029 600000 z_k10_n05_029 (fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_029 i)) = some 734542045339537071801435455768094336000000000000000000000000 := by
    rw [←height_k10_n05_029]
    exact evaluate_k10_n05_029
  have htracks : tracks 10 D_k10_n05_029 (scaleRows 600000 z_k10_n05_029) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_029 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k10_n05_029) (D := D_k10_n05_029)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_029 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 734542045339537071801435455768094336000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_029 i)) (Z := z_k10_n05_029) (D := D_k10_n05_029) (t := plan_k10_n05_029)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_029 htracks
  exact hp.trans (price_k10_n05_029 hdet)

#print axioms rows_k10_n05_029

#print axioms normalized_k10_n05_029

#print axioms height_k10_n05_029

#print axioms evaluate_k10_n05_029

#print axioms chopped_k10_n05_029

#print axioms price_k10_n05_029

#print axioms sheet_k10_n05_029

def z_k10_n05_030 : intRows 5 := ![![114670,114670,114670,127995,127995],![94410,124800,124800,127995,127995],![95124,124800,124800,127638,127638],![94410,124800,124800,127638,128352],![109605,109605,124800,127638,128352]]

def a_k10_n05_030 : digs 5 := ![-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000]

def plan_k10_n05_030 : MidPlan 5 3 := (.node 0 3 (.node 1 4 (.node 3 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k10_n05_030 : ∀ i, ∑ j, z_k10_n05_030 i j = 600000 := by
  decide +kernel

theorem normalized_k10_n05_030 : normalized (scaleRows 600000 z_k10_n05_030) :=
  normalized_of_rows (by decide) rows_k10_n05_030

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_030 : a_k10_n05_030 = fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_030 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_030 : wideNumer (10^18) plan_k10_n05_030 600000 z_k10_n05_030 a_k10_n05_030 = some 745130375041804306899151340760958080000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_030 : Chopped (scaleRows 600000 z_k10_n05_030) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_030 i))) ((745130375041804306899151340760958080000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k10_n05_030]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_030

theorem price_k10_n05_030 (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_030)).det = (-23541158318580000000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k10_n05_030) * (normVol 4 * ((745130375041804306899151340760958080000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (674525457:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_030 hdet (by decide +kernel)

theorem sheet_k10_n05_030 (hf : FiniteKK 10 4) {D_k10_n05_030 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_030)
    (hasc : D_k10_n05_030 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_030, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_030)).det = (-23541158318580000000:ℤ) / (600000^5:ℤ)) :
    sheet 10 (shell (scaleRows 600000 z_k10_n05_030) ∩ D_k10_n05_030) ≤ (674525457:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_030 600000 z_k10_n05_030 (fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_030 i)) = some 745130375041804306899151340760958080000000000000000000000000 := by
    rw [←height_k10_n05_030]
    exact evaluate_k10_n05_030
  have htracks : tracks 10 D_k10_n05_030 (scaleRows 600000 z_k10_n05_030) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_030 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k10_n05_030) (D := D_k10_n05_030)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_030 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 745130375041804306899151340760958080000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_030 i)) (Z := z_k10_n05_030) (D := D_k10_n05_030) (t := plan_k10_n05_030)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_030 htracks
  exact hp.trans (price_k10_n05_030 hdet)

#print axioms rows_k10_n05_030

#print axioms normalized_k10_n05_030

#print axioms height_k10_n05_030

#print axioms evaluate_k10_n05_030

#print axioms chopped_k10_n05_030

#print axioms price_k10_n05_030

#print axioms sheet_k10_n05_030

def z_k10_n05_031 : intRows 5 := ![![114670,114670,114670,127995,127995],![94410,124800,124800,127995,127995],![95124,124800,124800,127638,127638],![109962,109962,124800,127638,127638],![109605,109605,124800,127638,128352]]

def a_k10_n05_031 : digs 5 := ![-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000]

def plan_k10_n05_031 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k10_n05_031 : ∀ i, ∑ j, z_k10_n05_031 i j = 600000 := by
  decide +kernel

theorem normalized_k10_n05_031 : normalized (scaleRows 600000 z_k10_n05_031) :=
  normalized_of_rows (by decide) rows_k10_n05_031

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_031 : a_k10_n05_031 = fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_031 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_031 : wideNumer (10^18) plan_k10_n05_031 600000 z_k10_n05_031 a_k10_n05_031 = some 739991433085155403511891214038178816000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_031 : Chopped (scaleRows 600000 z_k10_n05_031) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_031 i))) ((739991433085155403511891214038178816000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k10_n05_031]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_031

theorem price_k10_n05_031 (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_031)).det = (22988068912872000000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k10_n05_031) * (normVol 4 * ((739991433085155403511891214038178816000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (654135067:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_031 hdet (by decide +kernel)

theorem sheet_k10_n05_031 (hf : FiniteKK 10 4) {D_k10_n05_031 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_031)
    (hasc : D_k10_n05_031 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_031, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_031)).det = (22988068912872000000:ℤ) / (600000^5:ℤ)) :
    sheet 10 (shell (scaleRows 600000 z_k10_n05_031) ∩ D_k10_n05_031) ≤ (654135067:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_031 600000 z_k10_n05_031 (fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_031 i)) = some 739991433085155403511891214038178816000000000000000000000000 := by
    rw [←height_k10_n05_031]
    exact evaluate_k10_n05_031
  have htracks : tracks 10 D_k10_n05_031 (scaleRows 600000 z_k10_n05_031) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_031 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k10_n05_031) (D := D_k10_n05_031)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_031 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 739991433085155403511891214038178816000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_031 i)) (Z := z_k10_n05_031) (D := D_k10_n05_031) (t := plan_k10_n05_031)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_031 htracks
  exact hp.trans (price_k10_n05_031 hdet)

#print axioms rows_k10_n05_031

#print axioms normalized_k10_n05_031

#print axioms height_k10_n05_031

#print axioms evaluate_k10_n05_031

#print axioms chopped_k10_n05_031

#print axioms price_k10_n05_031

#print axioms sheet_k10_n05_031

def z_k10_n05_032 : intRows 5 := ![![114670,114670,114670,127995,127995],![94410,124800,124800,127995,127995],![109605,109605,124800,127995,127995],![109962,109962,124800,127638,127638],![109605,109605,124800,127638,128352]]

def a_k10_n05_032 : digs 5 := ![-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000]

def plan_k10_n05_032 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 0 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k10_n05_032 : ∀ i, ∑ j, z_k10_n05_032 i j = 600000 := by
  decide +kernel

theorem normalized_k10_n05_032 : normalized (scaleRows 600000 z_k10_n05_032) :=
  normalized_of_rows (by decide) rows_k10_n05_032

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_032 : a_k10_n05_032 = fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_032 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_032 : wideNumer (10^18) plan_k10_n05_032 600000 z_k10_n05_032 a_k10_n05_032 = some 740201899318263565398475853021202816000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_032 : Chopped (scaleRows 600000 z_k10_n05_032) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_032 i))) ((740201899318263565398475853021202816000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k10_n05_032]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_032

theorem price_k10_n05_032 (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_032)).det = (-23541158318580000000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k10_n05_032) * (normVol 4 * ((740201899318263565398475853021202816000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (670063980:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_032 hdet (by decide +kernel)

theorem sheet_k10_n05_032 (hf : FiniteKK 10 4) {D_k10_n05_032 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_032)
    (hasc : D_k10_n05_032 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_032, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_032)).det = (-23541158318580000000:ℤ) / (600000^5:ℤ)) :
    sheet 10 (shell (scaleRows 600000 z_k10_n05_032) ∩ D_k10_n05_032) ≤ (670063980:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_032 600000 z_k10_n05_032 (fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_032 i)) = some 740201899318263565398475853021202816000000000000000000000000 := by
    rw [←height_k10_n05_032]
    exact evaluate_k10_n05_032
  have htracks : tracks 10 D_k10_n05_032 (scaleRows 600000 z_k10_n05_032) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_032 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k10_n05_032) (D := D_k10_n05_032)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_032 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 740201899318263565398475853021202816000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 3 5 600000 (z_k10_n05_032 i)) (Z := z_k10_n05_032) (D := D_k10_n05_032) (t := plan_k10_n05_032)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_032 htracks
  exact hp.trans (price_k10_n05_032 hdet)

#print axioms rows_k10_n05_032

#print axioms normalized_k10_n05_032

#print axioms height_k10_n05_032

#print axioms evaluate_k10_n05_032

#print axioms chopped_k10_n05_032

#print axioms price_k10_n05_032

#print axioms sheet_k10_n05_032

def z_k10_n05_033 : intRows 5 := ![![14908,21273,21273,21273,21273],![14789,21273,21273,21273,21392],![15735,20800,20800,20800,21865],![15262,20800,21273,21273,21392],![15735,20800,20800,21273,21392]]

def a_k10_n05_033 : digs 5 := ![-5896500000000000,-5896500000000000,-5896500000000000,-5896500000000000,-5896500000000000]

def plan_k10_n05_033 : MidPlan 5 3 := (.node 1 2 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 2 .leaf .leaf)))

theorem rows_k10_n05_033 : ∀ i, ∑ j, z_k10_n05_033 i j = 100000 := by
  decide +kernel

theorem normalized_k10_n05_033 : normalized (scaleRows 100000 z_k10_n05_033) :=
  normalized_of_rows (by decide) rows_k10_n05_033

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_033 : a_k10_n05_033 = fun i => ExtD.bitHeight 10 18290559 4 5 100000 (z_k10_n05_033 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_033 : wideNumer (10^18) plan_k10_n05_033 100000 z_k10_n05_033 a_k10_n05_033 = some 22457652069634002371422756010628864000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_033 : Chopped (scaleRows 100000 z_k10_n05_033) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 100000 (z_k10_n05_033 i))) ((22457652069634002371422756010628864000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k10_n05_033]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_033

theorem price_k10_n05_033 (hdet : (fullMatrix (scaleRows 100000 z_k10_n05_033)).det = (1259303422300000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k10_n05_033) * (normVol 4 * ((22457652069634002371422756010628864000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (304433006:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_033 hdet (by decide +kernel)

theorem sheet_k10_n05_033 (hf : FiniteKK 10 4) {D_k10_n05_033 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_033)
    (hasc : D_k10_n05_033 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_033, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k10_n05_033)).det = (1259303422300000:ℤ) / (100000^5:ℤ)) :
    sheet 10 (shell (scaleRows 100000 z_k10_n05_033) ∩ D_k10_n05_033) ≤ (304433006:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_033 100000 z_k10_n05_033 (fun i => ExtD.bitHeight 10 18290559 4 5 100000 (z_k10_n05_033 i)) = some 22457652069634002371422756010628864000000000000000000000000 := by
    rw [←height_k10_n05_033]
    exact evaluate_k10_n05_033
  have htracks : tracks 10 D_k10_n05_033 (scaleRows 100000 z_k10_n05_033) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 100000 (z_k10_n05_033 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k10_n05_033) (D := D_k10_n05_033)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_033 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 22457652069634002371422756010628864000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 100000 (z_k10_n05_033 i)) (Z := z_k10_n05_033) (D := D_k10_n05_033) (t := plan_k10_n05_033)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_033 htracks
  exact hp.trans (price_k10_n05_033 hdet)

#print axioms rows_k10_n05_033

#print axioms normalized_k10_n05_033

#print axioms height_k10_n05_033

#print axioms evaluate_k10_n05_033

#print axioms chopped_k10_n05_033

#print axioms price_k10_n05_033

#print axioms sheet_k10_n05_033

def z_k10_n05_034 : intRows 5 := ![![14908,21273,21273,21273,21273],![15735,20800,20800,20800,21865],![15381,20800,21273,21273,21273],![15262,20800,21273,21273,21392],![15735,20800,20800,21273,21392]]

def a_k10_n05_034 : digs 5 := ![-5896500000000000,-5896500000000000,-5896500000000000,-5896500000000000,-5896500000000000]

def plan_k10_n05_034 : MidPlan 5 3 := (.node 0 1 (.node 1 2 (.node 3 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 4 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k10_n05_034 : ∀ i, ∑ j, z_k10_n05_034 i j = 100000 := by
  decide +kernel

theorem normalized_k10_n05_034 : normalized (scaleRows 100000 z_k10_n05_034) :=
  normalized_of_rows (by decide) rows_k10_n05_034

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_034 : a_k10_n05_034 = fun i => ExtD.bitHeight 10 18290559 4 5 100000 (z_k10_n05_034 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_034 : wideNumer (10^18) plan_k10_n05_034 100000 z_k10_n05_034 a_k10_n05_034 = some 22062041689102144826422788154282464000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_034 : Chopped (scaleRows 100000 z_k10_n05_034) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 100000 (z_k10_n05_034 i))) ((22062041689102144826422788154282464000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k10_n05_034]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_034

theorem price_k10_n05_034 (hdet : (fullMatrix (scaleRows 100000 z_k10_n05_034)).det = (1259303422300000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k10_n05_034) * (normVol 4 * ((22062041689102144826422788154282464000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (299070163:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_034 hdet (by decide +kernel)

theorem sheet_k10_n05_034 (hf : FiniteKK 10 4) {D_k10_n05_034 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_034)
    (hasc : D_k10_n05_034 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_034, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k10_n05_034)).det = (1259303422300000:ℤ) / (100000^5:ℤ)) :
    sheet 10 (shell (scaleRows 100000 z_k10_n05_034) ∩ D_k10_n05_034) ≤ (299070163:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_034 100000 z_k10_n05_034 (fun i => ExtD.bitHeight 10 18290559 4 5 100000 (z_k10_n05_034 i)) = some 22062041689102144826422788154282464000000000000000000000000 := by
    rw [←height_k10_n05_034]
    exact evaluate_k10_n05_034
  have htracks : tracks 10 D_k10_n05_034 (scaleRows 100000 z_k10_n05_034) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 100000 (z_k10_n05_034 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k10_n05_034) (D := D_k10_n05_034)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_034 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 22062041689102144826422788154282464000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 100000 (z_k10_n05_034 i)) (Z := z_k10_n05_034) (D := D_k10_n05_034) (t := plan_k10_n05_034)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_034 htracks
  exact hp.trans (price_k10_n05_034 hdet)

#print axioms rows_k10_n05_034

#print axioms normalized_k10_n05_034

#print axioms height_k10_n05_034

#print axioms evaluate_k10_n05_034

#print axioms chopped_k10_n05_034

#print axioms price_k10_n05_034

#print axioms sheet_k10_n05_034

def z_k10_n05_035 : intRows 5 := ![![14908,21273,21273,21273,21273],![15735,20800,20800,20800,21865],![15381,20800,21273,21273,21273],![15854,20800,20800,21273,21273],![15735,20800,20800,21273,21392]]

def a_k10_n05_035 : digs 5 := ![-5896500000000000,-5896500000000000,-5896500000000000,-5896500000000000,-5896500000000000]

def plan_k10_n05_035 : MidPlan 5 3 := (.node 0 1 (.node 1 2 (.node 0 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k10_n05_035 : ∀ i, ∑ j, z_k10_n05_035 i j = 100000 := by
  decide +kernel

theorem normalized_k10_n05_035 : normalized (scaleRows 100000 z_k10_n05_035) :=
  normalized_of_rows (by decide) rows_k10_n05_035

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_035 : a_k10_n05_035 = fun i => ExtD.bitHeight 10 18290559 4 5 100000 (z_k10_n05_035 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_035 : wideNumer (10^18) plan_k10_n05_035 100000 z_k10_n05_035 a_k10_n05_035 = some 21689154304905221487273565430224992000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_035 : Chopped (scaleRows 100000 z_k10_n05_035) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 100000 (z_k10_n05_035 i))) ((21689154304905221487273565430224992000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k10_n05_035]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_035

theorem price_k10_n05_035 (hdet : (fullMatrix (scaleRows 100000 z_k10_n05_035)).det = (-1259303422300000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k10_n05_035) * (normVol 4 * ((21689154304905221487273565430224992000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (294015350:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_035 hdet (by decide +kernel)

theorem sheet_k10_n05_035 (hf : FiniteKK 10 4) {D_k10_n05_035 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_035)
    (hasc : D_k10_n05_035 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_035, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k10_n05_035)).det = (-1259303422300000:ℤ) / (100000^5:ℤ)) :
    sheet 10 (shell (scaleRows 100000 z_k10_n05_035) ∩ D_k10_n05_035) ≤ (294015350:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_035 100000 z_k10_n05_035 (fun i => ExtD.bitHeight 10 18290559 4 5 100000 (z_k10_n05_035 i)) = some 21689154304905221487273565430224992000000000000000000000000 := by
    rw [←height_k10_n05_035]
    exact evaluate_k10_n05_035
  have htracks : tracks 10 D_k10_n05_035 (scaleRows 100000 z_k10_n05_035) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 100000 (z_k10_n05_035 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k10_n05_035) (D := D_k10_n05_035)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_035 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 21689154304905221487273565430224992000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 100000 (z_k10_n05_035 i)) (Z := z_k10_n05_035) (D := D_k10_n05_035) (t := plan_k10_n05_035)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_035 htracks
  exact hp.trans (price_k10_n05_035 hdet)

#print axioms rows_k10_n05_035

#print axioms normalized_k10_n05_035

#print axioms height_k10_n05_035

#print axioms evaluate_k10_n05_035

#print axioms chopped_k10_n05_035

#print axioms price_k10_n05_035

#print axioms sheet_k10_n05_035

def z_k10_n05_036 : intRows 5 := ![![14908,21273,21273,21273,21273],![15735,20800,20800,20800,21865],![15381,20800,21273,21273,21273],![15854,20800,20800,21273,21273],![16327,20800,20800,20800,21273]]

def a_k10_n05_036 : digs 5 := ![-5896500000000000,-5896500000000000,-5896500000000000,-5896500000000000,-5896500000000000]

def plan_k10_n05_036 : MidPlan 5 3 := (.node 0 4 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k10_n05_036 : ∀ i, ∑ j, z_k10_n05_036 i j = 100000 := by
  decide +kernel

theorem normalized_k10_n05_036 : normalized (scaleRows 100000 z_k10_n05_036) :=
  normalized_of_rows (by decide) rows_k10_n05_036

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_036 : a_k10_n05_036 = fun i => ExtD.bitHeight 10 18290559 4 5 100000 (z_k10_n05_036 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_036 : wideNumer (10^18) plan_k10_n05_036 100000 z_k10_n05_036 a_k10_n05_036 = some 21329732282408013688625796128352864000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_036 : Chopped (scaleRows 100000 z_k10_n05_036) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 100000 (z_k10_n05_036 i))) ((21329732282408013688625796128352864000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k10_n05_036]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_036

theorem price_k10_n05_036 (hdet : (fullMatrix (scaleRows 100000 z_k10_n05_036)).det = (6264769966400000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k10_n05_036) * (normVol 4 * ((21329732282408013688625796128352864000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (1438426036:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_036 hdet (by decide +kernel)

theorem sheet_k10_n05_036 (hf : FiniteKK 10 4) {D_k10_n05_036 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_036)
    (hasc : D_k10_n05_036 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_036, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k10_n05_036)).det = (6264769966400000:ℤ) / (100000^5:ℤ)) :
    sheet 10 (shell (scaleRows 100000 z_k10_n05_036) ∩ D_k10_n05_036) ≤ (1438426036:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_036 100000 z_k10_n05_036 (fun i => ExtD.bitHeight 10 18290559 4 5 100000 (z_k10_n05_036 i)) = some 21329732282408013688625796128352864000000000000000000000000 := by
    rw [←height_k10_n05_036]
    exact evaluate_k10_n05_036
  have htracks : tracks 10 D_k10_n05_036 (scaleRows 100000 z_k10_n05_036) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 100000 (z_k10_n05_036 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k10_n05_036) (D := D_k10_n05_036)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_036 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 21329732282408013688625796128352864000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 100000 (z_k10_n05_036 i)) (Z := z_k10_n05_036) (D := D_k10_n05_036) (t := plan_k10_n05_036)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_036 htracks
  exact hp.trans (price_k10_n05_036 hdet)

#print axioms rows_k10_n05_036

#print axioms normalized_k10_n05_036

#print axioms height_k10_n05_036

#print axioms evaluate_k10_n05_036

#print axioms chopped_k10_n05_036

#print axioms price_k10_n05_036

#print axioms sheet_k10_n05_036

def z_k10_n05_037 : intRows 5 := ![![36181,36181,42546,42546,42546],![31470,41600,41600,41600,43730],![30762,41600,42546,42546,42546],![30524,41600,42546,42546,42784],![31470,41600,41600,42546,42784]]

def a_k10_n05_037 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_037 : MidPlan 5 3 := (.node 0 3 (.node 0 3 (.node 0 1 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k10_n05_037 : ∀ i, ∑ j, z_k10_n05_037 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_037 : normalized (scaleRows 200000 z_k10_n05_037) :=
  normalized_of_rows (by decide) rows_k10_n05_037

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_037 : a_k10_n05_037 = fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_037 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_037 : wideNumer (10^18) plan_k10_n05_037 200000 z_k10_n05_037 a_k10_n05_037 = some 86448143143050292381928386729707648000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_037 : Chopped (scaleRows 200000 z_k10_n05_037) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_037 i))) ((86448143143050292381928386729707648000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_037]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_037

theorem price_k10_n05_037 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_037)).det = (-230838570670400000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_037) * (normVol 4 * ((86448143143050292381928386729707648000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (1678228446:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_037 hdet (by decide +kernel)

theorem sheet_k10_n05_037 (hf : FiniteKK 10 4) {D_k10_n05_037 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_037)
    (hasc : D_k10_n05_037 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_037, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_037)).det = (-230838570670400000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_037) ∩ D_k10_n05_037) ≤ (1678228446:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_037 200000 z_k10_n05_037 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_037 i)) = some 86448143143050292381928386729707648000000000000000000000000 := by
    rw [←height_k10_n05_037]
    exact evaluate_k10_n05_037
  have htracks : tracks 10 D_k10_n05_037 (scaleRows 200000 z_k10_n05_037) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_037 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_037) (D := D_k10_n05_037)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_037 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 86448143143050292381928386729707648000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_037 i)) (Z := z_k10_n05_037) (D := D_k10_n05_037) (t := plan_k10_n05_037)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_037 htracks
  exact hp.trans (price_k10_n05_037 hdet)

#print axioms rows_k10_n05_037

#print axioms normalized_k10_n05_037

#print axioms height_k10_n05_037

#print axioms evaluate_k10_n05_037

#print axioms chopped_k10_n05_037

#print axioms price_k10_n05_037

#print axioms sheet_k10_n05_037

def z_k10_n05_038 : intRows 5 := ![![36181,36181,42546,42546,42546],![31470,41600,41600,41600,43730],![30762,41600,42546,42546,42546],![31708,41600,41600,42546,42546],![31470,41600,41600,42546,42784]]

def a_k10_n05_038 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_038 : MidPlan 5 3 := (.node 0 2 (.node 0 2 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k10_n05_038 : ∀ i, ∑ j, z_k10_n05_038 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_038 : normalized (scaleRows 200000 z_k10_n05_038) :=
  normalized_of_rows (by decide) rows_k10_n05_038

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_038 : a_k10_n05_038 = fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_038 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_038 : wideNumer (10^18) plan_k10_n05_038 200000 z_k10_n05_038 a_k10_n05_038 = some 84988112584518622922469119777021184000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_038 : Chopped (scaleRows 200000 z_k10_n05_038) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_038 i))) ((84988112584518622922469119777021184000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_038]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_038

theorem price_k10_n05_038 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_038)).det = (230838570670400000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_038) * (normVol 4 * ((84988112584518622922469119777021184000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (1649884693:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_038 hdet (by decide +kernel)

theorem sheet_k10_n05_038 (hf : FiniteKK 10 4) {D_k10_n05_038 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_038)
    (hasc : D_k10_n05_038 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_038, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_038)).det = (230838570670400000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_038) ∩ D_k10_n05_038) ≤ (1649884693:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_038 200000 z_k10_n05_038 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_038 i)) = some 84988112584518622922469119777021184000000000000000000000000 := by
    rw [←height_k10_n05_038]
    exact evaluate_k10_n05_038
  have htracks : tracks 10 D_k10_n05_038 (scaleRows 200000 z_k10_n05_038) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_038 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_038) (D := D_k10_n05_038)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_038 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 84988112584518622922469119777021184000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_038 i)) (Z := z_k10_n05_038) (D := D_k10_n05_038) (t := plan_k10_n05_038)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_038 htracks
  exact hp.trans (price_k10_n05_038 hdet)

#print axioms rows_k10_n05_038

#print axioms normalized_k10_n05_038

#print axioms height_k10_n05_038

#print axioms evaluate_k10_n05_038

#print axioms chopped_k10_n05_038

#print axioms price_k10_n05_038

#print axioms sheet_k10_n05_038

def z_k10_n05_039 : intRows 5 := ![![36181,36181,42546,42546,42546],![31470,41600,41600,41600,43730],![30762,41600,42546,42546,42546],![31708,41600,41600,42546,42546],![32654,41600,41600,41600,42546]]

def a_k10_n05_039 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_039 : MidPlan 5 3 := (.node 0 2 (.node 0 2 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k10_n05_039 : ∀ i, ∑ j, z_k10_n05_039 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_039 : normalized (scaleRows 200000 z_k10_n05_039) :=
  normalized_of_rows (by decide) rows_k10_n05_039

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_039 : a_k10_n05_039 = fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_039 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_039 : wideNumer (10^18) plan_k10_n05_039 200000 z_k10_n05_039 a_k10_n05_039 = some 83660537936133858952037400876382464000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_039 : Chopped (scaleRows 200000 z_k10_n05_039) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_039 i))) ((83660537936133858952037400876382464000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_039]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_039

theorem price_k10_n05_039 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_039)).det = (-1148373393587200000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_039) * (normVol 4 * ((83660537936133858952037400876382464000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (8079617605:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_039 hdet (by decide +kernel)

theorem sheet_k10_n05_039 (hf : FiniteKK 10 4) {D_k10_n05_039 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_039)
    (hasc : D_k10_n05_039 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_039, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_039)).det = (-1148373393587200000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_039) ∩ D_k10_n05_039) ≤ (8079617605:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_039 200000 z_k10_n05_039 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_039 i)) = some 83660537936133858952037400876382464000000000000000000000000 := by
    rw [←height_k10_n05_039]
    exact evaluate_k10_n05_039
  have htracks : tracks 10 D_k10_n05_039 (scaleRows 200000 z_k10_n05_039) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_039 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_039) (D := D_k10_n05_039)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_039 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 83660537936133858952037400876382464000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_039 i)) (Z := z_k10_n05_039) (D := D_k10_n05_039) (t := plan_k10_n05_039)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_039 htracks
  exact hp.trans (price_k10_n05_039 hdet)

#print axioms rows_k10_n05_039

#print axioms normalized_k10_n05_039

#print axioms height_k10_n05_039

#print axioms evaluate_k10_n05_039

#print axioms chopped_k10_n05_039

#print axioms price_k10_n05_039

#print axioms sheet_k10_n05_039

def z_k10_n05_040 : intRows 5 := ![![36181,36181,42546,42546,42546],![36062,36062,42546,42546,42784],![31470,41600,41600,41600,43730],![30524,41600,42546,42546,42784],![31470,41600,41600,42546,42784]]

def a_k10_n05_040 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_040 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k10_n05_040 : ∀ i, ∑ j, z_k10_n05_040 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_040 : normalized (scaleRows 200000 z_k10_n05_040) :=
  normalized_of_rows (by decide) rows_k10_n05_040

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_040 : a_k10_n05_040 = fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_040 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_040 : wideNumer (10^18) plan_k10_n05_040 200000 z_k10_n05_040 a_k10_n05_040 = some 86264908212220738116907824626052096000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_040 : Chopped (scaleRows 200000 z_k10_n05_040) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_040 i))) ((86264908212220738116907824626052096000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_040]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_040

theorem price_k10_n05_040 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_040)).det = (-235907732860800000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_040) * (normVol 4 * ((86264908212220738116907824626052096000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (1711446682:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_040 hdet (by decide +kernel)

theorem sheet_k10_n05_040 (hf : FiniteKK 10 4) {D_k10_n05_040 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_040)
    (hasc : D_k10_n05_040 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_040, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_040)).det = (-235907732860800000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_040) ∩ D_k10_n05_040) ≤ (1711446682:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_040 200000 z_k10_n05_040 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_040 i)) = some 86264908212220738116907824626052096000000000000000000000000 := by
    rw [←height_k10_n05_040]
    exact evaluate_k10_n05_040
  have htracks : tracks 10 D_k10_n05_040 (scaleRows 200000 z_k10_n05_040) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_040 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_040) (D := D_k10_n05_040)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_040 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 86264908212220738116907824626052096000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_040 i)) (Z := z_k10_n05_040) (D := D_k10_n05_040) (t := plan_k10_n05_040)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_040 htracks
  exact hp.trans (price_k10_n05_040 hdet)

#print axioms rows_k10_n05_040

#print axioms normalized_k10_n05_040

#print axioms height_k10_n05_040

#print axioms evaluate_k10_n05_040

#print axioms chopped_k10_n05_040

#print axioms price_k10_n05_040

#print axioms sheet_k10_n05_040

def z_k10_n05_041 : intRows 5 := ![![36181,36181,42546,42546,42546],![36062,36062,42546,42546,42784],![31470,41600,41600,41600,43730],![31470,41600,41600,42546,42784],![36535,36535,41600,42546,42784]]

def a_k10_n05_041 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_041 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k10_n05_041 : ∀ i, ∑ j, z_k10_n05_041 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_041 : normalized (scaleRows 200000 z_k10_n05_041) :=
  normalized_of_rows (by decide) rows_k10_n05_041

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_041 : a_k10_n05_041 = fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_041 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_041 : wideNumer (10^18) plan_k10_n05_041 200000 z_k10_n05_041 a_k10_n05_041 = some 84777965566973229730372799314980096000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_041 : Chopped (scaleRows 200000 z_k10_n05_041) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_041 i))) ((84777965566973229730372799314980096000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_041]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_041

theorem price_k10_n05_041 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_041)).det = (-215758878104000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_041) * (normVol 4 * ((84777965566973229730372799314980096000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (1538291704:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_041 hdet (by decide +kernel)

theorem sheet_k10_n05_041 (hf : FiniteKK 10 4) {D_k10_n05_041 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_041)
    (hasc : D_k10_n05_041 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_041, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_041)).det = (-215758878104000000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_041) ∩ D_k10_n05_041) ≤ (1538291704:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_041 200000 z_k10_n05_041 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_041 i)) = some 84777965566973229730372799314980096000000000000000000000000 := by
    rw [←height_k10_n05_041]
    exact evaluate_k10_n05_041
  have htracks : tracks 10 D_k10_n05_041 (scaleRows 200000 z_k10_n05_041) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_041 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_041) (D := D_k10_n05_041)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_041 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 84777965566973229730372799314980096000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_041 i)) (Z := z_k10_n05_041) (D := D_k10_n05_041) (t := plan_k10_n05_041)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_041 htracks
  exact hp.trans (price_k10_n05_041 hdet)

#print axioms rows_k10_n05_041

#print axioms normalized_k10_n05_041

#print axioms height_k10_n05_041

#print axioms evaluate_k10_n05_041

#print axioms chopped_k10_n05_041

#print axioms price_k10_n05_041

#print axioms sheet_k10_n05_041

def z_k10_n05_042 : intRows 5 := ![![36181,36181,42546,42546,42546],![36062,36062,42546,42546,42784],![31470,41600,41600,41600,43730],![36535,36535,41600,41600,43730],![36535,36535,41600,42546,42784]]

def a_k10_n05_042 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_042 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 2 3 .leaf .leaf)))

theorem rows_k10_n05_042 : ∀ i, ∑ j, z_k10_n05_042 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_042 : normalized (scaleRows 200000 z_k10_n05_042) :=
  normalized_of_rows (by decide) rows_k10_n05_042

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_042 : a_k10_n05_042 = fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_042 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_042 : wideNumer (10^18) plan_k10_n05_042 200000 z_k10_n05_042 a_k10_n05_042 = some 84535930479717814836768918213628800000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_042 : Chopped (scaleRows 200000 z_k10_n05_042) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_042 i))) ((84535930479717814836768918213628800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_042]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_042

theorem price_k10_n05_042 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_042)).det = (215758878104000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_042) * (normVol 4 * ((84535930479717814836768918213628800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (1533899991:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_042 hdet (by decide +kernel)

theorem sheet_k10_n05_042 (hf : FiniteKK 10 4) {D_k10_n05_042 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_042)
    (hasc : D_k10_n05_042 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_042, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_042)).det = (215758878104000000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_042) ∩ D_k10_n05_042) ≤ (1533899991:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_042 200000 z_k10_n05_042 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_042 i)) = some 84535930479717814836768918213628800000000000000000000000000 := by
    rw [←height_k10_n05_042]
    exact evaluate_k10_n05_042
  have htracks : tracks 10 D_k10_n05_042 (scaleRows 200000 z_k10_n05_042) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_042 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_042) (D := D_k10_n05_042)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_042 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 84535930479717814836768918213628800000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_042 i)) (Z := z_k10_n05_042) (D := D_k10_n05_042) (t := plan_k10_n05_042)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_042 htracks
  exact hp.trans (price_k10_n05_042 hdet)

#print axioms rows_k10_n05_042

#print axioms normalized_k10_n05_042

#print axioms height_k10_n05_042

#print axioms evaluate_k10_n05_042

#print axioms chopped_k10_n05_042

#print axioms price_k10_n05_042

#print axioms sheet_k10_n05_042

def z_k10_n05_043 : intRows 5 := ![![36181,36181,42546,42546,42546],![31470,41600,41600,41600,43730],![31708,41600,41600,42546,42546],![31470,41600,41600,42546,42784],![36535,36535,41600,42546,42784]]

def a_k10_n05_043 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_043 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 3 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k10_n05_043 : ∀ i, ∑ j, z_k10_n05_043 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_043 : normalized (scaleRows 200000 z_k10_n05_043) :=
  normalized_of_rows (by decide) rows_k10_n05_043

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_043 : a_k10_n05_043 = fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_043 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_043 : wideNumer (10^18) plan_k10_n05_043 200000 z_k10_n05_043 a_k10_n05_043 = some 83737159290047585051205978444477696000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_043 : Chopped (scaleRows 200000 z_k10_n05_043) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_043 i))) ((83737159290047585051205978444477696000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_043]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_043

theorem price_k10_n05_043 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_043)).det = (-215758878104000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_043) * (normVol 4 * ((83737159290047585051205978444477696000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (1519406330:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_043 hdet (by decide +kernel)

theorem sheet_k10_n05_043 (hf : FiniteKK 10 4) {D_k10_n05_043 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_043)
    (hasc : D_k10_n05_043 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_043, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_043)).det = (-215758878104000000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_043) ∩ D_k10_n05_043) ≤ (1519406330:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_043 200000 z_k10_n05_043 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_043 i)) = some 83737159290047585051205978444477696000000000000000000000000 := by
    rw [←height_k10_n05_043]
    exact evaluate_k10_n05_043
  have htracks : tracks 10 D_k10_n05_043 (scaleRows 200000 z_k10_n05_043) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_043 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_043) (D := D_k10_n05_043)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_043 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 83737159290047585051205978444477696000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_043 i)) (Z := z_k10_n05_043) (D := D_k10_n05_043) (t := plan_k10_n05_043)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_043 htracks
  exact hp.trans (price_k10_n05_043 hdet)

#print axioms rows_k10_n05_043

#print axioms normalized_k10_n05_043

#print axioms height_k10_n05_043

#print axioms evaluate_k10_n05_043

#print axioms chopped_k10_n05_043

#print axioms price_k10_n05_043

#print axioms sheet_k10_n05_043

def z_k10_n05_044 : intRows 5 := ![![36181,36181,42546,42546,42546],![31470,41600,41600,41600,43730],![31708,41600,41600,42546,42546],![36654,36654,41600,42546,42546],![36535,36535,41600,42546,42784]]

def a_k10_n05_044 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_044 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)))

theorem rows_k10_n05_044 : ∀ i, ∑ j, z_k10_n05_044 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_044 : normalized (scaleRows 200000 z_k10_n05_044) :=
  normalized_of_rows (by decide) rows_k10_n05_044

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_044 : a_k10_n05_044 = fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_044 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_044 : wideNumer (10^18) plan_k10_n05_044 200000 z_k10_n05_044 a_k10_n05_044 = some 83155462835986328125023336429507456000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_044 : Chopped (scaleRows 200000 z_k10_n05_044) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_044 i))) ((83155462835986328125023336429507456000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_044]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_044

theorem price_k10_n05_044 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_044)).det = (210689715913600000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_044) * (normVol 4 * ((83155462835986328125023336429507456000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (1473401661:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_044 hdet (by decide +kernel)

theorem sheet_k10_n05_044 (hf : FiniteKK 10 4) {D_k10_n05_044 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_044)
    (hasc : D_k10_n05_044 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_044, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_044)).det = (210689715913600000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_044) ∩ D_k10_n05_044) ≤ (1473401661:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_044 200000 z_k10_n05_044 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_044 i)) = some 83155462835986328125023336429507456000000000000000000000000 := by
    rw [←height_k10_n05_044]
    exact evaluate_k10_n05_044
  have htracks : tracks 10 D_k10_n05_044 (scaleRows 200000 z_k10_n05_044) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_044 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_044) (D := D_k10_n05_044)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_044 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 83155462835986328125023336429507456000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_044 i)) (Z := z_k10_n05_044) (D := D_k10_n05_044) (t := plan_k10_n05_044)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_044 htracks
  exact hp.trans (price_k10_n05_044 hdet)

#print axioms rows_k10_n05_044

#print axioms normalized_k10_n05_044

#print axioms height_k10_n05_044

#print axioms evaluate_k10_n05_044

#print axioms chopped_k10_n05_044

#print axioms price_k10_n05_044

#print axioms sheet_k10_n05_044

def z_k10_n05_045 : intRows 5 := ![![36181,36181,42546,42546,42546],![31470,41600,41600,41600,43730],![31708,41600,41600,42546,42546],![32654,41600,41600,41600,42546],![37127,37127,41600,41600,42546]]

def a_k10_n05_045 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_045 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k10_n05_045 : ∀ i, ∑ j, z_k10_n05_045 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_045 : normalized (scaleRows 200000 z_k10_n05_045) :=
  normalized_of_rows (by decide) rows_k10_n05_045

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_045 : a_k10_n05_045 = fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_045 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_045 : wideNumer (10^18) plan_k10_n05_045 200000 z_k10_n05_045 a_k10_n05_045 = some 81160439257892718530285275383342336000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_045 : Chopped (scaleRows 200000 z_k10_n05_045) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_045 i))) ((81160439257892718530285275383342336000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_045]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_045

theorem price_k10_n05_045 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_045)).det = (947900754662400000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_045) * (normVol 4 * ((81160439257892718530285275383342336000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (6469851165:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_045 hdet (by decide +kernel)

theorem sheet_k10_n05_045 (hf : FiniteKK 10 4) {D_k10_n05_045 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_045)
    (hasc : D_k10_n05_045 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_045, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_045)).det = (947900754662400000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_045) ∩ D_k10_n05_045) ≤ (6469851165:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_045 200000 z_k10_n05_045 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_045 i)) = some 81160439257892718530285275383342336000000000000000000000000 := by
    rw [←height_k10_n05_045]
    exact evaluate_k10_n05_045
  have htracks : tracks 10 D_k10_n05_045 (scaleRows 200000 z_k10_n05_045) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_045 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_045) (D := D_k10_n05_045)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_045 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 81160439257892718530285275383342336000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_045 i)) (Z := z_k10_n05_045) (D := D_k10_n05_045) (t := plan_k10_n05_045)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_045 htracks
  exact hp.trans (price_k10_n05_045 hdet)

#print axioms rows_k10_n05_045

#print axioms normalized_k10_n05_045

#print axioms height_k10_n05_045

#print axioms evaluate_k10_n05_045

#print axioms chopped_k10_n05_045

#print axioms price_k10_n05_045

#print axioms sheet_k10_n05_045

def z_k10_n05_046 : intRows 5 := ![![36181,36181,42546,42546,42546],![31470,41600,41600,41600,43730],![31708,41600,41600,42546,42546],![36654,36654,41600,42546,42546],![37127,37127,41600,41600,42546]]

def a_k10_n05_046 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_046 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k10_n05_046 : ∀ i, ∑ j, z_k10_n05_046 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_046 : normalized (scaleRows 200000 z_k10_n05_046) :=
  normalized_of_rows (by decide) rows_k10_n05_046

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_046 : a_k10_n05_046 = fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_046 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_046 : wideNumer (10^18) plan_k10_n05_046 200000 z_k10_n05_046 a_k10_n05_046 = some 81905885183214260528102480286654336000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_046 : Chopped (scaleRows 200000 z_k10_n05_046) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_046 i))) ((81905885183214260528102480286654336000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_046]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_046

theorem price_k10_n05_046 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_046)).det = (-1048137074124800000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_046) * (normVol 4 * ((81905885183214260528102480286654336000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (7219717814:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_046 hdet (by decide +kernel)

theorem sheet_k10_n05_046 (hf : FiniteKK 10 4) {D_k10_n05_046 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_046)
    (hasc : D_k10_n05_046 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_046, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_046)).det = (-1048137074124800000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_046) ∩ D_k10_n05_046) ≤ (7219717814:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_046 200000 z_k10_n05_046 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_046 i)) = some 81905885183214260528102480286654336000000000000000000000000 := by
    rw [←height_k10_n05_046]
    exact evaluate_k10_n05_046
  have htracks : tracks 10 D_k10_n05_046 (scaleRows 200000 z_k10_n05_046) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_046 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_046) (D := D_k10_n05_046)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_046 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 81905885183214260528102480286654336000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_046 i)) (Z := z_k10_n05_046) (D := D_k10_n05_046) (t := plan_k10_n05_046)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_046 htracks
  exact hp.trans (price_k10_n05_046 hdet)

#print axioms rows_k10_n05_046

#print axioms normalized_k10_n05_046

#print axioms height_k10_n05_046

#print axioms evaluate_k10_n05_046

#print axioms chopped_k10_n05_046

#print axioms price_k10_n05_046

#print axioms sheet_k10_n05_046

def z_k10_n05_047 : intRows 5 := ![![36181,36181,42546,42546,42546],![31470,41600,41600,41600,43730],![36535,36535,41600,41600,43730],![36654,36654,41600,42546,42546],![36535,36535,41600,42546,42784]]

def a_k10_n05_047 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_047 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 1 3 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k10_n05_047 : ∀ i, ∑ j, z_k10_n05_047 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_047 : normalized (scaleRows 200000 z_k10_n05_047) :=
  normalized_of_rows (by decide) rows_k10_n05_047

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_047 : a_k10_n05_047 = fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_047 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_047 : wideNumer (10^18) plan_k10_n05_047 200000 z_k10_n05_047 a_k10_n05_047 = some 83185200361677226867113501506373120000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_047 : Chopped (scaleRows 200000 z_k10_n05_047) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_047 i))) ((83185200361677226867113501506373120000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_047]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_047

theorem price_k10_n05_047 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_047)).det = (-215758878104000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_047) * (normVol 4 * ((83185200361677226867113501506373120000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (1509391064:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_047 hdet (by decide +kernel)

theorem sheet_k10_n05_047 (hf : FiniteKK 10 4) {D_k10_n05_047 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_047)
    (hasc : D_k10_n05_047 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_047, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_047)).det = (-215758878104000000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_047) ∩ D_k10_n05_047) ≤ (1509391064:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_047 200000 z_k10_n05_047 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_047 i)) = some 83185200361677226867113501506373120000000000000000000000000 := by
    rw [←height_k10_n05_047]
    exact evaluate_k10_n05_047
  have htracks : tracks 10 D_k10_n05_047 (scaleRows 200000 z_k10_n05_047) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_047 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_047) (D := D_k10_n05_047)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_047 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 83185200361677226867113501506373120000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_047 i)) (Z := z_k10_n05_047) (D := D_k10_n05_047) (t := plan_k10_n05_047)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_047 htracks
  exact hp.trans (price_k10_n05_047 hdet)

#print axioms rows_k10_n05_047

#print axioms normalized_k10_n05_047

#print axioms height_k10_n05_047

#print axioms evaluate_k10_n05_047

#print axioms chopped_k10_n05_047

#print axioms price_k10_n05_047

#print axioms sheet_k10_n05_047

def z_k10_n05_048 : intRows 5 := ![![36181,36181,42546,42546,42546],![31470,41600,41600,41600,43730],![36535,36535,41600,41600,43730],![36654,36654,41600,42546,42546],![37127,37127,41600,41600,42546]]

def a_k10_n05_048 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_048 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 0 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 1 4 (.node 0 1 .leaf .leaf) (.node 1 3 .leaf .leaf)))

theorem rows_k10_n05_048 : ∀ i, ∑ j, z_k10_n05_048 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_048 : normalized (scaleRows 200000 z_k10_n05_048) :=
  normalized_of_rows (by decide) rows_k10_n05_048

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_048 : a_k10_n05_048 = fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_048 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_048 : wideNumer (10^18) plan_k10_n05_048 200000 z_k10_n05_048 a_k10_n05_048 = some 81924432343673716637862320569406976000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_048 : Chopped (scaleRows 200000 z_k10_n05_048) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_048 i))) ((81924432343673716637862320569406976000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_048]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_048

theorem price_k10_n05_048 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_048)).det = (1073355091072000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_048) * (normVol 4 * ((81924432343673716637862320569406976000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (7395097318:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_048 hdet (by decide +kernel)

theorem sheet_k10_n05_048 (hf : FiniteKK 10 4) {D_k10_n05_048 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_048)
    (hasc : D_k10_n05_048 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_048, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_048)).det = (1073355091072000000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_048) ∩ D_k10_n05_048) ≤ (7395097318:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_048 200000 z_k10_n05_048 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_048 i)) = some 81924432343673716637862320569406976000000000000000000000000 := by
    rw [←height_k10_n05_048]
    exact evaluate_k10_n05_048
  have htracks : tracks 10 D_k10_n05_048 (scaleRows 200000 z_k10_n05_048) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_048 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_048) (D := D_k10_n05_048)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_048 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 81924432343673716637862320569406976000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 200000 (z_k10_n05_048 i)) (Z := z_k10_n05_048) (D := D_k10_n05_048) (t := plan_k10_n05_048)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_048 htracks
  exact hp.trans (price_k10_n05_048 hdet)

#print axioms rows_k10_n05_048

#print axioms normalized_k10_n05_048

#print axioms height_k10_n05_048

#print axioms evaluate_k10_n05_048

#print axioms chopped_k10_n05_048

#print axioms price_k10_n05_048

#print axioms sheet_k10_n05_048

def z_k10_n05_049 : intRows 5 := ![![114908,114908,114908,127638,127638],![94410,124800,124800,124800,131190],![95124,124800,124800,127638,127638],![94410,124800,124800,127638,128352],![109605,109605,124800,127638,128352]]

def a_k10_n05_049 : digs 5 := ![-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000]

def plan_k10_n05_049 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 3 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k10_n05_049 : ∀ i, ∑ j, z_k10_n05_049 i j = 600000 := by
  decide +kernel

theorem normalized_k10_n05_049 : normalized (scaleRows 600000 z_k10_n05_049) :=
  normalized_of_rows (by decide) rows_k10_n05_049

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_049 : a_k10_n05_049 = fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_049 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_049 : wideNumer (10^18) plan_k10_n05_049 600000 z_k10_n05_049 a_k10_n05_049 = some 742879179550775680200110786249146752000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_049 : Chopped (scaleRows 600000 z_k10_n05_049) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_049 i))) ((742879179550775680200110786249146752000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k10_n05_049]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_049

theorem price_k10_n05_049 (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_049)).det = (182745489004848000000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k10_n05_049) * (normVol 4 * ((742879179550775680200110786249146752000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (5220391829:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_049 hdet (by decide +kernel)

theorem sheet_k10_n05_049 (hf : FiniteKK 10 4) {D_k10_n05_049 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_049)
    (hasc : D_k10_n05_049 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_049, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_049)).det = (182745489004848000000:ℤ) / (600000^5:ℤ)) :
    sheet 10 (shell (scaleRows 600000 z_k10_n05_049) ∩ D_k10_n05_049) ≤ (5220391829:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_049 600000 z_k10_n05_049 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_049 i)) = some 742879179550775680200110786249146752000000000000000000000000 := by
    rw [←height_k10_n05_049]
    exact evaluate_k10_n05_049
  have htracks : tracks 10 D_k10_n05_049 (scaleRows 600000 z_k10_n05_049) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_049 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k10_n05_049) (D := D_k10_n05_049)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_049 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 742879179550775680200110786249146752000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_049 i)) (Z := z_k10_n05_049) (D := D_k10_n05_049) (t := plan_k10_n05_049)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_049 htracks
  exact hp.trans (price_k10_n05_049 hdet)

#print axioms rows_k10_n05_049

#print axioms normalized_k10_n05_049

#print axioms height_k10_n05_049

#print axioms evaluate_k10_n05_049

#print axioms chopped_k10_n05_049

#print axioms price_k10_n05_049

#print axioms sheet_k10_n05_049

def z_k10_n05_050 : intRows 5 := ![![114908,114908,114908,127638,127638],![94410,124800,124800,124800,131190],![95124,124800,124800,127638,127638],![109962,109962,124800,127638,127638],![109605,109605,124800,127638,128352]]

def a_k10_n05_050 : digs 5 := ![-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000]

def plan_k10_n05_050 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k10_n05_050 : ∀ i, ∑ j, z_k10_n05_050 i j = 600000 := by
  decide +kernel

theorem normalized_k10_n05_050 : normalized (scaleRows 600000 z_k10_n05_050) :=
  normalized_of_rows (by decide) rows_k10_n05_050

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_050 : a_k10_n05_050 = fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_050 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_050 : wideNumer (10^18) plan_k10_n05_050 600000 z_k10_n05_050 a_k10_n05_050 = some 737737386848693273066861649615772032000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_050 : Chopped (scaleRows 600000 z_k10_n05_050) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_050 i))) ((737737386848693273066861649615772032000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k10_n05_050]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_050

theorem price_k10_n05_050 (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_050)).det = (-178451962214803200000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k10_n05_050) * (normVol 4 * ((737737386848693273066861649615772032000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (5062457263:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_050 hdet (by decide +kernel)

theorem sheet_k10_n05_050 (hf : FiniteKK 10 4) {D_k10_n05_050 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_050)
    (hasc : D_k10_n05_050 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_050, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_050)).det = (-178451962214803200000:ℤ) / (600000^5:ℤ)) :
    sheet 10 (shell (scaleRows 600000 z_k10_n05_050) ∩ D_k10_n05_050) ≤ (5062457263:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_050 600000 z_k10_n05_050 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_050 i)) = some 737737386848693273066861649615772032000000000000000000000000 := by
    rw [←height_k10_n05_050]
    exact evaluate_k10_n05_050
  have htracks : tracks 10 D_k10_n05_050 (scaleRows 600000 z_k10_n05_050) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_050 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k10_n05_050) (D := D_k10_n05_050)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_050 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 737737386848693273066861649615772032000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_050 i)) (Z := z_k10_n05_050) (D := D_k10_n05_050) (t := plan_k10_n05_050)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_050 htracks
  exact hp.trans (price_k10_n05_050 hdet)

#print axioms rows_k10_n05_050

#print axioms normalized_k10_n05_050

#print axioms height_k10_n05_050

#print axioms evaluate_k10_n05_050

#print axioms chopped_k10_n05_050

#print axioms price_k10_n05_050

#print axioms sheet_k10_n05_050

def z_k10_n05_051 : intRows 5 := ![![114908,114908,114908,127638,127638],![94410,124800,124800,124800,131190],![95124,124800,124800,127638,127638],![97962,124800,124800,124800,127638],![111381,111381,124800,124800,127638]]

def a_k10_n05_051 : digs 5 := ![-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000]

def plan_k10_n05_051 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k10_n05_051 : ∀ i, ∑ j, z_k10_n05_051 i j = 600000 := by
  decide +kernel

theorem normalized_k10_n05_051 : normalized (scaleRows 600000 z_k10_n05_051) :=
  normalized_of_rows (by decide) rows_k10_n05_051

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_051 : a_k10_n05_051 = fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_051 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_051 : wideNumer (10^18) plan_k10_n05_051 600000 z_k10_n05_051 a_k10_n05_051 = some 719799739222271535450144634442166144000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_051 : Chopped (scaleRows 600000 z_k10_n05_051) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_051 i))) ((719799739222271535450144634442166144000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k10_n05_051]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_051

theorem price_k10_n05_051 (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_051)).det = (-802861919106508800000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k10_n05_051) * (normVol 4 * ((719799739222271535450144634442166144000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (22222391441:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_051 hdet (by decide +kernel)

theorem sheet_k10_n05_051 (hf : FiniteKK 10 4) {D_k10_n05_051 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_051)
    (hasc : D_k10_n05_051 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_051, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_051)).det = (-802861919106508800000:ℤ) / (600000^5:ℤ)) :
    sheet 10 (shell (scaleRows 600000 z_k10_n05_051) ∩ D_k10_n05_051) ≤ (22222391441:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_051 600000 z_k10_n05_051 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_051 i)) = some 719799739222271535450144634442166144000000000000000000000000 := by
    rw [←height_k10_n05_051]
    exact evaluate_k10_n05_051
  have htracks : tracks 10 D_k10_n05_051 (scaleRows 600000 z_k10_n05_051) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_051 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k10_n05_051) (D := D_k10_n05_051)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_051 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 719799739222271535450144634442166144000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_051 i)) (Z := z_k10_n05_051) (D := D_k10_n05_051) (t := plan_k10_n05_051)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_051 htracks
  exact hp.trans (price_k10_n05_051 hdet)

#print axioms rows_k10_n05_051

#print axioms normalized_k10_n05_051

#print axioms height_k10_n05_051

#print axioms evaluate_k10_n05_051

#print axioms chopped_k10_n05_051

#print axioms price_k10_n05_051

#print axioms sheet_k10_n05_051

def z_k10_n05_052 : intRows 5 := ![![114908,114908,114908,127638,127638],![94410,124800,124800,124800,131190],![95124,124800,124800,127638,127638],![109962,109962,124800,127638,127638],![111381,111381,124800,124800,127638]]

def a_k10_n05_052 : digs 5 := ![-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000]

def plan_k10_n05_052 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k10_n05_052 : ∀ i, ∑ j, z_k10_n05_052 i j = 600000 := by
  decide +kernel

theorem normalized_k10_n05_052 : normalized (scaleRows 600000 z_k10_n05_052) :=
  normalized_of_rows (by decide) rows_k10_n05_052

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_052 : a_k10_n05_052 = fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_052 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_052 : wideNumer (10^18) plan_k10_n05_052 600000 z_k10_n05_052 a_k10_n05_052 = some 726552757845935772175914796792708992000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_052 : Chopped (scaleRows 600000 z_k10_n05_052) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_052 i))) ((726552757845935772175914796792708992000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k10_n05_052]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_052

theorem price_k10_n05_052 (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_052)).det = (887761022110617600000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k10_n05_052) * (normVol 4 * ((726552757845935772175914796792708992000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (24802843774:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_052 hdet (by decide +kernel)

theorem sheet_k10_n05_052 (hf : FiniteKK 10 4) {D_k10_n05_052 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_052)
    (hasc : D_k10_n05_052 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_052, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_052)).det = (887761022110617600000:ℤ) / (600000^5:ℤ)) :
    sheet 10 (shell (scaleRows 600000 z_k10_n05_052) ∩ D_k10_n05_052) ≤ (24802843774:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_052 600000 z_k10_n05_052 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_052 i)) = some 726552757845935772175914796792708992000000000000000000000000 := by
    rw [←height_k10_n05_052]
    exact evaluate_k10_n05_052
  have htracks : tracks 10 D_k10_n05_052 (scaleRows 600000 z_k10_n05_052) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_052 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k10_n05_052) (D := D_k10_n05_052)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_052 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 726552757845935772175914796792708992000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_052 i)) (Z := z_k10_n05_052) (D := D_k10_n05_052) (t := plan_k10_n05_052)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_052 htracks
  exact hp.trans (price_k10_n05_052 hdet)

#print axioms rows_k10_n05_052

#print axioms normalized_k10_n05_052

#print axioms height_k10_n05_052

#print axioms evaluate_k10_n05_052

#print axioms chopped_k10_n05_052

#print axioms price_k10_n05_052

#print axioms sheet_k10_n05_052

def z_k10_n05_053 : intRows 5 := ![![114908,114908,114908,127638,127638],![94410,124800,124800,124800,131190],![109605,109605,124800,124800,131190],![109962,109962,124800,127638,127638],![109605,109605,124800,127638,128352]]

def a_k10_n05_053 : digs 5 := ![-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000]

def plan_k10_n05_053 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 0 2 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k10_n05_053 : ∀ i, ∑ j, z_k10_n05_053 i j = 600000 := by
  decide +kernel

theorem normalized_k10_n05_053 : normalized (scaleRows 600000 z_k10_n05_053) :=
  normalized_of_rows (by decide) rows_k10_n05_053

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_053 : a_k10_n05_053 = fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_053 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_053 : wideNumer (10^18) plan_k10_n05_053 600000 z_k10_n05_053 a_k10_n05_053 = some 738026635672634270468196013606071936000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_053 : Chopped (scaleRows 600000 z_k10_n05_053) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_053 i))) ((738026635672634270468196013606071936000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k10_n05_053]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_053

theorem price_k10_n05_053 (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_053)).det = (182745489004848000000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k10_n05_053) * (normVol 4 * ((738026635672634270468196013606071936000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (5186291828:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_053 hdet (by decide +kernel)

theorem sheet_k10_n05_053 (hf : FiniteKK 10 4) {D_k10_n05_053 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_053)
    (hasc : D_k10_n05_053 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_053, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_053)).det = (182745489004848000000:ℤ) / (600000^5:ℤ)) :
    sheet 10 (shell (scaleRows 600000 z_k10_n05_053) ∩ D_k10_n05_053) ≤ (5186291828:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_053 600000 z_k10_n05_053 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_053 i)) = some 738026635672634270468196013606071936000000000000000000000000 := by
    rw [←height_k10_n05_053]
    exact evaluate_k10_n05_053
  have htracks : tracks 10 D_k10_n05_053 (scaleRows 600000 z_k10_n05_053) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_053 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k10_n05_053) (D := D_k10_n05_053)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_053 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 738026635672634270468196013606071936000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_053 i)) (Z := z_k10_n05_053) (D := D_k10_n05_053) (t := plan_k10_n05_053)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_053 htracks
  exact hp.trans (price_k10_n05_053 hdet)

#print axioms rows_k10_n05_053

#print axioms normalized_k10_n05_053

#print axioms height_k10_n05_053

#print axioms evaluate_k10_n05_053

#print axioms chopped_k10_n05_053

#print axioms price_k10_n05_053

#print axioms sheet_k10_n05_053

def z_k10_n05_054 : intRows 5 := ![![114908,114908,114908,127638,127638],![94410,124800,124800,124800,131190],![109605,109605,124800,124800,131190],![109962,109962,124800,127638,127638],![111381,111381,124800,124800,127638]]

def a_k10_n05_054 : digs 5 := ![-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000]

def plan_k10_n05_054 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 0 2 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k10_n05_054 : ∀ i, ∑ j, z_k10_n05_054 i j = 600000 := by
  decide +kernel

theorem normalized_k10_n05_054 : normalized (scaleRows 600000 z_k10_n05_054) :=
  normalized_of_rows (by decide) rows_k10_n05_054

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_054 : a_k10_n05_054 = fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_054 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_054 : wideNumer (10^18) plan_k10_n05_054 600000 z_k10_n05_054 a_k10_n05_054 = some 726912276222818143266684424039886976000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_054 : Chopped (scaleRows 600000 z_k10_n05_054) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_054 i))) ((726912276222818143266684424039886976000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k10_n05_054]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_054

theorem price_k10_n05_054 (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_054)).det = (-909120415889664000000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k10_n05_054) * (normVol 4 * ((726912276222818143266684424039886976000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (25412164806:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_054 hdet (by decide +kernel)

theorem sheet_k10_n05_054 (hf : FiniteKK 10 4) {D_k10_n05_054 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_054)
    (hasc : D_k10_n05_054 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_054, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_054)).det = (-909120415889664000000:ℤ) / (600000^5:ℤ)) :
    sheet 10 (shell (scaleRows 600000 z_k10_n05_054) ∩ D_k10_n05_054) ≤ (25412164806:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_054 600000 z_k10_n05_054 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_054 i)) = some 726912276222818143266684424039886976000000000000000000000000 := by
    rw [←height_k10_n05_054]
    exact evaluate_k10_n05_054
  have htracks : tracks 10 D_k10_n05_054 (scaleRows 600000 z_k10_n05_054) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_054 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k10_n05_054) (D := D_k10_n05_054)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_054 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 726912276222818143266684424039886976000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_054 i)) (Z := z_k10_n05_054) (D := D_k10_n05_054) (t := plan_k10_n05_054)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_054 htracks
  exact hp.trans (price_k10_n05_054 hdet)

#print axioms rows_k10_n05_054

#print axioms normalized_k10_n05_054

#print axioms height_k10_n05_054

#print axioms evaluate_k10_n05_054

#print axioms chopped_k10_n05_054

#print axioms price_k10_n05_054

#print axioms sheet_k10_n05_054

def z_k10_n05_055 : intRows 5 := ![![114908,114908,114908,127638,127638],![114670,114670,114670,127638,128352],![94410,124800,124800,124800,131190],![94410,124800,124800,127638,128352],![109605,109605,124800,127638,128352]]

def a_k10_n05_055 : digs 5 := ![-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000]

def plan_k10_n05_055 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k10_n05_055 : ∀ i, ∑ j, z_k10_n05_055 i j = 600000 := by
  decide +kernel

theorem normalized_k10_n05_055 : normalized (scaleRows 600000 z_k10_n05_055) :=
  normalized_of_rows (by decide) rows_k10_n05_055

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_055 : a_k10_n05_055 = fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_055 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_055 : wideNumer (10^18) plan_k10_n05_055 600000 z_k10_n05_055 a_k10_n05_055 = some 741473101392995342522057138809637760000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_055 : Chopped (scaleRows 600000 z_k10_n05_055) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_055 i))) ((741473101392995342522057138809637760000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k10_n05_055]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_055

theorem price_k10_n05_055 (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_055)).det = (187142317389720000000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k10_n05_055) * (normVol 4 * ((741473101392995342522057138809637760000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (5335875071:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_055 hdet (by decide +kernel)

theorem sheet_k10_n05_055 (hf : FiniteKK 10 4) {D_k10_n05_055 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_055)
    (hasc : D_k10_n05_055 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_055, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_055)).det = (187142317389720000000:ℤ) / (600000^5:ℤ)) :
    sheet 10 (shell (scaleRows 600000 z_k10_n05_055) ∩ D_k10_n05_055) ≤ (5335875071:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_055 600000 z_k10_n05_055 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_055 i)) = some 741473101392995342522057138809637760000000000000000000000000 := by
    rw [←height_k10_n05_055]
    exact evaluate_k10_n05_055
  have htracks : tracks 10 D_k10_n05_055 (scaleRows 600000 z_k10_n05_055) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_055 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k10_n05_055) (D := D_k10_n05_055)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_055 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 741473101392995342522057138809637760000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_055 i)) (Z := z_k10_n05_055) (D := D_k10_n05_055) (t := plan_k10_n05_055)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_055 htracks
  exact hp.trans (price_k10_n05_055 hdet)

#print axioms rows_k10_n05_055

#print axioms normalized_k10_n05_055

#print axioms height_k10_n05_055

#print axioms evaluate_k10_n05_055

#print axioms chopped_k10_n05_055

#print axioms price_k10_n05_055

#print axioms sheet_k10_n05_055

def z_k10_n05_056 : intRows 5 := ![![114908,114908,114908,127638,127638],![114670,114670,114670,127638,128352],![94410,124800,124800,124800,131190],![109605,109605,124800,124800,131190],![109605,109605,124800,127638,128352]]

def a_k10_n05_056 : digs 5 := ![-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000]

def plan_k10_n05_056 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k10_n05_056 : ∀ i, ∑ j, z_k10_n05_056 i j = 600000 := by
  decide +kernel

theorem normalized_k10_n05_056 : normalized (scaleRows 600000 z_k10_n05_056) :=
  normalized_of_rows (by decide) rows_k10_n05_056

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_056 : a_k10_n05_056 = fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_056 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_056 : wideNumer (10^18) plan_k10_n05_056 600000 z_k10_n05_056 a_k10_n05_056 = some 739410848637932996433098905005728640000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_056 : Chopped (scaleRows 600000 z_k10_n05_056) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_056 i))) ((739410848637932996433098905005728640000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k10_n05_056]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_056

theorem price_k10_n05_056 (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_056)).det = (-187142317389720000000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k10_n05_056) * (normVol 4 * ((739410848637932996433098905005728640000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (5321034447:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_056 hdet (by decide +kernel)

theorem sheet_k10_n05_056 (hf : FiniteKK 10 4) {D_k10_n05_056 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_056)
    (hasc : D_k10_n05_056 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_056, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_056)).det = (-187142317389720000000:ℤ) / (600000^5:ℤ)) :
    sheet 10 (shell (scaleRows 600000 z_k10_n05_056) ∩ D_k10_n05_056) ≤ (5321034447:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_056 600000 z_k10_n05_056 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_056 i)) = some 739410848637932996433098905005728640000000000000000000000000 := by
    rw [←height_k10_n05_056]
    exact evaluate_k10_n05_056
  have htracks : tracks 10 D_k10_n05_056 (scaleRows 600000 z_k10_n05_056) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_056 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k10_n05_056) (D := D_k10_n05_056)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_056 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 739410848637932996433098905005728640000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_056 i)) (Z := z_k10_n05_056) (D := D_k10_n05_056) (t := plan_k10_n05_056)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_056 htracks
  exact hp.trans (price_k10_n05_056 hdet)

#print axioms rows_k10_n05_056

#print axioms normalized_k10_n05_056

#print axioms height_k10_n05_056

#print axioms evaluate_k10_n05_056

#print axioms chopped_k10_n05_056

#print axioms price_k10_n05_056

#print axioms sheet_k10_n05_056

def z_k10_n05_057 : intRows 5 := ![![114908,114908,114908,127638,127638],![114670,114670,114670,127638,128352],![94410,124800,124800,124800,131190],![109605,109605,124800,124800,131190],![114670,114670,114670,124800,131190]]

def a_k10_n05_057 : digs 5 := ![-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000]

def plan_k10_n05_057 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k10_n05_057 : ∀ i, ∑ j, z_k10_n05_057 i j = 600000 := by
  decide +kernel

theorem normalized_k10_n05_057 : normalized (scaleRows 600000 z_k10_n05_057) :=
  normalized_of_rows (by decide) rows_k10_n05_057

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_057 : a_k10_n05_057 = fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_057 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_057 : wideNumer (10^18) plan_k10_n05_057 600000 z_k10_n05_057 a_k10_n05_057 = some 738602095387434991796510849023322112000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_057 : Chopped (scaleRows 600000 z_k10_n05_057) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_057 i))) ((738602095387434991796510849023322112000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k10_n05_057]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_057

theorem price_k10_n05_057 (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_057)).det = (187142317389720000000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k10_n05_057) * (normVol 4 * ((738602095387434991796510849023322112000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (5315214403:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_057 hdet (by decide +kernel)

theorem sheet_k10_n05_057 (hf : FiniteKK 10 4) {D_k10_n05_057 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_057)
    (hasc : D_k10_n05_057 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_057, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_057)).det = (187142317389720000000:ℤ) / (600000^5:ℤ)) :
    sheet 10 (shell (scaleRows 600000 z_k10_n05_057) ∩ D_k10_n05_057) ≤ (5315214403:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_057 600000 z_k10_n05_057 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_057 i)) = some 738602095387434991796510849023322112000000000000000000000000 := by
    rw [←height_k10_n05_057]
    exact evaluate_k10_n05_057
  have htracks : tracks 10 D_k10_n05_057 (scaleRows 600000 z_k10_n05_057) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_057 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k10_n05_057) (D := D_k10_n05_057)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_057 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 738602095387434991796510849023322112000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_057 i)) (Z := z_k10_n05_057) (D := D_k10_n05_057) (t := plan_k10_n05_057)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_057 htracks
  exact hp.trans (price_k10_n05_057 hdet)

#print axioms rows_k10_n05_057

#print axioms normalized_k10_n05_057

#print axioms height_k10_n05_057

#print axioms evaluate_k10_n05_057

#print axioms chopped_k10_n05_057

#print axioms price_k10_n05_057

#print axioms sheet_k10_n05_057

def z_k10_n05_058 : intRows 5 := ![![114908,114908,114908,127638,127638],![94410,124800,124800,124800,131190],![97962,124800,124800,124800,127638],![111381,111381,124800,124800,127638],![115854,115854,115854,124800,127638]]

def a_k10_n05_058 : digs 5 := ![-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000]

def plan_k10_n05_058 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k10_n05_058 : ∀ i, ∑ j, z_k10_n05_058 i j = 600000 := by
  decide +kernel

theorem normalized_k10_n05_058 : normalized (scaleRows 600000 z_k10_n05_058) :=
  normalized_of_rows (by decide) rows_k10_n05_058

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_058 : a_k10_n05_058 = fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_058 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_058 : wideNumer (10^18) plan_k10_n05_058 600000 z_k10_n05_058 a_k10_n05_058 = some 707725786728060429390143683063981056000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_058 : Chopped (scaleRows 600000 z_k10_n05_058) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_058 i))) ((707725786728060429390143683063981056000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k10_n05_058]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_058

theorem price_k10_n05_058 (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_058)).det = (726081957978854400000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k10_n05_058) * (normVol 4 * ((707725786728060429390143683063981056000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (19760089820:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_058 hdet (by decide +kernel)

theorem sheet_k10_n05_058 (hf : FiniteKK 10 4) {D_k10_n05_058 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_058)
    (hasc : D_k10_n05_058 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_058, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_058)).det = (726081957978854400000:ℤ) / (600000^5:ℤ)) :
    sheet 10 (shell (scaleRows 600000 z_k10_n05_058) ∩ D_k10_n05_058) ≤ (19760089820:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_058 600000 z_k10_n05_058 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_058 i)) = some 707725786728060429390143683063981056000000000000000000000000 := by
    rw [←height_k10_n05_058]
    exact evaluate_k10_n05_058
  have htracks : tracks 10 D_k10_n05_058 (scaleRows 600000 z_k10_n05_058) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_058 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k10_n05_058) (D := D_k10_n05_058)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_058 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 707725786728060429390143683063981056000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_058 i)) (Z := z_k10_n05_058) (D := D_k10_n05_058) (t := plan_k10_n05_058)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_058 htracks
  exact hp.trans (price_k10_n05_058 hdet)

#print axioms rows_k10_n05_058

#print axioms normalized_k10_n05_058

#print axioms height_k10_n05_058

#print axioms evaluate_k10_n05_058

#print axioms chopped_k10_n05_058

#print axioms price_k10_n05_058

#print axioms sheet_k10_n05_058

def z_k10_n05_059 : intRows 5 := ![![114908,114908,114908,127638,127638],![94410,124800,124800,124800,131190],![109605,109605,124800,124800,131190],![111381,111381,124800,124800,127638],![115854,115854,115854,124800,127638]]

def a_k10_n05_059 : digs 5 := ![-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000]

def plan_k10_n05_059 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k10_n05_059 : ∀ i, ∑ j, z_k10_n05_059 i j = 600000 := by
  decide +kernel

theorem normalized_k10_n05_059 : normalized (scaleRows 600000 z_k10_n05_059) :=
  normalized_of_rows (by decide) rows_k10_n05_059

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_059 : a_k10_n05_059 = fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_059 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_059 : wideNumer (10^18) plan_k10_n05_059 600000 z_k10_n05_059 a_k10_n05_059 = some 717264370482394277349890642217222144000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_059 : Chopped (scaleRows 600000 z_k10_n05_059) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_059 i))) ((717264370482394277349890642217222144000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k10_n05_059]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_059

theorem price_k10_n05_059 (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_059)).det = (-822178653512832000000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k10_n05_059) * (normVol 4 * ((717264370482394277349890642217222144000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (22676901004:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_059 hdet (by decide +kernel)

theorem sheet_k10_n05_059 (hf : FiniteKK 10 4) {D_k10_n05_059 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_059)
    (hasc : D_k10_n05_059 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_059, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_059)).det = (-822178653512832000000:ℤ) / (600000^5:ℤ)) :
    sheet 10 (shell (scaleRows 600000 z_k10_n05_059) ∩ D_k10_n05_059) ≤ (22676901004:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_059 600000 z_k10_n05_059 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_059 i)) = some 717264370482394277349890642217222144000000000000000000000000 := by
    rw [←height_k10_n05_059]
    exact evaluate_k10_n05_059
  have htracks : tracks 10 D_k10_n05_059 (scaleRows 600000 z_k10_n05_059) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_059 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k10_n05_059) (D := D_k10_n05_059)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_059 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 717264370482394277349890642217222144000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_059 i)) (Z := z_k10_n05_059) (D := D_k10_n05_059) (t := plan_k10_n05_059)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_059 htracks
  exact hp.trans (price_k10_n05_059 hdet)

#print axioms rows_k10_n05_059

#print axioms normalized_k10_n05_059

#print axioms height_k10_n05_059

#print axioms evaluate_k10_n05_059

#print axioms chopped_k10_n05_059

#print axioms price_k10_n05_059

#print axioms sheet_k10_n05_059

def z_k10_n05_060 : intRows 5 := ![![114908,114908,114908,127638,127638],![94410,124800,124800,124800,131190],![109605,109605,124800,124800,131190],![114670,114670,114670,124800,131190],![115854,115854,115854,124800,127638]]

def a_k10_n05_060 : digs 5 := ![-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000]

def plan_k10_n05_060 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k10_n05_060 : ∀ i, ∑ j, z_k10_n05_060 i j = 600000 := by
  decide +kernel

theorem normalized_k10_n05_060 : normalized (scaleRows 600000 z_k10_n05_060) :=
  normalized_of_rows (by decide) rows_k10_n05_060

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_060 : a_k10_n05_060 = fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_060 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_060 : wideNumer (10^18) plan_k10_n05_060 600000 z_k10_n05_060 a_k10_n05_060 = some 727569976681712399914814175801000576000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_060 : Chopped (scaleRows 600000 z_k10_n05_060) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_060 i))) ((727569976681712399914814175801000576000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k10_n05_060]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_060

theorem price_k10_n05_060 (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_060)).det = (930993713400960000000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k10_n05_060) * (normVol 4 * ((727569976681712399914814175801000576000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (26047123370:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_060 hdet (by decide +kernel)

theorem sheet_k10_n05_060 (hf : FiniteKK 10 4) {D_k10_n05_060 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_060)
    (hasc : D_k10_n05_060 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_060, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_060)).det = (930993713400960000000:ℤ) / (600000^5:ℤ)) :
    sheet 10 (shell (scaleRows 600000 z_k10_n05_060) ∩ D_k10_n05_060) ≤ (26047123370:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_060 600000 z_k10_n05_060 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_060 i)) = some 727569976681712399914814175801000576000000000000000000000000 := by
    rw [←height_k10_n05_060]
    exact evaluate_k10_n05_060
  have htracks : tracks 10 D_k10_n05_060 (scaleRows 600000 z_k10_n05_060) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_060 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k10_n05_060) (D := D_k10_n05_060)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_060 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 727569976681712399914814175801000576000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_060 i)) (Z := z_k10_n05_060) (D := D_k10_n05_060) (t := plan_k10_n05_060)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_060 htracks
  exact hp.trans (price_k10_n05_060 hdet)

#print axioms rows_k10_n05_060

#print axioms normalized_k10_n05_060

#print axioms height_k10_n05_060

#print axioms evaluate_k10_n05_060

#print axioms chopped_k10_n05_060

#print axioms price_k10_n05_060

#print axioms sheet_k10_n05_060

def z_k10_n05_061 : intRows 5 := ![![229340,229340,229340,229340,282640],![236181,236181,236181,236181,255276],![195924,249600,249600,249600,255276],![222762,222762,249600,249600,255276],![231708,231708,231708,249600,255276]]

def a_k10_n05_061 : digs 5 := ![-70758000000000000,-70758000000000000,-70758000000000000,-70758000000000000,-70758000000000000]

def plan_k10_n05_061 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 2 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k10_n05_061 : ∀ i, ∑ j, z_k10_n05_061 i j = 1200000 := by
  decide +kernel

theorem normalized_k10_n05_061 : normalized (scaleRows 1200000 z_k10_n05_061) :=
  normalized_of_rows (by decide) rows_k10_n05_061

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_061 : a_k10_n05_061 = fun i => ExtD.bitHeight 10 18290559 4 5 1200000 (z_k10_n05_061 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_061 : wideNumer (10^18) plan_k10_n05_061 1200000 z_k10_n05_061 a_k10_n05_061 = some 2919325631673739342420216265229158400000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_061 : Chopped (scaleRows 1200000 z_k10_n05_061) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 1200000 (z_k10_n05_061 i))) ((2919325631673739342420216265229158400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000) := by
  rw [←height_k10_n05_061]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_061

theorem price_k10_n05_061 (hdet : (fullMatrix (scaleRows 1200000 z_k10_n05_061)).det = (211587505620513523200000:ℤ) / (1200000^5:ℤ)) :
    jac (scaleRows 1200000 z_k10_n05_061) * (normVol 4 * ((2919325631673739342420216265229158400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000)) ≤
      (185567039275:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_061 hdet (by decide +kernel)

theorem sheet_k10_n05_061 (hf : FiniteKK 10 4) {D_k10_n05_061 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_061)
    (hasc : D_k10_n05_061 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_061, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 1200000 z_k10_n05_061)).det = (211587505620513523200000:ℤ) / (1200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 1200000 z_k10_n05_061) ∩ D_k10_n05_061) ≤ (185567039275:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_061 1200000 z_k10_n05_061 (fun i => ExtD.bitHeight 10 18290559 4 5 1200000 (z_k10_n05_061 i)) = some 2919325631673739342420216265229158400000000000000000000000000 := by
    rw [←height_k10_n05_061]
    exact evaluate_k10_n05_061
  have htracks : tracks 10 D_k10_n05_061 (scaleRows 1200000 z_k10_n05_061) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 1200000 (z_k10_n05_061 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 1200000) (Z := z_k10_n05_061) (D := D_k10_n05_061)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_061 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 1200000) (e := 7200000000000000)
    (c := 2919325631673739342420216265229158400000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 1200000 (z_k10_n05_061 i)) (Z := z_k10_n05_061) (D := D_k10_n05_061) (t := plan_k10_n05_061)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_061 htracks
  exact hp.trans (price_k10_n05_061 hdet)

#print axioms rows_k10_n05_061

#print axioms normalized_k10_n05_061

#print axioms height_k10_n05_061

#print axioms evaluate_k10_n05_061

#print axioms chopped_k10_n05_061

#print axioms price_k10_n05_061

#print axioms sheet_k10_n05_061

def z_k10_n05_062 : intRows 5 := ![![114670,114670,114670,114670,141320],![94410,124800,124800,124800,131190],![97962,124800,124800,124800,127638],![111381,111381,124800,124800,127638],![115854,115854,115854,124800,127638]]

def a_k10_n05_062 : digs 5 := ![-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000]

def plan_k10_n05_062 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k10_n05_062 : ∀ i, ∑ j, z_k10_n05_062 i j = 600000 := by
  decide +kernel

theorem normalized_k10_n05_062 : normalized (scaleRows 600000 z_k10_n05_062) :=
  normalized_of_rows (by decide) rows_k10_n05_062

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_062 : a_k10_n05_062 = fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_062 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_062 : wideNumer (10^18) plan_k10_n05_062 600000 z_k10_n05_062 a_k10_n05_062 = some 745299600365950027835179641986586240000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_062 : Chopped (scaleRows 600000 z_k10_n05_062) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_062 i))) ((745299600365950027835179641986586240000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k10_n05_062]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_062

theorem price_k10_n05_062 (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_062)).det = (-2591687890882944000000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k10_n05_062) * (normVol 4 * ((745299600365950027835179641986586240000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (74276569439:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_062 hdet (by decide +kernel)

theorem sheet_k10_n05_062 (hf : FiniteKK 10 4) {D_k10_n05_062 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_062)
    (hasc : D_k10_n05_062 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_062, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_062)).det = (-2591687890882944000000:ℤ) / (600000^5:ℤ)) :
    sheet 10 (shell (scaleRows 600000 z_k10_n05_062) ∩ D_k10_n05_062) ≤ (74276569439:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_062 600000 z_k10_n05_062 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_062 i)) = some 745299600365950027835179641986586240000000000000000000000000 := by
    rw [←height_k10_n05_062]
    exact evaluate_k10_n05_062
  have htracks : tracks 10 D_k10_n05_062 (scaleRows 600000 z_k10_n05_062) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_062 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k10_n05_062) (D := D_k10_n05_062)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_062 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 745299600365950027835179641986586240000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_062 i)) (Z := z_k10_n05_062) (D := D_k10_n05_062) (t := plan_k10_n05_062)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_062 htracks
  exact hp.trans (price_k10_n05_062 hdet)

#print axioms rows_k10_n05_062

#print axioms normalized_k10_n05_062

#print axioms height_k10_n05_062

#print axioms evaluate_k10_n05_062

#print axioms chopped_k10_n05_062

#print axioms price_k10_n05_062

#print axioms sheet_k10_n05_062

def z_k10_n05_063 : intRows 5 := ![![114670,114670,114670,114670,141320],![94410,124800,124800,124800,131190],![109605,109605,124800,124800,131190],![111381,111381,124800,124800,127638],![115854,115854,115854,124800,127638]]

def a_k10_n05_063 : digs 5 := ![-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000]

def plan_k10_n05_063 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k10_n05_063 : ∀ i, ∑ j, z_k10_n05_063 i j = 600000 := by
  decide +kernel

theorem normalized_k10_n05_063 : normalized (scaleRows 600000 z_k10_n05_063) :=
  normalized_of_rows (by decide) rows_k10_n05_063

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_063 : a_k10_n05_063 = fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_063 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_063 : wideNumer (10^18) plan_k10_n05_063 600000 z_k10_n05_063 a_k10_n05_063 = some 754600752213216276708892830278399616000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_063 : Chopped (scaleRows 600000 z_k10_n05_063) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_063 i))) ((754600752213216276708892830278399616000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k10_n05_063]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_063

theorem price_k10_n05_063 (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_063)).det = (2934696885160320000000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k10_n05_063) * (normVol 4 * ((754600752213216276708892830278399616000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (85156682498:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_063 hdet (by decide +kernel)

theorem sheet_k10_n05_063 (hf : FiniteKK 10 4) {D_k10_n05_063 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_063)
    (hasc : D_k10_n05_063 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_063, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_063)).det = (2934696885160320000000:ℤ) / (600000^5:ℤ)) :
    sheet 10 (shell (scaleRows 600000 z_k10_n05_063) ∩ D_k10_n05_063) ≤ (85156682498:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_063 600000 z_k10_n05_063 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_063 i)) = some 754600752213216276708892830278399616000000000000000000000000 := by
    rw [←height_k10_n05_063]
    exact evaluate_k10_n05_063
  have htracks : tracks 10 D_k10_n05_063 (scaleRows 600000 z_k10_n05_063) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_063 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k10_n05_063) (D := D_k10_n05_063)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_063 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 754600752213216276708892830278399616000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_063 i)) (Z := z_k10_n05_063) (D := D_k10_n05_063) (t := plan_k10_n05_063)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_063 htracks
  exact hp.trans (price_k10_n05_063 hdet)

#print axioms rows_k10_n05_063

#print axioms normalized_k10_n05_063

#print axioms height_k10_n05_063

#print axioms evaluate_k10_n05_063

#print axioms chopped_k10_n05_063

#print axioms price_k10_n05_063

#print axioms sheet_k10_n05_063

def z_k10_n05_064 : intRows 5 := ![![114670,114670,114670,114670,141320],![94410,124800,124800,124800,131190],![109605,109605,124800,124800,131190],![114670,114670,114670,124800,131190],![115854,115854,115854,124800,127638]]

def a_k10_n05_064 : digs 5 := ![-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000]

def plan_k10_n05_064 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k10_n05_064 : ∀ i, ∑ j, z_k10_n05_064 i j = 600000 := by
  decide +kernel

theorem normalized_k10_n05_064 : normalized (scaleRows 600000 z_k10_n05_064) :=
  normalized_of_rows (by decide) rows_k10_n05_064

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_064 : a_k10_n05_064 = fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_064 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_064 : wideNumer (10^18) plan_k10_n05_064 600000 z_k10_n05_064 a_k10_n05_064 = some 765234334392795875634308700554578176000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_064 : Chopped (scaleRows 600000 z_k10_n05_064) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_064 i))) ((765234334392795875634308700554578176000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k10_n05_064]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_064

theorem price_k10_n05_064 (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_064)).det = (-3323103000969600000000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k10_n05_064) * (normVol 4 * ((765234334392795875634308700554578176000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (97785959020:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_064 hdet (by decide +kernel)

theorem sheet_k10_n05_064 (hf : FiniteKK 10 4) {D_k10_n05_064 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_064)
    (hasc : D_k10_n05_064 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_064, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_064)).det = (-3323103000969600000000:ℤ) / (600000^5:ℤ)) :
    sheet 10 (shell (scaleRows 600000 z_k10_n05_064) ∩ D_k10_n05_064) ≤ (97785959020:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_064 600000 z_k10_n05_064 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_064 i)) = some 765234334392795875634308700554578176000000000000000000000000 := by
    rw [←height_k10_n05_064]
    exact evaluate_k10_n05_064
  have htracks : tracks 10 D_k10_n05_064 (scaleRows 600000 z_k10_n05_064) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_064 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k10_n05_064) (D := D_k10_n05_064)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_064 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 765234334392795875634308700554578176000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 4 5 600000 (z_k10_n05_064 i)) (Z := z_k10_n05_064) (D := D_k10_n05_064) (t := plan_k10_n05_064)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_064 htracks
  exact hp.trans (price_k10_n05_064 hdet)

#print axioms rows_k10_n05_064

#print axioms normalized_k10_n05_064

#print axioms height_k10_n05_064

#print axioms evaluate_k10_n05_064

#print axioms chopped_k10_n05_064

#print axioms price_k10_n05_064

#print axioms sheet_k10_n05_064

def z_k10_n05_065 : intRows 5 := ![![14908,21273,21273,21273,21273],![16800,20800,20800,20800,20800],![15381,20800,21273,21273,21273],![15854,20800,20800,21273,21273],![16327,20800,20800,20800,21273]]

def a_k10_n05_065 : digs 5 := ![-5896500000000000,-5896500000000000,-5896500000000000,-5896500000000000,-5896500000000000]

def plan_k10_n05_065 : MidPlan 5 3 := (.node 0 1 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k10_n05_065 : ∀ i, ∑ j, z_k10_n05_065 i j = 100000 := by
  decide +kernel

theorem normalized_k10_n05_065 : normalized (scaleRows 100000 z_k10_n05_065) :=
  normalized_of_rows (by decide) rows_k10_n05_065

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_065 : a_k10_n05_065 = fun i => ExtD.bitHeight 10 18290559 5 5 100000 (z_k10_n05_065 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_065 : wideNumer (10^18) plan_k10_n05_065 100000 z_k10_n05_065 a_k10_n05_065 = some 20708578003375496853816019098560928000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_065 : Chopped (scaleRows 100000 z_k10_n05_065) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 100000 (z_k10_n05_065 i))) ((20708578003375496853816019098560928000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k10_n05_065]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_065

theorem price_k10_n05_065 (hdet : (fullMatrix (scaleRows 100000 z_k10_n05_065)).det = (-5005466544100000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k10_n05_065) * (normVol 4 * ((20708578003375496853816019098560928000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (1115814095:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_065 hdet (by decide +kernel)

theorem sheet_k10_n05_065 (hf : FiniteKK 10 4) {D_k10_n05_065 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_065)
    (hasc : D_k10_n05_065 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_065, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k10_n05_065)).det = (-5005466544100000:ℤ) / (100000^5:ℤ)) :
    sheet 10 (shell (scaleRows 100000 z_k10_n05_065) ∩ D_k10_n05_065) ≤ (1115814095:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_065 100000 z_k10_n05_065 (fun i => ExtD.bitHeight 10 18290559 5 5 100000 (z_k10_n05_065 i)) = some 20708578003375496853816019098560928000000000000000000000000 := by
    rw [←height_k10_n05_065]
    exact evaluate_k10_n05_065
  have htracks : tracks 10 D_k10_n05_065 (scaleRows 100000 z_k10_n05_065) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 100000 (z_k10_n05_065 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k10_n05_065) (D := D_k10_n05_065)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_065 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 20708578003375496853816019098560928000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 5 5 100000 (z_k10_n05_065 i)) (Z := z_k10_n05_065) (D := D_k10_n05_065) (t := plan_k10_n05_065)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_065 htracks
  exact hp.trans (price_k10_n05_065 hdet)

#print axioms rows_k10_n05_065

#print axioms normalized_k10_n05_065

#print axioms height_k10_n05_065

#print axioms evaluate_k10_n05_065

#print axioms chopped_k10_n05_065

#print axioms price_k10_n05_065

#print axioms sheet_k10_n05_065

def z_k10_n05_066 : intRows 5 := ![![36181,36181,42546,42546,42546],![33600,41600,41600,41600,41600],![30762,41600,42546,42546,42546],![31708,41600,41600,42546,42546],![32654,41600,41600,41600,42546]]

def a_k10_n05_066 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_066 : MidPlan 5 3 := (.node 0 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 3 (.node 0 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k10_n05_066 : ∀ i, ∑ j, z_k10_n05_066 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_066 : normalized (scaleRows 200000 z_k10_n05_066) :=
  normalized_of_rows (by decide) rows_k10_n05_066

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_066 : a_k10_n05_066 = fun i => ExtD.bitHeight 10 18290559 5 5 200000 (z_k10_n05_066 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_066 : wideNumer (10^18) plan_k10_n05_066 200000 z_k10_n05_066 a_k10_n05_066 = some 81349694332153637066574307826637312000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_066 : Chopped (scaleRows 200000 z_k10_n05_066) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 200000 (z_k10_n05_066 i))) ((81349694332153637066574307826637312000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_066]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_066

theorem price_k10_n05_066 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_066)).det = (917534822916800000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_066) * (normVol 4 * ((81349694332153637066574307826637312000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (6277193459:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_066 hdet (by decide +kernel)

theorem sheet_k10_n05_066 (hf : FiniteKK 10 4) {D_k10_n05_066 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_066)
    (hasc : D_k10_n05_066 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_066, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_066)).det = (917534822916800000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_066) ∩ D_k10_n05_066) ≤ (6277193459:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_066 200000 z_k10_n05_066 (fun i => ExtD.bitHeight 10 18290559 5 5 200000 (z_k10_n05_066 i)) = some 81349694332153637066574307826637312000000000000000000000000 := by
    rw [←height_k10_n05_066]
    exact evaluate_k10_n05_066
  have htracks : tracks 10 D_k10_n05_066 (scaleRows 200000 z_k10_n05_066) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 200000 (z_k10_n05_066 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_066) (D := D_k10_n05_066)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_066 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 81349694332153637066574307826637312000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 5 5 200000 (z_k10_n05_066 i)) (Z := z_k10_n05_066) (D := D_k10_n05_066) (t := plan_k10_n05_066)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_066 htracks
  exact hp.trans (price_k10_n05_066 hdet)

#print axioms rows_k10_n05_066

#print axioms normalized_k10_n05_066

#print axioms height_k10_n05_066

#print axioms evaluate_k10_n05_066

#print axioms chopped_k10_n05_066

#print axioms price_k10_n05_066

#print axioms sheet_k10_n05_066

def z_k10_n05_067 : intRows 5 := ![![36181,36181,42546,42546,42546],![33600,41600,41600,41600,41600],![31708,41600,41600,42546,42546],![32654,41600,41600,41600,42546],![37127,37127,41600,41600,42546]]

def a_k10_n05_067 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_067 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k10_n05_067 : ∀ i, ∑ j, z_k10_n05_067 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_067 : normalized (scaleRows 200000 z_k10_n05_067) :=
  normalized_of_rows (by decide) rows_k10_n05_067

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_067 : a_k10_n05_067 = fun i => ExtD.bitHeight 10 18290559 5 5 200000 (z_k10_n05_067 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_067 : wideNumer (10^18) plan_k10_n05_067 200000 z_k10_n05_067 a_k10_n05_067 = some 78889640588695542838929561559900800000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_067 : Chopped (scaleRows 200000 z_k10_n05_067) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 200000 (z_k10_n05_067 i))) ((78889640588695542838929561559900800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_067]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_067

theorem price_k10_n05_067 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_067)).det = (-757359893505600000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_067) * (normVol 4 * ((78889640588695542838929561559900800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (5024690460:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_067 hdet (by decide +kernel)

theorem sheet_k10_n05_067 (hf : FiniteKK 10 4) {D_k10_n05_067 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_067)
    (hasc : D_k10_n05_067 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_067, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_067)).det = (-757359893505600000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_067) ∩ D_k10_n05_067) ≤ (5024690460:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_067 200000 z_k10_n05_067 (fun i => ExtD.bitHeight 10 18290559 5 5 200000 (z_k10_n05_067 i)) = some 78889640588695542838929561559900800000000000000000000000000 := by
    rw [←height_k10_n05_067]
    exact evaluate_k10_n05_067
  have htracks : tracks 10 D_k10_n05_067 (scaleRows 200000 z_k10_n05_067) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 200000 (z_k10_n05_067 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_067) (D := D_k10_n05_067)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_067 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 78889640588695542838929561559900800000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 5 5 200000 (z_k10_n05_067 i)) (Z := z_k10_n05_067) (D := D_k10_n05_067) (t := plan_k10_n05_067)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_067 htracks
  exact hp.trans (price_k10_n05_067 hdet)

#print axioms rows_k10_n05_067

#print axioms normalized_k10_n05_067

#print axioms height_k10_n05_067

#print axioms evaluate_k10_n05_067

#print axioms chopped_k10_n05_067

#print axioms price_k10_n05_067

#print axioms sheet_k10_n05_067

def z_k10_n05_068 : intRows 5 := ![![36181,36181,42546,42546,42546],![33600,41600,41600,41600,41600],![31708,41600,41600,42546,42546],![36654,36654,41600,42546,42546],![37127,37127,41600,41600,42546]]

def a_k10_n05_068 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_068 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 3 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 2 4 .leaf .leaf)))

theorem rows_k10_n05_068 : ∀ i, ∑ j, z_k10_n05_068 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_068 : normalized (scaleRows 200000 z_k10_n05_068) :=
  normalized_of_rows (by decide) rows_k10_n05_068

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_068 : a_k10_n05_068 = fun i => ExtD.bitHeight 10 18290559 5 5 200000 (z_k10_n05_068 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_068 : wideNumer (10^18) plan_k10_n05_068 200000 z_k10_n05_068 a_k10_n05_068 = some 79610854201711652789667395831290752000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_068 : Chopped (scaleRows 200000 z_k10_n05_068) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 200000 (z_k10_n05_068 i))) ((79610854201711652789667395831290752000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_068]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_068

theorem price_k10_n05_068 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_068)).det = (837447358211200000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_068) * (normVol 4 * ((79610854201711652789667395831290752000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (5606822828:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_068 hdet (by decide +kernel)

theorem sheet_k10_n05_068 (hf : FiniteKK 10 4) {D_k10_n05_068 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_068)
    (hasc : D_k10_n05_068 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_068, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_068)).det = (837447358211200000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_068) ∩ D_k10_n05_068) ≤ (5606822828:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_068 200000 z_k10_n05_068 (fun i => ExtD.bitHeight 10 18290559 5 5 200000 (z_k10_n05_068 i)) = some 79610854201711652789667395831290752000000000000000000000000 := by
    rw [←height_k10_n05_068]
    exact evaluate_k10_n05_068
  have htracks : tracks 10 D_k10_n05_068 (scaleRows 200000 z_k10_n05_068) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 200000 (z_k10_n05_068 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_068) (D := D_k10_n05_068)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_068 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 79610854201711652789667395831290752000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 5 5 200000 (z_k10_n05_068 i)) (Z := z_k10_n05_068) (D := D_k10_n05_068) (t := plan_k10_n05_068)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_068 htracks
  exact hp.trans (price_k10_n05_068 hdet)

#print axioms rows_k10_n05_068

#print axioms normalized_k10_n05_068

#print axioms height_k10_n05_068

#print axioms evaluate_k10_n05_068

#print axioms chopped_k10_n05_068

#print axioms price_k10_n05_068

#print axioms sheet_k10_n05_068

def z_k10_n05_069 : intRows 5 := ![![36181,36181,42546,42546,42546],![33600,41600,41600,41600,41600],![37600,37600,41600,41600,41600],![36654,36654,41600,42546,42546],![37127,37127,41600,41600,42546]]

def a_k10_n05_069 : digs 5 := ![-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000,-11793000000000000]

def plan_k10_n05_069 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 0 2 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k10_n05_069 : ∀ i, ∑ j, z_k10_n05_069 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n05_069 : normalized (scaleRows 200000 z_k10_n05_069) :=
  normalized_of_rows (by decide) rows_k10_n05_069

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_069 : a_k10_n05_069 = fun i => ExtD.bitHeight 10 18290559 5 5 200000 (z_k10_n05_069 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_069 : wideNumer (10^18) plan_k10_n05_069 200000 z_k10_n05_069 a_k10_n05_069 = some 77472791077382626651005862157248512000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_069 : Chopped (scaleRows 200000 z_k10_n05_069) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 200000 (z_k10_n05_069 i))) ((77472791077382626651005862157248512000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k10_n05_069]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_069

theorem price_k10_n05_069 (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_069)).det = (-677272428800000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k10_n05_069) * (normVol 4 * ((77472791077382626651005862157248512000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (4412651515:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_069 hdet (by decide +kernel)

theorem sheet_k10_n05_069 (hf : FiniteKK 10 4) {D_k10_n05_069 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_069)
    (hasc : D_k10_n05_069 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_069, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n05_069)).det = (-677272428800000000:ℤ) / (200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n05_069) ∩ D_k10_n05_069) ≤ (4412651515:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_069 200000 z_k10_n05_069 (fun i => ExtD.bitHeight 10 18290559 5 5 200000 (z_k10_n05_069 i)) = some 77472791077382626651005862157248512000000000000000000000000 := by
    rw [←height_k10_n05_069]
    exact evaluate_k10_n05_069
  have htracks : tracks 10 D_k10_n05_069 (scaleRows 200000 z_k10_n05_069) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 200000 (z_k10_n05_069 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k10_n05_069) (D := D_k10_n05_069)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_069 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 77472791077382626651005862157248512000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 5 5 200000 (z_k10_n05_069 i)) (Z := z_k10_n05_069) (D := D_k10_n05_069) (t := plan_k10_n05_069)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_069 htracks
  exact hp.trans (price_k10_n05_069 hdet)

#print axioms rows_k10_n05_069

#print axioms normalized_k10_n05_069

#print axioms height_k10_n05_069

#print axioms evaluate_k10_n05_069

#print axioms chopped_k10_n05_069

#print axioms price_k10_n05_069

#print axioms sheet_k10_n05_069

def z_k10_n05_070 : intRows 5 := ![![114908,114908,114908,127638,127638],![100800,124800,124800,124800,124800],![95124,124800,124800,127638,127638],![97962,124800,124800,124800,127638],![111381,111381,124800,124800,127638]]

def a_k10_n05_070 : digs 5 := ![-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000]

def plan_k10_n05_070 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k10_n05_070 : ∀ i, ∑ j, z_k10_n05_070 i j = 600000 := by
  decide +kernel

theorem normalized_k10_n05_070 : normalized (scaleRows 600000 z_k10_n05_070) :=
  normalized_of_rows (by decide) rows_k10_n05_070

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_070 : a_k10_n05_070 = fun i => ExtD.bitHeight 10 18290559 5 5 600000 (z_k10_n05_070 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_070 : wideNumer (10^18) plan_k10_n05_070 600000 z_k10_n05_070 a_k10_n05_070 = some 699658916541169030393979059762011264000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_070 : Chopped (scaleRows 600000 z_k10_n05_070) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 600000 (z_k10_n05_070 i))) ((699658916541169030393979059762011264000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k10_n05_070]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_070

theorem price_k10_n05_070 (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_070)).det = (641475823880707200000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k10_n05_070) * (normVol 4 * ((699658916541169030393979059762011264000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (17258574260:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_070 hdet (by decide +kernel)

theorem sheet_k10_n05_070 (hf : FiniteKK 10 4) {D_k10_n05_070 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_070)
    (hasc : D_k10_n05_070 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_070, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_070)).det = (641475823880707200000:ℤ) / (600000^5:ℤ)) :
    sheet 10 (shell (scaleRows 600000 z_k10_n05_070) ∩ D_k10_n05_070) ≤ (17258574260:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_070 600000 z_k10_n05_070 (fun i => ExtD.bitHeight 10 18290559 5 5 600000 (z_k10_n05_070 i)) = some 699658916541169030393979059762011264000000000000000000000000 := by
    rw [←height_k10_n05_070]
    exact evaluate_k10_n05_070
  have htracks : tracks 10 D_k10_n05_070 (scaleRows 600000 z_k10_n05_070) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 600000 (z_k10_n05_070 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k10_n05_070) (D := D_k10_n05_070)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_070 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 699658916541169030393979059762011264000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 5 5 600000 (z_k10_n05_070 i)) (Z := z_k10_n05_070) (D := D_k10_n05_070) (t := plan_k10_n05_070)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_070 htracks
  exact hp.trans (price_k10_n05_070 hdet)

#print axioms rows_k10_n05_070

#print axioms normalized_k10_n05_070

#print axioms height_k10_n05_070

#print axioms evaluate_k10_n05_070

#print axioms chopped_k10_n05_070

#print axioms price_k10_n05_070

#print axioms sheet_k10_n05_070

def z_k10_n05_071 : intRows 5 := ![![114908,114908,114908,127638,127638],![100800,124800,124800,124800,124800],![95124,124800,124800,127638,127638],![109962,109962,124800,127638,127638],![111381,111381,124800,124800,127638]]

def a_k10_n05_071 : digs 5 := ![-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000]

def plan_k10_n05_071 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 3 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k10_n05_071 : ∀ i, ∑ j, z_k10_n05_071 i j = 600000 := by
  decide +kernel

theorem normalized_k10_n05_071 : normalized (scaleRows 600000 z_k10_n05_071) :=
  normalized_of_rows (by decide) rows_k10_n05_071

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_071 : a_k10_n05_071 = fun i => ExtD.bitHeight 10 18290559 5 5 600000 (z_k10_n05_071 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_071 : wideNumer (10^18) plan_k10_n05_071 600000 z_k10_n05_071 a_k10_n05_071 = some 706248203742078382402937616733311744000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_071 : Chopped (scaleRows 600000 z_k10_n05_071) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 600000 (z_k10_n05_071 i))) ((706248203742078382402937616733311744000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k10_n05_071]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_071

theorem price_k10_n05_071 (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_071)).det = (-709309059895814400000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k10_n05_071) * (normVol 4 * ((706248203742078382402937616733311744000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (19263318816:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_071 hdet (by decide +kernel)

theorem sheet_k10_n05_071 (hf : FiniteKK 10 4) {D_k10_n05_071 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_071)
    (hasc : D_k10_n05_071 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_071, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_071)).det = (-709309059895814400000:ℤ) / (600000^5:ℤ)) :
    sheet 10 (shell (scaleRows 600000 z_k10_n05_071) ∩ D_k10_n05_071) ≤ (19263318816:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_071 600000 z_k10_n05_071 (fun i => ExtD.bitHeight 10 18290559 5 5 600000 (z_k10_n05_071 i)) = some 706248203742078382402937616733311744000000000000000000000000 := by
    rw [←height_k10_n05_071]
    exact evaluate_k10_n05_071
  have htracks : tracks 10 D_k10_n05_071 (scaleRows 600000 z_k10_n05_071) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 600000 (z_k10_n05_071 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k10_n05_071) (D := D_k10_n05_071)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_071 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 706248203742078382402937616733311744000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 5 5 600000 (z_k10_n05_071 i)) (Z := z_k10_n05_071) (D := D_k10_n05_071) (t := plan_k10_n05_071)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_071 htracks
  exact hp.trans (price_k10_n05_071 hdet)

#print axioms rows_k10_n05_071

#print axioms normalized_k10_n05_071

#print axioms height_k10_n05_071

#print axioms evaluate_k10_n05_071

#print axioms chopped_k10_n05_071

#print axioms price_k10_n05_071

#print axioms sheet_k10_n05_071

def z_k10_n05_072 : intRows 5 := ![![114908,114908,114908,127638,127638],![100800,124800,124800,124800,124800],![112800,112800,124800,124800,124800],![109962,109962,124800,127638,127638],![111381,111381,124800,124800,127638]]

def a_k10_n05_072 : digs 5 := ![-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000]

def plan_k10_n05_072 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k10_n05_072 : ∀ i, ∑ j, z_k10_n05_072 i j = 600000 := by
  decide +kernel

theorem normalized_k10_n05_072 : normalized (scaleRows 600000 z_k10_n05_072) :=
  normalized_of_rows (by decide) rows_k10_n05_072

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_072 : a_k10_n05_072 = fun i => ExtD.bitHeight 10 18290559 5 5 600000 (z_k10_n05_072 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_072 : wideNumer (10^18) plan_k10_n05_072 600000 z_k10_n05_072 a_k10_n05_072 = some 687584835890975535551371240824849408000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_072 : Chopped (scaleRows 600000 z_k10_n05_072) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 600000 (z_k10_n05_072 i))) ((687584835890975535551371240824849408000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k10_n05_072]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_072

theorem price_k10_n05_072 (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_072)).det = (573642587865600000000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k10_n05_072) * (normVol 4 * ((687584835890975535551371240824849408000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (15167217883:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_072 hdet (by decide +kernel)

theorem sheet_k10_n05_072 (hf : FiniteKK 10 4) {D_k10_n05_072 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_072)
    (hasc : D_k10_n05_072 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_072, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_072)).det = (573642587865600000000:ℤ) / (600000^5:ℤ)) :
    sheet 10 (shell (scaleRows 600000 z_k10_n05_072) ∩ D_k10_n05_072) ≤ (15167217883:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_072 600000 z_k10_n05_072 (fun i => ExtD.bitHeight 10 18290559 5 5 600000 (z_k10_n05_072 i)) = some 687584835890975535551371240824849408000000000000000000000000 := by
    rw [←height_k10_n05_072]
    exact evaluate_k10_n05_072
  have htracks : tracks 10 D_k10_n05_072 (scaleRows 600000 z_k10_n05_072) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 600000 (z_k10_n05_072 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k10_n05_072) (D := D_k10_n05_072)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_072 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 687584835890975535551371240824849408000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 5 5 600000 (z_k10_n05_072 i)) (Z := z_k10_n05_072) (D := D_k10_n05_072) (t := plan_k10_n05_072)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_072 htracks
  exact hp.trans (price_k10_n05_072 hdet)

#print axioms rows_k10_n05_072

#print axioms normalized_k10_n05_072

#print axioms height_k10_n05_072

#print axioms evaluate_k10_n05_072

#print axioms chopped_k10_n05_072

#print axioms price_k10_n05_072

#print axioms sheet_k10_n05_072

def z_k10_n05_073 : intRows 5 := ![![114908,114908,114908,127638,127638],![100800,124800,124800,124800,124800],![97962,124800,124800,124800,127638],![111381,111381,124800,124800,127638],![115854,115854,115854,124800,127638]]

def a_k10_n05_073 : digs 5 := ![-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000]

def plan_k10_n05_073 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k10_n05_073 : ∀ i, ∑ j, z_k10_n05_073 i j = 600000 := by
  decide +kernel

theorem normalized_k10_n05_073 : normalized (scaleRows 600000 z_k10_n05_073) :=
  normalized_of_rows (by decide) rows_k10_n05_073

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_073 : a_k10_n05_073 = fun i => ExtD.bitHeight 10 18290559 5 5 600000 (z_k10_n05_073 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_073 : wideNumer (10^18) plan_k10_n05_073 600000 z_k10_n05_073 a_k10_n05_073 = some 687859350603217758213175293234277248000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_073 : Chopped (scaleRows 600000 z_k10_n05_073) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 600000 (z_k10_n05_073 i))) ((687859350603217758213175293234277248000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k10_n05_073]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_073

theorem price_k10_n05_073 (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_073)).det = (-580129672506753600000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k10_n05_073) * (normVol 4 * ((687859350603217758213175293234277248000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (15344861533:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_073 hdet (by decide +kernel)

theorem sheet_k10_n05_073 (hf : FiniteKK 10 4) {D_k10_n05_073 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_073)
    (hasc : D_k10_n05_073 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_073, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_073)).det = (-580129672506753600000:ℤ) / (600000^5:ℤ)) :
    sheet 10 (shell (scaleRows 600000 z_k10_n05_073) ∩ D_k10_n05_073) ≤ (15344861533:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_073 600000 z_k10_n05_073 (fun i => ExtD.bitHeight 10 18290559 5 5 600000 (z_k10_n05_073 i)) = some 687859350603217758213175293234277248000000000000000000000000 := by
    rw [←height_k10_n05_073]
    exact evaluate_k10_n05_073
  have htracks : tracks 10 D_k10_n05_073 (scaleRows 600000 z_k10_n05_073) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 600000 (z_k10_n05_073 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k10_n05_073) (D := D_k10_n05_073)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_073 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 687859350603217758213175293234277248000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 5 5 600000 (z_k10_n05_073 i)) (Z := z_k10_n05_073) (D := D_k10_n05_073) (t := plan_k10_n05_073)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_073 htracks
  exact hp.trans (price_k10_n05_073 hdet)

#print axioms rows_k10_n05_073

#print axioms normalized_k10_n05_073

#print axioms height_k10_n05_073

#print axioms evaluate_k10_n05_073

#print axioms chopped_k10_n05_073

#print axioms price_k10_n05_073

#print axioms sheet_k10_n05_073

def z_k10_n05_074 : intRows 5 := ![![114908,114908,114908,127638,127638],![100800,124800,124800,124800,124800],![112800,112800,124800,124800,124800],![111381,111381,124800,124800,127638],![115854,115854,115854,124800,127638]]

def a_k10_n05_074 : digs 5 := ![-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000,-35379000000000000]

def plan_k10_n05_074 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 3 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k10_n05_074 : ∀ i, ∑ j, z_k10_n05_074 i j = 600000 := by
  decide +kernel

theorem normalized_k10_n05_074 : normalized (scaleRows 600000 z_k10_n05_074) :=
  normalized_of_rows (by decide) rows_k10_n05_074

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_074 : a_k10_n05_074 = fun i => ExtD.bitHeight 10 18290559 5 5 600000 (z_k10_n05_074 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_074 : wideNumer (10^18) plan_k10_n05_074 600000 z_k10_n05_074 a_k10_n05_074 = some 678321781874602191270268348807480320000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_074 : Chopped (scaleRows 600000 z_k10_n05_074) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 600000 (z_k10_n05_074 i))) ((678321781874602191270268348807480320000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k10_n05_074]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_074

theorem price_k10_n05_074 (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_074)).det = (518783521132800000000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k10_n05_074) * (normVol 4 * ((678321781874602191270268348807480320000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (13531943779:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_074 hdet (by decide +kernel)

theorem sheet_k10_n05_074 (hf : FiniteKK 10 4) {D_k10_n05_074 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_074)
    (hasc : D_k10_n05_074 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_074, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k10_n05_074)).det = (518783521132800000000:ℤ) / (600000^5:ℤ)) :
    sheet 10 (shell (scaleRows 600000 z_k10_n05_074) ∩ D_k10_n05_074) ≤ (13531943779:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_074 600000 z_k10_n05_074 (fun i => ExtD.bitHeight 10 18290559 5 5 600000 (z_k10_n05_074 i)) = some 678321781874602191270268348807480320000000000000000000000000 := by
    rw [←height_k10_n05_074]
    exact evaluate_k10_n05_074
  have htracks : tracks 10 D_k10_n05_074 (scaleRows 600000 z_k10_n05_074) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 600000 (z_k10_n05_074 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k10_n05_074) (D := D_k10_n05_074)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_074 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 678321781874602191270268348807480320000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 5 5 600000 (z_k10_n05_074 i)) (Z := z_k10_n05_074) (D := D_k10_n05_074) (t := plan_k10_n05_074)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_074 htracks
  exact hp.trans (price_k10_n05_074 hdet)

#print axioms rows_k10_n05_074

#print axioms normalized_k10_n05_074

#print axioms height_k10_n05_074

#print axioms evaluate_k10_n05_074

#print axioms chopped_k10_n05_074

#print axioms price_k10_n05_074

#print axioms sheet_k10_n05_074

def z_k10_n05_075 : intRows 5 := ![![57454,57454,57454,63819,63819],![50400,62400,62400,62400,62400],![56400,56400,62400,62400,62400],![58400,58400,58400,62400,62400],![57927,57927,57927,62400,63819]]

def a_k10_n05_075 : digs 5 := ![-17689500000000000,-17689500000000000,-17689500000000000,-17689500000000000,-17689500000000000]

def plan_k10_n05_075 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k10_n05_075 : ∀ i, ∑ j, z_k10_n05_075 i j = 300000 := by
  decide +kernel

theorem normalized_k10_n05_075 : normalized (scaleRows 300000 z_k10_n05_075) :=
  normalized_of_rows (by decide) rows_k10_n05_075

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_075 : a_k10_n05_075 = fun i => ExtD.bitHeight 10 18290559 5 5 300000 (z_k10_n05_075 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_075 : wideNumer (10^18) plan_k10_n05_075 300000 z_k10_n05_075 a_k10_n05_075 = some 167459492439645356085086695113542592000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_075 : Chopped (scaleRows 300000 z_k10_n05_075) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 300000 (z_k10_n05_075 i))) ((167459492439645356085086695113542592000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k10_n05_075]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_075

theorem price_k10_n05_075 (hdet : (fullMatrix (scaleRows 300000 z_k10_n05_075)).det = (-14497639200000000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k10_n05_075) * (normVol 4 * ((167459492439645356085086695113542592000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (11949652518:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_075 hdet (by decide +kernel)

theorem sheet_k10_n05_075 (hf : FiniteKK 10 4) {D_k10_n05_075 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_075)
    (hasc : D_k10_n05_075 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_075, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k10_n05_075)).det = (-14497639200000000000:ℤ) / (300000^5:ℤ)) :
    sheet 10 (shell (scaleRows 300000 z_k10_n05_075) ∩ D_k10_n05_075) ≤ (11949652518:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_075 300000 z_k10_n05_075 (fun i => ExtD.bitHeight 10 18290559 5 5 300000 (z_k10_n05_075 i)) = some 167459492439645356085086695113542592000000000000000000000000 := by
    rw [←height_k10_n05_075]
    exact evaluate_k10_n05_075
  have htracks : tracks 10 D_k10_n05_075 (scaleRows 300000 z_k10_n05_075) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 300000 (z_k10_n05_075 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k10_n05_075) (D := D_k10_n05_075)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_075 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 167459492439645356085086695113542592000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 5 5 300000 (z_k10_n05_075 i)) (Z := z_k10_n05_075) (D := D_k10_n05_075) (t := plan_k10_n05_075)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_075 htracks
  exact hp.trans (price_k10_n05_075 hdet)

#print axioms rows_k10_n05_075

#print axioms normalized_k10_n05_075

#print axioms height_k10_n05_075

#print axioms evaluate_k10_n05_075

#print axioms chopped_k10_n05_075

#print axioms price_k10_n05_075

#print axioms sheet_k10_n05_075

def z_k10_n05_076 : intRows 5 := ![![78727,78727,78727,78727,85092],![67200,83200,83200,83200,83200],![65308,83200,83200,83200,85092],![74254,74254,83200,83200,85092],![77236,77236,77236,83200,85092]]

def a_k10_n05_076 : digs 5 := ![-23586000000000000,-23586000000000000,-23586000000000000,-23586000000000000,-23586000000000000]

def plan_k10_n05_076 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k10_n05_076 : ∀ i, ∑ j, z_k10_n05_076 i j = 400000 := by
  decide +kernel

theorem normalized_k10_n05_076 : normalized (scaleRows 400000 z_k10_n05_076) :=
  normalized_of_rows (by decide) rows_k10_n05_076

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_076 : a_k10_n05_076 = fun i => ExtD.bitHeight 10 18290559 5 5 400000 (z_k10_n05_076 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_076 : wideNumer (10^18) plan_k10_n05_076 400000 z_k10_n05_076 a_k10_n05_076 = some 301844498759321537442494013071012352000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_076 : Chopped (scaleRows 400000 z_k10_n05_076) (scaleVec 2400000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 400000 (z_k10_n05_076 i))) ((301844498759321537442494013071012352000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000) := by
  rw [←height_k10_n05_076]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_076

theorem price_k10_n05_076 (hdet : (fullMatrix (scaleRows 400000 z_k10_n05_076)).det = (180611978536281600000:ℤ) / (400000^5:ℤ)) :
    jac (scaleRows 400000 z_k10_n05_076) * (normVol 4 * ((301844498759321537442494013071012352000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000)) ≤
      (35818457375:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_076 hdet (by decide +kernel)

theorem sheet_k10_n05_076 (hf : FiniteKK 10 4) {D_k10_n05_076 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_076)
    (hasc : D_k10_n05_076 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_076, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 400000 z_k10_n05_076)).det = (180611978536281600000:ℤ) / (400000^5:ℤ)) :
    sheet 10 (shell (scaleRows 400000 z_k10_n05_076) ∩ D_k10_n05_076) ≤ (35818457375:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_076 400000 z_k10_n05_076 (fun i => ExtD.bitHeight 10 18290559 5 5 400000 (z_k10_n05_076 i)) = some 301844498759321537442494013071012352000000000000000000000000 := by
    rw [←height_k10_n05_076]
    exact evaluate_k10_n05_076
  have htracks : tracks 10 D_k10_n05_076 (scaleRows 400000 z_k10_n05_076) (scaleVec 2400000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 400000 (z_k10_n05_076 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 400000) (Z := z_k10_n05_076) (D := D_k10_n05_076)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_076 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 400000) (e := 2400000000000000)
    (c := 301844498759321537442494013071012352000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 5 5 400000 (z_k10_n05_076 i)) (Z := z_k10_n05_076) (D := D_k10_n05_076) (t := plan_k10_n05_076)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_076 htracks
  exact hp.trans (price_k10_n05_076 hdet)

#print axioms rows_k10_n05_076

#print axioms normalized_k10_n05_076

#print axioms height_k10_n05_076

#print axioms evaluate_k10_n05_076

#print axioms chopped_k10_n05_076

#print axioms price_k10_n05_076

#print axioms sheet_k10_n05_076

def z_k10_n05_077 : intRows 5 := ![![78727,78727,78727,78727,85092],![67200,83200,83200,83200,83200],![75200,75200,83200,83200,83200],![74254,74254,83200,83200,85092],![77236,77236,77236,83200,85092]]

def a_k10_n05_077 : digs 5 := ![-23586000000000000,-23586000000000000,-23586000000000000,-23586000000000000,-23586000000000000]

def plan_k10_n05_077 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k10_n05_077 : ∀ i, ∑ j, z_k10_n05_077 i j = 400000 := by
  decide +kernel

theorem normalized_k10_n05_077 : normalized (scaleRows 400000 z_k10_n05_077) :=
  normalized_of_rows (by decide) rows_k10_n05_077

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_077 : a_k10_n05_077 = fun i => ExtD.bitHeight 10 18290559 5 5 400000 (z_k10_n05_077 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_077 : wideNumer (10^18) plan_k10_n05_077 400000 z_k10_n05_077 a_k10_n05_077 = some 297675325692666906189036773870121984000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_077 : Chopped (scaleRows 400000 z_k10_n05_077) (scaleVec 2400000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 400000 (z_k10_n05_077 i))) ((297675325692666906189036773870121984000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000) := by
  rw [←height_k10_n05_077]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_077

theorem price_k10_n05_077 (hdet : (fullMatrix (scaleRows 400000 z_k10_n05_077)).det = (-161513059276800000000:ℤ) / (400000^5:ℤ)) :
    jac (scaleRows 400000 z_k10_n05_077) * (normVol 4 * ((297675325692666906189036773870121984000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000)) ≤
      (31588393784:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_077 hdet (by decide +kernel)

theorem sheet_k10_n05_077 (hf : FiniteKK 10 4) {D_k10_n05_077 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_077)
    (hasc : D_k10_n05_077 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_077, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 400000 z_k10_n05_077)).det = (-161513059276800000000:ℤ) / (400000^5:ℤ)) :
    sheet 10 (shell (scaleRows 400000 z_k10_n05_077) ∩ D_k10_n05_077) ≤ (31588393784:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_077 400000 z_k10_n05_077 (fun i => ExtD.bitHeight 10 18290559 5 5 400000 (z_k10_n05_077 i)) = some 297675325692666906189036773870121984000000000000000000000000 := by
    rw [←height_k10_n05_077]
    exact evaluate_k10_n05_077
  have htracks : tracks 10 D_k10_n05_077 (scaleRows 400000 z_k10_n05_077) (scaleVec 2400000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 400000 (z_k10_n05_077 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 400000) (Z := z_k10_n05_077) (D := D_k10_n05_077)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_077 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 400000) (e := 2400000000000000)
    (c := 297675325692666906189036773870121984000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 5 5 400000 (z_k10_n05_077 i)) (Z := z_k10_n05_077) (D := D_k10_n05_077) (t := plan_k10_n05_077)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_077 htracks
  exact hp.trans (price_k10_n05_077 hdet)

#print axioms rows_k10_n05_077

#print axioms normalized_k10_n05_077

#print axioms height_k10_n05_077

#print axioms evaluate_k10_n05_077

#print axioms chopped_k10_n05_077

#print axioms price_k10_n05_077

#print axioms sheet_k10_n05_077

def z_k10_n05_078 : intRows 5 := ![![236181,236181,236181,236181,255276],![201600,249600,249600,249600,249600],![225600,225600,249600,249600,249600],![233600,233600,233600,249600,249600],![231708,231708,231708,249600,255276]]

def a_k10_n05_078 : digs 5 := ![-70758000000000000,-70758000000000000,-70758000000000000,-70758000000000000,-70758000000000000]

def plan_k10_n05_078 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 4 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k10_n05_078 : ∀ i, ∑ j, z_k10_n05_078 i j = 1200000 := by
  decide +kernel

theorem normalized_k10_n05_078 : normalized (scaleRows 1200000 z_k10_n05_078) :=
  normalized_of_rows (by decide) rows_k10_n05_078

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_078 : a_k10_n05_078 = fun i => ExtD.bitHeight 10 18290559 5 5 1200000 (z_k10_n05_078 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_078 : wideNumer (10^18) plan_k10_n05_078 1200000 z_k10_n05_078 a_k10_n05_078 = some 2645530288702431499025637780071139840000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_078 : Chopped (scaleRows 1200000 z_k10_n05_078) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 1200000 (z_k10_n05_078 i))) ((2645530288702431499025637780071139840000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000) := by
  rw [←height_k10_n05_078]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_078

theorem price_k10_n05_078 (hdet : (fullMatrix (scaleRows 1200000 z_k10_n05_078)).det = (35097405235200000000000:ℤ) / (1200000^5:ℤ)) :
    jac (scaleRows 1200000 z_k10_n05_078) * (normVol 4 * ((2645530288702431499025637780071139840000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000)) ≤
      (27894335990:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_078 hdet (by decide +kernel)

theorem sheet_k10_n05_078 (hf : FiniteKK 10 4) {D_k10_n05_078 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_078)
    (hasc : D_k10_n05_078 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_078, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 1200000 z_k10_n05_078)).det = (35097405235200000000000:ℤ) / (1200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 1200000 z_k10_n05_078) ∩ D_k10_n05_078) ≤ (27894335990:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_078 1200000 z_k10_n05_078 (fun i => ExtD.bitHeight 10 18290559 5 5 1200000 (z_k10_n05_078 i)) = some 2645530288702431499025637780071139840000000000000000000000000 := by
    rw [←height_k10_n05_078]
    exact evaluate_k10_n05_078
  have htracks : tracks 10 D_k10_n05_078 (scaleRows 1200000 z_k10_n05_078) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 1200000 (z_k10_n05_078 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 1200000) (Z := z_k10_n05_078) (D := D_k10_n05_078)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_078 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 1200000) (e := 7200000000000000)
    (c := 2645530288702431499025637780071139840000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 5 5 1200000 (z_k10_n05_078 i)) (Z := z_k10_n05_078) (D := D_k10_n05_078) (t := plan_k10_n05_078)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_078 htracks
  exact hp.trans (price_k10_n05_078 hdet)

#print axioms rows_k10_n05_078

#print axioms normalized_k10_n05_078

#print axioms height_k10_n05_078

#print axioms evaluate_k10_n05_078

#print axioms chopped_k10_n05_078

#print axioms price_k10_n05_078

#print axioms sheet_k10_n05_078

def z_k10_n05_079 : intRows 5 := ![![236181,236181,236181,236181,255276],![201600,249600,249600,249600,249600],![225600,225600,249600,249600,249600],![233600,233600,233600,249600,249600],![237600,237600,237600,237600,249600]]

def a_k10_n05_079 : digs 5 := ![-70758000000000000,-70758000000000000,-70758000000000000,-70758000000000000,-70758000000000000]

def plan_k10_n05_079 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k10_n05_079 : ∀ i, ∑ j, z_k10_n05_079 i j = 1200000 := by
  decide +kernel

theorem normalized_k10_n05_079 : normalized (scaleRows 1200000 z_k10_n05_079) :=
  normalized_of_rows (by decide) rows_k10_n05_079

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_079 : a_k10_n05_079 = fun i => ExtD.bitHeight 10 18290559 5 5 1200000 (z_k10_n05_079 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_079 : wideNumer (10^18) plan_k10_n05_079 1200000 z_k10_n05_079 a_k10_n05_079 = some 2613529080279592635666389252436264960000000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_079 : Chopped (scaleRows 1200000 z_k10_n05_079) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 1200000 (z_k10_n05_079 i))) ((2613529080279592635666389252436264960000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000) := by
  rw [←height_k10_n05_079]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_079

theorem price_k10_n05_079 (hdet : (fullMatrix (scaleRows 1200000 z_k10_n05_079)).det = (-31386009600000000000000:ℤ) / (1200000^5:ℤ)) :
    jac (scaleRows 1200000 z_k10_n05_079) * (normVol 4 * ((2613529080279592635666389252436264960000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000)) ≤
      (24642894600:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_079 hdet (by decide +kernel)

theorem sheet_k10_n05_079 (hf : FiniteKK 10 4) {D_k10_n05_079 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_079)
    (hasc : D_k10_n05_079 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_079, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 1200000 z_k10_n05_079)).det = (-31386009600000000000000:ℤ) / (1200000^5:ℤ)) :
    sheet 10 (shell (scaleRows 1200000 z_k10_n05_079) ∩ D_k10_n05_079) ≤ (24642894600:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_079 1200000 z_k10_n05_079 (fun i => ExtD.bitHeight 10 18290559 5 5 1200000 (z_k10_n05_079 i)) = some 2613529080279592635666389252436264960000000000000000000000000 := by
    rw [←height_k10_n05_079]
    exact evaluate_k10_n05_079
  have htracks : tracks 10 D_k10_n05_079 (scaleRows 1200000 z_k10_n05_079) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 1200000 (z_k10_n05_079 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 1200000) (Z := z_k10_n05_079) (D := D_k10_n05_079)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_079 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 1200000) (e := 7200000000000000)
    (c := 2613529080279592635666389252436264960000000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 5 5 1200000 (z_k10_n05_079 i)) (Z := z_k10_n05_079) (D := D_k10_n05_079) (t := plan_k10_n05_079)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_079 htracks
  exact hp.trans (price_k10_n05_079 hdet)

#print axioms rows_k10_n05_079

#print axioms normalized_k10_n05_079

#print axioms height_k10_n05_079

#print axioms evaluate_k10_n05_079

#print axioms chopped_k10_n05_079

#print axioms price_k10_n05_079

#print axioms sheet_k10_n05_079

def z_k10_n05_080 : intRows 5 := ![![300,300,300,300,300],![252,312,312,312,312],![282,282,312,312,312],![292,292,292,312,312],![297,297,297,297,312]]

def a_k10_n05_080 : digs 5 := ![-88447500000000,-88447500000000,-88447500000000,-88447500000000,-88447500000000]

def plan_k10_n05_080 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k10_n05_080 : ∀ i, ∑ j, z_k10_n05_080 i j = 1500 := by
  decide +kernel

theorem normalized_k10_n05_080 : normalized (scaleRows 1500 z_k10_n05_080) :=
  normalized_of_rows (by decide) rows_k10_n05_080

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n05_080 : a_k10_n05_080 = fun i => ExtD.bitHeight 10 18290559 5 5 1500 (z_k10_n05_080 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n05_080 : wideNumer (10^18) plan_k10_n05_080 1500 z_k10_n05_080 a_k10_n05_080 = some 4035027314799702491326552805504328000000000000000000000 := by
  decide +kernel

theorem chopped_k10_n05_080 : Chopped (scaleRows 1500 z_k10_n05_080) (scaleVec 9000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 1500 (z_k10_n05_080 i))) ((4035027314799702491326552805504328000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 9000000000000) := by
  rw [←height_k10_n05_080]
  exact run_wide (by decide) (by decide) evaluate_k10_n05_080

theorem price_k10_n05_080 (hdet : (fullMatrix (scaleRows 1500 z_k10_n05_080)).det = (162000000:ℤ) / (1500^5:ℤ)) :
    jac (scaleRows 1500 z_k10_n05_080) * (normVol 4 * ((4035027314799702491326552805504328000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 9000000000000)) ≤
      (41183161405:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n05_080 hdet (by decide +kernel)

theorem sheet_k10_n05_080 (hf : FiniteKK 10 4) {D_k10_n05_080 : Set (cube 4)} (hmeas : MeasurableSet D_k10_n05_080)
    (hasc : D_k10_n05_080 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k10_n05_080, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 1500 z_k10_n05_080)).det = (162000000:ℤ) / (1500^5:ℤ)) :
    sheet 10 (shell (scaleRows 1500 z_k10_n05_080) ∩ D_k10_n05_080) ≤ (41183161405:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n05_080 1500 z_k10_n05_080 (fun i => ExtD.bitHeight 10 18290559 5 5 1500 (z_k10_n05_080 i)) = some 4035027314799702491326552805504328000000000000000000000 := by
    rw [←height_k10_n05_080]
    exact evaluate_k10_n05_080
  have htracks : tracks 10 D_k10_n05_080 (scaleRows 1500 z_k10_n05_080) (scaleVec 9000000000000 (fun i => ExtD.bitHeight 10 18290559 5 5 1500 (z_k10_n05_080 i))) := by
    exact ExtD.family5_tracks (k := 10) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 1500) (Z := z_k10_n05_080) (D := D_k10_n05_080)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k10_n05_080 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 1500) (e := 9000000000000)
    (c := 4035027314799702491326552805504328000000000000000000000) (A := fun i => ExtD.bitHeight 10 18290559 5 5 1500 (z_k10_n05_080 i)) (Z := z_k10_n05_080) (D := D_k10_n05_080) (t := plan_k10_n05_080)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n05_080 htracks
  exact hp.trans (price_k10_n05_080 hdet)

#print axioms rows_k10_n05_080

#print axioms normalized_k10_n05_080

#print axioms height_k10_n05_080

#print axioms evaluate_k10_n05_080

#print axioms chopped_k10_n05_080

#print axioms price_k10_n05_080

#print axioms sheet_k10_n05_080

set_option maxRecDepth 16384 in
theorem units_k10_n05 : (125903+2092777+2063081+2037403+1997730+11327267+11370695+11140419+11631576+39381842+38822160+38292446+38137899+37617406+36978565+213983990+211090075+207529177+218201624+215263655+217175107+195393753+193487224+192905544+191115061+185330260+189831557+668416029+653221619+634062490+674525457+654135067+670063980+304433006+299070163+294015350+1438426036+1678228446+1649884693+8079617605+1711446682+1538291704+1533899991+1519406330+1473401661+6469851165+7219717814+1509391064+7395097318+5220391829+5062457263+22222391441+24802843774+5186291828+25412164806+5335875071+5321034447+5315214403+19760089820+22676901004+26047123370+185567039275+74276569439+85156682498+97785959020+1115814095+6277193459+5024690460+5606822828+4412651515+17258574260+19263318816+15167217883+15344861533+13531943779+11949652518+35818457375+31588393784+27894335990+24642894600+41183161405) = rate 10 3 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k10_n05
    (hdet_k10_n05_000 : (fullMatrix (scaleRows 200000 z_k10_n05_000)).det = (-80213568400000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_001 : (fullMatrix (scaleRows 200000 z_k10_n05_001)).det = (637664165600000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_002 : (fullMatrix (scaleRows 200000 z_k10_n05_002)).det = (-637664165600000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_003 : (fullMatrix (scaleRows 200000 z_k10_n05_003)).det = (637664165600000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_004 : (fullMatrix (scaleRows 200000 z_k10_n05_004)).det = (637664165600000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_005 : (fullMatrix (scaleRows 400000 z_k10_n05_005)).det = (119454854937600000:ℤ) / (400000^5:ℤ))
    (hdet_k10_n05_006 : (fullMatrix (scaleRows 400000 z_k10_n05_006)).det = (-119454854937600000:ℤ) / (400000^5:ℤ))
    (hdet_k10_n05_007 : (fullMatrix (scaleRows 400000 z_k10_n05_007)).det = (116888020748800000:ℤ) / (400000^5:ℤ))
    (hdet_k10_n05_008 : (fullMatrix (scaleRows 400000 z_k10_n05_008)).det = (-120738272032000000:ℤ) / (400000^5:ℤ))
    (hdet_k10_n05_009 : (fullMatrix (scaleRows 200000 z_k10_n05_009)).det = (5069162190400000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_010 : (fullMatrix (scaleRows 200000 z_k10_n05_010)).det = (-5069162190400000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_011 : (fullMatrix (scaleRows 200000 z_k10_n05_011)).det = (-5069162190400000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_012 : (fullMatrix (scaleRows 200000 z_k10_n05_012)).det = (-5069162190400000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_013 : (fullMatrix (scaleRows 200000 z_k10_n05_013)).det = (-5069162190400000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_014 : (fullMatrix (scaleRows 200000 z_k10_n05_014)).det = (5069162190400000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_015 : (fullMatrix (scaleRows 200000 z_k10_n05_015)).det = (29037832885600000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_016 : (fullMatrix (scaleRows 200000 z_k10_n05_016)).det = (29037832885600000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_017 : (fullMatrix (scaleRows 200000 z_k10_n05_017)).det = (-29037832885600000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_018 : (fullMatrix (scaleRows 200000 z_k10_n05_018)).det = (29675497051200000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_019 : (fullMatrix (scaleRows 200000 z_k10_n05_019)).det = (29675497051200000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_020 : (fullMatrix (scaleRows 200000 z_k10_n05_020)).det = (-29675497051200000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_021 : (fullMatrix (scaleRows 200000 z_k10_n05_021)).det = (-27140915956000000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_022 : (fullMatrix (scaleRows 200000 z_k10_n05_022)).det = (27140915956000000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_023 : (fullMatrix (scaleRows 200000 z_k10_n05_023)).det = (-27140915956000000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_024 : (fullMatrix (scaleRows 200000 z_k10_n05_024)).det = (27140915956000000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_025 : (fullMatrix (scaleRows 200000 z_k10_n05_025)).det = (-26503251790400000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_026 : (fullMatrix (scaleRows 200000 z_k10_n05_026)).det = (27140915956000000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_027 : (fullMatrix (scaleRows 600000 z_k10_n05_027)).det = (-23541158318580000000:ℤ) / (600000^5:ℤ))
    (hdet_k10_n05_028 : (fullMatrix (scaleRows 600000 z_k10_n05_028)).det = (22988068912872000000:ℤ) / (600000^5:ℤ))
    (hdet_k10_n05_029 : (fullMatrix (scaleRows 600000 z_k10_n05_029)).det = (-22447974105244800000:ℤ) / (600000^5:ℤ))
    (hdet_k10_n05_030 : (fullMatrix (scaleRows 600000 z_k10_n05_030)).det = (-23541158318580000000:ℤ) / (600000^5:ℤ))
    (hdet_k10_n05_031 : (fullMatrix (scaleRows 600000 z_k10_n05_031)).det = (22988068912872000000:ℤ) / (600000^5:ℤ))
    (hdet_k10_n05_032 : (fullMatrix (scaleRows 600000 z_k10_n05_032)).det = (-23541158318580000000:ℤ) / (600000^5:ℤ))
    (hdet_k10_n05_033 : (fullMatrix (scaleRows 100000 z_k10_n05_033)).det = (1259303422300000:ℤ) / (100000^5:ℤ))
    (hdet_k10_n05_034 : (fullMatrix (scaleRows 100000 z_k10_n05_034)).det = (1259303422300000:ℤ) / (100000^5:ℤ))
    (hdet_k10_n05_035 : (fullMatrix (scaleRows 100000 z_k10_n05_035)).det = (-1259303422300000:ℤ) / (100000^5:ℤ))
    (hdet_k10_n05_036 : (fullMatrix (scaleRows 100000 z_k10_n05_036)).det = (6264769966400000:ℤ) / (100000^5:ℤ))
    (hdet_k10_n05_037 : (fullMatrix (scaleRows 200000 z_k10_n05_037)).det = (-230838570670400000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_038 : (fullMatrix (scaleRows 200000 z_k10_n05_038)).det = (230838570670400000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_039 : (fullMatrix (scaleRows 200000 z_k10_n05_039)).det = (-1148373393587200000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_040 : (fullMatrix (scaleRows 200000 z_k10_n05_040)).det = (-235907732860800000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_041 : (fullMatrix (scaleRows 200000 z_k10_n05_041)).det = (-215758878104000000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_042 : (fullMatrix (scaleRows 200000 z_k10_n05_042)).det = (215758878104000000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_043 : (fullMatrix (scaleRows 200000 z_k10_n05_043)).det = (-215758878104000000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_044 : (fullMatrix (scaleRows 200000 z_k10_n05_044)).det = (210689715913600000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_045 : (fullMatrix (scaleRows 200000 z_k10_n05_045)).det = (947900754662400000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_046 : (fullMatrix (scaleRows 200000 z_k10_n05_046)).det = (-1048137074124800000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_047 : (fullMatrix (scaleRows 200000 z_k10_n05_047)).det = (-215758878104000000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_048 : (fullMatrix (scaleRows 200000 z_k10_n05_048)).det = (1073355091072000000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_049 : (fullMatrix (scaleRows 600000 z_k10_n05_049)).det = (182745489004848000000:ℤ) / (600000^5:ℤ))
    (hdet_k10_n05_050 : (fullMatrix (scaleRows 600000 z_k10_n05_050)).det = (-178451962214803200000:ℤ) / (600000^5:ℤ))
    (hdet_k10_n05_051 : (fullMatrix (scaleRows 600000 z_k10_n05_051)).det = (-802861919106508800000:ℤ) / (600000^5:ℤ))
    (hdet_k10_n05_052 : (fullMatrix (scaleRows 600000 z_k10_n05_052)).det = (887761022110617600000:ℤ) / (600000^5:ℤ))
    (hdet_k10_n05_053 : (fullMatrix (scaleRows 600000 z_k10_n05_053)).det = (182745489004848000000:ℤ) / (600000^5:ℤ))
    (hdet_k10_n05_054 : (fullMatrix (scaleRows 600000 z_k10_n05_054)).det = (-909120415889664000000:ℤ) / (600000^5:ℤ))
    (hdet_k10_n05_055 : (fullMatrix (scaleRows 600000 z_k10_n05_055)).det = (187142317389720000000:ℤ) / (600000^5:ℤ))
    (hdet_k10_n05_056 : (fullMatrix (scaleRows 600000 z_k10_n05_056)).det = (-187142317389720000000:ℤ) / (600000^5:ℤ))
    (hdet_k10_n05_057 : (fullMatrix (scaleRows 600000 z_k10_n05_057)).det = (187142317389720000000:ℤ) / (600000^5:ℤ))
    (hdet_k10_n05_058 : (fullMatrix (scaleRows 600000 z_k10_n05_058)).det = (726081957978854400000:ℤ) / (600000^5:ℤ))
    (hdet_k10_n05_059 : (fullMatrix (scaleRows 600000 z_k10_n05_059)).det = (-822178653512832000000:ℤ) / (600000^5:ℤ))
    (hdet_k10_n05_060 : (fullMatrix (scaleRows 600000 z_k10_n05_060)).det = (930993713400960000000:ℤ) / (600000^5:ℤ))
    (hdet_k10_n05_061 : (fullMatrix (scaleRows 1200000 z_k10_n05_061)).det = (211587505620513523200000:ℤ) / (1200000^5:ℤ))
    (hdet_k10_n05_062 : (fullMatrix (scaleRows 600000 z_k10_n05_062)).det = (-2591687890882944000000:ℤ) / (600000^5:ℤ))
    (hdet_k10_n05_063 : (fullMatrix (scaleRows 600000 z_k10_n05_063)).det = (2934696885160320000000:ℤ) / (600000^5:ℤ))
    (hdet_k10_n05_064 : (fullMatrix (scaleRows 600000 z_k10_n05_064)).det = (-3323103000969600000000:ℤ) / (600000^5:ℤ))
    (hdet_k10_n05_065 : (fullMatrix (scaleRows 100000 z_k10_n05_065)).det = (-5005466544100000:ℤ) / (100000^5:ℤ))
    (hdet_k10_n05_066 : (fullMatrix (scaleRows 200000 z_k10_n05_066)).det = (917534822916800000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_067 : (fullMatrix (scaleRows 200000 z_k10_n05_067)).det = (-757359893505600000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_068 : (fullMatrix (scaleRows 200000 z_k10_n05_068)).det = (837447358211200000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_069 : (fullMatrix (scaleRows 200000 z_k10_n05_069)).det = (-677272428800000000:ℤ) / (200000^5:ℤ))
    (hdet_k10_n05_070 : (fullMatrix (scaleRows 600000 z_k10_n05_070)).det = (641475823880707200000:ℤ) / (600000^5:ℤ))
    (hdet_k10_n05_071 : (fullMatrix (scaleRows 600000 z_k10_n05_071)).det = (-709309059895814400000:ℤ) / (600000^5:ℤ))
    (hdet_k10_n05_072 : (fullMatrix (scaleRows 600000 z_k10_n05_072)).det = (573642587865600000000:ℤ) / (600000^5:ℤ))
    (hdet_k10_n05_073 : (fullMatrix (scaleRows 600000 z_k10_n05_073)).det = (-580129672506753600000:ℤ) / (600000^5:ℤ))
    (hdet_k10_n05_074 : (fullMatrix (scaleRows 600000 z_k10_n05_074)).det = (518783521132800000000:ℤ) / (600000^5:ℤ))
    (hdet_k10_n05_075 : (fullMatrix (scaleRows 300000 z_k10_n05_075)).det = (-14497639200000000000:ℤ) / (300000^5:ℤ))
    (hdet_k10_n05_076 : (fullMatrix (scaleRows 400000 z_k10_n05_076)).det = (180611978536281600000:ℤ) / (400000^5:ℤ))
    (hdet_k10_n05_077 : (fullMatrix (scaleRows 400000 z_k10_n05_077)).det = (-161513059276800000000:ℤ) / (400000^5:ℤ))
    (hdet_k10_n05_078 : (fullMatrix (scaleRows 1200000 z_k10_n05_078)).det = (35097405235200000000000:ℤ) / (1200000^5:ℤ))
    (hdet_k10_n05_079 : (fullMatrix (scaleRows 1200000 z_k10_n05_079)).det = (-31386009600000000000000:ℤ) / (1200000^5:ℤ))
    (hdet_k10_n05_080 : (fullMatrix (scaleRows 1500 z_k10_n05_080)).det = (162000000:ℤ) / (1500^5:ℤ)) :
    (jac (scaleRows 200000 z_k10_n05_000) * (normVol 4 * ((18663734827388983420269550141920000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_001) * (normVol 4 * ((39025074063181342240910880783934848000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_002) * (normVol 4 * ((38471320534322322563107592840044032000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_003) * (normVol 4 * ((37992495833925230697851686936804992000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_004) * (normVol 4 * ((37252687002478310780779616439865344000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 400000 z_k10_n05_005) * (normVol 4 * ((144325896763653680060020478545589760000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000))+jac (scaleRows 400000 z_k10_n05_006) * (normVol 4 * ((144879229496733998147752386262828032000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000))+jac (scaleRows 400000 z_k10_n05_007) * (normVol 4 * ((145062255331207616535450989380283904000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000))+jac (scaleRows 400000 z_k10_n05_008) * (normVol 4 * ((146627873748033778120806462852306432000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000))+jac (scaleRows 200000 z_k10_n05_009) * (normVol 4 * ((92378903757206586662963989339016832000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_010) * (normVol 4 * ((91066044788961095878063736597139456000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_011) * (normVol 4 * ((89823481184841473090832208947537408000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_012) * (normVol 4 * ((89460957651566447972061700601245056000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_013) * (normVol 4 * ((88240024015065389076035642183044224000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_014) * (normVol 4 * ((86741479884553755073118387907275520000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_015) * (normVol 4 * ((87625406529440181028678633993224576000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_016) * (normVol 4 * ((86440362295121156683479146047931520000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_017) * (normVol 4 * ((84982192221301957137642228243069696000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_018) * (normVol 4 * ((87432509316590940761245766013655680000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_019) * (normVol 4 * ((86255277071247658064159295515918208000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_020) * (normVol 4 * ((87021188212170833527362611116429440000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_021) * (normVol 4 * ((85605001787022501052958429975375232000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_022) * (normVol 4 * ((84769722080178220569977490710514816000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_023) * (normVol 4 * ((84514879310903518620060215674814592000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_024) * (normVol 4 * ((83730441309250494543518417861165184000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_025) * (normVol 4 * ((83149595367194658464708164948869120000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_026) * (normVol 4 * ((83168118474734448483277440887182080000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 600000 z_k10_n05_027) * (normVol 4 * ((738381451731105386420695344562712064000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k10_n05_028) * (normVol 4 * ((738958092536661313401773361089700480000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k10_n05_029) * (normVol 4 * ((734542045339537071801435455768094336000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k10_n05_030) * (normVol 4 * ((745130375041804306899151340760958080000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k10_n05_031) * (normVol 4 * ((739991433085155403511891214038178816000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k10_n05_032) * (normVol 4 * ((740201899318263565398475853021202816000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 100000 z_k10_n05_033) * (normVol 4 * ((22457652069634002371422756010628864000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k10_n05_034) * (normVol 4 * ((22062041689102144826422788154282464000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k10_n05_035) * (normVol 4 * ((21689154304905221487273565430224992000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k10_n05_036) * (normVol 4 * ((21329732282408013688625796128352864000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 200000 z_k10_n05_037) * (normVol 4 * ((86448143143050292381928386729707648000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_038) * (normVol 4 * ((84988112584518622922469119777021184000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_039) * (normVol 4 * ((83660537936133858952037400876382464000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_040) * (normVol 4 * ((86264908212220738116907824626052096000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_041) * (normVol 4 * ((84777965566973229730372799314980096000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_042) * (normVol 4 * ((84535930479717814836768918213628800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_043) * (normVol 4 * ((83737159290047585051205978444477696000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_044) * (normVol 4 * ((83155462835986328125023336429507456000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_045) * (normVol 4 * ((81160439257892718530285275383342336000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_046) * (normVol 4 * ((81905885183214260528102480286654336000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_047) * (normVol 4 * ((83185200361677226867113501506373120000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_048) * (normVol 4 * ((81924432343673716637862320569406976000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 600000 z_k10_n05_049) * (normVol 4 * ((742879179550775680200110786249146752000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k10_n05_050) * (normVol 4 * ((737737386848693273066861649615772032000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k10_n05_051) * (normVol 4 * ((719799739222271535450144634442166144000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k10_n05_052) * (normVol 4 * ((726552757845935772175914796792708992000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k10_n05_053) * (normVol 4 * ((738026635672634270468196013606071936000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k10_n05_054) * (normVol 4 * ((726912276222818143266684424039886976000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k10_n05_055) * (normVol 4 * ((741473101392995342522057138809637760000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k10_n05_056) * (normVol 4 * ((739410848637932996433098905005728640000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k10_n05_057) * (normVol 4 * ((738602095387434991796510849023322112000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k10_n05_058) * (normVol 4 * ((707725786728060429390143683063981056000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k10_n05_059) * (normVol 4 * ((717264370482394277349890642217222144000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k10_n05_060) * (normVol 4 * ((727569976681712399914814175801000576000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 1200000 z_k10_n05_061) * (normVol 4 * ((2919325631673739342420216265229158400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000))+jac (scaleRows 600000 z_k10_n05_062) * (normVol 4 * ((745299600365950027835179641986586240000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k10_n05_063) * (normVol 4 * ((754600752213216276708892830278399616000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k10_n05_064) * (normVol 4 * ((765234334392795875634308700554578176000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 100000 z_k10_n05_065) * (normVol 4 * ((20708578003375496853816019098560928000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 200000 z_k10_n05_066) * (normVol 4 * ((81349694332153637066574307826637312000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_067) * (normVol 4 * ((78889640588695542838929561559900800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_068) * (normVol 4 * ((79610854201711652789667395831290752000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n05_069) * (normVol 4 * ((77472791077382626651005862157248512000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 600000 z_k10_n05_070) * (normVol 4 * ((699658916541169030393979059762011264000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k10_n05_071) * (normVol 4 * ((706248203742078382402937616733311744000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k10_n05_072) * (normVol 4 * ((687584835890975535551371240824849408000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k10_n05_073) * (normVol 4 * ((687859350603217758213175293234277248000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k10_n05_074) * (normVol 4 * ((678321781874602191270268348807480320000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 300000 z_k10_n05_075) * (normVol 4 * ((167459492439645356085086695113542592000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 400000 z_k10_n05_076) * (normVol 4 * ((301844498759321537442494013071012352000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000))+jac (scaleRows 400000 z_k10_n05_077) * (normVol 4 * ((297675325692666906189036773870121984000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 2400000000000000))+jac (scaleRows 1200000 z_k10_n05_078) * (normVol 4 * ((2645530288702431499025637780071139840000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000))+jac (scaleRows 1200000 z_k10_n05_079) * (normVol 4 * ((2613529080279592635666389252436264960000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000))+jac (scaleRows 1500 z_k10_n05_080) * (normVol 4 * ((4035027314799702491326552805504328000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 9000000000000))) ≤ (rate 10 3:ℝ) / 10^14 := by
  calc
    _ ≤ ((125903:ℝ) / 10^14+(2092777:ℝ) / 10^14+(2063081:ℝ) / 10^14+(2037403:ℝ) / 10^14+(1997730:ℝ) / 10^14+(11327267:ℝ) / 10^14+(11370695:ℝ) / 10^14+(11140419:ℝ) / 10^14+(11631576:ℝ) / 10^14+(39381842:ℝ) / 10^14+(38822160:ℝ) / 10^14+(38292446:ℝ) / 10^14+(38137899:ℝ) / 10^14+(37617406:ℝ) / 10^14+(36978565:ℝ) / 10^14+(213983990:ℝ) / 10^14+(211090075:ℝ) / 10^14+(207529177:ℝ) / 10^14+(218201624:ℝ) / 10^14+(215263655:ℝ) / 10^14+(217175107:ℝ) / 10^14+(195393753:ℝ) / 10^14+(193487224:ℝ) / 10^14+(192905544:ℝ) / 10^14+(191115061:ℝ) / 10^14+(185330260:ℝ) / 10^14+(189831557:ℝ) / 10^14+(668416029:ℝ) / 10^14+(653221619:ℝ) / 10^14+(634062490:ℝ) / 10^14+(674525457:ℝ) / 10^14+(654135067:ℝ) / 10^14+(670063980:ℝ) / 10^14+(304433006:ℝ) / 10^14+(299070163:ℝ) / 10^14+(294015350:ℝ) / 10^14+(1438426036:ℝ) / 10^14+(1678228446:ℝ) / 10^14+(1649884693:ℝ) / 10^14+(8079617605:ℝ) / 10^14+(1711446682:ℝ) / 10^14+(1538291704:ℝ) / 10^14+(1533899991:ℝ) / 10^14+(1519406330:ℝ) / 10^14+(1473401661:ℝ) / 10^14+(6469851165:ℝ) / 10^14+(7219717814:ℝ) / 10^14+(1509391064:ℝ) / 10^14+(7395097318:ℝ) / 10^14+(5220391829:ℝ) / 10^14+(5062457263:ℝ) / 10^14+(22222391441:ℝ) / 10^14+(24802843774:ℝ) / 10^14+(5186291828:ℝ) / 10^14+(25412164806:ℝ) / 10^14+(5335875071:ℝ) / 10^14+(5321034447:ℝ) / 10^14+(5315214403:ℝ) / 10^14+(19760089820:ℝ) / 10^14+(22676901004:ℝ) / 10^14+(26047123370:ℝ) / 10^14+(185567039275:ℝ) / 10^14+(74276569439:ℝ) / 10^14+(85156682498:ℝ) / 10^14+(97785959020:ℝ) / 10^14+(1115814095:ℝ) / 10^14+(6277193459:ℝ) / 10^14+(5024690460:ℝ) / 10^14+(5606822828:ℝ) / 10^14+(4412651515:ℝ) / 10^14+(17258574260:ℝ) / 10^14+(19263318816:ℝ) / 10^14+(15167217883:ℝ) / 10^14+(15344861533:ℝ) / 10^14+(13531943779:ℝ) / 10^14+(11949652518:ℝ) / 10^14+(35818457375:ℝ) / 10^14+(31588393784:ℝ) / 10^14+(27894335990:ℝ) / 10^14+(24642894600:ℝ) / 10^14+(41183161405:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k10_n05_000 hdet_k10_n05_000) (price_k10_n05_001 hdet_k10_n05_001)) (price_k10_n05_002 hdet_k10_n05_002)) (price_k10_n05_003 hdet_k10_n05_003)) (price_k10_n05_004 hdet_k10_n05_004)) (price_k10_n05_005 hdet_k10_n05_005)) (price_k10_n05_006 hdet_k10_n05_006)) (price_k10_n05_007 hdet_k10_n05_007)) (price_k10_n05_008 hdet_k10_n05_008)) (price_k10_n05_009 hdet_k10_n05_009)) (price_k10_n05_010 hdet_k10_n05_010)) (price_k10_n05_011 hdet_k10_n05_011)) (price_k10_n05_012 hdet_k10_n05_012)) (price_k10_n05_013 hdet_k10_n05_013)) (price_k10_n05_014 hdet_k10_n05_014)) (price_k10_n05_015 hdet_k10_n05_015)) (price_k10_n05_016 hdet_k10_n05_016)) (price_k10_n05_017 hdet_k10_n05_017)) (price_k10_n05_018 hdet_k10_n05_018)) (price_k10_n05_019 hdet_k10_n05_019)) (price_k10_n05_020 hdet_k10_n05_020)) (price_k10_n05_021 hdet_k10_n05_021)) (price_k10_n05_022 hdet_k10_n05_022)) (price_k10_n05_023 hdet_k10_n05_023)) (price_k10_n05_024 hdet_k10_n05_024)) (price_k10_n05_025 hdet_k10_n05_025)) (price_k10_n05_026 hdet_k10_n05_026)) (price_k10_n05_027 hdet_k10_n05_027)) (price_k10_n05_028 hdet_k10_n05_028)) (price_k10_n05_029 hdet_k10_n05_029)) (price_k10_n05_030 hdet_k10_n05_030)) (price_k10_n05_031 hdet_k10_n05_031)) (price_k10_n05_032 hdet_k10_n05_032)) (price_k10_n05_033 hdet_k10_n05_033)) (price_k10_n05_034 hdet_k10_n05_034)) (price_k10_n05_035 hdet_k10_n05_035)) (price_k10_n05_036 hdet_k10_n05_036)) (price_k10_n05_037 hdet_k10_n05_037)) (price_k10_n05_038 hdet_k10_n05_038)) (price_k10_n05_039 hdet_k10_n05_039)) (price_k10_n05_040 hdet_k10_n05_040)) (price_k10_n05_041 hdet_k10_n05_041)) (price_k10_n05_042 hdet_k10_n05_042)) (price_k10_n05_043 hdet_k10_n05_043)) (price_k10_n05_044 hdet_k10_n05_044)) (price_k10_n05_045 hdet_k10_n05_045)) (price_k10_n05_046 hdet_k10_n05_046)) (price_k10_n05_047 hdet_k10_n05_047)) (price_k10_n05_048 hdet_k10_n05_048)) (price_k10_n05_049 hdet_k10_n05_049)) (price_k10_n05_050 hdet_k10_n05_050)) (price_k10_n05_051 hdet_k10_n05_051)) (price_k10_n05_052 hdet_k10_n05_052)) (price_k10_n05_053 hdet_k10_n05_053)) (price_k10_n05_054 hdet_k10_n05_054)) (price_k10_n05_055 hdet_k10_n05_055)) (price_k10_n05_056 hdet_k10_n05_056)) (price_k10_n05_057 hdet_k10_n05_057)) (price_k10_n05_058 hdet_k10_n05_058)) (price_k10_n05_059 hdet_k10_n05_059)) (price_k10_n05_060 hdet_k10_n05_060)) (price_k10_n05_061 hdet_k10_n05_061)) (price_k10_n05_062 hdet_k10_n05_062)) (price_k10_n05_063 hdet_k10_n05_063)) (price_k10_n05_064 hdet_k10_n05_064)) (price_k10_n05_065 hdet_k10_n05_065)) (price_k10_n05_066 hdet_k10_n05_066)) (price_k10_n05_067 hdet_k10_n05_067)) (price_k10_n05_068 hdet_k10_n05_068)) (price_k10_n05_069 hdet_k10_n05_069)) (price_k10_n05_070 hdet_k10_n05_070)) (price_k10_n05_071 hdet_k10_n05_071)) (price_k10_n05_072 hdet_k10_n05_072)) (price_k10_n05_073 hdet_k10_n05_073)) (price_k10_n05_074 hdet_k10_n05_074)) (price_k10_n05_075 hdet_k10_n05_075)) (price_k10_n05_076 hdet_k10_n05_076)) (price_k10_n05_077 hdet_k10_n05_077)) (price_k10_n05_078 hdet_k10_n05_078)) (price_k10_n05_079 hdet_k10_n05_079)) (price_k10_n05_080 hdet_k10_n05_080)
    _ = _ := by rw [←units_k10_n05]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k10_n05

#print axioms price_group_k10_n05

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k10_n05
    (hf : FiniteKK 10 4)
    {D_k10_n05_000 : Set (cube 4)}
    (hmeas_k10_n05_000 : MeasurableSet D_k10_n05_000)
    (hasc_k10_n05_000 : D_k10_n05_000 ⊆ ascending 4)
    (hgeom_k10_n05_000 : ∀ x ∈ D_k10_n05_000, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 1 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_000 : (fullMatrix (scaleRows 200000 z_k10_n05_000)).det = (-80213568400000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_001 : Set (cube 4)}
    (hmeas_k10_n05_001 : MeasurableSet D_k10_n05_001)
    (hasc_k10_n05_001 : D_k10_n05_001 ⊆ ascending 4)
    (hgeom_k10_n05_001 : ∀ x ∈ D_k10_n05_001, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_001 : (fullMatrix (scaleRows 200000 z_k10_n05_001)).det = (637664165600000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_002 : Set (cube 4)}
    (hmeas_k10_n05_002 : MeasurableSet D_k10_n05_002)
    (hasc_k10_n05_002 : D_k10_n05_002 ⊆ ascending 4)
    (hgeom_k10_n05_002 : ∀ x ∈ D_k10_n05_002, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_002 : (fullMatrix (scaleRows 200000 z_k10_n05_002)).det = (-637664165600000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_003 : Set (cube 4)}
    (hmeas_k10_n05_003 : MeasurableSet D_k10_n05_003)
    (hasc_k10_n05_003 : D_k10_n05_003 ⊆ ascending 4)
    (hgeom_k10_n05_003 : ∀ x ∈ D_k10_n05_003, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_003 : (fullMatrix (scaleRows 200000 z_k10_n05_003)).det = (637664165600000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_004 : Set (cube 4)}
    (hmeas_k10_n05_004 : MeasurableSet D_k10_n05_004)
    (hasc_k10_n05_004 : D_k10_n05_004 ⊆ ascending 4)
    (hgeom_k10_n05_004 : ∀ x ∈ D_k10_n05_004, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_004 : (fullMatrix (scaleRows 200000 z_k10_n05_004)).det = (637664165600000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_005 : Set (cube 4)}
    (hmeas_k10_n05_005 : MeasurableSet D_k10_n05_005)
    (hasc_k10_n05_005 : D_k10_n05_005 ⊆ ascending 4)
    (hgeom_k10_n05_005 : ∀ x ∈ D_k10_n05_005, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_005 : (fullMatrix (scaleRows 400000 z_k10_n05_005)).det = (119454854937600000:ℤ) / (400000^5:ℤ))
    {D_k10_n05_006 : Set (cube 4)}
    (hmeas_k10_n05_006 : MeasurableSet D_k10_n05_006)
    (hasc_k10_n05_006 : D_k10_n05_006 ⊆ ascending 4)
    (hgeom_k10_n05_006 : ∀ x ∈ D_k10_n05_006, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_006 : (fullMatrix (scaleRows 400000 z_k10_n05_006)).det = (-119454854937600000:ℤ) / (400000^5:ℤ))
    {D_k10_n05_007 : Set (cube 4)}
    (hmeas_k10_n05_007 : MeasurableSet D_k10_n05_007)
    (hasc_k10_n05_007 : D_k10_n05_007 ⊆ ascending 4)
    (hgeom_k10_n05_007 : ∀ x ∈ D_k10_n05_007, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_007 : (fullMatrix (scaleRows 400000 z_k10_n05_007)).det = (116888020748800000:ℤ) / (400000^5:ℤ))
    {D_k10_n05_008 : Set (cube 4)}
    (hmeas_k10_n05_008 : MeasurableSet D_k10_n05_008)
    (hasc_k10_n05_008 : D_k10_n05_008 ⊆ ascending 4)
    (hgeom_k10_n05_008 : ∀ x ∈ D_k10_n05_008, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 2 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_008 : (fullMatrix (scaleRows 400000 z_k10_n05_008)).det = (-120738272032000000:ℤ) / (400000^5:ℤ))
    {D_k10_n05_009 : Set (cube 4)}
    (hmeas_k10_n05_009 : MeasurableSet D_k10_n05_009)
    (hasc_k10_n05_009 : D_k10_n05_009 ⊆ ascending 4)
    (hgeom_k10_n05_009 : ∀ x ∈ D_k10_n05_009, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_009 : (fullMatrix (scaleRows 200000 z_k10_n05_009)).det = (5069162190400000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_010 : Set (cube 4)}
    (hmeas_k10_n05_010 : MeasurableSet D_k10_n05_010)
    (hasc_k10_n05_010 : D_k10_n05_010 ⊆ ascending 4)
    (hgeom_k10_n05_010 : ∀ x ∈ D_k10_n05_010, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_010 : (fullMatrix (scaleRows 200000 z_k10_n05_010)).det = (-5069162190400000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_011 : Set (cube 4)}
    (hmeas_k10_n05_011 : MeasurableSet D_k10_n05_011)
    (hasc_k10_n05_011 : D_k10_n05_011 ⊆ ascending 4)
    (hgeom_k10_n05_011 : ∀ x ∈ D_k10_n05_011, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_011 : (fullMatrix (scaleRows 200000 z_k10_n05_011)).det = (-5069162190400000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_012 : Set (cube 4)}
    (hmeas_k10_n05_012 : MeasurableSet D_k10_n05_012)
    (hasc_k10_n05_012 : D_k10_n05_012 ⊆ ascending 4)
    (hgeom_k10_n05_012 : ∀ x ∈ D_k10_n05_012, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_012 : (fullMatrix (scaleRows 200000 z_k10_n05_012)).det = (-5069162190400000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_013 : Set (cube 4)}
    (hmeas_k10_n05_013 : MeasurableSet D_k10_n05_013)
    (hasc_k10_n05_013 : D_k10_n05_013 ⊆ ascending 4)
    (hgeom_k10_n05_013 : ∀ x ∈ D_k10_n05_013, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_013 : (fullMatrix (scaleRows 200000 z_k10_n05_013)).det = (-5069162190400000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_014 : Set (cube 4)}
    (hmeas_k10_n05_014 : MeasurableSet D_k10_n05_014)
    (hasc_k10_n05_014 : D_k10_n05_014 ⊆ ascending 4)
    (hgeom_k10_n05_014 : ∀ x ∈ D_k10_n05_014, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_014 : (fullMatrix (scaleRows 200000 z_k10_n05_014)).det = (5069162190400000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_015 : Set (cube 4)}
    (hmeas_k10_n05_015 : MeasurableSet D_k10_n05_015)
    (hasc_k10_n05_015 : D_k10_n05_015 ⊆ ascending 4)
    (hgeom_k10_n05_015 : ∀ x ∈ D_k10_n05_015, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_015 : (fullMatrix (scaleRows 200000 z_k10_n05_015)).det = (29037832885600000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_016 : Set (cube 4)}
    (hmeas_k10_n05_016 : MeasurableSet D_k10_n05_016)
    (hasc_k10_n05_016 : D_k10_n05_016 ⊆ ascending 4)
    (hgeom_k10_n05_016 : ∀ x ∈ D_k10_n05_016, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_016 : (fullMatrix (scaleRows 200000 z_k10_n05_016)).det = (29037832885600000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_017 : Set (cube 4)}
    (hmeas_k10_n05_017 : MeasurableSet D_k10_n05_017)
    (hasc_k10_n05_017 : D_k10_n05_017 ⊆ ascending 4)
    (hgeom_k10_n05_017 : ∀ x ∈ D_k10_n05_017, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_017 : (fullMatrix (scaleRows 200000 z_k10_n05_017)).det = (-29037832885600000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_018 : Set (cube 4)}
    (hmeas_k10_n05_018 : MeasurableSet D_k10_n05_018)
    (hasc_k10_n05_018 : D_k10_n05_018 ⊆ ascending 4)
    (hgeom_k10_n05_018 : ∀ x ∈ D_k10_n05_018, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_018 : (fullMatrix (scaleRows 200000 z_k10_n05_018)).det = (29675497051200000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_019 : Set (cube 4)}
    (hmeas_k10_n05_019 : MeasurableSet D_k10_n05_019)
    (hasc_k10_n05_019 : D_k10_n05_019 ⊆ ascending 4)
    (hgeom_k10_n05_019 : ∀ x ∈ D_k10_n05_019, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_019 : (fullMatrix (scaleRows 200000 z_k10_n05_019)).det = (29675497051200000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_020 : Set (cube 4)}
    (hmeas_k10_n05_020 : MeasurableSet D_k10_n05_020)
    (hasc_k10_n05_020 : D_k10_n05_020 ⊆ ascending 4)
    (hgeom_k10_n05_020 : ∀ x ∈ D_k10_n05_020, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_020 : (fullMatrix (scaleRows 200000 z_k10_n05_020)).det = (-29675497051200000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_021 : Set (cube 4)}
    (hmeas_k10_n05_021 : MeasurableSet D_k10_n05_021)
    (hasc_k10_n05_021 : D_k10_n05_021 ⊆ ascending 4)
    (hgeom_k10_n05_021 : ∀ x ∈ D_k10_n05_021, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_021 : (fullMatrix (scaleRows 200000 z_k10_n05_021)).det = (-27140915956000000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_022 : Set (cube 4)}
    (hmeas_k10_n05_022 : MeasurableSet D_k10_n05_022)
    (hasc_k10_n05_022 : D_k10_n05_022 ⊆ ascending 4)
    (hgeom_k10_n05_022 : ∀ x ∈ D_k10_n05_022, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_022 : (fullMatrix (scaleRows 200000 z_k10_n05_022)).det = (27140915956000000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_023 : Set (cube 4)}
    (hmeas_k10_n05_023 : MeasurableSet D_k10_n05_023)
    (hasc_k10_n05_023 : D_k10_n05_023 ⊆ ascending 4)
    (hgeom_k10_n05_023 : ∀ x ∈ D_k10_n05_023, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_023 : (fullMatrix (scaleRows 200000 z_k10_n05_023)).det = (-27140915956000000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_024 : Set (cube 4)}
    (hmeas_k10_n05_024 : MeasurableSet D_k10_n05_024)
    (hasc_k10_n05_024 : D_k10_n05_024 ⊆ ascending 4)
    (hgeom_k10_n05_024 : ∀ x ∈ D_k10_n05_024, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_024 : (fullMatrix (scaleRows 200000 z_k10_n05_024)).det = (27140915956000000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_025 : Set (cube 4)}
    (hmeas_k10_n05_025 : MeasurableSet D_k10_n05_025)
    (hasc_k10_n05_025 : D_k10_n05_025 ⊆ ascending 4)
    (hgeom_k10_n05_025 : ∀ x ∈ D_k10_n05_025, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_025 : (fullMatrix (scaleRows 200000 z_k10_n05_025)).det = (-26503251790400000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_026 : Set (cube 4)}
    (hmeas_k10_n05_026 : MeasurableSet D_k10_n05_026)
    (hasc_k10_n05_026 : D_k10_n05_026 ⊆ ascending 4)
    (hgeom_k10_n05_026 : ∀ x ∈ D_k10_n05_026, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_026 : (fullMatrix (scaleRows 200000 z_k10_n05_026)).det = (27140915956000000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_027 : Set (cube 4)}
    (hmeas_k10_n05_027 : MeasurableSet D_k10_n05_027)
    (hasc_k10_n05_027 : D_k10_n05_027 ⊆ ascending 4)
    (hgeom_k10_n05_027 : ∀ x ∈ D_k10_n05_027, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_027 : (fullMatrix (scaleRows 600000 z_k10_n05_027)).det = (-23541158318580000000:ℤ) / (600000^5:ℤ))
    {D_k10_n05_028 : Set (cube 4)}
    (hmeas_k10_n05_028 : MeasurableSet D_k10_n05_028)
    (hasc_k10_n05_028 : D_k10_n05_028 ⊆ ascending 4)
    (hgeom_k10_n05_028 : ∀ x ∈ D_k10_n05_028, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_028 : (fullMatrix (scaleRows 600000 z_k10_n05_028)).det = (22988068912872000000:ℤ) / (600000^5:ℤ))
    {D_k10_n05_029 : Set (cube 4)}
    (hmeas_k10_n05_029 : MeasurableSet D_k10_n05_029)
    (hasc_k10_n05_029 : D_k10_n05_029 ⊆ ascending 4)
    (hgeom_k10_n05_029 : ∀ x ∈ D_k10_n05_029, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_029 : (fullMatrix (scaleRows 600000 z_k10_n05_029)).det = (-22447974105244800000:ℤ) / (600000^5:ℤ))
    {D_k10_n05_030 : Set (cube 4)}
    (hmeas_k10_n05_030 : MeasurableSet D_k10_n05_030)
    (hasc_k10_n05_030 : D_k10_n05_030 ⊆ ascending 4)
    (hgeom_k10_n05_030 : ∀ x ∈ D_k10_n05_030, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_030 : (fullMatrix (scaleRows 600000 z_k10_n05_030)).det = (-23541158318580000000:ℤ) / (600000^5:ℤ))
    {D_k10_n05_031 : Set (cube 4)}
    (hmeas_k10_n05_031 : MeasurableSet D_k10_n05_031)
    (hasc_k10_n05_031 : D_k10_n05_031 ⊆ ascending 4)
    (hgeom_k10_n05_031 : ∀ x ∈ D_k10_n05_031, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_031 : (fullMatrix (scaleRows 600000 z_k10_n05_031)).det = (22988068912872000000:ℤ) / (600000^5:ℤ))
    {D_k10_n05_032 : Set (cube 4)}
    (hmeas_k10_n05_032 : MeasurableSet D_k10_n05_032)
    (hasc_k10_n05_032 : D_k10_n05_032 ⊆ ascending 4)
    (hgeom_k10_n05_032 : ∀ x ∈ D_k10_n05_032, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 3 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_032 : (fullMatrix (scaleRows 600000 z_k10_n05_032)).det = (-23541158318580000000:ℤ) / (600000^5:ℤ))
    {D_k10_n05_033 : Set (cube 4)}
    (hmeas_k10_n05_033 : MeasurableSet D_k10_n05_033)
    (hasc_k10_n05_033 : D_k10_n05_033 ⊆ ascending 4)
    (hgeom_k10_n05_033 : ∀ x ∈ D_k10_n05_033, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_033 : (fullMatrix (scaleRows 100000 z_k10_n05_033)).det = (1259303422300000:ℤ) / (100000^5:ℤ))
    {D_k10_n05_034 : Set (cube 4)}
    (hmeas_k10_n05_034 : MeasurableSet D_k10_n05_034)
    (hasc_k10_n05_034 : D_k10_n05_034 ⊆ ascending 4)
    (hgeom_k10_n05_034 : ∀ x ∈ D_k10_n05_034, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_034 : (fullMatrix (scaleRows 100000 z_k10_n05_034)).det = (1259303422300000:ℤ) / (100000^5:ℤ))
    {D_k10_n05_035 : Set (cube 4)}
    (hmeas_k10_n05_035 : MeasurableSet D_k10_n05_035)
    (hasc_k10_n05_035 : D_k10_n05_035 ⊆ ascending 4)
    (hgeom_k10_n05_035 : ∀ x ∈ D_k10_n05_035, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_035 : (fullMatrix (scaleRows 100000 z_k10_n05_035)).det = (-1259303422300000:ℤ) / (100000^5:ℤ))
    {D_k10_n05_036 : Set (cube 4)}
    (hmeas_k10_n05_036 : MeasurableSet D_k10_n05_036)
    (hasc_k10_n05_036 : D_k10_n05_036 ⊆ ascending 4)
    (hgeom_k10_n05_036 : ∀ x ∈ D_k10_n05_036, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_036 : (fullMatrix (scaleRows 100000 z_k10_n05_036)).det = (6264769966400000:ℤ) / (100000^5:ℤ))
    {D_k10_n05_037 : Set (cube 4)}
    (hmeas_k10_n05_037 : MeasurableSet D_k10_n05_037)
    (hasc_k10_n05_037 : D_k10_n05_037 ⊆ ascending 4)
    (hgeom_k10_n05_037 : ∀ x ∈ D_k10_n05_037, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_037 : (fullMatrix (scaleRows 200000 z_k10_n05_037)).det = (-230838570670400000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_038 : Set (cube 4)}
    (hmeas_k10_n05_038 : MeasurableSet D_k10_n05_038)
    (hasc_k10_n05_038 : D_k10_n05_038 ⊆ ascending 4)
    (hgeom_k10_n05_038 : ∀ x ∈ D_k10_n05_038, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_038 : (fullMatrix (scaleRows 200000 z_k10_n05_038)).det = (230838570670400000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_039 : Set (cube 4)}
    (hmeas_k10_n05_039 : MeasurableSet D_k10_n05_039)
    (hasc_k10_n05_039 : D_k10_n05_039 ⊆ ascending 4)
    (hgeom_k10_n05_039 : ∀ x ∈ D_k10_n05_039, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_039 : (fullMatrix (scaleRows 200000 z_k10_n05_039)).det = (-1148373393587200000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_040 : Set (cube 4)}
    (hmeas_k10_n05_040 : MeasurableSet D_k10_n05_040)
    (hasc_k10_n05_040 : D_k10_n05_040 ⊆ ascending 4)
    (hgeom_k10_n05_040 : ∀ x ∈ D_k10_n05_040, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_040 : (fullMatrix (scaleRows 200000 z_k10_n05_040)).det = (-235907732860800000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_041 : Set (cube 4)}
    (hmeas_k10_n05_041 : MeasurableSet D_k10_n05_041)
    (hasc_k10_n05_041 : D_k10_n05_041 ⊆ ascending 4)
    (hgeom_k10_n05_041 : ∀ x ∈ D_k10_n05_041, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_041 : (fullMatrix (scaleRows 200000 z_k10_n05_041)).det = (-215758878104000000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_042 : Set (cube 4)}
    (hmeas_k10_n05_042 : MeasurableSet D_k10_n05_042)
    (hasc_k10_n05_042 : D_k10_n05_042 ⊆ ascending 4)
    (hgeom_k10_n05_042 : ∀ x ∈ D_k10_n05_042, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_042 : (fullMatrix (scaleRows 200000 z_k10_n05_042)).det = (215758878104000000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_043 : Set (cube 4)}
    (hmeas_k10_n05_043 : MeasurableSet D_k10_n05_043)
    (hasc_k10_n05_043 : D_k10_n05_043 ⊆ ascending 4)
    (hgeom_k10_n05_043 : ∀ x ∈ D_k10_n05_043, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_043 : (fullMatrix (scaleRows 200000 z_k10_n05_043)).det = (-215758878104000000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_044 : Set (cube 4)}
    (hmeas_k10_n05_044 : MeasurableSet D_k10_n05_044)
    (hasc_k10_n05_044 : D_k10_n05_044 ⊆ ascending 4)
    (hgeom_k10_n05_044 : ∀ x ∈ D_k10_n05_044, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_044 : (fullMatrix (scaleRows 200000 z_k10_n05_044)).det = (210689715913600000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_045 : Set (cube 4)}
    (hmeas_k10_n05_045 : MeasurableSet D_k10_n05_045)
    (hasc_k10_n05_045 : D_k10_n05_045 ⊆ ascending 4)
    (hgeom_k10_n05_045 : ∀ x ∈ D_k10_n05_045, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_045 : (fullMatrix (scaleRows 200000 z_k10_n05_045)).det = (947900754662400000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_046 : Set (cube 4)}
    (hmeas_k10_n05_046 : MeasurableSet D_k10_n05_046)
    (hasc_k10_n05_046 : D_k10_n05_046 ⊆ ascending 4)
    (hgeom_k10_n05_046 : ∀ x ∈ D_k10_n05_046, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_046 : (fullMatrix (scaleRows 200000 z_k10_n05_046)).det = (-1048137074124800000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_047 : Set (cube 4)}
    (hmeas_k10_n05_047 : MeasurableSet D_k10_n05_047)
    (hasc_k10_n05_047 : D_k10_n05_047 ⊆ ascending 4)
    (hgeom_k10_n05_047 : ∀ x ∈ D_k10_n05_047, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_047 : (fullMatrix (scaleRows 200000 z_k10_n05_047)).det = (-215758878104000000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_048 : Set (cube 4)}
    (hmeas_k10_n05_048 : MeasurableSet D_k10_n05_048)
    (hasc_k10_n05_048 : D_k10_n05_048 ⊆ ascending 4)
    (hgeom_k10_n05_048 : ∀ x ∈ D_k10_n05_048, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_048 : (fullMatrix (scaleRows 200000 z_k10_n05_048)).det = (1073355091072000000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_049 : Set (cube 4)}
    (hmeas_k10_n05_049 : MeasurableSet D_k10_n05_049)
    (hasc_k10_n05_049 : D_k10_n05_049 ⊆ ascending 4)
    (hgeom_k10_n05_049 : ∀ x ∈ D_k10_n05_049, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_049 : (fullMatrix (scaleRows 600000 z_k10_n05_049)).det = (182745489004848000000:ℤ) / (600000^5:ℤ))
    {D_k10_n05_050 : Set (cube 4)}
    (hmeas_k10_n05_050 : MeasurableSet D_k10_n05_050)
    (hasc_k10_n05_050 : D_k10_n05_050 ⊆ ascending 4)
    (hgeom_k10_n05_050 : ∀ x ∈ D_k10_n05_050, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_050 : (fullMatrix (scaleRows 600000 z_k10_n05_050)).det = (-178451962214803200000:ℤ) / (600000^5:ℤ))
    {D_k10_n05_051 : Set (cube 4)}
    (hmeas_k10_n05_051 : MeasurableSet D_k10_n05_051)
    (hasc_k10_n05_051 : D_k10_n05_051 ⊆ ascending 4)
    (hgeom_k10_n05_051 : ∀ x ∈ D_k10_n05_051, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_051 : (fullMatrix (scaleRows 600000 z_k10_n05_051)).det = (-802861919106508800000:ℤ) / (600000^5:ℤ))
    {D_k10_n05_052 : Set (cube 4)}
    (hmeas_k10_n05_052 : MeasurableSet D_k10_n05_052)
    (hasc_k10_n05_052 : D_k10_n05_052 ⊆ ascending 4)
    (hgeom_k10_n05_052 : ∀ x ∈ D_k10_n05_052, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_052 : (fullMatrix (scaleRows 600000 z_k10_n05_052)).det = (887761022110617600000:ℤ) / (600000^5:ℤ))
    {D_k10_n05_053 : Set (cube 4)}
    (hmeas_k10_n05_053 : MeasurableSet D_k10_n05_053)
    (hasc_k10_n05_053 : D_k10_n05_053 ⊆ ascending 4)
    (hgeom_k10_n05_053 : ∀ x ∈ D_k10_n05_053, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_053 : (fullMatrix (scaleRows 600000 z_k10_n05_053)).det = (182745489004848000000:ℤ) / (600000^5:ℤ))
    {D_k10_n05_054 : Set (cube 4)}
    (hmeas_k10_n05_054 : MeasurableSet D_k10_n05_054)
    (hasc_k10_n05_054 : D_k10_n05_054 ⊆ ascending 4)
    (hgeom_k10_n05_054 : ∀ x ∈ D_k10_n05_054, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_054 : (fullMatrix (scaleRows 600000 z_k10_n05_054)).det = (-909120415889664000000:ℤ) / (600000^5:ℤ))
    {D_k10_n05_055 : Set (cube 4)}
    (hmeas_k10_n05_055 : MeasurableSet D_k10_n05_055)
    (hasc_k10_n05_055 : D_k10_n05_055 ⊆ ascending 4)
    (hgeom_k10_n05_055 : ∀ x ∈ D_k10_n05_055, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_055 : (fullMatrix (scaleRows 600000 z_k10_n05_055)).det = (187142317389720000000:ℤ) / (600000^5:ℤ))
    {D_k10_n05_056 : Set (cube 4)}
    (hmeas_k10_n05_056 : MeasurableSet D_k10_n05_056)
    (hasc_k10_n05_056 : D_k10_n05_056 ⊆ ascending 4)
    (hgeom_k10_n05_056 : ∀ x ∈ D_k10_n05_056, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_056 : (fullMatrix (scaleRows 600000 z_k10_n05_056)).det = (-187142317389720000000:ℤ) / (600000^5:ℤ))
    {D_k10_n05_057 : Set (cube 4)}
    (hmeas_k10_n05_057 : MeasurableSet D_k10_n05_057)
    (hasc_k10_n05_057 : D_k10_n05_057 ⊆ ascending 4)
    (hgeom_k10_n05_057 : ∀ x ∈ D_k10_n05_057, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_057 : (fullMatrix (scaleRows 600000 z_k10_n05_057)).det = (187142317389720000000:ℤ) / (600000^5:ℤ))
    {D_k10_n05_058 : Set (cube 4)}
    (hmeas_k10_n05_058 : MeasurableSet D_k10_n05_058)
    (hasc_k10_n05_058 : D_k10_n05_058 ⊆ ascending 4)
    (hgeom_k10_n05_058 : ∀ x ∈ D_k10_n05_058, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_058 : (fullMatrix (scaleRows 600000 z_k10_n05_058)).det = (726081957978854400000:ℤ) / (600000^5:ℤ))
    {D_k10_n05_059 : Set (cube 4)}
    (hmeas_k10_n05_059 : MeasurableSet D_k10_n05_059)
    (hasc_k10_n05_059 : D_k10_n05_059 ⊆ ascending 4)
    (hgeom_k10_n05_059 : ∀ x ∈ D_k10_n05_059, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_059 : (fullMatrix (scaleRows 600000 z_k10_n05_059)).det = (-822178653512832000000:ℤ) / (600000^5:ℤ))
    {D_k10_n05_060 : Set (cube 4)}
    (hmeas_k10_n05_060 : MeasurableSet D_k10_n05_060)
    (hasc_k10_n05_060 : D_k10_n05_060 ⊆ ascending 4)
    (hgeom_k10_n05_060 : ∀ x ∈ D_k10_n05_060, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_060 : (fullMatrix (scaleRows 600000 z_k10_n05_060)).det = (930993713400960000000:ℤ) / (600000^5:ℤ))
    {D_k10_n05_061 : Set (cube 4)}
    (hmeas_k10_n05_061 : MeasurableSet D_k10_n05_061)
    (hasc_k10_n05_061 : D_k10_n05_061 ⊆ ascending 4)
    (hgeom_k10_n05_061 : ∀ x ∈ D_k10_n05_061, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_061 : (fullMatrix (scaleRows 1200000 z_k10_n05_061)).det = (211587505620513523200000:ℤ) / (1200000^5:ℤ))
    {D_k10_n05_062 : Set (cube 4)}
    (hmeas_k10_n05_062 : MeasurableSet D_k10_n05_062)
    (hasc_k10_n05_062 : D_k10_n05_062 ⊆ ascending 4)
    (hgeom_k10_n05_062 : ∀ x ∈ D_k10_n05_062, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_062 : (fullMatrix (scaleRows 600000 z_k10_n05_062)).det = (-2591687890882944000000:ℤ) / (600000^5:ℤ))
    {D_k10_n05_063 : Set (cube 4)}
    (hmeas_k10_n05_063 : MeasurableSet D_k10_n05_063)
    (hasc_k10_n05_063 : D_k10_n05_063 ⊆ ascending 4)
    (hgeom_k10_n05_063 : ∀ x ∈ D_k10_n05_063, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_063 : (fullMatrix (scaleRows 600000 z_k10_n05_063)).det = (2934696885160320000000:ℤ) / (600000^5:ℤ))
    {D_k10_n05_064 : Set (cube 4)}
    (hmeas_k10_n05_064 : MeasurableSet D_k10_n05_064)
    (hasc_k10_n05_064 : D_k10_n05_064 ⊆ ascending 4)
    (hgeom_k10_n05_064 : ∀ x ∈ D_k10_n05_064, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 4 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_064 : (fullMatrix (scaleRows 600000 z_k10_n05_064)).det = (-3323103000969600000000:ℤ) / (600000^5:ℤ))
    {D_k10_n05_065 : Set (cube 4)}
    (hmeas_k10_n05_065 : MeasurableSet D_k10_n05_065)
    (hasc_k10_n05_065 : D_k10_n05_065 ⊆ ascending 4)
    (hgeom_k10_n05_065 : ∀ x ∈ D_k10_n05_065, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_065 : (fullMatrix (scaleRows 100000 z_k10_n05_065)).det = (-5005466544100000:ℤ) / (100000^5:ℤ))
    {D_k10_n05_066 : Set (cube 4)}
    (hmeas_k10_n05_066 : MeasurableSet D_k10_n05_066)
    (hasc_k10_n05_066 : D_k10_n05_066 ⊆ ascending 4)
    (hgeom_k10_n05_066 : ∀ x ∈ D_k10_n05_066, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_066 : (fullMatrix (scaleRows 200000 z_k10_n05_066)).det = (917534822916800000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_067 : Set (cube 4)}
    (hmeas_k10_n05_067 : MeasurableSet D_k10_n05_067)
    (hasc_k10_n05_067 : D_k10_n05_067 ⊆ ascending 4)
    (hgeom_k10_n05_067 : ∀ x ∈ D_k10_n05_067, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_067 : (fullMatrix (scaleRows 200000 z_k10_n05_067)).det = (-757359893505600000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_068 : Set (cube 4)}
    (hmeas_k10_n05_068 : MeasurableSet D_k10_n05_068)
    (hasc_k10_n05_068 : D_k10_n05_068 ⊆ ascending 4)
    (hgeom_k10_n05_068 : ∀ x ∈ D_k10_n05_068, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_068 : (fullMatrix (scaleRows 200000 z_k10_n05_068)).det = (837447358211200000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_069 : Set (cube 4)}
    (hmeas_k10_n05_069 : MeasurableSet D_k10_n05_069)
    (hasc_k10_n05_069 : D_k10_n05_069 ⊆ ascending 4)
    (hgeom_k10_n05_069 : ∀ x ∈ D_k10_n05_069, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_069 : (fullMatrix (scaleRows 200000 z_k10_n05_069)).det = (-677272428800000000:ℤ) / (200000^5:ℤ))
    {D_k10_n05_070 : Set (cube 4)}
    (hmeas_k10_n05_070 : MeasurableSet D_k10_n05_070)
    (hasc_k10_n05_070 : D_k10_n05_070 ⊆ ascending 4)
    (hgeom_k10_n05_070 : ∀ x ∈ D_k10_n05_070, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_070 : (fullMatrix (scaleRows 600000 z_k10_n05_070)).det = (641475823880707200000:ℤ) / (600000^5:ℤ))
    {D_k10_n05_071 : Set (cube 4)}
    (hmeas_k10_n05_071 : MeasurableSet D_k10_n05_071)
    (hasc_k10_n05_071 : D_k10_n05_071 ⊆ ascending 4)
    (hgeom_k10_n05_071 : ∀ x ∈ D_k10_n05_071, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_071 : (fullMatrix (scaleRows 600000 z_k10_n05_071)).det = (-709309059895814400000:ℤ) / (600000^5:ℤ))
    {D_k10_n05_072 : Set (cube 4)}
    (hmeas_k10_n05_072 : MeasurableSet D_k10_n05_072)
    (hasc_k10_n05_072 : D_k10_n05_072 ⊆ ascending 4)
    (hgeom_k10_n05_072 : ∀ x ∈ D_k10_n05_072, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_072 : (fullMatrix (scaleRows 600000 z_k10_n05_072)).det = (573642587865600000000:ℤ) / (600000^5:ℤ))
    {D_k10_n05_073 : Set (cube 4)}
    (hmeas_k10_n05_073 : MeasurableSet D_k10_n05_073)
    (hasc_k10_n05_073 : D_k10_n05_073 ⊆ ascending 4)
    (hgeom_k10_n05_073 : ∀ x ∈ D_k10_n05_073, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_073 : (fullMatrix (scaleRows 600000 z_k10_n05_073)).det = (-580129672506753600000:ℤ) / (600000^5:ℤ))
    {D_k10_n05_074 : Set (cube 4)}
    (hmeas_k10_n05_074 : MeasurableSet D_k10_n05_074)
    (hasc_k10_n05_074 : D_k10_n05_074 ⊆ ascending 4)
    (hgeom_k10_n05_074 : ∀ x ∈ D_k10_n05_074, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_074 : (fullMatrix (scaleRows 600000 z_k10_n05_074)).det = (518783521132800000000:ℤ) / (600000^5:ℤ))
    {D_k10_n05_075 : Set (cube 4)}
    (hmeas_k10_n05_075 : MeasurableSet D_k10_n05_075)
    (hasc_k10_n05_075 : D_k10_n05_075 ⊆ ascending 4)
    (hgeom_k10_n05_075 : ∀ x ∈ D_k10_n05_075, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_075 : (fullMatrix (scaleRows 300000 z_k10_n05_075)).det = (-14497639200000000000:ℤ) / (300000^5:ℤ))
    {D_k10_n05_076 : Set (cube 4)}
    (hmeas_k10_n05_076 : MeasurableSet D_k10_n05_076)
    (hasc_k10_n05_076 : D_k10_n05_076 ⊆ ascending 4)
    (hgeom_k10_n05_076 : ∀ x ∈ D_k10_n05_076, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_076 : (fullMatrix (scaleRows 400000 z_k10_n05_076)).det = (180611978536281600000:ℤ) / (400000^5:ℤ))
    {D_k10_n05_077 : Set (cube 4)}
    (hmeas_k10_n05_077 : MeasurableSet D_k10_n05_077)
    (hasc_k10_n05_077 : D_k10_n05_077 ⊆ ascending 4)
    (hgeom_k10_n05_077 : ∀ x ∈ D_k10_n05_077, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_077 : (fullMatrix (scaleRows 400000 z_k10_n05_077)).det = (-161513059276800000000:ℤ) / (400000^5:ℤ))
    {D_k10_n05_078 : Set (cube 4)}
    (hmeas_k10_n05_078 : MeasurableSet D_k10_n05_078)
    (hasc_k10_n05_078 : D_k10_n05_078 ⊆ ascending 4)
    (hgeom_k10_n05_078 : ∀ x ∈ D_k10_n05_078, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_078 : (fullMatrix (scaleRows 1200000 z_k10_n05_078)).det = (35097405235200000000000:ℤ) / (1200000^5:ℤ))
    {D_k10_n05_079 : Set (cube 4)}
    (hmeas_k10_n05_079 : MeasurableSet D_k10_n05_079)
    (hasc_k10_n05_079 : D_k10_n05_079 ⊆ ascending 4)
    (hgeom_k10_n05_079 : ∀ x ∈ D_k10_n05_079, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_079 : (fullMatrix (scaleRows 1200000 z_k10_n05_079)).det = (-31386009600000000000000:ℤ) / (1200000^5:ℤ))
    {D_k10_n05_080 : Set (cube 4)}
    (hmeas_k10_n05_080 : MeasurableSet D_k10_n05_080)
    (hasc_k10_n05_080 : D_k10_n05_080 ⊆ ascending 4)
    (hgeom_k10_n05_080 : ∀ x ∈ D_k10_n05_080, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 10) (finish x) 5 ∧ readsCut 10 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k10_n05_080 : (fullMatrix (scaleRows 1500 z_k10_n05_080)).det = (162000000:ℤ) / (1500^5:ℤ)) :
    (sheet 10 (shell (scaleRows 200000 z_k10_n05_000) ∩ D_k10_n05_000)+sheet 10 (shell (scaleRows 200000 z_k10_n05_001) ∩ D_k10_n05_001)+sheet 10 (shell (scaleRows 200000 z_k10_n05_002) ∩ D_k10_n05_002)+sheet 10 (shell (scaleRows 200000 z_k10_n05_003) ∩ D_k10_n05_003)+sheet 10 (shell (scaleRows 200000 z_k10_n05_004) ∩ D_k10_n05_004)+sheet 10 (shell (scaleRows 400000 z_k10_n05_005) ∩ D_k10_n05_005)+sheet 10 (shell (scaleRows 400000 z_k10_n05_006) ∩ D_k10_n05_006)+sheet 10 (shell (scaleRows 400000 z_k10_n05_007) ∩ D_k10_n05_007)+sheet 10 (shell (scaleRows 400000 z_k10_n05_008) ∩ D_k10_n05_008)+sheet 10 (shell (scaleRows 200000 z_k10_n05_009) ∩ D_k10_n05_009)+sheet 10 (shell (scaleRows 200000 z_k10_n05_010) ∩ D_k10_n05_010)+sheet 10 (shell (scaleRows 200000 z_k10_n05_011) ∩ D_k10_n05_011)+sheet 10 (shell (scaleRows 200000 z_k10_n05_012) ∩ D_k10_n05_012)+sheet 10 (shell (scaleRows 200000 z_k10_n05_013) ∩ D_k10_n05_013)+sheet 10 (shell (scaleRows 200000 z_k10_n05_014) ∩ D_k10_n05_014)+sheet 10 (shell (scaleRows 200000 z_k10_n05_015) ∩ D_k10_n05_015)+sheet 10 (shell (scaleRows 200000 z_k10_n05_016) ∩ D_k10_n05_016)+sheet 10 (shell (scaleRows 200000 z_k10_n05_017) ∩ D_k10_n05_017)+sheet 10 (shell (scaleRows 200000 z_k10_n05_018) ∩ D_k10_n05_018)+sheet 10 (shell (scaleRows 200000 z_k10_n05_019) ∩ D_k10_n05_019)+sheet 10 (shell (scaleRows 200000 z_k10_n05_020) ∩ D_k10_n05_020)+sheet 10 (shell (scaleRows 200000 z_k10_n05_021) ∩ D_k10_n05_021)+sheet 10 (shell (scaleRows 200000 z_k10_n05_022) ∩ D_k10_n05_022)+sheet 10 (shell (scaleRows 200000 z_k10_n05_023) ∩ D_k10_n05_023)+sheet 10 (shell (scaleRows 200000 z_k10_n05_024) ∩ D_k10_n05_024)+sheet 10 (shell (scaleRows 200000 z_k10_n05_025) ∩ D_k10_n05_025)+sheet 10 (shell (scaleRows 200000 z_k10_n05_026) ∩ D_k10_n05_026)+sheet 10 (shell (scaleRows 600000 z_k10_n05_027) ∩ D_k10_n05_027)+sheet 10 (shell (scaleRows 600000 z_k10_n05_028) ∩ D_k10_n05_028)+sheet 10 (shell (scaleRows 600000 z_k10_n05_029) ∩ D_k10_n05_029)+sheet 10 (shell (scaleRows 600000 z_k10_n05_030) ∩ D_k10_n05_030)+sheet 10 (shell (scaleRows 600000 z_k10_n05_031) ∩ D_k10_n05_031)+sheet 10 (shell (scaleRows 600000 z_k10_n05_032) ∩ D_k10_n05_032)+sheet 10 (shell (scaleRows 100000 z_k10_n05_033) ∩ D_k10_n05_033)+sheet 10 (shell (scaleRows 100000 z_k10_n05_034) ∩ D_k10_n05_034)+sheet 10 (shell (scaleRows 100000 z_k10_n05_035) ∩ D_k10_n05_035)+sheet 10 (shell (scaleRows 100000 z_k10_n05_036) ∩ D_k10_n05_036)+sheet 10 (shell (scaleRows 200000 z_k10_n05_037) ∩ D_k10_n05_037)+sheet 10 (shell (scaleRows 200000 z_k10_n05_038) ∩ D_k10_n05_038)+sheet 10 (shell (scaleRows 200000 z_k10_n05_039) ∩ D_k10_n05_039)+sheet 10 (shell (scaleRows 200000 z_k10_n05_040) ∩ D_k10_n05_040)+sheet 10 (shell (scaleRows 200000 z_k10_n05_041) ∩ D_k10_n05_041)+sheet 10 (shell (scaleRows 200000 z_k10_n05_042) ∩ D_k10_n05_042)+sheet 10 (shell (scaleRows 200000 z_k10_n05_043) ∩ D_k10_n05_043)+sheet 10 (shell (scaleRows 200000 z_k10_n05_044) ∩ D_k10_n05_044)+sheet 10 (shell (scaleRows 200000 z_k10_n05_045) ∩ D_k10_n05_045)+sheet 10 (shell (scaleRows 200000 z_k10_n05_046) ∩ D_k10_n05_046)+sheet 10 (shell (scaleRows 200000 z_k10_n05_047) ∩ D_k10_n05_047)+sheet 10 (shell (scaleRows 200000 z_k10_n05_048) ∩ D_k10_n05_048)+sheet 10 (shell (scaleRows 600000 z_k10_n05_049) ∩ D_k10_n05_049)+sheet 10 (shell (scaleRows 600000 z_k10_n05_050) ∩ D_k10_n05_050)+sheet 10 (shell (scaleRows 600000 z_k10_n05_051) ∩ D_k10_n05_051)+sheet 10 (shell (scaleRows 600000 z_k10_n05_052) ∩ D_k10_n05_052)+sheet 10 (shell (scaleRows 600000 z_k10_n05_053) ∩ D_k10_n05_053)+sheet 10 (shell (scaleRows 600000 z_k10_n05_054) ∩ D_k10_n05_054)+sheet 10 (shell (scaleRows 600000 z_k10_n05_055) ∩ D_k10_n05_055)+sheet 10 (shell (scaleRows 600000 z_k10_n05_056) ∩ D_k10_n05_056)+sheet 10 (shell (scaleRows 600000 z_k10_n05_057) ∩ D_k10_n05_057)+sheet 10 (shell (scaleRows 600000 z_k10_n05_058) ∩ D_k10_n05_058)+sheet 10 (shell (scaleRows 600000 z_k10_n05_059) ∩ D_k10_n05_059)+sheet 10 (shell (scaleRows 600000 z_k10_n05_060) ∩ D_k10_n05_060)+sheet 10 (shell (scaleRows 1200000 z_k10_n05_061) ∩ D_k10_n05_061)+sheet 10 (shell (scaleRows 600000 z_k10_n05_062) ∩ D_k10_n05_062)+sheet 10 (shell (scaleRows 600000 z_k10_n05_063) ∩ D_k10_n05_063)+sheet 10 (shell (scaleRows 600000 z_k10_n05_064) ∩ D_k10_n05_064)+sheet 10 (shell (scaleRows 100000 z_k10_n05_065) ∩ D_k10_n05_065)+sheet 10 (shell (scaleRows 200000 z_k10_n05_066) ∩ D_k10_n05_066)+sheet 10 (shell (scaleRows 200000 z_k10_n05_067) ∩ D_k10_n05_067)+sheet 10 (shell (scaleRows 200000 z_k10_n05_068) ∩ D_k10_n05_068)+sheet 10 (shell (scaleRows 200000 z_k10_n05_069) ∩ D_k10_n05_069)+sheet 10 (shell (scaleRows 600000 z_k10_n05_070) ∩ D_k10_n05_070)+sheet 10 (shell (scaleRows 600000 z_k10_n05_071) ∩ D_k10_n05_071)+sheet 10 (shell (scaleRows 600000 z_k10_n05_072) ∩ D_k10_n05_072)+sheet 10 (shell (scaleRows 600000 z_k10_n05_073) ∩ D_k10_n05_073)+sheet 10 (shell (scaleRows 600000 z_k10_n05_074) ∩ D_k10_n05_074)+sheet 10 (shell (scaleRows 300000 z_k10_n05_075) ∩ D_k10_n05_075)+sheet 10 (shell (scaleRows 400000 z_k10_n05_076) ∩ D_k10_n05_076)+sheet 10 (shell (scaleRows 400000 z_k10_n05_077) ∩ D_k10_n05_077)+sheet 10 (shell (scaleRows 1200000 z_k10_n05_078) ∩ D_k10_n05_078)+sheet 10 (shell (scaleRows 1200000 z_k10_n05_079) ∩ D_k10_n05_079)+sheet 10 (shell (scaleRows 1500 z_k10_n05_080) ∩ D_k10_n05_080)) ≤ (rate 10 3:ℝ) / 10^14 := by
  calc
    _ ≤ ((125903:ℝ) / 10^14+(2092777:ℝ) / 10^14+(2063081:ℝ) / 10^14+(2037403:ℝ) / 10^14+(1997730:ℝ) / 10^14+(11327267:ℝ) / 10^14+(11370695:ℝ) / 10^14+(11140419:ℝ) / 10^14+(11631576:ℝ) / 10^14+(39381842:ℝ) / 10^14+(38822160:ℝ) / 10^14+(38292446:ℝ) / 10^14+(38137899:ℝ) / 10^14+(37617406:ℝ) / 10^14+(36978565:ℝ) / 10^14+(213983990:ℝ) / 10^14+(211090075:ℝ) / 10^14+(207529177:ℝ) / 10^14+(218201624:ℝ) / 10^14+(215263655:ℝ) / 10^14+(217175107:ℝ) / 10^14+(195393753:ℝ) / 10^14+(193487224:ℝ) / 10^14+(192905544:ℝ) / 10^14+(191115061:ℝ) / 10^14+(185330260:ℝ) / 10^14+(189831557:ℝ) / 10^14+(668416029:ℝ) / 10^14+(653221619:ℝ) / 10^14+(634062490:ℝ) / 10^14+(674525457:ℝ) / 10^14+(654135067:ℝ) / 10^14+(670063980:ℝ) / 10^14+(304433006:ℝ) / 10^14+(299070163:ℝ) / 10^14+(294015350:ℝ) / 10^14+(1438426036:ℝ) / 10^14+(1678228446:ℝ) / 10^14+(1649884693:ℝ) / 10^14+(8079617605:ℝ) / 10^14+(1711446682:ℝ) / 10^14+(1538291704:ℝ) / 10^14+(1533899991:ℝ) / 10^14+(1519406330:ℝ) / 10^14+(1473401661:ℝ) / 10^14+(6469851165:ℝ) / 10^14+(7219717814:ℝ) / 10^14+(1509391064:ℝ) / 10^14+(7395097318:ℝ) / 10^14+(5220391829:ℝ) / 10^14+(5062457263:ℝ) / 10^14+(22222391441:ℝ) / 10^14+(24802843774:ℝ) / 10^14+(5186291828:ℝ) / 10^14+(25412164806:ℝ) / 10^14+(5335875071:ℝ) / 10^14+(5321034447:ℝ) / 10^14+(5315214403:ℝ) / 10^14+(19760089820:ℝ) / 10^14+(22676901004:ℝ) / 10^14+(26047123370:ℝ) / 10^14+(185567039275:ℝ) / 10^14+(74276569439:ℝ) / 10^14+(85156682498:ℝ) / 10^14+(97785959020:ℝ) / 10^14+(1115814095:ℝ) / 10^14+(6277193459:ℝ) / 10^14+(5024690460:ℝ) / 10^14+(5606822828:ℝ) / 10^14+(4412651515:ℝ) / 10^14+(17258574260:ℝ) / 10^14+(19263318816:ℝ) / 10^14+(15167217883:ℝ) / 10^14+(15344861533:ℝ) / 10^14+(13531943779:ℝ) / 10^14+(11949652518:ℝ) / 10^14+(35818457375:ℝ) / 10^14+(31588393784:ℝ) / 10^14+(27894335990:ℝ) / 10^14+(24642894600:ℝ) / 10^14+(41183161405:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k10_n05_000 hf hmeas_k10_n05_000 hasc_k10_n05_000 hgeom_k10_n05_000 hdet_k10_n05_000) (sheet_k10_n05_001 hf hmeas_k10_n05_001 hasc_k10_n05_001 hgeom_k10_n05_001 hdet_k10_n05_001)) (sheet_k10_n05_002 hf hmeas_k10_n05_002 hasc_k10_n05_002 hgeom_k10_n05_002 hdet_k10_n05_002)) (sheet_k10_n05_003 hf hmeas_k10_n05_003 hasc_k10_n05_003 hgeom_k10_n05_003 hdet_k10_n05_003)) (sheet_k10_n05_004 hf hmeas_k10_n05_004 hasc_k10_n05_004 hgeom_k10_n05_004 hdet_k10_n05_004)) (sheet_k10_n05_005 hf hmeas_k10_n05_005 hasc_k10_n05_005 hgeom_k10_n05_005 hdet_k10_n05_005)) (sheet_k10_n05_006 hf hmeas_k10_n05_006 hasc_k10_n05_006 hgeom_k10_n05_006 hdet_k10_n05_006)) (sheet_k10_n05_007 hf hmeas_k10_n05_007 hasc_k10_n05_007 hgeom_k10_n05_007 hdet_k10_n05_007)) (sheet_k10_n05_008 hf hmeas_k10_n05_008 hasc_k10_n05_008 hgeom_k10_n05_008 hdet_k10_n05_008)) (sheet_k10_n05_009 hf hmeas_k10_n05_009 hasc_k10_n05_009 hgeom_k10_n05_009 hdet_k10_n05_009)) (sheet_k10_n05_010 hf hmeas_k10_n05_010 hasc_k10_n05_010 hgeom_k10_n05_010 hdet_k10_n05_010)) (sheet_k10_n05_011 hf hmeas_k10_n05_011 hasc_k10_n05_011 hgeom_k10_n05_011 hdet_k10_n05_011)) (sheet_k10_n05_012 hf hmeas_k10_n05_012 hasc_k10_n05_012 hgeom_k10_n05_012 hdet_k10_n05_012)) (sheet_k10_n05_013 hf hmeas_k10_n05_013 hasc_k10_n05_013 hgeom_k10_n05_013 hdet_k10_n05_013)) (sheet_k10_n05_014 hf hmeas_k10_n05_014 hasc_k10_n05_014 hgeom_k10_n05_014 hdet_k10_n05_014)) (sheet_k10_n05_015 hf hmeas_k10_n05_015 hasc_k10_n05_015 hgeom_k10_n05_015 hdet_k10_n05_015)) (sheet_k10_n05_016 hf hmeas_k10_n05_016 hasc_k10_n05_016 hgeom_k10_n05_016 hdet_k10_n05_016)) (sheet_k10_n05_017 hf hmeas_k10_n05_017 hasc_k10_n05_017 hgeom_k10_n05_017 hdet_k10_n05_017)) (sheet_k10_n05_018 hf hmeas_k10_n05_018 hasc_k10_n05_018 hgeom_k10_n05_018 hdet_k10_n05_018)) (sheet_k10_n05_019 hf hmeas_k10_n05_019 hasc_k10_n05_019 hgeom_k10_n05_019 hdet_k10_n05_019)) (sheet_k10_n05_020 hf hmeas_k10_n05_020 hasc_k10_n05_020 hgeom_k10_n05_020 hdet_k10_n05_020)) (sheet_k10_n05_021 hf hmeas_k10_n05_021 hasc_k10_n05_021 hgeom_k10_n05_021 hdet_k10_n05_021)) (sheet_k10_n05_022 hf hmeas_k10_n05_022 hasc_k10_n05_022 hgeom_k10_n05_022 hdet_k10_n05_022)) (sheet_k10_n05_023 hf hmeas_k10_n05_023 hasc_k10_n05_023 hgeom_k10_n05_023 hdet_k10_n05_023)) (sheet_k10_n05_024 hf hmeas_k10_n05_024 hasc_k10_n05_024 hgeom_k10_n05_024 hdet_k10_n05_024)) (sheet_k10_n05_025 hf hmeas_k10_n05_025 hasc_k10_n05_025 hgeom_k10_n05_025 hdet_k10_n05_025)) (sheet_k10_n05_026 hf hmeas_k10_n05_026 hasc_k10_n05_026 hgeom_k10_n05_026 hdet_k10_n05_026)) (sheet_k10_n05_027 hf hmeas_k10_n05_027 hasc_k10_n05_027 hgeom_k10_n05_027 hdet_k10_n05_027)) (sheet_k10_n05_028 hf hmeas_k10_n05_028 hasc_k10_n05_028 hgeom_k10_n05_028 hdet_k10_n05_028)) (sheet_k10_n05_029 hf hmeas_k10_n05_029 hasc_k10_n05_029 hgeom_k10_n05_029 hdet_k10_n05_029)) (sheet_k10_n05_030 hf hmeas_k10_n05_030 hasc_k10_n05_030 hgeom_k10_n05_030 hdet_k10_n05_030)) (sheet_k10_n05_031 hf hmeas_k10_n05_031 hasc_k10_n05_031 hgeom_k10_n05_031 hdet_k10_n05_031)) (sheet_k10_n05_032 hf hmeas_k10_n05_032 hasc_k10_n05_032 hgeom_k10_n05_032 hdet_k10_n05_032)) (sheet_k10_n05_033 hf hmeas_k10_n05_033 hasc_k10_n05_033 hgeom_k10_n05_033 hdet_k10_n05_033)) (sheet_k10_n05_034 hf hmeas_k10_n05_034 hasc_k10_n05_034 hgeom_k10_n05_034 hdet_k10_n05_034)) (sheet_k10_n05_035 hf hmeas_k10_n05_035 hasc_k10_n05_035 hgeom_k10_n05_035 hdet_k10_n05_035)) (sheet_k10_n05_036 hf hmeas_k10_n05_036 hasc_k10_n05_036 hgeom_k10_n05_036 hdet_k10_n05_036)) (sheet_k10_n05_037 hf hmeas_k10_n05_037 hasc_k10_n05_037 hgeom_k10_n05_037 hdet_k10_n05_037)) (sheet_k10_n05_038 hf hmeas_k10_n05_038 hasc_k10_n05_038 hgeom_k10_n05_038 hdet_k10_n05_038)) (sheet_k10_n05_039 hf hmeas_k10_n05_039 hasc_k10_n05_039 hgeom_k10_n05_039 hdet_k10_n05_039)) (sheet_k10_n05_040 hf hmeas_k10_n05_040 hasc_k10_n05_040 hgeom_k10_n05_040 hdet_k10_n05_040)) (sheet_k10_n05_041 hf hmeas_k10_n05_041 hasc_k10_n05_041 hgeom_k10_n05_041 hdet_k10_n05_041)) (sheet_k10_n05_042 hf hmeas_k10_n05_042 hasc_k10_n05_042 hgeom_k10_n05_042 hdet_k10_n05_042)) (sheet_k10_n05_043 hf hmeas_k10_n05_043 hasc_k10_n05_043 hgeom_k10_n05_043 hdet_k10_n05_043)) (sheet_k10_n05_044 hf hmeas_k10_n05_044 hasc_k10_n05_044 hgeom_k10_n05_044 hdet_k10_n05_044)) (sheet_k10_n05_045 hf hmeas_k10_n05_045 hasc_k10_n05_045 hgeom_k10_n05_045 hdet_k10_n05_045)) (sheet_k10_n05_046 hf hmeas_k10_n05_046 hasc_k10_n05_046 hgeom_k10_n05_046 hdet_k10_n05_046)) (sheet_k10_n05_047 hf hmeas_k10_n05_047 hasc_k10_n05_047 hgeom_k10_n05_047 hdet_k10_n05_047)) (sheet_k10_n05_048 hf hmeas_k10_n05_048 hasc_k10_n05_048 hgeom_k10_n05_048 hdet_k10_n05_048)) (sheet_k10_n05_049 hf hmeas_k10_n05_049 hasc_k10_n05_049 hgeom_k10_n05_049 hdet_k10_n05_049)) (sheet_k10_n05_050 hf hmeas_k10_n05_050 hasc_k10_n05_050 hgeom_k10_n05_050 hdet_k10_n05_050)) (sheet_k10_n05_051 hf hmeas_k10_n05_051 hasc_k10_n05_051 hgeom_k10_n05_051 hdet_k10_n05_051)) (sheet_k10_n05_052 hf hmeas_k10_n05_052 hasc_k10_n05_052 hgeom_k10_n05_052 hdet_k10_n05_052)) (sheet_k10_n05_053 hf hmeas_k10_n05_053 hasc_k10_n05_053 hgeom_k10_n05_053 hdet_k10_n05_053)) (sheet_k10_n05_054 hf hmeas_k10_n05_054 hasc_k10_n05_054 hgeom_k10_n05_054 hdet_k10_n05_054)) (sheet_k10_n05_055 hf hmeas_k10_n05_055 hasc_k10_n05_055 hgeom_k10_n05_055 hdet_k10_n05_055)) (sheet_k10_n05_056 hf hmeas_k10_n05_056 hasc_k10_n05_056 hgeom_k10_n05_056 hdet_k10_n05_056)) (sheet_k10_n05_057 hf hmeas_k10_n05_057 hasc_k10_n05_057 hgeom_k10_n05_057 hdet_k10_n05_057)) (sheet_k10_n05_058 hf hmeas_k10_n05_058 hasc_k10_n05_058 hgeom_k10_n05_058 hdet_k10_n05_058)) (sheet_k10_n05_059 hf hmeas_k10_n05_059 hasc_k10_n05_059 hgeom_k10_n05_059 hdet_k10_n05_059)) (sheet_k10_n05_060 hf hmeas_k10_n05_060 hasc_k10_n05_060 hgeom_k10_n05_060 hdet_k10_n05_060)) (sheet_k10_n05_061 hf hmeas_k10_n05_061 hasc_k10_n05_061 hgeom_k10_n05_061 hdet_k10_n05_061)) (sheet_k10_n05_062 hf hmeas_k10_n05_062 hasc_k10_n05_062 hgeom_k10_n05_062 hdet_k10_n05_062)) (sheet_k10_n05_063 hf hmeas_k10_n05_063 hasc_k10_n05_063 hgeom_k10_n05_063 hdet_k10_n05_063)) (sheet_k10_n05_064 hf hmeas_k10_n05_064 hasc_k10_n05_064 hgeom_k10_n05_064 hdet_k10_n05_064)) (sheet_k10_n05_065 hf hmeas_k10_n05_065 hasc_k10_n05_065 hgeom_k10_n05_065 hdet_k10_n05_065)) (sheet_k10_n05_066 hf hmeas_k10_n05_066 hasc_k10_n05_066 hgeom_k10_n05_066 hdet_k10_n05_066)) (sheet_k10_n05_067 hf hmeas_k10_n05_067 hasc_k10_n05_067 hgeom_k10_n05_067 hdet_k10_n05_067)) (sheet_k10_n05_068 hf hmeas_k10_n05_068 hasc_k10_n05_068 hgeom_k10_n05_068 hdet_k10_n05_068)) (sheet_k10_n05_069 hf hmeas_k10_n05_069 hasc_k10_n05_069 hgeom_k10_n05_069 hdet_k10_n05_069)) (sheet_k10_n05_070 hf hmeas_k10_n05_070 hasc_k10_n05_070 hgeom_k10_n05_070 hdet_k10_n05_070)) (sheet_k10_n05_071 hf hmeas_k10_n05_071 hasc_k10_n05_071 hgeom_k10_n05_071 hdet_k10_n05_071)) (sheet_k10_n05_072 hf hmeas_k10_n05_072 hasc_k10_n05_072 hgeom_k10_n05_072 hdet_k10_n05_072)) (sheet_k10_n05_073 hf hmeas_k10_n05_073 hasc_k10_n05_073 hgeom_k10_n05_073 hdet_k10_n05_073)) (sheet_k10_n05_074 hf hmeas_k10_n05_074 hasc_k10_n05_074 hgeom_k10_n05_074 hdet_k10_n05_074)) (sheet_k10_n05_075 hf hmeas_k10_n05_075 hasc_k10_n05_075 hgeom_k10_n05_075 hdet_k10_n05_075)) (sheet_k10_n05_076 hf hmeas_k10_n05_076 hasc_k10_n05_076 hgeom_k10_n05_076 hdet_k10_n05_076)) (sheet_k10_n05_077 hf hmeas_k10_n05_077 hasc_k10_n05_077 hgeom_k10_n05_077 hdet_k10_n05_077)) (sheet_k10_n05_078 hf hmeas_k10_n05_078 hasc_k10_n05_078 hgeom_k10_n05_078 hdet_k10_n05_078)) (sheet_k10_n05_079 hf hmeas_k10_n05_079 hasc_k10_n05_079 hgeom_k10_n05_079 hdet_k10_n05_079)) (sheet_k10_n05_080 hf hmeas_k10_n05_080 hasc_k10_n05_080 hgeom_k10_n05_080 hdet_k10_n05_080)
    _ = _ := by rw [←units_k10_n05]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k10_n05

end
end PrimeGap37.ExtM

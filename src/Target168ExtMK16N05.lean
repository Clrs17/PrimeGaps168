import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k16_n05_000 : intRows 5 := ![![1108,1108,1108,2230,4446],![1183,1183,1183,2080,4371],![1108,1183,1183,2080,4446],![1108,1108,1258,2080,4446],![1158,1158,1158,2080,4446]]

def a_k16_n05_000 : digs 5 := ![-8190000000000,-8190000000000,-8190000000000,-8190000000000,-8190000000000]

def plan_k16_n05_000 : MidPlan 5 3 := (.node 0 1 (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k16_n05_000 : ∀ i, ∑ j, z_k16_n05_000 i j = 10000 := by
  decide +kernel

theorem normalized_k16_n05_000 : normalized (scaleRows 10000 z_k16_n05_000) :=
  normalized_of_rows (by decide) rows_k16_n05_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_000 : a_k16_n05_000 = fun i => ExtD.bitHeight 16 98303 3 0 10000 (z_k16_n05_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_000 : wideNumer (10^18) plan_k16_n05_000 10000 z_k16_n05_000 a_k16_n05_000 = some 12600685262037253402759912438516761600000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_000 : Chopped (scaleRows 10000 z_k16_n05_000) (scaleVec 60000000000000 (fun i => ExtD.bitHeight 16 98303 3 0 10000 (z_k16_n05_000 i))) ((12600685262037253402759912438516761600000000000000000000:ℝ) / treeDenom 5 3 (10^18) 60000000000000) := by
  rw [←height_k16_n05_000]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_000

theorem price_k16_n05_000 (hdet : (fullMatrix (scaleRows 10000 z_k16_n05_000)).det = (-421875000000:ℤ) / (10000^5:ℤ)) :
    jac (scaleRows 10000 z_k16_n05_000) * (normVol 4 * ((12600685262037253402759912438516761600000000000000000000:ℝ) / treeDenom 5 3 (10^18) 60000000000000)) ≤
      (572235710:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_000 hdet (by decide +kernel)

theorem sheet_k16_n05_000 (hf : FiniteKK 16 4) {D_k16_n05_000 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_000)
    (hasc : D_k16_n05_000 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_000, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 16) (finish x) 3 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 10000 z_k16_n05_000)).det = (-421875000000:ℤ) / (10000^5:ℤ)) :
    sheet 16 (shell (scaleRows 10000 z_k16_n05_000) ∩ D_k16_n05_000) ≤ (572235710:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_000 10000 z_k16_n05_000 (fun i => ExtD.bitHeight 16 98303 3 0 10000 (z_k16_n05_000 i)) = some 12600685262037253402759912438516761600000000000000000000 := by
    rw [←height_k16_n05_000]
    exact evaluate_k16_n05_000
  have htracks : tracks 16 D_k16_n05_000 (scaleRows 10000 z_k16_n05_000) (scaleVec 60000000000000 (fun i => ExtD.bitHeight 16 98303 3 0 10000 (z_k16_n05_000 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 98303) (q := 3) (r := 0)
      (P := ExtD.parents5_0) (d := 10000) (Z := z_k16_n05_000) (D := D_k16_n05_000)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k16_n05_000 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 10000) (e := 60000000000000)
    (c := 12600685262037253402759912438516761600000000000000000000) (A := fun i => ExtD.bitHeight 16 98303 3 0 10000 (z_k16_n05_000 i)) (Z := z_k16_n05_000) (D := D_k16_n05_000) (t := plan_k16_n05_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_000 htracks
  exact hp.trans (price_k16_n05_000 hdet)

#print axioms rows_k16_n05_000

#print axioms normalized_k16_n05_000

#print axioms height_k16_n05_000

#print axioms evaluate_k16_n05_000

#print axioms chopped_k16_n05_000

#print axioms price_k16_n05_000

#print axioms sheet_k16_n05_000

def z_k16_n05_001 : intRows 5 := ![![39903,39903,39903,53574,126717],![33240,39903,39903,53574,133380],![33240,33240,46566,53574,133380],![37682,37682,37682,53574,133380],![34740,34740,34740,62400,133380]]

def a_k16_n05_001 : digs 5 := ![-245700000000000,-245700000000000,-245700000000000,-245700000000000,-245700000000000]

def plan_k16_n05_001 : MidPlan 5 3 := (.node 2 4 (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k16_n05_001 : ∀ i, ∑ j, z_k16_n05_001 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_001 : normalized (scaleRows 300000 z_k16_n05_001) :=
  normalized_of_rows (by decide) rows_k16_n05_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_001 : a_k16_n05_001 = fun i => ExtD.bitHeight 16 98303 3 0 300000 (z_k16_n05_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_001 : wideNumer (10^18) plan_k16_n05_001 300000 z_k16_n05_001 a_k16_n05_001 = some 10297968881138019752165618139048614400000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_001 : Chopped (scaleRows 300000 z_k16_n05_001) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 98303 3 0 300000 (z_k16_n05_001 i))) ((10297968881138019752165618139048614400000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_001]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_001

theorem price_k16_n05_001 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_001)).det = (-522159710111204400000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_001) * (normVol 4 * ((10297968881138019752165618139048614400000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (26466904632:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_001 hdet (by decide +kernel)

theorem sheet_k16_n05_001 (hf : FiniteKK 16 4) {D_k16_n05_001 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_001)
    (hasc : D_k16_n05_001 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_001, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 16) (finish x) 3 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_001)).det = (-522159710111204400000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_001) ∩ D_k16_n05_001) ≤ (26466904632:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_001 300000 z_k16_n05_001 (fun i => ExtD.bitHeight 16 98303 3 0 300000 (z_k16_n05_001 i)) = some 10297968881138019752165618139048614400000000000000000000000 := by
    rw [←height_k16_n05_001]
    exact evaluate_k16_n05_001
  have htracks : tracks 16 D_k16_n05_001 (scaleRows 300000 z_k16_n05_001) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 98303 3 0 300000 (z_k16_n05_001 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 98303) (q := 3) (r := 0)
      (P := ExtD.parents5_0) (d := 300000) (Z := z_k16_n05_001) (D := D_k16_n05_001)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k16_n05_001 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 10297968881138019752165618139048614400000000000000000000000) (A := fun i => ExtD.bitHeight 16 98303 3 0 300000 (z_k16_n05_001 i)) (Z := z_k16_n05_001) (D := D_k16_n05_001) (t := plan_k16_n05_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_001 htracks
  exact hp.trans (price_k16_n05_001 hdet)

#print axioms rows_k16_n05_001

#print axioms normalized_k16_n05_001

#print axioms height_k16_n05_001

#print axioms evaluate_k16_n05_001

#print axioms chopped_k16_n05_001

#print axioms price_k16_n05_001

#print axioms sheet_k16_n05_001

def z_k16_n05_002 : intRows 5 := ![![13301,13301,13301,17858,42239],![11080,13301,13301,17858,44460],![11080,11080,15522,17858,44460],![11080,11080,12580,20800,44460],![11580,11580,11580,20800,44460]]

def a_k16_n05_002 : digs 5 := ![-81900000000000,-81900000000000,-81900000000000,-81900000000000,-81900000000000]

def plan_k16_n05_002 : MidPlan 5 3 := (.node 2 4 (.node 0 3 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k16_n05_002 : ∀ i, ∑ j, z_k16_n05_002 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_002 : normalized (scaleRows 100000 z_k16_n05_002) :=
  normalized_of_rows (by decide) rows_k16_n05_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_002 : a_k16_n05_002 = fun i => ExtD.bitHeight 16 98303 3 0 100000 (z_k16_n05_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_002 : wideNumer (10^18) plan_k16_n05_002 100000 z_k16_n05_002 a_k16_n05_002 = some 1166472075380277871577720564038368000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_002 : Chopped (scaleRows 100000 z_k16_n05_002) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 98303 3 0 100000 (z_k16_n05_002 i))) ((1166472075380277871577720564038368000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_002]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_002

theorem price_k16_n05_002 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_002)).det = (725620911100000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_002) * (normVol 4 * ((1166472075380277871577720564038368000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (9111316609:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_002 hdet (by decide +kernel)

theorem sheet_k16_n05_002 (hf : FiniteKK 16 4) {D_k16_n05_002 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_002)
    (hasc : D_k16_n05_002 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_002, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 16) (finish x) 3 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_002)).det = (725620911100000000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_002) ∩ D_k16_n05_002) ≤ (9111316609:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_002 100000 z_k16_n05_002 (fun i => ExtD.bitHeight 16 98303 3 0 100000 (z_k16_n05_002 i)) = some 1166472075380277871577720564038368000000000000000000000000 := by
    rw [←height_k16_n05_002]
    exact evaluate_k16_n05_002
  have htracks : tracks 16 D_k16_n05_002 (scaleRows 100000 z_k16_n05_002) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 98303 3 0 100000 (z_k16_n05_002 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 98303) (q := 3) (r := 0)
      (P := ExtD.parents5_0) (d := 100000) (Z := z_k16_n05_002) (D := D_k16_n05_002)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k16_n05_002 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 1166472075380277871577720564038368000000000000000000000000) (A := fun i => ExtD.bitHeight 16 98303 3 0 100000 (z_k16_n05_002 i)) (Z := z_k16_n05_002) (D := D_k16_n05_002) (t := plan_k16_n05_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_002 htracks
  exact hp.trans (price_k16_n05_002 hdet)

#print axioms rows_k16_n05_002

#print axioms normalized_k16_n05_002

#print axioms height_k16_n05_002

#print axioms evaluate_k16_n05_002

#print axioms chopped_k16_n05_002

#print axioms price_k16_n05_002

#print axioms sheet_k16_n05_002

def z_k16_n05_003 : intRows 5 := ![![13301,13301,13301,17858,42239],![11080,13301,13301,17858,44460],![11080,11830,11830,20800,44460],![11080,11080,12580,20800,44460],![11580,11580,11580,20800,44460]]

def a_k16_n05_003 : digs 5 := ![-81900000000000,-81900000000000,-81900000000000,-81900000000000,-81900000000000]

def plan_k16_n05_003 : MidPlan 5 3 := (.node 0 3 (.node 1 4 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k16_n05_003 : ∀ i, ∑ j, z_k16_n05_003 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_003 : normalized (scaleRows 100000 z_k16_n05_003) :=
  normalized_of_rows (by decide) rows_k16_n05_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_003 : a_k16_n05_003 = fun i => ExtD.bitHeight 16 98303 3 0 100000 (z_k16_n05_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_003 : wideNumer (10^18) plan_k16_n05_003 100000 z_k16_n05_003 a_k16_n05_003 = some 1180759663511386145484077851370576640000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_003 : Chopped (scaleRows 100000 z_k16_n05_003) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 98303 3 0 100000 (z_k16_n05_003 i))) ((1180759663511386145484077851370576640000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_003]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_003

theorem price_k16_n05_003 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_003)).det = (-245031825000000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_003) * (normVol 4 * ((1180759663511386145484077851370576640000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (3114447434:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_003 hdet (by decide +kernel)

theorem sheet_k16_n05_003 (hf : FiniteKK 16 4) {D_k16_n05_003 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_003)
    (hasc : D_k16_n05_003 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_003, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 16) (finish x) 3 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_003)).det = (-245031825000000000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_003) ∩ D_k16_n05_003) ≤ (3114447434:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_003 100000 z_k16_n05_003 (fun i => ExtD.bitHeight 16 98303 3 0 100000 (z_k16_n05_003 i)) = some 1180759663511386145484077851370576640000000000000000000000 := by
    rw [←height_k16_n05_003]
    exact evaluate_k16_n05_003
  have htracks : tracks 16 D_k16_n05_003 (scaleRows 100000 z_k16_n05_003) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 98303 3 0 100000 (z_k16_n05_003 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 98303) (q := 3) (r := 0)
      (P := ExtD.parents5_0) (d := 100000) (Z := z_k16_n05_003) (D := D_k16_n05_003)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k16_n05_003 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 1180759663511386145484077851370576640000000000000000000000) (A := fun i => ExtD.bitHeight 16 98303 3 0 100000 (z_k16_n05_003 i)) (Z := z_k16_n05_003) (D := D_k16_n05_003) (t := plan_k16_n05_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_003 htracks
  exact hp.trans (price_k16_n05_003 hdet)

#print axioms rows_k16_n05_003

#print axioms normalized_k16_n05_003

#print axioms height_k16_n05_003

#print axioms evaluate_k16_n05_003

#print axioms chopped_k16_n05_003

#print axioms price_k16_n05_003

#print axioms sheet_k16_n05_003

def z_k16_n05_004 : intRows 5 := ![![13301,13301,13301,17858,42239],![11830,11830,11830,20800,43710],![11080,11830,11830,20800,44460],![11080,11080,12580,20800,44460],![11580,11580,11580,20800,44460]]

def a_k16_n05_004 : digs 5 := ![-81900000000000,-81900000000000,-81900000000000,-81900000000000,-81900000000000]

def plan_k16_n05_004 : MidPlan 5 3 := (.node 0 3 (.node 0 2 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k16_n05_004 : ∀ i, ∑ j, z_k16_n05_004 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_004 : normalized (scaleRows 100000 z_k16_n05_004) :=
  normalized_of_rows (by decide) rows_k16_n05_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_004 : a_k16_n05_004 = fun i => ExtD.bitHeight 16 98303 3 0 100000 (z_k16_n05_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_004 : wideNumer (10^18) plan_k16_n05_004 100000 z_k16_n05_004 a_k16_n05_004 = some 1189745161395901719311646702021070080000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_004 : Chopped (scaleRows 100000 z_k16_n05_004) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 98303 3 0 100000 (z_k16_n05_004 i))) ((1189745161395901719311646702021070080000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_004]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_004

theorem price_k16_n05_004 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_004)).det = (82743750000000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_004) * (normVol 4 * ((1189745161395901719311646702021070080000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (1059707843:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_004 hdet (by decide +kernel)

theorem sheet_k16_n05_004 (hf : FiniteKK 16 4) {D_k16_n05_004 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_004)
    (hasc : D_k16_n05_004 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_004, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 16) (finish x) 3 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_004)).det = (82743750000000000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_004) ∩ D_k16_n05_004) ≤ (1059707843:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_004 100000 z_k16_n05_004 (fun i => ExtD.bitHeight 16 98303 3 0 100000 (z_k16_n05_004 i)) = some 1189745161395901719311646702021070080000000000000000000000 := by
    rw [←height_k16_n05_004]
    exact evaluate_k16_n05_004
  have htracks : tracks 16 D_k16_n05_004 (scaleRows 100000 z_k16_n05_004) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 98303 3 0 100000 (z_k16_n05_004 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 98303) (q := 3) (r := 0)
      (P := ExtD.parents5_0) (d := 100000) (Z := z_k16_n05_004) (D := D_k16_n05_004)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k16_n05_004 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 1189745161395901719311646702021070080000000000000000000000) (A := fun i => ExtD.bitHeight 16 98303 3 0 100000 (z_k16_n05_004 i)) (Z := z_k16_n05_004) (D := D_k16_n05_004) (t := plan_k16_n05_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_004 htracks
  exact hp.trans (price_k16_n05_004 hdet)

#print axioms rows_k16_n05_004

#print axioms normalized_k16_n05_004

#print axioms height_k16_n05_004

#print axioms evaluate_k16_n05_004

#print axioms chopped_k16_n05_004

#print axioms price_k16_n05_004

#print axioms sheet_k16_n05_004

def z_k16_n05_005 : intRows 5 := ![![44460,44460,44460,44460,122160],![33240,44460,44460,44460,133380],![33240,33240,50070,50070,133380],![41655,41655,41655,41655,133380],![37682,37682,37682,53574,133380]]

def a_k16_n05_005 : digs 5 := ![76500000000000,76500000000000,76500000000000,76500000000000,76500000000000]

def plan_k16_n05_005 : MidPlan 5 3 := (.node 0 2 (.node 2 3 (.node 1 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k16_n05_005 : ∀ i, ∑ j, z_k16_n05_005 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_005 : normalized (scaleRows 300000 z_k16_n05_005) :=
  normalized_of_rows (by decide) rows_k16_n05_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_005 : a_k16_n05_005 = fun i => ExtD.bitHeight 16 98303 4 0 300000 (z_k16_n05_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_005 : wideNumer (10^18) plan_k16_n05_005 300000 z_k16_n05_005 a_k16_n05_005 = some 940693377139901027516151956063232000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_005 : Chopped (scaleRows 300000 z_k16_n05_005) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 98303 4 0 300000 (z_k16_n05_005 i))) ((940693377139901027516151956063232000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_005]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_005

theorem price_k16_n05_005 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_005)).det = (-2525280642046800000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_005) * (normVol 4 * ((940693377139901027516151956063232000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (11692461668:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_005 hdet (by decide +kernel)

theorem sheet_k16_n05_005 (hf : FiniteKK 16 4) {D_k16_n05_005 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_005)
    (hasc : D_k16_n05_005 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_005, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 16) (finish x) 4 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_005)).det = (-2525280642046800000000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_005) ∩ D_k16_n05_005) ≤ (11692461668:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_005 300000 z_k16_n05_005 (fun i => ExtD.bitHeight 16 98303 4 0 300000 (z_k16_n05_005 i)) = some 940693377139901027516151956063232000000000000000000000000 := by
    rw [←height_k16_n05_005]
    exact evaluate_k16_n05_005
  have htracks : tracks 16 D_k16_n05_005 (scaleRows 300000 z_k16_n05_005) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 98303 4 0 300000 (z_k16_n05_005 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 98303) (q := 4) (r := 0)
      (P := ExtD.parents5_0) (d := 300000) (Z := z_k16_n05_005) (D := D_k16_n05_005)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k16_n05_005 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 940693377139901027516151956063232000000000000000000000000) (A := fun i => ExtD.bitHeight 16 98303 4 0 300000 (z_k16_n05_005 i)) (Z := z_k16_n05_005) (D := D_k16_n05_005) (t := plan_k16_n05_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_005 htracks
  exact hp.trans (price_k16_n05_005 hdet)

#print axioms rows_k16_n05_005

#print axioms normalized_k16_n05_005

#print axioms height_k16_n05_005

#print axioms evaluate_k16_n05_005

#print axioms chopped_k16_n05_005

#print axioms price_k16_n05_005

#print axioms sheet_k16_n05_005

def z_k16_n05_006 : intRows 5 := ![![22230,22230,22230,22230,61080],![16620,22230,22230,22230,66690],![16620,16620,25035,25035,66690],![16620,16620,23283,26787,66690],![18841,18841,18841,26787,66690]]

def a_k16_n05_006 : digs 5 := ![38250000000000,38250000000000,38250000000000,38250000000000,38250000000000]

def plan_k16_n05_006 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 2 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k16_n05_006 : ∀ i, ∑ j, z_k16_n05_006 i j = 150000 := by
  decide +kernel

theorem normalized_k16_n05_006 : normalized (scaleRows 150000 z_k16_n05_006) :=
  normalized_of_rows (by decide) rows_k16_n05_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_006 : a_k16_n05_006 = fun i => ExtD.bitHeight 16 98303 4 0 150000 (z_k16_n05_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_006 : wideNumer (10^18) plan_k16_n05_006 150000 z_k16_n05_006 a_k16_n05_006 = some 239265610354752151101817402060488000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_006 : Chopped (scaleRows 150000 z_k16_n05_006) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 16 98303 4 0 150000 (z_k16_n05_006 i))) ((239265610354752151101817402060488000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k16_n05_006]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_006

theorem price_k16_n05_006 (hdet : (fullMatrix (scaleRows 150000 z_k16_n05_006)).det = (18369597561480000000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k16_n05_006) * (normVol 4 * ((239265610354752151101817402060488000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (2769096638:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_006 hdet (by decide +kernel)

theorem sheet_k16_n05_006 (hf : FiniteKK 16 4) {D_k16_n05_006 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_006)
    (hasc : D_k16_n05_006 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_006, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 16) (finish x) 4 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 150000 z_k16_n05_006)).det = (18369597561480000000:ℤ) / (150000^5:ℤ)) :
    sheet 16 (shell (scaleRows 150000 z_k16_n05_006) ∩ D_k16_n05_006) ≤ (2769096638:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_006 150000 z_k16_n05_006 (fun i => ExtD.bitHeight 16 98303 4 0 150000 (z_k16_n05_006 i)) = some 239265610354752151101817402060488000000000000000000000000 := by
    rw [←height_k16_n05_006]
    exact evaluate_k16_n05_006
  have htracks : tracks 16 D_k16_n05_006 (scaleRows 150000 z_k16_n05_006) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 16 98303 4 0 150000 (z_k16_n05_006 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 98303) (q := 4) (r := 0)
      (P := ExtD.parents5_0) (d := 150000) (Z := z_k16_n05_006) (D := D_k16_n05_006)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k16_n05_006 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 239265610354752151101817402060488000000000000000000000000) (A := fun i => ExtD.bitHeight 16 98303 4 0 150000 (z_k16_n05_006 i)) (Z := z_k16_n05_006) (D := D_k16_n05_006) (t := plan_k16_n05_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_006 htracks
  exact hp.trans (price_k16_n05_006 hdet)

#print axioms rows_k16_n05_006

#print axioms normalized_k16_n05_006

#print axioms height_k16_n05_006

#print axioms evaluate_k16_n05_006

#print axioms chopped_k16_n05_006

#print axioms price_k16_n05_006

#print axioms sheet_k16_n05_006

def z_k16_n05_007 : intRows 5 := ![![44460,44460,44460,44460,122160],![33240,44460,44460,44460,133380],![33240,39903,39903,53574,133380],![33240,33240,46566,53574,133380],![37682,37682,37682,53574,133380]]

def a_k16_n05_007 : digs 5 := ![76500000000000,76500000000000,76500000000000,76500000000000,76500000000000]

def plan_k16_n05_007 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 3 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 2 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k16_n05_007 : ∀ i, ∑ j, z_k16_n05_007 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_007 : normalized (scaleRows 300000 z_k16_n05_007) :=
  normalized_of_rows (by decide) rows_k16_n05_007

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_007 : a_k16_n05_007 = fun i => ExtD.bitHeight 16 98303 4 0 300000 (z_k16_n05_007 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_007 : wideNumer (10^18) plan_k16_n05_007 300000 z_k16_n05_007 a_k16_n05_007 = some 953484343806959965778559089728896000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_007 : Chopped (scaleRows 300000 z_k16_n05_007) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 98303 4 0 300000 (z_k16_n05_007 i))) ((953484343806959965778559089728896000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_007]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_007

theorem price_k16_n05_007 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_007)).det = (-907970008403304000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_007) * (normVol 4 * ((953484343806959965778559089728896000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (4261213444:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_007 hdet (by decide +kernel)

theorem sheet_k16_n05_007 (hf : FiniteKK 16 4) {D_k16_n05_007 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_007)
    (hasc : D_k16_n05_007 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_007, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 16) (finish x) 4 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_007)).det = (-907970008403304000000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_007) ∩ D_k16_n05_007) ≤ (4261213444:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_007 300000 z_k16_n05_007 (fun i => ExtD.bitHeight 16 98303 4 0 300000 (z_k16_n05_007 i)) = some 953484343806959965778559089728896000000000000000000000000 := by
    rw [←height_k16_n05_007]
    exact evaluate_k16_n05_007
  have htracks : tracks 16 D_k16_n05_007 (scaleRows 300000 z_k16_n05_007) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 98303 4 0 300000 (z_k16_n05_007 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 98303) (q := 4) (r := 0)
      (P := ExtD.parents5_0) (d := 300000) (Z := z_k16_n05_007) (D := D_k16_n05_007)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k16_n05_007 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 953484343806959965778559089728896000000000000000000000000) (A := fun i => ExtD.bitHeight 16 98303 4 0 300000 (z_k16_n05_007 i)) (Z := z_k16_n05_007) (D := D_k16_n05_007) (t := plan_k16_n05_007)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_007 htracks
  exact hp.trans (price_k16_n05_007 hdet)

#print axioms rows_k16_n05_007

#print axioms normalized_k16_n05_007

#print axioms height_k16_n05_007

#print axioms evaluate_k16_n05_007

#print axioms chopped_k16_n05_007

#print axioms price_k16_n05_007

#print axioms sheet_k16_n05_007

def z_k16_n05_008 : intRows 5 := ![![44460,44460,44460,44460,122160],![39903,39903,39903,53574,126717],![33240,39903,39903,53574,133380],![33240,33240,46566,53574,133380],![37682,37682,37682,53574,133380]]

def a_k16_n05_008 : digs 5 := ![76500000000000,76500000000000,76500000000000,76500000000000,76500000000000]

def plan_k16_n05_008 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k16_n05_008 : ∀ i, ∑ j, z_k16_n05_008 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_008 : normalized (scaleRows 300000 z_k16_n05_008) :=
  normalized_of_rows (by decide) rows_k16_n05_008

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_008 : a_k16_n05_008 = fun i => ExtD.bitHeight 16 98303 4 0 300000 (z_k16_n05_008 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_008 : wideNumer (10^18) plan_k16_n05_008 300000 z_k16_n05_008 a_k16_n05_008 = some 935148830134296082990061167527744000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_008 : Chopped (scaleRows 300000 z_k16_n05_008) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 98303 4 0 300000 (z_k16_n05_008 i))) ((935148830134296082990061167527744000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_008]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_008

theorem price_k16_n05_008 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_008)).det = (539198232263031600000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_008) * (normVol 4 * ((935148830134296082990061167527744000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (2481860765:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_008 hdet (by decide +kernel)

theorem sheet_k16_n05_008 (hf : FiniteKK 16 4) {D_k16_n05_008 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_008)
    (hasc : D_k16_n05_008 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_008, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 16) (finish x) 4 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_008)).det = (539198232263031600000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_008) ∩ D_k16_n05_008) ≤ (2481860765:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_008 300000 z_k16_n05_008 (fun i => ExtD.bitHeight 16 98303 4 0 300000 (z_k16_n05_008 i)) = some 935148830134296082990061167527744000000000000000000000000 := by
    rw [←height_k16_n05_008]
    exact evaluate_k16_n05_008
  have htracks : tracks 16 D_k16_n05_008 (scaleRows 300000 z_k16_n05_008) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 98303 4 0 300000 (z_k16_n05_008 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 98303) (q := 4) (r := 0)
      (P := ExtD.parents5_0) (d := 300000) (Z := z_k16_n05_008) (D := D_k16_n05_008)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k16_n05_008 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 935148830134296082990061167527744000000000000000000000000) (A := fun i => ExtD.bitHeight 16 98303 4 0 300000 (z_k16_n05_008 i)) (Z := z_k16_n05_008) (D := D_k16_n05_008) (t := plan_k16_n05_008)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_008 htracks
  exact hp.trans (price_k16_n05_008 hdet)

#print axioms rows_k16_n05_008

#print axioms normalized_k16_n05_008

#print axioms height_k16_n05_008

#print axioms evaluate_k16_n05_008

#print axioms chopped_k16_n05_008

#print axioms price_k16_n05_008

#print axioms sheet_k16_n05_008

def z_k16_n05_009 : intRows 5 := ![![6648,6648,13338,13338,20028],![6669,6669,13338,13338,19986],![6648,6690,13338,13338,19986],![6648,6648,13296,13380,20028],![6676,6676,13324,13324,20000]]

def a_k16_n05_009 : digs 5 := ![-27900000000000,-27900000000000,-27900000000000,-27900000000000,-27900000000000]

def plan_k16_n05_009 : MidPlan 5 3 := (.node 2 3 (.node 3 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 3 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k16_n05_009 : ∀ i, ∑ j, z_k16_n05_009 i j = 60000 := by
  decide +kernel

theorem normalized_k16_n05_009 : normalized (scaleRows 60000 z_k16_n05_009) :=
  normalized_of_rows (by decide) rows_k16_n05_009

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_009 : a_k16_n05_009 = fun i => ExtD.bitHeight 16 466943 2 0 60000 (z_k16_n05_009 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_009 : wideNumer (10^18) plan_k16_n05_009 60000 z_k16_n05_009 a_k16_n05_009 = some 48189758563892260439337641520879360000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_009 : Chopped (scaleRows 60000 z_k16_n05_009) (scaleVec 360000000000000 (fun i => ExtD.bitHeight 16 466943 2 0 60000 (z_k16_n05_009 i))) ((48189758563892260439337641520879360000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 360000000000000) := by
  rw [←height_k16_n05_009]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_009

theorem price_k16_n05_009 (hdet : (fullMatrix (scaleRows 60000 z_k16_n05_009)).det = (62233920000:ℤ) / (60000^5:ℤ)) :
    jac (scaleRows 60000 z_k16_n05_009) * (normVol 4 * ((48189758563892260439337641520879360000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 360000000000000)) ≤
      (1154:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_009 hdet (by decide +kernel)

theorem sheet_k16_n05_009 (hf : FiniteKK 16 4) {D_k16_n05_009 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_009)
    (hasc : D_k16_n05_009 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_009, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_1 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 60000 z_k16_n05_009)).det = (62233920000:ℤ) / (60000^5:ℤ)) :
    sheet 16 (shell (scaleRows 60000 z_k16_n05_009) ∩ D_k16_n05_009) ≤ (1154:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_009 60000 z_k16_n05_009 (fun i => ExtD.bitHeight 16 466943 2 0 60000 (z_k16_n05_009 i)) = some 48189758563892260439337641520879360000000000000000000000 := by
    rw [←height_k16_n05_009]
    exact evaluate_k16_n05_009
  have htracks : tracks 16 D_k16_n05_009 (scaleRows 60000 z_k16_n05_009) (scaleVec 360000000000000 (fun i => ExtD.bitHeight 16 466943 2 0 60000 (z_k16_n05_009 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 466943) (q := 2) (r := 0)
      (P := ExtD.parents5_1) (d := 60000) (Z := z_k16_n05_009) (D := D_k16_n05_009)
      (by decide) (by decide) (by decide) ExtD.parents5_1_link
      (by decide) normalized_k16_n05_009 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 60000) (e := 360000000000000)
    (c := 48189758563892260439337641520879360000000000000000000000) (A := fun i => ExtD.bitHeight 16 466943 2 0 60000 (z_k16_n05_009 i)) (Z := z_k16_n05_009) (D := D_k16_n05_009) (t := plan_k16_n05_009)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_009 htracks
  exact hp.trans (price_k16_n05_009 hdet)

#print axioms rows_k16_n05_009

#print axioms normalized_k16_n05_009

#print axioms height_k16_n05_009

#print axioms evaluate_k16_n05_009

#print axioms chopped_k16_n05_009

#print axioms price_k16_n05_009

#print axioms sheet_k16_n05_009

def z_k16_n05_010 : intRows 5 := ![![2216,2216,2216,6676,6676],![2964,2964,2964,5554,5554],![2216,3338,3338,5554,5554],![2777,2777,3338,5554,5554],![2964,2964,2964,5180,5928]]

def a_k16_n05_010 : digs 5 := ![-18600000000000,-18600000000000,-18600000000000,-18600000000000,-18600000000000]

def plan_k16_n05_010 : MidPlan 5 3 := (.node 0 2 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k16_n05_010 : ∀ i, ∑ j, z_k16_n05_010 i j = 20000 := by
  decide +kernel

theorem normalized_k16_n05_010 : normalized (scaleRows 20000 z_k16_n05_010) :=
  normalized_of_rows (by decide) rows_k16_n05_010

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_010 : a_k16_n05_010 = fun i => ExtD.bitHeight 16 1513471 3 0 20000 (z_k16_n05_010 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_010 : wideNumer (10^18) plan_k16_n05_010 20000 z_k16_n05_010 a_k16_n05_010 = some 40983916569992009244818196330746880000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_010 : Chopped (scaleRows 20000 z_k16_n05_010) (scaleVec 120000000000000 (fun i => ExtD.bitHeight 16 1513471 3 0 20000 (z_k16_n05_010 i))) ((40983916569992009244818196330746880000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 120000000000000) := by
  rw [←height_k16_n05_010]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_010

theorem price_k16_n05_010 (hdet : (fullMatrix (scaleRows 20000 z_k16_n05_010)).det = (-3521753167680000:ℤ) / (20000^5:ℤ)) :
    jac (scaleRows 20000 z_k16_n05_010) * (normVol 4 * ((40983916569992009244818196330746880000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 120000000000000)) ≤
      (121383429839:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_010 hdet (by decide +kernel)

theorem sheet_k16_n05_010 (hf : FiniteKK 16 4) {D_k16_n05_010 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_010)
    (hasc : D_k16_n05_010 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_010, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 16) (finish x) 3 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 20000 z_k16_n05_010)).det = (-3521753167680000:ℤ) / (20000^5:ℤ)) :
    sheet 16 (shell (scaleRows 20000 z_k16_n05_010) ∩ D_k16_n05_010) ≤ (121383429839:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_010 20000 z_k16_n05_010 (fun i => ExtD.bitHeight 16 1513471 3 0 20000 (z_k16_n05_010 i)) = some 40983916569992009244818196330746880000000000000000000000 := by
    rw [←height_k16_n05_010]
    exact evaluate_k16_n05_010
  have htracks : tracks 16 D_k16_n05_010 (scaleRows 20000 z_k16_n05_010) (scaleVec 120000000000000 (fun i => ExtD.bitHeight 16 1513471 3 0 20000 (z_k16_n05_010 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 1513471) (q := 3) (r := 0)
      (P := ExtD.parents5_2) (d := 20000) (Z := z_k16_n05_010) (D := D_k16_n05_010)
      (by decide) (by decide) (by decide) ExtD.parents5_2_link
      (by decide) normalized_k16_n05_010 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 20000) (e := 120000000000000)
    (c := 40983916569992009244818196330746880000000000000000000000) (A := fun i => ExtD.bitHeight 16 1513471 3 0 20000 (z_k16_n05_010 i)) (Z := z_k16_n05_010) (D := D_k16_n05_010) (t := plan_k16_n05_010)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_010 htracks
  exact hp.trans (price_k16_n05_010 hdet)

#print axioms rows_k16_n05_010

#print axioms normalized_k16_n05_010

#print axioms height_k16_n05_010

#print axioms evaluate_k16_n05_010

#print axioms chopped_k16_n05_010

#print axioms price_k16_n05_010

#print axioms sheet_k16_n05_010

def z_k16_n05_011 : intRows 5 := ![![8929,8929,10714,10714,10714],![9400,9400,10400,10400,10400],![8929,9871,10400,10400,10400],![8929,8929,10400,10871,10871],![8929,8929,10400,10400,11342]]

def a_k16_n05_011 : digs 5 := ![1023750000000000,1023750000000000,1023750000000000,1023750000000000,1023750000000000]

def plan_k16_n05_011 : MidPlan 5 3 := (.node 2 4 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k16_n05_011 : ∀ i, ∑ j, z_k16_n05_011 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n05_011 : normalized (scaleRows 50000 z_k16_n05_011) :=
  normalized_of_rows (by decide) rows_k16_n05_011

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_011 : a_k16_n05_011 = fun i => ExtD.bitHeight 16 18290559 0 0 50000 (z_k16_n05_011 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_011 : wideNumer (10^18) plan_k16_n05_011 50000 z_k16_n05_011 a_k16_n05_011 = some 630514172499360379180916884191000000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_011 : Chopped (scaleRows 50000 z_k16_n05_011) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 50000 (z_k16_n05_011 i))) ((630514172499360379180916884191000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k16_n05_011]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_011

theorem price_k16_n05_011 (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_011)).det = (3280895285400000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k16_n05_011) * (normVol 4 * ((630514172499360379180916884191000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (2850323766:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_011 hdet (by decide +kernel)

theorem sheet_k16_n05_011 (hf : FiniteKK 16 4) {D_k16_n05_011 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_011)
    (hasc : D_k16_n05_011 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_011, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_011)).det = (3280895285400000:ℤ) / (50000^5:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n05_011) ∩ D_k16_n05_011) ≤ (2850323766:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_011 50000 z_k16_n05_011 (fun i => ExtD.bitHeight 16 18290559 0 0 50000 (z_k16_n05_011 i)) = some 630514172499360379180916884191000000000000000000000000000 := by
    rw [←height_k16_n05_011]
    exact evaluate_k16_n05_011
  have htracks : tracks 16 D_k16_n05_011 (scaleRows 50000 z_k16_n05_011) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 50000 (z_k16_n05_011 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k16_n05_011) (D := D_k16_n05_011)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_011 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 630514172499360379180916884191000000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 50000 (z_k16_n05_011 i)) (Z := z_k16_n05_011) (D := D_k16_n05_011) (t := plan_k16_n05_011)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_011 htracks
  exact hp.trans (price_k16_n05_011 hdet)

#print axioms rows_k16_n05_011

#print axioms normalized_k16_n05_011

#print axioms height_k16_n05_011

#print axioms evaluate_k16_n05_011

#print axioms chopped_k16_n05_011

#print axioms price_k16_n05_011

#print axioms sheet_k16_n05_011

def z_k16_n05_012 : intRows 5 := ![![27770,27770,27770,33345,33345],![28200,28200,31200,31200,31200],![26787,29613,31200,31200,31200],![26787,26787,31200,32613,32613],![26787,26787,31200,31200,34026]]

def a_k16_n05_012 : digs 5 := ![3071250000000000,3071250000000000,3071250000000000,3071250000000000,3071250000000000]

def plan_k16_n05_012 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k16_n05_012 : ∀ i, ∑ j, z_k16_n05_012 i j = 150000 := by
  decide +kernel

theorem normalized_k16_n05_012 : normalized (scaleRows 150000 z_k16_n05_012) :=
  normalized_of_rows (by decide) rows_k16_n05_012

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_012 : a_k16_n05_012 = fun i => ExtD.bitHeight 16 18290559 0 0 150000 (z_k16_n05_012 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_012 : wideNumer (10^18) plan_k16_n05_012 150000 z_k16_n05_012 a_k16_n05_012 = some 5821642574348903685147346790317200000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_012 : Chopped (scaleRows 150000 z_k16_n05_012) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 150000 (z_k16_n05_012 i))) ((5821642574348903685147346790317200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k16_n05_012]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_012

theorem price_k16_n05_012 (hdet : (fullMatrix (scaleRows 150000 z_k16_n05_012)).det = (-2902965404913000000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k16_n05_012) * (normVol 4 * ((5821642574348903685147346790317200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (10647449446:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_012 hdet (by decide +kernel)

theorem sheet_k16_n05_012 (hf : FiniteKK 16 4) {D_k16_n05_012 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_012)
    (hasc : D_k16_n05_012 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_012, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 150000 z_k16_n05_012)).det = (-2902965404913000000:ℤ) / (150000^5:ℤ)) :
    sheet 16 (shell (scaleRows 150000 z_k16_n05_012) ∩ D_k16_n05_012) ≤ (10647449446:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_012 150000 z_k16_n05_012 (fun i => ExtD.bitHeight 16 18290559 0 0 150000 (z_k16_n05_012 i)) = some 5821642574348903685147346790317200000000000000000000000000 := by
    rw [←height_k16_n05_012]
    exact evaluate_k16_n05_012
  have htracks : tracks 16 D_k16_n05_012 (scaleRows 150000 z_k16_n05_012) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 150000 (z_k16_n05_012 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 150000) (Z := z_k16_n05_012) (D := D_k16_n05_012)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_012 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 5821642574348903685147346790317200000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 150000 (z_k16_n05_012 i)) (Z := z_k16_n05_012) (D := D_k16_n05_012) (t := plan_k16_n05_012)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_012 htracks
  exact hp.trans (price_k16_n05_012 hdet)

#print axioms rows_k16_n05_012

#print axioms normalized_k16_n05_012

#print axioms height_k16_n05_012

#print axioms evaluate_k16_n05_012

#print axioms chopped_k16_n05_012

#print axioms price_k16_n05_012

#print axioms sheet_k16_n05_012

def z_k16_n05_013 : intRows 5 := ![![55540,55540,55540,66690,66690],![53574,56523,56523,66690,66690],![53574,59226,62400,62400,62400],![53574,53574,62400,65226,65226],![53574,53574,62400,62400,68052]]

def a_k16_n05_013 : digs 5 := ![6142500000000000,6142500000000000,6142500000000000,6142500000000000,6142500000000000]

def plan_k16_n05_013 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k16_n05_013 : ∀ i, ∑ j, z_k16_n05_013 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_013 : normalized (scaleRows 300000 z_k16_n05_013) :=
  normalized_of_rows (by decide) rows_k16_n05_013

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_013 : a_k16_n05_013 = fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_013 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_013 : wideNumer (10^18) plan_k16_n05_013 300000 z_k16_n05_013 a_k16_n05_013 = some 25151347048158419635484758983052800000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_013 : Chopped (scaleRows 300000 z_k16_n05_013) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_013 i))) ((25151347048158419635484758983052800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_013]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_013

theorem price_k16_n05_013 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_013)).det = (55364931843739200000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_013) * (normVol 4 * ((25151347048158419635484758983052800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (6854002180:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_013 hdet (by decide +kernel)

theorem sheet_k16_n05_013 (hf : FiniteKK 16 4) {D_k16_n05_013 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_013)
    (hasc : D_k16_n05_013 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_013, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_013)).det = (55364931843739200000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_013) ∩ D_k16_n05_013) ≤ (6854002180:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_013 300000 z_k16_n05_013 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_013 i)) = some 25151347048158419635484758983052800000000000000000000000000 := by
    rw [←height_k16_n05_013]
    exact evaluate_k16_n05_013
  have htracks : tracks 16 D_k16_n05_013 (scaleRows 300000 z_k16_n05_013) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_013 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k16_n05_013) (D := D_k16_n05_013)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_013 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 25151347048158419635484758983052800000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_013 i)) (Z := z_k16_n05_013) (D := D_k16_n05_013) (t := plan_k16_n05_013)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_013 htracks
  exact hp.trans (price_k16_n05_013 hdet)

#print axioms rows_k16_n05_013

#print axioms normalized_k16_n05_013

#print axioms height_k16_n05_013

#print axioms evaluate_k16_n05_013

#print axioms chopped_k16_n05_013

#print axioms price_k16_n05_013

#print axioms sheet_k16_n05_013

def z_k16_n05_014 : intRows 5 := ![![55540,55540,55540,66690,66690],![53574,56523,56523,66690,66690],![53574,53574,59472,66690,66690],![53574,53574,62400,65226,65226],![53574,53574,62400,62400,68052]]

def a_k16_n05_014 : digs 5 := ![6142500000000000,6142500000000000,6142500000000000,6142500000000000,6142500000000000]

def plan_k16_n05_014 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k16_n05_014 : ∀ i, ∑ j, z_k16_n05_014 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_014 : normalized (scaleRows 300000 z_k16_n05_014) :=
  normalized_of_rows (by decide) rows_k16_n05_014

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_014 : a_k16_n05_014 = fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_014 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_014 : wideNumer (10^18) plan_k16_n05_014 300000 z_k16_n05_014 a_k16_n05_014 = some 27176971887936469835599762548021600000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_014 : Chopped (scaleRows 300000 z_k16_n05_014) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_014 i))) ((27176971887936469835599762548021600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_014]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_014

theorem price_k16_n05_014 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_014)).det = (-14392053695865600000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_014) * (normVol 4 * ((27176971887936469835599762548021600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (1925183162:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_014 hdet (by decide +kernel)

theorem sheet_k16_n05_014 (hf : FiniteKK 16 4) {D_k16_n05_014 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_014)
    (hasc : D_k16_n05_014 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_014, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_014)).det = (-14392053695865600000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_014) ∩ D_k16_n05_014) ≤ (1925183162:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_014 300000 z_k16_n05_014 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_014 i)) = some 27176971887936469835599762548021600000000000000000000000000 := by
    rw [←height_k16_n05_014]
    exact evaluate_k16_n05_014
  have htracks : tracks 16 D_k16_n05_014 (scaleRows 300000 z_k16_n05_014) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_014 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k16_n05_014) (D := D_k16_n05_014)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_014 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 27176971887936469835599762548021600000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_014 i)) (Z := z_k16_n05_014) (D := D_k16_n05_014) (t := plan_k16_n05_014)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_014 htracks
  exact hp.trans (price_k16_n05_014 hdet)

#print axioms rows_k16_n05_014

#print axioms normalized_k16_n05_014

#print axioms height_k16_n05_014

#print axioms evaluate_k16_n05_014

#print axioms chopped_k16_n05_014

#print axioms price_k16_n05_014

#print axioms sheet_k16_n05_014

def z_k16_n05_015 : intRows 5 := ![![55540,55540,55540,66690,66690],![53574,56523,56523,66690,66690],![53574,53574,59472,66690,66690],![53574,53574,62400,62400,68052],![53574,53574,59472,62400,70980]]

def a_k16_n05_015 : digs 5 := ![6142500000000000,6142500000000000,6142500000000000,6142500000000000,6142500000000000]

def plan_k16_n05_015 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k16_n05_015 : ∀ i, ∑ j, z_k16_n05_015 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_015 : normalized (scaleRows 300000 z_k16_n05_015) :=
  normalized_of_rows (by decide) rows_k16_n05_015

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_015 : a_k16_n05_015 = fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_015 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_015 : wideNumer (10^18) plan_k16_n05_015 300000 z_k16_n05_015 a_k16_n05_015 = some 27964136618086168873743678327801600000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_015 : Chopped (scaleRows 300000 z_k16_n05_015) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_015 i))) ((27964136618086168873743678327801600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_015]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_015

theorem price_k16_n05_015 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_015)).det = (-21847809750624000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_015) * (normVol 4 * ((27964136618086168873743678327801600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (3007166948:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_015 hdet (by decide +kernel)

theorem sheet_k16_n05_015 (hf : FiniteKK 16 4) {D_k16_n05_015 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_015)
    (hasc : D_k16_n05_015 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_015, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_015)).det = (-21847809750624000000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_015) ∩ D_k16_n05_015) ≤ (3007166948:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_015 300000 z_k16_n05_015 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_015 i)) = some 27964136618086168873743678327801600000000000000000000000000 := by
    rw [←height_k16_n05_015]
    exact evaluate_k16_n05_015
  have htracks : tracks 16 D_k16_n05_015 (scaleRows 300000 z_k16_n05_015) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_015 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k16_n05_015) (D := D_k16_n05_015)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_015 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 27964136618086168873743678327801600000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_015 i)) (Z := z_k16_n05_015) (D := D_k16_n05_015) (t := plan_k16_n05_015)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_015 htracks
  exact hp.trans (price_k16_n05_015 hdet)

#print axioms rows_k16_n05_015

#print axioms normalized_k16_n05_015

#print axioms height_k16_n05_015

#print axioms evaluate_k16_n05_015

#print axioms chopped_k16_n05_015

#print axioms price_k16_n05_015

#print axioms sheet_k16_n05_015

def z_k16_n05_016 : intRows 5 := ![![55540,55540,55540,66690,66690],![53574,56523,56523,66690,66690],![53574,59226,62400,62400,62400],![53574,60813,60813,62400,62400],![53574,56523,56523,62400,70980]]

def a_k16_n05_016 : digs 5 := ![6142500000000000,6142500000000000,6142500000000000,6142500000000000,6142500000000000]

def plan_k16_n05_016 : MidPlan 5 3 := (.node 2 4 (.node 3 4 (.node 0 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k16_n05_016 : ∀ i, ∑ j, z_k16_n05_016 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_016 : normalized (scaleRows 300000 z_k16_n05_016) :=
  normalized_of_rows (by decide) rows_k16_n05_016

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_016 : a_k16_n05_016 = fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_016 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_016 : wideNumer (10^18) plan_k16_n05_016 300000 z_k16_n05_016 a_k16_n05_016 = some 24645198834740753157117618946065600000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_016 : Chopped (scaleRows 300000 z_k16_n05_016) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_016 i))) ((24645198834740753157117618946065600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_016]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_016

theorem price_k16_n05_016 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_016)).det = (-34452938983320000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_016) * (normVol 4 * ((24645198834740753157117618946065600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (4179331499:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_016 hdet (by decide +kernel)

theorem sheet_k16_n05_016 (hf : FiniteKK 16 4) {D_k16_n05_016 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_016)
    (hasc : D_k16_n05_016 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_016, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_016)).det = (-34452938983320000000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_016) ∩ D_k16_n05_016) ≤ (4179331499:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_016 300000 z_k16_n05_016 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_016 i)) = some 24645198834740753157117618946065600000000000000000000000000 := by
    rw [←height_k16_n05_016]
    exact evaluate_k16_n05_016
  have htracks : tracks 16 D_k16_n05_016 (scaleRows 300000 z_k16_n05_016) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_016 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k16_n05_016) (D := D_k16_n05_016)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_016 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 24645198834740753157117618946065600000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_016 i)) (Z := z_k16_n05_016) (D := D_k16_n05_016) (t := plan_k16_n05_016)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_016 htracks
  exact hp.trans (price_k16_n05_016 hdet)

#print axioms rows_k16_n05_016

#print axioms normalized_k16_n05_016

#print axioms height_k16_n05_016

#print axioms evaluate_k16_n05_016

#print axioms chopped_k16_n05_016

#print axioms price_k16_n05_016

#print axioms sheet_k16_n05_016

def z_k16_n05_017 : intRows 5 := ![![55540,55540,55540,66690,66690],![53574,56523,56523,66690,66690],![53574,59226,62400,62400,62400],![53574,53574,62400,62400,68052],![53574,53574,59472,62400,70980]]

def a_k16_n05_017 : digs 5 := ![6142500000000000,6142500000000000,6142500000000000,6142500000000000,6142500000000000]

def plan_k16_n05_017 : MidPlan 5 3 := (.node 2 4 (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k16_n05_017 : ∀ i, ∑ j, z_k16_n05_017 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_017 : normalized (scaleRows 300000 z_k16_n05_017) :=
  normalized_of_rows (by decide) rows_k16_n05_017

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_017 : a_k16_n05_017 = fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_017 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_017 : wideNumer (10^18) plan_k16_n05_017 300000 z_k16_n05_017 a_k16_n05_017 = some 25893777718137170586614212558051200000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_017 : Chopped (scaleRows 300000 z_k16_n05_017) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_017 i))) ((25893777718137170586614212558051200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_017]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_017

theorem price_k16_n05_017 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_017)).det = (41873116551552000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_017) * (normVol 4 * ((25893777718137170586614212558051200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (5336775333:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_017 hdet (by decide +kernel)

theorem sheet_k16_n05_017 (hf : FiniteKK 16 4) {D_k16_n05_017 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_017)
    (hasc : D_k16_n05_017 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_017, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_017)).det = (41873116551552000000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_017) ∩ D_k16_n05_017) ≤ (5336775333:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_017 300000 z_k16_n05_017 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_017 i)) = some 25893777718137170586614212558051200000000000000000000000000 := by
    rw [←height_k16_n05_017]
    exact evaluate_k16_n05_017
  have htracks : tracks 16 D_k16_n05_017 (scaleRows 300000 z_k16_n05_017) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_017 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k16_n05_017) (D := D_k16_n05_017)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_017 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 25893777718137170586614212558051200000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_017 i)) (Z := z_k16_n05_017) (D := D_k16_n05_017) (t := plan_k16_n05_017)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_017 htracks
  exact hp.trans (price_k16_n05_017 hdet)

#print axioms rows_k16_n05_017

#print axioms normalized_k16_n05_017

#print axioms height_k16_n05_017

#print axioms evaluate_k16_n05_017

#print axioms chopped_k16_n05_017

#print axioms price_k16_n05_017

#print axioms sheet_k16_n05_017

def z_k16_n05_018 : intRows 5 := ![![55540,55540,55540,66690,66690],![53574,56523,56523,66690,66690],![53574,59226,62400,62400,62400],![53574,56523,56523,62400,70980],![53574,53574,59472,62400,70980]]

def a_k16_n05_018 : digs 5 := ![6142500000000000,6142500000000000,6142500000000000,6142500000000000,6142500000000000]

def plan_k16_n05_018 : MidPlan 5 3 := (.node 2 3 (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 2 4 (.node 0 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k16_n05_018 : ∀ i, ∑ j, z_k16_n05_018 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_018 : normalized (scaleRows 300000 z_k16_n05_018) :=
  normalized_of_rows (by decide) rows_k16_n05_018

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_018 : a_k16_n05_018 = fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_018 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_018 : wideNumer (10^18) plan_k16_n05_018 300000 z_k16_n05_018 a_k16_n05_018 = some 26643657517609541036188915840449600000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_018 : Chopped (scaleRows 300000 z_k16_n05_018) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_018 i))) ((26643657517609541036188915840449600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_018]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_018

theorem price_k16_n05_018 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_018)).det = (-64021245785640000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_018) * (normVol 4 * ((26643657517609541036188915840449600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (8395879215:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_018 hdet (by decide +kernel)

theorem sheet_k16_n05_018 (hf : FiniteKK 16 4) {D_k16_n05_018 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_018)
    (hasc : D_k16_n05_018 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_018, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_018)).det = (-64021245785640000000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_018) ∩ D_k16_n05_018) ≤ (8395879215:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_018 300000 z_k16_n05_018 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_018 i)) = some 26643657517609541036188915840449600000000000000000000000000 := by
    rw [←height_k16_n05_018]
    exact evaluate_k16_n05_018
  have htracks : tracks 16 D_k16_n05_018 (scaleRows 300000 z_k16_n05_018) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_018 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k16_n05_018) (D := D_k16_n05_018)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_018 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 26643657517609541036188915840449600000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_018 i)) (Z := z_k16_n05_018) (D := D_k16_n05_018) (t := plan_k16_n05_018)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_018 htracks
  exact hp.trans (price_k16_n05_018 hdet)

#print axioms rows_k16_n05_018

#print axioms normalized_k16_n05_018

#print axioms height_k16_n05_018

#print axioms evaluate_k16_n05_018

#print axioms chopped_k16_n05_018

#print axioms price_k16_n05_018

#print axioms sheet_k16_n05_018

def z_k16_n05_019 : intRows 5 := ![![55540,55540,55540,66690,66690],![56400,56400,62400,62400,62400],![58400,58400,58400,62400,62400],![55540,55540,55540,62400,70980],![53574,56523,56523,62400,70980]]

def a_k16_n05_019 : digs 5 := ![6142500000000000,6142500000000000,6142500000000000,6142500000000000,6142500000000000]

def plan_k16_n05_019 : MidPlan 5 3 := (.node 1 3 (.node 2 4 (.node 0 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k16_n05_019 : ∀ i, ∑ j, z_k16_n05_019 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_019 : normalized (scaleRows 300000 z_k16_n05_019) :=
  normalized_of_rows (by decide) rows_k16_n05_019

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_019 : a_k16_n05_019 = fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_019 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_019 : wideNumer (10^18) plan_k16_n05_019 300000 z_k16_n05_019 a_k16_n05_019 = some 24635978257808933723240445323174400000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_019 : Chopped (scaleRows 300000 z_k16_n05_019) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_019 i))) ((24635978257808933723240445323174400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_019]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_019

theorem price_k16_n05_019 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_019)).det = (65128429080000000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_019) * (normVol 4 * ((24635978257808933723240445323174400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (7897481803:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_019 hdet (by decide +kernel)

theorem sheet_k16_n05_019 (hf : FiniteKK 16 4) {D_k16_n05_019 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_019)
    (hasc : D_k16_n05_019 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_019, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_019)).det = (65128429080000000000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_019) ∩ D_k16_n05_019) ≤ (7897481803:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_019 300000 z_k16_n05_019 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_019 i)) = some 24635978257808933723240445323174400000000000000000000000000 := by
    rw [←height_k16_n05_019]
    exact evaluate_k16_n05_019
  have htracks : tracks 16 D_k16_n05_019 (scaleRows 300000 z_k16_n05_019) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_019 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k16_n05_019) (D := D_k16_n05_019)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_019 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 24635978257808933723240445323174400000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_019 i)) (Z := z_k16_n05_019) (D := D_k16_n05_019) (t := plan_k16_n05_019)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_019 htracks
  exact hp.trans (price_k16_n05_019 hdet)

#print axioms rows_k16_n05_019

#print axioms normalized_k16_n05_019

#print axioms height_k16_n05_019

#print axioms evaluate_k16_n05_019

#print axioms chopped_k16_n05_019

#print axioms price_k16_n05_019

#print axioms sheet_k16_n05_019

def z_k16_n05_020 : intRows 5 := ![![55540,55540,55540,66690,66690],![56400,56400,62400,62400,62400],![58400,58400,58400,62400,62400],![53574,60813,60813,62400,62400],![53574,56523,56523,62400,70980]]

def a_k16_n05_020 : digs 5 := ![6142500000000000,6142500000000000,6142500000000000,6142500000000000,6142500000000000]

def plan_k16_n05_020 : MidPlan 5 3 := (.node 1 4 (.node 3 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k16_n05_020 : ∀ i, ∑ j, z_k16_n05_020 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_020 : normalized (scaleRows 300000 z_k16_n05_020) :=
  normalized_of_rows (by decide) rows_k16_n05_020

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_020 : a_k16_n05_020 = fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_020 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_020 : wideNumer (10^18) plan_k16_n05_020 300000 z_k16_n05_020 a_k16_n05_020 = some 22786870373686013537152165059468000000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_020 : Chopped (scaleRows 300000 z_k16_n05_020) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_020 i))) ((22786870373686013537152165059468000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_020]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_020

theorem price_k16_n05_020 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_020)).det = (-159872735880000000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_020) * (normVol 4 * ((22786870373686013537152165059468000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (17931115485:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_020 hdet (by decide +kernel)

theorem sheet_k16_n05_020 (hf : FiniteKK 16 4) {D_k16_n05_020 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_020)
    (hasc : D_k16_n05_020 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_020, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_020)).det = (-159872735880000000000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_020) ∩ D_k16_n05_020) ≤ (17931115485:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_020 300000 z_k16_n05_020 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_020 i)) = some 22786870373686013537152165059468000000000000000000000000000 := by
    rw [←height_k16_n05_020]
    exact evaluate_k16_n05_020
  have htracks : tracks 16 D_k16_n05_020 (scaleRows 300000 z_k16_n05_020) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_020 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k16_n05_020) (D := D_k16_n05_020)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_020 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 22786870373686013537152165059468000000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_020 i)) (Z := z_k16_n05_020) (D := D_k16_n05_020) (t := plan_k16_n05_020)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_020 htracks
  exact hp.trans (price_k16_n05_020 hdet)

#print axioms rows_k16_n05_020

#print axioms normalized_k16_n05_020

#print axioms height_k16_n05_020

#print axioms evaluate_k16_n05_020

#print axioms chopped_k16_n05_020

#print axioms price_k16_n05_020

#print axioms sheet_k16_n05_020

def z_k16_n05_021 : intRows 5 := ![![55540,55540,55540,66690,66690],![56400,56400,62400,62400,62400],![55540,55540,55540,62400,70980],![53574,56523,56523,62400,70980],![53574,53574,59472,62400,70980]]

def a_k16_n05_021 : digs 5 := ![6142500000000000,6142500000000000,6142500000000000,6142500000000000,6142500000000000]

def plan_k16_n05_021 : MidPlan 5 3 := (.node 1 2 (.node 0 4 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 0 4 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k16_n05_021 : ∀ i, ∑ j, z_k16_n05_021 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_021 : normalized (scaleRows 300000 z_k16_n05_021) :=
  normalized_of_rows (by decide) rows_k16_n05_021

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_021 : a_k16_n05_021 = fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_021 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_021 : wideNumer (10^18) plan_k16_n05_021 300000 z_k16_n05_021 a_k16_n05_021 = some 26650937861982397221882397849202400000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_021 : Chopped (scaleRows 300000 z_k16_n05_021) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_021 i))) ((26650937861982397221882397849202400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_021]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_021

theorem price_k16_n05_021 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_021)).det = (-64021245785640000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_021) * (normVol 4 * ((26650937861982397221882397849202400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (8398173378:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_021 hdet (by decide +kernel)

theorem sheet_k16_n05_021 (hf : FiniteKK 16 4) {D_k16_n05_021 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_021)
    (hasc : D_k16_n05_021 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_021, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_021)).det = (-64021245785640000000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_021) ∩ D_k16_n05_021) ≤ (8398173378:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_021 300000 z_k16_n05_021 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_021 i)) = some 26650937861982397221882397849202400000000000000000000000000 := by
    rw [←height_k16_n05_021]
    exact evaluate_k16_n05_021
  have htracks : tracks 16 D_k16_n05_021 (scaleRows 300000 z_k16_n05_021) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_021 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k16_n05_021) (D := D_k16_n05_021)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_021 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 26650937861982397221882397849202400000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_021 i)) (Z := z_k16_n05_021) (D := D_k16_n05_021) (t := plan_k16_n05_021)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_021 htracks
  exact hp.trans (price_k16_n05_021 hdet)

#print axioms rows_k16_n05_021

#print axioms normalized_k16_n05_021

#print axioms height_k16_n05_021

#print axioms evaluate_k16_n05_021

#print axioms chopped_k16_n05_021

#print axioms price_k16_n05_021

#print axioms sheet_k16_n05_021

def z_k16_n05_022 : intRows 5 := ![![55540,55540,55540,66690,66690],![56400,56400,62400,62400,62400],![53574,59226,62400,62400,62400],![53574,60813,60813,62400,62400],![53574,56523,56523,62400,70980]]

def a_k16_n05_022 : digs 5 := ![6142500000000000,6142500000000000,6142500000000000,6142500000000000,6142500000000000]

def plan_k16_n05_022 : MidPlan 5 3 := (.node 1 4 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 3 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k16_n05_022 : ∀ i, ∑ j, z_k16_n05_022 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_022 : normalized (scaleRows 300000 z_k16_n05_022) :=
  normalized_of_rows (by decide) rows_k16_n05_022

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_022 : a_k16_n05_022 = fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_022 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_022 : wideNumer (10^18) plan_k16_n05_022 300000 z_k16_n05_022 a_k16_n05_022 = some 22809509854487028783050196403929600000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_022 : Chopped (scaleRows 300000 z_k16_n05_022) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_022 i))) ((22809509854487028783050196403929600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_022]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_022

theorem price_k16_n05_022 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_022)).det = (49523909240520000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_022) * (normVol 4 * ((22809509854487028783050196403929600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (5560055041:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_022 hdet (by decide +kernel)

theorem sheet_k16_n05_022 (hf : FiniteKK 16 4) {D_k16_n05_022 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_022)
    (hasc : D_k16_n05_022 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_022, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_022)).det = (49523909240520000000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_022) ∩ D_k16_n05_022) ≤ (5560055041:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_022 300000 z_k16_n05_022 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_022 i)) = some 22809509854487028783050196403929600000000000000000000000000 := by
    rw [←height_k16_n05_022]
    exact evaluate_k16_n05_022
  have htracks : tracks 16 D_k16_n05_022 (scaleRows 300000 z_k16_n05_022) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_022 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k16_n05_022) (D := D_k16_n05_022)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_022 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 22809509854487028783050196403929600000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_022 i)) (Z := z_k16_n05_022) (D := D_k16_n05_022) (t := plan_k16_n05_022)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_022 htracks
  exact hp.trans (price_k16_n05_022 hdet)

#print axioms rows_k16_n05_022

#print axioms normalized_k16_n05_022

#print axioms height_k16_n05_022

#print axioms evaluate_k16_n05_022

#print axioms chopped_k16_n05_022

#print axioms price_k16_n05_022

#print axioms sheet_k16_n05_022

def z_k16_n05_023 : intRows 5 := ![![27770,27770,27770,33345,33345],![28200,28200,31200,31200,31200],![26787,29613,31200,31200,31200],![26787,26787,31200,31200,34026],![26787,26787,29736,31200,35490]]

def a_k16_n05_023 : digs 5 := ![3071250000000000,3071250000000000,3071250000000000,3071250000000000,3071250000000000]

def plan_k16_n05_023 : MidPlan 5 3 := (.node 2 4 (.node 1 4 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k16_n05_023 : ∀ i, ∑ j, z_k16_n05_023 i j = 150000 := by
  decide +kernel

theorem normalized_k16_n05_023 : normalized (scaleRows 150000 z_k16_n05_023) :=
  normalized_of_rows (by decide) rows_k16_n05_023

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_023 : a_k16_n05_023 = fun i => ExtD.bitHeight 16 18290559 0 0 150000 (z_k16_n05_023 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_023 : wideNumer (10^18) plan_k16_n05_023 150000 z_k16_n05_023 a_k16_n05_023 = some 5990029081645428017215582535334000000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_023 : Chopped (scaleRows 150000 z_k16_n05_023) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 150000 (z_k16_n05_023 i))) ((5990029081645428017215582535334000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k16_n05_023]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_023

theorem price_k16_n05_023 (hdet : (fullMatrix (scaleRows 150000 z_k16_n05_023)).det = (-1880935709796000000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k16_n05_023) * (normVol 4 * ((5990029081645428017215582535334000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (7098409848:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_023 hdet (by decide +kernel)

theorem sheet_k16_n05_023 (hf : FiniteKK 16 4) {D_k16_n05_023 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_023)
    (hasc : D_k16_n05_023 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_023, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 150000 z_k16_n05_023)).det = (-1880935709796000000:ℤ) / (150000^5:ℤ)) :
    sheet 16 (shell (scaleRows 150000 z_k16_n05_023) ∩ D_k16_n05_023) ≤ (7098409848:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_023 150000 z_k16_n05_023 (fun i => ExtD.bitHeight 16 18290559 0 0 150000 (z_k16_n05_023 i)) = some 5990029081645428017215582535334000000000000000000000000000 := by
    rw [←height_k16_n05_023]
    exact evaluate_k16_n05_023
  have htracks : tracks 16 D_k16_n05_023 (scaleRows 150000 z_k16_n05_023) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 150000 (z_k16_n05_023 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 150000) (Z := z_k16_n05_023) (D := D_k16_n05_023)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_023 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 5990029081645428017215582535334000000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 150000 (z_k16_n05_023 i)) (Z := z_k16_n05_023) (D := D_k16_n05_023) (t := plan_k16_n05_023)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_023 htracks
  exact hp.trans (price_k16_n05_023 hdet)

#print axioms rows_k16_n05_023

#print axioms normalized_k16_n05_023

#print axioms height_k16_n05_023

#print axioms evaluate_k16_n05_023

#print axioms chopped_k16_n05_023

#print axioms price_k16_n05_023

#print axioms sheet_k16_n05_023

def z_k16_n05_024 : intRows 5 := ![![55540,55540,55540,66690,66690],![56400,56400,62400,62400,62400],![53574,59226,62400,62400,62400],![53574,56523,56523,62400,70980],![53574,53574,59472,62400,70980]]

def a_k16_n05_024 : digs 5 := ![6142500000000000,6142500000000000,6142500000000000,6142500000000000,6142500000000000]

def plan_k16_n05_024 : MidPlan 5 3 := (.node 1 3 (.node 2 3 (.node 0 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 2 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k16_n05_024 : ∀ i, ∑ j, z_k16_n05_024 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_024 : normalized (scaleRows 300000 z_k16_n05_024) :=
  normalized_of_rows (by decide) rows_k16_n05_024

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_024 : a_k16_n05_024 = fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_024 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_024 : wideNumer (10^18) plan_k16_n05_024 300000 z_k16_n05_024 a_k16_n05_024 = some 24679282415376858904936411186658400000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_024 : Chopped (scaleRows 300000 z_k16_n05_024) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_024 i))) ((24679282415376858904936411186658400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_024]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_024

theorem price_k16_n05_024 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_024)).det = (92026470290040000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_024) * (normVol 4 * ((24679282415376858904936411186658400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (11178756890:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_024 hdet (by decide +kernel)

theorem sheet_k16_n05_024 (hf : FiniteKK 16 4) {D_k16_n05_024 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_024)
    (hasc : D_k16_n05_024 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_024, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_024)).det = (92026470290040000000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_024) ∩ D_k16_n05_024) ≤ (11178756890:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_024 300000 z_k16_n05_024 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_024 i)) = some 24679282415376858904936411186658400000000000000000000000000 := by
    rw [←height_k16_n05_024]
    exact evaluate_k16_n05_024
  have htracks : tracks 16 D_k16_n05_024 (scaleRows 300000 z_k16_n05_024) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_024 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k16_n05_024) (D := D_k16_n05_024)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_024 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 24679282415376858904936411186658400000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_024 i)) (Z := z_k16_n05_024) (D := D_k16_n05_024) (t := plan_k16_n05_024)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_024 htracks
  exact hp.trans (price_k16_n05_024 hdet)

#print axioms rows_k16_n05_024

#print axioms normalized_k16_n05_024

#print axioms height_k16_n05_024

#print axioms evaluate_k16_n05_024

#print axioms chopped_k16_n05_024

#print axioms price_k16_n05_024

#print axioms sheet_k16_n05_024

def z_k16_n05_025 : intRows 5 := ![![55540,55540,55540,55540,77840],![56400,56400,62400,62400,62400],![58400,58400,58400,62400,62400],![55540,55540,55540,62400,70980],![53574,56523,56523,62400,70980]]

def a_k16_n05_025 : digs 5 := ![6142500000000000,6142500000000000,6142500000000000,6142500000000000,6142500000000000]

def plan_k16_n05_025 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k16_n05_025 : ∀ i, ∑ j, z_k16_n05_025 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_025 : normalized (scaleRows 300000 z_k16_n05_025) :=
  normalized_of_rows (by decide) rows_k16_n05_025

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_025 : a_k16_n05_025 = fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_025 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_025 : wideNumer (10^18) plan_k16_n05_025 300000 z_k16_n05_025 a_k16_n05_025 = some 26489182180725208654380005162536800000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_025 : Chopped (scaleRows 300000 z_k16_n05_025) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_025 i))) ((26489182180725208654380005162536800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_025]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_025

theorem price_k16_n05_025 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_025)).det = (-104144760720000000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_025) * (normVol 4 * ((26489182180725208654380005162536800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (13578575003:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_025 hdet (by decide +kernel)

theorem sheet_k16_n05_025 (hf : FiniteKK 16 4) {D_k16_n05_025 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_025)
    (hasc : D_k16_n05_025 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_025, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_025)).det = (-104144760720000000000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_025) ∩ D_k16_n05_025) ≤ (13578575003:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_025 300000 z_k16_n05_025 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_025 i)) = some 26489182180725208654380005162536800000000000000000000000000 := by
    rw [←height_k16_n05_025]
    exact evaluate_k16_n05_025
  have htracks : tracks 16 D_k16_n05_025 (scaleRows 300000 z_k16_n05_025) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_025 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k16_n05_025) (D := D_k16_n05_025)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_025 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 26489182180725208654380005162536800000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_025 i)) (Z := z_k16_n05_025) (D := D_k16_n05_025) (t := plan_k16_n05_025)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_025 htracks
  exact hp.trans (price_k16_n05_025 hdet)

#print axioms rows_k16_n05_025

#print axioms normalized_k16_n05_025

#print axioms height_k16_n05_025

#print axioms evaluate_k16_n05_025

#print axioms chopped_k16_n05_025

#print axioms price_k16_n05_025

#print axioms sheet_k16_n05_025

def z_k16_n05_026 : intRows 5 := ![![55540,55540,55540,55540,77840],![56400,56400,62400,62400,62400],![58400,58400,58400,62400,62400],![53574,60813,60813,62400,62400],![53574,56523,56523,62400,70980]]

def a_k16_n05_026 : digs 5 := ![6142500000000000,6142500000000000,6142500000000000,6142500000000000,6142500000000000]

def plan_k16_n05_026 : MidPlan 5 3 := (.node 0 3 (.node 1 4 (.node 3 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k16_n05_026 : ∀ i, ∑ j, z_k16_n05_026 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_026 : normalized (scaleRows 300000 z_k16_n05_026) :=
  normalized_of_rows (by decide) rows_k16_n05_026

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_026 : a_k16_n05_026 = fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_026 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_026 : wideNumer (10^18) plan_k16_n05_026 300000 z_k16_n05_026 a_k16_n05_026 = some 24533749166931656160259683122517600000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_026 : Chopped (scaleRows 300000 z_k16_n05_026) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_026 i))) ((24533749166931656160259683122517600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_026]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_026

theorem price_k16_n05_026 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_026)).det = (255647311920000000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_026) * (normVol 4 * ((24533749166931656160259683122517600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (30871189958:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_026 hdet (by decide +kernel)

theorem sheet_k16_n05_026 (hf : FiniteKK 16 4) {D_k16_n05_026 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_026)
    (hasc : D_k16_n05_026 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_026, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_026)).det = (255647311920000000000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_026) ∩ D_k16_n05_026) ≤ (30871189958:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_026 300000 z_k16_n05_026 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_026 i)) = some 24533749166931656160259683122517600000000000000000000000000 := by
    rw [←height_k16_n05_026]
    exact evaluate_k16_n05_026
  have htracks : tracks 16 D_k16_n05_026 (scaleRows 300000 z_k16_n05_026) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_026 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k16_n05_026) (D := D_k16_n05_026)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_026 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 24533749166931656160259683122517600000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_026 i)) (Z := z_k16_n05_026) (D := D_k16_n05_026) (t := plan_k16_n05_026)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_026 htracks
  exact hp.trans (price_k16_n05_026 hdet)

#print axioms rows_k16_n05_026

#print axioms normalized_k16_n05_026

#print axioms height_k16_n05_026

#print axioms evaluate_k16_n05_026

#print axioms chopped_k16_n05_026

#print axioms price_k16_n05_026

#print axioms sheet_k16_n05_026

def z_k16_n05_027 : intRows 5 := ![![55540,55540,55540,55540,77840],![56400,56400,62400,62400,62400],![55540,55540,55540,62400,70980],![53574,56523,56523,62400,70980],![53574,53574,59472,62400,70980]]

def a_k16_n05_027 : digs 5 := ![6142500000000000,6142500000000000,6142500000000000,6142500000000000,6142500000000000]

def plan_k16_n05_027 : MidPlan 5 3 := (.node 0 1 (.node 1 2 (.node 1 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 4 (.node 0 2 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k16_n05_027 : ∀ i, ∑ j, z_k16_n05_027 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_027 : normalized (scaleRows 300000 z_k16_n05_027) :=
  normalized_of_rows (by decide) rows_k16_n05_027

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_027 : a_k16_n05_027 = fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_027 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_027 : wideNumer (10^18) plan_k16_n05_027 300000 z_k16_n05_027 a_k16_n05_027 = some 28659256852339986720406641833587200000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_027 : Chopped (scaleRows 300000 z_k16_n05_027) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_027 i))) ((28659256852339986720406641833587200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_027]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_027

theorem price_k16_n05_027 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_027)).det = (102374299787760000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_027) * (normVol 4 * ((28659256852339986720406641833587200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (14441226774:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_027 hdet (by decide +kernel)

theorem sheet_k16_n05_027 (hf : FiniteKK 16 4) {D_k16_n05_027 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_027)
    (hasc : D_k16_n05_027 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_027, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_027)).det = (102374299787760000000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_027) ∩ D_k16_n05_027) ≤ (14441226774:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_027 300000 z_k16_n05_027 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_027 i)) = some 28659256852339986720406641833587200000000000000000000000000 := by
    rw [←height_k16_n05_027]
    exact evaluate_k16_n05_027
  have htracks : tracks 16 D_k16_n05_027 (scaleRows 300000 z_k16_n05_027) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_027 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k16_n05_027) (D := D_k16_n05_027)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_027 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 28659256852339986720406641833587200000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_027 i)) (Z := z_k16_n05_027) (D := D_k16_n05_027) (t := plan_k16_n05_027)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_027 htracks
  exact hp.trans (price_k16_n05_027 hdet)

#print axioms rows_k16_n05_027

#print axioms normalized_k16_n05_027

#print axioms height_k16_n05_027

#print axioms evaluate_k16_n05_027

#print axioms chopped_k16_n05_027

#print axioms price_k16_n05_027

#print axioms sheet_k16_n05_027

def z_k16_n05_028 : intRows 5 := ![![55540,55540,55540,55540,77840],![56400,56400,62400,62400,62400],![53574,59226,62400,62400,62400],![53574,60813,60813,62400,62400],![53574,56523,56523,62400,70980]]

def a_k16_n05_028 : digs 5 := ![6142500000000000,6142500000000000,6142500000000000,6142500000000000,6142500000000000]

def plan_k16_n05_028 : MidPlan 5 3 := (.node 0 2 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k16_n05_028 : ∀ i, ∑ j, z_k16_n05_028 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_028 : normalized (scaleRows 300000 z_k16_n05_028) :=
  normalized_of_rows (by decide) rows_k16_n05_028

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_028 : a_k16_n05_028 = fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_028 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_028 : wideNumer (10^18) plan_k16_n05_028 300000 z_k16_n05_028 a_k16_n05_028 = some 24555905843656931610257186443065600000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_028 : Chopped (scaleRows 300000 z_k16_n05_028) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_028 i))) ((24555905843656931610257186443065600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_028]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_028

theorem price_k16_n05_028 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_028)).det = (-79192078645680000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_028) * (normVol 4 * ((24555905843656931610257186443065600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (9571630410:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_028 hdet (by decide +kernel)

theorem sheet_k16_n05_028 (hf : FiniteKK 16 4) {D_k16_n05_028 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_028)
    (hasc : D_k16_n05_028 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_028, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_028)).det = (-79192078645680000000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_028) ∩ D_k16_n05_028) ≤ (9571630410:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_028 300000 z_k16_n05_028 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_028 i)) = some 24555905843656931610257186443065600000000000000000000000000 := by
    rw [←height_k16_n05_028]
    exact evaluate_k16_n05_028
  have htracks : tracks 16 D_k16_n05_028 (scaleRows 300000 z_k16_n05_028) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_028 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k16_n05_028) (D := D_k16_n05_028)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_028 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 24555905843656931610257186443065600000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_028 i)) (Z := z_k16_n05_028) (D := D_k16_n05_028) (t := plan_k16_n05_028)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_028 htracks
  exact hp.trans (price_k16_n05_028 hdet)

#print axioms rows_k16_n05_028

#print axioms normalized_k16_n05_028

#print axioms height_k16_n05_028

#print axioms evaluate_k16_n05_028

#print axioms chopped_k16_n05_028

#print axioms price_k16_n05_028

#print axioms sheet_k16_n05_028

def z_k16_n05_029 : intRows 5 := ![![27770,27770,27770,27770,38920],![28200,28200,31200,31200,31200],![26787,29613,31200,31200,31200],![26787,26787,31200,31200,34026],![26787,26787,29736,31200,35490]]

def a_k16_n05_029 : digs 5 := ![3071250000000000,3071250000000000,3071250000000000,3071250000000000,3071250000000000]

def plan_k16_n05_029 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k16_n05_029 : ∀ i, ∑ j, z_k16_n05_029 i j = 150000 := by
  decide +kernel

theorem normalized_k16_n05_029 : normalized (scaleRows 150000 z_k16_n05_029) :=
  normalized_of_rows (by decide) rows_k16_n05_029

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_029 : a_k16_n05_029 = fun i => ExtD.bitHeight 16 18290559 0 0 150000 (z_k16_n05_029 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_029 : wideNumer (10^18) plan_k16_n05_029 150000 z_k16_n05_029 a_k16_n05_029 = some 6440818914280532413646241584175000000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_029 : Chopped (scaleRows 150000 z_k16_n05_029) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 150000 (z_k16_n05_029 i))) ((6440818914280532413646241584175000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k16_n05_029]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_029

theorem price_k16_n05_029 (hdet : (fullMatrix (scaleRows 150000 z_k16_n05_029)).det = (3007743349464000000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k16_n05_029) * (normVol 4 * ((6440818914280532413646241584175000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (12205063762:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_029 hdet (by decide +kernel)

theorem sheet_k16_n05_029 (hf : FiniteKK 16 4) {D_k16_n05_029 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_029)
    (hasc : D_k16_n05_029 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_029, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 150000 z_k16_n05_029)).det = (3007743349464000000:ℤ) / (150000^5:ℤ)) :
    sheet 16 (shell (scaleRows 150000 z_k16_n05_029) ∩ D_k16_n05_029) ≤ (12205063762:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_029 150000 z_k16_n05_029 (fun i => ExtD.bitHeight 16 18290559 0 0 150000 (z_k16_n05_029 i)) = some 6440818914280532413646241584175000000000000000000000000000 := by
    rw [←height_k16_n05_029]
    exact evaluate_k16_n05_029
  have htracks : tracks 16 D_k16_n05_029 (scaleRows 150000 z_k16_n05_029) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 150000 (z_k16_n05_029 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 150000) (Z := z_k16_n05_029) (D := D_k16_n05_029)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_029 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 6440818914280532413646241584175000000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 150000 (z_k16_n05_029 i)) (Z := z_k16_n05_029) (D := D_k16_n05_029) (t := plan_k16_n05_029)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_029 htracks
  exact hp.trans (price_k16_n05_029 hdet)

#print axioms rows_k16_n05_029

#print axioms normalized_k16_n05_029

#print axioms height_k16_n05_029

#print axioms evaluate_k16_n05_029

#print axioms chopped_k16_n05_029

#print axioms price_k16_n05_029

#print axioms sheet_k16_n05_029

def z_k16_n05_030 : intRows 5 := ![![55540,55540,55540,55540,77840],![56400,56400,62400,62400,62400],![53574,59226,62400,62400,62400],![53574,56523,56523,62400,70980],![53574,53574,59472,62400,70980]]

def a_k16_n05_030 : digs 5 := ![6142500000000000,6142500000000000,6142500000000000,6142500000000000,6142500000000000]

def plan_k16_n05_030 : MidPlan 5 3 := (.node 0 2 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k16_n05_030 : ∀ i, ∑ j, z_k16_n05_030 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_030 : normalized (scaleRows 300000 z_k16_n05_030) :=
  normalized_of_rows (by decide) rows_k16_n05_030

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_030 : a_k16_n05_030 = fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_030 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_030 : wideNumer (10^18) plan_k16_n05_030 300000 z_k16_n05_030 a_k16_n05_030 = some 26530853326616989296167164067124000000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_030 : Chopped (scaleRows 300000 z_k16_n05_030) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_030 i))) ((26530853326616989296167164067124000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_030]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_030

theorem price_k16_n05_030 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_030)).det = (-147156546897360000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_030) * (normVol 4 * ((26530853326616989296167164067124000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (19216709538:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_030 hdet (by decide +kernel)

theorem sheet_k16_n05_030 (hf : FiniteKK 16 4) {D_k16_n05_030 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_030)
    (hasc : D_k16_n05_030 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_030, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_030)).det = (-147156546897360000000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_030) ∩ D_k16_n05_030) ≤ (19216709538:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_030 300000 z_k16_n05_030 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_030 i)) = some 26530853326616989296167164067124000000000000000000000000000 := by
    rw [←height_k16_n05_030]
    exact evaluate_k16_n05_030
  have htracks : tracks 16 D_k16_n05_030 (scaleRows 300000 z_k16_n05_030) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_030 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k16_n05_030) (D := D_k16_n05_030)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_030 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 26530853326616989296167164067124000000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_030 i)) (Z := z_k16_n05_030) (D := D_k16_n05_030) (t := plan_k16_n05_030)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_030 htracks
  exact hp.trans (price_k16_n05_030 hdet)

#print axioms rows_k16_n05_030

#print axioms normalized_k16_n05_030

#print axioms height_k16_n05_030

#print axioms evaluate_k16_n05_030

#print axioms chopped_k16_n05_030

#print axioms price_k16_n05_030

#print axioms sheet_k16_n05_030

def z_k16_n05_031 : intRows 5 := ![![55540,55540,55540,55540,77840],![53574,56523,56523,56523,76857],![53574,53574,59472,59472,73908],![53574,53574,62400,62400,68052],![53574,53574,59472,62400,70980]]

def a_k16_n05_031 : digs 5 := ![6142500000000000,6142500000000000,6142500000000000,6142500000000000,6142500000000000]

def plan_k16_n05_031 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k16_n05_031 : ∀ i, ∑ j, z_k16_n05_031 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_031 : normalized (scaleRows 300000 z_k16_n05_031) :=
  normalized_of_rows (by decide) rows_k16_n05_031

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_031 : a_k16_n05_031 = fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_031 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_031 : wideNumer (10^18) plan_k16_n05_031 300000 z_k16_n05_031 a_k16_n05_031 = some 33157122379598280878964947638058400000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_031 : Chopped (scaleRows 300000 z_k16_n05_031) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_031 i))) ((33157122379598280878964947638058400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_031]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_031

theorem price_k16_n05_031 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_031)).det = (14911512109516800000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_031) * (normVol 4 * ((33157122379598280878964947638058400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (2433586215:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_031 hdet (by decide +kernel)

theorem sheet_k16_n05_031 (hf : FiniteKK 16 4) {D_k16_n05_031 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_031)
    (hasc : D_k16_n05_031 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_031, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_031)).det = (14911512109516800000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_031) ∩ D_k16_n05_031) ≤ (2433586215:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_031 300000 z_k16_n05_031 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_031 i)) = some 33157122379598280878964947638058400000000000000000000000000 := by
    rw [←height_k16_n05_031]
    exact evaluate_k16_n05_031
  have htracks : tracks 16 D_k16_n05_031 (scaleRows 300000 z_k16_n05_031) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_031 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k16_n05_031) (D := D_k16_n05_031)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_031 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 33157122379598280878964947638058400000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_031 i)) (Z := z_k16_n05_031) (D := D_k16_n05_031) (t := plan_k16_n05_031)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_031 htracks
  exact hp.trans (price_k16_n05_031 hdet)

#print axioms rows_k16_n05_031

#print axioms normalized_k16_n05_031

#print axioms height_k16_n05_031

#print axioms evaluate_k16_n05_031

#print axioms chopped_k16_n05_031

#print axioms price_k16_n05_031

#print axioms sheet_k16_n05_031

def z_k16_n05_032 : intRows 5 := ![![55540,55540,55540,55540,77840],![53574,56523,56523,56523,76857],![53574,59226,62400,62400,62400],![53574,60813,60813,62400,62400],![53574,56523,56523,62400,70980]]

def a_k16_n05_032 : digs 5 := ![6142500000000000,6142500000000000,6142500000000000,6142500000000000,6142500000000000]

def plan_k16_n05_032 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k16_n05_032 : ∀ i, ∑ j, z_k16_n05_032 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_032 : normalized (scaleRows 300000 z_k16_n05_032) :=
  normalized_of_rows (by decide) rows_k16_n05_032

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_032 : a_k16_n05_032 = fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_032 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_032 : wideNumer (10^18) plan_k16_n05_032 300000 z_k16_n05_032 a_k16_n05_032 = some 28289248770597923622968737043342400000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_032 : Chopped (scaleRows 300000 z_k16_n05_032) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_032 i))) ((28289248770597923622968737043342400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_032]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_032

theorem price_k16_n05_032 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_032)).det = (47198117110716000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_032) * (normVol 4 * ((28289248770597923622968737043342400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (6571950855:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_032 hdet (by decide +kernel)

theorem sheet_k16_n05_032 (hf : FiniteKK 16 4) {D_k16_n05_032 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_032)
    (hasc : D_k16_n05_032 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_032, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_032)).det = (47198117110716000000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_032) ∩ D_k16_n05_032) ≤ (6571950855:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_032 300000 z_k16_n05_032 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_032 i)) = some 28289248770597923622968737043342400000000000000000000000000 := by
    rw [←height_k16_n05_032]
    exact evaluate_k16_n05_032
  have htracks : tracks 16 D_k16_n05_032 (scaleRows 300000 z_k16_n05_032) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_032 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k16_n05_032) (D := D_k16_n05_032)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_032 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 28289248770597923622968737043342400000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_032 i)) (Z := z_k16_n05_032) (D := D_k16_n05_032) (t := plan_k16_n05_032)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_032 htracks
  exact hp.trans (price_k16_n05_032 hdet)

#print axioms rows_k16_n05_032

#print axioms normalized_k16_n05_032

#print axioms height_k16_n05_032

#print axioms evaluate_k16_n05_032

#print axioms chopped_k16_n05_032

#print axioms price_k16_n05_032

#print axioms sheet_k16_n05_032

def z_k16_n05_033 : intRows 5 := ![![55540,55540,55540,55540,77840],![53574,56523,56523,56523,76857],![53574,59226,62400,62400,62400],![53574,53574,62400,62400,68052],![53574,53574,59472,62400,70980]]

def a_k16_n05_033 : digs 5 := ![6142500000000000,6142500000000000,6142500000000000,6142500000000000,6142500000000000]

def plan_k16_n05_033 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k16_n05_033 : ∀ i, ∑ j, z_k16_n05_033 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_033 : normalized (scaleRows 300000 z_k16_n05_033) :=
  normalized_of_rows (by decide) rows_k16_n05_033

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_033 : a_k16_n05_033 = fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_033 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_033 : wideNumer (10^18) plan_k16_n05_033 300000 z_k16_n05_033 a_k16_n05_033 = some 29713144226078416145868140430024000000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_033 : Chopped (scaleRows 300000 z_k16_n05_033) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_033 i))) ((29713144226078416145868140430024000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_033]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_033

theorem price_k16_n05_033 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_033)).det = (-57363241485657600000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_033) * (normVol 4 * ((29713144226078416145868140430024000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (8389392516:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_033 hdet (by decide +kernel)

theorem sheet_k16_n05_033 (hf : FiniteKK 16 4) {D_k16_n05_033 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_033)
    (hasc : D_k16_n05_033 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_033, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_033)).det = (-57363241485657600000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_033) ∩ D_k16_n05_033) ≤ (8389392516:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_033 300000 z_k16_n05_033 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_033 i)) = some 29713144226078416145868140430024000000000000000000000000000 := by
    rw [←height_k16_n05_033]
    exact evaluate_k16_n05_033
  have htracks : tracks 16 D_k16_n05_033 (scaleRows 300000 z_k16_n05_033) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_033 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k16_n05_033) (D := D_k16_n05_033)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_033 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 29713144226078416145868140430024000000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_033 i)) (Z := z_k16_n05_033) (D := D_k16_n05_033) (t := plan_k16_n05_033)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_033 htracks
  exact hp.trans (price_k16_n05_033 hdet)

#print axioms rows_k16_n05_033

#print axioms normalized_k16_n05_033

#print axioms height_k16_n05_033

#print axioms evaluate_k16_n05_033

#print axioms chopped_k16_n05_033

#print axioms price_k16_n05_033

#print axioms sheet_k16_n05_033

def z_k16_n05_034 : intRows 5 := ![![55540,55540,55540,55540,77840],![53574,56523,56523,56523,76857],![53574,59226,62400,62400,62400],![53574,56523,56523,62400,70980],![53574,53574,59472,62400,70980]]

def a_k16_n05_034 : digs 5 := ![6142500000000000,6142500000000000,6142500000000000,6142500000000000,6142500000000000]

def plan_k16_n05_034 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k16_n05_034 : ∀ i, ∑ j, z_k16_n05_034 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_034 : normalized (scaleRows 300000 z_k16_n05_034) :=
  normalized_of_rows (by decide) rows_k16_n05_034

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_034 : a_k16_n05_034 = fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_034 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_034 : wideNumer (10^18) plan_k16_n05_034 300000 z_k16_n05_034 a_k16_n05_034 = some 30591445612204607233290715598616000000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_034 : Chopped (scaleRows 300000 z_k16_n05_034) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_034 i))) ((30591445612204607233290715598616000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_034]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_034

theorem price_k16_n05_034 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_034)).det = (87704629716132000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_034) * (normVol 4 * ((30591445612204607233290715598616000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (13205983137:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_034 hdet (by decide +kernel)

theorem sheet_k16_n05_034 (hf : FiniteKK 16 4) {D_k16_n05_034 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_034)
    (hasc : D_k16_n05_034 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_034, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_034)).det = (87704629716132000000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_034) ∩ D_k16_n05_034) ≤ (13205983137:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_034 300000 z_k16_n05_034 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_034 i)) = some 30591445612204607233290715598616000000000000000000000000000 := by
    rw [←height_k16_n05_034]
    exact evaluate_k16_n05_034
  have htracks : tracks 16 D_k16_n05_034 (scaleRows 300000 z_k16_n05_034) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_034 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k16_n05_034) (D := D_k16_n05_034)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_034 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 30591445612204607233290715598616000000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_034 i)) (Z := z_k16_n05_034) (D := D_k16_n05_034) (t := plan_k16_n05_034)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_034 htracks
  exact hp.trans (price_k16_n05_034 hdet)

#print axioms rows_k16_n05_034

#print axioms normalized_k16_n05_034

#print axioms height_k16_n05_034

#print axioms evaluate_k16_n05_034

#print axioms chopped_k16_n05_034

#print axioms price_k16_n05_034

#print axioms sheet_k16_n05_034

def z_k16_n05_035 : intRows 5 := ![![55540,55540,55540,55540,77840],![53574,56523,56523,56523,76857],![53574,59226,62400,62400,62400],![53574,60813,60813,62400,62400],![53574,61342,61342,61342,62400]]

def a_k16_n05_035 : digs 5 := ![6142500000000000,6142500000000000,6142500000000000,6142500000000000,6142500000000000]

def plan_k16_n05_035 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k16_n05_035 : ∀ i, ∑ j, z_k16_n05_035 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_035 : normalized (scaleRows 300000 z_k16_n05_035) :=
  normalized_of_rows (by decide) rows_k16_n05_035

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_035 : a_k16_n05_035 = fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_035 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_035 : wideNumer (10^18) plan_k16_n05_035 300000 z_k16_n05_035 a_k16_n05_035 = some 26328486550356377810875962914040000000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_035 : Chopped (scaleRows 300000 z_k16_n05_035) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_035 i))) ((26328486550356377810875962914040000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_035]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_035

theorem price_k16_n05_035 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_035)).det = (-14316786339375600000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_035) * (normVol 4 * ((26328486550356377810875962914040000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (1855323552:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_035 hdet (by decide +kernel)

theorem sheet_k16_n05_035 (hf : FiniteKK 16 4) {D_k16_n05_035 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_035)
    (hasc : D_k16_n05_035 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_035, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_035)).det = (-14316786339375600000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_035) ∩ D_k16_n05_035) ≤ (1855323552:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_035 300000 z_k16_n05_035 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_035 i)) = some 26328486550356377810875962914040000000000000000000000000000 := by
    rw [←height_k16_n05_035]
    exact evaluate_k16_n05_035
  have htracks : tracks 16 D_k16_n05_035 (scaleRows 300000 z_k16_n05_035) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_035 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k16_n05_035) (D := D_k16_n05_035)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_035 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 26328486550356377810875962914040000000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_035 i)) (Z := z_k16_n05_035) (D := D_k16_n05_035) (t := plan_k16_n05_035)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_035 htracks
  exact hp.trans (price_k16_n05_035 hdet)

#print axioms rows_k16_n05_035

#print axioms normalized_k16_n05_035

#print axioms height_k16_n05_035

#print axioms evaluate_k16_n05_035

#print axioms chopped_k16_n05_035

#print axioms price_k16_n05_035

#print axioms sheet_k16_n05_035

def z_k16_n05_036 : intRows 5 := ![![55540,55540,55540,55540,77840],![56400,56400,62400,62400,62400],![53574,59226,62400,62400,62400],![53574,60813,60813,62400,62400],![53574,61342,61342,61342,62400]]

def a_k16_n05_036 : digs 5 := ![6142500000000000,6142500000000000,6142500000000000,6142500000000000,6142500000000000]

def plan_k16_n05_036 : MidPlan 5 3 := (.node 0 2 (.node 0 1 (.node 0 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 3 (.node 0 1 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k16_n05_036 : ∀ i, ∑ j, z_k16_n05_036 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_036 : normalized (scaleRows 300000 z_k16_n05_036) :=
  normalized_of_rows (by decide) rows_k16_n05_036

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_036 : a_k16_n05_036 = fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_036 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_036 : wideNumer (10^18) plan_k16_n05_036 300000 z_k16_n05_036 a_k16_n05_036 = some 22759027205645074925420108872948800000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_036 : Chopped (scaleRows 300000 z_k16_n05_036) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_036 i))) ((22759027205645074925420108872948800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_036]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_036

theorem price_k16_n05_036 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_036)).det = (21978765869472000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_036) * (normVol 4 * ((22759027205645074925420108872948800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (2462097326:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_036 hdet (by decide +kernel)

theorem sheet_k16_n05_036 (hf : FiniteKK 16 4) {D_k16_n05_036 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_036)
    (hasc : D_k16_n05_036 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_036, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_036)).det = (21978765869472000000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_036) ∩ D_k16_n05_036) ≤ (2462097326:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_036 300000 z_k16_n05_036 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_036 i)) = some 22759027205645074925420108872948800000000000000000000000000 := by
    rw [←height_k16_n05_036]
    exact evaluate_k16_n05_036
  have htracks : tracks 16 D_k16_n05_036 (scaleRows 300000 z_k16_n05_036) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_036 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k16_n05_036) (D := D_k16_n05_036)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_036 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 22759027205645074925420108872948800000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_036 i)) (Z := z_k16_n05_036) (D := D_k16_n05_036) (t := plan_k16_n05_036)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_036 htracks
  exact hp.trans (price_k16_n05_036 hdet)

#print axioms rows_k16_n05_036

#print axioms normalized_k16_n05_036

#print axioms height_k16_n05_036

#print axioms evaluate_k16_n05_036

#print axioms chopped_k16_n05_036

#print axioms price_k16_n05_036

#print axioms sheet_k16_n05_036

def z_k16_n05_037 : intRows 5 := ![![55540,55540,55540,55540,77840],![56400,56400,62400,62400,62400],![58400,58400,58400,62400,62400],![53574,60813,60813,62400,62400],![53574,61342,61342,61342,62400]]

def a_k16_n05_037 : digs 5 := ![6142500000000000,6142500000000000,6142500000000000,6142500000000000,6142500000000000]

def plan_k16_n05_037 : MidPlan 5 3 := (.node 0 3 (.node 0 1 (.node 2 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 4 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k16_n05_037 : ∀ i, ∑ j, z_k16_n05_037 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_037 : normalized (scaleRows 300000 z_k16_n05_037) :=
  normalized_of_rows (by decide) rows_k16_n05_037

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_037 : a_k16_n05_037 = fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_037 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_037 : wideNumer (10^18) plan_k16_n05_037 300000 z_k16_n05_037 a_k16_n05_037 = some 22740071426008074821314906895275200000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_037 : Chopped (scaleRows 300000 z_k16_n05_037) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_037 i))) ((22740071426008074821314906895275200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_037]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_037

theorem price_k16_n05_037 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_037)).det = (-70951697568000000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_037) * (normVol 4 * ((22740071426008074821314906895275200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (7941505371:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_037 hdet (by decide +kernel)

theorem sheet_k16_n05_037 (hf : FiniteKK 16 4) {D_k16_n05_037 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_037)
    (hasc : D_k16_n05_037 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_037, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_037)).det = (-70951697568000000000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_037) ∩ D_k16_n05_037) ≤ (7941505371:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_037 300000 z_k16_n05_037 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_037 i)) = some 22740071426008074821314906895275200000000000000000000000000 := by
    rw [←height_k16_n05_037]
    exact evaluate_k16_n05_037
  have htracks : tracks 16 D_k16_n05_037 (scaleRows 300000 z_k16_n05_037) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_037 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k16_n05_037) (D := D_k16_n05_037)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_037 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 22740071426008074821314906895275200000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_037 i)) (Z := z_k16_n05_037) (D := D_k16_n05_037) (t := plan_k16_n05_037)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_037 htracks
  exact hp.trans (price_k16_n05_037 hdet)

#print axioms rows_k16_n05_037

#print axioms normalized_k16_n05_037

#print axioms height_k16_n05_037

#print axioms evaluate_k16_n05_037

#print axioms chopped_k16_n05_037

#print axioms price_k16_n05_037

#print axioms sheet_k16_n05_037

def z_k16_n05_038 : intRows 5 := ![![27770,27770,27770,27770,38920],![28200,28200,31200,31200,31200],![29200,29200,29200,31200,31200],![29700,29700,29700,29700,31200],![26787,30671,30671,30671,31200]]

def a_k16_n05_038 : digs 5 := ![3071250000000000,3071250000000000,3071250000000000,3071250000000000,3071250000000000]

def plan_k16_n05_038 : MidPlan 5 3 := (.node 0 4 (.node 0 1 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k16_n05_038 : ∀ i, ∑ j, z_k16_n05_038 i j = 150000 := by
  decide +kernel

theorem normalized_k16_n05_038 : normalized (scaleRows 150000 z_k16_n05_038) :=
  normalized_of_rows (by decide) rows_k16_n05_038

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_038 : a_k16_n05_038 = fun i => ExtD.bitHeight 16 18290559 0 0 150000 (z_k16_n05_038 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_038 : wideNumer (10^18) plan_k16_n05_038 150000 z_k16_n05_038 a_k16_n05_038 = some 5678387376641383635594059873412600000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_038 : Chopped (scaleRows 150000 z_k16_n05_038) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 150000 (z_k16_n05_038 i))) ((5678387376641383635594059873412600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k16_n05_038]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_038

theorem price_k16_n05_038 (hdet : (fullMatrix (scaleRows 150000 z_k16_n05_038)).det = (6746508000000000000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k16_n05_038) * (normVol 4 * ((5678387376641383635594059873412600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (24135830357:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_038 hdet (by decide +kernel)

theorem sheet_k16_n05_038 (hf : FiniteKK 16 4) {D_k16_n05_038 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_038)
    (hasc : D_k16_n05_038 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_038, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 150000 z_k16_n05_038)).det = (6746508000000000000:ℤ) / (150000^5:ℤ)) :
    sheet 16 (shell (scaleRows 150000 z_k16_n05_038) ∩ D_k16_n05_038) ≤ (24135830357:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_038 150000 z_k16_n05_038 (fun i => ExtD.bitHeight 16 18290559 0 0 150000 (z_k16_n05_038 i)) = some 5678387376641383635594059873412600000000000000000000000000 := by
    rw [←height_k16_n05_038]
    exact evaluate_k16_n05_038
  have htracks : tracks 16 D_k16_n05_038 (scaleRows 150000 z_k16_n05_038) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 150000 (z_k16_n05_038 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 150000) (Z := z_k16_n05_038) (D := D_k16_n05_038)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_038 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 5678387376641383635594059873412600000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 150000 (z_k16_n05_038 i)) (Z := z_k16_n05_038) (D := D_k16_n05_038) (t := plan_k16_n05_038)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_038 htracks
  exact hp.trans (price_k16_n05_038 hdet)

#print axioms rows_k16_n05_038

#print axioms normalized_k16_n05_038

#print axioms height_k16_n05_038

#print axioms evaluate_k16_n05_038

#print axioms chopped_k16_n05_038

#print axioms price_k16_n05_038

#print axioms sheet_k16_n05_038

def z_k16_n05_039 : intRows 5 := ![![120000,120000,120000,120000,120000],![107148,123213,123213,123213,123213],![107148,118452,124800,124800,124800],![107148,121626,121626,124800,124800],![107148,122684,122684,122684,124800]]

def a_k16_n05_039 : digs 5 := ![12285000000000000,12285000000000000,12285000000000000,12285000000000000,12285000000000000]

def plan_k16_n05_039 : MidPlan 5 3 := (.node 0 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 3 (.node 1 2 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k16_n05_039 : ∀ i, ∑ j, z_k16_n05_039 i j = 600000 := by
  decide +kernel

theorem normalized_k16_n05_039 : normalized (scaleRows 600000 z_k16_n05_039) :=
  normalized_of_rows (by decide) rows_k16_n05_039

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_039 : a_k16_n05_039 = fun i => ExtD.bitHeight 16 18290559 0 0 600000 (z_k16_n05_039 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_039 : wideNumer (10^18) plan_k16_n05_039 600000 z_k16_n05_039 a_k16_n05_039 = some 77993751482613751365565274041315200000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_039 : Chopped (scaleRows 600000 z_k16_n05_039) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 600000 (z_k16_n05_039 i))) ((77993751482613751365565274041315200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k16_n05_039]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_039

theorem price_k16_n05_039 (hdet : (fullMatrix (scaleRows 600000 z_k16_n05_039)).det = (82190473002489600000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k16_n05_039) * (normVol 4 * ((77993751482613751365565274041315200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (246501485:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_039 hdet (by decide +kernel)

theorem sheet_k16_n05_039 (hf : FiniteKK 16 4) {D_k16_n05_039 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_039)
    (hasc : D_k16_n05_039 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_039, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 600000 z_k16_n05_039)).det = (82190473002489600000:ℤ) / (600000^5:ℤ)) :
    sheet 16 (shell (scaleRows 600000 z_k16_n05_039) ∩ D_k16_n05_039) ≤ (246501485:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_039 600000 z_k16_n05_039 (fun i => ExtD.bitHeight 16 18290559 0 0 600000 (z_k16_n05_039 i)) = some 77993751482613751365565274041315200000000000000000000000000 := by
    rw [←height_k16_n05_039]
    exact evaluate_k16_n05_039
  have htracks : tracks 16 D_k16_n05_039 (scaleRows 600000 z_k16_n05_039) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 600000 (z_k16_n05_039 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k16_n05_039) (D := D_k16_n05_039)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_039 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 77993751482613751365565274041315200000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 600000 (z_k16_n05_039 i)) (Z := z_k16_n05_039) (D := D_k16_n05_039) (t := plan_k16_n05_039)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_039 htracks
  exact hp.trans (price_k16_n05_039 hdet)

#print axioms rows_k16_n05_039

#print axioms normalized_k16_n05_039

#print axioms height_k16_n05_039

#print axioms evaluate_k16_n05_039

#print axioms chopped_k16_n05_039

#print axioms price_k16_n05_039

#print axioms sheet_k16_n05_039

def z_k16_n05_040 : intRows 5 := ![![60000,60000,60000,60000,60000],![56400,56400,62400,62400,62400],![53574,59226,62400,62400,62400],![53574,60813,60813,62400,62400],![53574,61342,61342,61342,62400]]

def a_k16_n05_040 : digs 5 := ![6142500000000000,6142500000000000,6142500000000000,6142500000000000,6142500000000000]

def plan_k16_n05_040 : MidPlan 5 3 := (.node 0 2 (.node 1 4 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k16_n05_040 : ∀ i, ∑ j, z_k16_n05_040 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_040 : normalized (scaleRows 300000 z_k16_n05_040) :=
  normalized_of_rows (by decide) rows_k16_n05_040

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_040 : a_k16_n05_040 = fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_040 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_040 : wideNumer (10^18) plan_k16_n05_040 300000 z_k16_n05_040 a_k16_n05_040 = some 19489662594170612679435593371560000000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_040 : Chopped (scaleRows 300000 z_k16_n05_040) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_040 i))) ((19489662594170612679435593371560000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_040]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_040

theorem price_k16_n05_040 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_040)).det = (-3416388477120000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_040) * (normVol 4 * ((19489662594170612679435593371560000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (327732710:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_040 hdet (by decide +kernel)

theorem sheet_k16_n05_040 (hf : FiniteKK 16 4) {D_k16_n05_040 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_040)
    (hasc : D_k16_n05_040 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_040, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_040)).det = (-3416388477120000000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_040) ∩ D_k16_n05_040) ≤ (327732710:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_040 300000 z_k16_n05_040 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_040 i)) = some 19489662594170612679435593371560000000000000000000000000000 := by
    rw [←height_k16_n05_040]
    exact evaluate_k16_n05_040
  have htracks : tracks 16 D_k16_n05_040 (scaleRows 300000 z_k16_n05_040) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_040 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k16_n05_040) (D := D_k16_n05_040)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_040 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 19489662594170612679435593371560000000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_040 i)) (Z := z_k16_n05_040) (D := D_k16_n05_040) (t := plan_k16_n05_040)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_040 htracks
  exact hp.trans (price_k16_n05_040 hdet)

#print axioms rows_k16_n05_040

#print axioms normalized_k16_n05_040

#print axioms height_k16_n05_040

#print axioms evaluate_k16_n05_040

#print axioms chopped_k16_n05_040

#print axioms price_k16_n05_040

#print axioms sheet_k16_n05_040

def z_k16_n05_041 : intRows 5 := ![![60000,60000,60000,60000,60000],![56400,56400,62400,62400,62400],![58400,58400,58400,62400,62400],![53574,60813,60813,62400,62400],![53574,61342,61342,61342,62400]]

def a_k16_n05_041 : digs 5 := ![6142500000000000,6142500000000000,6142500000000000,6142500000000000,6142500000000000]

def plan_k16_n05_041 : MidPlan 5 3 := (.node 0 3 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k16_n05_041 : ∀ i, ∑ j, z_k16_n05_041 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_041 : normalized (scaleRows 300000 z_k16_n05_041) :=
  normalized_of_rows (by decide) rows_k16_n05_041

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_041 : a_k16_n05_041 = fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_041 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_041 : wideNumer (10^18) plan_k16_n05_041 300000 z_k16_n05_041 a_k16_n05_041 = some 19465890745037801084991993779265600000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_041 : Chopped (scaleRows 300000 z_k16_n05_041) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_041 i))) ((19465890745037801084991993779265600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_041]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_041

theorem price_k16_n05_041 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_041)).det = (11028761280000000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_041) * (normVol 4 * ((19465890745037801084991993779265600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (1056693989:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_041 hdet (by decide +kernel)

theorem sheet_k16_n05_041 (hf : FiniteKK 16 4) {D_k16_n05_041 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_041)
    (hasc : D_k16_n05_041 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_041, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_041)).det = (11028761280000000000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_041) ∩ D_k16_n05_041) ≤ (1056693989:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_041 300000 z_k16_n05_041 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_041 i)) = some 19465890745037801084991993779265600000000000000000000000000 := by
    rw [←height_k16_n05_041]
    exact evaluate_k16_n05_041
  have htracks : tracks 16 D_k16_n05_041 (scaleRows 300000 z_k16_n05_041) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_041 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k16_n05_041) (D := D_k16_n05_041)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_041 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 19465890745037801084991993779265600000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 300000 (z_k16_n05_041 i)) (Z := z_k16_n05_041) (D := D_k16_n05_041) (t := plan_k16_n05_041)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_041 htracks
  exact hp.trans (price_k16_n05_041 hdet)

#print axioms rows_k16_n05_041

#print axioms normalized_k16_n05_041

#print axioms height_k16_n05_041

#print axioms evaluate_k16_n05_041

#print axioms chopped_k16_n05_041

#print axioms price_k16_n05_041

#print axioms sheet_k16_n05_041

def z_k16_n05_042 : intRows 5 := ![![30000,30000,30000,30000,30000],![28200,28200,31200,31200,31200],![29200,29200,29200,31200,31200],![29700,29700,29700,29700,31200],![26787,30671,30671,30671,31200]]

def a_k16_n05_042 : digs 5 := ![3071250000000000,3071250000000000,3071250000000000,3071250000000000,3071250000000000]

def plan_k16_n05_042 : MidPlan 5 3 := (.node 0 4 (.node 3 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k16_n05_042 : ∀ i, ∑ j, z_k16_n05_042 i j = 150000 := by
  decide +kernel

theorem normalized_k16_n05_042 : normalized (scaleRows 150000 z_k16_n05_042) :=
  normalized_of_rows (by decide) rows_k16_n05_042

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_042 : a_k16_n05_042 = fun i => ExtD.bitHeight 16 18290559 0 0 150000 (z_k16_n05_042 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_042 : wideNumer (10^18) plan_k16_n05_042 150000 z_k16_n05_042 a_k16_n05_042 = some 4860142600365095733307743732570600000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_042 : Chopped (scaleRows 150000 z_k16_n05_042) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 150000 (z_k16_n05_042 i))) ((4860142600365095733307743732570600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k16_n05_042]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_042

theorem price_k16_n05_042 (hdet : (fullMatrix (scaleRows 150000 z_k16_n05_042)).det = (-1048680000000000000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k16_n05_042) * (normVol 4 * ((4860142600365095733307743732570600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (3211073052:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_042 hdet (by decide +kernel)

theorem sheet_k16_n05_042 (hf : FiniteKK 16 4) {D_k16_n05_042 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_042)
    (hasc : D_k16_n05_042 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_042, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 150000 z_k16_n05_042)).det = (-1048680000000000000:ℤ) / (150000^5:ℤ)) :
    sheet 16 (shell (scaleRows 150000 z_k16_n05_042) ∩ D_k16_n05_042) ≤ (3211073052:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_042 150000 z_k16_n05_042 (fun i => ExtD.bitHeight 16 18290559 0 0 150000 (z_k16_n05_042 i)) = some 4860142600365095733307743732570600000000000000000000000000 := by
    rw [←height_k16_n05_042]
    exact evaluate_k16_n05_042
  have htracks : tracks 16 D_k16_n05_042 (scaleRows 150000 z_k16_n05_042) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 16 18290559 0 0 150000 (z_k16_n05_042 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 0) (r := 0)
      (P := ExtD.parents5_3) (d := 150000) (Z := z_k16_n05_042) (D := D_k16_n05_042)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_042 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 4860142600365095733307743732570600000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 0 0 150000 (z_k16_n05_042 i)) (Z := z_k16_n05_042) (D := D_k16_n05_042) (t := plan_k16_n05_042)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_042 htracks
  exact hp.trans (price_k16_n05_042 hdet)

#print axioms rows_k16_n05_042

#print axioms normalized_k16_n05_042

#print axioms height_k16_n05_042

#print axioms evaluate_k16_n05_042

#print axioms chopped_k16_n05_042

#print axioms price_k16_n05_042

#print axioms sheet_k16_n05_042

def z_k16_n05_043 : intRows 5 := ![![1108,2223,2223,2223,2223],![1680,2080,2080,2080,2080],![1394,2080,2080,2223,2223],![1394,2080,2080,2080,2366],![1251,2080,2223,2223,2223]]

def a_k16_n05_043 : digs 5 := ![58950000000000,58950000000000,58950000000000,58950000000000,58950000000000]

def plan_k16_n05_043 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 3 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k16_n05_043 : ∀ i, ∑ j, z_k16_n05_043 i j = 10000 := by
  decide +kernel

theorem normalized_k16_n05_043 : normalized (scaleRows 10000 z_k16_n05_043) :=
  normalized_of_rows (by decide) rows_k16_n05_043

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_043 : a_k16_n05_043 = fun i => ExtD.bitHeight 16 18290559 1 0 10000 (z_k16_n05_043 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_043 : wideNumer (10^18) plan_k16_n05_043 10000 z_k16_n05_043 a_k16_n05_043 = some 2984582812167406946827231939281600000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_043 : Chopped (scaleRows 10000 z_k16_n05_043) (scaleVec 60000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 10000 (z_k16_n05_043 i))) ((2984582812167406946827231939281600000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 60000000000000) := by
  rw [←height_k16_n05_043]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_043

theorem price_k16_n05_043 (hdet : (fullMatrix (scaleRows 10000 z_k16_n05_043)).det = (-8363232020000:ℤ) / (10000^5:ℤ)) :
    jac (scaleRows 10000 z_k16_n05_043) * (normVol 4 * ((2984582812167406946827231939281600000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 60000000000000)) ≤
      (2686920279:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_043 hdet (by decide +kernel)

theorem sheet_k16_n05_043 (hf : FiniteKK 16 4) {D_k16_n05_043 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_043)
    (hasc : D_k16_n05_043 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_043, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 10000 z_k16_n05_043)).det = (-8363232020000:ℤ) / (10000^5:ℤ)) :
    sheet 16 (shell (scaleRows 10000 z_k16_n05_043) ∩ D_k16_n05_043) ≤ (2686920279:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_043 10000 z_k16_n05_043 (fun i => ExtD.bitHeight 16 18290559 1 0 10000 (z_k16_n05_043 i)) = some 2984582812167406946827231939281600000000000000000000000 := by
    rw [←height_k16_n05_043]
    exact evaluate_k16_n05_043
  have htracks : tracks 16 D_k16_n05_043 (scaleRows 10000 z_k16_n05_043) (scaleVec 60000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 10000 (z_k16_n05_043 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 10000) (Z := z_k16_n05_043) (D := D_k16_n05_043)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_043 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 10000) (e := 60000000000000)
    (c := 2984582812167406946827231939281600000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 10000 (z_k16_n05_043 i)) (Z := z_k16_n05_043) (D := D_k16_n05_043) (t := plan_k16_n05_043)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_043 htracks
  exact hp.trans (price_k16_n05_043 hdet)

#print axioms rows_k16_n05_043

#print axioms normalized_k16_n05_043

#print axioms height_k16_n05_043

#print axioms evaluate_k16_n05_043

#print axioms chopped_k16_n05_043

#print axioms price_k16_n05_043

#print axioms sheet_k16_n05_043

def z_k16_n05_044 : intRows 5 := ![![8929,8929,10714,10714,10714],![8400,10400,10400,10400,10400],![6970,10400,10400,11115,11115],![6970,10400,10400,10400,11830],![6255,10400,11115,11115,11115]]

def a_k16_n05_044 : digs 5 := ![294750000000000,294750000000000,294750000000000,294750000000000,294750000000000]

def plan_k16_n05_044 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k16_n05_044 : ∀ i, ∑ j, z_k16_n05_044 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n05_044 : normalized (scaleRows 50000 z_k16_n05_044) :=
  normalized_of_rows (by decide) rows_k16_n05_044

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_044 : a_k16_n05_044 = fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_044 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_044 : wideNumer (10^18) plan_k16_n05_044 50000 z_k16_n05_044 a_k16_n05_044 = some 64645668032759620804834419394728000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_044 : Chopped (scaleRows 50000 z_k16_n05_044) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_044 i))) ((64645668032759620804834419394728000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k16_n05_044]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_044

theorem price_k16_n05_044 (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_044)).det = (53768856212500000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k16_n05_044) * (normVol 4 * ((64645668032759620804834419394728000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (4789356853:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_044 hdet (by decide +kernel)

theorem sheet_k16_n05_044 (hf : FiniteKK 16 4) {D_k16_n05_044 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_044)
    (hasc : D_k16_n05_044 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_044, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_044)).det = (53768856212500000:ℤ) / (50000^5:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n05_044) ∩ D_k16_n05_044) ≤ (4789356853:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_044 50000 z_k16_n05_044 (fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_044 i)) = some 64645668032759620804834419394728000000000000000000000000 := by
    rw [←height_k16_n05_044]
    exact evaluate_k16_n05_044
  have htracks : tracks 16 D_k16_n05_044 (scaleRows 50000 z_k16_n05_044) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_044 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k16_n05_044) (D := D_k16_n05_044)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_044 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 64645668032759620804834419394728000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_044 i)) (Z := z_k16_n05_044) (D := D_k16_n05_044) (t := plan_k16_n05_044)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_044 htracks
  exact hp.trans (price_k16_n05_044 hdet)

#print axioms rows_k16_n05_044

#print axioms normalized_k16_n05_044

#print axioms height_k16_n05_044

#print axioms evaluate_k16_n05_044

#print axioms chopped_k16_n05_044

#print axioms price_k16_n05_044

#print axioms sheet_k16_n05_044

def z_k16_n05_045 : intRows 5 := ![![8929,8929,10714,10714,10714],![7726,8929,11115,11115,11115],![6970,10400,10400,11115,11115],![6970,10400,10400,10400,11830],![6255,10400,11115,11115,11115]]

def a_k16_n05_045 : digs 5 := ![294750000000000,294750000000000,294750000000000,294750000000000,294750000000000]

def plan_k16_n05_045 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k16_n05_045 : ∀ i, ∑ j, z_k16_n05_045 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n05_045 : normalized (scaleRows 50000 z_k16_n05_045) :=
  normalized_of_rows (by decide) rows_k16_n05_045

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_045 : a_k16_n05_045 = fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_045 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_045 : wideNumer (10^18) plan_k16_n05_045 50000 z_k16_n05_045 a_k16_n05_045 = some 73093458424787405846235632160936000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_045 : Chopped (scaleRows 50000 z_k16_n05_045) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_045 i))) ((73093458424787405846235632160936000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k16_n05_045]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_045

theorem price_k16_n05_045 (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_045)).det = (-30155680197500000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k16_n05_045) * (normVol 4 * ((73093458424787405846235632160936000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (3037068669:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_045 hdet (by decide +kernel)

theorem sheet_k16_n05_045 (hf : FiniteKK 16 4) {D_k16_n05_045 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_045)
    (hasc : D_k16_n05_045 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_045, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_045)).det = (-30155680197500000:ℤ) / (50000^5:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n05_045) ∩ D_k16_n05_045) ≤ (3037068669:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_045 50000 z_k16_n05_045 (fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_045 i)) = some 73093458424787405846235632160936000000000000000000000000 := by
    rw [←height_k16_n05_045]
    exact evaluate_k16_n05_045
  have htracks : tracks 16 D_k16_n05_045 (scaleRows 50000 z_k16_n05_045) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_045 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k16_n05_045) (D := D_k16_n05_045)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_045 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 73093458424787405846235632160936000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_045 i)) (Z := z_k16_n05_045) (D := D_k16_n05_045) (t := plan_k16_n05_045)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_045 htracks
  exact hp.trans (price_k16_n05_045 hdet)

#print axioms rows_k16_n05_045

#print axioms normalized_k16_n05_045

#print axioms height_k16_n05_045

#print axioms evaluate_k16_n05_045

#print axioms chopped_k16_n05_045

#print axioms price_k16_n05_045

#print axioms sheet_k16_n05_045

def z_k16_n05_046 : intRows 5 := ![![8929,8929,10714,10714,10714],![7726,8929,11115,11115,11115],![6970,10400,10400,11115,11115],![6970,10400,10400,10400,11830],![8441,8929,10400,10400,11830]]

def a_k16_n05_046 : digs 5 := ![294750000000000,294750000000000,294750000000000,294750000000000,294750000000000]

def plan_k16_n05_046 : MidPlan 5 3 := (.node 0 3 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k16_n05_046 : ∀ i, ∑ j, z_k16_n05_046 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n05_046 : normalized (scaleRows 50000 z_k16_n05_046) :=
  normalized_of_rows (by decide) rows_k16_n05_046

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_046 : a_k16_n05_046 = fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_046 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_046 : wideNumer (10^18) plan_k16_n05_046 50000 z_k16_n05_046 a_k16_n05_046 = some 69160985450665201906803002227824000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_046 : Chopped (scaleRows 50000 z_k16_n05_046) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_046 i))) ((69160985450665201906803002227824000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k16_n05_046]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_046

theorem price_k16_n05_046 (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_046)).det = (30155680197500000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k16_n05_046) * (normVol 4 * ((69160985450665201906803002227824000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (2873672508:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_046 hdet (by decide +kernel)

theorem sheet_k16_n05_046 (hf : FiniteKK 16 4) {D_k16_n05_046 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_046)
    (hasc : D_k16_n05_046 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_046, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_046)).det = (30155680197500000:ℤ) / (50000^5:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n05_046) ∩ D_k16_n05_046) ≤ (2873672508:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_046 50000 z_k16_n05_046 (fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_046 i)) = some 69160985450665201906803002227824000000000000000000000000 := by
    rw [←height_k16_n05_046]
    exact evaluate_k16_n05_046
  have htracks : tracks 16 D_k16_n05_046 (scaleRows 50000 z_k16_n05_046) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_046 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k16_n05_046) (D := D_k16_n05_046)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_046 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 69160985450665201906803002227824000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_046 i)) (Z := z_k16_n05_046) (D := D_k16_n05_046) (t := plan_k16_n05_046)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_046 htracks
  exact hp.trans (price_k16_n05_046 hdet)

#print axioms rows_k16_n05_046

#print axioms normalized_k16_n05_046

#print axioms height_k16_n05_046

#print axioms evaluate_k16_n05_046

#print axioms chopped_k16_n05_046

#print axioms price_k16_n05_046

#print axioms sheet_k16_n05_046

def z_k16_n05_047 : intRows 5 := ![![8929,8929,10714,10714,10714],![7726,8929,11115,11115,11115],![6970,10400,10400,11115,11115],![8441,8929,10400,11115,11115],![8441,8929,10400,10400,11830]]

def a_k16_n05_047 : digs 5 := ![294750000000000,294750000000000,294750000000000,294750000000000,294750000000000]

def plan_k16_n05_047 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k16_n05_047 : ∀ i, ∑ j, z_k16_n05_047 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n05_047 : normalized (scaleRows 50000 z_k16_n05_047) :=
  normalized_of_rows (by decide) rows_k16_n05_047

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_047 : a_k16_n05_047 = fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_047 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_047 : wideNumer (10^18) plan_k16_n05_047 50000 z_k16_n05_047 a_k16_n05_047 = some 68568633956837973572190900053136000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_047 : Chopped (scaleRows 50000 z_k16_n05_047) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_047 i))) ((68568633956837973572190900053136000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k16_n05_047]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_047

theorem price_k16_n05_047 (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_047)).det = (-30155680197500000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k16_n05_047) * (normVol 4 * ((68568633956837973572190900053136000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (2849060016:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_047 hdet (by decide +kernel)

theorem sheet_k16_n05_047 (hf : FiniteKK 16 4) {D_k16_n05_047 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_047)
    (hasc : D_k16_n05_047 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_047, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_047)).det = (-30155680197500000:ℤ) / (50000^5:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n05_047) ∩ D_k16_n05_047) ≤ (2849060016:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_047 50000 z_k16_n05_047 (fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_047 i)) = some 68568633956837973572190900053136000000000000000000000000 := by
    rw [←height_k16_n05_047]
    exact evaluate_k16_n05_047
  have htracks : tracks 16 D_k16_n05_047 (scaleRows 50000 z_k16_n05_047) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_047 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k16_n05_047) (D := D_k16_n05_047)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_047 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 68568633956837973572190900053136000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_047 i)) (Z := z_k16_n05_047) (D := D_k16_n05_047) (t := plan_k16_n05_047)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_047 htracks
  exact hp.trans (price_k16_n05_047 hdet)

#print axioms rows_k16_n05_047

#print axioms normalized_k16_n05_047

#print axioms height_k16_n05_047

#print axioms evaluate_k16_n05_047

#print axioms chopped_k16_n05_047

#print axioms price_k16_n05_047

#print axioms sheet_k16_n05_047

def z_k16_n05_048 : intRows 5 := ![![8929,8929,10714,10714,10714],![8400,10400,10400,10400,10400],![8929,9871,10400,10400,10400],![8929,8929,10400,10871,10871],![8929,8929,10400,10400,11342]]

def a_k16_n05_048 : digs 5 := ![294750000000000,294750000000000,294750000000000,294750000000000,294750000000000]

def plan_k16_n05_048 : MidPlan 5 3 := (.node 1 4 (.node 2 4 (.node 0 1 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k16_n05_048 : ∀ i, ∑ j, z_k16_n05_048 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n05_048 : normalized (scaleRows 50000 z_k16_n05_048) :=
  normalized_of_rows (by decide) rows_k16_n05_048

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_048 : a_k16_n05_048 = fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_048 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_048 : wideNumer (10^18) plan_k16_n05_048 50000 z_k16_n05_048 a_k16_n05_048 = some 52325613936636396896683083610656000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_048 : Chopped (scaleRows 50000 z_k16_n05_048) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_048 i))) ((52325613936636396896683083610656000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k16_n05_048]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_048

theorem price_k16_n05_048 (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_048)).det = (-3684912114600000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k16_n05_048) * (normVol 4 * ((52325613936636396896683083610656000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (265673624:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_048 hdet (by decide +kernel)

theorem sheet_k16_n05_048 (hf : FiniteKK 16 4) {D_k16_n05_048 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_048)
    (hasc : D_k16_n05_048 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_048, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_048)).det = (-3684912114600000:ℤ) / (50000^5:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n05_048) ∩ D_k16_n05_048) ≤ (265673624:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_048 50000 z_k16_n05_048 (fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_048 i)) = some 52325613936636396896683083610656000000000000000000000000 := by
    rw [←height_k16_n05_048]
    exact evaluate_k16_n05_048
  have htracks : tracks 16 D_k16_n05_048 (scaleRows 50000 z_k16_n05_048) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_048 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k16_n05_048) (D := D_k16_n05_048)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_048 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 52325613936636396896683083610656000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_048 i)) (Z := z_k16_n05_048) (D := D_k16_n05_048) (t := plan_k16_n05_048)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_048 htracks
  exact hp.trans (price_k16_n05_048 hdet)

#print axioms rows_k16_n05_048

#print axioms normalized_k16_n05_048

#print axioms height_k16_n05_048

#print axioms evaluate_k16_n05_048

#print axioms chopped_k16_n05_048

#print axioms price_k16_n05_048

#print axioms sheet_k16_n05_048

def z_k16_n05_049 : intRows 5 := ![![8929,8929,10714,10714,10714],![8400,10400,10400,10400,10400],![6970,10400,10400,11115,11115],![6970,10400,10400,10400,11830],![8441,8929,10400,10400,11830]]

def a_k16_n05_049 : digs 5 := ![294750000000000,294750000000000,294750000000000,294750000000000,294750000000000]

def plan_k16_n05_049 : MidPlan 5 3 := (.node 0 3 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k16_n05_049 : ∀ i, ∑ j, z_k16_n05_049 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n05_049 : normalized (scaleRows 50000 z_k16_n05_049) :=
  normalized_of_rows (by decide) rows_k16_n05_049

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_049 : a_k16_n05_049 = fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_049 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_049 : wideNumer (10^18) plan_k16_n05_049 50000 z_k16_n05_049 a_k16_n05_049 = some 61231489315196241279322677970944000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_049 : Chopped (scaleRows 50000 z_k16_n05_049) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_049 i))) ((61231489315196241279322677970944000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k16_n05_049]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_049

theorem price_k16_n05_049 (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_049)).det = (-23613176015000000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k16_n05_049) * (normVol 4 * ((61231489315196241279322677970944000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (1992214968:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_049 hdet (by decide +kernel)

theorem sheet_k16_n05_049 (hf : FiniteKK 16 4) {D_k16_n05_049 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_049)
    (hasc : D_k16_n05_049 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_049, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_049)).det = (-23613176015000000:ℤ) / (50000^5:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n05_049) ∩ D_k16_n05_049) ≤ (1992214968:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_049 50000 z_k16_n05_049 (fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_049 i)) = some 61231489315196241279322677970944000000000000000000000000 := by
    rw [←height_k16_n05_049]
    exact evaluate_k16_n05_049
  have htracks : tracks 16 D_k16_n05_049 (scaleRows 50000 z_k16_n05_049) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_049 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k16_n05_049) (D := D_k16_n05_049)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_049 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 61231489315196241279322677970944000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_049 i)) (Z := z_k16_n05_049) (D := D_k16_n05_049) (t := plan_k16_n05_049)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_049 htracks
  exact hp.trans (price_k16_n05_049 hdet)

#print axioms rows_k16_n05_049

#print axioms normalized_k16_n05_049

#print axioms height_k16_n05_049

#print axioms evaluate_k16_n05_049

#print axioms chopped_k16_n05_049

#print axioms price_k16_n05_049

#print axioms sheet_k16_n05_049

def z_k16_n05_050 : intRows 5 := ![![8929,8929,10714,10714,10714],![8400,10400,10400,10400,10400],![6970,10400,10400,11115,11115],![8441,8929,10400,11115,11115],![8441,8929,10400,10400,11830]]

def a_k16_n05_050 : digs 5 := ![294750000000000,294750000000000,294750000000000,294750000000000,294750000000000]

def plan_k16_n05_050 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)))

theorem rows_k16_n05_050 : ∀ i, ∑ j, z_k16_n05_050 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n05_050 : normalized (scaleRows 50000 z_k16_n05_050) :=
  normalized_of_rows (by decide) rows_k16_n05_050

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_050 : a_k16_n05_050 = fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_050 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_050 : wideNumer (10^18) plan_k16_n05_050 50000 z_k16_n05_050 a_k16_n05_050 = some 60622895620176604562618618228640000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_050 : Chopped (scaleRows 50000 z_k16_n05_050) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_050 i))) ((60622895620176604562618618228640000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k16_n05_050]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_050

theorem price_k16_n05_050 (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_050)).det = (23613176015000000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k16_n05_050) * (normVol 4 * ((60622895620176604562618618228640000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (1972413891:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_050 hdet (by decide +kernel)

theorem sheet_k16_n05_050 (hf : FiniteKK 16 4) {D_k16_n05_050 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_050)
    (hasc : D_k16_n05_050 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_050, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_050)).det = (23613176015000000:ℤ) / (50000^5:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n05_050) ∩ D_k16_n05_050) ≤ (1972413891:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_050 50000 z_k16_n05_050 (fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_050 i)) = some 60622895620176604562618618228640000000000000000000000000 := by
    rw [←height_k16_n05_050]
    exact evaluate_k16_n05_050
  have htracks : tracks 16 D_k16_n05_050 (scaleRows 50000 z_k16_n05_050) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_050 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k16_n05_050) (D := D_k16_n05_050)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_050 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 60622895620176604562618618228640000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_050 i)) (Z := z_k16_n05_050) (D := D_k16_n05_050) (t := plan_k16_n05_050)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_050 htracks
  exact hp.trans (price_k16_n05_050 hdet)

#print axioms rows_k16_n05_050

#print axioms normalized_k16_n05_050

#print axioms height_k16_n05_050

#print axioms evaluate_k16_n05_050

#print axioms chopped_k16_n05_050

#print axioms price_k16_n05_050

#print axioms sheet_k16_n05_050

def z_k16_n05_051 : intRows 5 := ![![8929,8929,10714,10714,10714],![8400,10400,10400,10400,10400],![8929,8929,10400,10871,10871],![8441,8929,10400,11115,11115],![8441,8929,10400,10400,11830]]

def a_k16_n05_051 : digs 5 := ![294750000000000,294750000000000,294750000000000,294750000000000,294750000000000]

def plan_k16_n05_051 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 1 3 (.node 0 4 .leaf .leaf) (.node 1 2 .leaf .leaf)))

theorem rows_k16_n05_051 : ∀ i, ∑ j, z_k16_n05_051 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n05_051 : normalized (scaleRows 50000 z_k16_n05_051) :=
  normalized_of_rows (by decide) rows_k16_n05_051

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_051 : a_k16_n05_051 = fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_051 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_051 : wideNumer (10^18) plan_k16_n05_051 50000 z_k16_n05_051 a_k16_n05_051 = some 58302189718787688679706932689192000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_051 : Chopped (scaleRows 50000 z_k16_n05_051) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_051 i))) ((58302189718787688679706932689192000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k16_n05_051]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_051

theorem price_k16_n05_051 (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_051)).det = (-8058202724000000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k16_n05_051) * (normVol 4 * ((58302189718787688679706932689192000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (647336398:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_051 hdet (by decide +kernel)

theorem sheet_k16_n05_051 (hf : FiniteKK 16 4) {D_k16_n05_051 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_051)
    (hasc : D_k16_n05_051 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_051, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_051)).det = (-8058202724000000:ℤ) / (50000^5:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n05_051) ∩ D_k16_n05_051) ≤ (647336398:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_051 50000 z_k16_n05_051 (fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_051 i)) = some 58302189718787688679706932689192000000000000000000000000 := by
    rw [←height_k16_n05_051]
    exact evaluate_k16_n05_051
  have htracks : tracks 16 D_k16_n05_051 (scaleRows 50000 z_k16_n05_051) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_051 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k16_n05_051) (D := D_k16_n05_051)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_051 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 58302189718787688679706932689192000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_051 i)) (Z := z_k16_n05_051) (D := D_k16_n05_051) (t := plan_k16_n05_051)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_051 htracks
  exact hp.trans (price_k16_n05_051 hdet)

#print axioms rows_k16_n05_051

#print axioms normalized_k16_n05_051

#print axioms height_k16_n05_051

#print axioms evaluate_k16_n05_051

#print axioms chopped_k16_n05_051

#print axioms price_k16_n05_051

#print axioms sheet_k16_n05_051

def z_k16_n05_052 : intRows 5 := ![![8929,8929,10714,10714,10714],![8400,10400,10400,10400,10400],![8929,8929,10400,10871,10871],![8929,8929,10400,10400,11342],![8441,8929,10400,10400,11830]]

def a_k16_n05_052 : digs 5 := ![294750000000000,294750000000000,294750000000000,294750000000000,294750000000000]

def plan_k16_n05_052 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 1 3 (.node 0 4 .leaf .leaf) (.node 1 2 .leaf .leaf)))

theorem rows_k16_n05_052 : ∀ i, ∑ j, z_k16_n05_052 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n05_052 : normalized (scaleRows 50000 z_k16_n05_052) :=
  normalized_of_rows (by decide) rows_k16_n05_052

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_052 : a_k16_n05_052 = fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_052 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_052 : wideNumer (10^18) plan_k16_n05_052 50000 z_k16_n05_052 a_k16_n05_052 = some 56603133499719789101457641293704000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_052 : Chopped (scaleRows 50000 z_k16_n05_052) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_052 i))) ((56603133499719789101457641293704000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k16_n05_052]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_052

theorem price_k16_n05_052 (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_052)).det = (5308270605600000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k16_n05_052) * (normVol 4 * ((56603133499719789101457641293704000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (414000152:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_052 hdet (by decide +kernel)

theorem sheet_k16_n05_052 (hf : FiniteKK 16 4) {D_k16_n05_052 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_052)
    (hasc : D_k16_n05_052 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_052, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_052)).det = (5308270605600000:ℤ) / (50000^5:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n05_052) ∩ D_k16_n05_052) ≤ (414000152:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_052 50000 z_k16_n05_052 (fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_052 i)) = some 56603133499719789101457641293704000000000000000000000000 := by
    rw [←height_k16_n05_052]
    exact evaluate_k16_n05_052
  have htracks : tracks 16 D_k16_n05_052 (scaleRows 50000 z_k16_n05_052) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_052 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k16_n05_052) (D := D_k16_n05_052)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_052 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 56603133499719789101457641293704000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 50000 (z_k16_n05_052 i)) (Z := z_k16_n05_052) (D := D_k16_n05_052) (t := plan_k16_n05_052)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_052 htracks
  exact hp.trans (price_k16_n05_052 hdet)

#print axioms rows_k16_n05_052

#print axioms normalized_k16_n05_052

#print axioms height_k16_n05_052

#print axioms evaluate_k16_n05_052

#print axioms chopped_k16_n05_052

#print axioms price_k16_n05_052

#print axioms sheet_k16_n05_052

def z_k16_n05_053 : intRows 5 := ![![17858,18841,18841,22230,22230],![16800,20800,20800,20800,20800],![17858,19742,20800,20800,20800],![17858,17858,20800,21742,21742],![17858,17858,20800,20800,22684]]

def a_k16_n05_053 : digs 5 := ![589500000000000,589500000000000,589500000000000,589500000000000,589500000000000]

def plan_k16_n05_053 : MidPlan 5 3 := (.node 1 4 (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k16_n05_053 : ∀ i, ∑ j, z_k16_n05_053 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_053 : normalized (scaleRows 100000 z_k16_n05_053) :=
  normalized_of_rows (by decide) rows_k16_n05_053

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_053 : a_k16_n05_053 = fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_053 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_053 : wideNumer (10^18) plan_k16_n05_053 100000 z_k16_n05_053 a_k16_n05_053 = some 215062567184058180965463839465376000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_053 : Chopped (scaleRows 100000 z_k16_n05_053) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_053 i))) ((215062567184058180965463839465376000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_053]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_053

theorem price_k16_n05_053 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_053)).det = (367834029681600000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_053) * (normVol 4 * ((215062567184058180965463839465376000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (851557018:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_053 hdet (by decide +kernel)

theorem sheet_k16_n05_053 (hf : FiniteKK 16 4) {D_k16_n05_053 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_053)
    (hasc : D_k16_n05_053 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_053, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_053)).det = (367834029681600000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_053) ∩ D_k16_n05_053) ≤ (851557018:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_053 100000 z_k16_n05_053 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_053 i)) = some 215062567184058180965463839465376000000000000000000000000 := by
    rw [←height_k16_n05_053]
    exact evaluate_k16_n05_053
  have htracks : tracks 16 D_k16_n05_053 (scaleRows 100000 z_k16_n05_053) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_053 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k16_n05_053) (D := D_k16_n05_053)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_053 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 215062567184058180965463839465376000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_053 i)) (Z := z_k16_n05_053) (D := D_k16_n05_053) (t := plan_k16_n05_053)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_053 htracks
  exact hp.trans (price_k16_n05_053 hdet)

#print axioms rows_k16_n05_053

#print axioms normalized_k16_n05_053

#print axioms height_k16_n05_053

#print axioms evaluate_k16_n05_053

#print axioms chopped_k16_n05_053

#print axioms price_k16_n05_053

#print axioms sheet_k16_n05_053

def z_k16_n05_054 : intRows 5 := ![![17858,18841,18841,22230,22230],![16800,20800,20800,20800,20800],![13940,20800,20800,22230,22230],![13940,20800,20800,20800,23660],![16882,17858,20800,20800,23660]]

def a_k16_n05_054 : digs 5 := ![589500000000000,589500000000000,589500000000000,589500000000000,589500000000000]

def plan_k16_n05_054 : MidPlan 5 3 := (.node 0 3 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k16_n05_054 : ∀ i, ∑ j, z_k16_n05_054 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_054 : normalized (scaleRows 100000 z_k16_n05_054) :=
  normalized_of_rows (by decide) rows_k16_n05_054

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_054 : a_k16_n05_054 = fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_054 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_054 : wideNumer (10^18) plan_k16_n05_054 100000 z_k16_n05_054 a_k16_n05_054 = some 252039963480075124677964385877888000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_054 : Chopped (scaleRows 100000 z_k16_n05_054) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_054 i))) ((252039963480075124677964385877888000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_054]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_054

theorem price_k16_n05_054 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_054)).det = (2357106334440000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_054) * (normVol 4 * ((252039963480075124677964385877888000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (6395074156:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_054 hdet (by decide +kernel)

theorem sheet_k16_n05_054 (hf : FiniteKK 16 4) {D_k16_n05_054 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_054)
    (hasc : D_k16_n05_054 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_054, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_054)).det = (2357106334440000000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_054) ∩ D_k16_n05_054) ≤ (6395074156:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_054 100000 z_k16_n05_054 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_054 i)) = some 252039963480075124677964385877888000000000000000000000000 := by
    rw [←height_k16_n05_054]
    exact evaluate_k16_n05_054
  have htracks : tracks 16 D_k16_n05_054 (scaleRows 100000 z_k16_n05_054) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_054 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k16_n05_054) (D := D_k16_n05_054)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_054 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 252039963480075124677964385877888000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_054 i)) (Z := z_k16_n05_054) (D := D_k16_n05_054) (t := plan_k16_n05_054)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_054 htracks
  exact hp.trans (price_k16_n05_054 hdet)

#print axioms rows_k16_n05_054

#print axioms normalized_k16_n05_054

#print axioms height_k16_n05_054

#print axioms evaluate_k16_n05_054

#print axioms chopped_k16_n05_054

#print axioms price_k16_n05_054

#print axioms sheet_k16_n05_054

def z_k16_n05_055 : intRows 5 := ![![17858,18841,18841,22230,22230],![16800,20800,20800,20800,20800],![13940,20800,20800,22230,22230],![16882,17858,20800,22230,22230],![16882,17858,20800,20800,23660]]

def a_k16_n05_055 : digs 5 := ![589500000000000,589500000000000,589500000000000,589500000000000,589500000000000]

def plan_k16_n05_055 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k16_n05_055 : ∀ i, ∑ j, z_k16_n05_055 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_055 : normalized (scaleRows 100000 z_k16_n05_055) :=
  normalized_of_rows (by decide) rows_k16_n05_055

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_055 : a_k16_n05_055 = fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_055 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_055 : wideNumer (10^18) plan_k16_n05_055 100000 z_k16_n05_055 a_k16_n05_055 = some 249483655899789310006708603510944000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_055 : Chopped (scaleRows 100000 z_k16_n05_055) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_055 i))) ((249483655899789310006708603510944000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_055]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_055

theorem price_k16_n05_055 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_055)).det = (-2357106334440000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_055) * (normVol 4 * ((249483655899789310006708603510944000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (6330212313:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_055 hdet (by decide +kernel)

theorem sheet_k16_n05_055 (hf : FiniteKK 16 4) {D_k16_n05_055 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_055)
    (hasc : D_k16_n05_055 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_055, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_055)).det = (-2357106334440000000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_055) ∩ D_k16_n05_055) ≤ (6330212313:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_055 100000 z_k16_n05_055 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_055 i)) = some 249483655899789310006708603510944000000000000000000000000 := by
    rw [←height_k16_n05_055]
    exact evaluate_k16_n05_055
  have htracks : tracks 16 D_k16_n05_055 (scaleRows 100000 z_k16_n05_055) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_055 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k16_n05_055) (D := D_k16_n05_055)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_055 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 249483655899789310006708603510944000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_055 i)) (Z := z_k16_n05_055) (D := D_k16_n05_055) (t := plan_k16_n05_055)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_055 htracks
  exact hp.trans (price_k16_n05_055 hdet)

#print axioms rows_k16_n05_055

#print axioms normalized_k16_n05_055

#print axioms height_k16_n05_055

#print axioms evaluate_k16_n05_055

#print axioms chopped_k16_n05_055

#print axioms price_k16_n05_055

#print axioms sheet_k16_n05_055

def z_k16_n05_056 : intRows 5 := ![![17858,18841,18841,22230,22230],![16800,20800,20800,20800,20800],![17858,17858,20800,21742,21742],![16882,17858,20800,22230,22230],![16882,17858,20800,20800,23660]]

def a_k16_n05_056 : digs 5 := ![589500000000000,589500000000000,589500000000000,589500000000000,589500000000000]

def plan_k16_n05_056 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k16_n05_056 : ∀ i, ∑ j, z_k16_n05_056 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_056 : normalized (scaleRows 100000 z_k16_n05_056) :=
  normalized_of_rows (by decide) rows_k16_n05_056

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_056 : a_k16_n05_056 = fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_056 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_056 : wideNumer (10^18) plan_k16_n05_056 100000 z_k16_n05_056 a_k16_n05_056 = some 239643867937376733714555482754720000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_056 : Chopped (scaleRows 100000 z_k16_n05_056) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_056 i))) ((239643867937376733714555482754720000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_056]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_056

theorem price_k16_n05_056 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_056)).det = (804383140704000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_056) * (normVol 4 * ((239643867937376733714555482754720000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (2075039088:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_056 hdet (by decide +kernel)

theorem sheet_k16_n05_056 (hf : FiniteKK 16 4) {D_k16_n05_056 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_056)
    (hasc : D_k16_n05_056 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_056, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_056)).det = (804383140704000000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_056) ∩ D_k16_n05_056) ≤ (2075039088:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_056 100000 z_k16_n05_056 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_056 i)) = some 239643867937376733714555482754720000000000000000000000000 := by
    rw [←height_k16_n05_056]
    exact evaluate_k16_n05_056
  have htracks : tracks 16 D_k16_n05_056 (scaleRows 100000 z_k16_n05_056) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_056 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k16_n05_056) (D := D_k16_n05_056)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_056 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 239643867937376733714555482754720000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_056 i)) (Z := z_k16_n05_056) (D := D_k16_n05_056) (t := plan_k16_n05_056)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_056 htracks
  exact hp.trans (price_k16_n05_056 hdet)

#print axioms rows_k16_n05_056

#print axioms normalized_k16_n05_056

#print axioms height_k16_n05_056

#print axioms evaluate_k16_n05_056

#print axioms chopped_k16_n05_056

#print axioms price_k16_n05_056

#print axioms sheet_k16_n05_056

def z_k16_n05_057 : intRows 5 := ![![17858,18841,18841,22230,22230],![16800,20800,20800,20800,20800],![17858,17858,20800,21742,21742],![17858,17858,20800,20800,22684],![16882,17858,20800,20800,23660]]

def a_k16_n05_057 : digs 5 := ![589500000000000,589500000000000,589500000000000,589500000000000,589500000000000]

def plan_k16_n05_057 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 1 3 (.node 0 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k16_n05_057 : ∀ i, ∑ j, z_k16_n05_057 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_057 : normalized (scaleRows 100000 z_k16_n05_057) :=
  normalized_of_rows (by decide) rows_k16_n05_057

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_057 : a_k16_n05_057 = fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_057 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_057 : wideNumer (10^18) plan_k16_n05_057 100000 z_k16_n05_057 a_k16_n05_057 = some 232834460474775661090409582457696000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_057 : Chopped (scaleRows 100000 z_k16_n05_057) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_057 i))) ((232834460474775661090409582457696000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_057]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_057

theorem price_k16_n05_057 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_057)).det = (-529880362617600000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_057) * (normVol 4 * ((232834460474775661090409582457696000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (1328073420:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_057 hdet (by decide +kernel)

theorem sheet_k16_n05_057 (hf : FiniteKK 16 4) {D_k16_n05_057 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_057)
    (hasc : D_k16_n05_057 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_057, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_057)).det = (-529880362617600000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_057) ∩ D_k16_n05_057) ≤ (1328073420:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_057 100000 z_k16_n05_057 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_057 i)) = some 232834460474775661090409582457696000000000000000000000000 := by
    rw [←height_k16_n05_057]
    exact evaluate_k16_n05_057
  have htracks : tracks 16 D_k16_n05_057 (scaleRows 100000 z_k16_n05_057) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_057 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k16_n05_057) (D := D_k16_n05_057)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_057 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 232834460474775661090409582457696000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_057 i)) (Z := z_k16_n05_057) (D := D_k16_n05_057) (t := plan_k16_n05_057)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_057 htracks
  exact hp.trans (price_k16_n05_057 hdet)

#print axioms rows_k16_n05_057

#print axioms normalized_k16_n05_057

#print axioms height_k16_n05_057

#print axioms evaluate_k16_n05_057

#print axioms chopped_k16_n05_057

#print axioms price_k16_n05_057

#print axioms sheet_k16_n05_057

def z_k16_n05_058 : intRows 5 := ![![17858,18841,18841,22230,22230],![17858,17858,19824,22230,22230],![17858,17858,20800,21742,21742],![16882,17858,20800,22230,22230],![16882,17858,20800,20800,23660]]

def a_k16_n05_058 : digs 5 := ![589500000000000,589500000000000,589500000000000,589500000000000,589500000000000]

def plan_k16_n05_058 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 3 (.node 2 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k16_n05_058 : ∀ i, ∑ j, z_k16_n05_058 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_058 : normalized (scaleRows 100000 z_k16_n05_058) :=
  normalized_of_rows (by decide) rows_k16_n05_058

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_058 : a_k16_n05_058 = fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_058 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_058 : wideNumer (10^18) plan_k16_n05_058 100000 z_k16_n05_058 a_k16_n05_058 = some 258587611054511517407573806579200000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_058 : Chopped (scaleRows 100000 z_k16_n05_058) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_058 i))) ((258587611054511517407573806579200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_058]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_058

theorem price_k16_n05_058 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_058)).det = (-133902655744000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_058) * (normVol 4 * ((258587611054511517407573806579200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (372729620:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_058 hdet (by decide +kernel)

theorem sheet_k16_n05_058 (hf : FiniteKK 16 4) {D_k16_n05_058 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_058)
    (hasc : D_k16_n05_058 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_058, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_058)).det = (-133902655744000000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_058) ∩ D_k16_n05_058) ≤ (372729620:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_058 100000 z_k16_n05_058 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_058 i)) = some 258587611054511517407573806579200000000000000000000000000 := by
    rw [←height_k16_n05_058]
    exact evaluate_k16_n05_058
  have htracks : tracks 16 D_k16_n05_058 (scaleRows 100000 z_k16_n05_058) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_058 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k16_n05_058) (D := D_k16_n05_058)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_058 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 258587611054511517407573806579200000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_058 i)) (Z := z_k16_n05_058) (D := D_k16_n05_058) (t := plan_k16_n05_058)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_058 htracks
  exact hp.trans (price_k16_n05_058 hdet)

#print axioms rows_k16_n05_058

#print axioms normalized_k16_n05_058

#print axioms height_k16_n05_058

#print axioms evaluate_k16_n05_058

#print axioms chopped_k16_n05_058

#print axioms price_k16_n05_058

#print axioms sheet_k16_n05_058

def z_k16_n05_059 : intRows 5 := ![![17858,18841,18841,22230,22230],![17858,17858,19824,22230,22230],![17858,17858,20800,21742,21742],![17858,17858,20800,20800,22684],![16882,17858,20800,20800,23660]]

def a_k16_n05_059 : digs 5 := ![589500000000000,589500000000000,589500000000000,589500000000000,589500000000000]

def plan_k16_n05_059 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k16_n05_059 : ∀ i, ∑ j, z_k16_n05_059 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_059 : normalized (scaleRows 100000 z_k16_n05_059) :=
  normalized_of_rows (by decide) rows_k16_n05_059

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_059 : a_k16_n05_059 = fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_059 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_059 : wideNumer (10^18) plan_k16_n05_059 100000 z_k16_n05_059 a_k16_n05_059 = some 251333926915294773904202278851456000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_059 : Chopped (scaleRows 100000 z_k16_n05_059) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_059 i))) ((251333926915294773904202278851456000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_059]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_059

theorem price_k16_n05_059 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_059)).det = (88207203993600000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_059) * (normVol 4 * ((251333926915294773904202278851456000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (238644910:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_059 hdet (by decide +kernel)

theorem sheet_k16_n05_059 (hf : FiniteKK 16 4) {D_k16_n05_059 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_059)
    (hasc : D_k16_n05_059 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_059, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_059)).det = (88207203993600000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_059) ∩ D_k16_n05_059) ≤ (238644910:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_059 100000 z_k16_n05_059 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_059 i)) = some 251333926915294773904202278851456000000000000000000000000 := by
    rw [←height_k16_n05_059]
    exact evaluate_k16_n05_059
  have htracks : tracks 16 D_k16_n05_059 (scaleRows 100000 z_k16_n05_059) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_059 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k16_n05_059) (D := D_k16_n05_059)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_059 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 251333926915294773904202278851456000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_059 i)) (Z := z_k16_n05_059) (D := D_k16_n05_059) (t := plan_k16_n05_059)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_059 htracks
  exact hp.trans (price_k16_n05_059 hdet)

#print axioms rows_k16_n05_059

#print axioms normalized_k16_n05_059

#print axioms height_k16_n05_059

#print axioms evaluate_k16_n05_059

#print axioms chopped_k16_n05_059

#print axioms price_k16_n05_059

#print axioms sheet_k16_n05_059

def z_k16_n05_060 : intRows 5 := ![![17858,18841,18841,22230,22230],![17858,17858,19824,22230,22230],![17858,17858,20800,20800,22684],![16882,17858,20800,20800,23660],![17858,17858,19824,20800,23660]]

def a_k16_n05_060 : digs 5 := ![589500000000000,589500000000000,589500000000000,589500000000000,589500000000000]

def plan_k16_n05_060 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 2 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k16_n05_060 : ∀ i, ∑ j, z_k16_n05_060 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_060 : normalized (scaleRows 100000 z_k16_n05_060) :=
  normalized_of_rows (by decide) rows_k16_n05_060

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_060 : a_k16_n05_060 = fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_060 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_060 : wideNumer (10^18) plan_k16_n05_060 100000 z_k16_n05_060 a_k16_n05_060 = some 258557291619475730782380673126752000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_060 : Chopped (scaleRows 100000 z_k16_n05_060) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_060 i))) ((258557291619475730782380673126752000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_060]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_060

theorem price_k16_n05_060 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_060)).det = (-133902655744000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_060) * (normVol 4 * ((258557291619475730782380673126752000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (372685918:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_060 hdet (by decide +kernel)

theorem sheet_k16_n05_060 (hf : FiniteKK 16 4) {D_k16_n05_060 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_060)
    (hasc : D_k16_n05_060 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_060, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_060)).det = (-133902655744000000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_060) ∩ D_k16_n05_060) ≤ (372685918:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_060 100000 z_k16_n05_060 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_060 i)) = some 258557291619475730782380673126752000000000000000000000000 := by
    rw [←height_k16_n05_060]
    exact evaluate_k16_n05_060
  have htracks : tracks 16 D_k16_n05_060 (scaleRows 100000 z_k16_n05_060) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_060 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k16_n05_060) (D := D_k16_n05_060)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_060 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 258557291619475730782380673126752000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_060 i)) (Z := z_k16_n05_060) (D := D_k16_n05_060) (t := plan_k16_n05_060)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_060 htracks
  exact hp.trans (price_k16_n05_060 hdet)

#print axioms rows_k16_n05_060

#print axioms normalized_k16_n05_060

#print axioms height_k16_n05_060

#print axioms evaluate_k16_n05_060

#print axioms chopped_k16_n05_060

#print axioms price_k16_n05_060

#print axioms sheet_k16_n05_060

def z_k16_n05_061 : intRows 5 := ![![17858,18841,18841,22230,22230],![16800,20800,20800,20800,20800],![17858,17858,20800,20800,22684],![16882,17858,20800,20800,23660],![17858,17858,19824,20800,23660]]

def a_k16_n05_061 : digs 5 := ![589500000000000,589500000000000,589500000000000,589500000000000,589500000000000]

def plan_k16_n05_061 : MidPlan 5 3 := (.node 1 4 (.node 0 3 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)))

theorem rows_k16_n05_061 : ∀ i, ∑ j, z_k16_n05_061 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_061 : normalized (scaleRows 100000 z_k16_n05_061) :=
  normalized_of_rows (by decide) rows_k16_n05_061

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_061 : a_k16_n05_061 = fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_061 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_061 : wideNumer (10^18) plan_k16_n05_061 100000 z_k16_n05_061 a_k16_n05_061 = some 239729066179641117421144748118432000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_061 : Chopped (scaleRows 100000 z_k16_n05_061) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_061 i))) ((239729066179641117421144748118432000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_061]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_061

theorem price_k16_n05_061 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_061)).det = (400754438656000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_061) * (normVol 4 * ((239729066179641117421144748118432000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (1034179767:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_061 hdet (by decide +kernel)

theorem sheet_k16_n05_061 (hf : FiniteKK 16 4) {D_k16_n05_061 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_061)
    (hasc : D_k16_n05_061 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_061, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_061)).det = (400754438656000000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_061) ∩ D_k16_n05_061) ≤ (1034179767:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_061 100000 z_k16_n05_061 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_061 i)) = some 239729066179641117421144748118432000000000000000000000000 := by
    rw [←height_k16_n05_061]
    exact evaluate_k16_n05_061
  have htracks : tracks 16 D_k16_n05_061 (scaleRows 100000 z_k16_n05_061) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_061 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k16_n05_061) (D := D_k16_n05_061)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_061 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 239729066179641117421144748118432000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_061 i)) (Z := z_k16_n05_061) (D := D_k16_n05_061) (t := plan_k16_n05_061)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_061 htracks
  exact hp.trans (price_k16_n05_061 hdet)

#print axioms rows_k16_n05_061

#print axioms normalized_k16_n05_061

#print axioms height_k16_n05_061

#print axioms evaluate_k16_n05_061

#print axioms chopped_k16_n05_061

#print axioms price_k16_n05_061

#print axioms sheet_k16_n05_061

def z_k16_n05_062 : intRows 5 := ![![17858,18841,18841,22230,22230],![16800,20800,20800,20800,20800],![13940,20800,20800,20800,23660],![16882,17858,20800,20800,23660],![17858,17858,19824,20800,23660]]

def a_k16_n05_062 : digs 5 := ![589500000000000,589500000000000,589500000000000,589500000000000,589500000000000]

def plan_k16_n05_062 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 4 (.node 0 3 .leaf .leaf) (.node 1 3 .leaf .leaf)))

theorem rows_k16_n05_062 : ∀ i, ∑ j, z_k16_n05_062 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_062 : normalized (scaleRows 100000 z_k16_n05_062) :=
  normalized_of_rows (by decide) rows_k16_n05_062

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_062 : a_k16_n05_062 = fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_062 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_062 : wideNumer (10^18) plan_k16_n05_062 100000 z_k16_n05_062 a_k16_n05_062 = some 249353992314809142000929312863680000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_062 : Chopped (scaleRows 100000 z_k16_n05_062) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_062 i))) ((249353992314809142000929312863680000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_062]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_062

theorem price_k16_n05_062 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_062)).det = (-1174341900160000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_062) * (normVol 4 * ((249353992314809142000929312863680000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (3152157320:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_062 hdet (by decide +kernel)

theorem sheet_k16_n05_062 (hf : FiniteKK 16 4) {D_k16_n05_062 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_062)
    (hasc : D_k16_n05_062 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_062, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_062)).det = (-1174341900160000000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_062) ∩ D_k16_n05_062) ≤ (3152157320:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_062 100000 z_k16_n05_062 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_062 i)) = some 249353992314809142000929312863680000000000000000000000000 := by
    rw [←height_k16_n05_062]
    exact evaluate_k16_n05_062
  have htracks : tracks 16 D_k16_n05_062 (scaleRows 100000 z_k16_n05_062) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_062 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k16_n05_062) (D := D_k16_n05_062)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_062 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 249353992314809142000929312863680000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_062 i)) (Z := z_k16_n05_062) (D := D_k16_n05_062) (t := plan_k16_n05_062)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_062 htracks
  exact hp.trans (price_k16_n05_062 hdet)

#print axioms rows_k16_n05_062

#print axioms normalized_k16_n05_062

#print axioms height_k16_n05_062

#print axioms evaluate_k16_n05_062

#print axioms chopped_k16_n05_062

#print axioms price_k16_n05_062

#print axioms sheet_k16_n05_062

def z_k16_n05_063 : intRows 5 := ![![17858,18841,18841,22230,22230],![16800,20800,20800,20800,20800],![13940,20800,20800,20800,23660],![17858,18841,18841,20800,23660],![17858,17858,19824,20800,23660]]

def a_k16_n05_063 : digs 5 := ![589500000000000,589500000000000,589500000000000,589500000000000,589500000000000]

def plan_k16_n05_063 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)))

theorem rows_k16_n05_063 : ∀ i, ∑ j, z_k16_n05_063 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_063 : normalized (scaleRows 100000 z_k16_n05_063) :=
  normalized_of_rows (by decide) rows_k16_n05_063

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_063 : a_k16_n05_063 = fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_063 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_063 : wideNumer (10^18) plan_k16_n05_063 100000 z_k16_n05_063 a_k16_n05_063 = some 248747304262512869843330749970592000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_063 : Chopped (scaleRows 100000 z_k16_n05_063) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_063 i))) ((248747304262512869843330749970592000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_063]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_063

theorem price_k16_n05_063 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_063)).det = (1575143118120000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_063) * (normVol 4 * ((248747304262512869843330749970592000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (4217697273:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_063 hdet (by decide +kernel)

theorem sheet_k16_n05_063 (hf : FiniteKK 16 4) {D_k16_n05_063 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_063)
    (hasc : D_k16_n05_063 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_063, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_063)).det = (1575143118120000000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_063) ∩ D_k16_n05_063) ≤ (4217697273:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_063 100000 z_k16_n05_063 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_063 i)) = some 248747304262512869843330749970592000000000000000000000000 := by
    rw [←height_k16_n05_063]
    exact evaluate_k16_n05_063
  have htracks : tracks 16 D_k16_n05_063 (scaleRows 100000 z_k16_n05_063) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_063 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k16_n05_063) (D := D_k16_n05_063)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_063 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 248747304262512869843330749970592000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_063 i)) (Z := z_k16_n05_063) (D := D_k16_n05_063) (t := plan_k16_n05_063)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_063 htracks
  exact hp.trans (price_k16_n05_063 hdet)

#print axioms rows_k16_n05_063

#print axioms normalized_k16_n05_063

#print axioms height_k16_n05_063

#print axioms evaluate_k16_n05_063

#print axioms chopped_k16_n05_063

#print axioms price_k16_n05_063

#print axioms sheet_k16_n05_063

def z_k16_n05_064 : intRows 5 := ![![17858,18841,18841,22230,22230],![16800,20800,20800,20800,20800],![17858,19742,20800,20800,20800],![17858,20271,20271,20800,20800],![17858,18841,18841,20800,23660]]

def a_k16_n05_064 : digs 5 := ![589500000000000,589500000000000,589500000000000,589500000000000,589500000000000]

def plan_k16_n05_064 : MidPlan 5 3 := (.node 1 4 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k16_n05_064 : ∀ i, ∑ j, z_k16_n05_064 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_064 : normalized (scaleRows 100000 z_k16_n05_064) :=
  normalized_of_rows (by decide) rows_k16_n05_064

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_064 : a_k16_n05_064 = fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_064 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_064 : wideNumer (10^18) plan_k16_n05_064 100000 z_k16_n05_064 a_k16_n05_064 = some 210547721106126146910379471249536000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_064 : Chopped (scaleRows 100000 z_k16_n05_064) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_064 i))) ((210547721106126146910379471249536000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_064]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_064

theorem price_k16_n05_064 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_064)).det = (-228898744360000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_064) * (normVol 4 * ((210547721106126146910379471249536000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (518789237:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_064 hdet (by decide +kernel)

theorem sheet_k16_n05_064 (hf : FiniteKK 16 4) {D_k16_n05_064 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_064)
    (hasc : D_k16_n05_064 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_064, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_064)).det = (-228898744360000000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_064) ∩ D_k16_n05_064) ≤ (518789237:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_064 100000 z_k16_n05_064 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_064 i)) = some 210547721106126146910379471249536000000000000000000000000 := by
    rw [←height_k16_n05_064]
    exact evaluate_k16_n05_064
  have htracks : tracks 16 D_k16_n05_064 (scaleRows 100000 z_k16_n05_064) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_064 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k16_n05_064) (D := D_k16_n05_064)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_064 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 210547721106126146910379471249536000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_064 i)) (Z := z_k16_n05_064) (D := D_k16_n05_064) (t := plan_k16_n05_064)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_064 htracks
  exact hp.trans (price_k16_n05_064 hdet)

#print axioms rows_k16_n05_064

#print axioms normalized_k16_n05_064

#print axioms height_k16_n05_064

#print axioms evaluate_k16_n05_064

#print axioms chopped_k16_n05_064

#print axioms price_k16_n05_064

#print axioms sheet_k16_n05_064

def z_k16_n05_065 : intRows 5 := ![![17858,18841,18841,22230,22230],![16800,20800,20800,20800,20800],![17858,19742,20800,20800,20800],![17858,17858,20800,20800,22684],![17858,17858,19824,20800,23660]]

def a_k16_n05_065 : digs 5 := ![589500000000000,589500000000000,589500000000000,589500000000000,589500000000000]

def plan_k16_n05_065 : MidPlan 5 3 := (.node 1 4 (.node 2 4 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k16_n05_065 : ∀ i, ∑ j, z_k16_n05_065 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_065 : normalized (scaleRows 100000 z_k16_n05_065) :=
  normalized_of_rows (by decide) rows_k16_n05_065

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_065 : a_k16_n05_065 = fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_065 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_065 : wideNumer (10^18) plan_k16_n05_065 100000 z_k16_n05_065 a_k16_n05_065 = some 221247616129791507418146686934624000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_065 : Chopped (scaleRows 100000 z_k16_n05_065) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_065 i))) ((221247616129791507418146686934624000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_065]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_065

theorem price_k16_n05_065 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_065)).det = (278196986496000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_065) * (normVol 4 * ((221247616129791507418146686934624000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (662564287:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_065 hdet (by decide +kernel)

theorem sheet_k16_n05_065 (hf : FiniteKK 16 4) {D_k16_n05_065 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_065)
    (hasc : D_k16_n05_065 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_065, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_065)).det = (278196986496000000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_065) ∩ D_k16_n05_065) ≤ (662564287:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_065 100000 z_k16_n05_065 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_065 i)) = some 221247616129791507418146686934624000000000000000000000000 := by
    rw [←height_k16_n05_065]
    exact evaluate_k16_n05_065
  have htracks : tracks 16 D_k16_n05_065 (scaleRows 100000 z_k16_n05_065) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_065 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k16_n05_065) (D := D_k16_n05_065)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_065 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 221247616129791507418146686934624000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_065 i)) (Z := z_k16_n05_065) (D := D_k16_n05_065) (t := plan_k16_n05_065)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_065 htracks
  exact hp.trans (price_k16_n05_065 hdet)

#print axioms rows_k16_n05_065

#print axioms normalized_k16_n05_065

#print axioms height_k16_n05_065

#print axioms evaluate_k16_n05_065

#print axioms chopped_k16_n05_065

#print axioms price_k16_n05_065

#print axioms sheet_k16_n05_065

def z_k16_n05_066 : intRows 5 := ![![17858,18841,18841,22230,22230],![16800,20800,20800,20800,20800],![17858,19742,20800,20800,20800],![17858,18841,18841,20800,23660],![17858,17858,19824,20800,23660]]

def a_k16_n05_066 : digs 5 := ![589500000000000,589500000000000,589500000000000,589500000000000,589500000000000]

def plan_k16_n05_066 : MidPlan 5 3 := (.node 1 4 (.node 2 3 (.node 0 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k16_n05_066 : ∀ i, ∑ j, z_k16_n05_066 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_066 : normalized (scaleRows 100000 z_k16_n05_066) :=
  normalized_of_rows (by decide) rows_k16_n05_066

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_066 : a_k16_n05_066 = fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_066 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_066 : wideNumer (10^18) plan_k16_n05_066 100000 z_k16_n05_066 a_k16_n05_066 = some 227699445925151725391308794080736000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_066 : Chopped (scaleRows 100000 z_k16_n05_066) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_066 i))) ((227699445925151725391308794080736000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_066]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_066

theorem price_k16_n05_066 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_066)).det = (-425344925720000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_066) * (normVol 4 * ((227699445925151725391308794080736000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (1042558016:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_066 hdet (by decide +kernel)

theorem sheet_k16_n05_066 (hf : FiniteKK 16 4) {D_k16_n05_066 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_066)
    (hasc : D_k16_n05_066 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_066, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_066)).det = (-425344925720000000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_066) ∩ D_k16_n05_066) ≤ (1042558016:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_066 100000 z_k16_n05_066 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_066 i)) = some 227699445925151725391308794080736000000000000000000000000 := by
    rw [←height_k16_n05_066]
    exact evaluate_k16_n05_066
  have htracks : tracks 16 D_k16_n05_066 (scaleRows 100000 z_k16_n05_066) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_066 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k16_n05_066) (D := D_k16_n05_066)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_066 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 227699445925151725391308794080736000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_066 i)) (Z := z_k16_n05_066) (D := D_k16_n05_066) (t := plan_k16_n05_066)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_066 htracks
  exact hp.trans (price_k16_n05_066 hdet)

#print axioms rows_k16_n05_066

#print axioms normalized_k16_n05_066

#print axioms height_k16_n05_066

#print axioms evaluate_k16_n05_066

#print axioms chopped_k16_n05_066

#print axioms price_k16_n05_066

#print axioms sheet_k16_n05_066

def z_k16_n05_067 : intRows 5 := ![![17858,18841,18841,18841,25619],![17858,17858,19824,19824,24636],![17858,17858,20800,20800,22684],![16882,17858,20800,20800,23660],![17858,17858,19824,20800,23660]]

def a_k16_n05_067 : digs 5 := ![589500000000000,589500000000000,589500000000000,589500000000000,589500000000000]

def plan_k16_n05_067 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k16_n05_067 : ∀ i, ∑ j, z_k16_n05_067 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_067 : normalized (scaleRows 100000 z_k16_n05_067) :=
  normalized_of_rows (by decide) rows_k16_n05_067

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_067 : a_k16_n05_067 = fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_067 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_067 : wideNumer (10^18) plan_k16_n05_067 100000 z_k16_n05_067 a_k16_n05_067 = some 283883215295805383775524624660736000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_067 : Chopped (scaleRows 100000 z_k16_n05_067) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_067 i))) ((283883215295805383775524624660736000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_067]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_067

theorem price_k16_n05_067 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_067)).det = (91390903500800000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_067) * (normVol 4 * ((283883215295805383775524624660736000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (279279906:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_067 hdet (by decide +kernel)

theorem sheet_k16_n05_067 (hf : FiniteKK 16 4) {D_k16_n05_067 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_067)
    (hasc : D_k16_n05_067 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_067, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_067)).det = (91390903500800000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_067) ∩ D_k16_n05_067) ≤ (279279906:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_067 100000 z_k16_n05_067 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_067 i)) = some 283883215295805383775524624660736000000000000000000000000 := by
    rw [←height_k16_n05_067]
    exact evaluate_k16_n05_067
  have htracks : tracks 16 D_k16_n05_067 (scaleRows 100000 z_k16_n05_067) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_067 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k16_n05_067) (D := D_k16_n05_067)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_067 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 283883215295805383775524624660736000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_067 i)) (Z := z_k16_n05_067) (D := D_k16_n05_067) (t := plan_k16_n05_067)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_067 htracks
  exact hp.trans (price_k16_n05_067 hdet)

#print axioms rows_k16_n05_067

#print axioms normalized_k16_n05_067

#print axioms height_k16_n05_067

#print axioms evaluate_k16_n05_067

#print axioms chopped_k16_n05_067

#print axioms price_k16_n05_067

#print axioms sheet_k16_n05_067

def z_k16_n05_068 : intRows 5 := ![![17858,18841,18841,18841,25619],![16800,20800,20800,20800,20800],![17858,17858,20800,20800,22684],![16882,17858,20800,20800,23660],![17858,17858,19824,20800,23660]]

def a_k16_n05_068 : digs 5 := ![589500000000000,589500000000000,589500000000000,589500000000000,589500000000000]

def plan_k16_n05_068 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k16_n05_068 : ∀ i, ∑ j, z_k16_n05_068 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_068 : normalized (scaleRows 100000 z_k16_n05_068) :=
  normalized_of_rows (by decide) rows_k16_n05_068

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_068 : a_k16_n05_068 = fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_068 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_068 : wideNumer (10^18) plan_k16_n05_068 100000 z_k16_n05_068 a_k16_n05_068 = some 254731878049158234694663667370432000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_068 : Chopped (scaleRows 100000 z_k16_n05_068) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_068 i))) ((254731878049158234694663667370432000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_068]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_068

theorem price_k16_n05_068 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_068)).det = (-549005556172800000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_068) * (normVol 4 * ((254731878049158234694663667370432000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (1505417774:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_068 hdet (by decide +kernel)

theorem sheet_k16_n05_068 (hf : FiniteKK 16 4) {D_k16_n05_068 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_068)
    (hasc : D_k16_n05_068 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_068, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_068)).det = (-549005556172800000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_068) ∩ D_k16_n05_068) ≤ (1505417774:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_068 100000 z_k16_n05_068 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_068 i)) = some 254731878049158234694663667370432000000000000000000000000 := by
    rw [←height_k16_n05_068]
    exact evaluate_k16_n05_068
  have htracks : tracks 16 D_k16_n05_068 (scaleRows 100000 z_k16_n05_068) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_068 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k16_n05_068) (D := D_k16_n05_068)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_068 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 254731878049158234694663667370432000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_068 i)) (Z := z_k16_n05_068) (D := D_k16_n05_068) (t := plan_k16_n05_068)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_068 htracks
  exact hp.trans (price_k16_n05_068 hdet)

#print axioms rows_k16_n05_068

#print axioms normalized_k16_n05_068

#print axioms height_k16_n05_068

#print axioms evaluate_k16_n05_068

#print axioms chopped_k16_n05_068

#print axioms price_k16_n05_068

#print axioms sheet_k16_n05_068

def z_k16_n05_069 : intRows 5 := ![![17858,18841,18841,18841,25619],![16800,20800,20800,20800,20800],![13940,20800,20800,20800,23660],![16882,17858,20800,20800,23660],![17858,17858,19824,20800,23660]]

def a_k16_n05_069 : digs 5 := ![589500000000000,589500000000000,589500000000000,589500000000000,589500000000000]

def plan_k16_n05_069 : MidPlan 5 3 := (.node 0 1 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k16_n05_069 : ∀ i, ∑ j, z_k16_n05_069 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_069 : normalized (scaleRows 100000 z_k16_n05_069) :=
  normalized_of_rows (by decide) rows_k16_n05_069

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_069 : a_k16_n05_069 = fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_069 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_069 : wideNumer (10^18) plan_k16_n05_069 100000 z_k16_n05_069 a_k16_n05_069 = some 264870470061541705904785936681344000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_069 : Chopped (scaleRows 100000 z_k16_n05_069) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_069 i))) ((264870470061541705904785936681344000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_069]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_069

theorem price_k16_n05_069 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_069)).det = (1608766281408000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_069) * (normVol 4 * ((264870470061541705904785936681344000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (4586944647:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_069 hdet (by decide +kernel)

theorem sheet_k16_n05_069 (hf : FiniteKK 16 4) {D_k16_n05_069 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_069)
    (hasc : D_k16_n05_069 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_069, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_069)).det = (1608766281408000000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_069) ∩ D_k16_n05_069) ≤ (4586944647:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_069 100000 z_k16_n05_069 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_069 i)) = some 264870470061541705904785936681344000000000000000000000000 := by
    rw [←height_k16_n05_069]
    exact evaluate_k16_n05_069
  have htracks : tracks 16 D_k16_n05_069 (scaleRows 100000 z_k16_n05_069) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_069 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k16_n05_069) (D := D_k16_n05_069)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_069 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 264870470061541705904785936681344000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_069 i)) (Z := z_k16_n05_069) (D := D_k16_n05_069) (t := plan_k16_n05_069)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_069 htracks
  exact hp.trans (price_k16_n05_069 hdet)

#print axioms rows_k16_n05_069

#print axioms normalized_k16_n05_069

#print axioms height_k16_n05_069

#print axioms evaluate_k16_n05_069

#print axioms chopped_k16_n05_069

#print axioms price_k16_n05_069

#print axioms sheet_k16_n05_069

def z_k16_n05_070 : intRows 5 := ![![17858,18841,18841,18841,25619],![16800,20800,20800,20800,20800],![13940,20800,20800,20800,23660],![17858,18841,18841,20800,23660],![17858,17858,19824,20800,23660]]

def a_k16_n05_070 : digs 5 := ![589500000000000,589500000000000,589500000000000,589500000000000,589500000000000]

def plan_k16_n05_070 : MidPlan 5 3 := (.node 0 1 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k16_n05_070 : ∀ i, ∑ j, z_k16_n05_070 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_070 : normalized (scaleRows 100000 z_k16_n05_070) :=
  normalized_of_rows (by decide) rows_k16_n05_070

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_070 : a_k16_n05_070 = fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_070 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_070 : wideNumer (10^18) plan_k16_n05_070 100000 z_k16_n05_070 a_k16_n05_070 = some 264265555074630429478898880433440000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_070 : Chopped (scaleRows 100000 z_k16_n05_070) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_070 i))) ((264265555074630429478898880433440000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_070]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_070

theorem price_k16_n05_070 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_070)).det = (-2157835921956000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_070) * (normVol 4 * ((264265555074630429478898880433440000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (6138411240:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_070 hdet (by decide +kernel)

theorem sheet_k16_n05_070 (hf : FiniteKK 16 4) {D_k16_n05_070 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_070)
    (hasc : D_k16_n05_070 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_070, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_070)).det = (-2157835921956000000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_070) ∩ D_k16_n05_070) ≤ (6138411240:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_070 100000 z_k16_n05_070 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_070 i)) = some 264265555074630429478898880433440000000000000000000000000 := by
    rw [←height_k16_n05_070]
    exact evaluate_k16_n05_070
  have htracks : tracks 16 D_k16_n05_070 (scaleRows 100000 z_k16_n05_070) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_070 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k16_n05_070) (D := D_k16_n05_070)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_070 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 264265555074630429478898880433440000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_070 i)) (Z := z_k16_n05_070) (D := D_k16_n05_070) (t := plan_k16_n05_070)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_070 htracks
  exact hp.trans (price_k16_n05_070 hdet)

#print axioms rows_k16_n05_070

#print axioms normalized_k16_n05_070

#print axioms height_k16_n05_070

#print axioms evaluate_k16_n05_070

#print axioms chopped_k16_n05_070

#print axioms price_k16_n05_070

#print axioms sheet_k16_n05_070

def z_k16_n05_071 : intRows 5 := ![![17858,18841,18841,18841,25619],![16800,20800,20800,20800,20800],![17858,19742,20800,20800,20800],![17858,20271,20271,20800,20800],![17858,18841,18841,20800,23660]]

def a_k16_n05_071 : digs 5 := ![589500000000000,589500000000000,589500000000000,589500000000000,589500000000000]

def plan_k16_n05_071 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k16_n05_071 : ∀ i, ∑ j, z_k16_n05_071 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_071 : normalized (scaleRows 100000 z_k16_n05_071) :=
  normalized_of_rows (by decide) rows_k16_n05_071

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_071 : a_k16_n05_071 = fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_071 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_071 : wideNumer (10^18) plan_k16_n05_071 100000 z_k16_n05_071 a_k16_n05_071 = some 224066136390408054498440548287648000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_071 : Chopped (scaleRows 100000 z_k16_n05_071) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_071 i))) ((224066136390408054498440548287648000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_071]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_071

theorem price_k16_n05_071 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_071)).det = (313575272868000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_071) * (normVol 4 * ((224066136390408054498440548287648000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (756336460:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_071 hdet (by decide +kernel)

theorem sheet_k16_n05_071 (hf : FiniteKK 16 4) {D_k16_n05_071 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_071)
    (hasc : D_k16_n05_071 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_071, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_071)).det = (313575272868000000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_071) ∩ D_k16_n05_071) ≤ (756336460:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_071 100000 z_k16_n05_071 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_071 i)) = some 224066136390408054498440548287648000000000000000000000000 := by
    rw [←height_k16_n05_071]
    exact evaluate_k16_n05_071
  have htracks : tracks 16 D_k16_n05_071 (scaleRows 100000 z_k16_n05_071) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_071 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k16_n05_071) (D := D_k16_n05_071)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_071 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 224066136390408054498440548287648000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_071 i)) (Z := z_k16_n05_071) (D := D_k16_n05_071) (t := plan_k16_n05_071)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_071 htracks
  exact hp.trans (price_k16_n05_071 hdet)

#print axioms rows_k16_n05_071

#print axioms normalized_k16_n05_071

#print axioms height_k16_n05_071

#print axioms evaluate_k16_n05_071

#print axioms chopped_k16_n05_071

#print axioms price_k16_n05_071

#print axioms sheet_k16_n05_071

def z_k16_n05_072 : intRows 5 := ![![17858,18841,18841,18841,25619],![16800,20800,20800,20800,20800],![17858,19742,20800,20800,20800],![17858,17858,20800,20800,22684],![17858,17858,19824,20800,23660]]

def a_k16_n05_072 : digs 5 := ![589500000000000,589500000000000,589500000000000,589500000000000,589500000000000]

def plan_k16_n05_072 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k16_n05_072 : ∀ i, ∑ j, z_k16_n05_072 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_072 : normalized (scaleRows 100000 z_k16_n05_072) :=
  normalized_of_rows (by decide) rows_k16_n05_072

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_072 : a_k16_n05_072 = fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_072 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_072 : wideNumer (10^18) plan_k16_n05_072 100000 z_k16_n05_072 a_k16_n05_072 = some 235137907695817521960588226675584000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_072 : Chopped (scaleRows 100000 z_k16_n05_072) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_072 i))) ((235137907695817521960588226675584000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_072]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_072

theorem price_k16_n05_072 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_072)).det = (-381110417164800000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_072) * (normVol 4 * ((235137907695817521960588226675584000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (964651561:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_072 hdet (by decide +kernel)

theorem sheet_k16_n05_072 (hf : FiniteKK 16 4) {D_k16_n05_072 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_072)
    (hasc : D_k16_n05_072 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_072, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_072)).det = (-381110417164800000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_072) ∩ D_k16_n05_072) ≤ (964651561:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_072 100000 z_k16_n05_072 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_072 i)) = some 235137907695817521960588226675584000000000000000000000000 := by
    rw [←height_k16_n05_072]
    exact evaluate_k16_n05_072
  have htracks : tracks 16 D_k16_n05_072 (scaleRows 100000 z_k16_n05_072) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_072 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k16_n05_072) (D := D_k16_n05_072)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_072 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 235137907695817521960588226675584000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_072 i)) (Z := z_k16_n05_072) (D := D_k16_n05_072) (t := plan_k16_n05_072)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_072 htracks
  exact hp.trans (price_k16_n05_072 hdet)

#print axioms rows_k16_n05_072

#print axioms normalized_k16_n05_072

#print axioms height_k16_n05_072

#print axioms evaluate_k16_n05_072

#print axioms chopped_k16_n05_072

#print axioms price_k16_n05_072

#print axioms sheet_k16_n05_072

def z_k16_n05_073 : intRows 5 := ![![17858,18841,18841,18841,25619],![16800,20800,20800,20800,20800],![17858,19742,20800,20800,20800],![17858,18841,18841,20800,23660],![17858,17858,19824,20800,23660]]

def a_k16_n05_073 : digs 5 := ![589500000000000,589500000000000,589500000000000,589500000000000,589500000000000]

def plan_k16_n05_073 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k16_n05_073 : ∀ i, ∑ j, z_k16_n05_073 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_073 : normalized (scaleRows 100000 z_k16_n05_073) :=
  normalized_of_rows (by decide) rows_k16_n05_073

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_073 : a_k16_n05_073 = fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_073 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_073 : wideNumer (10^18) plan_k16_n05_073 100000 z_k16_n05_073 a_k16_n05_073 = some 242061239553354828496957749077088000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_073 : Chopped (scaleRows 100000 z_k16_n05_073) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_073 i))) ((242061239553354828496957749077088000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_073]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_073

theorem price_k16_n05_073 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_073)).det = (582692803836000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_073) * (normVol 4 * ((242061239553354828496957749077088000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (1518315094:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_073 hdet (by decide +kernel)

theorem sheet_k16_n05_073 (hf : FiniteKK 16 4) {D_k16_n05_073 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_073)
    (hasc : D_k16_n05_073 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_073, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_073)).det = (582692803836000000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_073) ∩ D_k16_n05_073) ≤ (1518315094:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_073 100000 z_k16_n05_073 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_073 i)) = some 242061239553354828496957749077088000000000000000000000000 := by
    rw [←height_k16_n05_073]
    exact evaluate_k16_n05_073
  have htracks : tracks 16 D_k16_n05_073 (scaleRows 100000 z_k16_n05_073) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_073 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k16_n05_073) (D := D_k16_n05_073)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_073 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 242061239553354828496957749077088000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 100000 (z_k16_n05_073 i)) (Z := z_k16_n05_073) (D := D_k16_n05_073) (t := plan_k16_n05_073)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_073 htracks
  exact hp.trans (price_k16_n05_073 hdet)

#print axioms rows_k16_n05_073

#print axioms normalized_k16_n05_073

#print axioms height_k16_n05_073

#print axioms evaluate_k16_n05_073

#print axioms chopped_k16_n05_073

#print axioms price_k16_n05_073

#print axioms sheet_k16_n05_073

def z_k16_n05_074 : intRows 5 := ![![53574,56523,56523,56523,76857],![50400,62400,62400,62400,62400],![53574,59226,62400,62400,62400],![53574,60813,60813,62400,62400],![53574,61342,61342,61342,62400]]

def a_k16_n05_074 : digs 5 := ![1768500000000000,1768500000000000,1768500000000000,1768500000000000,1768500000000000]

def plan_k16_n05_074 : MidPlan 5 3 := (.node 0 1 (.node 0 1 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k16_n05_074 : ∀ i, ∑ j, z_k16_n05_074 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n05_074 : normalized (scaleRows 300000 z_k16_n05_074) :=
  normalized_of_rows (by decide) rows_k16_n05_074

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_074 : a_k16_n05_074 = fun i => ExtD.bitHeight 16 18290559 1 0 300000 (z_k16_n05_074 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_074 : wideNumer (10^18) plan_k16_n05_074 300000 z_k16_n05_074 a_k16_n05_074 = some 1868804510277489297384374575807392000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_074 : Chopped (scaleRows 300000 z_k16_n05_074) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 300000 (z_k16_n05_074 i))) ((1868804510277489297384374575807392000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k16_n05_074]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_074

theorem price_k16_n05_074 (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_074)).det = (-23113672350548400000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k16_n05_074) * (normVol 4 * ((1868804510277489297384374575807392000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (212608707:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_074 hdet (by decide +kernel)

theorem sheet_k16_n05_074 (hf : FiniteKK 16 4) {D_k16_n05_074 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_074)
    (hasc : D_k16_n05_074 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_074, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n05_074)).det = (-23113672350548400000:ℤ) / (300000^5:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n05_074) ∩ D_k16_n05_074) ≤ (212608707:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_074 300000 z_k16_n05_074 (fun i => ExtD.bitHeight 16 18290559 1 0 300000 (z_k16_n05_074 i)) = some 1868804510277489297384374575807392000000000000000000000000 := by
    rw [←height_k16_n05_074]
    exact evaluate_k16_n05_074
  have htracks : tracks 16 D_k16_n05_074 (scaleRows 300000 z_k16_n05_074) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 300000 (z_k16_n05_074 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k16_n05_074) (D := D_k16_n05_074)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_074 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 1868804510277489297384374575807392000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 300000 (z_k16_n05_074 i)) (Z := z_k16_n05_074) (D := D_k16_n05_074) (t := plan_k16_n05_074)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_074 htracks
  exact hp.trans (price_k16_n05_074 hdet)

#print axioms rows_k16_n05_074

#print axioms normalized_k16_n05_074

#print axioms height_k16_n05_074

#print axioms evaluate_k16_n05_074

#print axioms chopped_k16_n05_074

#print axioms price_k16_n05_074

#print axioms sheet_k16_n05_074

def z_k16_n05_075 : intRows 5 := ![![107148,123213,123213,123213,123213],![100800,124800,124800,124800,124800],![107148,118452,124800,124800,124800],![107148,121626,121626,124800,124800],![107148,122684,122684,122684,124800]]

def a_k16_n05_075 : digs 5 := ![3537000000000000,3537000000000000,3537000000000000,3537000000000000,3537000000000000]

def plan_k16_n05_075 : MidPlan 5 3 := (.node 1 2 (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 1 3 (.node 0 2 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k16_n05_075 : ∀ i, ∑ j, z_k16_n05_075 i j = 600000 := by
  decide +kernel

theorem normalized_k16_n05_075 : normalized (scaleRows 600000 z_k16_n05_075) :=
  normalized_of_rows (by decide) rows_k16_n05_075

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_075 : a_k16_n05_075 = fun i => ExtD.bitHeight 16 18290559 1 0 600000 (z_k16_n05_075 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_075 : wideNumer (10^18) plan_k16_n05_075 600000 z_k16_n05_075 a_k16_n05_075 = some 6491425201154649990835114166214912000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_075 : Chopped (scaleRows 600000 z_k16_n05_075) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 600000 (z_k16_n05_075 i))) ((6491425201154649990835114166214912000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k16_n05_075]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_075

theorem price_k16_n05_075 (hdet : (fullMatrix (scaleRows 600000 z_k16_n05_075)).det = (40596414769670400000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k16_n05_075) * (normVol 4 * ((6491425201154649990835114166214912000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (10133653:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_075 hdet (by decide +kernel)

theorem sheet_k16_n05_075 (hf : FiniteKK 16 4) {D_k16_n05_075 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_075)
    (hasc : D_k16_n05_075 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_075, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 600000 z_k16_n05_075)).det = (40596414769670400000:ℤ) / (600000^5:ℤ)) :
    sheet 16 (shell (scaleRows 600000 z_k16_n05_075) ∩ D_k16_n05_075) ≤ (10133653:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_075 600000 z_k16_n05_075 (fun i => ExtD.bitHeight 16 18290559 1 0 600000 (z_k16_n05_075 i)) = some 6491425201154649990835114166214912000000000000000000000000 := by
    rw [←height_k16_n05_075]
    exact evaluate_k16_n05_075
  have htracks : tracks 16 D_k16_n05_075 (scaleRows 600000 z_k16_n05_075) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 16 18290559 1 0 600000 (z_k16_n05_075 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 1) (r := 0)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k16_n05_075) (D := D_k16_n05_075)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_075 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 6491425201154649990835114166214912000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 1 0 600000 (z_k16_n05_075 i)) (Z := z_k16_n05_075) (D := D_k16_n05_075) (t := plan_k16_n05_075)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_075 htracks
  exact hp.trans (price_k16_n05_075 hdet)

#print axioms rows_k16_n05_075

#print axioms normalized_k16_n05_075

#print axioms height_k16_n05_075

#print axioms evaluate_k16_n05_075

#print axioms chopped_k16_n05_075

#print axioms price_k16_n05_075

#print axioms sheet_k16_n05_075

def z_k16_n05_076 : intRows 5 := ![![16655,16655,22230,22230,22230],![17858,17858,21428,21428,21428],![15452,17858,22230,22230,22230],![16882,17858,20800,22230,22230],![16882,17858,20800,20800,23660]]

def a_k16_n05_076 : digs 5 := ![-139500000000000,-139500000000000,-139500000000000,-139500000000000,-139500000000000]

def plan_k16_n05_076 : MidPlan 5 3 := (.node 2 4 (.node 0 4 (.node 1 4 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k16_n05_076 : ∀ i, ∑ j, z_k16_n05_076 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_076 : normalized (scaleRows 100000 z_k16_n05_076) :=
  normalized_of_rows (by decide) rows_k16_n05_076

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_076 : a_k16_n05_076 = fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_076 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_076 : wideNumer (10^18) plan_k16_n05_076 100000 z_k16_n05_076 a_k16_n05_076 = some 15999547124373080818324106640672000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_076 : Chopped (scaleRows 100000 z_k16_n05_076) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_076 i))) ((15999547124373080818324106640672000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_076]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_076

theorem price_k16_n05_076 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_076)).det = (394586357880000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_076) * (normVol 4 * ((15999547124373080818324106640672000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (67958966:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_076 hdet (by decide +kernel)

theorem sheet_k16_n05_076 (hf : FiniteKK 16 4) {D_k16_n05_076 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_076)
    (hasc : D_k16_n05_076 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_076, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_076)).det = (394586357880000000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_076) ∩ D_k16_n05_076) ≤ (67958966:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_076 100000 z_k16_n05_076 (fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_076 i)) = some 15999547124373080818324106640672000000000000000000000000 := by
    rw [←height_k16_n05_076]
    exact evaluate_k16_n05_076
  have htracks : tracks 16 D_k16_n05_076 (scaleRows 100000 z_k16_n05_076) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_076 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 2) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k16_n05_076) (D := D_k16_n05_076)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_076 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 15999547124373080818324106640672000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_076 i)) (Z := z_k16_n05_076) (D := D_k16_n05_076) (t := plan_k16_n05_076)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_076 htracks
  exact hp.trans (price_k16_n05_076 hdet)

#print axioms rows_k16_n05_076

#print axioms normalized_k16_n05_076

#print axioms height_k16_n05_076

#print axioms evaluate_k16_n05_076

#print axioms chopped_k16_n05_076

#print axioms price_k16_n05_076

#print axioms sheet_k16_n05_076

def z_k16_n05_077 : intRows 5 := ![![16655,16655,22230,22230,22230],![17858,17858,21428,21428,21428],![17858,17858,20800,21742,21742],![16882,17858,20800,22230,22230],![16882,17858,20800,20800,23660]]

def a_k16_n05_077 : digs 5 := ![-139500000000000,-139500000000000,-139500000000000,-139500000000000,-139500000000000]

def plan_k16_n05_077 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k16_n05_077 : ∀ i, ∑ j, z_k16_n05_077 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_077 : normalized (scaleRows 100000 z_k16_n05_077) :=
  normalized_of_rows (by decide) rows_k16_n05_077

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_077 : a_k16_n05_077 = fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_077 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_077 : wideNumer (10^18) plan_k16_n05_077 100000 z_k16_n05_077 a_k16_n05_077 = some 14801557031996396039935542189792000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_077 : Chopped (scaleRows 100000 z_k16_n05_077) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_077 i))) ((14801557031996396039935542189792000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_077]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_077

theorem price_k16_n05_077 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_077)).det = (-105441390912000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_077) * (normVol 4 * ((14801557031996396039935542189792000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (16800242:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_077 hdet (by decide +kernel)

theorem sheet_k16_n05_077 (hf : FiniteKK 16 4) {D_k16_n05_077 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_077)
    (hasc : D_k16_n05_077 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_077, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_077)).det = (-105441390912000000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_077) ∩ D_k16_n05_077) ≤ (16800242:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_077 100000 z_k16_n05_077 (fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_077 i)) = some 14801557031996396039935542189792000000000000000000000000 := by
    rw [←height_k16_n05_077]
    exact evaluate_k16_n05_077
  have htracks : tracks 16 D_k16_n05_077 (scaleRows 100000 z_k16_n05_077) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_077 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 2) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k16_n05_077) (D := D_k16_n05_077)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_077 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 14801557031996396039935542189792000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_077 i)) (Z := z_k16_n05_077) (D := D_k16_n05_077) (t := plan_k16_n05_077)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_077 htracks
  exact hp.trans (price_k16_n05_077 hdet)

#print axioms rows_k16_n05_077

#print axioms normalized_k16_n05_077

#print axioms height_k16_n05_077

#print axioms evaluate_k16_n05_077

#print axioms chopped_k16_n05_077

#print axioms price_k16_n05_077

#print axioms sheet_k16_n05_077

def z_k16_n05_078 : intRows 5 := ![![16655,16655,22230,22230,22230],![17858,17858,21428,21428,21428],![17858,17858,20800,21742,21742],![17858,17858,20800,20800,22684],![16882,17858,20800,20800,23660]]

def a_k16_n05_078 : digs 5 := ![-139500000000000,-139500000000000,-139500000000000,-139500000000000,-139500000000000]

def plan_k16_n05_078 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k16_n05_078 : ∀ i, ∑ j, z_k16_n05_078 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_078 : normalized (scaleRows 100000 z_k16_n05_078) :=
  normalized_of_rows (by decide) rows_k16_n05_078

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_078 : a_k16_n05_078 = fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_078 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_078 : wideNumer (10^18) plan_k16_n05_078 100000 z_k16_n05_078 a_k16_n05_078 = some 14399318198314692129050335693152000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_078 : Chopped (scaleRows 100000 z_k16_n05_078) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_078 i))) ((14399318198314692129050335693152000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_078]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_078

theorem price_k16_n05_078 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_078)).det = (69458594572800000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_078) * (normVol 4 * ((14399318198314692129050335693152000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (10766262:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_078 hdet (by decide +kernel)

theorem sheet_k16_n05_078 (hf : FiniteKK 16 4) {D_k16_n05_078 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_078)
    (hasc : D_k16_n05_078 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_078, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_078)).det = (69458594572800000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_078) ∩ D_k16_n05_078) ≤ (10766262:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_078 100000 z_k16_n05_078 (fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_078 i)) = some 14399318198314692129050335693152000000000000000000000000 := by
    rw [←height_k16_n05_078]
    exact evaluate_k16_n05_078
  have htracks : tracks 16 D_k16_n05_078 (scaleRows 100000 z_k16_n05_078) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_078 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 2) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k16_n05_078) (D := D_k16_n05_078)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_078 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 14399318198314692129050335693152000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_078 i)) (Z := z_k16_n05_078) (D := D_k16_n05_078) (t := plan_k16_n05_078)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_078 htracks
  exact hp.trans (price_k16_n05_078 hdet)

#print axioms rows_k16_n05_078

#print axioms normalized_k16_n05_078

#print axioms height_k16_n05_078

#print axioms evaluate_k16_n05_078

#print axioms chopped_k16_n05_078

#print axioms price_k16_n05_078

#print axioms sheet_k16_n05_078

def z_k16_n05_079 : intRows 5 := ![![16655,16655,22230,22230,22230],![17370,17370,20800,22230,22230],![17858,17858,20800,21742,21742],![16882,17858,20800,22230,22230],![16882,17858,20800,20800,23660]]

def a_k16_n05_079 : digs 5 := ![-139500000000000,-139500000000000,-139500000000000,-139500000000000,-139500000000000]

def plan_k16_n05_079 : MidPlan 5 3 := (.node 0 4 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k16_n05_079 : ∀ i, ∑ j, z_k16_n05_079 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_079 : normalized (scaleRows 100000 z_k16_n05_079) :=
  normalized_of_rows (by decide) rows_k16_n05_079

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_079 : a_k16_n05_079 = fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_079 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_079 : wideNumer (10^18) plan_k16_n05_079 100000 z_k16_n05_079 a_k16_n05_079 = some 15223034120907288120420623354784000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_079 : Chopped (scaleRows 100000 z_k16_n05_079) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_079 i))) ((15223034120907288120420623354784000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_079]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_079

theorem price_k16_n05_079 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_079)).det = (97396133120000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_079) * (normVol 4 * ((15223034120907288120420623354784000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (15960260:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_079 hdet (by decide +kernel)

theorem sheet_k16_n05_079 (hf : FiniteKK 16 4) {D_k16_n05_079 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_079)
    (hasc : D_k16_n05_079 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_079, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_079)).det = (97396133120000000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_079) ∩ D_k16_n05_079) ≤ (15960260:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_079 100000 z_k16_n05_079 (fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_079 i)) = some 15223034120907288120420623354784000000000000000000000000 := by
    rw [←height_k16_n05_079]
    exact evaluate_k16_n05_079
  have htracks : tracks 16 D_k16_n05_079 (scaleRows 100000 z_k16_n05_079) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_079 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 2) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k16_n05_079) (D := D_k16_n05_079)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_079 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 15223034120907288120420623354784000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_079 i)) (Z := z_k16_n05_079) (D := D_k16_n05_079) (t := plan_k16_n05_079)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_079 htracks
  exact hp.trans (price_k16_n05_079 hdet)

#print axioms rows_k16_n05_079

#print axioms normalized_k16_n05_079

#print axioms height_k16_n05_079

#print axioms evaluate_k16_n05_079

#print axioms chopped_k16_n05_079

#print axioms price_k16_n05_079

#print axioms sheet_k16_n05_079

def z_k16_n05_080 : intRows 5 := ![![16655,16655,22230,22230,22230],![17370,17370,20800,22230,22230],![17858,17858,20800,21742,21742],![17858,17858,20800,20800,22684],![16882,17858,20800,20800,23660]]

def a_k16_n05_080 : digs 5 := ![-139500000000000,-139500000000000,-139500000000000,-139500000000000,-139500000000000]

def plan_k16_n05_080 : MidPlan 5 3 := (.node 0 4 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 3 (.node 2 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k16_n05_080 : ∀ i, ∑ j, z_k16_n05_080 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_080 : normalized (scaleRows 100000 z_k16_n05_080) :=
  normalized_of_rows (by decide) rows_k16_n05_080

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_080 : a_k16_n05_080 = fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_080 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_080 : wideNumer (10^18) plan_k16_n05_080 100000 z_k16_n05_080 a_k16_n05_080 = some 14808645439556513084735119680672000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_080 : Chopped (scaleRows 100000 z_k16_n05_080) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_080 i))) ((14808645439556513084735119680672000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_080]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_080

theorem price_k16_n05_080 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_080)).det = (-64158851328000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_080) * (normVol 4 * ((14808645439556513084735119680672000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (10227487:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_080 hdet (by decide +kernel)

theorem sheet_k16_n05_080 (hf : FiniteKK 16 4) {D_k16_n05_080 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_080)
    (hasc : D_k16_n05_080 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_080, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_080)).det = (-64158851328000000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_080) ∩ D_k16_n05_080) ≤ (10227487:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_080 100000 z_k16_n05_080 (fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_080 i)) = some 14808645439556513084735119680672000000000000000000000000 := by
    rw [←height_k16_n05_080]
    exact evaluate_k16_n05_080
  have htracks : tracks 16 D_k16_n05_080 (scaleRows 100000 z_k16_n05_080) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_080 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 2) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k16_n05_080) (D := D_k16_n05_080)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_080 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 14808645439556513084735119680672000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_080 i)) (Z := z_k16_n05_080) (D := D_k16_n05_080) (t := plan_k16_n05_080)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_080 htracks
  exact hp.trans (price_k16_n05_080 hdet)

#print axioms rows_k16_n05_080

#print axioms normalized_k16_n05_080

#print axioms height_k16_n05_080

#print axioms evaluate_k16_n05_080

#print axioms chopped_k16_n05_080

#print axioms price_k16_n05_080

#print axioms sheet_k16_n05_080

def z_k16_n05_081 : intRows 5 := ![![16655,16655,22230,22230,22230],![17370,17370,20800,22230,22230],![17370,17370,20800,20800,23660],![17858,17858,20800,20800,22684],![16882,17858,20800,20800,23660]]

def a_k16_n05_081 : digs 5 := ![-139500000000000,-139500000000000,-139500000000000,-139500000000000,-139500000000000]

def plan_k16_n05_081 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 3 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k16_n05_081 : ∀ i, ∑ j, z_k16_n05_081 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n05_081 : normalized (scaleRows 100000 z_k16_n05_081) :=
  normalized_of_rows (by decide) rows_k16_n05_081

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_081 : a_k16_n05_081 = fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_081 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_081 : wideNumer (10^18) plan_k16_n05_081 100000 z_k16_n05_081 a_k16_n05_081 = some 15251854281567388814935411936704000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_081 : Chopped (scaleRows 100000 z_k16_n05_081) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_081 i))) ((15251854281567388814935411936704000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k16_n05_081]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_081

theorem price_k16_n05_081 (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_081)).det = (97396133120000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k16_n05_081) * (normVol 4 * ((15251854281567388814935411936704000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (15990475:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_081 hdet (by decide +kernel)

theorem sheet_k16_n05_081 (hf : FiniteKK 16 4) {D_k16_n05_081 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_081)
    (hasc : D_k16_n05_081 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_081, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n05_081)).det = (97396133120000000:ℤ) / (100000^5:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n05_081) ∩ D_k16_n05_081) ≤ (15990475:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_081 100000 z_k16_n05_081 (fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_081 i)) = some 15251854281567388814935411936704000000000000000000000000 := by
    rw [←height_k16_n05_081]
    exact evaluate_k16_n05_081
  have htracks : tracks 16 D_k16_n05_081 (scaleRows 100000 z_k16_n05_081) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_081 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 2) (r := 0)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k16_n05_081) (D := D_k16_n05_081)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_081 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 15251854281567388814935411936704000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 2 0 100000 (z_k16_n05_081 i)) (Z := z_k16_n05_081) (D := D_k16_n05_081) (t := plan_k16_n05_081)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_081 htracks
  exact hp.trans (price_k16_n05_081 hdet)

#print axioms rows_k16_n05_081

#print axioms normalized_k16_n05_081

#print axioms height_k16_n05_081

#print axioms evaluate_k16_n05_081

#print axioms chopped_k16_n05_081

#print axioms price_k16_n05_081

#print axioms sheet_k16_n05_081

def z_k16_n05_082 : intRows 5 := ![![8929,8929,9912,11115,11115],![8685,8685,10400,11115,11115],![8929,8929,10400,10871,10871],![8441,8929,10400,11115,11115],![8441,8929,10400,10400,11830]]

def a_k16_n05_082 : digs 5 := ![-69750000000000,-69750000000000,-69750000000000,-69750000000000,-69750000000000]

def plan_k16_n05_082 : MidPlan 5 3 := (.node 0 4 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 2 4 (.node 0 3 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k16_n05_082 : ∀ i, ∑ j, z_k16_n05_082 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n05_082 : normalized (scaleRows 50000 z_k16_n05_082) :=
  normalized_of_rows (by decide) rows_k16_n05_082

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_082 : a_k16_n05_082 = fun i => ExtD.bitHeight 16 18290559 2 0 50000 (z_k16_n05_082 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_082 : wideNumer (10^18) plan_k16_n05_082 50000 z_k16_n05_082 a_k16_n05_082 = some 3628804680230943357236781178560000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_082 : Chopped (scaleRows 50000 z_k16_n05_082) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 2 0 50000 (z_k16_n05_082 i))) ((3628804680230943357236781178560000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k16_n05_082]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_082

theorem price_k16_n05_082 (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_082)).det = (-2077330112000000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k16_n05_082) * (normVol 4 * ((3628804680230943357236781178560000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (10386664:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_082 hdet (by decide +kernel)

theorem sheet_k16_n05_082 (hf : FiniteKK 16 4) {D_k16_n05_082 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_082)
    (hasc : D_k16_n05_082 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_082, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_082)).det = (-2077330112000000:ℤ) / (50000^5:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n05_082) ∩ D_k16_n05_082) ≤ (10386664:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_082 50000 z_k16_n05_082 (fun i => ExtD.bitHeight 16 18290559 2 0 50000 (z_k16_n05_082 i)) = some 3628804680230943357236781178560000000000000000000000000 := by
    rw [←height_k16_n05_082]
    exact evaluate_k16_n05_082
  have htracks : tracks 16 D_k16_n05_082 (scaleRows 50000 z_k16_n05_082) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 2 0 50000 (z_k16_n05_082 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 2) (r := 0)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k16_n05_082) (D := D_k16_n05_082)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_082 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 3628804680230943357236781178560000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 2 0 50000 (z_k16_n05_082 i)) (Z := z_k16_n05_082) (D := D_k16_n05_082) (t := plan_k16_n05_082)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_082 htracks
  exact hp.trans (price_k16_n05_082 hdet)

#print axioms rows_k16_n05_082

#print axioms normalized_k16_n05_082

#print axioms height_k16_n05_082

#print axioms evaluate_k16_n05_082

#print axioms chopped_k16_n05_082

#print axioms price_k16_n05_082

#print axioms sheet_k16_n05_082

def z_k16_n05_083 : intRows 5 := ![![8929,8929,9912,11115,11115],![8685,8685,10400,11115,11115],![8929,8929,10400,10871,10871],![8929,8929,10400,10400,11342],![8441,8929,10400,10400,11830]]

def a_k16_n05_083 : digs 5 := ![-69750000000000,-69750000000000,-69750000000000,-69750000000000,-69750000000000]

def plan_k16_n05_083 : MidPlan 5 3 := (.node 0 4 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 2 4 .leaf .leaf)))

theorem rows_k16_n05_083 : ∀ i, ∑ j, z_k16_n05_083 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n05_083 : normalized (scaleRows 50000 z_k16_n05_083) :=
  normalized_of_rows (by decide) rows_k16_n05_083

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_083 : a_k16_n05_083 = fun i => ExtD.bitHeight 16 18290559 2 0 50000 (z_k16_n05_083 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_083 : wideNumer (10^18) plan_k16_n05_083 50000 z_k16_n05_083 a_k16_n05_083 = some 3527049897783334738538224213824000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_083 : Chopped (scaleRows 50000 z_k16_n05_083) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 2 0 50000 (z_k16_n05_083 i))) ((3527049897783334738538224213824000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k16_n05_083]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_083

theorem price_k16_n05_083 (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_083)).det = (1368423052800000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k16_n05_083) * (normVol 4 * ((3527049897783334738538224213824000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (6650266:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_083 hdet (by decide +kernel)

theorem sheet_k16_n05_083 (hf : FiniteKK 16 4) {D_k16_n05_083 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_083)
    (hasc : D_k16_n05_083 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_083, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_083)).det = (1368423052800000:ℤ) / (50000^5:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n05_083) ∩ D_k16_n05_083) ≤ (6650266:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_083 50000 z_k16_n05_083 (fun i => ExtD.bitHeight 16 18290559 2 0 50000 (z_k16_n05_083 i)) = some 3527049897783334738538224213824000000000000000000000000 := by
    rw [←height_k16_n05_083]
    exact evaluate_k16_n05_083
  have htracks : tracks 16 D_k16_n05_083 (scaleRows 50000 z_k16_n05_083) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 2 0 50000 (z_k16_n05_083 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 2) (r := 0)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k16_n05_083) (D := D_k16_n05_083)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_083 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 3527049897783334738538224213824000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 2 0 50000 (z_k16_n05_083 i)) (Z := z_k16_n05_083) (D := D_k16_n05_083) (t := plan_k16_n05_083)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_083 htracks
  exact hp.trans (price_k16_n05_083 hdet)

#print axioms rows_k16_n05_083

#print axioms normalized_k16_n05_083

#print axioms height_k16_n05_083

#print axioms evaluate_k16_n05_083

#print axioms chopped_k16_n05_083

#print axioms price_k16_n05_083

#print axioms sheet_k16_n05_083

def z_k16_n05_084 : intRows 5 := ![![8929,8929,9912,11115,11115],![8685,8685,10400,11115,11115],![8685,8685,10400,10400,11830],![8929,8929,10400,10400,11342],![8441,8929,10400,10400,11830]]

def a_k16_n05_084 : digs 5 := ![-69750000000000,-69750000000000,-69750000000000,-69750000000000,-69750000000000]

def plan_k16_n05_084 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 3 4 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k16_n05_084 : ∀ i, ∑ j, z_k16_n05_084 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n05_084 : normalized (scaleRows 50000 z_k16_n05_084) :=
  normalized_of_rows (by decide) rows_k16_n05_084

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_084 : a_k16_n05_084 = fun i => ExtD.bitHeight 16 18290559 2 0 50000 (z_k16_n05_084 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_084 : wideNumer (10^18) plan_k16_n05_084 50000 z_k16_n05_084 a_k16_n05_084 = some 3634154794475133806159041722480000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_084 : Chopped (scaleRows 50000 z_k16_n05_084) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 2 0 50000 (z_k16_n05_084 i))) ((3634154794475133806159041722480000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k16_n05_084]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_084

theorem price_k16_n05_084 (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_084)).det = (-2077330112000000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k16_n05_084) * (normVol 4 * ((3634154794475133806159041722480000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (10401978:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_084 hdet (by decide +kernel)

theorem sheet_k16_n05_084 (hf : FiniteKK 16 4) {D_k16_n05_084 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_084)
    (hasc : D_k16_n05_084 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_084, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_084)).det = (-2077330112000000:ℤ) / (50000^5:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n05_084) ∩ D_k16_n05_084) ≤ (10401978:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_084 50000 z_k16_n05_084 (fun i => ExtD.bitHeight 16 18290559 2 0 50000 (z_k16_n05_084 i)) = some 3634154794475133806159041722480000000000000000000000000 := by
    rw [←height_k16_n05_084]
    exact evaluate_k16_n05_084
  have htracks : tracks 16 D_k16_n05_084 (scaleRows 50000 z_k16_n05_084) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 2 0 50000 (z_k16_n05_084 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 2) (r := 0)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k16_n05_084) (D := D_k16_n05_084)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_084 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 3634154794475133806159041722480000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 2 0 50000 (z_k16_n05_084 i)) (Z := z_k16_n05_084) (D := D_k16_n05_084) (t := plan_k16_n05_084)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_084 htracks
  exact hp.trans (price_k16_n05_084 hdet)

#print axioms rows_k16_n05_084

#print axioms normalized_k16_n05_084

#print axioms height_k16_n05_084

#print axioms evaluate_k16_n05_084

#print axioms chopped_k16_n05_084

#print axioms price_k16_n05_084

#print axioms sheet_k16_n05_084

def z_k16_n05_085 : intRows 5 := ![![8929,8929,9912,11115,11115],![8685,8685,10400,10400,11830],![8929,8929,10400,10400,11342],![8441,8929,10400,10400,11830],![8929,8929,9912,10400,11830]]

def a_k16_n05_085 : digs 5 := ![-69750000000000,-69750000000000,-69750000000000,-69750000000000,-69750000000000]

def plan_k16_n05_085 : MidPlan 5 3 := (.node 0 3 (.node 2 3 (.node 3 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 0 1 (.node 2 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k16_n05_085 : ∀ i, ∑ j, z_k16_n05_085 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n05_085 : normalized (scaleRows 50000 z_k16_n05_085) :=
  normalized_of_rows (by decide) rows_k16_n05_085

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_085 : a_k16_n05_085 = fun i => ExtD.bitHeight 16 18290559 2 0 50000 (z_k16_n05_085 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_085 : wideNumer (10^18) plan_k16_n05_085 50000 z_k16_n05_085 a_k16_n05_085 = some 3630841347695857766502649585632000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_085 : Chopped (scaleRows 50000 z_k16_n05_085) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 2 0 50000 (z_k16_n05_085 i))) ((3630841347695857766502649585632000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k16_n05_085]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_085

theorem price_k16_n05_085 (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_085)).det = (-2077330112000000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k16_n05_085) * (normVol 4 * ((3630841347695857766502649585632000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (10392494:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_085 hdet (by decide +kernel)

theorem sheet_k16_n05_085 (hf : FiniteKK 16 4) {D_k16_n05_085 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_085)
    (hasc : D_k16_n05_085 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_085, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_085)).det = (-2077330112000000:ℤ) / (50000^5:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n05_085) ∩ D_k16_n05_085) ≤ (10392494:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_085 50000 z_k16_n05_085 (fun i => ExtD.bitHeight 16 18290559 2 0 50000 (z_k16_n05_085 i)) = some 3630841347695857766502649585632000000000000000000000000 := by
    rw [←height_k16_n05_085]
    exact evaluate_k16_n05_085
  have htracks : tracks 16 D_k16_n05_085 (scaleRows 50000 z_k16_n05_085) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 2 0 50000 (z_k16_n05_085 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 2) (r := 0)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k16_n05_085) (D := D_k16_n05_085)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_085 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 3630841347695857766502649585632000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 2 0 50000 (z_k16_n05_085 i)) (Z := z_k16_n05_085) (D := D_k16_n05_085) (t := plan_k16_n05_085)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_085 htracks
  exact hp.trans (price_k16_n05_085 hdet)

#print axioms rows_k16_n05_085

#print axioms normalized_k16_n05_085

#print axioms height_k16_n05_085

#print axioms evaluate_k16_n05_085

#print axioms chopped_k16_n05_085

#print axioms price_k16_n05_085

#print axioms sheet_k16_n05_085

def z_k16_n05_086 : intRows 5 := ![![8929,8929,9912,9912,12318],![8685,8685,10400,10400,11830],![8929,8929,10400,10400,11342],![8441,8929,10400,10400,11830],![8929,8929,9912,10400,11830]]

def a_k16_n05_086 : digs 5 := ![-69750000000000,-69750000000000,-69750000000000,-69750000000000,-69750000000000]

def plan_k16_n05_086 : MidPlan 5 3 := (.node 0 2 (.node 2 3 (.node 3 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k16_n05_086 : ∀ i, ∑ j, z_k16_n05_086 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n05_086 : normalized (scaleRows 50000 z_k16_n05_086) :=
  normalized_of_rows (by decide) rows_k16_n05_086

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n05_086 : a_k16_n05_086 = fun i => ExtD.bitHeight 16 18290559 2 0 50000 (z_k16_n05_086 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n05_086 : wideNumer (10^18) plan_k16_n05_086 50000 z_k16_n05_086 a_k16_n05_086 = some 3742748001123842907558611674488000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n05_086 : Chopped (scaleRows 50000 z_k16_n05_086) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 2 0 50000 (z_k16_n05_086 i))) ((3742748001123842907558611674488000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k16_n05_086]
  exact run_wide (by decide) (by decide) evaluate_k16_n05_086

theorem price_k16_n05_086 (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_086)).det = (1417814118400000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k16_n05_086) * (normVol 4 * ((3742748001123842907558611674488000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (7311675:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n05_086 hdet (by decide +kernel)

theorem sheet_k16_n05_086 (hf : FiniteKK 16 4) {D_k16_n05_086 : Set (cube 4)} (hmeas : MeasurableSet D_k16_n05_086)
    (hasc : D_k16_n05_086 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k16_n05_086, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n05_086)).det = (1417814118400000:ℤ) / (50000^5:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n05_086) ∩ D_k16_n05_086) ≤ (7311675:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n05_086 50000 z_k16_n05_086 (fun i => ExtD.bitHeight 16 18290559 2 0 50000 (z_k16_n05_086 i)) = some 3742748001123842907558611674488000000000000000000000000 := by
    rw [←height_k16_n05_086]
    exact evaluate_k16_n05_086
  have htracks : tracks 16 D_k16_n05_086 (scaleRows 50000 z_k16_n05_086) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 18290559 2 0 50000 (z_k16_n05_086 i))) := by
    exact ExtD.family5_tracks (k := 16) (T := 18290559) (q := 2) (r := 0)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k16_n05_086) (D := D_k16_n05_086)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k16_n05_086 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 3742748001123842907558611674488000000000000000000000000) (A := fun i => ExtD.bitHeight 16 18290559 2 0 50000 (z_k16_n05_086 i)) (Z := z_k16_n05_086) (D := D_k16_n05_086) (t := plan_k16_n05_086)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n05_086 htracks
  exact hp.trans (price_k16_n05_086 hdet)

#print axioms rows_k16_n05_086

#print axioms normalized_k16_n05_086

#print axioms height_k16_n05_086

#print axioms evaluate_k16_n05_086

#print axioms chopped_k16_n05_086

#print axioms price_k16_n05_086

#print axioms sheet_k16_n05_086

set_option maxRecDepth 16384 in
theorem units_k16_n05 : (572235710+26466904632+9111316609+3114447434+1059707843+11692461668+2769096638+4261213444+2481860765+1154+121383429839+2850323766+10647449446+6854002180+1925183162+3007166948+4179331499+5336775333+8395879215+7897481803+17931115485+8398173378+5560055041+7098409848+11178756890+13578575003+30871189958+14441226774+9571630410+12205063762+19216709538+2433586215+6571950855+8389392516+13205983137+1855323552+2462097326+7941505371+24135830357+246501485+327732710+1056693989+3211073052+2686920279+4789356853+3037068669+2873672508+2849060016+265673624+1992214968+1972413891+647336398+414000152+851557018+6395074156+6330212313+2075039088+1328073420+372729620+238644910+372685918+1034179767+3152157320+4217697273+518789237+662564287+1042558016+279279906+1505417774+4586944647+6138411240+756336460+964651561+1518315094+212608707+10133653+67958966+16800242+10766262+15960260+10227487+15990475+10386664+6650266+10401978+10392494+7311675) = rate 16 3 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k16_n05
    (hdet_k16_n05_000 : (fullMatrix (scaleRows 10000 z_k16_n05_000)).det = (-421875000000:ℤ) / (10000^5:ℤ))
    (hdet_k16_n05_001 : (fullMatrix (scaleRows 300000 z_k16_n05_001)).det = (-522159710111204400000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_002 : (fullMatrix (scaleRows 100000 z_k16_n05_002)).det = (725620911100000000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_003 : (fullMatrix (scaleRows 100000 z_k16_n05_003)).det = (-245031825000000000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_004 : (fullMatrix (scaleRows 100000 z_k16_n05_004)).det = (82743750000000000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_005 : (fullMatrix (scaleRows 300000 z_k16_n05_005)).det = (-2525280642046800000000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_006 : (fullMatrix (scaleRows 150000 z_k16_n05_006)).det = (18369597561480000000:ℤ) / (150000^5:ℤ))
    (hdet_k16_n05_007 : (fullMatrix (scaleRows 300000 z_k16_n05_007)).det = (-907970008403304000000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_008 : (fullMatrix (scaleRows 300000 z_k16_n05_008)).det = (539198232263031600000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_009 : (fullMatrix (scaleRows 60000 z_k16_n05_009)).det = (62233920000:ℤ) / (60000^5:ℤ))
    (hdet_k16_n05_010 : (fullMatrix (scaleRows 20000 z_k16_n05_010)).det = (-3521753167680000:ℤ) / (20000^5:ℤ))
    (hdet_k16_n05_011 : (fullMatrix (scaleRows 50000 z_k16_n05_011)).det = (3280895285400000:ℤ) / (50000^5:ℤ))
    (hdet_k16_n05_012 : (fullMatrix (scaleRows 150000 z_k16_n05_012)).det = (-2902965404913000000:ℤ) / (150000^5:ℤ))
    (hdet_k16_n05_013 : (fullMatrix (scaleRows 300000 z_k16_n05_013)).det = (55364931843739200000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_014 : (fullMatrix (scaleRows 300000 z_k16_n05_014)).det = (-14392053695865600000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_015 : (fullMatrix (scaleRows 300000 z_k16_n05_015)).det = (-21847809750624000000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_016 : (fullMatrix (scaleRows 300000 z_k16_n05_016)).det = (-34452938983320000000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_017 : (fullMatrix (scaleRows 300000 z_k16_n05_017)).det = (41873116551552000000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_018 : (fullMatrix (scaleRows 300000 z_k16_n05_018)).det = (-64021245785640000000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_019 : (fullMatrix (scaleRows 300000 z_k16_n05_019)).det = (65128429080000000000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_020 : (fullMatrix (scaleRows 300000 z_k16_n05_020)).det = (-159872735880000000000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_021 : (fullMatrix (scaleRows 300000 z_k16_n05_021)).det = (-64021245785640000000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_022 : (fullMatrix (scaleRows 300000 z_k16_n05_022)).det = (49523909240520000000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_023 : (fullMatrix (scaleRows 150000 z_k16_n05_023)).det = (-1880935709796000000:ℤ) / (150000^5:ℤ))
    (hdet_k16_n05_024 : (fullMatrix (scaleRows 300000 z_k16_n05_024)).det = (92026470290040000000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_025 : (fullMatrix (scaleRows 300000 z_k16_n05_025)).det = (-104144760720000000000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_026 : (fullMatrix (scaleRows 300000 z_k16_n05_026)).det = (255647311920000000000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_027 : (fullMatrix (scaleRows 300000 z_k16_n05_027)).det = (102374299787760000000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_028 : (fullMatrix (scaleRows 300000 z_k16_n05_028)).det = (-79192078645680000000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_029 : (fullMatrix (scaleRows 150000 z_k16_n05_029)).det = (3007743349464000000:ℤ) / (150000^5:ℤ))
    (hdet_k16_n05_030 : (fullMatrix (scaleRows 300000 z_k16_n05_030)).det = (-147156546897360000000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_031 : (fullMatrix (scaleRows 300000 z_k16_n05_031)).det = (14911512109516800000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_032 : (fullMatrix (scaleRows 300000 z_k16_n05_032)).det = (47198117110716000000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_033 : (fullMatrix (scaleRows 300000 z_k16_n05_033)).det = (-57363241485657600000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_034 : (fullMatrix (scaleRows 300000 z_k16_n05_034)).det = (87704629716132000000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_035 : (fullMatrix (scaleRows 300000 z_k16_n05_035)).det = (-14316786339375600000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_036 : (fullMatrix (scaleRows 300000 z_k16_n05_036)).det = (21978765869472000000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_037 : (fullMatrix (scaleRows 300000 z_k16_n05_037)).det = (-70951697568000000000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_038 : (fullMatrix (scaleRows 150000 z_k16_n05_038)).det = (6746508000000000000:ℤ) / (150000^5:ℤ))
    (hdet_k16_n05_039 : (fullMatrix (scaleRows 600000 z_k16_n05_039)).det = (82190473002489600000:ℤ) / (600000^5:ℤ))
    (hdet_k16_n05_040 : (fullMatrix (scaleRows 300000 z_k16_n05_040)).det = (-3416388477120000000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_041 : (fullMatrix (scaleRows 300000 z_k16_n05_041)).det = (11028761280000000000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_042 : (fullMatrix (scaleRows 150000 z_k16_n05_042)).det = (-1048680000000000000:ℤ) / (150000^5:ℤ))
    (hdet_k16_n05_043 : (fullMatrix (scaleRows 10000 z_k16_n05_043)).det = (-8363232020000:ℤ) / (10000^5:ℤ))
    (hdet_k16_n05_044 : (fullMatrix (scaleRows 50000 z_k16_n05_044)).det = (53768856212500000:ℤ) / (50000^5:ℤ))
    (hdet_k16_n05_045 : (fullMatrix (scaleRows 50000 z_k16_n05_045)).det = (-30155680197500000:ℤ) / (50000^5:ℤ))
    (hdet_k16_n05_046 : (fullMatrix (scaleRows 50000 z_k16_n05_046)).det = (30155680197500000:ℤ) / (50000^5:ℤ))
    (hdet_k16_n05_047 : (fullMatrix (scaleRows 50000 z_k16_n05_047)).det = (-30155680197500000:ℤ) / (50000^5:ℤ))
    (hdet_k16_n05_048 : (fullMatrix (scaleRows 50000 z_k16_n05_048)).det = (-3684912114600000:ℤ) / (50000^5:ℤ))
    (hdet_k16_n05_049 : (fullMatrix (scaleRows 50000 z_k16_n05_049)).det = (-23613176015000000:ℤ) / (50000^5:ℤ))
    (hdet_k16_n05_050 : (fullMatrix (scaleRows 50000 z_k16_n05_050)).det = (23613176015000000:ℤ) / (50000^5:ℤ))
    (hdet_k16_n05_051 : (fullMatrix (scaleRows 50000 z_k16_n05_051)).det = (-8058202724000000:ℤ) / (50000^5:ℤ))
    (hdet_k16_n05_052 : (fullMatrix (scaleRows 50000 z_k16_n05_052)).det = (5308270605600000:ℤ) / (50000^5:ℤ))
    (hdet_k16_n05_053 : (fullMatrix (scaleRows 100000 z_k16_n05_053)).det = (367834029681600000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_054 : (fullMatrix (scaleRows 100000 z_k16_n05_054)).det = (2357106334440000000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_055 : (fullMatrix (scaleRows 100000 z_k16_n05_055)).det = (-2357106334440000000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_056 : (fullMatrix (scaleRows 100000 z_k16_n05_056)).det = (804383140704000000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_057 : (fullMatrix (scaleRows 100000 z_k16_n05_057)).det = (-529880362617600000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_058 : (fullMatrix (scaleRows 100000 z_k16_n05_058)).det = (-133902655744000000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_059 : (fullMatrix (scaleRows 100000 z_k16_n05_059)).det = (88207203993600000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_060 : (fullMatrix (scaleRows 100000 z_k16_n05_060)).det = (-133902655744000000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_061 : (fullMatrix (scaleRows 100000 z_k16_n05_061)).det = (400754438656000000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_062 : (fullMatrix (scaleRows 100000 z_k16_n05_062)).det = (-1174341900160000000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_063 : (fullMatrix (scaleRows 100000 z_k16_n05_063)).det = (1575143118120000000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_064 : (fullMatrix (scaleRows 100000 z_k16_n05_064)).det = (-228898744360000000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_065 : (fullMatrix (scaleRows 100000 z_k16_n05_065)).det = (278196986496000000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_066 : (fullMatrix (scaleRows 100000 z_k16_n05_066)).det = (-425344925720000000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_067 : (fullMatrix (scaleRows 100000 z_k16_n05_067)).det = (91390903500800000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_068 : (fullMatrix (scaleRows 100000 z_k16_n05_068)).det = (-549005556172800000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_069 : (fullMatrix (scaleRows 100000 z_k16_n05_069)).det = (1608766281408000000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_070 : (fullMatrix (scaleRows 100000 z_k16_n05_070)).det = (-2157835921956000000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_071 : (fullMatrix (scaleRows 100000 z_k16_n05_071)).det = (313575272868000000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_072 : (fullMatrix (scaleRows 100000 z_k16_n05_072)).det = (-381110417164800000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_073 : (fullMatrix (scaleRows 100000 z_k16_n05_073)).det = (582692803836000000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_074 : (fullMatrix (scaleRows 300000 z_k16_n05_074)).det = (-23113672350548400000:ℤ) / (300000^5:ℤ))
    (hdet_k16_n05_075 : (fullMatrix (scaleRows 600000 z_k16_n05_075)).det = (40596414769670400000:ℤ) / (600000^5:ℤ))
    (hdet_k16_n05_076 : (fullMatrix (scaleRows 100000 z_k16_n05_076)).det = (394586357880000000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_077 : (fullMatrix (scaleRows 100000 z_k16_n05_077)).det = (-105441390912000000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_078 : (fullMatrix (scaleRows 100000 z_k16_n05_078)).det = (69458594572800000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_079 : (fullMatrix (scaleRows 100000 z_k16_n05_079)).det = (97396133120000000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_080 : (fullMatrix (scaleRows 100000 z_k16_n05_080)).det = (-64158851328000000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_081 : (fullMatrix (scaleRows 100000 z_k16_n05_081)).det = (97396133120000000:ℤ) / (100000^5:ℤ))
    (hdet_k16_n05_082 : (fullMatrix (scaleRows 50000 z_k16_n05_082)).det = (-2077330112000000:ℤ) / (50000^5:ℤ))
    (hdet_k16_n05_083 : (fullMatrix (scaleRows 50000 z_k16_n05_083)).det = (1368423052800000:ℤ) / (50000^5:ℤ))
    (hdet_k16_n05_084 : (fullMatrix (scaleRows 50000 z_k16_n05_084)).det = (-2077330112000000:ℤ) / (50000^5:ℤ))
    (hdet_k16_n05_085 : (fullMatrix (scaleRows 50000 z_k16_n05_085)).det = (-2077330112000000:ℤ) / (50000^5:ℤ))
    (hdet_k16_n05_086 : (fullMatrix (scaleRows 50000 z_k16_n05_086)).det = (1417814118400000:ℤ) / (50000^5:ℤ)) :
    (jac (scaleRows 10000 z_k16_n05_000) * (normVol 4 * ((12600685262037253402759912438516761600000000000000000000:ℝ) / treeDenom 5 3 (10^18) 60000000000000))+jac (scaleRows 300000 z_k16_n05_001) * (normVol 4 * ((10297968881138019752165618139048614400000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 100000 z_k16_n05_002) * (normVol 4 * ((1166472075380277871577720564038368000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n05_003) * (normVol 4 * ((1180759663511386145484077851370576640000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n05_004) * (normVol 4 * ((1189745161395901719311646702021070080000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 300000 z_k16_n05_005) * (normVol 4 * ((940693377139901027516151956063232000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 150000 z_k16_n05_006) * (normVol 4 * ((239265610354752151101817402060488000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 300000 z_k16_n05_007) * (normVol 4 * ((953484343806959965778559089728896000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k16_n05_008) * (normVol 4 * ((935148830134296082990061167527744000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 60000 z_k16_n05_009) * (normVol 4 * ((48189758563892260439337641520879360000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 360000000000000))+jac (scaleRows 20000 z_k16_n05_010) * (normVol 4 * ((40983916569992009244818196330746880000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 120000000000000))+jac (scaleRows 50000 z_k16_n05_011) * (normVol 4 * ((630514172499360379180916884191000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 150000 z_k16_n05_012) * (normVol 4 * ((5821642574348903685147346790317200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 300000 z_k16_n05_013) * (normVol 4 * ((25151347048158419635484758983052800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k16_n05_014) * (normVol 4 * ((27176971887936469835599762548021600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k16_n05_015) * (normVol 4 * ((27964136618086168873743678327801600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k16_n05_016) * (normVol 4 * ((24645198834740753157117618946065600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k16_n05_017) * (normVol 4 * ((25893777718137170586614212558051200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k16_n05_018) * (normVol 4 * ((26643657517609541036188915840449600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k16_n05_019) * (normVol 4 * ((24635978257808933723240445323174400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k16_n05_020) * (normVol 4 * ((22786870373686013537152165059468000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k16_n05_021) * (normVol 4 * ((26650937861982397221882397849202400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k16_n05_022) * (normVol 4 * ((22809509854487028783050196403929600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 150000 z_k16_n05_023) * (normVol 4 * ((5990029081645428017215582535334000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 300000 z_k16_n05_024) * (normVol 4 * ((24679282415376858904936411186658400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k16_n05_025) * (normVol 4 * ((26489182180725208654380005162536800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k16_n05_026) * (normVol 4 * ((24533749166931656160259683122517600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k16_n05_027) * (normVol 4 * ((28659256852339986720406641833587200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k16_n05_028) * (normVol 4 * ((24555905843656931610257186443065600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 150000 z_k16_n05_029) * (normVol 4 * ((6440818914280532413646241584175000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 300000 z_k16_n05_030) * (normVol 4 * ((26530853326616989296167164067124000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k16_n05_031) * (normVol 4 * ((33157122379598280878964947638058400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k16_n05_032) * (normVol 4 * ((28289248770597923622968737043342400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k16_n05_033) * (normVol 4 * ((29713144226078416145868140430024000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k16_n05_034) * (normVol 4 * ((30591445612204607233290715598616000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k16_n05_035) * (normVol 4 * ((26328486550356377810875962914040000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k16_n05_036) * (normVol 4 * ((22759027205645074925420108872948800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k16_n05_037) * (normVol 4 * ((22740071426008074821314906895275200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 150000 z_k16_n05_038) * (normVol 4 * ((5678387376641383635594059873412600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 600000 z_k16_n05_039) * (normVol 4 * ((77993751482613751365565274041315200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 300000 z_k16_n05_040) * (normVol 4 * ((19489662594170612679435593371560000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k16_n05_041) * (normVol 4 * ((19465890745037801084991993779265600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 150000 z_k16_n05_042) * (normVol 4 * ((4860142600365095733307743732570600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 10000 z_k16_n05_043) * (normVol 4 * ((2984582812167406946827231939281600000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 60000000000000))+jac (scaleRows 50000 z_k16_n05_044) * (normVol 4 * ((64645668032759620804834419394728000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n05_045) * (normVol 4 * ((73093458424787405846235632160936000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n05_046) * (normVol 4 * ((69160985450665201906803002227824000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n05_047) * (normVol 4 * ((68568633956837973572190900053136000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n05_048) * (normVol 4 * ((52325613936636396896683083610656000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n05_049) * (normVol 4 * ((61231489315196241279322677970944000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n05_050) * (normVol 4 * ((60622895620176604562618618228640000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n05_051) * (normVol 4 * ((58302189718787688679706932689192000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n05_052) * (normVol 4 * ((56603133499719789101457641293704000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 100000 z_k16_n05_053) * (normVol 4 * ((215062567184058180965463839465376000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n05_054) * (normVol 4 * ((252039963480075124677964385877888000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n05_055) * (normVol 4 * ((249483655899789310006708603510944000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n05_056) * (normVol 4 * ((239643867937376733714555482754720000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n05_057) * (normVol 4 * ((232834460474775661090409582457696000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n05_058) * (normVol 4 * ((258587611054511517407573806579200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n05_059) * (normVol 4 * ((251333926915294773904202278851456000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n05_060) * (normVol 4 * ((258557291619475730782380673126752000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n05_061) * (normVol 4 * ((239729066179641117421144748118432000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n05_062) * (normVol 4 * ((249353992314809142000929312863680000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n05_063) * (normVol 4 * ((248747304262512869843330749970592000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n05_064) * (normVol 4 * ((210547721106126146910379471249536000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n05_065) * (normVol 4 * ((221247616129791507418146686934624000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n05_066) * (normVol 4 * ((227699445925151725391308794080736000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n05_067) * (normVol 4 * ((283883215295805383775524624660736000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n05_068) * (normVol 4 * ((254731878049158234694663667370432000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n05_069) * (normVol 4 * ((264870470061541705904785936681344000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n05_070) * (normVol 4 * ((264265555074630429478898880433440000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n05_071) * (normVol 4 * ((224066136390408054498440548287648000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n05_072) * (normVol 4 * ((235137907695817521960588226675584000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n05_073) * (normVol 4 * ((242061239553354828496957749077088000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 300000 z_k16_n05_074) * (normVol 4 * ((1868804510277489297384374575807392000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 600000 z_k16_n05_075) * (normVol 4 * ((6491425201154649990835114166214912000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 100000 z_k16_n05_076) * (normVol 4 * ((15999547124373080818324106640672000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n05_077) * (normVol 4 * ((14801557031996396039935542189792000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n05_078) * (normVol 4 * ((14399318198314692129050335693152000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n05_079) * (normVol 4 * ((15223034120907288120420623354784000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n05_080) * (normVol 4 * ((14808645439556513084735119680672000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n05_081) * (normVol 4 * ((15251854281567388814935411936704000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 50000 z_k16_n05_082) * (normVol 4 * ((3628804680230943357236781178560000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n05_083) * (normVol 4 * ((3527049897783334738538224213824000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n05_084) * (normVol 4 * ((3634154794475133806159041722480000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n05_085) * (normVol 4 * ((3630841347695857766502649585632000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n05_086) * (normVol 4 * ((3742748001123842907558611674488000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))) ≤ (rate 16 3:ℝ) / 10^14 := by
  calc
    _ ≤ ((572235710:ℝ) / 10^14+(26466904632:ℝ) / 10^14+(9111316609:ℝ) / 10^14+(3114447434:ℝ) / 10^14+(1059707843:ℝ) / 10^14+(11692461668:ℝ) / 10^14+(2769096638:ℝ) / 10^14+(4261213444:ℝ) / 10^14+(2481860765:ℝ) / 10^14+(1154:ℝ) / 10^14+(121383429839:ℝ) / 10^14+(2850323766:ℝ) / 10^14+(10647449446:ℝ) / 10^14+(6854002180:ℝ) / 10^14+(1925183162:ℝ) / 10^14+(3007166948:ℝ) / 10^14+(4179331499:ℝ) / 10^14+(5336775333:ℝ) / 10^14+(8395879215:ℝ) / 10^14+(7897481803:ℝ) / 10^14+(17931115485:ℝ) / 10^14+(8398173378:ℝ) / 10^14+(5560055041:ℝ) / 10^14+(7098409848:ℝ) / 10^14+(11178756890:ℝ) / 10^14+(13578575003:ℝ) / 10^14+(30871189958:ℝ) / 10^14+(14441226774:ℝ) / 10^14+(9571630410:ℝ) / 10^14+(12205063762:ℝ) / 10^14+(19216709538:ℝ) / 10^14+(2433586215:ℝ) / 10^14+(6571950855:ℝ) / 10^14+(8389392516:ℝ) / 10^14+(13205983137:ℝ) / 10^14+(1855323552:ℝ) / 10^14+(2462097326:ℝ) / 10^14+(7941505371:ℝ) / 10^14+(24135830357:ℝ) / 10^14+(246501485:ℝ) / 10^14+(327732710:ℝ) / 10^14+(1056693989:ℝ) / 10^14+(3211073052:ℝ) / 10^14+(2686920279:ℝ) / 10^14+(4789356853:ℝ) / 10^14+(3037068669:ℝ) / 10^14+(2873672508:ℝ) / 10^14+(2849060016:ℝ) / 10^14+(265673624:ℝ) / 10^14+(1992214968:ℝ) / 10^14+(1972413891:ℝ) / 10^14+(647336398:ℝ) / 10^14+(414000152:ℝ) / 10^14+(851557018:ℝ) / 10^14+(6395074156:ℝ) / 10^14+(6330212313:ℝ) / 10^14+(2075039088:ℝ) / 10^14+(1328073420:ℝ) / 10^14+(372729620:ℝ) / 10^14+(238644910:ℝ) / 10^14+(372685918:ℝ) / 10^14+(1034179767:ℝ) / 10^14+(3152157320:ℝ) / 10^14+(4217697273:ℝ) / 10^14+(518789237:ℝ) / 10^14+(662564287:ℝ) / 10^14+(1042558016:ℝ) / 10^14+(279279906:ℝ) / 10^14+(1505417774:ℝ) / 10^14+(4586944647:ℝ) / 10^14+(6138411240:ℝ) / 10^14+(756336460:ℝ) / 10^14+(964651561:ℝ) / 10^14+(1518315094:ℝ) / 10^14+(212608707:ℝ) / 10^14+(10133653:ℝ) / 10^14+(67958966:ℝ) / 10^14+(16800242:ℝ) / 10^14+(10766262:ℝ) / 10^14+(15960260:ℝ) / 10^14+(10227487:ℝ) / 10^14+(15990475:ℝ) / 10^14+(10386664:ℝ) / 10^14+(6650266:ℝ) / 10^14+(10401978:ℝ) / 10^14+(10392494:ℝ) / 10^14+(7311675:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k16_n05_000 hdet_k16_n05_000) (price_k16_n05_001 hdet_k16_n05_001)) (price_k16_n05_002 hdet_k16_n05_002)) (price_k16_n05_003 hdet_k16_n05_003)) (price_k16_n05_004 hdet_k16_n05_004)) (price_k16_n05_005 hdet_k16_n05_005)) (price_k16_n05_006 hdet_k16_n05_006)) (price_k16_n05_007 hdet_k16_n05_007)) (price_k16_n05_008 hdet_k16_n05_008)) (price_k16_n05_009 hdet_k16_n05_009)) (price_k16_n05_010 hdet_k16_n05_010)) (price_k16_n05_011 hdet_k16_n05_011)) (price_k16_n05_012 hdet_k16_n05_012)) (price_k16_n05_013 hdet_k16_n05_013)) (price_k16_n05_014 hdet_k16_n05_014)) (price_k16_n05_015 hdet_k16_n05_015)) (price_k16_n05_016 hdet_k16_n05_016)) (price_k16_n05_017 hdet_k16_n05_017)) (price_k16_n05_018 hdet_k16_n05_018)) (price_k16_n05_019 hdet_k16_n05_019)) (price_k16_n05_020 hdet_k16_n05_020)) (price_k16_n05_021 hdet_k16_n05_021)) (price_k16_n05_022 hdet_k16_n05_022)) (price_k16_n05_023 hdet_k16_n05_023)) (price_k16_n05_024 hdet_k16_n05_024)) (price_k16_n05_025 hdet_k16_n05_025)) (price_k16_n05_026 hdet_k16_n05_026)) (price_k16_n05_027 hdet_k16_n05_027)) (price_k16_n05_028 hdet_k16_n05_028)) (price_k16_n05_029 hdet_k16_n05_029)) (price_k16_n05_030 hdet_k16_n05_030)) (price_k16_n05_031 hdet_k16_n05_031)) (price_k16_n05_032 hdet_k16_n05_032)) (price_k16_n05_033 hdet_k16_n05_033)) (price_k16_n05_034 hdet_k16_n05_034)) (price_k16_n05_035 hdet_k16_n05_035)) (price_k16_n05_036 hdet_k16_n05_036)) (price_k16_n05_037 hdet_k16_n05_037)) (price_k16_n05_038 hdet_k16_n05_038)) (price_k16_n05_039 hdet_k16_n05_039)) (price_k16_n05_040 hdet_k16_n05_040)) (price_k16_n05_041 hdet_k16_n05_041)) (price_k16_n05_042 hdet_k16_n05_042)) (price_k16_n05_043 hdet_k16_n05_043)) (price_k16_n05_044 hdet_k16_n05_044)) (price_k16_n05_045 hdet_k16_n05_045)) (price_k16_n05_046 hdet_k16_n05_046)) (price_k16_n05_047 hdet_k16_n05_047)) (price_k16_n05_048 hdet_k16_n05_048)) (price_k16_n05_049 hdet_k16_n05_049)) (price_k16_n05_050 hdet_k16_n05_050)) (price_k16_n05_051 hdet_k16_n05_051)) (price_k16_n05_052 hdet_k16_n05_052)) (price_k16_n05_053 hdet_k16_n05_053)) (price_k16_n05_054 hdet_k16_n05_054)) (price_k16_n05_055 hdet_k16_n05_055)) (price_k16_n05_056 hdet_k16_n05_056)) (price_k16_n05_057 hdet_k16_n05_057)) (price_k16_n05_058 hdet_k16_n05_058)) (price_k16_n05_059 hdet_k16_n05_059)) (price_k16_n05_060 hdet_k16_n05_060)) (price_k16_n05_061 hdet_k16_n05_061)) (price_k16_n05_062 hdet_k16_n05_062)) (price_k16_n05_063 hdet_k16_n05_063)) (price_k16_n05_064 hdet_k16_n05_064)) (price_k16_n05_065 hdet_k16_n05_065)) (price_k16_n05_066 hdet_k16_n05_066)) (price_k16_n05_067 hdet_k16_n05_067)) (price_k16_n05_068 hdet_k16_n05_068)) (price_k16_n05_069 hdet_k16_n05_069)) (price_k16_n05_070 hdet_k16_n05_070)) (price_k16_n05_071 hdet_k16_n05_071)) (price_k16_n05_072 hdet_k16_n05_072)) (price_k16_n05_073 hdet_k16_n05_073)) (price_k16_n05_074 hdet_k16_n05_074)) (price_k16_n05_075 hdet_k16_n05_075)) (price_k16_n05_076 hdet_k16_n05_076)) (price_k16_n05_077 hdet_k16_n05_077)) (price_k16_n05_078 hdet_k16_n05_078)) (price_k16_n05_079 hdet_k16_n05_079)) (price_k16_n05_080 hdet_k16_n05_080)) (price_k16_n05_081 hdet_k16_n05_081)) (price_k16_n05_082 hdet_k16_n05_082)) (price_k16_n05_083 hdet_k16_n05_083)) (price_k16_n05_084 hdet_k16_n05_084)) (price_k16_n05_085 hdet_k16_n05_085)) (price_k16_n05_086 hdet_k16_n05_086)
    _ = _ := by rw [←units_k16_n05]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k16_n05

#print axioms price_group_k16_n05

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k16_n05
    (hf : FiniteKK 16 4)
    {D_k16_n05_000 : Set (cube 4)}
    (hmeas_k16_n05_000 : MeasurableSet D_k16_n05_000)
    (hasc_k16_n05_000 : D_k16_n05_000 ⊆ ascending 4)
    (hgeom_k16_n05_000 : ∀ x ∈ D_k16_n05_000, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 16) (finish x) 3 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_000 : (fullMatrix (scaleRows 10000 z_k16_n05_000)).det = (-421875000000:ℤ) / (10000^5:ℤ))
    {D_k16_n05_001 : Set (cube 4)}
    (hmeas_k16_n05_001 : MeasurableSet D_k16_n05_001)
    (hasc_k16_n05_001 : D_k16_n05_001 ⊆ ascending 4)
    (hgeom_k16_n05_001 : ∀ x ∈ D_k16_n05_001, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 16) (finish x) 3 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_001 : (fullMatrix (scaleRows 300000 z_k16_n05_001)).det = (-522159710111204400000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_002 : Set (cube 4)}
    (hmeas_k16_n05_002 : MeasurableSet D_k16_n05_002)
    (hasc_k16_n05_002 : D_k16_n05_002 ⊆ ascending 4)
    (hgeom_k16_n05_002 : ∀ x ∈ D_k16_n05_002, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 16) (finish x) 3 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_002 : (fullMatrix (scaleRows 100000 z_k16_n05_002)).det = (725620911100000000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_003 : Set (cube 4)}
    (hmeas_k16_n05_003 : MeasurableSet D_k16_n05_003)
    (hasc_k16_n05_003 : D_k16_n05_003 ⊆ ascending 4)
    (hgeom_k16_n05_003 : ∀ x ∈ D_k16_n05_003, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 16) (finish x) 3 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_003 : (fullMatrix (scaleRows 100000 z_k16_n05_003)).det = (-245031825000000000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_004 : Set (cube 4)}
    (hmeas_k16_n05_004 : MeasurableSet D_k16_n05_004)
    (hasc_k16_n05_004 : D_k16_n05_004 ⊆ ascending 4)
    (hgeom_k16_n05_004 : ∀ x ∈ D_k16_n05_004, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 16) (finish x) 3 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_004 : (fullMatrix (scaleRows 100000 z_k16_n05_004)).det = (82743750000000000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_005 : Set (cube 4)}
    (hmeas_k16_n05_005 : MeasurableSet D_k16_n05_005)
    (hasc_k16_n05_005 : D_k16_n05_005 ⊆ ascending 4)
    (hgeom_k16_n05_005 : ∀ x ∈ D_k16_n05_005, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 16) (finish x) 4 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_005 : (fullMatrix (scaleRows 300000 z_k16_n05_005)).det = (-2525280642046800000000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_006 : Set (cube 4)}
    (hmeas_k16_n05_006 : MeasurableSet D_k16_n05_006)
    (hasc_k16_n05_006 : D_k16_n05_006 ⊆ ascending 4)
    (hgeom_k16_n05_006 : ∀ x ∈ D_k16_n05_006, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 16) (finish x) 4 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_006 : (fullMatrix (scaleRows 150000 z_k16_n05_006)).det = (18369597561480000000:ℤ) / (150000^5:ℤ))
    {D_k16_n05_007 : Set (cube 4)}
    (hmeas_k16_n05_007 : MeasurableSet D_k16_n05_007)
    (hasc_k16_n05_007 : D_k16_n05_007 ⊆ ascending 4)
    (hgeom_k16_n05_007 : ∀ x ∈ D_k16_n05_007, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 16) (finish x) 4 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_007 : (fullMatrix (scaleRows 300000 z_k16_n05_007)).det = (-907970008403304000000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_008 : Set (cube 4)}
    (hmeas_k16_n05_008 : MeasurableSet D_k16_n05_008)
    (hasc_k16_n05_008 : D_k16_n05_008 ⊆ ascending 4)
    (hgeom_k16_n05_008 : ∀ x ∈ D_k16_n05_008, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 16) (finish x) 4 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_008 : (fullMatrix (scaleRows 300000 z_k16_n05_008)).det = (539198232263031600000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_009 : Set (cube 4)}
    (hmeas_k16_n05_009 : MeasurableSet D_k16_n05_009)
    (hasc_k16_n05_009 : D_k16_n05_009 ⊆ ascending 4)
    (hgeom_k16_n05_009 : ∀ x ∈ D_k16_n05_009, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_1 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_009 : (fullMatrix (scaleRows 60000 z_k16_n05_009)).det = (62233920000:ℤ) / (60000^5:ℤ))
    {D_k16_n05_010 : Set (cube 4)}
    (hmeas_k16_n05_010 : MeasurableSet D_k16_n05_010)
    (hasc_k16_n05_010 : D_k16_n05_010 ⊆ ascending 4)
    (hgeom_k16_n05_010 : ∀ x ∈ D_k16_n05_010, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 16) (finish x) 3 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_010 : (fullMatrix (scaleRows 20000 z_k16_n05_010)).det = (-3521753167680000:ℤ) / (20000^5:ℤ))
    {D_k16_n05_011 : Set (cube 4)}
    (hmeas_k16_n05_011 : MeasurableSet D_k16_n05_011)
    (hasc_k16_n05_011 : D_k16_n05_011 ⊆ ascending 4)
    (hgeom_k16_n05_011 : ∀ x ∈ D_k16_n05_011, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_011 : (fullMatrix (scaleRows 50000 z_k16_n05_011)).det = (3280895285400000:ℤ) / (50000^5:ℤ))
    {D_k16_n05_012 : Set (cube 4)}
    (hmeas_k16_n05_012 : MeasurableSet D_k16_n05_012)
    (hasc_k16_n05_012 : D_k16_n05_012 ⊆ ascending 4)
    (hgeom_k16_n05_012 : ∀ x ∈ D_k16_n05_012, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_012 : (fullMatrix (scaleRows 150000 z_k16_n05_012)).det = (-2902965404913000000:ℤ) / (150000^5:ℤ))
    {D_k16_n05_013 : Set (cube 4)}
    (hmeas_k16_n05_013 : MeasurableSet D_k16_n05_013)
    (hasc_k16_n05_013 : D_k16_n05_013 ⊆ ascending 4)
    (hgeom_k16_n05_013 : ∀ x ∈ D_k16_n05_013, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_013 : (fullMatrix (scaleRows 300000 z_k16_n05_013)).det = (55364931843739200000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_014 : Set (cube 4)}
    (hmeas_k16_n05_014 : MeasurableSet D_k16_n05_014)
    (hasc_k16_n05_014 : D_k16_n05_014 ⊆ ascending 4)
    (hgeom_k16_n05_014 : ∀ x ∈ D_k16_n05_014, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_014 : (fullMatrix (scaleRows 300000 z_k16_n05_014)).det = (-14392053695865600000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_015 : Set (cube 4)}
    (hmeas_k16_n05_015 : MeasurableSet D_k16_n05_015)
    (hasc_k16_n05_015 : D_k16_n05_015 ⊆ ascending 4)
    (hgeom_k16_n05_015 : ∀ x ∈ D_k16_n05_015, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_015 : (fullMatrix (scaleRows 300000 z_k16_n05_015)).det = (-21847809750624000000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_016 : Set (cube 4)}
    (hmeas_k16_n05_016 : MeasurableSet D_k16_n05_016)
    (hasc_k16_n05_016 : D_k16_n05_016 ⊆ ascending 4)
    (hgeom_k16_n05_016 : ∀ x ∈ D_k16_n05_016, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_016 : (fullMatrix (scaleRows 300000 z_k16_n05_016)).det = (-34452938983320000000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_017 : Set (cube 4)}
    (hmeas_k16_n05_017 : MeasurableSet D_k16_n05_017)
    (hasc_k16_n05_017 : D_k16_n05_017 ⊆ ascending 4)
    (hgeom_k16_n05_017 : ∀ x ∈ D_k16_n05_017, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_017 : (fullMatrix (scaleRows 300000 z_k16_n05_017)).det = (41873116551552000000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_018 : Set (cube 4)}
    (hmeas_k16_n05_018 : MeasurableSet D_k16_n05_018)
    (hasc_k16_n05_018 : D_k16_n05_018 ⊆ ascending 4)
    (hgeom_k16_n05_018 : ∀ x ∈ D_k16_n05_018, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_018 : (fullMatrix (scaleRows 300000 z_k16_n05_018)).det = (-64021245785640000000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_019 : Set (cube 4)}
    (hmeas_k16_n05_019 : MeasurableSet D_k16_n05_019)
    (hasc_k16_n05_019 : D_k16_n05_019 ⊆ ascending 4)
    (hgeom_k16_n05_019 : ∀ x ∈ D_k16_n05_019, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_019 : (fullMatrix (scaleRows 300000 z_k16_n05_019)).det = (65128429080000000000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_020 : Set (cube 4)}
    (hmeas_k16_n05_020 : MeasurableSet D_k16_n05_020)
    (hasc_k16_n05_020 : D_k16_n05_020 ⊆ ascending 4)
    (hgeom_k16_n05_020 : ∀ x ∈ D_k16_n05_020, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_020 : (fullMatrix (scaleRows 300000 z_k16_n05_020)).det = (-159872735880000000000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_021 : Set (cube 4)}
    (hmeas_k16_n05_021 : MeasurableSet D_k16_n05_021)
    (hasc_k16_n05_021 : D_k16_n05_021 ⊆ ascending 4)
    (hgeom_k16_n05_021 : ∀ x ∈ D_k16_n05_021, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_021 : (fullMatrix (scaleRows 300000 z_k16_n05_021)).det = (-64021245785640000000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_022 : Set (cube 4)}
    (hmeas_k16_n05_022 : MeasurableSet D_k16_n05_022)
    (hasc_k16_n05_022 : D_k16_n05_022 ⊆ ascending 4)
    (hgeom_k16_n05_022 : ∀ x ∈ D_k16_n05_022, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_022 : (fullMatrix (scaleRows 300000 z_k16_n05_022)).det = (49523909240520000000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_023 : Set (cube 4)}
    (hmeas_k16_n05_023 : MeasurableSet D_k16_n05_023)
    (hasc_k16_n05_023 : D_k16_n05_023 ⊆ ascending 4)
    (hgeom_k16_n05_023 : ∀ x ∈ D_k16_n05_023, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_023 : (fullMatrix (scaleRows 150000 z_k16_n05_023)).det = (-1880935709796000000:ℤ) / (150000^5:ℤ))
    {D_k16_n05_024 : Set (cube 4)}
    (hmeas_k16_n05_024 : MeasurableSet D_k16_n05_024)
    (hasc_k16_n05_024 : D_k16_n05_024 ⊆ ascending 4)
    (hgeom_k16_n05_024 : ∀ x ∈ D_k16_n05_024, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_024 : (fullMatrix (scaleRows 300000 z_k16_n05_024)).det = (92026470290040000000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_025 : Set (cube 4)}
    (hmeas_k16_n05_025 : MeasurableSet D_k16_n05_025)
    (hasc_k16_n05_025 : D_k16_n05_025 ⊆ ascending 4)
    (hgeom_k16_n05_025 : ∀ x ∈ D_k16_n05_025, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_025 : (fullMatrix (scaleRows 300000 z_k16_n05_025)).det = (-104144760720000000000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_026 : Set (cube 4)}
    (hmeas_k16_n05_026 : MeasurableSet D_k16_n05_026)
    (hasc_k16_n05_026 : D_k16_n05_026 ⊆ ascending 4)
    (hgeom_k16_n05_026 : ∀ x ∈ D_k16_n05_026, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_026 : (fullMatrix (scaleRows 300000 z_k16_n05_026)).det = (255647311920000000000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_027 : Set (cube 4)}
    (hmeas_k16_n05_027 : MeasurableSet D_k16_n05_027)
    (hasc_k16_n05_027 : D_k16_n05_027 ⊆ ascending 4)
    (hgeom_k16_n05_027 : ∀ x ∈ D_k16_n05_027, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_027 : (fullMatrix (scaleRows 300000 z_k16_n05_027)).det = (102374299787760000000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_028 : Set (cube 4)}
    (hmeas_k16_n05_028 : MeasurableSet D_k16_n05_028)
    (hasc_k16_n05_028 : D_k16_n05_028 ⊆ ascending 4)
    (hgeom_k16_n05_028 : ∀ x ∈ D_k16_n05_028, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_028 : (fullMatrix (scaleRows 300000 z_k16_n05_028)).det = (-79192078645680000000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_029 : Set (cube 4)}
    (hmeas_k16_n05_029 : MeasurableSet D_k16_n05_029)
    (hasc_k16_n05_029 : D_k16_n05_029 ⊆ ascending 4)
    (hgeom_k16_n05_029 : ∀ x ∈ D_k16_n05_029, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_029 : (fullMatrix (scaleRows 150000 z_k16_n05_029)).det = (3007743349464000000:ℤ) / (150000^5:ℤ))
    {D_k16_n05_030 : Set (cube 4)}
    (hmeas_k16_n05_030 : MeasurableSet D_k16_n05_030)
    (hasc_k16_n05_030 : D_k16_n05_030 ⊆ ascending 4)
    (hgeom_k16_n05_030 : ∀ x ∈ D_k16_n05_030, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_030 : (fullMatrix (scaleRows 300000 z_k16_n05_030)).det = (-147156546897360000000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_031 : Set (cube 4)}
    (hmeas_k16_n05_031 : MeasurableSet D_k16_n05_031)
    (hasc_k16_n05_031 : D_k16_n05_031 ⊆ ascending 4)
    (hgeom_k16_n05_031 : ∀ x ∈ D_k16_n05_031, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_031 : (fullMatrix (scaleRows 300000 z_k16_n05_031)).det = (14911512109516800000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_032 : Set (cube 4)}
    (hmeas_k16_n05_032 : MeasurableSet D_k16_n05_032)
    (hasc_k16_n05_032 : D_k16_n05_032 ⊆ ascending 4)
    (hgeom_k16_n05_032 : ∀ x ∈ D_k16_n05_032, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_032 : (fullMatrix (scaleRows 300000 z_k16_n05_032)).det = (47198117110716000000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_033 : Set (cube 4)}
    (hmeas_k16_n05_033 : MeasurableSet D_k16_n05_033)
    (hasc_k16_n05_033 : D_k16_n05_033 ⊆ ascending 4)
    (hgeom_k16_n05_033 : ∀ x ∈ D_k16_n05_033, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_033 : (fullMatrix (scaleRows 300000 z_k16_n05_033)).det = (-57363241485657600000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_034 : Set (cube 4)}
    (hmeas_k16_n05_034 : MeasurableSet D_k16_n05_034)
    (hasc_k16_n05_034 : D_k16_n05_034 ⊆ ascending 4)
    (hgeom_k16_n05_034 : ∀ x ∈ D_k16_n05_034, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_034 : (fullMatrix (scaleRows 300000 z_k16_n05_034)).det = (87704629716132000000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_035 : Set (cube 4)}
    (hmeas_k16_n05_035 : MeasurableSet D_k16_n05_035)
    (hasc_k16_n05_035 : D_k16_n05_035 ⊆ ascending 4)
    (hgeom_k16_n05_035 : ∀ x ∈ D_k16_n05_035, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_035 : (fullMatrix (scaleRows 300000 z_k16_n05_035)).det = (-14316786339375600000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_036 : Set (cube 4)}
    (hmeas_k16_n05_036 : MeasurableSet D_k16_n05_036)
    (hasc_k16_n05_036 : D_k16_n05_036 ⊆ ascending 4)
    (hgeom_k16_n05_036 : ∀ x ∈ D_k16_n05_036, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_036 : (fullMatrix (scaleRows 300000 z_k16_n05_036)).det = (21978765869472000000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_037 : Set (cube 4)}
    (hmeas_k16_n05_037 : MeasurableSet D_k16_n05_037)
    (hasc_k16_n05_037 : D_k16_n05_037 ⊆ ascending 4)
    (hgeom_k16_n05_037 : ∀ x ∈ D_k16_n05_037, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_037 : (fullMatrix (scaleRows 300000 z_k16_n05_037)).det = (-70951697568000000000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_038 : Set (cube 4)}
    (hmeas_k16_n05_038 : MeasurableSet D_k16_n05_038)
    (hasc_k16_n05_038 : D_k16_n05_038 ⊆ ascending 4)
    (hgeom_k16_n05_038 : ∀ x ∈ D_k16_n05_038, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_038 : (fullMatrix (scaleRows 150000 z_k16_n05_038)).det = (6746508000000000000:ℤ) / (150000^5:ℤ))
    {D_k16_n05_039 : Set (cube 4)}
    (hmeas_k16_n05_039 : MeasurableSet D_k16_n05_039)
    (hasc_k16_n05_039 : D_k16_n05_039 ⊆ ascending 4)
    (hgeom_k16_n05_039 : ∀ x ∈ D_k16_n05_039, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_039 : (fullMatrix (scaleRows 600000 z_k16_n05_039)).det = (82190473002489600000:ℤ) / (600000^5:ℤ))
    {D_k16_n05_040 : Set (cube 4)}
    (hmeas_k16_n05_040 : MeasurableSet D_k16_n05_040)
    (hasc_k16_n05_040 : D_k16_n05_040 ⊆ ascending 4)
    (hgeom_k16_n05_040 : ∀ x ∈ D_k16_n05_040, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_040 : (fullMatrix (scaleRows 300000 z_k16_n05_040)).det = (-3416388477120000000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_041 : Set (cube 4)}
    (hmeas_k16_n05_041 : MeasurableSet D_k16_n05_041)
    (hasc_k16_n05_041 : D_k16_n05_041 ⊆ ascending 4)
    (hgeom_k16_n05_041 : ∀ x ∈ D_k16_n05_041, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_041 : (fullMatrix (scaleRows 300000 z_k16_n05_041)).det = (11028761280000000000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_042 : Set (cube 4)}
    (hmeas_k16_n05_042 : MeasurableSet D_k16_n05_042)
    (hasc_k16_n05_042 : D_k16_n05_042 ⊆ ascending 4)
    (hgeom_k16_n05_042 : ∀ x ∈ D_k16_n05_042, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_042 : (fullMatrix (scaleRows 150000 z_k16_n05_042)).det = (-1048680000000000000:ℤ) / (150000^5:ℤ))
    {D_k16_n05_043 : Set (cube 4)}
    (hmeas_k16_n05_043 : MeasurableSet D_k16_n05_043)
    (hasc_k16_n05_043 : D_k16_n05_043 ⊆ ascending 4)
    (hgeom_k16_n05_043 : ∀ x ∈ D_k16_n05_043, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_043 : (fullMatrix (scaleRows 10000 z_k16_n05_043)).det = (-8363232020000:ℤ) / (10000^5:ℤ))
    {D_k16_n05_044 : Set (cube 4)}
    (hmeas_k16_n05_044 : MeasurableSet D_k16_n05_044)
    (hasc_k16_n05_044 : D_k16_n05_044 ⊆ ascending 4)
    (hgeom_k16_n05_044 : ∀ x ∈ D_k16_n05_044, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_044 : (fullMatrix (scaleRows 50000 z_k16_n05_044)).det = (53768856212500000:ℤ) / (50000^5:ℤ))
    {D_k16_n05_045 : Set (cube 4)}
    (hmeas_k16_n05_045 : MeasurableSet D_k16_n05_045)
    (hasc_k16_n05_045 : D_k16_n05_045 ⊆ ascending 4)
    (hgeom_k16_n05_045 : ∀ x ∈ D_k16_n05_045, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_045 : (fullMatrix (scaleRows 50000 z_k16_n05_045)).det = (-30155680197500000:ℤ) / (50000^5:ℤ))
    {D_k16_n05_046 : Set (cube 4)}
    (hmeas_k16_n05_046 : MeasurableSet D_k16_n05_046)
    (hasc_k16_n05_046 : D_k16_n05_046 ⊆ ascending 4)
    (hgeom_k16_n05_046 : ∀ x ∈ D_k16_n05_046, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_046 : (fullMatrix (scaleRows 50000 z_k16_n05_046)).det = (30155680197500000:ℤ) / (50000^5:ℤ))
    {D_k16_n05_047 : Set (cube 4)}
    (hmeas_k16_n05_047 : MeasurableSet D_k16_n05_047)
    (hasc_k16_n05_047 : D_k16_n05_047 ⊆ ascending 4)
    (hgeom_k16_n05_047 : ∀ x ∈ D_k16_n05_047, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_047 : (fullMatrix (scaleRows 50000 z_k16_n05_047)).det = (-30155680197500000:ℤ) / (50000^5:ℤ))
    {D_k16_n05_048 : Set (cube 4)}
    (hmeas_k16_n05_048 : MeasurableSet D_k16_n05_048)
    (hasc_k16_n05_048 : D_k16_n05_048 ⊆ ascending 4)
    (hgeom_k16_n05_048 : ∀ x ∈ D_k16_n05_048, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_048 : (fullMatrix (scaleRows 50000 z_k16_n05_048)).det = (-3684912114600000:ℤ) / (50000^5:ℤ))
    {D_k16_n05_049 : Set (cube 4)}
    (hmeas_k16_n05_049 : MeasurableSet D_k16_n05_049)
    (hasc_k16_n05_049 : D_k16_n05_049 ⊆ ascending 4)
    (hgeom_k16_n05_049 : ∀ x ∈ D_k16_n05_049, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_049 : (fullMatrix (scaleRows 50000 z_k16_n05_049)).det = (-23613176015000000:ℤ) / (50000^5:ℤ))
    {D_k16_n05_050 : Set (cube 4)}
    (hmeas_k16_n05_050 : MeasurableSet D_k16_n05_050)
    (hasc_k16_n05_050 : D_k16_n05_050 ⊆ ascending 4)
    (hgeom_k16_n05_050 : ∀ x ∈ D_k16_n05_050, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_050 : (fullMatrix (scaleRows 50000 z_k16_n05_050)).det = (23613176015000000:ℤ) / (50000^5:ℤ))
    {D_k16_n05_051 : Set (cube 4)}
    (hmeas_k16_n05_051 : MeasurableSet D_k16_n05_051)
    (hasc_k16_n05_051 : D_k16_n05_051 ⊆ ascending 4)
    (hgeom_k16_n05_051 : ∀ x ∈ D_k16_n05_051, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_051 : (fullMatrix (scaleRows 50000 z_k16_n05_051)).det = (-8058202724000000:ℤ) / (50000^5:ℤ))
    {D_k16_n05_052 : Set (cube 4)}
    (hmeas_k16_n05_052 : MeasurableSet D_k16_n05_052)
    (hasc_k16_n05_052 : D_k16_n05_052 ⊆ ascending 4)
    (hgeom_k16_n05_052 : ∀ x ∈ D_k16_n05_052, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_052 : (fullMatrix (scaleRows 50000 z_k16_n05_052)).det = (5308270605600000:ℤ) / (50000^5:ℤ))
    {D_k16_n05_053 : Set (cube 4)}
    (hmeas_k16_n05_053 : MeasurableSet D_k16_n05_053)
    (hasc_k16_n05_053 : D_k16_n05_053 ⊆ ascending 4)
    (hgeom_k16_n05_053 : ∀ x ∈ D_k16_n05_053, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_053 : (fullMatrix (scaleRows 100000 z_k16_n05_053)).det = (367834029681600000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_054 : Set (cube 4)}
    (hmeas_k16_n05_054 : MeasurableSet D_k16_n05_054)
    (hasc_k16_n05_054 : D_k16_n05_054 ⊆ ascending 4)
    (hgeom_k16_n05_054 : ∀ x ∈ D_k16_n05_054, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_054 : (fullMatrix (scaleRows 100000 z_k16_n05_054)).det = (2357106334440000000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_055 : Set (cube 4)}
    (hmeas_k16_n05_055 : MeasurableSet D_k16_n05_055)
    (hasc_k16_n05_055 : D_k16_n05_055 ⊆ ascending 4)
    (hgeom_k16_n05_055 : ∀ x ∈ D_k16_n05_055, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_055 : (fullMatrix (scaleRows 100000 z_k16_n05_055)).det = (-2357106334440000000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_056 : Set (cube 4)}
    (hmeas_k16_n05_056 : MeasurableSet D_k16_n05_056)
    (hasc_k16_n05_056 : D_k16_n05_056 ⊆ ascending 4)
    (hgeom_k16_n05_056 : ∀ x ∈ D_k16_n05_056, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_056 : (fullMatrix (scaleRows 100000 z_k16_n05_056)).det = (804383140704000000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_057 : Set (cube 4)}
    (hmeas_k16_n05_057 : MeasurableSet D_k16_n05_057)
    (hasc_k16_n05_057 : D_k16_n05_057 ⊆ ascending 4)
    (hgeom_k16_n05_057 : ∀ x ∈ D_k16_n05_057, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_057 : (fullMatrix (scaleRows 100000 z_k16_n05_057)).det = (-529880362617600000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_058 : Set (cube 4)}
    (hmeas_k16_n05_058 : MeasurableSet D_k16_n05_058)
    (hasc_k16_n05_058 : D_k16_n05_058 ⊆ ascending 4)
    (hgeom_k16_n05_058 : ∀ x ∈ D_k16_n05_058, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_058 : (fullMatrix (scaleRows 100000 z_k16_n05_058)).det = (-133902655744000000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_059 : Set (cube 4)}
    (hmeas_k16_n05_059 : MeasurableSet D_k16_n05_059)
    (hasc_k16_n05_059 : D_k16_n05_059 ⊆ ascending 4)
    (hgeom_k16_n05_059 : ∀ x ∈ D_k16_n05_059, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_059 : (fullMatrix (scaleRows 100000 z_k16_n05_059)).det = (88207203993600000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_060 : Set (cube 4)}
    (hmeas_k16_n05_060 : MeasurableSet D_k16_n05_060)
    (hasc_k16_n05_060 : D_k16_n05_060 ⊆ ascending 4)
    (hgeom_k16_n05_060 : ∀ x ∈ D_k16_n05_060, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_060 : (fullMatrix (scaleRows 100000 z_k16_n05_060)).det = (-133902655744000000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_061 : Set (cube 4)}
    (hmeas_k16_n05_061 : MeasurableSet D_k16_n05_061)
    (hasc_k16_n05_061 : D_k16_n05_061 ⊆ ascending 4)
    (hgeom_k16_n05_061 : ∀ x ∈ D_k16_n05_061, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_061 : (fullMatrix (scaleRows 100000 z_k16_n05_061)).det = (400754438656000000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_062 : Set (cube 4)}
    (hmeas_k16_n05_062 : MeasurableSet D_k16_n05_062)
    (hasc_k16_n05_062 : D_k16_n05_062 ⊆ ascending 4)
    (hgeom_k16_n05_062 : ∀ x ∈ D_k16_n05_062, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_062 : (fullMatrix (scaleRows 100000 z_k16_n05_062)).det = (-1174341900160000000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_063 : Set (cube 4)}
    (hmeas_k16_n05_063 : MeasurableSet D_k16_n05_063)
    (hasc_k16_n05_063 : D_k16_n05_063 ⊆ ascending 4)
    (hgeom_k16_n05_063 : ∀ x ∈ D_k16_n05_063, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_063 : (fullMatrix (scaleRows 100000 z_k16_n05_063)).det = (1575143118120000000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_064 : Set (cube 4)}
    (hmeas_k16_n05_064 : MeasurableSet D_k16_n05_064)
    (hasc_k16_n05_064 : D_k16_n05_064 ⊆ ascending 4)
    (hgeom_k16_n05_064 : ∀ x ∈ D_k16_n05_064, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_064 : (fullMatrix (scaleRows 100000 z_k16_n05_064)).det = (-228898744360000000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_065 : Set (cube 4)}
    (hmeas_k16_n05_065 : MeasurableSet D_k16_n05_065)
    (hasc_k16_n05_065 : D_k16_n05_065 ⊆ ascending 4)
    (hgeom_k16_n05_065 : ∀ x ∈ D_k16_n05_065, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_065 : (fullMatrix (scaleRows 100000 z_k16_n05_065)).det = (278196986496000000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_066 : Set (cube 4)}
    (hmeas_k16_n05_066 : MeasurableSet D_k16_n05_066)
    (hasc_k16_n05_066 : D_k16_n05_066 ⊆ ascending 4)
    (hgeom_k16_n05_066 : ∀ x ∈ D_k16_n05_066, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_066 : (fullMatrix (scaleRows 100000 z_k16_n05_066)).det = (-425344925720000000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_067 : Set (cube 4)}
    (hmeas_k16_n05_067 : MeasurableSet D_k16_n05_067)
    (hasc_k16_n05_067 : D_k16_n05_067 ⊆ ascending 4)
    (hgeom_k16_n05_067 : ∀ x ∈ D_k16_n05_067, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_067 : (fullMatrix (scaleRows 100000 z_k16_n05_067)).det = (91390903500800000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_068 : Set (cube 4)}
    (hmeas_k16_n05_068 : MeasurableSet D_k16_n05_068)
    (hasc_k16_n05_068 : D_k16_n05_068 ⊆ ascending 4)
    (hgeom_k16_n05_068 : ∀ x ∈ D_k16_n05_068, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_068 : (fullMatrix (scaleRows 100000 z_k16_n05_068)).det = (-549005556172800000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_069 : Set (cube 4)}
    (hmeas_k16_n05_069 : MeasurableSet D_k16_n05_069)
    (hasc_k16_n05_069 : D_k16_n05_069 ⊆ ascending 4)
    (hgeom_k16_n05_069 : ∀ x ∈ D_k16_n05_069, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_069 : (fullMatrix (scaleRows 100000 z_k16_n05_069)).det = (1608766281408000000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_070 : Set (cube 4)}
    (hmeas_k16_n05_070 : MeasurableSet D_k16_n05_070)
    (hasc_k16_n05_070 : D_k16_n05_070 ⊆ ascending 4)
    (hgeom_k16_n05_070 : ∀ x ∈ D_k16_n05_070, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_070 : (fullMatrix (scaleRows 100000 z_k16_n05_070)).det = (-2157835921956000000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_071 : Set (cube 4)}
    (hmeas_k16_n05_071 : MeasurableSet D_k16_n05_071)
    (hasc_k16_n05_071 : D_k16_n05_071 ⊆ ascending 4)
    (hgeom_k16_n05_071 : ∀ x ∈ D_k16_n05_071, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_071 : (fullMatrix (scaleRows 100000 z_k16_n05_071)).det = (313575272868000000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_072 : Set (cube 4)}
    (hmeas_k16_n05_072 : MeasurableSet D_k16_n05_072)
    (hasc_k16_n05_072 : D_k16_n05_072 ⊆ ascending 4)
    (hgeom_k16_n05_072 : ∀ x ∈ D_k16_n05_072, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_072 : (fullMatrix (scaleRows 100000 z_k16_n05_072)).det = (-381110417164800000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_073 : Set (cube 4)}
    (hmeas_k16_n05_073 : MeasurableSet D_k16_n05_073)
    (hasc_k16_n05_073 : D_k16_n05_073 ⊆ ascending 4)
    (hgeom_k16_n05_073 : ∀ x ∈ D_k16_n05_073, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_073 : (fullMatrix (scaleRows 100000 z_k16_n05_073)).det = (582692803836000000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_074 : Set (cube 4)}
    (hmeas_k16_n05_074 : MeasurableSet D_k16_n05_074)
    (hasc_k16_n05_074 : D_k16_n05_074 ⊆ ascending 4)
    (hgeom_k16_n05_074 : ∀ x ∈ D_k16_n05_074, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_074 : (fullMatrix (scaleRows 300000 z_k16_n05_074)).det = (-23113672350548400000:ℤ) / (300000^5:ℤ))
    {D_k16_n05_075 : Set (cube 4)}
    (hmeas_k16_n05_075 : MeasurableSet D_k16_n05_075)
    (hasc_k16_n05_075 : D_k16_n05_075 ⊆ ascending 4)
    (hgeom_k16_n05_075 : ∀ x ∈ D_k16_n05_075, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_075 : (fullMatrix (scaleRows 600000 z_k16_n05_075)).det = (40596414769670400000:ℤ) / (600000^5:ℤ))
    {D_k16_n05_076 : Set (cube 4)}
    (hmeas_k16_n05_076 : MeasurableSet D_k16_n05_076)
    (hasc_k16_n05_076 : D_k16_n05_076 ⊆ ascending 4)
    (hgeom_k16_n05_076 : ∀ x ∈ D_k16_n05_076, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_076 : (fullMatrix (scaleRows 100000 z_k16_n05_076)).det = (394586357880000000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_077 : Set (cube 4)}
    (hmeas_k16_n05_077 : MeasurableSet D_k16_n05_077)
    (hasc_k16_n05_077 : D_k16_n05_077 ⊆ ascending 4)
    (hgeom_k16_n05_077 : ∀ x ∈ D_k16_n05_077, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_077 : (fullMatrix (scaleRows 100000 z_k16_n05_077)).det = (-105441390912000000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_078 : Set (cube 4)}
    (hmeas_k16_n05_078 : MeasurableSet D_k16_n05_078)
    (hasc_k16_n05_078 : D_k16_n05_078 ⊆ ascending 4)
    (hgeom_k16_n05_078 : ∀ x ∈ D_k16_n05_078, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_078 : (fullMatrix (scaleRows 100000 z_k16_n05_078)).det = (69458594572800000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_079 : Set (cube 4)}
    (hmeas_k16_n05_079 : MeasurableSet D_k16_n05_079)
    (hasc_k16_n05_079 : D_k16_n05_079 ⊆ ascending 4)
    (hgeom_k16_n05_079 : ∀ x ∈ D_k16_n05_079, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_079 : (fullMatrix (scaleRows 100000 z_k16_n05_079)).det = (97396133120000000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_080 : Set (cube 4)}
    (hmeas_k16_n05_080 : MeasurableSet D_k16_n05_080)
    (hasc_k16_n05_080 : D_k16_n05_080 ⊆ ascending 4)
    (hgeom_k16_n05_080 : ∀ x ∈ D_k16_n05_080, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_080 : (fullMatrix (scaleRows 100000 z_k16_n05_080)).det = (-64158851328000000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_081 : Set (cube 4)}
    (hmeas_k16_n05_081 : MeasurableSet D_k16_n05_081)
    (hasc_k16_n05_081 : D_k16_n05_081 ⊆ ascending 4)
    (hgeom_k16_n05_081 : ∀ x ∈ D_k16_n05_081, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_081 : (fullMatrix (scaleRows 100000 z_k16_n05_081)).det = (97396133120000000:ℤ) / (100000^5:ℤ))
    {D_k16_n05_082 : Set (cube 4)}
    (hmeas_k16_n05_082 : MeasurableSet D_k16_n05_082)
    (hasc_k16_n05_082 : D_k16_n05_082 ⊆ ascending 4)
    (hgeom_k16_n05_082 : ∀ x ∈ D_k16_n05_082, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_082 : (fullMatrix (scaleRows 50000 z_k16_n05_082)).det = (-2077330112000000:ℤ) / (50000^5:ℤ))
    {D_k16_n05_083 : Set (cube 4)}
    (hmeas_k16_n05_083 : MeasurableSet D_k16_n05_083)
    (hasc_k16_n05_083 : D_k16_n05_083 ⊆ ascending 4)
    (hgeom_k16_n05_083 : ∀ x ∈ D_k16_n05_083, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_083 : (fullMatrix (scaleRows 50000 z_k16_n05_083)).det = (1368423052800000:ℤ) / (50000^5:ℤ))
    {D_k16_n05_084 : Set (cube 4)}
    (hmeas_k16_n05_084 : MeasurableSet D_k16_n05_084)
    (hasc_k16_n05_084 : D_k16_n05_084 ⊆ ascending 4)
    (hgeom_k16_n05_084 : ∀ x ∈ D_k16_n05_084, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_084 : (fullMatrix (scaleRows 50000 z_k16_n05_084)).det = (-2077330112000000:ℤ) / (50000^5:ℤ))
    {D_k16_n05_085 : Set (cube 4)}
    (hmeas_k16_n05_085 : MeasurableSet D_k16_n05_085)
    (hasc_k16_n05_085 : D_k16_n05_085 ⊆ ascending 4)
    (hgeom_k16_n05_085 : ∀ x ∈ D_k16_n05_085, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_085 : (fullMatrix (scaleRows 50000 z_k16_n05_085)).det = (-2077330112000000:ℤ) / (50000^5:ℤ))
    {D_k16_n05_086 : Set (cube 4)}
    (hmeas_k16_n05_086 : MeasurableSet D_k16_n05_086)
    (hasc_k16_n05_086 : D_k16_n05_086 ⊆ ascending 4)
    (hgeom_k16_n05_086 : ∀ x ∈ D_k16_n05_086, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 5 0))
    (hdet_k16_n05_086 : (fullMatrix (scaleRows 50000 z_k16_n05_086)).det = (1417814118400000:ℤ) / (50000^5:ℤ)) :
    (sheet 16 (shell (scaleRows 10000 z_k16_n05_000) ∩ D_k16_n05_000)+sheet 16 (shell (scaleRows 300000 z_k16_n05_001) ∩ D_k16_n05_001)+sheet 16 (shell (scaleRows 100000 z_k16_n05_002) ∩ D_k16_n05_002)+sheet 16 (shell (scaleRows 100000 z_k16_n05_003) ∩ D_k16_n05_003)+sheet 16 (shell (scaleRows 100000 z_k16_n05_004) ∩ D_k16_n05_004)+sheet 16 (shell (scaleRows 300000 z_k16_n05_005) ∩ D_k16_n05_005)+sheet 16 (shell (scaleRows 150000 z_k16_n05_006) ∩ D_k16_n05_006)+sheet 16 (shell (scaleRows 300000 z_k16_n05_007) ∩ D_k16_n05_007)+sheet 16 (shell (scaleRows 300000 z_k16_n05_008) ∩ D_k16_n05_008)+sheet 16 (shell (scaleRows 60000 z_k16_n05_009) ∩ D_k16_n05_009)+sheet 16 (shell (scaleRows 20000 z_k16_n05_010) ∩ D_k16_n05_010)+sheet 16 (shell (scaleRows 50000 z_k16_n05_011) ∩ D_k16_n05_011)+sheet 16 (shell (scaleRows 150000 z_k16_n05_012) ∩ D_k16_n05_012)+sheet 16 (shell (scaleRows 300000 z_k16_n05_013) ∩ D_k16_n05_013)+sheet 16 (shell (scaleRows 300000 z_k16_n05_014) ∩ D_k16_n05_014)+sheet 16 (shell (scaleRows 300000 z_k16_n05_015) ∩ D_k16_n05_015)+sheet 16 (shell (scaleRows 300000 z_k16_n05_016) ∩ D_k16_n05_016)+sheet 16 (shell (scaleRows 300000 z_k16_n05_017) ∩ D_k16_n05_017)+sheet 16 (shell (scaleRows 300000 z_k16_n05_018) ∩ D_k16_n05_018)+sheet 16 (shell (scaleRows 300000 z_k16_n05_019) ∩ D_k16_n05_019)+sheet 16 (shell (scaleRows 300000 z_k16_n05_020) ∩ D_k16_n05_020)+sheet 16 (shell (scaleRows 300000 z_k16_n05_021) ∩ D_k16_n05_021)+sheet 16 (shell (scaleRows 300000 z_k16_n05_022) ∩ D_k16_n05_022)+sheet 16 (shell (scaleRows 150000 z_k16_n05_023) ∩ D_k16_n05_023)+sheet 16 (shell (scaleRows 300000 z_k16_n05_024) ∩ D_k16_n05_024)+sheet 16 (shell (scaleRows 300000 z_k16_n05_025) ∩ D_k16_n05_025)+sheet 16 (shell (scaleRows 300000 z_k16_n05_026) ∩ D_k16_n05_026)+sheet 16 (shell (scaleRows 300000 z_k16_n05_027) ∩ D_k16_n05_027)+sheet 16 (shell (scaleRows 300000 z_k16_n05_028) ∩ D_k16_n05_028)+sheet 16 (shell (scaleRows 150000 z_k16_n05_029) ∩ D_k16_n05_029)+sheet 16 (shell (scaleRows 300000 z_k16_n05_030) ∩ D_k16_n05_030)+sheet 16 (shell (scaleRows 300000 z_k16_n05_031) ∩ D_k16_n05_031)+sheet 16 (shell (scaleRows 300000 z_k16_n05_032) ∩ D_k16_n05_032)+sheet 16 (shell (scaleRows 300000 z_k16_n05_033) ∩ D_k16_n05_033)+sheet 16 (shell (scaleRows 300000 z_k16_n05_034) ∩ D_k16_n05_034)+sheet 16 (shell (scaleRows 300000 z_k16_n05_035) ∩ D_k16_n05_035)+sheet 16 (shell (scaleRows 300000 z_k16_n05_036) ∩ D_k16_n05_036)+sheet 16 (shell (scaleRows 300000 z_k16_n05_037) ∩ D_k16_n05_037)+sheet 16 (shell (scaleRows 150000 z_k16_n05_038) ∩ D_k16_n05_038)+sheet 16 (shell (scaleRows 600000 z_k16_n05_039) ∩ D_k16_n05_039)+sheet 16 (shell (scaleRows 300000 z_k16_n05_040) ∩ D_k16_n05_040)+sheet 16 (shell (scaleRows 300000 z_k16_n05_041) ∩ D_k16_n05_041)+sheet 16 (shell (scaleRows 150000 z_k16_n05_042) ∩ D_k16_n05_042)+sheet 16 (shell (scaleRows 10000 z_k16_n05_043) ∩ D_k16_n05_043)+sheet 16 (shell (scaleRows 50000 z_k16_n05_044) ∩ D_k16_n05_044)+sheet 16 (shell (scaleRows 50000 z_k16_n05_045) ∩ D_k16_n05_045)+sheet 16 (shell (scaleRows 50000 z_k16_n05_046) ∩ D_k16_n05_046)+sheet 16 (shell (scaleRows 50000 z_k16_n05_047) ∩ D_k16_n05_047)+sheet 16 (shell (scaleRows 50000 z_k16_n05_048) ∩ D_k16_n05_048)+sheet 16 (shell (scaleRows 50000 z_k16_n05_049) ∩ D_k16_n05_049)+sheet 16 (shell (scaleRows 50000 z_k16_n05_050) ∩ D_k16_n05_050)+sheet 16 (shell (scaleRows 50000 z_k16_n05_051) ∩ D_k16_n05_051)+sheet 16 (shell (scaleRows 50000 z_k16_n05_052) ∩ D_k16_n05_052)+sheet 16 (shell (scaleRows 100000 z_k16_n05_053) ∩ D_k16_n05_053)+sheet 16 (shell (scaleRows 100000 z_k16_n05_054) ∩ D_k16_n05_054)+sheet 16 (shell (scaleRows 100000 z_k16_n05_055) ∩ D_k16_n05_055)+sheet 16 (shell (scaleRows 100000 z_k16_n05_056) ∩ D_k16_n05_056)+sheet 16 (shell (scaleRows 100000 z_k16_n05_057) ∩ D_k16_n05_057)+sheet 16 (shell (scaleRows 100000 z_k16_n05_058) ∩ D_k16_n05_058)+sheet 16 (shell (scaleRows 100000 z_k16_n05_059) ∩ D_k16_n05_059)+sheet 16 (shell (scaleRows 100000 z_k16_n05_060) ∩ D_k16_n05_060)+sheet 16 (shell (scaleRows 100000 z_k16_n05_061) ∩ D_k16_n05_061)+sheet 16 (shell (scaleRows 100000 z_k16_n05_062) ∩ D_k16_n05_062)+sheet 16 (shell (scaleRows 100000 z_k16_n05_063) ∩ D_k16_n05_063)+sheet 16 (shell (scaleRows 100000 z_k16_n05_064) ∩ D_k16_n05_064)+sheet 16 (shell (scaleRows 100000 z_k16_n05_065) ∩ D_k16_n05_065)+sheet 16 (shell (scaleRows 100000 z_k16_n05_066) ∩ D_k16_n05_066)+sheet 16 (shell (scaleRows 100000 z_k16_n05_067) ∩ D_k16_n05_067)+sheet 16 (shell (scaleRows 100000 z_k16_n05_068) ∩ D_k16_n05_068)+sheet 16 (shell (scaleRows 100000 z_k16_n05_069) ∩ D_k16_n05_069)+sheet 16 (shell (scaleRows 100000 z_k16_n05_070) ∩ D_k16_n05_070)+sheet 16 (shell (scaleRows 100000 z_k16_n05_071) ∩ D_k16_n05_071)+sheet 16 (shell (scaleRows 100000 z_k16_n05_072) ∩ D_k16_n05_072)+sheet 16 (shell (scaleRows 100000 z_k16_n05_073) ∩ D_k16_n05_073)+sheet 16 (shell (scaleRows 300000 z_k16_n05_074) ∩ D_k16_n05_074)+sheet 16 (shell (scaleRows 600000 z_k16_n05_075) ∩ D_k16_n05_075)+sheet 16 (shell (scaleRows 100000 z_k16_n05_076) ∩ D_k16_n05_076)+sheet 16 (shell (scaleRows 100000 z_k16_n05_077) ∩ D_k16_n05_077)+sheet 16 (shell (scaleRows 100000 z_k16_n05_078) ∩ D_k16_n05_078)+sheet 16 (shell (scaleRows 100000 z_k16_n05_079) ∩ D_k16_n05_079)+sheet 16 (shell (scaleRows 100000 z_k16_n05_080) ∩ D_k16_n05_080)+sheet 16 (shell (scaleRows 100000 z_k16_n05_081) ∩ D_k16_n05_081)+sheet 16 (shell (scaleRows 50000 z_k16_n05_082) ∩ D_k16_n05_082)+sheet 16 (shell (scaleRows 50000 z_k16_n05_083) ∩ D_k16_n05_083)+sheet 16 (shell (scaleRows 50000 z_k16_n05_084) ∩ D_k16_n05_084)+sheet 16 (shell (scaleRows 50000 z_k16_n05_085) ∩ D_k16_n05_085)+sheet 16 (shell (scaleRows 50000 z_k16_n05_086) ∩ D_k16_n05_086)) ≤ (rate 16 3:ℝ) / 10^14 := by
  calc
    _ ≤ ((572235710:ℝ) / 10^14+(26466904632:ℝ) / 10^14+(9111316609:ℝ) / 10^14+(3114447434:ℝ) / 10^14+(1059707843:ℝ) / 10^14+(11692461668:ℝ) / 10^14+(2769096638:ℝ) / 10^14+(4261213444:ℝ) / 10^14+(2481860765:ℝ) / 10^14+(1154:ℝ) / 10^14+(121383429839:ℝ) / 10^14+(2850323766:ℝ) / 10^14+(10647449446:ℝ) / 10^14+(6854002180:ℝ) / 10^14+(1925183162:ℝ) / 10^14+(3007166948:ℝ) / 10^14+(4179331499:ℝ) / 10^14+(5336775333:ℝ) / 10^14+(8395879215:ℝ) / 10^14+(7897481803:ℝ) / 10^14+(17931115485:ℝ) / 10^14+(8398173378:ℝ) / 10^14+(5560055041:ℝ) / 10^14+(7098409848:ℝ) / 10^14+(11178756890:ℝ) / 10^14+(13578575003:ℝ) / 10^14+(30871189958:ℝ) / 10^14+(14441226774:ℝ) / 10^14+(9571630410:ℝ) / 10^14+(12205063762:ℝ) / 10^14+(19216709538:ℝ) / 10^14+(2433586215:ℝ) / 10^14+(6571950855:ℝ) / 10^14+(8389392516:ℝ) / 10^14+(13205983137:ℝ) / 10^14+(1855323552:ℝ) / 10^14+(2462097326:ℝ) / 10^14+(7941505371:ℝ) / 10^14+(24135830357:ℝ) / 10^14+(246501485:ℝ) / 10^14+(327732710:ℝ) / 10^14+(1056693989:ℝ) / 10^14+(3211073052:ℝ) / 10^14+(2686920279:ℝ) / 10^14+(4789356853:ℝ) / 10^14+(3037068669:ℝ) / 10^14+(2873672508:ℝ) / 10^14+(2849060016:ℝ) / 10^14+(265673624:ℝ) / 10^14+(1992214968:ℝ) / 10^14+(1972413891:ℝ) / 10^14+(647336398:ℝ) / 10^14+(414000152:ℝ) / 10^14+(851557018:ℝ) / 10^14+(6395074156:ℝ) / 10^14+(6330212313:ℝ) / 10^14+(2075039088:ℝ) / 10^14+(1328073420:ℝ) / 10^14+(372729620:ℝ) / 10^14+(238644910:ℝ) / 10^14+(372685918:ℝ) / 10^14+(1034179767:ℝ) / 10^14+(3152157320:ℝ) / 10^14+(4217697273:ℝ) / 10^14+(518789237:ℝ) / 10^14+(662564287:ℝ) / 10^14+(1042558016:ℝ) / 10^14+(279279906:ℝ) / 10^14+(1505417774:ℝ) / 10^14+(4586944647:ℝ) / 10^14+(6138411240:ℝ) / 10^14+(756336460:ℝ) / 10^14+(964651561:ℝ) / 10^14+(1518315094:ℝ) / 10^14+(212608707:ℝ) / 10^14+(10133653:ℝ) / 10^14+(67958966:ℝ) / 10^14+(16800242:ℝ) / 10^14+(10766262:ℝ) / 10^14+(15960260:ℝ) / 10^14+(10227487:ℝ) / 10^14+(15990475:ℝ) / 10^14+(10386664:ℝ) / 10^14+(6650266:ℝ) / 10^14+(10401978:ℝ) / 10^14+(10392494:ℝ) / 10^14+(7311675:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k16_n05_000 hf hmeas_k16_n05_000 hasc_k16_n05_000 hgeom_k16_n05_000 hdet_k16_n05_000) (sheet_k16_n05_001 hf hmeas_k16_n05_001 hasc_k16_n05_001 hgeom_k16_n05_001 hdet_k16_n05_001)) (sheet_k16_n05_002 hf hmeas_k16_n05_002 hasc_k16_n05_002 hgeom_k16_n05_002 hdet_k16_n05_002)) (sheet_k16_n05_003 hf hmeas_k16_n05_003 hasc_k16_n05_003 hgeom_k16_n05_003 hdet_k16_n05_003)) (sheet_k16_n05_004 hf hmeas_k16_n05_004 hasc_k16_n05_004 hgeom_k16_n05_004 hdet_k16_n05_004)) (sheet_k16_n05_005 hf hmeas_k16_n05_005 hasc_k16_n05_005 hgeom_k16_n05_005 hdet_k16_n05_005)) (sheet_k16_n05_006 hf hmeas_k16_n05_006 hasc_k16_n05_006 hgeom_k16_n05_006 hdet_k16_n05_006)) (sheet_k16_n05_007 hf hmeas_k16_n05_007 hasc_k16_n05_007 hgeom_k16_n05_007 hdet_k16_n05_007)) (sheet_k16_n05_008 hf hmeas_k16_n05_008 hasc_k16_n05_008 hgeom_k16_n05_008 hdet_k16_n05_008)) (sheet_k16_n05_009 hf hmeas_k16_n05_009 hasc_k16_n05_009 hgeom_k16_n05_009 hdet_k16_n05_009)) (sheet_k16_n05_010 hf hmeas_k16_n05_010 hasc_k16_n05_010 hgeom_k16_n05_010 hdet_k16_n05_010)) (sheet_k16_n05_011 hf hmeas_k16_n05_011 hasc_k16_n05_011 hgeom_k16_n05_011 hdet_k16_n05_011)) (sheet_k16_n05_012 hf hmeas_k16_n05_012 hasc_k16_n05_012 hgeom_k16_n05_012 hdet_k16_n05_012)) (sheet_k16_n05_013 hf hmeas_k16_n05_013 hasc_k16_n05_013 hgeom_k16_n05_013 hdet_k16_n05_013)) (sheet_k16_n05_014 hf hmeas_k16_n05_014 hasc_k16_n05_014 hgeom_k16_n05_014 hdet_k16_n05_014)) (sheet_k16_n05_015 hf hmeas_k16_n05_015 hasc_k16_n05_015 hgeom_k16_n05_015 hdet_k16_n05_015)) (sheet_k16_n05_016 hf hmeas_k16_n05_016 hasc_k16_n05_016 hgeom_k16_n05_016 hdet_k16_n05_016)) (sheet_k16_n05_017 hf hmeas_k16_n05_017 hasc_k16_n05_017 hgeom_k16_n05_017 hdet_k16_n05_017)) (sheet_k16_n05_018 hf hmeas_k16_n05_018 hasc_k16_n05_018 hgeom_k16_n05_018 hdet_k16_n05_018)) (sheet_k16_n05_019 hf hmeas_k16_n05_019 hasc_k16_n05_019 hgeom_k16_n05_019 hdet_k16_n05_019)) (sheet_k16_n05_020 hf hmeas_k16_n05_020 hasc_k16_n05_020 hgeom_k16_n05_020 hdet_k16_n05_020)) (sheet_k16_n05_021 hf hmeas_k16_n05_021 hasc_k16_n05_021 hgeom_k16_n05_021 hdet_k16_n05_021)) (sheet_k16_n05_022 hf hmeas_k16_n05_022 hasc_k16_n05_022 hgeom_k16_n05_022 hdet_k16_n05_022)) (sheet_k16_n05_023 hf hmeas_k16_n05_023 hasc_k16_n05_023 hgeom_k16_n05_023 hdet_k16_n05_023)) (sheet_k16_n05_024 hf hmeas_k16_n05_024 hasc_k16_n05_024 hgeom_k16_n05_024 hdet_k16_n05_024)) (sheet_k16_n05_025 hf hmeas_k16_n05_025 hasc_k16_n05_025 hgeom_k16_n05_025 hdet_k16_n05_025)) (sheet_k16_n05_026 hf hmeas_k16_n05_026 hasc_k16_n05_026 hgeom_k16_n05_026 hdet_k16_n05_026)) (sheet_k16_n05_027 hf hmeas_k16_n05_027 hasc_k16_n05_027 hgeom_k16_n05_027 hdet_k16_n05_027)) (sheet_k16_n05_028 hf hmeas_k16_n05_028 hasc_k16_n05_028 hgeom_k16_n05_028 hdet_k16_n05_028)) (sheet_k16_n05_029 hf hmeas_k16_n05_029 hasc_k16_n05_029 hgeom_k16_n05_029 hdet_k16_n05_029)) (sheet_k16_n05_030 hf hmeas_k16_n05_030 hasc_k16_n05_030 hgeom_k16_n05_030 hdet_k16_n05_030)) (sheet_k16_n05_031 hf hmeas_k16_n05_031 hasc_k16_n05_031 hgeom_k16_n05_031 hdet_k16_n05_031)) (sheet_k16_n05_032 hf hmeas_k16_n05_032 hasc_k16_n05_032 hgeom_k16_n05_032 hdet_k16_n05_032)) (sheet_k16_n05_033 hf hmeas_k16_n05_033 hasc_k16_n05_033 hgeom_k16_n05_033 hdet_k16_n05_033)) (sheet_k16_n05_034 hf hmeas_k16_n05_034 hasc_k16_n05_034 hgeom_k16_n05_034 hdet_k16_n05_034)) (sheet_k16_n05_035 hf hmeas_k16_n05_035 hasc_k16_n05_035 hgeom_k16_n05_035 hdet_k16_n05_035)) (sheet_k16_n05_036 hf hmeas_k16_n05_036 hasc_k16_n05_036 hgeom_k16_n05_036 hdet_k16_n05_036)) (sheet_k16_n05_037 hf hmeas_k16_n05_037 hasc_k16_n05_037 hgeom_k16_n05_037 hdet_k16_n05_037)) (sheet_k16_n05_038 hf hmeas_k16_n05_038 hasc_k16_n05_038 hgeom_k16_n05_038 hdet_k16_n05_038)) (sheet_k16_n05_039 hf hmeas_k16_n05_039 hasc_k16_n05_039 hgeom_k16_n05_039 hdet_k16_n05_039)) (sheet_k16_n05_040 hf hmeas_k16_n05_040 hasc_k16_n05_040 hgeom_k16_n05_040 hdet_k16_n05_040)) (sheet_k16_n05_041 hf hmeas_k16_n05_041 hasc_k16_n05_041 hgeom_k16_n05_041 hdet_k16_n05_041)) (sheet_k16_n05_042 hf hmeas_k16_n05_042 hasc_k16_n05_042 hgeom_k16_n05_042 hdet_k16_n05_042)) (sheet_k16_n05_043 hf hmeas_k16_n05_043 hasc_k16_n05_043 hgeom_k16_n05_043 hdet_k16_n05_043)) (sheet_k16_n05_044 hf hmeas_k16_n05_044 hasc_k16_n05_044 hgeom_k16_n05_044 hdet_k16_n05_044)) (sheet_k16_n05_045 hf hmeas_k16_n05_045 hasc_k16_n05_045 hgeom_k16_n05_045 hdet_k16_n05_045)) (sheet_k16_n05_046 hf hmeas_k16_n05_046 hasc_k16_n05_046 hgeom_k16_n05_046 hdet_k16_n05_046)) (sheet_k16_n05_047 hf hmeas_k16_n05_047 hasc_k16_n05_047 hgeom_k16_n05_047 hdet_k16_n05_047)) (sheet_k16_n05_048 hf hmeas_k16_n05_048 hasc_k16_n05_048 hgeom_k16_n05_048 hdet_k16_n05_048)) (sheet_k16_n05_049 hf hmeas_k16_n05_049 hasc_k16_n05_049 hgeom_k16_n05_049 hdet_k16_n05_049)) (sheet_k16_n05_050 hf hmeas_k16_n05_050 hasc_k16_n05_050 hgeom_k16_n05_050 hdet_k16_n05_050)) (sheet_k16_n05_051 hf hmeas_k16_n05_051 hasc_k16_n05_051 hgeom_k16_n05_051 hdet_k16_n05_051)) (sheet_k16_n05_052 hf hmeas_k16_n05_052 hasc_k16_n05_052 hgeom_k16_n05_052 hdet_k16_n05_052)) (sheet_k16_n05_053 hf hmeas_k16_n05_053 hasc_k16_n05_053 hgeom_k16_n05_053 hdet_k16_n05_053)) (sheet_k16_n05_054 hf hmeas_k16_n05_054 hasc_k16_n05_054 hgeom_k16_n05_054 hdet_k16_n05_054)) (sheet_k16_n05_055 hf hmeas_k16_n05_055 hasc_k16_n05_055 hgeom_k16_n05_055 hdet_k16_n05_055)) (sheet_k16_n05_056 hf hmeas_k16_n05_056 hasc_k16_n05_056 hgeom_k16_n05_056 hdet_k16_n05_056)) (sheet_k16_n05_057 hf hmeas_k16_n05_057 hasc_k16_n05_057 hgeom_k16_n05_057 hdet_k16_n05_057)) (sheet_k16_n05_058 hf hmeas_k16_n05_058 hasc_k16_n05_058 hgeom_k16_n05_058 hdet_k16_n05_058)) (sheet_k16_n05_059 hf hmeas_k16_n05_059 hasc_k16_n05_059 hgeom_k16_n05_059 hdet_k16_n05_059)) (sheet_k16_n05_060 hf hmeas_k16_n05_060 hasc_k16_n05_060 hgeom_k16_n05_060 hdet_k16_n05_060)) (sheet_k16_n05_061 hf hmeas_k16_n05_061 hasc_k16_n05_061 hgeom_k16_n05_061 hdet_k16_n05_061)) (sheet_k16_n05_062 hf hmeas_k16_n05_062 hasc_k16_n05_062 hgeom_k16_n05_062 hdet_k16_n05_062)) (sheet_k16_n05_063 hf hmeas_k16_n05_063 hasc_k16_n05_063 hgeom_k16_n05_063 hdet_k16_n05_063)) (sheet_k16_n05_064 hf hmeas_k16_n05_064 hasc_k16_n05_064 hgeom_k16_n05_064 hdet_k16_n05_064)) (sheet_k16_n05_065 hf hmeas_k16_n05_065 hasc_k16_n05_065 hgeom_k16_n05_065 hdet_k16_n05_065)) (sheet_k16_n05_066 hf hmeas_k16_n05_066 hasc_k16_n05_066 hgeom_k16_n05_066 hdet_k16_n05_066)) (sheet_k16_n05_067 hf hmeas_k16_n05_067 hasc_k16_n05_067 hgeom_k16_n05_067 hdet_k16_n05_067)) (sheet_k16_n05_068 hf hmeas_k16_n05_068 hasc_k16_n05_068 hgeom_k16_n05_068 hdet_k16_n05_068)) (sheet_k16_n05_069 hf hmeas_k16_n05_069 hasc_k16_n05_069 hgeom_k16_n05_069 hdet_k16_n05_069)) (sheet_k16_n05_070 hf hmeas_k16_n05_070 hasc_k16_n05_070 hgeom_k16_n05_070 hdet_k16_n05_070)) (sheet_k16_n05_071 hf hmeas_k16_n05_071 hasc_k16_n05_071 hgeom_k16_n05_071 hdet_k16_n05_071)) (sheet_k16_n05_072 hf hmeas_k16_n05_072 hasc_k16_n05_072 hgeom_k16_n05_072 hdet_k16_n05_072)) (sheet_k16_n05_073 hf hmeas_k16_n05_073 hasc_k16_n05_073 hgeom_k16_n05_073 hdet_k16_n05_073)) (sheet_k16_n05_074 hf hmeas_k16_n05_074 hasc_k16_n05_074 hgeom_k16_n05_074 hdet_k16_n05_074)) (sheet_k16_n05_075 hf hmeas_k16_n05_075 hasc_k16_n05_075 hgeom_k16_n05_075 hdet_k16_n05_075)) (sheet_k16_n05_076 hf hmeas_k16_n05_076 hasc_k16_n05_076 hgeom_k16_n05_076 hdet_k16_n05_076)) (sheet_k16_n05_077 hf hmeas_k16_n05_077 hasc_k16_n05_077 hgeom_k16_n05_077 hdet_k16_n05_077)) (sheet_k16_n05_078 hf hmeas_k16_n05_078 hasc_k16_n05_078 hgeom_k16_n05_078 hdet_k16_n05_078)) (sheet_k16_n05_079 hf hmeas_k16_n05_079 hasc_k16_n05_079 hgeom_k16_n05_079 hdet_k16_n05_079)) (sheet_k16_n05_080 hf hmeas_k16_n05_080 hasc_k16_n05_080 hgeom_k16_n05_080 hdet_k16_n05_080)) (sheet_k16_n05_081 hf hmeas_k16_n05_081 hasc_k16_n05_081 hgeom_k16_n05_081 hdet_k16_n05_081)) (sheet_k16_n05_082 hf hmeas_k16_n05_082 hasc_k16_n05_082 hgeom_k16_n05_082 hdet_k16_n05_082)) (sheet_k16_n05_083 hf hmeas_k16_n05_083 hasc_k16_n05_083 hgeom_k16_n05_083 hdet_k16_n05_083)) (sheet_k16_n05_084 hf hmeas_k16_n05_084 hasc_k16_n05_084 hgeom_k16_n05_084 hdet_k16_n05_084)) (sheet_k16_n05_085 hf hmeas_k16_n05_085 hasc_k16_n05_085 hgeom_k16_n05_085 hdet_k16_n05_085)) (sheet_k16_n05_086 hf hmeas_k16_n05_086 hasc_k16_n05_086 hgeom_k16_n05_086 hdet_k16_n05_086)
    _ = _ := by rw [←units_k16_n05]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k16_n05

end
end PrimeGap37.ExtM

import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k17_n04_000 : intRows 4 := ![![22429,22429,22429,32713],![20800,20800,20800,37600],![20800,22429,22429,34342],![20800,20800,24058,34342]]

def a_k17_n04_000 : digs 4 := ![-157995180000000,-35136000000000,-117042120000000,-117042120000000]

def plan_k17_n04_000 : MidPlan 4 4 := (.node 0 1 (.node 1 3 (.node 0 3 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k17_n04_000 : ∀ i, ∑ j, z_k17_n04_000 i j = 100000 := by
  decide +kernel

theorem normalized_k17_n04_000 : normalized (scaleRows 100000 z_k17_n04_000) :=
  normalized_of_rows (by decide) rows_k17_n04_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_000 : a_k17_n04_000 = fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_000 : wideNumer (10^18) plan_k17_n04_000 100000 z_k17_n04_000 a_k17_n04_000 = some 1618708187167025962098635722951687377676800000000000000 := by
  decide +kernel

theorem chopped_k17_n04_000 : Chopped (scaleRows 100000 z_k17_n04_000) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_000 i))) ((1618708187167025962098635722951687377676800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k17_n04_000]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_000

theorem price_k17_n04_000 (hdet : (fullMatrix (scaleRows 100000 z_k17_n04_000)).det = (864556237800000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k17_n04_000) * (normVol 3 * ((1618708187167025962098635722951687377676800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (1318156170:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_000 hdet (by decide +kernel)

theorem sheet_k17_n04_000 (hf : FiniteKK 17 3) {D_k17_n04_000 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_000)
    (hasc : D_k17_n04_000 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_000, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k17_n04_000)).det = (864556237800000:ℤ) / (100000^4:ℤ)) :
    sheet 17 (shell (scaleRows 100000 z_k17_n04_000) ∩ D_k17_n04_000) ≤ (1318156170:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_000 100000 z_k17_n04_000 (fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_000 i)) = some 1618708187167025962098635722951687377676800000000000000 := by
    rw [←height_k17_n04_000]
    exact evaluate_k17_n04_000
  have htracks : tracks 17 D_k17_n04_000 (scaleRows 100000 z_k17_n04_000) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_000 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k17_n04_000) (D := D_k17_n04_000)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k17_n04_000 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 1618708187167025962098635722951687377676800000000000000) (A := fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_000 i)) (Z := z_k17_n04_000) (D := D_k17_n04_000) (t := plan_k17_n04_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_000 htracks
  exact hp.trans (price_k17_n04_000 hdet)

#print axioms rows_k17_n04_000

#print axioms normalized_k17_n04_000

#print axioms height_k17_n04_000

#print axioms evaluate_k17_n04_000

#print axioms chopped_k17_n04_000

#print axioms price_k17_n04_000

#print axioms sheet_k17_n04_000

def z_k17_n04_001 : intRows 4 := ![![17140,22429,22429,38002],![20800,20800,20800,37600],![20800,22429,22429,34342],![20800,20800,24058,34342]]

def a_k17_n04_001 : digs 4 := ![-25029720000000,-35136000000000,-117042120000000,-117042120000000]

def plan_k17_n04_001 : MidPlan 4 4 := (.node 0 3 (.node 1 3 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k17_n04_001 : ∀ i, ∑ j, z_k17_n04_001 i j = 100000 := by
  decide +kernel

theorem normalized_k17_n04_001 : normalized (scaleRows 100000 z_k17_n04_001) :=
  normalized_of_rows (by decide) rows_k17_n04_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_001 : a_k17_n04_001 = fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_001 : wideNumer (10^18) plan_k17_n04_001 100000 z_k17_n04_001 a_k17_n04_001 = some 876104530165509493099575953094900849100800000000000000 := by
  decide +kernel

theorem chopped_k17_n04_001 : Chopped (scaleRows 100000 z_k17_n04_001) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_001 i))) ((876104530165509493099575953094900849100800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k17_n04_001]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_001

theorem price_k17_n04_001 (hdet : (fullMatrix (scaleRows 100000 z_k17_n04_001)).det = (-1942465212000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k17_n04_001) * (normVol 3 * ((876104530165509493099575953094900849100800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (1602928795:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_001 hdet (by decide +kernel)

theorem sheet_k17_n04_001 (hf : FiniteKK 17 3) {D_k17_n04_001 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_001)
    (hasc : D_k17_n04_001 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_001, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k17_n04_001)).det = (-1942465212000000:ℤ) / (100000^4:ℤ)) :
    sheet 17 (shell (scaleRows 100000 z_k17_n04_001) ∩ D_k17_n04_001) ≤ (1602928795:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_001 100000 z_k17_n04_001 (fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_001 i)) = some 876104530165509493099575953094900849100800000000000000 := by
    rw [←height_k17_n04_001]
    exact evaluate_k17_n04_001
  have htracks : tracks 17 D_k17_n04_001 (scaleRows 100000 z_k17_n04_001) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_001 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k17_n04_001) (D := D_k17_n04_001)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k17_n04_001 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 876104530165509493099575953094900849100800000000000000) (A := fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_001 i)) (Z := z_k17_n04_001) (D := D_k17_n04_001) (t := plan_k17_n04_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_001 htracks
  exact hp.trans (price_k17_n04_001 hdet)

#print axioms rows_k17_n04_001

#print axioms normalized_k17_n04_001

#print axioms height_k17_n04_001

#print axioms evaluate_k17_n04_001

#print axioms chopped_k17_n04_001

#print axioms price_k17_n04_001

#print axioms sheet_k17_n04_001

def z_k17_n04_002 : intRows 4 := ![![17140,22429,22429,38002],![20800,20800,20800,37600],![20800,20800,24058,34342],![17140,20800,24058,38002]]

def a_k17_n04_002 : digs 4 := ![-25029720000000,-35136000000000,-117042120000000,-25029720000000]

def plan_k17_n04_002 : MidPlan 4 4 := (.node 0 2 (.node 2 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k17_n04_002 : ∀ i, ∑ j, z_k17_n04_002 i j = 100000 := by
  decide +kernel

theorem normalized_k17_n04_002 : normalized (scaleRows 100000 z_k17_n04_002) :=
  normalized_of_rows (by decide) rows_k17_n04_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_002 : a_k17_n04_002 = fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_002 : wideNumer (10^18) plan_k17_n04_002 100000 z_k17_n04_002 a_k17_n04_002 = some 477807360161016631635484335527487662131200000000000000 := by
  decide +kernel

theorem chopped_k17_n04_002 : Chopped (scaleRows 100000 z_k17_n04_002) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_002 i))) ((477807360161016631635484335527487662131200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k17_n04_002]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_002

theorem price_k17_n04_002 (hdet : (fullMatrix (scaleRows 100000 z_k17_n04_002)).det = (-1942465212000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k17_n04_002) * (normVol 3 * ((477807360161016631635484335527487662131200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (874200680:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_002 hdet (by decide +kernel)

theorem sheet_k17_n04_002 (hf : FiniteKK 17 3) {D_k17_n04_002 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_002)
    (hasc : D_k17_n04_002 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_002, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k17_n04_002)).det = (-1942465212000000:ℤ) / (100000^4:ℤ)) :
    sheet 17 (shell (scaleRows 100000 z_k17_n04_002) ∩ D_k17_n04_002) ≤ (874200680:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_002 100000 z_k17_n04_002 (fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_002 i)) = some 477807360161016631635484335527487662131200000000000000 := by
    rw [←height_k17_n04_002]
    exact evaluate_k17_n04_002
  have htracks : tracks 17 D_k17_n04_002 (scaleRows 100000 z_k17_n04_002) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_002 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k17_n04_002) (D := D_k17_n04_002)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k17_n04_002 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 477807360161016631635484335527487662131200000000000000) (A := fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_002 i)) (Z := z_k17_n04_002) (D := D_k17_n04_002) (t := plan_k17_n04_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_002 htracks
  exact hp.trans (price_k17_n04_002 hdet)

#print axioms rows_k17_n04_002

#print axioms normalized_k17_n04_002

#print axioms height_k17_n04_002

#print axioms evaluate_k17_n04_002

#print axioms chopped_k17_n04_002

#print axioms price_k17_n04_002

#print axioms sheet_k17_n04_002

def z_k17_n04_003 : intRows 4 := ![![17140,22429,22429,38002],![20800,20800,20800,37600],![17140,20800,20800,41260],![17140,20800,24058,38002]]

def a_k17_n04_003 : digs 4 := ![-25029720000000,-35136000000000,56876400000000,-25029720000000]

def plan_k17_n04_003 : MidPlan 4 4 := (.node 1 2 (.node 2 3 (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 1 3 (.node 2 3 (.node 0 1 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k17_n04_003 : ∀ i, ∑ j, z_k17_n04_003 i j = 100000 := by
  decide +kernel

theorem normalized_k17_n04_003 : normalized (scaleRows 100000 z_k17_n04_003) :=
  normalized_of_rows (by decide) rows_k17_n04_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_003 : a_k17_n04_003 = fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_003 : wideNumer (10^18) plan_k17_n04_003 100000 z_k17_n04_003 a_k17_n04_003 = some 65106967212140393914374225109390503321600000000000000 := by
  decide +kernel

theorem chopped_k17_n04_003 : Chopped (scaleRows 100000 z_k17_n04_003) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_003 i))) ((65106967212140393914374225109390503321600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k17_n04_003]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_003

theorem price_k17_n04_003 (hdet : (fullMatrix (scaleRows 100000 z_k17_n04_003)).det = (1942465212000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k17_n04_003) * (normVol 3 * ((65106967212140393914374225109390503321600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (119120298:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_003 hdet (by decide +kernel)

theorem sheet_k17_n04_003 (hf : FiniteKK 17 3) {D_k17_n04_003 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_003)
    (hasc : D_k17_n04_003 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_003, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k17_n04_003)).det = (1942465212000000:ℤ) / (100000^4:ℤ)) :
    sheet 17 (shell (scaleRows 100000 z_k17_n04_003) ∩ D_k17_n04_003) ≤ (119120298:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_003 100000 z_k17_n04_003 (fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_003 i)) = some 65106967212140393914374225109390503321600000000000000 := by
    rw [←height_k17_n04_003]
    exact evaluate_k17_n04_003
  have htracks : tracks 17 D_k17_n04_003 (scaleRows 100000 z_k17_n04_003) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_003 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k17_n04_003) (D := D_k17_n04_003)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k17_n04_003 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 65106967212140393914374225109390503321600000000000000) (A := fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_003 i)) (Z := z_k17_n04_003) (D := D_k17_n04_003) (t := plan_k17_n04_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_003 htracks
  exact hp.trans (price_k17_n04_003 hdet)

#print axioms rows_k17_n04_003

#print axioms normalized_k17_n04_003

#print axioms height_k17_n04_003

#print axioms evaluate_k17_n04_003

#print axioms chopped_k17_n04_003

#print axioms price_k17_n04_003

#print axioms sheet_k17_n04_003

def z_k17_n04_004 : intRows 4 := ![![8570,8570,13859,19001],![10400,10400,10400,18800],![10400,10400,12029,17171],![8570,10400,12029,19001]]

def a_k17_n04_004 : digs 4 := ![-12514860000000,-17568000000000,-58521060000000,-12514860000000]

def plan_k17_n04_004 : MidPlan 4 4 := (.node 0 1 (.node 2 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k17_n04_004 : ∀ i, ∑ j, z_k17_n04_004 i j = 50000 := by
  decide +kernel

theorem normalized_k17_n04_004 : normalized (scaleRows 50000 z_k17_n04_004) :=
  normalized_of_rows (by decide) rows_k17_n04_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_004 : a_k17_n04_004 = fun i => ExtD.bitHeight 17 383 0 0 50000 (z_k17_n04_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_004 : wideNumer (10^18) plan_k17_n04_004 50000 z_k17_n04_004 a_k17_n04_004 = some 132271495853611904937714615274429198732800000000000000 := by
  decide +kernel

theorem chopped_k17_n04_004 : Chopped (scaleRows 50000 z_k17_n04_004) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 17 383 0 0 50000 (z_k17_n04_004 i))) ((132271495853611904937714615274429198732800000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k17_n04_004]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_004

theorem price_k17_n04_004 (hdet : (fullMatrix (scaleRows 50000 z_k17_n04_004)).det = (272767905000000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k17_n04_004) * (normVol 3 * ((132271495853611904937714615274429198732800000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (2174926385:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_004 hdet (by decide +kernel)

theorem sheet_k17_n04_004 (hf : FiniteKK 17 3) {D_k17_n04_004 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_004)
    (hasc : D_k17_n04_004 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_004, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k17_n04_004)).det = (272767905000000:ℤ) / (50000^4:ℤ)) :
    sheet 17 (shell (scaleRows 50000 z_k17_n04_004) ∩ D_k17_n04_004) ≤ (2174926385:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_004 50000 z_k17_n04_004 (fun i => ExtD.bitHeight 17 383 0 0 50000 (z_k17_n04_004 i)) = some 132271495853611904937714615274429198732800000000000000 := by
    rw [←height_k17_n04_004]
    exact evaluate_k17_n04_004
  have htracks : tracks 17 D_k17_n04_004 (scaleRows 50000 z_k17_n04_004) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 17 383 0 0 50000 (z_k17_n04_004 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k17_n04_004) (D := D_k17_n04_004)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k17_n04_004 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 132271495853611904937714615274429198732800000000000000) (A := fun i => ExtD.bitHeight 17 383 0 0 50000 (z_k17_n04_004 i)) (Z := z_k17_n04_004) (D := D_k17_n04_004) (t := plan_k17_n04_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_004 htracks
  exact hp.trans (price_k17_n04_004 hdet)

#print axioms rows_k17_n04_004

#print axioms normalized_k17_n04_004

#print axioms height_k17_n04_004

#print axioms evaluate_k17_n04_004

#print axioms chopped_k17_n04_004

#print axioms price_k17_n04_004

#print axioms sheet_k17_n04_004

def z_k17_n04_005 : intRows 4 := ![![8570,8570,13859,19001],![10400,10400,10400,18800],![8570,10400,10400,20630],![8570,10400,12029,19001]]

def a_k17_n04_005 : digs 4 := ![-12514860000000,-17568000000000,28438200000000,-12514860000000]

def plan_k17_n04_005 : MidPlan 4 4 := (.node 0 1 (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k17_n04_005 : ∀ i, ∑ j, z_k17_n04_005 i j = 50000 := by
  decide +kernel

theorem normalized_k17_n04_005 : normalized (scaleRows 50000 z_k17_n04_005) :=
  normalized_of_rows (by decide) rows_k17_n04_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_005 : a_k17_n04_005 = fun i => ExtD.bitHeight 17 383 0 0 50000 (z_k17_n04_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_005 : wideNumer (10^18) plan_k17_n04_005 50000 z_k17_n04_005 a_k17_n04_005 = some 18322407935014936943652876121941745574400000000000000 := by
  decide +kernel

theorem chopped_k17_n04_005 : Chopped (scaleRows 50000 z_k17_n04_005) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 17 383 0 0 50000 (z_k17_n04_005 i))) ((18322407935014936943652876121941745574400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k17_n04_005]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_005

theorem price_k17_n04_005 (hdet : (fullMatrix (scaleRows 50000 z_k17_n04_005)).det = (-272767905000000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k17_n04_005) * (normVol 3 * ((18322407935014936943652876121941745574400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (301273440:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_005 hdet (by decide +kernel)

theorem sheet_k17_n04_005 (hf : FiniteKK 17 3) {D_k17_n04_005 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_005)
    (hasc : D_k17_n04_005 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_005, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k17_n04_005)).det = (-272767905000000:ℤ) / (50000^4:ℤ)) :
    sheet 17 (shell (scaleRows 50000 z_k17_n04_005) ∩ D_k17_n04_005) ≤ (301273440:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_005 50000 z_k17_n04_005 (fun i => ExtD.bitHeight 17 383 0 0 50000 (z_k17_n04_005 i)) = some 18322407935014936943652876121941745574400000000000000 := by
    rw [←height_k17_n04_005]
    exact evaluate_k17_n04_005
  have htracks : tracks 17 D_k17_n04_005 (scaleRows 50000 z_k17_n04_005) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 17 383 0 0 50000 (z_k17_n04_005 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k17_n04_005) (D := D_k17_n04_005)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k17_n04_005 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 18322407935014936943652876121941745574400000000000000) (A := fun i => ExtD.bitHeight 17 383 0 0 50000 (z_k17_n04_005 i)) (Z := z_k17_n04_005) (D := D_k17_n04_005) (t := plan_k17_n04_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_005 htracks
  exact hp.trans (price_k17_n04_005 hdet)

#print axioms rows_k17_n04_005

#print axioms normalized_k17_n04_005

#print axioms height_k17_n04_005

#print axioms evaluate_k17_n04_005

#print axioms chopped_k17_n04_005

#print axioms price_k17_n04_005

#print axioms sheet_k17_n04_005

def z_k17_n04_006 : intRows 4 := ![![17140,17140,27718,38002],![17140,17140,20862,44858],![17171,17171,20800,44858],![17140,17202,20800,44858]]

def a_k17_n04_006 : digs 4 := ![-25029720000000,147330120000000,147330120000000,147330120000000]

def plan_k17_n04_006 : MidPlan 4 4 := (.node 0 3 (.node 0 2 (.node 0 3 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 0 1 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k17_n04_006 : ∀ i, ∑ j, z_k17_n04_006 i j = 100000 := by
  decide +kernel

theorem normalized_k17_n04_006 : normalized (scaleRows 100000 z_k17_n04_006) :=
  normalized_of_rows (by decide) rows_k17_n04_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_006 : a_k17_n04_006 = fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_006 : wideNumer (10^18) plan_k17_n04_006 100000 z_k17_n04_006 a_k17_n04_006 = some 4926269322217210258241374601951515108915200000000000000 := by
  decide +kernel

theorem chopped_k17_n04_006 : Chopped (scaleRows 100000 z_k17_n04_006) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_006 i))) ((4926269322217210258241374601951515108915200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k17_n04_006]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_006

theorem price_k17_n04_006 (hdet : (fullMatrix (scaleRows 100000 z_k17_n04_006)).det = (1317723200000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k17_n04_006) * (normVol 3 * ((4926269322217210258241374601951515108915200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (6114310:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_006 hdet (by decide +kernel)

theorem sheet_k17_n04_006 (hf : FiniteKK 17 3) {D_k17_n04_006 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_006)
    (hasc : D_k17_n04_006 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_006, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k17_n04_006)).det = (1317723200000:ℤ) / (100000^4:ℤ)) :
    sheet 17 (shell (scaleRows 100000 z_k17_n04_006) ∩ D_k17_n04_006) ≤ (6114310:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_006 100000 z_k17_n04_006 (fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_006 i)) = some 4926269322217210258241374601951515108915200000000000000 := by
    rw [←height_k17_n04_006]
    exact evaluate_k17_n04_006
  have htracks : tracks 17 D_k17_n04_006 (scaleRows 100000 z_k17_n04_006) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_006 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k17_n04_006) (D := D_k17_n04_006)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k17_n04_006 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 4926269322217210258241374601951515108915200000000000000) (A := fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_006 i)) (Z := z_k17_n04_006) (D := D_k17_n04_006) (t := plan_k17_n04_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_006 htracks
  exact hp.trans (price_k17_n04_006 hdet)

#print axioms rows_k17_n04_006

#print axioms normalized_k17_n04_006

#print axioms height_k17_n04_006

#print axioms evaluate_k17_n04_006

#print axioms chopped_k17_n04_006

#print axioms price_k17_n04_006

#print axioms sheet_k17_n04_006

def z_k17_n04_007 : intRows 4 := ![![8570,8570,13859,19001],![10400,10400,10400,18800],![8570,10400,10400,20630],![8570,8601,10400,22429]]

def a_k17_n04_007 : digs 4 := ![-12514860000000,-17568000000000,28438200000000,73665060000000]

def plan_k17_n04_007 : MidPlan 4 4 := (.node 0 3 (.node 1 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k17_n04_007 : ∀ i, ∑ j, z_k17_n04_007 i j = 50000 := by
  decide +kernel

theorem normalized_k17_n04_007 : normalized (scaleRows 50000 z_k17_n04_007) :=
  normalized_of_rows (by decide) rows_k17_n04_007

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_007 : a_k17_n04_007 = fun i => ExtD.bitHeight 17 383 0 0 50000 (z_k17_n04_007 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_007 : wideNumer (10^18) plan_k17_n04_007 50000 z_k17_n04_007 a_k17_n04_007 = some 184048535018226374940478272670143088243200000000000000 := by
  decide +kernel

theorem chopped_k17_n04_007 : Chopped (scaleRows 50000 z_k17_n04_007) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 17 383 0 0 50000 (z_k17_n04_007 i))) ((184048535018226374940478272670143088243200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k17_n04_007]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_007

theorem price_k17_n04_007 (hdet : (fullMatrix (scaleRows 50000 z_k17_n04_007)).det = (569380801500000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k17_n04_007) * (normVol 3 * ((184048535018226374940478272670143088243200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (6317135802:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_007 hdet (by decide +kernel)

theorem sheet_k17_n04_007 (hf : FiniteKK 17 3) {D_k17_n04_007 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_007)
    (hasc : D_k17_n04_007 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_007, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k17_n04_007)).det = (569380801500000:ℤ) / (50000^4:ℤ)) :
    sheet 17 (shell (scaleRows 50000 z_k17_n04_007) ∩ D_k17_n04_007) ≤ (6317135802:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_007 50000 z_k17_n04_007 (fun i => ExtD.bitHeight 17 383 0 0 50000 (z_k17_n04_007 i)) = some 184048535018226374940478272670143088243200000000000000 := by
    rw [←height_k17_n04_007]
    exact evaluate_k17_n04_007
  have htracks : tracks 17 D_k17_n04_007 (scaleRows 50000 z_k17_n04_007) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 17 383 0 0 50000 (z_k17_n04_007 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k17_n04_007) (D := D_k17_n04_007)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k17_n04_007 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 184048535018226374940478272670143088243200000000000000) (A := fun i => ExtD.bitHeight 17 383 0 0 50000 (z_k17_n04_007 i)) (Z := z_k17_n04_007) (D := D_k17_n04_007) (t := plan_k17_n04_007)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_007 htracks
  exact hp.trans (price_k17_n04_007 hdet)

#print axioms rows_k17_n04_007

#print axioms normalized_k17_n04_007

#print axioms height_k17_n04_007

#print axioms evaluate_k17_n04_007

#print axioms chopped_k17_n04_007

#print axioms price_k17_n04_007

#print axioms sheet_k17_n04_007

def z_k17_n04_008 : intRows 4 := ![![17140,17140,27718,38002],![20800,20800,20800,37600],![17171,17171,20800,44858],![17140,17202,20800,44858]]

def a_k17_n04_008 : digs 4 := ![-25029720000000,-35136000000000,147330120000000,147330120000000]

def plan_k17_n04_008 : MidPlan 4 4 := (.node 0 3 (.node 1 3 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k17_n04_008 : ∀ i, ∑ j, z_k17_n04_008 i j = 100000 := by
  decide +kernel

theorem normalized_k17_n04_008 : normalized (scaleRows 100000 z_k17_n04_008) :=
  normalized_of_rows (by decide) rows_k17_n04_008

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_008 : a_k17_n04_008 = fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_008 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_008 : wideNumer (10^18) plan_k17_n04_008 100000 z_k17_n04_008 a_k17_n04_008 = some 1785228249280420390982034285415435544985600000000000000 := by
  decide +kernel

theorem chopped_k17_n04_008 : Chopped (scaleRows 100000 z_k17_n04_008) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_008 i))) ((1785228249280420390982034285415435544985600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k17_n04_008]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_008

theorem price_k17_n04_008 (hdet : (fullMatrix (scaleRows 100000 z_k17_n04_008)).det = (-155653616400000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k17_n04_008) * (normVol 3 * ((1785228249280420390982034285415435544985600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (261732722:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_008 hdet (by decide +kernel)

theorem sheet_k17_n04_008 (hf : FiniteKK 17 3) {D_k17_n04_008 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_008)
    (hasc : D_k17_n04_008 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_008, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k17_n04_008)).det = (-155653616400000:ℤ) / (100000^4:ℤ)) :
    sheet 17 (shell (scaleRows 100000 z_k17_n04_008) ∩ D_k17_n04_008) ≤ (261732722:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_008 100000 z_k17_n04_008 (fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_008 i)) = some 1785228249280420390982034285415435544985600000000000000 := by
    rw [←height_k17_n04_008]
    exact evaluate_k17_n04_008
  have htracks : tracks 17 D_k17_n04_008 (scaleRows 100000 z_k17_n04_008) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_008 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k17_n04_008) (D := D_k17_n04_008)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k17_n04_008 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 1785228249280420390982034285415435544985600000000000000) (A := fun i => ExtD.bitHeight 17 383 0 0 100000 (z_k17_n04_008 i)) (Z := z_k17_n04_008) (D := D_k17_n04_008) (t := plan_k17_n04_008)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_008 htracks
  exact hp.trans (price_k17_n04_008 hdet)

#print axioms rows_k17_n04_008

#print axioms normalized_k17_n04_008

#print axioms height_k17_n04_008

#print axioms evaluate_k17_n04_008

#print axioms chopped_k17_n04_008

#print axioms price_k17_n04_008

#print axioms sheet_k17_n04_008

def z_k17_n04_009 : intRows 4 := ![![55142,55142,55142,134574],![51420,57003,57003,134574],![51420,62400,62400,123780],![51420,51606,62400,134574]]

def a_k17_n04_009 : digs 4 := ![441990360000000,441990360000000,170629200000000,441990360000000]

def plan_k17_n04_009 : MidPlan 4 4 := (.node 0 2 (.node 2 3 (.node 0 3 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 2 3 (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k17_n04_009 : ∀ i, ∑ j, z_k17_n04_009 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n04_009 : normalized (scaleRows 300000 z_k17_n04_009) :=
  normalized_of_rows (by decide) rows_k17_n04_009

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_009 : a_k17_n04_009 = fun i => ExtD.bitHeight 17 383 0 0 300000 (z_k17_n04_009 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_009 : wideNumer (10^18) plan_k17_n04_009 300000 z_k17_n04_009 a_k17_n04_009 = some 52906701997065758313599180910536689884672000000000000000 := by
  decide +kernel

theorem chopped_k17_n04_009 : Chopped (scaleRows 300000 z_k17_n04_009) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 383 0 0 300000 (z_k17_n04_009 i))) ((52906701997065758313599180910536689884672000000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000) := by
  rw [←height_k17_n04_009]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_009

theorem price_k17_n04_009 (hdet : (fullMatrix (scaleRows 300000 z_k17_n04_009)).det = (65047776418800000:ℤ) / (300000^4:ℤ)) :
    jac (scaleRows 300000 z_k17_n04_009) * (normVol 3 * ((52906701997065758313599180910536689884672000000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000)) ≤
      (4446524320:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_009 hdet (by decide +kernel)

theorem sheet_k17_n04_009 (hf : FiniteKK 17 3) {D_k17_n04_009 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_009)
    (hasc : D_k17_n04_009 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_009, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n04_009)).det = (65047776418800000:ℤ) / (300000^4:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n04_009) ∩ D_k17_n04_009) ≤ (4446524320:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_009 300000 z_k17_n04_009 (fun i => ExtD.bitHeight 17 383 0 0 300000 (z_k17_n04_009 i)) = some 52906701997065758313599180910536689884672000000000000000 := by
    rw [←height_k17_n04_009]
    exact evaluate_k17_n04_009
  have htracks : tracks 17 D_k17_n04_009 (scaleRows 300000 z_k17_n04_009) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 383 0 0 300000 (z_k17_n04_009 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 300000) (Z := z_k17_n04_009) (D := D_k17_n04_009)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k17_n04_009 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 52906701997065758313599180910536689884672000000000000000) (A := fun i => ExtD.bitHeight 17 383 0 0 300000 (z_k17_n04_009 i)) (Z := z_k17_n04_009) (D := D_k17_n04_009) (t := plan_k17_n04_009)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_009 htracks
  exact hp.trans (price_k17_n04_009 hdet)

#print axioms rows_k17_n04_009

#print axioms normalized_k17_n04_009

#print axioms height_k17_n04_009

#print axioms evaluate_k17_n04_009

#print axioms chopped_k17_n04_009

#print axioms price_k17_n04_009

#print axioms sheet_k17_n04_009

def z_k17_n04_010 : intRows 4 := ![![27571,27571,27571,67287],![31200,31200,31200,56400],![25710,31200,31200,61890],![25710,25803,31200,67287]]

def a_k17_n04_010 : digs 4 := ![220995180000000,-52704000000000,85314600000000,220995180000000]

def plan_k17_n04_010 : MidPlan 4 4 := (.node 1 3 (.node 0 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 2 3 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k17_n04_010 : ∀ i, ∑ j, z_k17_n04_010 i j = 150000 := by
  decide +kernel

theorem normalized_k17_n04_010 : normalized (scaleRows 150000 z_k17_n04_010) :=
  normalized_of_rows (by decide) rows_k17_n04_010

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_010 : a_k17_n04_010 = fun i => ExtD.bitHeight 17 383 0 0 150000 (z_k17_n04_010 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_010 : wideNumer (10^18) plan_k17_n04_010 150000 z_k17_n04_010 a_k17_n04_010 = some 5235461872363827947206462108421631006374400000000000000 := by
  decide +kernel

theorem chopped_k17_n04_010 : Chopped (scaleRows 150000 z_k17_n04_010) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 17 383 0 0 150000 (z_k17_n04_010 i))) ((5235461872363827947206462108421631006374400000000000000:ℝ) / treeDenom 4 4 (10^18) 900000000000000) := by
  rw [←height_k17_n04_010]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_010

theorem price_k17_n04_010 (hdet : (fullMatrix (scaleRows 150000 z_k17_n04_010)).det = (-16128834655500000:ℤ) / (150000^4:ℤ)) :
    jac (scaleRows 150000 z_k17_n04_010) * (normVol 3 * ((5235461872363827947206462108421631006374400000000000000:ℝ) / treeDenom 4 4 (10^18) 900000000000000)) ≤
      (6982573108:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_010 hdet (by decide +kernel)

theorem sheet_k17_n04_010 (hf : FiniteKK 17 3) {D_k17_n04_010 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_010)
    (hasc : D_k17_n04_010 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_010, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 150000 z_k17_n04_010)).det = (-16128834655500000:ℤ) / (150000^4:ℤ)) :
    sheet 17 (shell (scaleRows 150000 z_k17_n04_010) ∩ D_k17_n04_010) ≤ (6982573108:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_010 150000 z_k17_n04_010 (fun i => ExtD.bitHeight 17 383 0 0 150000 (z_k17_n04_010 i)) = some 5235461872363827947206462108421631006374400000000000000 := by
    rw [←height_k17_n04_010]
    exact evaluate_k17_n04_010
  have htracks : tracks 17 D_k17_n04_010 (scaleRows 150000 z_k17_n04_010) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 17 383 0 0 150000 (z_k17_n04_010 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 150000) (Z := z_k17_n04_010) (D := D_k17_n04_010)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k17_n04_010 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 5235461872363827947206462108421631006374400000000000000) (A := fun i => ExtD.bitHeight 17 383 0 0 150000 (z_k17_n04_010 i)) (Z := z_k17_n04_010) (D := D_k17_n04_010) (t := plan_k17_n04_010)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_010 htracks
  exact hp.trans (price_k17_n04_010 hdet)

#print axioms rows_k17_n04_010

#print axioms normalized_k17_n04_010

#print axioms height_k17_n04_010

#print axioms evaluate_k17_n04_010

#print axioms chopped_k17_n04_010

#print axioms price_k17_n04_010

#print axioms sheet_k17_n04_010

def z_k17_n04_011 : intRows 4 := ![![55142,55142,55142,134574],![62400,62400,62400,112800],![51513,51513,62400,134574],![51420,51606,62400,134574]]

def a_k17_n04_011 : digs 4 := ![441990360000000,-105408000000000,441990360000000,441990360000000]

def plan_k17_n04_011 : MidPlan 4 4 := (.node 1 3 (.node 0 1 (.node 1 2 (.node 0 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf))) (.node 1 2 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k17_n04_011 : ∀ i, ∑ j, z_k17_n04_011 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n04_011 : normalized (scaleRows 300000 z_k17_n04_011) :=
  normalized_of_rows (by decide) rows_k17_n04_011

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_011 : a_k17_n04_011 = fun i => ExtD.bitHeight 17 383 0 0 300000 (z_k17_n04_011 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_011 : wideNumer (10^18) plan_k17_n04_011 300000 z_k17_n04_011 a_k17_n04_011 = some 36983984942891947403810919344432363687347200000000000000 := by
  decide +kernel

theorem chopped_k17_n04_011 : Chopped (scaleRows 300000 z_k17_n04_011) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 383 0 0 300000 (z_k17_n04_011 i))) ((36983984942891947403810919344432363687347200000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000) := by
  rw [←height_k17_n04_011]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_011

theorem price_k17_n04_011 (hdet : (fullMatrix (scaleRows 300000 z_k17_n04_011)).det = (4409195806800000:ℤ) / (300000^4:ℤ)) :
    jac (scaleRows 300000 z_k17_n04_011) * (normVol 3 * ((36983984942891947403810919344432363687347200000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000)) ≤
      (210693247:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_011 hdet (by decide +kernel)

theorem sheet_k17_n04_011 (hf : FiniteKK 17 3) {D_k17_n04_011 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_011)
    (hasc : D_k17_n04_011 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_011, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n04_011)).det = (4409195806800000:ℤ) / (300000^4:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n04_011) ∩ D_k17_n04_011) ≤ (210693247:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_011 300000 z_k17_n04_011 (fun i => ExtD.bitHeight 17 383 0 0 300000 (z_k17_n04_011 i)) = some 36983984942891947403810919344432363687347200000000000000 := by
    rw [←height_k17_n04_011]
    exact evaluate_k17_n04_011
  have htracks : tracks 17 D_k17_n04_011 (scaleRows 300000 z_k17_n04_011) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 383 0 0 300000 (z_k17_n04_011 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 300000) (Z := z_k17_n04_011) (D := D_k17_n04_011)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k17_n04_011 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 36983984942891947403810919344432363687347200000000000000) (A := fun i => ExtD.bitHeight 17 383 0 0 300000 (z_k17_n04_011 i)) (Z := z_k17_n04_011) (D := D_k17_n04_011) (t := plan_k17_n04_011)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_011 htracks
  exact hp.trans (price_k17_n04_011 hdet)

#print axioms rows_k17_n04_011

#print axioms normalized_k17_n04_011

#print axioms height_k17_n04_011

#print axioms evaluate_k17_n04_011

#print axioms chopped_k17_n04_011

#print axioms price_k17_n04_011

#print axioms sheet_k17_n04_011

def z_k17_n04_012 : intRows 4 := ![![10284,22429,22429,44858],![17140,22429,22429,38002],![17140,20800,20800,41260],![17140,20800,24058,38002]]

def a_k17_n04_012 : digs 4 := ![14130120000000,-158229720000000,-76323600000000,-158229720000000]

def plan_k17_n04_012 : MidPlan 4 4 := (.node 0 3 (.node 0 1 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k17_n04_012 : ∀ i, ∑ j, z_k17_n04_012 i j = 100000 := by
  decide +kernel

theorem normalized_k17_n04_012 : normalized (scaleRows 100000 z_k17_n04_012) :=
  normalized_of_rows (by decide) rows_k17_n04_012

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_012 : a_k17_n04_012 = fun i => ExtD.bitHeight 17 383 1 0 100000 (z_k17_n04_012 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_012 : wideNumer (10^18) plan_k17_n04_012 100000 z_k17_n04_012 a_k17_n04_012 = some 2715846371228507745245267288062410952089600000000000000 := by
  decide +kernel

theorem chopped_k17_n04_012 : Chopped (scaleRows 100000 z_k17_n04_012) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 383 1 0 100000 (z_k17_n04_012 i))) ((2715846371228507745245267288062410952089600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k17_n04_012]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_012

theorem price_k17_n04_012 (hdet : (fullMatrix (scaleRows 100000 z_k17_n04_012)).det = (3638672539200000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k17_n04_012) * (normVol 3 * ((2715846371228507745245267288062410952089600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (9307932547:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_012 hdet (by decide +kernel)

theorem sheet_k17_n04_012 (hf : FiniteKK 17 3) {D_k17_n04_012 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_012)
    (hasc : D_k17_n04_012 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_012, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k17_n04_012)).det = (3638672539200000:ℤ) / (100000^4:ℤ)) :
    sheet 17 (shell (scaleRows 100000 z_k17_n04_012) ∩ D_k17_n04_012) ≤ (9307932547:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_012 100000 z_k17_n04_012 (fun i => ExtD.bitHeight 17 383 1 0 100000 (z_k17_n04_012 i)) = some 2715846371228507745245267288062410952089600000000000000 := by
    rw [←height_k17_n04_012]
    exact evaluate_k17_n04_012
  have htracks : tracks 17 D_k17_n04_012 (scaleRows 100000 z_k17_n04_012) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 383 1 0 100000 (z_k17_n04_012 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k17_n04_012) (D := D_k17_n04_012)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k17_n04_012 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 2715846371228507745245267288062410952089600000000000000) (A := fun i => ExtD.bitHeight 17 383 1 0 100000 (z_k17_n04_012 i)) (Z := z_k17_n04_012) (D := D_k17_n04_012) (t := plan_k17_n04_012)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_012 htracks
  exact hp.trans (price_k17_n04_012 hdet)

#print axioms rows_k17_n04_012

#print axioms normalized_k17_n04_012

#print axioms height_k17_n04_012

#print axioms evaluate_k17_n04_012

#print axioms chopped_k17_n04_012

#print axioms price_k17_n04_012

#print axioms sheet_k17_n04_012

def z_k17_n04_013 : intRows 4 := ![![10284,22429,22429,44858],![13542,20800,20800,44858],![17140,20800,20800,41260],![17140,20800,24058,38002]]

def a_k17_n04_013 : digs 4 := ![14130120000000,14130120000000,-76323600000000,-158229720000000]

def plan_k17_n04_013 : MidPlan 4 4 := (.node 0 3 (.node 1 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k17_n04_013 : ∀ i, ∑ j, z_k17_n04_013 i j = 100000 := by
  decide +kernel

theorem normalized_k17_n04_013 : normalized (scaleRows 100000 z_k17_n04_013) :=
  normalized_of_rows (by decide) rows_k17_n04_013

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_013 : a_k17_n04_013 = fun i => ExtD.bitHeight 17 383 1 0 100000 (z_k17_n04_013 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_013 : wideNumer (10^18) plan_k17_n04_013 100000 z_k17_n04_013 a_k17_n04_013 = some 1113207836835568511181576942039663770112000000000000000 := by
  decide +kernel

theorem chopped_k17_n04_013 : Chopped (scaleRows 100000 z_k17_n04_013) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 383 1 0 100000 (z_k17_n04_013 i))) ((1113207836835568511181576942039663770112000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k17_n04_013]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_013

theorem price_k17_n04_013 (hdet : (fullMatrix (scaleRows 100000 z_k17_n04_013)).det = (-1909560063600000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k17_n04_013) * (normVol 3 * ((1113207836835568511181576942039663770112000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (2002233084:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_013 hdet (by decide +kernel)

theorem sheet_k17_n04_013 (hf : FiniteKK 17 3) {D_k17_n04_013 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_013)
    (hasc : D_k17_n04_013 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_013, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k17_n04_013)).det = (-1909560063600000:ℤ) / (100000^4:ℤ)) :
    sheet 17 (shell (scaleRows 100000 z_k17_n04_013) ∩ D_k17_n04_013) ≤ (2002233084:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_013 100000 z_k17_n04_013 (fun i => ExtD.bitHeight 17 383 1 0 100000 (z_k17_n04_013 i)) = some 1113207836835568511181576942039663770112000000000000000 := by
    rw [←height_k17_n04_013]
    exact evaluate_k17_n04_013
  have htracks : tracks 17 D_k17_n04_013 (scaleRows 100000 z_k17_n04_013) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 383 1 0 100000 (z_k17_n04_013 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k17_n04_013) (D := D_k17_n04_013)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k17_n04_013 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 1113207836835568511181576942039663770112000000000000000) (A := fun i => ExtD.bitHeight 17 383 1 0 100000 (z_k17_n04_013 i)) (Z := z_k17_n04_013) (D := D_k17_n04_013) (t := plan_k17_n04_013)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_013 htracks
  exact hp.trans (price_k17_n04_013 hdet)

#print axioms rows_k17_n04_013

#print axioms normalized_k17_n04_013

#print axioms height_k17_n04_013

#print axioms evaluate_k17_n04_013

#print axioms chopped_k17_n04_013

#print axioms price_k17_n04_013

#print axioms sheet_k17_n04_013

def z_k17_n04_014 : intRows 4 := ![![10284,22429,22429,44858],![13542,20800,20800,44858],![17140,20800,24058,38002],![10284,20800,24058,44858]]

def a_k17_n04_014 : digs 4 := ![14130120000000,14130120000000,-158229720000000,14130120000000]

def plan_k17_n04_014 : MidPlan 4 4 := (.node 0 2 (.node 2 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 0 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k17_n04_014 : ∀ i, ∑ j, z_k17_n04_014 i j = 100000 := by
  decide +kernel

theorem normalized_k17_n04_014 : normalized (scaleRows 100000 z_k17_n04_014) :=
  normalized_of_rows (by decide) rows_k17_n04_014

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_014 : a_k17_n04_014 = fun i => ExtD.bitHeight 17 383 1 0 100000 (z_k17_n04_014 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_014 : wideNumer (10^18) plan_k17_n04_014 100000 z_k17_n04_014 a_k17_n04_014 = some 709184078859650362125912195031432536883200000000000000 := by
  decide +kernel

theorem chopped_k17_n04_014 : Chopped (scaleRows 100000 z_k17_n04_014) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 383 1 0 100000 (z_k17_n04_014 i))) ((709184078859650362125912195031432536883200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k17_n04_014]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_014

theorem price_k17_n04_014 (hdet : (fullMatrix (scaleRows 100000 z_k17_n04_014)).det = (-3638672539200000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k17_n04_014) * (normVol 3 * ((709184078859650362125912195031432536883200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (2430563687:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_014 hdet (by decide +kernel)

theorem sheet_k17_n04_014 (hf : FiniteKK 17 3) {D_k17_n04_014 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_014)
    (hasc : D_k17_n04_014 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_014, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k17_n04_014)).det = (-3638672539200000:ℤ) / (100000^4:ℤ)) :
    sheet 17 (shell (scaleRows 100000 z_k17_n04_014) ∩ D_k17_n04_014) ≤ (2430563687:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_014 100000 z_k17_n04_014 (fun i => ExtD.bitHeight 17 383 1 0 100000 (z_k17_n04_014 i)) = some 709184078859650362125912195031432536883200000000000000 := by
    rw [←height_k17_n04_014]
    exact evaluate_k17_n04_014
  have htracks : tracks 17 D_k17_n04_014 (scaleRows 100000 z_k17_n04_014) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 383 1 0 100000 (z_k17_n04_014 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k17_n04_014) (D := D_k17_n04_014)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k17_n04_014 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 709184078859650362125912195031432536883200000000000000) (A := fun i => ExtD.bitHeight 17 383 1 0 100000 (z_k17_n04_014 i)) (Z := z_k17_n04_014) (D := D_k17_n04_014) (t := plan_k17_n04_014)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_014 htracks
  exact hp.trans (price_k17_n04_014 hdet)

#print axioms rows_k17_n04_014

#print axioms normalized_k17_n04_014

#print axioms height_k17_n04_014

#print axioms evaluate_k17_n04_014

#print axioms chopped_k17_n04_014

#print axioms price_k17_n04_014

#print axioms sheet_k17_n04_014

def z_k17_n04_015 : intRows 4 := ![![8570,8570,13859,19001],![6771,10400,10400,22429],![8570,10400,10400,20630],![8570,10400,12029,19001]]

def a_k17_n04_015 : digs 4 := ![-79114860000000,7065060000000,-38161800000000,-79114860000000]

def plan_k17_n04_015 : MidPlan 4 4 := (.node 0 1 (.node 1 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k17_n04_015 : ∀ i, ∑ j, z_k17_n04_015 i j = 50000 := by
  decide +kernel

theorem normalized_k17_n04_015 : normalized (scaleRows 50000 z_k17_n04_015) :=
  normalized_of_rows (by decide) rows_k17_n04_015

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_015 : a_k17_n04_015 = fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_015 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_015 : wideNumer (10^18) plan_k17_n04_015 50000 z_k17_n04_015 a_k17_n04_015 = some 735231024598990138794722196104623482009600000000000000 := by
  decide +kernel

theorem chopped_k17_n04_015 : Chopped (scaleRows 50000 z_k17_n04_015) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_015 i))) ((735231024598990138794722196104623482009600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k17_n04_015]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_015

theorem price_k17_n04_015 (hdet : (fullMatrix (scaleRows 50000 z_k17_n04_015)).det = (268147246500000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k17_n04_015) * (normVol 3 * ((735231024598990138794722196104623482009600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (11884535035:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_015 hdet (by decide +kernel)

theorem sheet_k17_n04_015 (hf : FiniteKK 17 3) {D_k17_n04_015 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_015)
    (hasc : D_k17_n04_015 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_015, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k17_n04_015)).det = (268147246500000:ℤ) / (50000^4:ℤ)) :
    sheet 17 (shell (scaleRows 50000 z_k17_n04_015) ∩ D_k17_n04_015) ≤ (11884535035:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_015 50000 z_k17_n04_015 (fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_015 i)) = some 735231024598990138794722196104623482009600000000000000 := by
    rw [←height_k17_n04_015]
    exact evaluate_k17_n04_015
  have htracks : tracks 17 D_k17_n04_015 (scaleRows 50000 z_k17_n04_015) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_015 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k17_n04_015) (D := D_k17_n04_015)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k17_n04_015 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 735231024598990138794722196104623482009600000000000000) (A := fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_015 i)) (Z := z_k17_n04_015) (D := D_k17_n04_015) (t := plan_k17_n04_015)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_015 htracks
  exact hp.trans (price_k17_n04_015 hdet)

#print axioms rows_k17_n04_015

#print axioms normalized_k17_n04_015

#print axioms height_k17_n04_015

#print axioms evaluate_k17_n04_015

#print axioms chopped_k17_n04_015

#print axioms price_k17_n04_015

#print axioms sheet_k17_n04_015

def z_k17_n04_016 : intRows 4 := ![![8570,8570,13859,19001],![6771,10400,10400,22429],![8570,10400,12029,19001],![5142,10400,12029,22429]]

def a_k17_n04_016 : digs 4 := ![-79114860000000,7065060000000,-79114860000000,7065060000000]

def plan_k17_n04_016 : MidPlan 4 4 := (.node 0 1 (.node 2 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 1 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 3 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k17_n04_016 : ∀ i, ∑ j, z_k17_n04_016 i j = 50000 := by
  decide +kernel

theorem normalized_k17_n04_016 : normalized (scaleRows 50000 z_k17_n04_016) :=
  normalized_of_rows (by decide) rows_k17_n04_016

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_016 : a_k17_n04_016 = fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_016 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_016 : wideNumer (10^18) plan_k17_n04_016 50000 z_k17_n04_016 a_k17_n04_016 = some 609659377091844892692976897417242390528000000000000000 := by
  decide +kernel

theorem chopped_k17_n04_016 : Chopped (scaleRows 50000 z_k17_n04_016) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_016 i))) ((609659377091844892692976897417242390528000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k17_n04_016]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_016

theorem price_k17_n04_016 (hdet : (fullMatrix (scaleRows 50000 z_k17_n04_016)).det = (510955398000000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k17_n04_016) * (normVol 3 * ((609659377091844892692976897417242390528000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (18778256997:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_016 hdet (by decide +kernel)

theorem sheet_k17_n04_016 (hf : FiniteKK 17 3) {D_k17_n04_016 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_016)
    (hasc : D_k17_n04_016 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_016, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k17_n04_016)).det = (510955398000000:ℤ) / (50000^4:ℤ)) :
    sheet 17 (shell (scaleRows 50000 z_k17_n04_016) ∩ D_k17_n04_016) ≤ (18778256997:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_016 50000 z_k17_n04_016 (fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_016 i)) = some 609659377091844892692976897417242390528000000000000000 := by
    rw [←height_k17_n04_016]
    exact evaluate_k17_n04_016
  have htracks : tracks 17 D_k17_n04_016 (scaleRows 50000 z_k17_n04_016) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_016 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k17_n04_016) (D := D_k17_n04_016)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k17_n04_016 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 609659377091844892692976897417242390528000000000000000) (A := fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_016 i)) (Z := z_k17_n04_016) (D := D_k17_n04_016) (t := plan_k17_n04_016)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_016 htracks
  exact hp.trans (price_k17_n04_016 hdet)

#print axioms rows_k17_n04_016

#print axioms normalized_k17_n04_016

#print axioms height_k17_n04_016

#print axioms evaluate_k17_n04_016

#print axioms chopped_k17_n04_016

#print axioms price_k17_n04_016

#print axioms sheet_k17_n04_016

def z_k17_n04_017 : intRows 4 := ![![8570,8570,13859,19001],![6771,10400,10400,22429],![8570,10400,10400,20630],![8570,8601,10400,22429]]

def a_k17_n04_017 : digs 4 := ![-79114860000000,7065060000000,-38161800000000,7065060000000]

def plan_k17_n04_017 : MidPlan 4 4 := (.node 0 1 (.node 0 1 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k17_n04_017 : ∀ i, ∑ j, z_k17_n04_017 i j = 50000 := by
  decide +kernel

theorem normalized_k17_n04_017 : normalized (scaleRows 50000 z_k17_n04_017) :=
  normalized_of_rows (by decide) rows_k17_n04_017

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_017 : a_k17_n04_017 = fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_017 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_017 : wideNumer (10^18) plan_k17_n04_017 50000 z_k17_n04_017 a_k17_n04_017 = some 318458563941128889552113029705400772403200000000000000 := by
  decide +kernel

theorem chopped_k17_n04_017 : Chopped (scaleRows 50000 z_k17_n04_017) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_017 i))) ((318458563941128889552113029705400772403200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k17_n04_017]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_017

theorem price_k17_n04_017 (hdet : (fullMatrix (scaleRows 50000 z_k17_n04_017)).det = (-559735552950000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k17_n04_017) * (normVol 3 * ((318458563941128889552113029705400772403200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (10745357132:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_017 hdet (by decide +kernel)

theorem sheet_k17_n04_017 (hf : FiniteKK 17 3) {D_k17_n04_017 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_017)
    (hasc : D_k17_n04_017 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_017, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k17_n04_017)).det = (-559735552950000:ℤ) / (50000^4:ℤ)) :
    sheet 17 (shell (scaleRows 50000 z_k17_n04_017) ∩ D_k17_n04_017) ≤ (10745357132:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_017 50000 z_k17_n04_017 (fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_017 i)) = some 318458563941128889552113029705400772403200000000000000 := by
    rw [←height_k17_n04_017]
    exact evaluate_k17_n04_017
  have htracks : tracks 17 D_k17_n04_017 (scaleRows 50000 z_k17_n04_017) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_017 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k17_n04_017) (D := D_k17_n04_017)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k17_n04_017 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 318458563941128889552113029705400772403200000000000000) (A := fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_017 i)) (Z := z_k17_n04_017) (D := D_k17_n04_017) (t := plan_k17_n04_017)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_017 htracks
  exact hp.trans (price_k17_n04_017 hdet)

#print axioms rows_k17_n04_017

#print axioms normalized_k17_n04_017

#print axioms height_k17_n04_017

#print axioms evaluate_k17_n04_017

#print axioms chopped_k17_n04_017

#print axioms price_k17_n04_017

#print axioms sheet_k17_n04_017

def z_k17_n04_018 : intRows 4 := ![![8570,8570,13859,19001],![8570,8570,10431,22429],![5142,8570,13859,22429],![5142,10400,12029,22429]]

def a_k17_n04_018 : digs 4 := ![-79114860000000,7065060000000,7065060000000,7065060000000]

def plan_k17_n04_018 : MidPlan 4 4 := (.node 0 3 (.node 1 2 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k17_n04_018 : ∀ i, ∑ j, z_k17_n04_018 i j = 50000 := by
  decide +kernel

theorem normalized_k17_n04_018 : normalized (scaleRows 50000 z_k17_n04_018) :=
  normalized_of_rows (by decide) rows_k17_n04_018

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_018 : a_k17_n04_018 = fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_018 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_018 : wideNumer (10^18) plan_k17_n04_018 50000 z_k17_n04_018 a_k17_n04_018 = some 276437188132442738176358341835242463232000000000000000 := by
  decide +kernel

theorem chopped_k17_n04_018 : Chopped (scaleRows 50000 z_k17_n04_018) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_018 i))) ((276437188132442738176358341835242463232000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k17_n04_018]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_018

theorem price_k17_n04_018 (hdet : (fullMatrix (scaleRows 50000 z_k17_n04_018)).det = (-1075233336000000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k17_n04_018) * (normVol 3 * ((276437188132442738176358341835242463232000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (17917780671:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_018 hdet (by decide +kernel)

theorem sheet_k17_n04_018 (hf : FiniteKK 17 3) {D_k17_n04_018 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_018)
    (hasc : D_k17_n04_018 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_018, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k17_n04_018)).det = (-1075233336000000:ℤ) / (50000^4:ℤ)) :
    sheet 17 (shell (scaleRows 50000 z_k17_n04_018) ∩ D_k17_n04_018) ≤ (17917780671:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_018 50000 z_k17_n04_018 (fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_018 i)) = some 276437188132442738176358341835242463232000000000000000 := by
    rw [←height_k17_n04_018]
    exact evaluate_k17_n04_018
  have htracks : tracks 17 D_k17_n04_018 (scaleRows 50000 z_k17_n04_018) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_018 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k17_n04_018) (D := D_k17_n04_018)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k17_n04_018 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 276437188132442738176358341835242463232000000000000000) (A := fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_018 i)) (Z := z_k17_n04_018) (D := D_k17_n04_018) (t := plan_k17_n04_018)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_018 htracks
  exact hp.trans (price_k17_n04_018 hdet)

#print axioms rows_k17_n04_018

#print axioms normalized_k17_n04_018

#print axioms height_k17_n04_018

#print axioms evaluate_k17_n04_018

#print axioms chopped_k17_n04_018

#print axioms price_k17_n04_018

#print axioms sheet_k17_n04_018

def z_k17_n04_019 : intRows 4 := ![![8570,8570,13859,19001],![8570,8570,10431,22429],![6771,10400,10400,22429],![5142,10400,12029,22429]]

def a_k17_n04_019 : digs 4 := ![-79114860000000,7065060000000,7065060000000,7065060000000]

def plan_k17_n04_019 : MidPlan 4 4 := (.node 0 2 (.node 1 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k17_n04_019 : ∀ i, ∑ j, z_k17_n04_019 i j = 50000 := by
  decide +kernel

theorem normalized_k17_n04_019 : normalized (scaleRows 50000 z_k17_n04_019) :=
  normalized_of_rows (by decide) rows_k17_n04_019

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_019 : a_k17_n04_019 = fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_019 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_019 : wideNumer (10^18) plan_k17_n04_019 50000 z_k17_n04_019 a_k17_n04_019 = some 213961132593330146859876899608782467481600000000000000 := by
  decide +kernel

theorem chopped_k17_n04_019 : Chopped (scaleRows 50000 z_k17_n04_019) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_019 i))) ((213961132593330146859876899608782467481600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k17_n04_019]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_019

theorem price_k17_n04_019 (hdet : (fullMatrix (scaleRows 50000 z_k17_n04_019)).det = (510955398000000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k17_n04_019) * (normVol 3 * ((213961132593330146859876899608782467481600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (6590265460:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_019 hdet (by decide +kernel)

theorem sheet_k17_n04_019 (hf : FiniteKK 17 3) {D_k17_n04_019 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_019)
    (hasc : D_k17_n04_019 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_019, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k17_n04_019)).det = (510955398000000:ℤ) / (50000^4:ℤ)) :
    sheet 17 (shell (scaleRows 50000 z_k17_n04_019) ∩ D_k17_n04_019) ≤ (6590265460:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_019 50000 z_k17_n04_019 (fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_019 i)) = some 213961132593330146859876899608782467481600000000000000 := by
    rw [←height_k17_n04_019]
    exact evaluate_k17_n04_019
  have htracks : tracks 17 D_k17_n04_019 (scaleRows 50000 z_k17_n04_019) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_019 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k17_n04_019) (D := D_k17_n04_019)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k17_n04_019 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 213961132593330146859876899608782467481600000000000000) (A := fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_019 i)) (Z := z_k17_n04_019) (D := D_k17_n04_019) (t := plan_k17_n04_019)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_019 htracks
  exact hp.trans (price_k17_n04_019 hdet)

#print axioms rows_k17_n04_019

#print axioms normalized_k17_n04_019

#print axioms height_k17_n04_019

#print axioms evaluate_k17_n04_019

#print axioms chopped_k17_n04_019

#print axioms price_k17_n04_019

#print axioms sheet_k17_n04_019

def z_k17_n04_020 : intRows 4 := ![![8570,8570,13859,19001],![8570,8570,10431,22429],![6771,10400,10400,22429],![8570,8601,10400,22429]]

def a_k17_n04_020 : digs 4 := ![-79114860000000,7065060000000,7065060000000,7065060000000]

def plan_k17_n04_020 : MidPlan 4 4 := (.node 0 2 (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k17_n04_020 : ∀ i, ∑ j, z_k17_n04_020 i j = 50000 := by
  decide +kernel

theorem normalized_k17_n04_020 : normalized (scaleRows 50000 z_k17_n04_020) :=
  normalized_of_rows (by decide) rows_k17_n04_020

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_020 : a_k17_n04_020 = fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_020 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_020 : wideNumer (10^18) plan_k17_n04_020 50000 z_k17_n04_020 a_k17_n04_020 = some 191924983469615151378658883526835212902400000000000000 := by
  decide +kernel

theorem chopped_k17_n04_020 : Chopped (scaleRows 50000 z_k17_n04_020) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_020 i))) ((191924983469615151378658883526835212902400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k17_n04_020]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_020

theorem price_k17_n04_020 (hdet : (fullMatrix (scaleRows 50000 z_k17_n04_020)).det = (-9558806600000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k17_n04_020) * (normVol 3 * ((191924983469615151378658883526835212902400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (110591110:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_020 hdet (by decide +kernel)

theorem sheet_k17_n04_020 (hf : FiniteKK 17 3) {D_k17_n04_020 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_020)
    (hasc : D_k17_n04_020 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_020, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k17_n04_020)).det = (-9558806600000:ℤ) / (50000^4:ℤ)) :
    sheet 17 (shell (scaleRows 50000 z_k17_n04_020) ∩ D_k17_n04_020) ≤ (110591110:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_020 50000 z_k17_n04_020 (fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_020 i)) = some 191924983469615151378658883526835212902400000000000000 := by
    rw [←height_k17_n04_020]
    exact evaluate_k17_n04_020
  have htracks : tracks 17 D_k17_n04_020 (scaleRows 50000 z_k17_n04_020) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_020 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k17_n04_020) (D := D_k17_n04_020)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k17_n04_020 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 191924983469615151378658883526835212902400000000000000) (A := fun i => ExtD.bitHeight 17 383 1 0 50000 (z_k17_n04_020 i)) (Z := z_k17_n04_020) (D := D_k17_n04_020) (t := plan_k17_n04_020)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_020 htracks
  exact hp.trans (price_k17_n04_020 hdet)

#print axioms rows_k17_n04_020

#print axioms normalized_k17_n04_020

#print axioms height_k17_n04_020

#print axioms evaluate_k17_n04_020

#print axioms chopped_k17_n04_020

#print axioms price_k17_n04_020

#print axioms sheet_k17_n04_020

def z_k17_n04_021 : intRows 4 := ![![17140,19001,19001,44858],![13542,20800,20800,44858],![17140,20800,20800,41260],![17140,17202,20800,44858]]

def a_k17_n04_021 : digs 4 := ![14130120000000,14130120000000,-76323600000000,14130120000000]

def plan_k17_n04_021 : MidPlan 4 4 := (.node 1 2 (.node 2 3 (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 1 3 (.node 2 3 (.node 0 1 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k17_n04_021 : ∀ i, ∑ j, z_k17_n04_021 i j = 100000 := by
  decide +kernel

theorem normalized_k17_n04_021 : normalized (scaleRows 100000 z_k17_n04_021) :=
  normalized_of_rows (by decide) rows_k17_n04_021

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_021 : a_k17_n04_021 = fun i => ExtD.bitHeight 17 383 1 0 100000 (z_k17_n04_021 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_021 : wideNumer (10^18) plan_k17_n04_021 100000 z_k17_n04_021 a_k17_n04_021 = some 116908927949552139083883959671584495974400000000000000 := by
  decide +kernel

theorem chopped_k17_n04_021 : Chopped (scaleRows 100000 z_k17_n04_021) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 383 1 0 100000 (z_k17_n04_021 i))) ((116908927949552139083883959671584495974400000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k17_n04_021]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_021

theorem price_k17_n04_021 (hdet : (fullMatrix (scaleRows 100000 z_k17_n04_021)).det = (2328914159600000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k17_n04_021) * (normVol 3 * ((116908927949552139083883959671584495974400000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (256452074:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_021 hdet (by decide +kernel)

theorem sheet_k17_n04_021 (hf : FiniteKK 17 3) {D_k17_n04_021 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_021)
    (hasc : D_k17_n04_021 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_021, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k17_n04_021)).det = (2328914159600000:ℤ) / (100000^4:ℤ)) :
    sheet 17 (shell (scaleRows 100000 z_k17_n04_021) ∩ D_k17_n04_021) ≤ (256452074:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_021 100000 z_k17_n04_021 (fun i => ExtD.bitHeight 17 383 1 0 100000 (z_k17_n04_021 i)) = some 116908927949552139083883959671584495974400000000000000 := by
    rw [←height_k17_n04_021]
    exact evaluate_k17_n04_021
  have htracks : tracks 17 D_k17_n04_021 (scaleRows 100000 z_k17_n04_021) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 383 1 0 100000 (z_k17_n04_021 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k17_n04_021) (D := D_k17_n04_021)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k17_n04_021 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 116908927949552139083883959671584495974400000000000000) (A := fun i => ExtD.bitHeight 17 383 1 0 100000 (z_k17_n04_021 i)) (Z := z_k17_n04_021) (D := D_k17_n04_021) (t := plan_k17_n04_021)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_021 htracks
  exact hp.trans (price_k17_n04_021 hdet)

#print axioms rows_k17_n04_021

#print axioms normalized_k17_n04_021

#print axioms height_k17_n04_021

#print axioms evaluate_k17_n04_021

#print axioms chopped_k17_n04_021

#print axioms price_k17_n04_021

#print axioms sheet_k17_n04_021

def z_k17_n04_022 : intRows 4 := ![![5142,5142,17287,22429],![8570,8570,13859,19001],![8570,8570,10431,22429],![5142,8570,13859,22429]]

def a_k17_n04_022 : digs 4 := ![50565060000000,-35614860000000,50565060000000,50565060000000]

def plan_k17_n04_022 : MidPlan 4 4 := (.node 0 2 (.node 1 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 1 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k17_n04_022 : ∀ i, ∑ j, z_k17_n04_022 i j = 50000 := by
  decide +kernel

theorem normalized_k17_n04_022 : normalized (scaleRows 50000 z_k17_n04_022) :=
  normalized_of_rows (by decide) rows_k17_n04_022

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_022 : a_k17_n04_022 = fun i => ExtD.bitHeight 17 383 2 0 50000 (z_k17_n04_022 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_022 : wideNumer (10^18) plan_k17_n04_022 50000 z_k17_n04_022 a_k17_n04_022 = some 8857627383994502596791283941023766089318400000000000000 := by
  decide +kernel

theorem chopped_k17_n04_022 : Chopped (scaleRows 50000 z_k17_n04_022) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 17 383 2 0 50000 (z_k17_n04_022 i))) ((8857627383994502596791283941023766089318400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k17_n04_022]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_022

theorem price_k17_n04_022 (hdet : (fullMatrix (scaleRows 50000 z_k17_n04_022)).det = (-2014152937600000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k17_n04_022) * (normVol 3 * ((8857627383994502596791283941023766089318400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (1075461529203:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_022 hdet (by decide +kernel)

theorem sheet_k17_n04_022 (hf : FiniteKK 17 3) {D_k17_n04_022 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_022)
    (hasc : D_k17_n04_022 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_022, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 2 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k17_n04_022)).det = (-2014152937600000:ℤ) / (50000^4:ℤ)) :
    sheet 17 (shell (scaleRows 50000 z_k17_n04_022) ∩ D_k17_n04_022) ≤ (1075461529203:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_022 50000 z_k17_n04_022 (fun i => ExtD.bitHeight 17 383 2 0 50000 (z_k17_n04_022 i)) = some 8857627383994502596791283941023766089318400000000000000 := by
    rw [←height_k17_n04_022]
    exact evaluate_k17_n04_022
  have htracks : tracks 17 D_k17_n04_022 (scaleRows 50000 z_k17_n04_022) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 17 383 2 0 50000 (z_k17_n04_022 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 383) (q := 2) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k17_n04_022) (D := D_k17_n04_022)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k17_n04_022 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 8857627383994502596791283941023766089318400000000000000) (A := fun i => ExtD.bitHeight 17 383 2 0 50000 (z_k17_n04_022 i)) (Z := z_k17_n04_022) (D := D_k17_n04_022) (t := plan_k17_n04_022)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_022 htracks
  exact hp.trans (price_k17_n04_022 hdet)

#print axioms rows_k17_n04_022

#print axioms normalized_k17_n04_022

#print axioms height_k17_n04_022

#print axioms evaluate_k17_n04_022

#print axioms chopped_k17_n04_022

#print axioms price_k17_n04_022

#print axioms sheet_k17_n04_022

def z_k17_n04_023 : intRows 4 := ![![17287,27571,27571,27571],![17140,27620,27620,27620],![17140,27424,27718,27718],![17140,27571,27571,27718]]

def a_k17_n04_023 : digs 4 := ![-157995180000000,-154299600000000,-154299600000000,-154299600000000]

def plan_k17_n04_023 : MidPlan 4 4 := (.node 0 2 (.node 1 2 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 0 3 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k17_n04_023 : ∀ i, ∑ j, z_k17_n04_023 i j = 100000 := by
  decide +kernel

theorem normalized_k17_n04_023 : normalized (scaleRows 100000 z_k17_n04_023) :=
  normalized_of_rows (by decide) rows_k17_n04_023

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_023 : a_k17_n04_023 = fun i => ExtD.bitHeight 17 831 0 0 100000 (z_k17_n04_023 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_023 : wideNumer (10^18) plan_k17_n04_023 100000 z_k17_n04_023 a_k17_n04_023 = some 4795808612346066787096809966812042187571200000000000000 := by
  decide +kernel

theorem chopped_k17_n04_023 : Chopped (scaleRows 100000 z_k17_n04_023) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 831 0 0 100000 (z_k17_n04_023 i))) ((4795808612346066787096809966812042187571200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k17_n04_023]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_023

theorem price_k17_n04_023 (hdet : (fullMatrix (scaleRows 100000 z_k17_n04_023)).det = (211768200000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k17_n04_023) * (normVol 3 * ((4795808612346066787096809966812042187571200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (956594:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_023 hdet (by decide +kernel)

theorem sheet_k17_n04_023 (hf : FiniteKK 17 3) {D_k17_n04_023 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_023)
    (hasc : D_k17_n04_023 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_023, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_1 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k17_n04_023)).det = (211768200000:ℤ) / (100000^4:ℤ)) :
    sheet 17 (shell (scaleRows 100000 z_k17_n04_023) ∩ D_k17_n04_023) ≤ (956594:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_023 100000 z_k17_n04_023 (fun i => ExtD.bitHeight 17 831 0 0 100000 (z_k17_n04_023 i)) = some 4795808612346066787096809966812042187571200000000000000 := by
    rw [←height_k17_n04_023]
    exact evaluate_k17_n04_023
  have htracks : tracks 17 D_k17_n04_023 (scaleRows 100000 z_k17_n04_023) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 17 831 0 0 100000 (z_k17_n04_023 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 831) (q := 0) (r := 0)
      (P := ExtD.parents4_1) (d := 100000) (Z := z_k17_n04_023) (D := D_k17_n04_023)
      (by decide) (by decide) (by decide) ExtD.parents4_1_link
      (by decide) normalized_k17_n04_023 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 4795808612346066787096809966812042187571200000000000000) (A := fun i => ExtD.bitHeight 17 831 0 0 100000 (z_k17_n04_023 i)) (Z := z_k17_n04_023) (D := D_k17_n04_023) (t := plan_k17_n04_023)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_023 htracks
  exact hp.trans (price_k17_n04_023 hdet)

#print axioms rows_k17_n04_023

#print axioms normalized_k17_n04_023

#print axioms height_k17_n04_023

#print axioms evaluate_k17_n04_023

#print axioms chopped_k17_n04_023

#print axioms price_k17_n04_023

#print axioms sheet_k17_n04_023

def z_k17_n04_024 : intRows 4 := ![![30852,89716,89716,89716],![51420,82860,82860,82860],![51420,82272,83154,83154],![51420,82713,82713,83154]]

def a_k17_n04_024 : digs 4 := ![54180720000000,-462898800000000,-462898800000000,-462898800000000]

def plan_k17_n04_024 : MidPlan 4 4 := (.node 0 2 (.node 0 1 (.node 0 2 (.node 0 1 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 0 3 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k17_n04_024 : ∀ i, ∑ j, z_k17_n04_024 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n04_024 : normalized (scaleRows 300000 z_k17_n04_024) :=
  normalized_of_rows (by decide) rows_k17_n04_024

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_024 : a_k17_n04_024 = fun i => ExtD.bitHeight 17 831 1 0 300000 (z_k17_n04_024 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_024 : wideNumer (10^18) plan_k17_n04_024 300000 z_k17_n04_024 a_k17_n04_024 = some 29101388283115319326263759191276120832307200000000000000 := by
  decide +kernel

theorem chopped_k17_n04_024 : Chopped (scaleRows 300000 z_k17_n04_024) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 831 1 0 300000 (z_k17_n04_024 i))) ((29101388283115319326263759191276120832307200000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000) := by
  rw [←height_k17_n04_024]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_024

theorem price_k17_n04_024 (hdet : (fullMatrix (scaleRows 300000 z_k17_n04_024)).det = (-800017041600000:ℤ) / (300000^4:ℤ)) :
    jac (scaleRows 300000 z_k17_n04_024) * (normVol 3 * ((29101388283115319326263759191276120832307200000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000)) ≤
      (30080876:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_024 hdet (by decide +kernel)

theorem sheet_k17_n04_024 (hf : FiniteKK 17 3) {D_k17_n04_024 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_024)
    (hasc : D_k17_n04_024 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_024, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_1 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n04_024)).det = (-800017041600000:ℤ) / (300000^4:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n04_024) ∩ D_k17_n04_024) ≤ (30080876:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_024 300000 z_k17_n04_024 (fun i => ExtD.bitHeight 17 831 1 0 300000 (z_k17_n04_024 i)) = some 29101388283115319326263759191276120832307200000000000000 := by
    rw [←height_k17_n04_024]
    exact evaluate_k17_n04_024
  have htracks : tracks 17 D_k17_n04_024 (scaleRows 300000 z_k17_n04_024) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 831 1 0 300000 (z_k17_n04_024 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 831) (q := 1) (r := 0)
      (P := ExtD.parents4_1) (d := 300000) (Z := z_k17_n04_024) (D := D_k17_n04_024)
      (by decide) (by decide) (by decide) ExtD.parents4_1_link
      (by decide) normalized_k17_n04_024 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 29101388283115319326263759191276120832307200000000000000) (A := fun i => ExtD.bitHeight 17 831 1 0 300000 (z_k17_n04_024 i)) (Z := z_k17_n04_024) (D := D_k17_n04_024) (t := plan_k17_n04_024)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_024 htracks
  exact hp.trans (price_k17_n04_024 hdet)

#print axioms rows_k17_n04_024

#print axioms normalized_k17_n04_024

#print axioms height_k17_n04_024

#print axioms evaluate_k17_n04_024

#print axioms chopped_k17_n04_024

#print axioms price_k17_n04_024

#print axioms sheet_k17_n04_024

def z_k17_n04_025 : intRows 4 := ![![30852,89716,89716,89716],![30852,82713,82713,103722],![51420,82272,83154,83154],![51420,82713,82713,83154]]

def a_k17_n04_025 : digs 4 := ![54180720000000,54180720000000,-462898800000000,-462898800000000]

def plan_k17_n04_025 : MidPlan 4 4 := (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 1 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k17_n04_025 : ∀ i, ∑ j, z_k17_n04_025 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n04_025 : normalized (scaleRows 300000 z_k17_n04_025) :=
  normalized_of_rows (by decide) rows_k17_n04_025

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_025 : a_k17_n04_025 = fun i => ExtD.bitHeight 17 831 1 0 300000 (z_k17_n04_025 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_025 : wideNumer (10^18) plan_k17_n04_025 300000 z_k17_n04_025 a_k17_n04_025 = some 15946191953042013086090317775474673755750400000000000000 := by
  decide +kernel

theorem chopped_k17_n04_025 : Chopped (scaleRows 300000 z_k17_n04_025) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 831 1 0 300000 (z_k17_n04_025 i))) ((15946191953042013086090317775474673755750400000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000) := by
  rw [←height_k17_n04_025]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_025

theorem price_k17_n04_025 (hdet : (fullMatrix (scaleRows 300000 z_k17_n04_025)).det = (38112376478400000:ℤ) / (300000^4:ℤ)) :
    jac (scaleRows 300000 z_k17_n04_025) * (normVol 3 * ((15946191953042013086090317775474673755750400000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000)) ≤
      (785236619:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_025 hdet (by decide +kernel)

theorem sheet_k17_n04_025 (hf : FiniteKK 17 3) {D_k17_n04_025 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_025)
    (hasc : D_k17_n04_025 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_025, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_1 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n04_025)).det = (38112376478400000:ℤ) / (300000^4:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n04_025) ∩ D_k17_n04_025) ≤ (785236619:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_025 300000 z_k17_n04_025 (fun i => ExtD.bitHeight 17 831 1 0 300000 (z_k17_n04_025 i)) = some 15946191953042013086090317775474673755750400000000000000 := by
    rw [←height_k17_n04_025]
    exact evaluate_k17_n04_025
  have htracks : tracks 17 D_k17_n04_025 (scaleRows 300000 z_k17_n04_025) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 831 1 0 300000 (z_k17_n04_025 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 831) (q := 1) (r := 0)
      (P := ExtD.parents4_1) (d := 300000) (Z := z_k17_n04_025) (D := D_k17_n04_025)
      (by decide) (by decide) (by decide) ExtD.parents4_1_link
      (by decide) normalized_k17_n04_025 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 15946191953042013086090317775474673755750400000000000000) (A := fun i => ExtD.bitHeight 17 831 1 0 300000 (z_k17_n04_025 i)) (Z := z_k17_n04_025) (D := D_k17_n04_025) (t := plan_k17_n04_025)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_025 htracks
  exact hp.trans (price_k17_n04_025 hdet)

#print axioms rows_k17_n04_025

#print axioms normalized_k17_n04_025

#print axioms height_k17_n04_025

#print axioms evaluate_k17_n04_025

#print axioms chopped_k17_n04_025

#print axioms price_k17_n04_025

#print axioms sheet_k17_n04_025

def z_k17_n04_026 : intRows 4 := ![![30852,89716,89716,89716],![30852,82713,82713,103722],![51420,82272,83154,83154],![31548,62400,103026,103026]]

def a_k17_n04_026 : digs 4 := ![54180720000000,54180720000000,-462898800000000,36683280000000]

def plan_k17_n04_026 : MidPlan 4 4 := (.node 2 3 (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 1 2 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k17_n04_026 : ∀ i, ∑ j, z_k17_n04_026 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n04_026 : normalized (scaleRows 300000 z_k17_n04_026) :=
  normalized_of_rows (by decide) rows_k17_n04_026

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_026 : a_k17_n04_026 = fun i => ExtD.bitHeight 17 831 1 0 300000 (z_k17_n04_026 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_026 : wideNumer (10^18) plan_k17_n04_026 300000 z_k17_n04_026 a_k17_n04_026 = some 5651492241277427072387450072546735780659200000000000000 := by
  decide +kernel

theorem chopped_k17_n04_026 : Chopped (scaleRows 300000 z_k17_n04_026) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 831 1 0 300000 (z_k17_n04_026 i))) ((5651492241277427072387450072546735780659200000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000) := by
  rw [←height_k17_n04_026]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_026

theorem price_k17_n04_026 (hdet : (fullMatrix (scaleRows 300000 z_k17_n04_026)).det = (-1754213045126400000:ℤ) / (300000^4:ℤ)) :
    jac (scaleRows 300000 z_k17_n04_026) * (normVol 3 * ((5651492241277427072387450072546735780659200000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000)) ≤
      (12809229254:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_026 hdet (by decide +kernel)

theorem sheet_k17_n04_026 (hf : FiniteKK 17 3) {D_k17_n04_026 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_026)
    (hasc : D_k17_n04_026 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_026, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_1 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n04_026)).det = (-1754213045126400000:ℤ) / (300000^4:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n04_026) ∩ D_k17_n04_026) ≤ (12809229254:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_026 300000 z_k17_n04_026 (fun i => ExtD.bitHeight 17 831 1 0 300000 (z_k17_n04_026 i)) = some 5651492241277427072387450072546735780659200000000000000 := by
    rw [←height_k17_n04_026]
    exact evaluate_k17_n04_026
  have htracks : tracks 17 D_k17_n04_026 (scaleRows 300000 z_k17_n04_026) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 831 1 0 300000 (z_k17_n04_026 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 831) (q := 1) (r := 0)
      (P := ExtD.parents4_1) (d := 300000) (Z := z_k17_n04_026) (D := D_k17_n04_026)
      (by decide) (by decide) (by decide) ExtD.parents4_1_link
      (by decide) normalized_k17_n04_026 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 5651492241277427072387450072546735780659200000000000000) (A := fun i => ExtD.bitHeight 17 831 1 0 300000 (z_k17_n04_026 i)) (Z := z_k17_n04_026) (D := D_k17_n04_026) (t := plan_k17_n04_026)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_026 htracks
  exact hp.trans (price_k17_n04_026 hdet)

#print axioms rows_k17_n04_026

#print axioms normalized_k17_n04_026

#print axioms height_k17_n04_026

#print axioms evaluate_k17_n04_026

#print axioms chopped_k17_n04_026

#print axioms price_k17_n04_026

#print axioms sheet_k17_n04_026

def z_k17_n04_027 : intRows 4 := ![![30852,89716,89716,89716],![30852,82713,82713,103722],![30852,62400,103026,103722],![31548,62400,103026,103026]]

def a_k17_n04_027 : digs 4 := ![54180720000000,54180720000000,54180720000000,36683280000000]

def plan_k17_n04_027 : MidPlan 4 4 := (.node 0 2 (.node 1 3 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k17_n04_027 : ∀ i, ∑ j, z_k17_n04_027 i j = 300000 := by
  decide +kernel

theorem normalized_k17_n04_027 : normalized (scaleRows 300000 z_k17_n04_027) :=
  normalized_of_rows (by decide) rows_k17_n04_027

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_027 : a_k17_n04_027 = fun i => ExtD.bitHeight 17 831 1 0 300000 (z_k17_n04_027 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_027 : wideNumer (10^18) plan_k17_n04_027 300000 z_k17_n04_027 a_k17_n04_027 = some 1828379813634931850876290454595273365913600000000000000 := by
  decide +kernel

theorem chopped_k17_n04_027 : Chopped (scaleRows 300000 z_k17_n04_027) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 831 1 0 300000 (z_k17_n04_027 i))) ((1828379813634931850876290454595273365913600000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000) := by
  rw [←height_k17_n04_027]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_027

theorem price_k17_n04_027 (hdet : (fullMatrix (scaleRows 300000 z_k17_n04_027)).det = (59404409726400000:ℤ) / (300000^4:ℤ)) :
    jac (scaleRows 300000 z_k17_n04_027) * (normVol 3 * ((1828379813634931850876290454595273365913600000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000)) ≤
      (140333912:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_027 hdet (by decide +kernel)

theorem sheet_k17_n04_027 (hf : FiniteKK 17 3) {D_k17_n04_027 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_027)
    (hasc : D_k17_n04_027 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_027, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_1 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k17_n04_027)).det = (59404409726400000:ℤ) / (300000^4:ℤ)) :
    sheet 17 (shell (scaleRows 300000 z_k17_n04_027) ∩ D_k17_n04_027) ≤ (140333912:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_027 300000 z_k17_n04_027 (fun i => ExtD.bitHeight 17 831 1 0 300000 (z_k17_n04_027 i)) = some 1828379813634931850876290454595273365913600000000000000 := by
    rw [←height_k17_n04_027]
    exact evaluate_k17_n04_027
  have htracks : tracks 17 D_k17_n04_027 (scaleRows 300000 z_k17_n04_027) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 17 831 1 0 300000 (z_k17_n04_027 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 831) (q := 1) (r := 0)
      (P := ExtD.parents4_1) (d := 300000) (Z := z_k17_n04_027) (D := D_k17_n04_027)
      (by decide) (by decide) (by decide) ExtD.parents4_1_link
      (by decide) normalized_k17_n04_027 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 1828379813634931850876290454595273365913600000000000000) (A := fun i => ExtD.bitHeight 17 831 1 0 300000 (z_k17_n04_027 i)) (Z := z_k17_n04_027) (D := D_k17_n04_027) (t := plan_k17_n04_027)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_027 htracks
  exact hp.trans (price_k17_n04_027 hdet)

#print axioms rows_k17_n04_027

#print axioms normalized_k17_n04_027

#print axioms height_k17_n04_027

#print axioms evaluate_k17_n04_027

#print axioms chopped_k17_n04_027

#print axioms price_k17_n04_027

#print axioms sheet_k17_n04_027

def z_k17_n04_028 : intRows 4 := ![![15426,44858,44858,44858],![15426,31200,51687,51687],![15426,31200,51513,51861],![15774,31200,51513,51513]]

def a_k17_n04_028 : digs 4 := ![27090360000000,27090360000000,27090360000000,18341640000000]

def plan_k17_n04_028 : MidPlan 4 4 := (.node 0 2 (.node 0 1 (.node 0 2 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k17_n04_028 : ∀ i, ∑ j, z_k17_n04_028 i j = 150000 := by
  decide +kernel

theorem normalized_k17_n04_028 : normalized (scaleRows 150000 z_k17_n04_028) :=
  normalized_of_rows (by decide) rows_k17_n04_028

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_028 : a_k17_n04_028 = fun i => ExtD.bitHeight 17 831 1 0 150000 (z_k17_n04_028 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_028 : wideNumer (10^18) plan_k17_n04_028 150000 z_k17_n04_028 a_k17_n04_028 = some 465350559857490284517276041440651501363200000000000000 := by
  decide +kernel

theorem chopped_k17_n04_028 : Chopped (scaleRows 150000 z_k17_n04_028) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 17 831 1 0 150000 (z_k17_n04_028 i))) ((465350559857490284517276041440651501363200000000000000:ℝ) / treeDenom 4 4 (10^18) 900000000000000) := by
  rw [←height_k17_n04_028]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_028

theorem price_k17_n04_028 (hdet : (fullMatrix (scaleRows 150000 z_k17_n04_028)).det = (-124052882400000:ℤ) / (150000^4:ℤ)) :
    jac (scaleRows 150000 z_k17_n04_028) * (normVol 3 * ((465350559857490284517276041440651501363200000000000000:ℝ) / treeDenom 4 4 (10^18) 900000000000000)) ≤
      (4773585:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_028 hdet (by decide +kernel)

theorem sheet_k17_n04_028 (hf : FiniteKK 17 3) {D_k17_n04_028 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_028)
    (hasc : D_k17_n04_028 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_028, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_1 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 150000 z_k17_n04_028)).det = (-124052882400000:ℤ) / (150000^4:ℤ)) :
    sheet 17 (shell (scaleRows 150000 z_k17_n04_028) ∩ D_k17_n04_028) ≤ (4773585:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_028 150000 z_k17_n04_028 (fun i => ExtD.bitHeight 17 831 1 0 150000 (z_k17_n04_028 i)) = some 465350559857490284517276041440651501363200000000000000 := by
    rw [←height_k17_n04_028]
    exact evaluate_k17_n04_028
  have htracks : tracks 17 D_k17_n04_028 (scaleRows 150000 z_k17_n04_028) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 17 831 1 0 150000 (z_k17_n04_028 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 831) (q := 1) (r := 0)
      (P := ExtD.parents4_1) (d := 150000) (Z := z_k17_n04_028) (D := D_k17_n04_028)
      (by decide) (by decide) (by decide) ExtD.parents4_1_link
      (by decide) normalized_k17_n04_028 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 465350559857490284517276041440651501363200000000000000) (A := fun i => ExtD.bitHeight 17 831 1 0 150000 (z_k17_n04_028 i)) (Z := z_k17_n04_028) (D := D_k17_n04_028) (t := plan_k17_n04_028)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_028 htracks
  exact hp.trans (price_k17_n04_028 hdet)

#print axioms rows_k17_n04_028

#print axioms normalized_k17_n04_028

#print axioms height_k17_n04_028

#print axioms evaluate_k17_n04_028

#print axioms chopped_k17_n04_028

#print axioms price_k17_n04_028

#print axioms sheet_k17_n04_028

def z_k17_n04_029 : intRows 4 := ![![5142,10284,17287,17287],![5142,10400,17229,17229],![5142,10400,17171,17287],![5258,10400,17171,17171]]

def a_k17_n04_029 : digs 4 := ![9030120000000,9030120000000,9030120000000,6113880000000]

def plan_k17_n04_029 : MidPlan 4 4 := (.node 0 3 (.node 2 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 2 3 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k17_n04_029 : ∀ i, ∑ j, z_k17_n04_029 i j = 50000 := by
  decide +kernel

theorem normalized_k17_n04_029 : normalized (scaleRows 50000 z_k17_n04_029) :=
  normalized_of_rows (by decide) rows_k17_n04_029

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n04_029 : a_k17_n04_029 = fun i => ExtD.bitHeight 17 831 1 0 50000 (z_k17_n04_029 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n04_029 : wideNumer (10^18) plan_k17_n04_029 50000 z_k17_n04_029 a_k17_n04_029 = some 54101363940260516453044655783965306060800000000000000 := by
  decide +kernel

theorem chopped_k17_n04_029 : Chopped (scaleRows 50000 z_k17_n04_029) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 17 831 1 0 50000 (z_k17_n04_029 i))) ((54101363940260516453044655783965306060800000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k17_n04_029]
  exact run_wide (by decide) (by decide) evaluate_k17_n04_029

theorem price_k17_n04_029 (hdet : (fullMatrix (scaleRows 50000 z_k17_n04_029)).det = (39022400000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k17_n04_029) * (normVol 3 * ((54101363940260516453044655783965306060800000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (127265:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n04_029 hdet (by decide +kernel)

theorem sheet_k17_n04_029 (hf : FiniteKK 17 3) {D_k17_n04_029 : Set (cube 3)} (hmeas : MeasurableSet D_k17_n04_029)
    (hasc : D_k17_n04_029 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k17_n04_029, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_1 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k17_n04_029)).det = (39022400000:ℤ) / (50000^4:ℤ)) :
    sheet 17 (shell (scaleRows 50000 z_k17_n04_029) ∩ D_k17_n04_029) ≤ (127265:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n04_029 50000 z_k17_n04_029 (fun i => ExtD.bitHeight 17 831 1 0 50000 (z_k17_n04_029 i)) = some 54101363940260516453044655783965306060800000000000000 := by
    rw [←height_k17_n04_029]
    exact evaluate_k17_n04_029
  have htracks : tracks 17 D_k17_n04_029 (scaleRows 50000 z_k17_n04_029) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 17 831 1 0 50000 (z_k17_n04_029 i))) := by
    exact ExtD.family4_tracks (k := 17) (T := 831) (q := 1) (r := 0)
      (P := ExtD.parents4_1) (d := 50000) (Z := z_k17_n04_029) (D := D_k17_n04_029)
      (by decide) (by decide) (by decide) ExtD.parents4_1_link
      (by decide) normalized_k17_n04_029 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 54101363940260516453044655783965306060800000000000000) (A := fun i => ExtD.bitHeight 17 831 1 0 50000 (z_k17_n04_029 i)) (Z := z_k17_n04_029) (D := D_k17_n04_029) (t := plan_k17_n04_029)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n04_029 htracks
  exact hp.trans (price_k17_n04_029 hdet)

#print axioms rows_k17_n04_029

#print axioms normalized_k17_n04_029

#print axioms height_k17_n04_029

#print axioms evaluate_k17_n04_029

#print axioms chopped_k17_n04_029

#print axioms price_k17_n04_029

#print axioms sheet_k17_n04_029

set_option maxRecDepth 16384 in
theorem units_k17_n04 : (1318156170+1602928795+874200680+119120298+2174926385+301273440+6114310+6317135802+261732722+4446524320+6982573108+210693247+9307932547+2002233084+2430563687+11884535035+18778256997+10745357132+17917780671+6590265460+110591110+256452074+1075461529203+956594+30080876+785236619+12809229254+140333912+4773585+127265) = rate 17 2 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k17_n04
    (hdet_k17_n04_000 : (fullMatrix (scaleRows 100000 z_k17_n04_000)).det = (864556237800000:ℤ) / (100000^4:ℤ))
    (hdet_k17_n04_001 : (fullMatrix (scaleRows 100000 z_k17_n04_001)).det = (-1942465212000000:ℤ) / (100000^4:ℤ))
    (hdet_k17_n04_002 : (fullMatrix (scaleRows 100000 z_k17_n04_002)).det = (-1942465212000000:ℤ) / (100000^4:ℤ))
    (hdet_k17_n04_003 : (fullMatrix (scaleRows 100000 z_k17_n04_003)).det = (1942465212000000:ℤ) / (100000^4:ℤ))
    (hdet_k17_n04_004 : (fullMatrix (scaleRows 50000 z_k17_n04_004)).det = (272767905000000:ℤ) / (50000^4:ℤ))
    (hdet_k17_n04_005 : (fullMatrix (scaleRows 50000 z_k17_n04_005)).det = (-272767905000000:ℤ) / (50000^4:ℤ))
    (hdet_k17_n04_006 : (fullMatrix (scaleRows 100000 z_k17_n04_006)).det = (1317723200000:ℤ) / (100000^4:ℤ))
    (hdet_k17_n04_007 : (fullMatrix (scaleRows 50000 z_k17_n04_007)).det = (569380801500000:ℤ) / (50000^4:ℤ))
    (hdet_k17_n04_008 : (fullMatrix (scaleRows 100000 z_k17_n04_008)).det = (-155653616400000:ℤ) / (100000^4:ℤ))
    (hdet_k17_n04_009 : (fullMatrix (scaleRows 300000 z_k17_n04_009)).det = (65047776418800000:ℤ) / (300000^4:ℤ))
    (hdet_k17_n04_010 : (fullMatrix (scaleRows 150000 z_k17_n04_010)).det = (-16128834655500000:ℤ) / (150000^4:ℤ))
    (hdet_k17_n04_011 : (fullMatrix (scaleRows 300000 z_k17_n04_011)).det = (4409195806800000:ℤ) / (300000^4:ℤ))
    (hdet_k17_n04_012 : (fullMatrix (scaleRows 100000 z_k17_n04_012)).det = (3638672539200000:ℤ) / (100000^4:ℤ))
    (hdet_k17_n04_013 : (fullMatrix (scaleRows 100000 z_k17_n04_013)).det = (-1909560063600000:ℤ) / (100000^4:ℤ))
    (hdet_k17_n04_014 : (fullMatrix (scaleRows 100000 z_k17_n04_014)).det = (-3638672539200000:ℤ) / (100000^4:ℤ))
    (hdet_k17_n04_015 : (fullMatrix (scaleRows 50000 z_k17_n04_015)).det = (268147246500000:ℤ) / (50000^4:ℤ))
    (hdet_k17_n04_016 : (fullMatrix (scaleRows 50000 z_k17_n04_016)).det = (510955398000000:ℤ) / (50000^4:ℤ))
    (hdet_k17_n04_017 : (fullMatrix (scaleRows 50000 z_k17_n04_017)).det = (-559735552950000:ℤ) / (50000^4:ℤ))
    (hdet_k17_n04_018 : (fullMatrix (scaleRows 50000 z_k17_n04_018)).det = (-1075233336000000:ℤ) / (50000^4:ℤ))
    (hdet_k17_n04_019 : (fullMatrix (scaleRows 50000 z_k17_n04_019)).det = (510955398000000:ℤ) / (50000^4:ℤ))
    (hdet_k17_n04_020 : (fullMatrix (scaleRows 50000 z_k17_n04_020)).det = (-9558806600000:ℤ) / (50000^4:ℤ))
    (hdet_k17_n04_021 : (fullMatrix (scaleRows 100000 z_k17_n04_021)).det = (2328914159600000:ℤ) / (100000^4:ℤ))
    (hdet_k17_n04_022 : (fullMatrix (scaleRows 50000 z_k17_n04_022)).det = (-2014152937600000:ℤ) / (50000^4:ℤ))
    (hdet_k17_n04_023 : (fullMatrix (scaleRows 100000 z_k17_n04_023)).det = (211768200000:ℤ) / (100000^4:ℤ))
    (hdet_k17_n04_024 : (fullMatrix (scaleRows 300000 z_k17_n04_024)).det = (-800017041600000:ℤ) / (300000^4:ℤ))
    (hdet_k17_n04_025 : (fullMatrix (scaleRows 300000 z_k17_n04_025)).det = (38112376478400000:ℤ) / (300000^4:ℤ))
    (hdet_k17_n04_026 : (fullMatrix (scaleRows 300000 z_k17_n04_026)).det = (-1754213045126400000:ℤ) / (300000^4:ℤ))
    (hdet_k17_n04_027 : (fullMatrix (scaleRows 300000 z_k17_n04_027)).det = (59404409726400000:ℤ) / (300000^4:ℤ))
    (hdet_k17_n04_028 : (fullMatrix (scaleRows 150000 z_k17_n04_028)).det = (-124052882400000:ℤ) / (150000^4:ℤ))
    (hdet_k17_n04_029 : (fullMatrix (scaleRows 50000 z_k17_n04_029)).det = (39022400000:ℤ) / (50000^4:ℤ)) :
    (jac (scaleRows 100000 z_k17_n04_000) * (normVol 3 * ((1618708187167025962098635722951687377676800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k17_n04_001) * (normVol 3 * ((876104530165509493099575953094900849100800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k17_n04_002) * (normVol 3 * ((477807360161016631635484335527487662131200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k17_n04_003) * (normVol 3 * ((65106967212140393914374225109390503321600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 50000 z_k17_n04_004) * (normVol 3 * ((132271495853611904937714615274429198732800000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k17_n04_005) * (normVol 3 * ((18322407935014936943652876121941745574400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 100000 z_k17_n04_006) * (normVol 3 * ((4926269322217210258241374601951515108915200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 50000 z_k17_n04_007) * (normVol 3 * ((184048535018226374940478272670143088243200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 100000 z_k17_n04_008) * (normVol 3 * ((1785228249280420390982034285415435544985600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 300000 z_k17_n04_009) * (normVol 3 * ((52906701997065758313599180910536689884672000000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000))+jac (scaleRows 150000 z_k17_n04_010) * (normVol 3 * ((5235461872363827947206462108421631006374400000000000000:ℝ) / treeDenom 4 4 (10^18) 900000000000000))+jac (scaleRows 300000 z_k17_n04_011) * (normVol 3 * ((36983984942891947403810919344432363687347200000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000))+jac (scaleRows 100000 z_k17_n04_012) * (normVol 3 * ((2715846371228507745245267288062410952089600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k17_n04_013) * (normVol 3 * ((1113207836835568511181576942039663770112000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k17_n04_014) * (normVol 3 * ((709184078859650362125912195031432536883200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 50000 z_k17_n04_015) * (normVol 3 * ((735231024598990138794722196104623482009600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k17_n04_016) * (normVol 3 * ((609659377091844892692976897417242390528000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k17_n04_017) * (normVol 3 * ((318458563941128889552113029705400772403200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k17_n04_018) * (normVol 3 * ((276437188132442738176358341835242463232000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k17_n04_019) * (normVol 3 * ((213961132593330146859876899608782467481600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k17_n04_020) * (normVol 3 * ((191924983469615151378658883526835212902400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 100000 z_k17_n04_021) * (normVol 3 * ((116908927949552139083883959671584495974400000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 50000 z_k17_n04_022) * (normVol 3 * ((8857627383994502596791283941023766089318400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 100000 z_k17_n04_023) * (normVol 3 * ((4795808612346066787096809966812042187571200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 300000 z_k17_n04_024) * (normVol 3 * ((29101388283115319326263759191276120832307200000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n04_025) * (normVol 3 * ((15946191953042013086090317775474673755750400000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n04_026) * (normVol 3 * ((5651492241277427072387450072546735780659200000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k17_n04_027) * (normVol 3 * ((1828379813634931850876290454595273365913600000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000))+jac (scaleRows 150000 z_k17_n04_028) * (normVol 3 * ((465350559857490284517276041440651501363200000000000000:ℝ) / treeDenom 4 4 (10^18) 900000000000000))+jac (scaleRows 50000 z_k17_n04_029) * (normVol 3 * ((54101363940260516453044655783965306060800000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))) ≤ (rate 17 2:ℝ) / 10^14 := by
  calc
    _ ≤ ((1318156170:ℝ) / 10^14+(1602928795:ℝ) / 10^14+(874200680:ℝ) / 10^14+(119120298:ℝ) / 10^14+(2174926385:ℝ) / 10^14+(301273440:ℝ) / 10^14+(6114310:ℝ) / 10^14+(6317135802:ℝ) / 10^14+(261732722:ℝ) / 10^14+(4446524320:ℝ) / 10^14+(6982573108:ℝ) / 10^14+(210693247:ℝ) / 10^14+(9307932547:ℝ) / 10^14+(2002233084:ℝ) / 10^14+(2430563687:ℝ) / 10^14+(11884535035:ℝ) / 10^14+(18778256997:ℝ) / 10^14+(10745357132:ℝ) / 10^14+(17917780671:ℝ) / 10^14+(6590265460:ℝ) / 10^14+(110591110:ℝ) / 10^14+(256452074:ℝ) / 10^14+(1075461529203:ℝ) / 10^14+(956594:ℝ) / 10^14+(30080876:ℝ) / 10^14+(785236619:ℝ) / 10^14+(12809229254:ℝ) / 10^14+(140333912:ℝ) / 10^14+(4773585:ℝ) / 10^14+(127265:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k17_n04_000 hdet_k17_n04_000) (price_k17_n04_001 hdet_k17_n04_001)) (price_k17_n04_002 hdet_k17_n04_002)) (price_k17_n04_003 hdet_k17_n04_003)) (price_k17_n04_004 hdet_k17_n04_004)) (price_k17_n04_005 hdet_k17_n04_005)) (price_k17_n04_006 hdet_k17_n04_006)) (price_k17_n04_007 hdet_k17_n04_007)) (price_k17_n04_008 hdet_k17_n04_008)) (price_k17_n04_009 hdet_k17_n04_009)) (price_k17_n04_010 hdet_k17_n04_010)) (price_k17_n04_011 hdet_k17_n04_011)) (price_k17_n04_012 hdet_k17_n04_012)) (price_k17_n04_013 hdet_k17_n04_013)) (price_k17_n04_014 hdet_k17_n04_014)) (price_k17_n04_015 hdet_k17_n04_015)) (price_k17_n04_016 hdet_k17_n04_016)) (price_k17_n04_017 hdet_k17_n04_017)) (price_k17_n04_018 hdet_k17_n04_018)) (price_k17_n04_019 hdet_k17_n04_019)) (price_k17_n04_020 hdet_k17_n04_020)) (price_k17_n04_021 hdet_k17_n04_021)) (price_k17_n04_022 hdet_k17_n04_022)) (price_k17_n04_023 hdet_k17_n04_023)) (price_k17_n04_024 hdet_k17_n04_024)) (price_k17_n04_025 hdet_k17_n04_025)) (price_k17_n04_026 hdet_k17_n04_026)) (price_k17_n04_027 hdet_k17_n04_027)) (price_k17_n04_028 hdet_k17_n04_028)) (price_k17_n04_029 hdet_k17_n04_029)
    _ = _ := by rw [←units_k17_n04]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k17_n04

#print axioms price_group_k17_n04

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k17_n04
    (hf : FiniteKK 17 3)
    {D_k17_n04_000 : Set (cube 3)}
    (hmeas_k17_n04_000 : MeasurableSet D_k17_n04_000)
    (hasc_k17_n04_000 : D_k17_n04_000 ⊆ ascending 3)
    (hgeom_k17_n04_000 : ∀ x ∈ D_k17_n04_000, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_000 : (fullMatrix (scaleRows 100000 z_k17_n04_000)).det = (864556237800000:ℤ) / (100000^4:ℤ))
    {D_k17_n04_001 : Set (cube 3)}
    (hmeas_k17_n04_001 : MeasurableSet D_k17_n04_001)
    (hasc_k17_n04_001 : D_k17_n04_001 ⊆ ascending 3)
    (hgeom_k17_n04_001 : ∀ x ∈ D_k17_n04_001, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_001 : (fullMatrix (scaleRows 100000 z_k17_n04_001)).det = (-1942465212000000:ℤ) / (100000^4:ℤ))
    {D_k17_n04_002 : Set (cube 3)}
    (hmeas_k17_n04_002 : MeasurableSet D_k17_n04_002)
    (hasc_k17_n04_002 : D_k17_n04_002 ⊆ ascending 3)
    (hgeom_k17_n04_002 : ∀ x ∈ D_k17_n04_002, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_002 : (fullMatrix (scaleRows 100000 z_k17_n04_002)).det = (-1942465212000000:ℤ) / (100000^4:ℤ))
    {D_k17_n04_003 : Set (cube 3)}
    (hmeas_k17_n04_003 : MeasurableSet D_k17_n04_003)
    (hasc_k17_n04_003 : D_k17_n04_003 ⊆ ascending 3)
    (hgeom_k17_n04_003 : ∀ x ∈ D_k17_n04_003, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_003 : (fullMatrix (scaleRows 100000 z_k17_n04_003)).det = (1942465212000000:ℤ) / (100000^4:ℤ))
    {D_k17_n04_004 : Set (cube 3)}
    (hmeas_k17_n04_004 : MeasurableSet D_k17_n04_004)
    (hasc_k17_n04_004 : D_k17_n04_004 ⊆ ascending 3)
    (hgeom_k17_n04_004 : ∀ x ∈ D_k17_n04_004, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_004 : (fullMatrix (scaleRows 50000 z_k17_n04_004)).det = (272767905000000:ℤ) / (50000^4:ℤ))
    {D_k17_n04_005 : Set (cube 3)}
    (hmeas_k17_n04_005 : MeasurableSet D_k17_n04_005)
    (hasc_k17_n04_005 : D_k17_n04_005 ⊆ ascending 3)
    (hgeom_k17_n04_005 : ∀ x ∈ D_k17_n04_005, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_005 : (fullMatrix (scaleRows 50000 z_k17_n04_005)).det = (-272767905000000:ℤ) / (50000^4:ℤ))
    {D_k17_n04_006 : Set (cube 3)}
    (hmeas_k17_n04_006 : MeasurableSet D_k17_n04_006)
    (hasc_k17_n04_006 : D_k17_n04_006 ⊆ ascending 3)
    (hgeom_k17_n04_006 : ∀ x ∈ D_k17_n04_006, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_006 : (fullMatrix (scaleRows 100000 z_k17_n04_006)).det = (1317723200000:ℤ) / (100000^4:ℤ))
    {D_k17_n04_007 : Set (cube 3)}
    (hmeas_k17_n04_007 : MeasurableSet D_k17_n04_007)
    (hasc_k17_n04_007 : D_k17_n04_007 ⊆ ascending 3)
    (hgeom_k17_n04_007 : ∀ x ∈ D_k17_n04_007, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_007 : (fullMatrix (scaleRows 50000 z_k17_n04_007)).det = (569380801500000:ℤ) / (50000^4:ℤ))
    {D_k17_n04_008 : Set (cube 3)}
    (hmeas_k17_n04_008 : MeasurableSet D_k17_n04_008)
    (hasc_k17_n04_008 : D_k17_n04_008 ⊆ ascending 3)
    (hgeom_k17_n04_008 : ∀ x ∈ D_k17_n04_008, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_008 : (fullMatrix (scaleRows 100000 z_k17_n04_008)).det = (-155653616400000:ℤ) / (100000^4:ℤ))
    {D_k17_n04_009 : Set (cube 3)}
    (hmeas_k17_n04_009 : MeasurableSet D_k17_n04_009)
    (hasc_k17_n04_009 : D_k17_n04_009 ⊆ ascending 3)
    (hgeom_k17_n04_009 : ∀ x ∈ D_k17_n04_009, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_009 : (fullMatrix (scaleRows 300000 z_k17_n04_009)).det = (65047776418800000:ℤ) / (300000^4:ℤ))
    {D_k17_n04_010 : Set (cube 3)}
    (hmeas_k17_n04_010 : MeasurableSet D_k17_n04_010)
    (hasc_k17_n04_010 : D_k17_n04_010 ⊆ ascending 3)
    (hgeom_k17_n04_010 : ∀ x ∈ D_k17_n04_010, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_010 : (fullMatrix (scaleRows 150000 z_k17_n04_010)).det = (-16128834655500000:ℤ) / (150000^4:ℤ))
    {D_k17_n04_011 : Set (cube 3)}
    (hmeas_k17_n04_011 : MeasurableSet D_k17_n04_011)
    (hasc_k17_n04_011 : D_k17_n04_011 ⊆ ascending 3)
    (hgeom_k17_n04_011 : ∀ x ∈ D_k17_n04_011, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_011 : (fullMatrix (scaleRows 300000 z_k17_n04_011)).det = (4409195806800000:ℤ) / (300000^4:ℤ))
    {D_k17_n04_012 : Set (cube 3)}
    (hmeas_k17_n04_012 : MeasurableSet D_k17_n04_012)
    (hasc_k17_n04_012 : D_k17_n04_012 ⊆ ascending 3)
    (hgeom_k17_n04_012 : ∀ x ∈ D_k17_n04_012, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_012 : (fullMatrix (scaleRows 100000 z_k17_n04_012)).det = (3638672539200000:ℤ) / (100000^4:ℤ))
    {D_k17_n04_013 : Set (cube 3)}
    (hmeas_k17_n04_013 : MeasurableSet D_k17_n04_013)
    (hasc_k17_n04_013 : D_k17_n04_013 ⊆ ascending 3)
    (hgeom_k17_n04_013 : ∀ x ∈ D_k17_n04_013, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_013 : (fullMatrix (scaleRows 100000 z_k17_n04_013)).det = (-1909560063600000:ℤ) / (100000^4:ℤ))
    {D_k17_n04_014 : Set (cube 3)}
    (hmeas_k17_n04_014 : MeasurableSet D_k17_n04_014)
    (hasc_k17_n04_014 : D_k17_n04_014 ⊆ ascending 3)
    (hgeom_k17_n04_014 : ∀ x ∈ D_k17_n04_014, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_014 : (fullMatrix (scaleRows 100000 z_k17_n04_014)).det = (-3638672539200000:ℤ) / (100000^4:ℤ))
    {D_k17_n04_015 : Set (cube 3)}
    (hmeas_k17_n04_015 : MeasurableSet D_k17_n04_015)
    (hasc_k17_n04_015 : D_k17_n04_015 ⊆ ascending 3)
    (hgeom_k17_n04_015 : ∀ x ∈ D_k17_n04_015, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_015 : (fullMatrix (scaleRows 50000 z_k17_n04_015)).det = (268147246500000:ℤ) / (50000^4:ℤ))
    {D_k17_n04_016 : Set (cube 3)}
    (hmeas_k17_n04_016 : MeasurableSet D_k17_n04_016)
    (hasc_k17_n04_016 : D_k17_n04_016 ⊆ ascending 3)
    (hgeom_k17_n04_016 : ∀ x ∈ D_k17_n04_016, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_016 : (fullMatrix (scaleRows 50000 z_k17_n04_016)).det = (510955398000000:ℤ) / (50000^4:ℤ))
    {D_k17_n04_017 : Set (cube 3)}
    (hmeas_k17_n04_017 : MeasurableSet D_k17_n04_017)
    (hasc_k17_n04_017 : D_k17_n04_017 ⊆ ascending 3)
    (hgeom_k17_n04_017 : ∀ x ∈ D_k17_n04_017, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_017 : (fullMatrix (scaleRows 50000 z_k17_n04_017)).det = (-559735552950000:ℤ) / (50000^4:ℤ))
    {D_k17_n04_018 : Set (cube 3)}
    (hmeas_k17_n04_018 : MeasurableSet D_k17_n04_018)
    (hasc_k17_n04_018 : D_k17_n04_018 ⊆ ascending 3)
    (hgeom_k17_n04_018 : ∀ x ∈ D_k17_n04_018, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_018 : (fullMatrix (scaleRows 50000 z_k17_n04_018)).det = (-1075233336000000:ℤ) / (50000^4:ℤ))
    {D_k17_n04_019 : Set (cube 3)}
    (hmeas_k17_n04_019 : MeasurableSet D_k17_n04_019)
    (hasc_k17_n04_019 : D_k17_n04_019 ⊆ ascending 3)
    (hgeom_k17_n04_019 : ∀ x ∈ D_k17_n04_019, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_019 : (fullMatrix (scaleRows 50000 z_k17_n04_019)).det = (510955398000000:ℤ) / (50000^4:ℤ))
    {D_k17_n04_020 : Set (cube 3)}
    (hmeas_k17_n04_020 : MeasurableSet D_k17_n04_020)
    (hasc_k17_n04_020 : D_k17_n04_020 ⊆ ascending 3)
    (hgeom_k17_n04_020 : ∀ x ∈ D_k17_n04_020, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_020 : (fullMatrix (scaleRows 50000 z_k17_n04_020)).det = (-9558806600000:ℤ) / (50000^4:ℤ))
    {D_k17_n04_021 : Set (cube 3)}
    (hmeas_k17_n04_021 : MeasurableSet D_k17_n04_021)
    (hasc_k17_n04_021 : D_k17_n04_021 ⊆ ascending 3)
    (hgeom_k17_n04_021 : ∀ x ∈ D_k17_n04_021, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_021 : (fullMatrix (scaleRows 100000 z_k17_n04_021)).det = (2328914159600000:ℤ) / (100000^4:ℤ))
    {D_k17_n04_022 : Set (cube 3)}
    (hmeas_k17_n04_022 : MeasurableSet D_k17_n04_022)
    (hasc_k17_n04_022 : D_k17_n04_022 ⊆ ascending 3)
    (hgeom_k17_n04_022 : ∀ x ∈ D_k17_n04_022, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 17) (finish x) 2 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_022 : (fullMatrix (scaleRows 50000 z_k17_n04_022)).det = (-2014152937600000:ℤ) / (50000^4:ℤ))
    {D_k17_n04_023 : Set (cube 3)}
    (hmeas_k17_n04_023 : MeasurableSet D_k17_n04_023)
    (hasc_k17_n04_023 : D_k17_n04_023 ⊆ ascending 3)
    (hgeom_k17_n04_023 : ∀ x ∈ D_k17_n04_023, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_1 ∧ ExtD.rankAt (zeta 17) (finish x) 0 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_023 : (fullMatrix (scaleRows 100000 z_k17_n04_023)).det = (211768200000:ℤ) / (100000^4:ℤ))
    {D_k17_n04_024 : Set (cube 3)}
    (hmeas_k17_n04_024 : MeasurableSet D_k17_n04_024)
    (hasc_k17_n04_024 : D_k17_n04_024 ⊆ ascending 3)
    (hgeom_k17_n04_024 : ∀ x ∈ D_k17_n04_024, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_1 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_024 : (fullMatrix (scaleRows 300000 z_k17_n04_024)).det = (-800017041600000:ℤ) / (300000^4:ℤ))
    {D_k17_n04_025 : Set (cube 3)}
    (hmeas_k17_n04_025 : MeasurableSet D_k17_n04_025)
    (hasc_k17_n04_025 : D_k17_n04_025 ⊆ ascending 3)
    (hgeom_k17_n04_025 : ∀ x ∈ D_k17_n04_025, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_1 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_025 : (fullMatrix (scaleRows 300000 z_k17_n04_025)).det = (38112376478400000:ℤ) / (300000^4:ℤ))
    {D_k17_n04_026 : Set (cube 3)}
    (hmeas_k17_n04_026 : MeasurableSet D_k17_n04_026)
    (hasc_k17_n04_026 : D_k17_n04_026 ⊆ ascending 3)
    (hgeom_k17_n04_026 : ∀ x ∈ D_k17_n04_026, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_1 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_026 : (fullMatrix (scaleRows 300000 z_k17_n04_026)).det = (-1754213045126400000:ℤ) / (300000^4:ℤ))
    {D_k17_n04_027 : Set (cube 3)}
    (hmeas_k17_n04_027 : MeasurableSet D_k17_n04_027)
    (hasc_k17_n04_027 : D_k17_n04_027 ⊆ ascending 3)
    (hgeom_k17_n04_027 : ∀ x ∈ D_k17_n04_027, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_1 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_027 : (fullMatrix (scaleRows 300000 z_k17_n04_027)).det = (59404409726400000:ℤ) / (300000^4:ℤ))
    {D_k17_n04_028 : Set (cube 3)}
    (hmeas_k17_n04_028 : MeasurableSet D_k17_n04_028)
    (hasc_k17_n04_028 : D_k17_n04_028 ⊆ ascending 3)
    (hgeom_k17_n04_028 : ∀ x ∈ D_k17_n04_028, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_1 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_028 : (fullMatrix (scaleRows 150000 z_k17_n04_028)).det = (-124052882400000:ℤ) / (150000^4:ℤ))
    {D_k17_n04_029 : Set (cube 3)}
    (hmeas_k17_n04_029 : MeasurableSet D_k17_n04_029)
    (hasc_k17_n04_029 : D_k17_n04_029 ⊆ ascending 3)
    (hgeom_k17_n04_029 : ∀ x ∈ D_k17_n04_029, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents4_1 ∧ ExtD.rankAt (zeta 17) (finish x) 1 ∧ readsCut 17 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k17_n04_029 : (fullMatrix (scaleRows 50000 z_k17_n04_029)).det = (39022400000:ℤ) / (50000^4:ℤ)) :
    (sheet 17 (shell (scaleRows 100000 z_k17_n04_000) ∩ D_k17_n04_000)+sheet 17 (shell (scaleRows 100000 z_k17_n04_001) ∩ D_k17_n04_001)+sheet 17 (shell (scaleRows 100000 z_k17_n04_002) ∩ D_k17_n04_002)+sheet 17 (shell (scaleRows 100000 z_k17_n04_003) ∩ D_k17_n04_003)+sheet 17 (shell (scaleRows 50000 z_k17_n04_004) ∩ D_k17_n04_004)+sheet 17 (shell (scaleRows 50000 z_k17_n04_005) ∩ D_k17_n04_005)+sheet 17 (shell (scaleRows 100000 z_k17_n04_006) ∩ D_k17_n04_006)+sheet 17 (shell (scaleRows 50000 z_k17_n04_007) ∩ D_k17_n04_007)+sheet 17 (shell (scaleRows 100000 z_k17_n04_008) ∩ D_k17_n04_008)+sheet 17 (shell (scaleRows 300000 z_k17_n04_009) ∩ D_k17_n04_009)+sheet 17 (shell (scaleRows 150000 z_k17_n04_010) ∩ D_k17_n04_010)+sheet 17 (shell (scaleRows 300000 z_k17_n04_011) ∩ D_k17_n04_011)+sheet 17 (shell (scaleRows 100000 z_k17_n04_012) ∩ D_k17_n04_012)+sheet 17 (shell (scaleRows 100000 z_k17_n04_013) ∩ D_k17_n04_013)+sheet 17 (shell (scaleRows 100000 z_k17_n04_014) ∩ D_k17_n04_014)+sheet 17 (shell (scaleRows 50000 z_k17_n04_015) ∩ D_k17_n04_015)+sheet 17 (shell (scaleRows 50000 z_k17_n04_016) ∩ D_k17_n04_016)+sheet 17 (shell (scaleRows 50000 z_k17_n04_017) ∩ D_k17_n04_017)+sheet 17 (shell (scaleRows 50000 z_k17_n04_018) ∩ D_k17_n04_018)+sheet 17 (shell (scaleRows 50000 z_k17_n04_019) ∩ D_k17_n04_019)+sheet 17 (shell (scaleRows 50000 z_k17_n04_020) ∩ D_k17_n04_020)+sheet 17 (shell (scaleRows 100000 z_k17_n04_021) ∩ D_k17_n04_021)+sheet 17 (shell (scaleRows 50000 z_k17_n04_022) ∩ D_k17_n04_022)+sheet 17 (shell (scaleRows 100000 z_k17_n04_023) ∩ D_k17_n04_023)+sheet 17 (shell (scaleRows 300000 z_k17_n04_024) ∩ D_k17_n04_024)+sheet 17 (shell (scaleRows 300000 z_k17_n04_025) ∩ D_k17_n04_025)+sheet 17 (shell (scaleRows 300000 z_k17_n04_026) ∩ D_k17_n04_026)+sheet 17 (shell (scaleRows 300000 z_k17_n04_027) ∩ D_k17_n04_027)+sheet 17 (shell (scaleRows 150000 z_k17_n04_028) ∩ D_k17_n04_028)+sheet 17 (shell (scaleRows 50000 z_k17_n04_029) ∩ D_k17_n04_029)) ≤ (rate 17 2:ℝ) / 10^14 := by
  calc
    _ ≤ ((1318156170:ℝ) / 10^14+(1602928795:ℝ) / 10^14+(874200680:ℝ) / 10^14+(119120298:ℝ) / 10^14+(2174926385:ℝ) / 10^14+(301273440:ℝ) / 10^14+(6114310:ℝ) / 10^14+(6317135802:ℝ) / 10^14+(261732722:ℝ) / 10^14+(4446524320:ℝ) / 10^14+(6982573108:ℝ) / 10^14+(210693247:ℝ) / 10^14+(9307932547:ℝ) / 10^14+(2002233084:ℝ) / 10^14+(2430563687:ℝ) / 10^14+(11884535035:ℝ) / 10^14+(18778256997:ℝ) / 10^14+(10745357132:ℝ) / 10^14+(17917780671:ℝ) / 10^14+(6590265460:ℝ) / 10^14+(110591110:ℝ) / 10^14+(256452074:ℝ) / 10^14+(1075461529203:ℝ) / 10^14+(956594:ℝ) / 10^14+(30080876:ℝ) / 10^14+(785236619:ℝ) / 10^14+(12809229254:ℝ) / 10^14+(140333912:ℝ) / 10^14+(4773585:ℝ) / 10^14+(127265:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k17_n04_000 hf hmeas_k17_n04_000 hasc_k17_n04_000 hgeom_k17_n04_000 hdet_k17_n04_000) (sheet_k17_n04_001 hf hmeas_k17_n04_001 hasc_k17_n04_001 hgeom_k17_n04_001 hdet_k17_n04_001)) (sheet_k17_n04_002 hf hmeas_k17_n04_002 hasc_k17_n04_002 hgeom_k17_n04_002 hdet_k17_n04_002)) (sheet_k17_n04_003 hf hmeas_k17_n04_003 hasc_k17_n04_003 hgeom_k17_n04_003 hdet_k17_n04_003)) (sheet_k17_n04_004 hf hmeas_k17_n04_004 hasc_k17_n04_004 hgeom_k17_n04_004 hdet_k17_n04_004)) (sheet_k17_n04_005 hf hmeas_k17_n04_005 hasc_k17_n04_005 hgeom_k17_n04_005 hdet_k17_n04_005)) (sheet_k17_n04_006 hf hmeas_k17_n04_006 hasc_k17_n04_006 hgeom_k17_n04_006 hdet_k17_n04_006)) (sheet_k17_n04_007 hf hmeas_k17_n04_007 hasc_k17_n04_007 hgeom_k17_n04_007 hdet_k17_n04_007)) (sheet_k17_n04_008 hf hmeas_k17_n04_008 hasc_k17_n04_008 hgeom_k17_n04_008 hdet_k17_n04_008)) (sheet_k17_n04_009 hf hmeas_k17_n04_009 hasc_k17_n04_009 hgeom_k17_n04_009 hdet_k17_n04_009)) (sheet_k17_n04_010 hf hmeas_k17_n04_010 hasc_k17_n04_010 hgeom_k17_n04_010 hdet_k17_n04_010)) (sheet_k17_n04_011 hf hmeas_k17_n04_011 hasc_k17_n04_011 hgeom_k17_n04_011 hdet_k17_n04_011)) (sheet_k17_n04_012 hf hmeas_k17_n04_012 hasc_k17_n04_012 hgeom_k17_n04_012 hdet_k17_n04_012)) (sheet_k17_n04_013 hf hmeas_k17_n04_013 hasc_k17_n04_013 hgeom_k17_n04_013 hdet_k17_n04_013)) (sheet_k17_n04_014 hf hmeas_k17_n04_014 hasc_k17_n04_014 hgeom_k17_n04_014 hdet_k17_n04_014)) (sheet_k17_n04_015 hf hmeas_k17_n04_015 hasc_k17_n04_015 hgeom_k17_n04_015 hdet_k17_n04_015)) (sheet_k17_n04_016 hf hmeas_k17_n04_016 hasc_k17_n04_016 hgeom_k17_n04_016 hdet_k17_n04_016)) (sheet_k17_n04_017 hf hmeas_k17_n04_017 hasc_k17_n04_017 hgeom_k17_n04_017 hdet_k17_n04_017)) (sheet_k17_n04_018 hf hmeas_k17_n04_018 hasc_k17_n04_018 hgeom_k17_n04_018 hdet_k17_n04_018)) (sheet_k17_n04_019 hf hmeas_k17_n04_019 hasc_k17_n04_019 hgeom_k17_n04_019 hdet_k17_n04_019)) (sheet_k17_n04_020 hf hmeas_k17_n04_020 hasc_k17_n04_020 hgeom_k17_n04_020 hdet_k17_n04_020)) (sheet_k17_n04_021 hf hmeas_k17_n04_021 hasc_k17_n04_021 hgeom_k17_n04_021 hdet_k17_n04_021)) (sheet_k17_n04_022 hf hmeas_k17_n04_022 hasc_k17_n04_022 hgeom_k17_n04_022 hdet_k17_n04_022)) (sheet_k17_n04_023 hf hmeas_k17_n04_023 hasc_k17_n04_023 hgeom_k17_n04_023 hdet_k17_n04_023)) (sheet_k17_n04_024 hf hmeas_k17_n04_024 hasc_k17_n04_024 hgeom_k17_n04_024 hdet_k17_n04_024)) (sheet_k17_n04_025 hf hmeas_k17_n04_025 hasc_k17_n04_025 hgeom_k17_n04_025 hdet_k17_n04_025)) (sheet_k17_n04_026 hf hmeas_k17_n04_026 hasc_k17_n04_026 hgeom_k17_n04_026 hdet_k17_n04_026)) (sheet_k17_n04_027 hf hmeas_k17_n04_027 hasc_k17_n04_027 hgeom_k17_n04_027 hdet_k17_n04_027)) (sheet_k17_n04_028 hf hmeas_k17_n04_028 hasc_k17_n04_028 hgeom_k17_n04_028 hdet_k17_n04_028)) (sheet_k17_n04_029 hf hmeas_k17_n04_029 hasc_k17_n04_029 hgeom_k17_n04_029 hdet_k17_n04_029)
    _ = _ := by rw [←units_k17_n04]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k17_n04

end
end PrimeGap37.ExtM

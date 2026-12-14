import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k13_n04_000 : intRows 4 := ![![21629,21629,21629,35113],![20800,21629,21629,35942],![20800,20800,22458,35942],![20800,20800,20800,37600]]

def a_k13_n04_000 : digs 4 := ![1494706440000000,1504554960000000,1504554960000000,1524252000000000]

def plan_k13_n04_000 : MidPlan 4 4 := (.node 0 3 (.node 2 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 0 2 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k13_n04_000 : ∀ i, ∑ j, z_k13_n04_000 i j = 100000 := by
  decide +kernel

theorem normalized_k13_n04_000 : normalized (scaleRows 100000 z_k13_n04_000) :=
  normalized_of_rows (by decide) rows_k13_n04_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_000 : a_k13_n04_000 = fun i => ExtD.bitHeight 13 383 0 3 100000 (z_k13_n04_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_000 : wideNumer (10^18) plan_k13_n04_000 100000 z_k13_n04_000 a_k13_n04_000 = some 320497389133696653573217093346035105008076800000000000000 := by
  decide +kernel

theorem chopped_k13_n04_000 : Chopped (scaleRows 100000 z_k13_n04_000) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 0 3 100000 (z_k13_n04_000 i))) ((320497389133696653573217093346035105008076800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k13_n04_000]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_000

theorem price_k13_n04_000 (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_000)).det = (113944557800000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k13_n04_000) * (normVol 3 * ((320497389133696653573217093346035105008076800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (34397203687:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_000 hdet (by decide +kernel)

theorem sheet_k13_n04_000 (hf : FiniteKK 13 3) {D_k13_n04_000 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_000)
    (hasc : D_k13_n04_000 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_000, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_000)).det = (113944557800000:ℤ) / (100000^4:ℤ)) :
    sheet 13 (shell (scaleRows 100000 z_k13_n04_000) ∩ D_k13_n04_000) ≤ (34397203687:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_000 100000 z_k13_n04_000 (fun i => ExtD.bitHeight 13 383 0 3 100000 (z_k13_n04_000 i)) = some 320497389133696653573217093346035105008076800000000000000 := by
    rw [←height_k13_n04_000]
    exact evaluate_k13_n04_000
  have htracks : tracks 13 D_k13_n04_000 (scaleRows 100000 z_k13_n04_000) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 0 3 100000 (z_k13_n04_000 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 0) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k13_n04_000) (D := D_k13_n04_000)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_000 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 320497389133696653573217093346035105008076800000000000000) (A := fun i => ExtD.bitHeight 13 383 0 3 100000 (z_k13_n04_000 i)) (Z := z_k13_n04_000) (D := D_k13_n04_000) (t := plan_k13_n04_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_000 htracks
  exact hp.trans (price_k13_n04_000 hdet)

#print axioms rows_k13_n04_000

#print axioms normalized_k13_n04_000

#print axioms height_k13_n04_000

#print axioms evaluate_k13_n04_000

#print axioms chopped_k13_n04_000

#print axioms price_k13_n04_000

#print axioms sheet_k13_n04_000

def z_k13_n04_001 : intRows 4 := ![![20140,21629,21629,36602],![20800,21629,21629,35942],![20800,20800,22458,35942],![20800,20800,20800,37600]]

def a_k13_n04_001 : digs 4 := ![1512395760000000,1504554960000000,1504554960000000,1524252000000000]

def plan_k13_n04_001 : MidPlan 4 4 := (.node 2 3 (.node 1 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k13_n04_001 : ∀ i, ∑ j, z_k13_n04_001 i j = 100000 := by
  decide +kernel

theorem normalized_k13_n04_001 : normalized (scaleRows 100000 z_k13_n04_001) :=
  normalized_of_rows (by decide) rows_k13_n04_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_001 : a_k13_n04_001 = fun i => ExtD.bitHeight 13 383 0 3 100000 (z_k13_n04_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_001 : wideNumer (10^18) plan_k13_n04_001 100000 z_k13_n04_001 a_k13_n04_001 = some 330136714345854886459064996240486621904076800000000000000 := by
  decide +kernel

theorem chopped_k13_n04_001 : Chopped (scaleRows 100000 z_k13_n04_001) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 0 3 100000 (z_k13_n04_001 i))) ((330136714345854886459064996240486621904076800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k13_n04_001]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_001

theorem price_k13_n04_001 (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_001)).det = (-90715812000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k13_n04_001) * (normVol 3 * ((330136714345854886459064996240486621904076800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (28208622039:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_001 hdet (by decide +kernel)

theorem sheet_k13_n04_001 (hf : FiniteKK 13 3) {D_k13_n04_001 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_001)
    (hasc : D_k13_n04_001 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_001, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_001)).det = (-90715812000000:ℤ) / (100000^4:ℤ)) :
    sheet 13 (shell (scaleRows 100000 z_k13_n04_001) ∩ D_k13_n04_001) ≤ (28208622039:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_001 100000 z_k13_n04_001 (fun i => ExtD.bitHeight 13 383 0 3 100000 (z_k13_n04_001 i)) = some 330136714345854886459064996240486621904076800000000000000 := by
    rw [←height_k13_n04_001]
    exact evaluate_k13_n04_001
  have htracks : tracks 13 D_k13_n04_001 (scaleRows 100000 z_k13_n04_001) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 0 3 100000 (z_k13_n04_001 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 0) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k13_n04_001) (D := D_k13_n04_001)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_001 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 330136714345854886459064996240486621904076800000000000000) (A := fun i => ExtD.bitHeight 13 383 0 3 100000 (z_k13_n04_001 i)) (Z := z_k13_n04_001) (D := D_k13_n04_001) (t := plan_k13_n04_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_001 htracks
  exact hp.trans (price_k13_n04_001 hdet)

#print axioms rows_k13_n04_001

#print axioms normalized_k13_n04_001

#print axioms height_k13_n04_001

#print axioms evaluate_k13_n04_001

#print axioms chopped_k13_n04_001

#print axioms price_k13_n04_001

#print axioms sheet_k13_n04_001

def z_k13_n04_002 : intRows 4 := ![![20140,21629,21629,36602],![20800,20800,22458,35942],![20800,20800,20800,37600],![20140,20800,20800,38260]]

def a_k13_n04_002 : digs 4 := ![1512395760000000,1504554960000000,1524252000000000,1532092800000000]

def plan_k13_n04_002 : MidPlan 4 4 := (.node 1 3 (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k13_n04_002 : ∀ i, ∑ j, z_k13_n04_002 i j = 100000 := by
  decide +kernel

theorem normalized_k13_n04_002 : normalized (scaleRows 100000 z_k13_n04_002) :=
  normalized_of_rows (by decide) rows_k13_n04_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_002 : a_k13_n04_002 = fun i => ExtD.bitHeight 13 383 0 3 100000 (z_k13_n04_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_002 : wideNumer (10^18) plan_k13_n04_002 100000 z_k13_n04_002 a_k13_n04_002 = some 342575515408404158854399707301992462850252800000000000000 := by
  decide +kernel

theorem chopped_k13_n04_002 : Chopped (scaleRows 100000 z_k13_n04_002) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 0 3 100000 (z_k13_n04_002 i))) ((342575515408404158854399707301992462850252800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k13_n04_002]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_002

theorem price_k13_n04_002 (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_002)).det = (90715812000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k13_n04_002) * (normVol 3 * ((342575515408404158854399707301992462850252800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (29271458804:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_002 hdet (by decide +kernel)

theorem sheet_k13_n04_002 (hf : FiniteKK 13 3) {D_k13_n04_002 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_002)
    (hasc : D_k13_n04_002 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_002, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_002)).det = (90715812000000:ℤ) / (100000^4:ℤ)) :
    sheet 13 (shell (scaleRows 100000 z_k13_n04_002) ∩ D_k13_n04_002) ≤ (29271458804:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_002 100000 z_k13_n04_002 (fun i => ExtD.bitHeight 13 383 0 3 100000 (z_k13_n04_002 i)) = some 342575515408404158854399707301992462850252800000000000000 := by
    rw [←height_k13_n04_002]
    exact evaluate_k13_n04_002
  have htracks : tracks 13 D_k13_n04_002 (scaleRows 100000 z_k13_n04_002) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 0 3 100000 (z_k13_n04_002 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 0) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k13_n04_002) (D := D_k13_n04_002)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_002 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 342575515408404158854399707301992462850252800000000000000) (A := fun i => ExtD.bitHeight 13 383 0 3 100000 (z_k13_n04_002 i)) (Z := z_k13_n04_002) (D := D_k13_n04_002) (t := plan_k13_n04_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_002 htracks
  exact hp.trans (price_k13_n04_002 hdet)

#print axioms rows_k13_n04_002

#print axioms normalized_k13_n04_002

#print axioms height_k13_n04_002

#print axioms evaluate_k13_n04_002

#print axioms chopped_k13_n04_002

#print axioms price_k13_n04_002

#print axioms sheet_k13_n04_002

def z_k13_n04_003 : intRows 4 := ![![20140,21629,21629,36602],![20800,20800,22458,35942],![20140,20800,22458,36602],![20140,20800,20800,38260]]

def a_k13_n04_003 : digs 4 := ![1512395760000000,1504554960000000,1512395760000000,1532092800000000]

def plan_k13_n04_003 : MidPlan 4 4 := (.node 1 3 (.node 2 3 (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 0 1 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k13_n04_003 : ∀ i, ∑ j, z_k13_n04_003 i j = 100000 := by
  decide +kernel

theorem normalized_k13_n04_003 : normalized (scaleRows 100000 z_k13_n04_003) :=
  normalized_of_rows (by decide) rows_k13_n04_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_003 : a_k13_n04_003 = fun i => ExtD.bitHeight 13 383 0 3 100000 (z_k13_n04_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_003 : wideNumer (10^18) plan_k13_n04_003 100000 z_k13_n04_003 a_k13_n04_003 = some 345245953008037621091132800102924453450752000000000000000 := by
  decide +kernel

theorem chopped_k13_n04_003 : Chopped (scaleRows 100000 z_k13_n04_003) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 0 3 100000 (z_k13_n04_003 i))) ((345245953008037621091132800102924453450752000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k13_n04_003]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_003

theorem price_k13_n04_003 (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_003)).det = (-90715812000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k13_n04_003) * (normVol 3 * ((345245953008037621091132800102924453450752000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (29499635077:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_003 hdet (by decide +kernel)

theorem sheet_k13_n04_003 (hf : FiniteKK 13 3) {D_k13_n04_003 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_003)
    (hasc : D_k13_n04_003 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_003, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_003)).det = (-90715812000000:ℤ) / (100000^4:ℤ)) :
    sheet 13 (shell (scaleRows 100000 z_k13_n04_003) ∩ D_k13_n04_003) ≤ (29499635077:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_003 100000 z_k13_n04_003 (fun i => ExtD.bitHeight 13 383 0 3 100000 (z_k13_n04_003 i)) = some 345245953008037621091132800102924453450752000000000000000 := by
    rw [←height_k13_n04_003]
    exact evaluate_k13_n04_003
  have htracks : tracks 13 D_k13_n04_003 (scaleRows 100000 z_k13_n04_003) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 0 3 100000 (z_k13_n04_003 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 0) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k13_n04_003) (D := D_k13_n04_003)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_003 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 345245953008037621091132800102924453450752000000000000000) (A := fun i => ExtD.bitHeight 13 383 0 3 100000 (z_k13_n04_003 i)) (Z := z_k13_n04_003) (D := D_k13_n04_003) (t := plan_k13_n04_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_003 htracks
  exact hp.trans (price_k13_n04_003 hdet)

#print axioms rows_k13_n04_003

#print axioms normalized_k13_n04_003

#print axioms height_k13_n04_003

#print axioms evaluate_k13_n04_003

#print axioms chopped_k13_n04_003

#print axioms price_k13_n04_003

#print axioms sheet_k13_n04_003

def z_k13_n04_004 : intRows 4 := ![![10070,10070,11559,18301],![10400,10400,11229,17971],![10400,10400,10400,18800],![10070,10400,10400,19130]]

def a_k13_n04_004 : digs 4 := ![756197880000000,752277480000000,762126000000000,766046400000000]

def plan_k13_n04_004 : MidPlan 4 4 := (.node 0 3 (.node 1 3 (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k13_n04_004 : ∀ i, ∑ j, z_k13_n04_004 i j = 50000 := by
  decide +kernel

theorem normalized_k13_n04_004 : normalized (scaleRows 50000 z_k13_n04_004) :=
  normalized_of_rows (by decide) rows_k13_n04_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_004 : a_k13_n04_004 = fun i => ExtD.bitHeight 13 383 0 3 50000 (z_k13_n04_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_004 : wideNumer (10^18) plan_k13_n04_004 50000 z_k13_n04_004 a_k13_n04_004 = some 87170704834662257137322712287360131032883200000000000000 := by
  decide +kernel

theorem chopped_k13_n04_004 : Chopped (scaleRows 50000 z_k13_n04_004) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 0 3 50000 (z_k13_n04_004 i))) ((87170704834662257137322712287360131032883200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k13_n04_004]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_004

theorem price_k13_n04_004 (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_004)).det = (-4513905000000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k13_n04_004) * (normVol 3 * ((87170704834662257137322712287360131032883200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (23719634959:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_004 hdet (by decide +kernel)

theorem sheet_k13_n04_004 (hf : FiniteKK 13 3) {D_k13_n04_004 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_004)
    (hasc : D_k13_n04_004 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_004, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_004)).det = (-4513905000000:ℤ) / (50000^4:ℤ)) :
    sheet 13 (shell (scaleRows 50000 z_k13_n04_004) ∩ D_k13_n04_004) ≤ (23719634959:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_004 50000 z_k13_n04_004 (fun i => ExtD.bitHeight 13 383 0 3 50000 (z_k13_n04_004 i)) = some 87170704834662257137322712287360131032883200000000000000 := by
    rw [←height_k13_n04_004]
    exact evaluate_k13_n04_004
  have htracks : tracks 13 D_k13_n04_004 (scaleRows 50000 z_k13_n04_004) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 0 3 50000 (z_k13_n04_004 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 0) (r := 3)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k13_n04_004) (D := D_k13_n04_004)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_004 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 87170704834662257137322712287360131032883200000000000000) (A := fun i => ExtD.bitHeight 13 383 0 3 50000 (z_k13_n04_004 i)) (Z := z_k13_n04_004) (D := D_k13_n04_004) (t := plan_k13_n04_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_004 htracks
  exact hp.trans (price_k13_n04_004 hdet)

#print axioms rows_k13_n04_004

#print axioms normalized_k13_n04_004

#print axioms height_k13_n04_004

#print axioms evaluate_k13_n04_004

#print axioms chopped_k13_n04_004

#print axioms price_k13_n04_004

#print axioms sheet_k13_n04_004

def z_k13_n04_005 : intRows 4 := ![![10070,10070,11559,18301],![10400,10400,11229,17971],![10070,10400,11229,18301],![10070,10400,10400,19130]]

def a_k13_n04_005 : digs 4 := ![756197880000000,752277480000000,756197880000000,766046400000000]

def plan_k13_n04_005 : MidPlan 4 4 := (.node 0 3 (.node 1 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 1 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k13_n04_005 : ∀ i, ∑ j, z_k13_n04_005 i j = 50000 := by
  decide +kernel

theorem normalized_k13_n04_005 : normalized (scaleRows 50000 z_k13_n04_005) :=
  normalized_of_rows (by decide) rows_k13_n04_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_005 : a_k13_n04_005 = fun i => ExtD.bitHeight 13 383 0 3 50000 (z_k13_n04_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_005 : wideNumer (10^18) plan_k13_n04_005 50000 z_k13_n04_005 a_k13_n04_005 = some 87850647170490706578752102760535615092787200000000000000 := by
  decide +kernel

theorem chopped_k13_n04_005 : Chopped (scaleRows 50000 z_k13_n04_005) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 0 3 50000 (z_k13_n04_005 i))) ((87850647170490706578752102760535615092787200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k13_n04_005]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_005

theorem price_k13_n04_005 (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_005)).det = (4513905000000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k13_n04_005) * (normVol 3 * ((87850647170490706578752102760535615092787200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (23904651061:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_005 hdet (by decide +kernel)

theorem sheet_k13_n04_005 (hf : FiniteKK 13 3) {D_k13_n04_005 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_005)
    (hasc : D_k13_n04_005 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_005, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_005)).det = (4513905000000:ℤ) / (50000^4:ℤ)) :
    sheet 13 (shell (scaleRows 50000 z_k13_n04_005) ∩ D_k13_n04_005) ≤ (23904651061:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_005 50000 z_k13_n04_005 (fun i => ExtD.bitHeight 13 383 0 3 50000 (z_k13_n04_005 i)) = some 87850647170490706578752102760535615092787200000000000000 := by
    rw [←height_k13_n04_005]
    exact evaluate_k13_n04_005
  have htracks : tracks 13 D_k13_n04_005 (scaleRows 50000 z_k13_n04_005) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 0 3 50000 (z_k13_n04_005 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 0) (r := 3)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k13_n04_005) (D := D_k13_n04_005)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_005 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 87850647170490706578752102760535615092787200000000000000) (A := fun i => ExtD.bitHeight 13 383 0 3 50000 (z_k13_n04_005 i)) (Z := z_k13_n04_005) (D := D_k13_n04_005) (t := plan_k13_n04_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_005 htracks
  exact hp.trans (price_k13_n04_005 hdet)

#print axioms rows_k13_n04_005

#print axioms normalized_k13_n04_005

#print axioms height_k13_n04_005

#print axioms evaluate_k13_n04_005

#print axioms chopped_k13_n04_005

#print axioms price_k13_n04_005

#print axioms sheet_k13_n04_005

def z_k13_n04_006 : intRows 4 := ![![10070,10070,11559,18301],![10400,10400,10400,18800],![10070,10400,10400,19130],![10070,10070,10400,19460]]

def a_k13_n04_006 : digs 4 := ![756197880000000,762126000000000,766046400000000,769966800000000]

def plan_k13_n04_006 : MidPlan 4 4 := (.node 0 3 (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k13_n04_006 : ∀ i, ∑ j, z_k13_n04_006 i j = 50000 := by
  decide +kernel

theorem normalized_k13_n04_006 : normalized (scaleRows 50000 z_k13_n04_006) :=
  normalized_of_rows (by decide) rows_k13_n04_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_006 : a_k13_n04_006 = fun i => ExtD.bitHeight 13 383 0 3 50000 (z_k13_n04_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_006 : wideNumer (10^18) plan_k13_n04_006 50000 z_k13_n04_006 a_k13_n04_006 = some 92516731768099248826462040765940316272691200000000000000 := by
  decide +kernel

theorem chopped_k13_n04_006 : Chopped (scaleRows 50000 z_k13_n04_006) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 0 3 50000 (z_k13_n04_006 i))) ((92516731768099248826462040765940316272691200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k13_n04_006]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_006

theorem price_k13_n04_006 (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_006)).det = (6310755000000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k13_n04_006) * (normVol 3 * ((92516731768099248826462040765940316272691200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (35195458840:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_006 hdet (by decide +kernel)

theorem sheet_k13_n04_006 (hf : FiniteKK 13 3) {D_k13_n04_006 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_006)
    (hasc : D_k13_n04_006 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_006, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_006)).det = (6310755000000:ℤ) / (50000^4:ℤ)) :
    sheet 13 (shell (scaleRows 50000 z_k13_n04_006) ∩ D_k13_n04_006) ≤ (35195458840:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_006 50000 z_k13_n04_006 (fun i => ExtD.bitHeight 13 383 0 3 50000 (z_k13_n04_006 i)) = some 92516731768099248826462040765940316272691200000000000000 := by
    rw [←height_k13_n04_006]
    exact evaluate_k13_n04_006
  have htracks : tracks 13 D_k13_n04_006 (scaleRows 50000 z_k13_n04_006) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 0 3 50000 (z_k13_n04_006 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 0) (r := 3)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k13_n04_006) (D := D_k13_n04_006)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_006 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 92516731768099248826462040765940316272691200000000000000) (A := fun i => ExtD.bitHeight 13 383 0 3 50000 (z_k13_n04_006 i)) (Z := z_k13_n04_006) (D := D_k13_n04_006) (t := plan_k13_n04_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_006 htracks
  exact hp.trans (price_k13_n04_006 hdet)

#print axioms rows_k13_n04_006

#print axioms normalized_k13_n04_006

#print axioms height_k13_n04_006

#print axioms evaluate_k13_n04_006

#print axioms chopped_k13_n04_006

#print axioms price_k13_n04_006

#print axioms sheet_k13_n04_006

def z_k13_n04_007 : intRows 4 := ![![1007,1007,1007,1979],![1040,1040,1040,1880],![1007,1040,1040,1913],![1007,1007,1040,1946]]

def a_k13_n04_007 : digs 4 := ![77388720000000,76212600000000,76604640000000,76996680000000]

def plan_k13_n04_007 : MidPlan 4 4 := (.node 0 1 (.node 1 3 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k13_n04_007 : ∀ i, ∑ j, z_k13_n04_007 i j = 5000 := by
  decide +kernel

theorem normalized_k13_n04_007 : normalized (scaleRows 5000 z_k13_n04_007) :=
  normalized_of_rows (by decide) rows_k13_n04_007

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_007 : a_k13_n04_007 = fun i => ExtD.bitHeight 13 383 0 3 5000 (z_k13_n04_007 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_007 : wideNumer (10^18) plan_k13_n04_007 5000 z_k13_n04_007 a_k13_n04_007 = some 966897636546415937448264380511900158361600000000000000 := by
  decide +kernel

theorem chopped_k13_n04_007 : Chopped (scaleRows 5000 z_k13_n04_007) (scaleVec 30000000000000 (fun i => ExtD.bitHeight 13 383 0 3 5000 (z_k13_n04_007 i))) ((966897636546415937448264380511900158361600000000000000:ℝ) / treeDenom 4 4 (10^18) 30000000000000) := by
  rw [←height_k13_n04_007]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_007

theorem price_k13_n04_007 (hdet : (fullMatrix (scaleRows 5000 z_k13_n04_007)).det = (-179685000:ℤ) / (5000^4:ℤ)) :
    jac (scaleRows 5000 z_k13_n04_007) * (normVol 3 * ((966897636546415937448264380511900158361600000000000000:ℝ) / treeDenom 4 4 (10^18) 30000000000000)) ≤
      (10473150670:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_007 hdet (by decide +kernel)

theorem sheet_k13_n04_007 (hf : FiniteKK 13 3) {D_k13_n04_007 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_007)
    (hasc : D_k13_n04_007 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_007, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 5000 z_k13_n04_007)).det = (-179685000:ℤ) / (5000^4:ℤ)) :
    sheet 13 (shell (scaleRows 5000 z_k13_n04_007) ∩ D_k13_n04_007) ≤ (10473150670:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_007 5000 z_k13_n04_007 (fun i => ExtD.bitHeight 13 383 0 3 5000 (z_k13_n04_007 i)) = some 966897636546415937448264380511900158361600000000000000 := by
    rw [←height_k13_n04_007]
    exact evaluate_k13_n04_007
  have htracks : tracks 13 D_k13_n04_007 (scaleRows 5000 z_k13_n04_007) (scaleVec 30000000000000 (fun i => ExtD.bitHeight 13 383 0 3 5000 (z_k13_n04_007 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 0) (r := 3)
      (P := ExtD.parents4_0) (d := 5000) (Z := z_k13_n04_007) (D := D_k13_n04_007)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_007 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 5000) (e := 30000000000000)
    (c := 966897636546415937448264380511900158361600000000000000) (A := fun i => ExtD.bitHeight 13 383 0 3 5000 (z_k13_n04_007 i)) (Z := z_k13_n04_007) (D := D_k13_n04_007) (t := plan_k13_n04_007)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_007 htracks
  exact hp.trans (price_k13_n04_007 hdet)

#print axioms rows_k13_n04_007

#print axioms normalized_k13_n04_007

#print axioms height_k13_n04_007

#print axioms evaluate_k13_n04_007

#print axioms chopped_k13_n04_007

#print axioms price_k13_n04_007

#print axioms sheet_k13_n04_007

def z_k13_n04_008 : intRows 4 := ![![13484,21629,21629,43258],![20140,21629,21629,36602],![20140,20800,22458,36602],![20140,20800,20800,38260]]

def a_k13_n04_008 : digs 4 := ![319469040000000,240395760000000,240395760000000,260092800000000]

def plan_k13_n04_008 : MidPlan 4 4 := (.node 0 2 (.node 0 1 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k13_n04_008 : ∀ i, ∑ j, z_k13_n04_008 i j = 100000 := by
  decide +kernel

theorem normalized_k13_n04_008 : normalized (scaleRows 100000 z_k13_n04_008) :=
  normalized_of_rows (by decide) rows_k13_n04_008

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_008 : a_k13_n04_008 = fun i => ExtD.bitHeight 13 383 1 3 100000 (z_k13_n04_008 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_008 : wideNumer (10^18) plan_k13_n04_008 100000 z_k13_n04_008 a_k13_n04_008 = some 14167020427608935956630279867010812538265600000000000000 := by
  decide +kernel

theorem chopped_k13_n04_008 : Chopped (scaleRows 100000 z_k13_n04_008) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 1 3 100000 (z_k13_n04_008 i))) ((14167020427608935956630279867010812538265600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k13_n04_008]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_008

theorem price_k13_n04_008 (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_008)).det = (-914855219200000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k13_n04_008) * (normVol 3 * ((14167020427608935956630279867010812538265600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (12207758943:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_008 hdet (by decide +kernel)

theorem sheet_k13_n04_008 (hf : FiniteKK 13 3) {D_k13_n04_008 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_008)
    (hasc : D_k13_n04_008 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_008, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_008)).det = (-914855219200000:ℤ) / (100000^4:ℤ)) :
    sheet 13 (shell (scaleRows 100000 z_k13_n04_008) ∩ D_k13_n04_008) ≤ (12207758943:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_008 100000 z_k13_n04_008 (fun i => ExtD.bitHeight 13 383 1 3 100000 (z_k13_n04_008 i)) = some 14167020427608935956630279867010812538265600000000000000 := by
    rw [←height_k13_n04_008]
    exact evaluate_k13_n04_008
  have htracks : tracks 13 D_k13_n04_008 (scaleRows 100000 z_k13_n04_008) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 1 3 100000 (z_k13_n04_008 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k13_n04_008) (D := D_k13_n04_008)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_008 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 14167020427608935956630279867010812538265600000000000000) (A := fun i => ExtD.bitHeight 13 383 1 3 100000 (z_k13_n04_008 i)) (Z := z_k13_n04_008) (D := D_k13_n04_008) (t := plan_k13_n04_008)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_008 htracks
  exact hp.trans (price_k13_n04_008 hdet)

#print axioms rows_k13_n04_008

#print axioms normalized_k13_n04_008

#print axioms height_k13_n04_008

#print axioms evaluate_k13_n04_008

#print axioms chopped_k13_n04_008

#print axioms price_k13_n04_008

#print axioms sheet_k13_n04_008

def z_k13_n04_009 : intRows 4 := ![![13484,21629,21629,43258],![20140,20800,22458,36602],![20140,20800,20800,38260],![15142,20800,20800,43258]]

def a_k13_n04_009 : digs 4 := ![319469040000000,240395760000000,260092800000000,319469040000000]

def plan_k13_n04_009 : MidPlan 4 4 := (.node 0 1 (.node 1 3 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k13_n04_009 : ∀ i, ∑ j, z_k13_n04_009 i j = 100000 := by
  decide +kernel

theorem normalized_k13_n04_009 : normalized (scaleRows 100000 z_k13_n04_009) :=
  normalized_of_rows (by decide) rows_k13_n04_009

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_009 : a_k13_n04_009 = fun i => ExtD.bitHeight 13 383 1 3 100000 (z_k13_n04_009 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_009 : wideNumer (10^18) plan_k13_n04_009 100000 z_k13_n04_009 a_k13_n04_009 = some 19749845011621768196744630174621552387481600000000000000 := by
  decide +kernel

theorem chopped_k13_n04_009 : Chopped (scaleRows 100000 z_k13_n04_009) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 1 3 100000 (z_k13_n04_009 i))) ((19749845011621768196744630174621552387481600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k13_n04_009]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_009

theorem price_k13_n04_009 (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_009)).det = (686966103600000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k13_n04_009) * (normVol 3 * ((19749845011621768196744630174621552387481600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (12779211421:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_009 hdet (by decide +kernel)

theorem sheet_k13_n04_009 (hf : FiniteKK 13 3) {D_k13_n04_009 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_009)
    (hasc : D_k13_n04_009 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_009, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_009)).det = (686966103600000:ℤ) / (100000^4:ℤ)) :
    sheet 13 (shell (scaleRows 100000 z_k13_n04_009) ∩ D_k13_n04_009) ≤ (12779211421:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_009 100000 z_k13_n04_009 (fun i => ExtD.bitHeight 13 383 1 3 100000 (z_k13_n04_009 i)) = some 19749845011621768196744630174621552387481600000000000000 := by
    rw [←height_k13_n04_009]
    exact evaluate_k13_n04_009
  have htracks : tracks 13 D_k13_n04_009 (scaleRows 100000 z_k13_n04_009) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 1 3 100000 (z_k13_n04_009 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k13_n04_009) (D := D_k13_n04_009)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_009 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 19749845011621768196744630174621552387481600000000000000) (A := fun i => ExtD.bitHeight 13 383 1 3 100000 (z_k13_n04_009 i)) (Z := z_k13_n04_009) (D := D_k13_n04_009) (t := plan_k13_n04_009)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_009 htracks
  exact hp.trans (price_k13_n04_009 hdet)

#print axioms rows_k13_n04_009

#print axioms normalized_k13_n04_009

#print axioms height_k13_n04_009

#print axioms evaluate_k13_n04_009

#print axioms chopped_k13_n04_009

#print axioms price_k13_n04_009

#print axioms sheet_k13_n04_009

def z_k13_n04_010 : intRows 4 := ![![13484,21629,21629,43258],![20140,20800,22458,36602],![13484,20800,22458,43258],![15142,20800,20800,43258]]

def a_k13_n04_010 : digs 4 := ![319469040000000,240395760000000,319469040000000,319469040000000]

def plan_k13_n04_010 : MidPlan 4 4 := (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k13_n04_010 : ∀ i, ∑ j, z_k13_n04_010 i j = 100000 := by
  decide +kernel

theorem normalized_k13_n04_010 : normalized (scaleRows 100000 z_k13_n04_010) :=
  normalized_of_rows (by decide) rows_k13_n04_010

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_010 : a_k13_n04_010 = fun i => ExtD.bitHeight 13 383 1 3 100000 (z_k13_n04_010 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_010 : wideNumer (10^18) plan_k13_n04_010 100000 z_k13_n04_010 a_k13_n04_010 = some 27994610628627809457425622162416292357734400000000000000 := by
  decide +kernel

theorem chopped_k13_n04_010 : Chopped (scaleRows 100000 z_k13_n04_010) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 1 3 100000 (z_k13_n04_010 i))) ((27994610628627809457425622162416292357734400000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k13_n04_010]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_010

theorem price_k13_n04_010 (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_010)).det = (-914855219200000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k13_n04_010) * (normVol 3 * ((27994610628627809457425622162416292357734400000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (24123029962:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_010 hdet (by decide +kernel)

theorem sheet_k13_n04_010 (hf : FiniteKK 13 3) {D_k13_n04_010 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_010)
    (hasc : D_k13_n04_010 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_010, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_010)).det = (-914855219200000:ℤ) / (100000^4:ℤ)) :
    sheet 13 (shell (scaleRows 100000 z_k13_n04_010) ∩ D_k13_n04_010) ≤ (24123029962:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_010 100000 z_k13_n04_010 (fun i => ExtD.bitHeight 13 383 1 3 100000 (z_k13_n04_010 i)) = some 27994610628627809457425622162416292357734400000000000000 := by
    rw [←height_k13_n04_010]
    exact evaluate_k13_n04_010
  have htracks : tracks 13 D_k13_n04_010 (scaleRows 100000 z_k13_n04_010) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 1 3 100000 (z_k13_n04_010 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k13_n04_010) (D := D_k13_n04_010)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_010 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 27994610628627809457425622162416292357734400000000000000) (A := fun i => ExtD.bitHeight 13 383 1 3 100000 (z_k13_n04_010 i)) (Z := z_k13_n04_010) (D := D_k13_n04_010) (t := plan_k13_n04_010)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_010 htracks
  exact hp.trans (price_k13_n04_010 hdet)

#print axioms rows_k13_n04_010

#print axioms normalized_k13_n04_010

#print axioms height_k13_n04_010

#print axioms evaluate_k13_n04_010

#print axioms chopped_k13_n04_010

#print axioms price_k13_n04_010

#print axioms sheet_k13_n04_010

def z_k13_n04_011 : intRows 4 := ![![10070,10070,11559,18301],![10070,10400,11229,18301],![10070,10400,10400,19130],![7571,10400,10400,21629]]

def a_k13_n04_011 : digs 4 := ![120197880000000,120197880000000,130046400000000,159734520000000]

def plan_k13_n04_011 : MidPlan 4 4 := (.node 0 3 (.node 1 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k13_n04_011 : ∀ i, ∑ j, z_k13_n04_011 i j = 50000 := by
  decide +kernel

theorem normalized_k13_n04_011 : normalized (scaleRows 50000 z_k13_n04_011) :=
  normalized_of_rows (by decide) rows_k13_n04_011

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_011 : a_k13_n04_011 = fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_011 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_011 : wideNumer (10^18) plan_k13_n04_011 50000 z_k13_n04_011 a_k13_n04_011 = some 3367710664600629914277798860706482507059200000000000000 := by
  decide +kernel

theorem chopped_k13_n04_011 : Chopped (scaleRows 50000 z_k13_n04_011) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_011 i))) ((3367710664600629914277798860706482507059200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k13_n04_011]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_011

theorem price_k13_n04_011 (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_011)).det = (-34182571500000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k13_n04_011) * (normVol 3 * ((3367710664600629914277798860706482507059200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (6939441707:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_011 hdet (by decide +kernel)

theorem sheet_k13_n04_011 (hf : FiniteKK 13 3) {D_k13_n04_011 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_011)
    (hasc : D_k13_n04_011 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_011, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_011)).det = (-34182571500000:ℤ) / (50000^4:ℤ)) :
    sheet 13 (shell (scaleRows 50000 z_k13_n04_011) ∩ D_k13_n04_011) ≤ (6939441707:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_011 50000 z_k13_n04_011 (fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_011 i)) = some 3367710664600629914277798860706482507059200000000000000 := by
    rw [←height_k13_n04_011]
    exact evaluate_k13_n04_011
  have htracks : tracks 13 D_k13_n04_011 (scaleRows 50000 z_k13_n04_011) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_011 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k13_n04_011) (D := D_k13_n04_011)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_011 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 3367710664600629914277798860706482507059200000000000000) (A := fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_011 i)) (Z := z_k13_n04_011) (D := D_k13_n04_011) (t := plan_k13_n04_011)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_011 htracks
  exact hp.trans (price_k13_n04_011 hdet)

#print axioms rows_k13_n04_011

#print axioms normalized_k13_n04_011

#print axioms height_k13_n04_011

#print axioms evaluate_k13_n04_011

#print axioms chopped_k13_n04_011

#print axioms price_k13_n04_011

#print axioms sheet_k13_n04_011

def z_k13_n04_012 : intRows 4 := ![![10070,10070,11559,18301],![10070,10400,11229,18301],![6742,10400,11229,21629],![7571,10400,10400,21629]]

def a_k13_n04_012 : digs 4 := ![120197880000000,120197880000000,159734520000000,159734520000000]

def plan_k13_n04_012 : MidPlan 4 4 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k13_n04_012 : ∀ i, ∑ j, z_k13_n04_012 i j = 50000 := by
  decide +kernel

theorem normalized_k13_n04_012 : normalized (scaleRows 50000 z_k13_n04_012) :=
  normalized_of_rows (by decide) rows_k13_n04_012

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_012 : a_k13_n04_012 = fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_012 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_012 : wideNumer (10^18) plan_k13_n04_012 50000 z_k13_n04_012 a_k13_n04_012 = some 4838159421071743167119347050314318266368000000000000000 := by
  decide +kernel

theorem chopped_k13_n04_012 : Chopped (scaleRows 50000 z_k13_n04_012) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_012 i))) ((4838159421071743167119347050314318266368000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k13_n04_012]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_012

theorem price_k13_n04_012 (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_012)).det = (45522048000000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k13_n04_012) * (normVol 3 * ((4838159421071743167119347050314318266368000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (13276603817:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_012 hdet (by decide +kernel)

theorem sheet_k13_n04_012 (hf : FiniteKK 13 3) {D_k13_n04_012 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_012)
    (hasc : D_k13_n04_012 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_012, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_012)).det = (45522048000000:ℤ) / (50000^4:ℤ)) :
    sheet 13 (shell (scaleRows 50000 z_k13_n04_012) ∩ D_k13_n04_012) ≤ (13276603817:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_012 50000 z_k13_n04_012 (fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_012 i)) = some 4838159421071743167119347050314318266368000000000000000 := by
    rw [←height_k13_n04_012]
    exact evaluate_k13_n04_012
  have htracks : tracks 13 D_k13_n04_012 (scaleRows 50000 z_k13_n04_012) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_012 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k13_n04_012) (D := D_k13_n04_012)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_012 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 4838159421071743167119347050314318266368000000000000000) (A := fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_012 i)) (Z := z_k13_n04_012) (D := D_k13_n04_012) (t := plan_k13_n04_012)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_012 htracks
  exact hp.trans (price_k13_n04_012 hdet)

#print axioms rows_k13_n04_012

#print axioms normalized_k13_n04_012

#print axioms height_k13_n04_012

#print axioms evaluate_k13_n04_012

#print axioms chopped_k13_n04_012

#print axioms price_k13_n04_012

#print axioms sheet_k13_n04_012

def z_k13_n04_013 : intRows 4 := ![![10070,10070,11559,18301],![6742,10070,11559,21629],![6742,10400,11229,21629],![7571,10400,10400,21629]]

def a_k13_n04_013 : digs 4 := ![120197880000000,159734520000000,159734520000000,159734520000000]

def plan_k13_n04_013 : MidPlan 4 4 := (.node 0 2 (.node 0 1 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k13_n04_013 : ∀ i, ∑ j, z_k13_n04_013 i j = 50000 := by
  decide +kernel

theorem normalized_k13_n04_013 : normalized (scaleRows 50000 z_k13_n04_013) :=
  normalized_of_rows (by decide) rows_k13_n04_013

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_013 : a_k13_n04_013 = fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_013 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_013 : wideNumer (10^18) plan_k13_n04_013 50000 z_k13_n04_013 a_k13_n04_013 = some 7316409735010314700026310946717643320524800000000000000 := by
  decide +kernel

theorem chopped_k13_n04_013 : Chopped (scaleRows 50000 z_k13_n04_013) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_013 i))) ((7316409735010314700026310946717643320524800000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k13_n04_013]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_013

theorem price_k13_n04_013 (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_013)).det = (-45522048000000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k13_n04_013) * (normVol 3 * ((7316409735010314700026310946717643320524800000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (20077278354:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_013 hdet (by decide +kernel)

theorem sheet_k13_n04_013 (hf : FiniteKK 13 3) {D_k13_n04_013 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_013)
    (hasc : D_k13_n04_013 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_013, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_013)).det = (-45522048000000:ℤ) / (50000^4:ℤ)) :
    sheet 13 (shell (scaleRows 50000 z_k13_n04_013) ∩ D_k13_n04_013) ≤ (20077278354:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_013 50000 z_k13_n04_013 (fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_013 i)) = some 7316409735010314700026310946717643320524800000000000000 := by
    rw [←height_k13_n04_013]
    exact evaluate_k13_n04_013
  have htracks : tracks 13 D_k13_n04_013 (scaleRows 50000 z_k13_n04_013) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_013 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k13_n04_013) (D := D_k13_n04_013)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_013 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 7316409735010314700026310946717643320524800000000000000) (A := fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_013 i)) (Z := z_k13_n04_013) (D := D_k13_n04_013) (t := plan_k13_n04_013)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_013 htracks
  exact hp.trans (price_k13_n04_013 hdet)

#print axioms rows_k13_n04_013

#print axioms normalized_k13_n04_013

#print axioms height_k13_n04_013

#print axioms evaluate_k13_n04_013

#print axioms chopped_k13_n04_013

#print axioms price_k13_n04_013

#print axioms sheet_k13_n04_013

def z_k13_n04_014 : intRows 4 := ![![10070,10070,11559,18301],![6742,10070,11559,21629],![7571,10400,10400,21629],![7901,10070,10400,21629]]

def a_k13_n04_014 : digs 4 := ![120197880000000,159734520000000,159734520000000,159734520000000]

def plan_k13_n04_014 : MidPlan 4 4 := (.node 0 1 (.node 0 1 (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k13_n04_014 : ∀ i, ∑ j, z_k13_n04_014 i j = 50000 := by
  decide +kernel

theorem normalized_k13_n04_014 : normalized (scaleRows 50000 z_k13_n04_014) :=
  normalized_of_rows (by decide) rows_k13_n04_014

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_014 : a_k13_n04_014 = fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_014 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_014 : wideNumer (10^18) plan_k13_n04_014 50000 z_k13_n04_014 a_k13_n04_014 = some 6816762423252983955043994595174718252646400000000000000 := by
  decide +kernel

theorem chopped_k13_n04_014 : Chopped (scaleRows 50000 z_k13_n04_014) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_014 i))) ((6816762423252983955043994595174718252646400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k13_n04_014]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_014

theorem price_k13_n04_014 (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_014)).det = (-63643008000000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k13_n04_014) * (normVol 3 * ((6816762423252983955043994595174718252646400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (26152540596:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_014 hdet (by decide +kernel)

theorem sheet_k13_n04_014 (hf : FiniteKK 13 3) {D_k13_n04_014 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_014)
    (hasc : D_k13_n04_014 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_014, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_014)).det = (-63643008000000:ℤ) / (50000^4:ℤ)) :
    sheet 13 (shell (scaleRows 50000 z_k13_n04_014) ∩ D_k13_n04_014) ≤ (26152540596:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_014 50000 z_k13_n04_014 (fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_014 i)) = some 6816762423252983955043994595174718252646400000000000000 := by
    rw [←height_k13_n04_014]
    exact evaluate_k13_n04_014
  have htracks : tracks 13 D_k13_n04_014 (scaleRows 50000 z_k13_n04_014) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_014 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k13_n04_014) (D := D_k13_n04_014)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_014 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 6816762423252983955043994595174718252646400000000000000) (A := fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_014 i)) (Z := z_k13_n04_014) (D := D_k13_n04_014) (t := plan_k13_n04_014)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_014 htracks
  exact hp.trans (price_k13_n04_014 hdet)

#print axioms rows_k13_n04_014

#print axioms normalized_k13_n04_014

#print axioms height_k13_n04_014

#print axioms evaluate_k13_n04_014

#print axioms chopped_k13_n04_014

#print axioms price_k13_n04_014

#print axioms sheet_k13_n04_014

def z_k13_n04_015 : intRows 4 := ![![10070,10070,11559,18301],![10070,10400,10400,19130],![7571,10400,10400,21629],![7901,10070,10400,21629]]

def a_k13_n04_015 : digs 4 := ![120197880000000,130046400000000,159734520000000,159734520000000]

def plan_k13_n04_015 : MidPlan 4 4 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k13_n04_015 : ∀ i, ∑ j, z_k13_n04_015 i j = 50000 := by
  decide +kernel

theorem normalized_k13_n04_015 : normalized (scaleRows 50000 z_k13_n04_015) :=
  normalized_of_rows (by decide) rows_k13_n04_015

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_015 : a_k13_n04_015 = fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_015 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_015 : wideNumer (10^18) plan_k13_n04_015 50000 z_k13_n04_015 a_k13_n04_015 = some 4701399830282121759286804497987158814259200000000000000 := by
  decide +kernel

theorem chopped_k13_n04_015 : Chopped (scaleRows 50000 z_k13_n04_015) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_015 i))) ((4701399830282121759286804497987158814259200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k13_n04_015]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_015

theorem price_k13_n04_015 (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_015)).det = (47789626500000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k13_n04_015) * (normVol 3 * ((4701399830282121759286804497987158814259200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (13543965924:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_015 hdet (by decide +kernel)

theorem sheet_k13_n04_015 (hf : FiniteKK 13 3) {D_k13_n04_015 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_015)
    (hasc : D_k13_n04_015 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_015, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_015)).det = (47789626500000:ℤ) / (50000^4:ℤ)) :
    sheet 13 (shell (scaleRows 50000 z_k13_n04_015) ∩ D_k13_n04_015) ≤ (13543965924:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_015 50000 z_k13_n04_015 (fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_015 i)) = some 4701399830282121759286804497987158814259200000000000000 := by
    rw [←height_k13_n04_015]
    exact evaluate_k13_n04_015
  have htracks : tracks 13 D_k13_n04_015 (scaleRows 50000 z_k13_n04_015) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_015 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k13_n04_015) (D := D_k13_n04_015)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_015 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 4701399830282121759286804497987158814259200000000000000) (A := fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_015 i)) (Z := z_k13_n04_015) (D := D_k13_n04_015) (t := plan_k13_n04_015)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_015 htracks
  exact hp.trans (price_k13_n04_015 hdet)

#print axioms rows_k13_n04_015

#print axioms normalized_k13_n04_015

#print axioms height_k13_n04_015

#print axioms evaluate_k13_n04_015

#print axioms chopped_k13_n04_015

#print axioms price_k13_n04_015

#print axioms sheet_k13_n04_015

def z_k13_n04_016 : intRows 4 := ![![10070,10070,11559,18301],![10070,10400,10400,19130],![10070,10070,10400,19460],![7901,10070,10400,21629]]

def a_k13_n04_016 : digs 4 := ![120197880000000,130046400000000,133966800000000,159734520000000]

def plan_k13_n04_016 : MidPlan 4 4 := (.node 0 3 (.node 1 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k13_n04_016 : ∀ i, ∑ j, z_k13_n04_016 i j = 50000 := by
  decide +kernel

theorem normalized_k13_n04_016 : normalized (scaleRows 50000 z_k13_n04_016) :=
  normalized_of_rows (by decide) rows_k13_n04_016

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_016 : a_k13_n04_016 = fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_016 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_016 : wideNumer (10^18) plan_k13_n04_016 50000 z_k13_n04_016 a_k13_n04_016 = some 3623190352581156185051197042568482089676800000000000000 := by
  decide +kernel

theorem chopped_k13_n04_016 : Chopped (scaleRows 50000 z_k13_n04_016) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_016 i))) ((3623190352581156185051197042568482089676800000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k13_n04_016]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_016

theorem price_k13_n04_016 (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_016)).det = (-41478871500000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k13_n04_016) * (normVol 3 * ((3623190352581156185051197042568482089676800000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (9059476699:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_016 hdet (by decide +kernel)

theorem sheet_k13_n04_016 (hf : FiniteKK 13 3) {D_k13_n04_016 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_016)
    (hasc : D_k13_n04_016 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_016, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_016)).det = (-41478871500000:ℤ) / (50000^4:ℤ)) :
    sheet 13 (shell (scaleRows 50000 z_k13_n04_016) ∩ D_k13_n04_016) ≤ (9059476699:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_016 50000 z_k13_n04_016 (fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_016 i)) = some 3623190352581156185051197042568482089676800000000000000 := by
    rw [←height_k13_n04_016]
    exact evaluate_k13_n04_016
  have htracks : tracks 13 D_k13_n04_016 (scaleRows 50000 z_k13_n04_016) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_016 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k13_n04_016) (D := D_k13_n04_016)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_016 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 3623190352581156185051197042568482089676800000000000000) (A := fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_016 i)) (Z := z_k13_n04_016) (D := D_k13_n04_016) (t := plan_k13_n04_016)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_016 htracks
  exact hp.trans (price_k13_n04_016 hdet)

#print axioms rows_k13_n04_016

#print axioms normalized_k13_n04_016

#print axioms height_k13_n04_016

#print axioms evaluate_k13_n04_016

#print axioms chopped_k13_n04_016

#print axioms price_k13_n04_016

#print axioms sheet_k13_n04_016

def z_k13_n04_017 : intRows 4 := ![![10070,10070,10070,19790],![8231,10070,10070,21629],![7571,10400,10400,21629],![7901,10070,10400,21629]]

def a_k13_n04_017 : digs 4 := ![137887200000000,159734520000000,159734520000000,159734520000000]

def plan_k13_n04_017 : MidPlan 4 4 := (.node 0 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 0 1 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k13_n04_017 : ∀ i, ∑ j, z_k13_n04_017 i j = 50000 := by
  decide +kernel

theorem normalized_k13_n04_017 : normalized (scaleRows 50000 z_k13_n04_017) :=
  normalized_of_rows (by decide) rows_k13_n04_017

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_017 : a_k13_n04_017 = fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_017 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_017 : wideNumer (10^18) plan_k13_n04_017 50000 z_k13_n04_017 a_k13_n04_017 = some 6711144014874603555461486033871498605721600000000000000 := by
  decide +kernel

theorem chopped_k13_n04_017 : Chopped (scaleRows 50000 z_k13_n04_017) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_017 i))) ((6711144014874603555461486033871498605721600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k13_n04_017]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_017

theorem price_k13_n04_017 (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_017)).det = (10013355000000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k13_n04_017) * (normVol 3 * ((6711144014874603555461486033871498605721600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (4050990276:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_017 hdet (by decide +kernel)

theorem sheet_k13_n04_017 (hf : FiniteKK 13 3) {D_k13_n04_017 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_017)
    (hasc : D_k13_n04_017 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_017, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_017)).det = (10013355000000:ℤ) / (50000^4:ℤ)) :
    sheet 13 (shell (scaleRows 50000 z_k13_n04_017) ∩ D_k13_n04_017) ≤ (4050990276:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_017 50000 z_k13_n04_017 (fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_017 i)) = some 6711144014874603555461486033871498605721600000000000000 := by
    rw [←height_k13_n04_017]
    exact evaluate_k13_n04_017
  have htracks : tracks 13 D_k13_n04_017 (scaleRows 50000 z_k13_n04_017) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_017 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k13_n04_017) (D := D_k13_n04_017)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_017 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 6711144014874603555461486033871498605721600000000000000) (A := fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_017 i)) (Z := z_k13_n04_017) (D := D_k13_n04_017) (t := plan_k13_n04_017)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_017 htracks
  exact hp.trans (price_k13_n04_017 hdet)

#print axioms rows_k13_n04_017

#print axioms normalized_k13_n04_017

#print axioms height_k13_n04_017

#print axioms evaluate_k13_n04_017

#print axioms chopped_k13_n04_017

#print axioms price_k13_n04_017

#print axioms sheet_k13_n04_017

def z_k13_n04_018 : intRows 4 := ![![10070,10070,10070,19790],![10070,10400,10400,19130],![7571,10400,10400,21629],![7901,10070,10400,21629]]

def a_k13_n04_018 : digs 4 := ![137887200000000,130046400000000,159734520000000,159734520000000]

def plan_k13_n04_018 : MidPlan 4 4 := (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 1 3 (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf))))

theorem rows_k13_n04_018 : ∀ i, ∑ j, z_k13_n04_018 i j = 50000 := by
  decide +kernel

theorem normalized_k13_n04_018 : normalized (scaleRows 50000 z_k13_n04_018) :=
  normalized_of_rows (by decide) rows_k13_n04_018

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_018 : a_k13_n04_018 = fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_018 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_018 : wideNumer (10^18) plan_k13_n04_018 50000 z_k13_n04_018 a_k13_n04_018 = some 5116128274769856556807355415770837774131200000000000000 := by
  decide +kernel

theorem chopped_k13_n04_018 : Chopped (scaleRows 50000 z_k13_n04_018) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_018 i))) ((5116128274769856556807355415770837774131200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k13_n04_018]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_018

theorem price_k13_n04_018 (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_018)).det = (-13607055000000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k13_n04_018) * (normVol 3 * ((5116128274769856556807355415770837774131200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (4196532530:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_018 hdet (by decide +kernel)

theorem sheet_k13_n04_018 (hf : FiniteKK 13 3) {D_k13_n04_018 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_018)
    (hasc : D_k13_n04_018 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_018, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_018)).det = (-13607055000000:ℤ) / (50000^4:ℤ)) :
    sheet 13 (shell (scaleRows 50000 z_k13_n04_018) ∩ D_k13_n04_018) ≤ (4196532530:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_018 50000 z_k13_n04_018 (fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_018 i)) = some 5116128274769856556807355415770837774131200000000000000 := by
    rw [←height_k13_n04_018]
    exact evaluate_k13_n04_018
  have htracks : tracks 13 D_k13_n04_018 (scaleRows 50000 z_k13_n04_018) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_018 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k13_n04_018) (D := D_k13_n04_018)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_018 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 5116128274769856556807355415770837774131200000000000000) (A := fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_018 i)) (Z := z_k13_n04_018) (D := D_k13_n04_018) (t := plan_k13_n04_018)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_018 htracks
  exact hp.trans (price_k13_n04_018 hdet)

#print axioms rows_k13_n04_018

#print axioms normalized_k13_n04_018

#print axioms height_k13_n04_018

#print axioms evaluate_k13_n04_018

#print axioms chopped_k13_n04_018

#print axioms price_k13_n04_018

#print axioms sheet_k13_n04_018

def z_k13_n04_019 : intRows 4 := ![![10070,10070,10070,19790],![10070,10400,10400,19130],![10070,10070,10400,19460],![7901,10070,10400,21629]]

def a_k13_n04_019 : digs 4 := ![137887200000000,130046400000000,133966800000000,159734520000000]

def plan_k13_n04_019 : MidPlan 4 4 := (.node 1 3 (.node 2 3 (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 2 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf))) (.node 1 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k13_n04_019 : ∀ i, ∑ j, z_k13_n04_019 i j = 50000 := by
  decide +kernel

theorem normalized_k13_n04_019 : normalized (scaleRows 50000 z_k13_n04_019) :=
  normalized_of_rows (by decide) rows_k13_n04_019

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_019 : a_k13_n04_019 = fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_019 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_019 : wideNumer (10^18) plan_k13_n04_019 50000 z_k13_n04_019 a_k13_n04_019 = some 3970141665860044633733624631366892942272000000000000000 := by
  decide +kernel

theorem chopped_k13_n04_019 : Chopped (scaleRows 50000 z_k13_n04_019) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_019 i))) ((3970141665860044633733624631366892942272000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k13_n04_019]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_019

theorem price_k13_n04_019 (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_019)).det = (11810205000000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k13_n04_019) * (normVol 3 * ((3970141665860044633733624631366892942272000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (2826496610:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_019 hdet (by decide +kernel)

theorem sheet_k13_n04_019 (hf : FiniteKK 13 3) {D_k13_n04_019 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_019)
    (hasc : D_k13_n04_019 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_019, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_019)).det = (11810205000000:ℤ) / (50000^4:ℤ)) :
    sheet 13 (shell (scaleRows 50000 z_k13_n04_019) ∩ D_k13_n04_019) ≤ (2826496610:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_019 50000 z_k13_n04_019 (fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_019 i)) = some 3970141665860044633733624631366892942272000000000000000 := by
    rw [←height_k13_n04_019]
    exact evaluate_k13_n04_019
  have htracks : tracks 13 D_k13_n04_019 (scaleRows 50000 z_k13_n04_019) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_019 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 1) (r := 3)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k13_n04_019) (D := D_k13_n04_019)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_019 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 3970141665860044633733624631366892942272000000000000000) (A := fun i => ExtD.bitHeight 13 383 1 3 50000 (z_k13_n04_019 i)) (Z := z_k13_n04_019) (D := D_k13_n04_019) (t := plan_k13_n04_019)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_019 htracks
  exact hp.trans (price_k13_n04_019 hdet)

#print axioms rows_k13_n04_019

#print axioms normalized_k13_n04_019

#print axioms height_k13_n04_019

#print axioms evaluate_k13_n04_019

#print axioms chopped_k13_n04_019

#print axioms price_k13_n04_019

#print axioms sheet_k13_n04_019

def z_k13_n04_020 : intRows 4 := ![![6742,6742,14887,21629],![8832,8832,12797,19539],![6742,8832,12797,21629],![7787,7787,12797,21629]]

def a_k13_n04_020 : digs 4 := ![-113925480000000,-151294680000000,-126465480000000,-126465480000000]

def plan_k13_n04_020 : MidPlan 4 4 := (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k13_n04_020 : ∀ i, ∑ j, z_k13_n04_020 i j = 50000 := by
  decide +kernel

theorem normalized_k13_n04_020 : normalized (scaleRows 50000 z_k13_n04_020) :=
  normalized_of_rows (by decide) rows_k13_n04_020

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_020 : a_k13_n04_020 = fun i => ExtD.bitHeight 13 383 2 2 50000 (z_k13_n04_020 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_020 : wideNumer (10^18) plan_k13_n04_020 50000 z_k13_n04_020 a_k13_n04_020 = some 12859075574758308056180077325379498513408000000000000000 := by
  decide +kernel

theorem chopped_k13_n04_020 : Chopped (scaleRows 50000 z_k13_n04_020) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 2 2 50000 (z_k13_n04_020 i))) ((12859075574758308056180077325379498513408000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k13_n04_020]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_020

theorem price_k13_n04_020 (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_020)).det = (228233225000000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k13_n04_020) * (normVol 3 * ((12859075574758308056180077325379498513408000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (176918661323:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_020 hdet (by decide +kernel)

theorem sheet_k13_n04_020 (hf : FiniteKK 13 3) {D_k13_n04_020 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_020)
    (hasc : D_k13_n04_020 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_020, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 2 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 2))
    (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_020)).det = (228233225000000:ℤ) / (50000^4:ℤ)) :
    sheet 13 (shell (scaleRows 50000 z_k13_n04_020) ∩ D_k13_n04_020) ≤ (176918661323:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_020 50000 z_k13_n04_020 (fun i => ExtD.bitHeight 13 383 2 2 50000 (z_k13_n04_020 i)) = some 12859075574758308056180077325379498513408000000000000000 := by
    rw [←height_k13_n04_020]
    exact evaluate_k13_n04_020
  have htracks : tracks 13 D_k13_n04_020 (scaleRows 50000 z_k13_n04_020) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 2 2 50000 (z_k13_n04_020 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 2) (r := 2)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k13_n04_020) (D := D_k13_n04_020)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_020 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 12859075574758308056180077325379498513408000000000000000) (A := fun i => ExtD.bitHeight 13 383 2 2 50000 (z_k13_n04_020 i)) (Z := z_k13_n04_020) (D := D_k13_n04_020) (t := plan_k13_n04_020)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_020 htracks
  exact hp.trans (price_k13_n04_020 hdet)

#print axioms rows_k13_n04_020

#print axioms normalized_k13_n04_020

#print axioms height_k13_n04_020

#print axioms evaluate_k13_n04_020

#print axioms chopped_k13_n04_020

#print axioms price_k13_n04_020

#print axioms sheet_k13_n04_020

def z_k13_n04_021 : intRows 4 := ![![20140,20140,23118,36602],![20140,20140,20800,38920],![15802,20140,20800,43258],![17971,17971,20800,43258]]

def a_k13_n04_021 : digs 4 := ![258395760000000,285933600000000,337469040000000,337469040000000]

def plan_k13_n04_021 : MidPlan 4 4 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k13_n04_021 : ∀ i, ∑ j, z_k13_n04_021 i j = 100000 := by
  decide +kernel

theorem normalized_k13_n04_021 : normalized (scaleRows 100000 z_k13_n04_021) :=
  normalized_of_rows (by decide) rows_k13_n04_021

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_021 : a_k13_n04_021 = fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_021 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_021 : wideNumer (10^18) plan_k13_n04_021 100000 z_k13_n04_021 a_k13_n04_021 = some 21771176778648217413235991329928150186188800000000000000 := by
  decide +kernel

theorem chopped_k13_n04_021 : Chopped (scaleRows 100000 z_k13_n04_021) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_021 i))) ((21771176778648217413235991329928150186188800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k13_n04_021]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_021

theorem price_k13_n04_021 (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_021)).det = (2181034479600000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k13_n04_021) * (normVol 3 * ((21771176778648217413235991329928150186188800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (44724911552:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_021 hdet (by decide +kernel)

theorem sheet_k13_n04_021 (hf : FiniteKK 13 3) {D_k13_n04_021 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_021)
    (hasc : D_k13_n04_021 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_021, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 2 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_021)).det = (2181034479600000:ℤ) / (100000^4:ℤ)) :
    sheet 13 (shell (scaleRows 100000 z_k13_n04_021) ∩ D_k13_n04_021) ≤ (44724911552:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_021 100000 z_k13_n04_021 (fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_021 i)) = some 21771176778648217413235991329928150186188800000000000000 := by
    rw [←height_k13_n04_021]
    exact evaluate_k13_n04_021
  have htracks : tracks 13 D_k13_n04_021 (scaleRows 100000 z_k13_n04_021) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_021 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k13_n04_021) (D := D_k13_n04_021)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_021 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 21771176778648217413235991329928150186188800000000000000) (A := fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_021 i)) (Z := z_k13_n04_021) (D := D_k13_n04_021) (t := plan_k13_n04_021)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_021 htracks
  exact hp.trans (price_k13_n04_021 hdet)

#print axioms rows_k13_n04_021

#print axioms normalized_k13_n04_021

#print axioms height_k13_n04_021

#print axioms evaluate_k13_n04_021

#print axioms chopped_k13_n04_021

#print axioms price_k13_n04_021

#print axioms sheet_k13_n04_021

def z_k13_n04_022 : intRows 4 := ![![20140,20140,23118,36602],![13484,20140,23118,43258],![15802,20140,20800,43258],![17971,17971,20800,43258]]

def a_k13_n04_022 : digs 4 := ![258395760000000,337469040000000,337469040000000,337469040000000]

def plan_k13_n04_022 : MidPlan 4 4 := (.node 0 1 (.node 1 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 3 (.node 0 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k13_n04_022 : ∀ i, ∑ j, z_k13_n04_022 i j = 100000 := by
  decide +kernel

theorem normalized_k13_n04_022 : normalized (scaleRows 100000 z_k13_n04_022) :=
  normalized_of_rows (by decide) rows_k13_n04_022

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_022 : a_k13_n04_022 = fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_022 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_022 : wideNumer (10^18) plan_k13_n04_022 100000 z_k13_n04_022 a_k13_n04_022 = some 30400131065476505381043760480927919977267200000000000000 := by
  decide +kernel

theorem chopped_k13_n04_022 : Chopped (scaleRows 100000 z_k13_n04_022) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_022 i))) ((30400131065476505381043760480927919977267200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k13_n04_022]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_022

theorem price_k13_n04_022 (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_022)).det = (-3346465075200000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k13_n04_022) * (normVol 3 * ((30400131065476505381043760480927919977267200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (95822347846:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_022 hdet (by decide +kernel)

theorem sheet_k13_n04_022 (hf : FiniteKK 13 3) {D_k13_n04_022 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_022)
    (hasc : D_k13_n04_022 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_022, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 2 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_022)).det = (-3346465075200000:ℤ) / (100000^4:ℤ)) :
    sheet 13 (shell (scaleRows 100000 z_k13_n04_022) ∩ D_k13_n04_022) ≤ (95822347846:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_022 100000 z_k13_n04_022 (fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_022 i)) = some 30400131065476505381043760480927919977267200000000000000 := by
    rw [←height_k13_n04_022]
    exact evaluate_k13_n04_022
  have htracks : tracks 13 D_k13_n04_022 (scaleRows 100000 z_k13_n04_022) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_022 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k13_n04_022) (D := D_k13_n04_022)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_022 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 30400131065476505381043760480927919977267200000000000000) (A := fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_022 i)) (Z := z_k13_n04_022) (D := D_k13_n04_022) (t := plan_k13_n04_022)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_022 htracks
  exact hp.trans (price_k13_n04_022 hdet)

#print axioms rows_k13_n04_022

#print axioms normalized_k13_n04_022

#print axioms height_k13_n04_022

#print axioms evaluate_k13_n04_022

#print axioms chopped_k13_n04_022

#print axioms price_k13_n04_022

#print axioms sheet_k13_n04_022

def z_k13_n04_023 : intRows 4 := ![![20140,20140,23118,36602],![13484,20140,23118,43258],![17971,17971,20800,43258],![15574,15574,25594,43258]]

def a_k13_n04_023 : digs 4 := ![258395760000000,337469040000000,337469040000000,337469040000000]

def plan_k13_n04_023 : MidPlan 4 4 := (.node 0 3 (.node 0 1 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 2 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k13_n04_023 : ∀ i, ∑ j, z_k13_n04_023 i j = 100000 := by
  decide +kernel

theorem normalized_k13_n04_023 : normalized (scaleRows 100000 z_k13_n04_023) :=
  normalized_of_rows (by decide) rows_k13_n04_023

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_023 : a_k13_n04_023 = fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_023 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_023 : wideNumer (10^18) plan_k13_n04_023 100000 z_k13_n04_023 a_k13_n04_023 = some 37393247063473985574013283107194697157836800000000000000 := by
  decide +kernel

theorem chopped_k13_n04_023 : Chopped (scaleRows 100000 z_k13_n04_023) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_023 i))) ((37393247063473985574013283107194697157836800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k13_n04_023]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_023

theorem price_k13_n04_023 (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_023)).det = (-10619269939200000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k13_n04_023) * (normVol 3 * ((37393247063473985574013283107194697157836800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (374018336610:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_023 hdet (by decide +kernel)

theorem sheet_k13_n04_023 (hf : FiniteKK 13 3) {D_k13_n04_023 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_023)
    (hasc : D_k13_n04_023 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_023, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 2 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_023)).det = (-10619269939200000:ℤ) / (100000^4:ℤ)) :
    sheet 13 (shell (scaleRows 100000 z_k13_n04_023) ∩ D_k13_n04_023) ≤ (374018336610:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_023 100000 z_k13_n04_023 (fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_023 i)) = some 37393247063473985574013283107194697157836800000000000000 := by
    rw [←height_k13_n04_023]
    exact evaluate_k13_n04_023
  have htracks : tracks 13 D_k13_n04_023 (scaleRows 100000 z_k13_n04_023) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_023 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k13_n04_023) (D := D_k13_n04_023)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_023 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 37393247063473985574013283107194697157836800000000000000) (A := fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_023 i)) (Z := z_k13_n04_023) (D := D_k13_n04_023) (t := plan_k13_n04_023)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_023 htracks
  exact hp.trans (price_k13_n04_023 hdet)

#print axioms rows_k13_n04_023

#print axioms normalized_k13_n04_023

#print axioms height_k13_n04_023

#print axioms evaluate_k13_n04_023

#print axioms chopped_k13_n04_023

#print axioms price_k13_n04_023

#print axioms sheet_k13_n04_023

def z_k13_n04_024 : intRows 4 := ![![10070,10070,11559,18301],![6742,10070,11559,21629],![6742,8832,12797,21629],![7787,7787,12797,21629]]

def a_k13_n04_024 : digs 4 := ![129197880000000,168734520000000,168734520000000,168734520000000]

def plan_k13_n04_024 : MidPlan 4 4 := (.node 0 2 (.node 1 3 (.node 0 2 (.node 0 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 3 (.node 0 1 (.node 1 3 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k13_n04_024 : ∀ i, ∑ j, z_k13_n04_024 i j = 50000 := by
  decide +kernel

theorem normalized_k13_n04_024 : normalized (scaleRows 50000 z_k13_n04_024) :=
  normalized_of_rows (by decide) rows_k13_n04_024

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_024 : a_k13_n04_024 = fun i => ExtD.bitHeight 13 383 2 3 50000 (z_k13_n04_024 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_024 : wideNumer (10^18) plan_k13_n04_024 50000 z_k13_n04_024 a_k13_n04_024 = some 11679983206276643251869245201834645178777600000000000000 := by
  decide +kernel

theorem chopped_k13_n04_024 : Chopped (scaleRows 50000 z_k13_n04_024) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 2 3 50000 (z_k13_n04_024 i))) ((11679983206276643251869245201834645178777600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k13_n04_024]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_024

theorem price_k13_n04_024 (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_024)).det = (215273344000000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k13_n04_024) * (normVol 3 * ((11679983206276643251869245201834645178777600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (151571484537:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_024 hdet (by decide +kernel)

theorem sheet_k13_n04_024 (hf : FiniteKK 13 3) {D_k13_n04_024 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_024)
    (hasc : D_k13_n04_024 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_024, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 2 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_024)).det = (215273344000000:ℤ) / (50000^4:ℤ)) :
    sheet 13 (shell (scaleRows 50000 z_k13_n04_024) ∩ D_k13_n04_024) ≤ (151571484537:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_024 50000 z_k13_n04_024 (fun i => ExtD.bitHeight 13 383 2 3 50000 (z_k13_n04_024 i)) = some 11679983206276643251869245201834645178777600000000000000 := by
    rw [←height_k13_n04_024]
    exact evaluate_k13_n04_024
  have htracks : tracks 13 D_k13_n04_024 (scaleRows 50000 z_k13_n04_024) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 2 3 50000 (z_k13_n04_024 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k13_n04_024) (D := D_k13_n04_024)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_024 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 11679983206276643251869245201834645178777600000000000000) (A := fun i => ExtD.bitHeight 13 383 2 3 50000 (z_k13_n04_024 i)) (Z := z_k13_n04_024) (D := D_k13_n04_024) (t := plan_k13_n04_024)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_024 htracks
  exact hp.trans (price_k13_n04_024 hdet)

#print axioms rows_k13_n04_024

#print axioms normalized_k13_n04_024

#print axioms height_k13_n04_024

#print axioms evaluate_k13_n04_024

#print axioms chopped_k13_n04_024

#print axioms price_k13_n04_024

#print axioms sheet_k13_n04_024

def z_k13_n04_025 : intRows 4 := ![![10070,10070,11559,18301],![8832,8832,12797,19539],![6742,8832,12797,21629],![7787,7787,12797,21629]]

def a_k13_n04_025 : digs 4 := ![129197880000000,143905320000000,168734520000000,168734520000000]

def plan_k13_n04_025 : MidPlan 4 4 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 0 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 2 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k13_n04_025 : ∀ i, ∑ j, z_k13_n04_025 i j = 50000 := by
  decide +kernel

theorem normalized_k13_n04_025 : normalized (scaleRows 50000 z_k13_n04_025) :=
  normalized_of_rows (by decide) rows_k13_n04_025

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_025 : a_k13_n04_025 = fun i => ExtD.bitHeight 13 383 2 3 50000 (z_k13_n04_025 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_025 : wideNumer (10^18) plan_k13_n04_025 50000 z_k13_n04_025 a_k13_n04_025 = some 9791248838524515062858408931946914234163200000000000000 := by
  decide +kernel

theorem chopped_k13_n04_025 : Chopped (scaleRows 50000 z_k13_n04_025) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 2 3 50000 (z_k13_n04_025 i))) ((9791248838524515062858408931946914234163200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k13_n04_025]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_025

theorem price_k13_n04_025 (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_025)).det = (-135192695000000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k13_n04_025) * (normVol 3 * ((9791248838524515062858408931946914234163200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (79795121884:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_025 hdet (by decide +kernel)

theorem sheet_k13_n04_025 (hf : FiniteKK 13 3) {D_k13_n04_025 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_025)
    (hasc : D_k13_n04_025 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_025, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 2 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 50000 z_k13_n04_025)).det = (-135192695000000:ℤ) / (50000^4:ℤ)) :
    sheet 13 (shell (scaleRows 50000 z_k13_n04_025) ∩ D_k13_n04_025) ≤ (79795121884:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_025 50000 z_k13_n04_025 (fun i => ExtD.bitHeight 13 383 2 3 50000 (z_k13_n04_025 i)) = some 9791248838524515062858408931946914234163200000000000000 := by
    rw [←height_k13_n04_025]
    exact evaluate_k13_n04_025
  have htracks : tracks 13 D_k13_n04_025 (scaleRows 50000 z_k13_n04_025) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 383 2 3 50000 (z_k13_n04_025 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k13_n04_025) (D := D_k13_n04_025)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_025 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 9791248838524515062858408931946914234163200000000000000) (A := fun i => ExtD.bitHeight 13 383 2 3 50000 (z_k13_n04_025 i)) (Z := z_k13_n04_025) (D := D_k13_n04_025) (t := plan_k13_n04_025)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_025 htracks
  exact hp.trans (price_k13_n04_025 hdet)

#print axioms rows_k13_n04_025

#print axioms normalized_k13_n04_025

#print axioms height_k13_n04_025

#print axioms evaluate_k13_n04_025

#print axioms chopped_k13_n04_025

#print axioms price_k13_n04_025

#print axioms sheet_k13_n04_025

def z_k13_n04_026 : intRows 4 := ![![20140,20140,20140,39580],![16462,20140,20140,43258],![18301,18301,20140,43258],![17971,17971,20800,43258]]

def a_k13_n04_026 : digs 4 := ![293774400000000,337469040000000,337469040000000,337469040000000]

def plan_k13_n04_026 : MidPlan 4 4 := (.node 0 1 (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k13_n04_026 : ∀ i, ∑ j, z_k13_n04_026 i j = 100000 := by
  decide +kernel

theorem normalized_k13_n04_026 : normalized (scaleRows 100000 z_k13_n04_026) :=
  normalized_of_rows (by decide) rows_k13_n04_026

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_026 : a_k13_n04_026 = fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_026 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_026 : wideNumer (10^18) plan_k13_n04_026 100000 z_k13_n04_026 a_k13_n04_026 = some 29775375105182727666690812016476896233984000000000000000 := by
  decide +kernel

theorem chopped_k13_n04_026 : Chopped (scaleRows 100000 z_k13_n04_026) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_026 i))) ((29775375105182727666690812016476896233984000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k13_n04_026]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_026

theorem price_k13_n04_026 (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_026)).det = (-446413572000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k13_n04_026) * (normVol 3 * ((29775375105182727666690812016476896233984000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (12519866151:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_026 hdet (by decide +kernel)

theorem sheet_k13_n04_026 (hf : FiniteKK 13 3) {D_k13_n04_026 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_026)
    (hasc : D_k13_n04_026 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_026, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 2 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_026)).det = (-446413572000000:ℤ) / (100000^4:ℤ)) :
    sheet 13 (shell (scaleRows 100000 z_k13_n04_026) ∩ D_k13_n04_026) ≤ (12519866151:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_026 100000 z_k13_n04_026 (fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_026 i)) = some 29775375105182727666690812016476896233984000000000000000 := by
    rw [←height_k13_n04_026]
    exact evaluate_k13_n04_026
  have htracks : tracks 13 D_k13_n04_026 (scaleRows 100000 z_k13_n04_026) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_026 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k13_n04_026) (D := D_k13_n04_026)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_026 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 29775375105182727666690812016476896233984000000000000000) (A := fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_026 i)) (Z := z_k13_n04_026) (D := D_k13_n04_026) (t := plan_k13_n04_026)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_026 htracks
  exact hp.trans (price_k13_n04_026 hdet)

#print axioms rows_k13_n04_026

#print axioms normalized_k13_n04_026

#print axioms height_k13_n04_026

#print axioms evaluate_k13_n04_026

#print axioms chopped_k13_n04_026

#print axioms price_k13_n04_026

#print axioms sheet_k13_n04_026

def z_k13_n04_027 : intRows 4 := ![![20140,20140,20140,39580],![16462,20140,20140,43258],![15802,20140,20800,43258],![17971,17971,20800,43258]]

def a_k13_n04_027 : digs 4 := ![293774400000000,337469040000000,337469040000000,337469040000000]

def plan_k13_n04_027 : MidPlan 4 4 := (.node 0 2 (.node 2 3 (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 0 1 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k13_n04_027 : ∀ i, ∑ j, z_k13_n04_027 i j = 100000 := by
  decide +kernel

theorem normalized_k13_n04_027 : normalized (scaleRows 100000 z_k13_n04_027) :=
  normalized_of_rows (by decide) rows_k13_n04_027

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_027 : a_k13_n04_027 = fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_027 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_027 : wideNumer (10^18) plan_k13_n04_027 100000 z_k13_n04_027 a_k13_n04_027 = some 29908009631329130503918871966790444990873600000000000000 := by
  decide +kernel

theorem chopped_k13_n04_027 : Chopped (scaleRows 100000 z_k13_n04_027) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_027 i))) ((29908009631329130503918871966790444990873600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k13_n04_027]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_027

theorem price_k13_n04_027 (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_027)).det = (526520412000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k13_n04_027) * (normVol 3 * ((29908009631329130503918871966790444990873600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (14832275347:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_027 hdet (by decide +kernel)

theorem sheet_k13_n04_027 (hf : FiniteKK 13 3) {D_k13_n04_027 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_027)
    (hasc : D_k13_n04_027 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_027, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 2 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_027)).det = (526520412000000:ℤ) / (100000^4:ℤ)) :
    sheet 13 (shell (scaleRows 100000 z_k13_n04_027) ∩ D_k13_n04_027) ≤ (14832275347:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_027 100000 z_k13_n04_027 (fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_027 i)) = some 29908009631329130503918871966790444990873600000000000000 := by
    rw [←height_k13_n04_027]
    exact evaluate_k13_n04_027
  have htracks : tracks 13 D_k13_n04_027 (scaleRows 100000 z_k13_n04_027) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_027 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k13_n04_027) (D := D_k13_n04_027)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_027 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 29908009631329130503918871966790444990873600000000000000) (A := fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_027 i)) (Z := z_k13_n04_027) (D := D_k13_n04_027) (t := plan_k13_n04_027)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_027 htracks
  exact hp.trans (price_k13_n04_027 hdet)

#print axioms rows_k13_n04_027

#print axioms normalized_k13_n04_027

#print axioms height_k13_n04_027

#print axioms evaluate_k13_n04_027

#print axioms chopped_k13_n04_027

#print axioms price_k13_n04_027

#print axioms sheet_k13_n04_027

def z_k13_n04_028 : intRows 4 := ![![20140,20140,20140,39580],![20140,20140,20800,38920],![15802,20140,20800,43258],![17971,17971,20800,43258]]

def a_k13_n04_028 : digs 4 := ![293774400000000,285933600000000,337469040000000,337469040000000]

def plan_k13_n04_028 : MidPlan 4 4 := (.node 1 2 (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 1 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf))))

theorem rows_k13_n04_028 : ∀ i, ∑ j, z_k13_n04_028 i j = 100000 := by
  decide +kernel

theorem normalized_k13_n04_028 : normalized (scaleRows 100000 z_k13_n04_028) :=
  normalized_of_rows (by decide) rows_k13_n04_028

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_028 : a_k13_n04_028 = fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_028 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_028 : wideNumer (10^18) plan_k13_n04_028 100000 z_k13_n04_028 a_k13_n04_028 = some 23658527459974645864686659891870847985459200000000000000 := by
  decide +kernel

theorem chopped_k13_n04_028 : Chopped (scaleRows 100000 z_k13_n04_028) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_028 i))) ((23658527459974645864686659891870847985459200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k13_n04_028]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_028

theorem price_k13_n04_028 (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_028)).det = (-621002052000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k13_n04_028) * (normVol 3 * ((23658527459974645864686659891870847985459200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (13838397462:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_028 hdet (by decide +kernel)

theorem sheet_k13_n04_028 (hf : FiniteKK 13 3) {D_k13_n04_028 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_028)
    (hasc : D_k13_n04_028 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_028, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 2 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_028)).det = (-621002052000000:ℤ) / (100000^4:ℤ)) :
    sheet 13 (shell (scaleRows 100000 z_k13_n04_028) ∩ D_k13_n04_028) ≤ (13838397462:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_028 100000 z_k13_n04_028 (fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_028 i)) = some 23658527459974645864686659891870847985459200000000000000 := by
    rw [←height_k13_n04_028]
    exact evaluate_k13_n04_028
  have htracks : tracks 13 D_k13_n04_028 (scaleRows 100000 z_k13_n04_028) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_028 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k13_n04_028) (D := D_k13_n04_028)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_028 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 23658527459974645864686659891870847985459200000000000000) (A := fun i => ExtD.bitHeight 13 383 2 3 100000 (z_k13_n04_028 i)) (Z := z_k13_n04_028) (D := D_k13_n04_028) (t := plan_k13_n04_028)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_028 htracks
  exact hp.trans (price_k13_n04_028 hdet)

#print axioms rows_k13_n04_028

#print axioms normalized_k13_n04_028

#print axioms height_k13_n04_028

#print axioms evaluate_k13_n04_028

#print axioms chopped_k13_n04_028

#print axioms price_k13_n04_028

#print axioms sheet_k13_n04_028

def z_k13_n04_029 : intRows 4 := ![![18914,18914,18914,43258],![20140,20140,20140,39580],![16462,20140,20140,43258],![18301,18301,20140,43258]]

def a_k13_n04_029 : digs 4 := ![355469040000000,311774400000000,355469040000000,355469040000000]

def plan_k13_n04_029 : MidPlan 4 4 := (.node 1 2 (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k13_n04_029 : ∀ i, ∑ j, z_k13_n04_029 i j = 100000 := by
  decide +kernel

theorem normalized_k13_n04_029 : normalized (scaleRows 100000 z_k13_n04_029) :=
  normalized_of_rows (by decide) rows_k13_n04_029

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_029 : a_k13_n04_029 = fun i => ExtD.bitHeight 13 383 3 3 100000 (z_k13_n04_029 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_029 : wideNumer (10^18) plan_k13_n04_029 100000 z_k13_n04_029 a_k13_n04_029 = some 33092398564100829273366127815442409188915200000000000000 := by
  decide +kernel

theorem chopped_k13_n04_029 : Chopped (scaleRows 100000 z_k13_n04_029) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 3 3 100000 (z_k13_n04_029 i))) ((33092398564100829273366127815442409188915200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k13_n04_029]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_029

theorem price_k13_n04_029 (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_029)).det = (-829247029200000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k13_n04_029) * (normVol 3 * ((33092398564100829273366127815442409188915200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (25847421527:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_029 hdet (by decide +kernel)

theorem sheet_k13_n04_029 (hf : FiniteKK 13 3) {D_k13_n04_029 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_029)
    (hasc : D_k13_n04_029 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_029, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 3 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k13_n04_029)).det = (-829247029200000:ℤ) / (100000^4:ℤ)) :
    sheet 13 (shell (scaleRows 100000 z_k13_n04_029) ∩ D_k13_n04_029) ≤ (25847421527:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_029 100000 z_k13_n04_029 (fun i => ExtD.bitHeight 13 383 3 3 100000 (z_k13_n04_029 i)) = some 33092398564100829273366127815442409188915200000000000000 := by
    rw [←height_k13_n04_029]
    exact evaluate_k13_n04_029
  have htracks : tracks 13 D_k13_n04_029 (scaleRows 100000 z_k13_n04_029) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 383 3 3 100000 (z_k13_n04_029 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k13_n04_029) (D := D_k13_n04_029)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k13_n04_029 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 33092398564100829273366127815442409188915200000000000000) (A := fun i => ExtD.bitHeight 13 383 3 3 100000 (z_k13_n04_029 i)) (Z := z_k13_n04_029) (D := D_k13_n04_029) (t := plan_k13_n04_029)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_029 htracks
  exact hp.trans (price_k13_n04_029 hdet)

#print axioms rows_k13_n04_029

#print axioms normalized_k13_n04_029

#print axioms height_k13_n04_029

#print axioms evaluate_k13_n04_029

#print axioms chopped_k13_n04_029

#print axioms price_k13_n04_029

#print axioms sheet_k13_n04_029

def z_k13_n04_030 : intRows 4 := ![![40452,86516,86516,86516],![44661,85113,85113,85113],![40452,80904,89322,89322],![40452,85113,85113,89322]]

def a_k13_n04_030 : digs 4 := ![39918240000000,-35338680000000,39918240000000,39918240000000]

def plan_k13_n04_030 : MidPlan 4 4 := (.node 1 2 (.node 0 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k13_n04_030 : ∀ i, ∑ j, z_k13_n04_030 i j = 300000 := by
  decide +kernel

theorem normalized_k13_n04_030 : normalized (scaleRows 300000 z_k13_n04_030) :=
  normalized_of_rows (by decide) rows_k13_n04_030

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n04_030 : a_k13_n04_030 = fun i => ExtD.bitHeight 13 831 1 1 300000 (z_k13_n04_030 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n04_030 : wideNumer (10^18) plan_k13_n04_030 300000 z_k13_n04_030 a_k13_n04_030 = some 229694292504982921637275429498324752844800000000000000 := by
  decide +kernel

theorem chopped_k13_n04_030 : Chopped (scaleRows 300000 z_k13_n04_030) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 13 831 1 1 300000 (z_k13_n04_030 i))) ((229694292504982921637275429498324752844800000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000) := by
  rw [←height_k13_n04_030]
  exact run_wide (by decide) (by decide) evaluate_k13_n04_030

theorem price_k13_n04_030 (hdet : (fullMatrix (scaleRows 300000 z_k13_n04_030)).det = (-14913060265800000:ℤ) / (300000^4:ℤ)) :
    jac (scaleRows 300000 z_k13_n04_030) * (normVol 3 * ((229694292504982921637275429498324752844800000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000)) ≤
      (4425828:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n04_030 hdet (by decide +kernel)

theorem sheet_k13_n04_030 (hf : FiniteKK 13 3) {D_k13_n04_030 : Set (cube 3)} (hmeas : MeasurableSet D_k13_n04_030)
    (hasc : D_k13_n04_030 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k13_n04_030, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_1 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 1))
    (hdet : (fullMatrix (scaleRows 300000 z_k13_n04_030)).det = (-14913060265800000:ℤ) / (300000^4:ℤ)) :
    sheet 13 (shell (scaleRows 300000 z_k13_n04_030) ∩ D_k13_n04_030) ≤ (4425828:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n04_030 300000 z_k13_n04_030 (fun i => ExtD.bitHeight 13 831 1 1 300000 (z_k13_n04_030 i)) = some 229694292504982921637275429498324752844800000000000000 := by
    rw [←height_k13_n04_030]
    exact evaluate_k13_n04_030
  have htracks : tracks 13 D_k13_n04_030 (scaleRows 300000 z_k13_n04_030) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 13 831 1 1 300000 (z_k13_n04_030 i))) := by
    exact ExtD.family4_tracks (k := 13) (T := 831) (q := 1) (r := 1)
      (P := ExtD.parents4_1) (d := 300000) (Z := z_k13_n04_030) (D := D_k13_n04_030)
      (by decide) (by decide) (by decide) ExtD.parents4_1_link
      (by decide) normalized_k13_n04_030 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 229694292504982921637275429498324752844800000000000000) (A := fun i => ExtD.bitHeight 13 831 1 1 300000 (z_k13_n04_030 i)) (Z := z_k13_n04_030) (D := D_k13_n04_030) (t := plan_k13_n04_030)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n04_030 htracks
  exact hp.trans (price_k13_n04_030 hdet)

#print axioms rows_k13_n04_030

#print axioms normalized_k13_n04_030

#print axioms height_k13_n04_030

#print axioms evaluate_k13_n04_030

#print axioms chopped_k13_n04_030

#print axioms price_k13_n04_030

#print axioms sheet_k13_n04_030

set_option maxRecDepth 16384 in
theorem units_k13_n04 : (34397203687+28208622039+29271458804+29499635077+23719634959+23904651061+35195458840+10473150670+12207758943+12779211421+24123029962+6939441707+13276603817+20077278354+26152540596+13543965924+9059476699+4050990276+4196532530+2826496610+176918661323+44724911552+95822347846+374018336610+151571484537+79795121884+12519866151+14832275347+13838397462+25847421527+4425828) = rate 13 2 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k13_n04
    (hdet_k13_n04_000 : (fullMatrix (scaleRows 100000 z_k13_n04_000)).det = (113944557800000:ℤ) / (100000^4:ℤ))
    (hdet_k13_n04_001 : (fullMatrix (scaleRows 100000 z_k13_n04_001)).det = (-90715812000000:ℤ) / (100000^4:ℤ))
    (hdet_k13_n04_002 : (fullMatrix (scaleRows 100000 z_k13_n04_002)).det = (90715812000000:ℤ) / (100000^4:ℤ))
    (hdet_k13_n04_003 : (fullMatrix (scaleRows 100000 z_k13_n04_003)).det = (-90715812000000:ℤ) / (100000^4:ℤ))
    (hdet_k13_n04_004 : (fullMatrix (scaleRows 50000 z_k13_n04_004)).det = (-4513905000000:ℤ) / (50000^4:ℤ))
    (hdet_k13_n04_005 : (fullMatrix (scaleRows 50000 z_k13_n04_005)).det = (4513905000000:ℤ) / (50000^4:ℤ))
    (hdet_k13_n04_006 : (fullMatrix (scaleRows 50000 z_k13_n04_006)).det = (6310755000000:ℤ) / (50000^4:ℤ))
    (hdet_k13_n04_007 : (fullMatrix (scaleRows 5000 z_k13_n04_007)).det = (-179685000:ℤ) / (5000^4:ℤ))
    (hdet_k13_n04_008 : (fullMatrix (scaleRows 100000 z_k13_n04_008)).det = (-914855219200000:ℤ) / (100000^4:ℤ))
    (hdet_k13_n04_009 : (fullMatrix (scaleRows 100000 z_k13_n04_009)).det = (686966103600000:ℤ) / (100000^4:ℤ))
    (hdet_k13_n04_010 : (fullMatrix (scaleRows 100000 z_k13_n04_010)).det = (-914855219200000:ℤ) / (100000^4:ℤ))
    (hdet_k13_n04_011 : (fullMatrix (scaleRows 50000 z_k13_n04_011)).det = (-34182571500000:ℤ) / (50000^4:ℤ))
    (hdet_k13_n04_012 : (fullMatrix (scaleRows 50000 z_k13_n04_012)).det = (45522048000000:ℤ) / (50000^4:ℤ))
    (hdet_k13_n04_013 : (fullMatrix (scaleRows 50000 z_k13_n04_013)).det = (-45522048000000:ℤ) / (50000^4:ℤ))
    (hdet_k13_n04_014 : (fullMatrix (scaleRows 50000 z_k13_n04_014)).det = (-63643008000000:ℤ) / (50000^4:ℤ))
    (hdet_k13_n04_015 : (fullMatrix (scaleRows 50000 z_k13_n04_015)).det = (47789626500000:ℤ) / (50000^4:ℤ))
    (hdet_k13_n04_016 : (fullMatrix (scaleRows 50000 z_k13_n04_016)).det = (-41478871500000:ℤ) / (50000^4:ℤ))
    (hdet_k13_n04_017 : (fullMatrix (scaleRows 50000 z_k13_n04_017)).det = (10013355000000:ℤ) / (50000^4:ℤ))
    (hdet_k13_n04_018 : (fullMatrix (scaleRows 50000 z_k13_n04_018)).det = (-13607055000000:ℤ) / (50000^4:ℤ))
    (hdet_k13_n04_019 : (fullMatrix (scaleRows 50000 z_k13_n04_019)).det = (11810205000000:ℤ) / (50000^4:ℤ))
    (hdet_k13_n04_020 : (fullMatrix (scaleRows 50000 z_k13_n04_020)).det = (228233225000000:ℤ) / (50000^4:ℤ))
    (hdet_k13_n04_021 : (fullMatrix (scaleRows 100000 z_k13_n04_021)).det = (2181034479600000:ℤ) / (100000^4:ℤ))
    (hdet_k13_n04_022 : (fullMatrix (scaleRows 100000 z_k13_n04_022)).det = (-3346465075200000:ℤ) / (100000^4:ℤ))
    (hdet_k13_n04_023 : (fullMatrix (scaleRows 100000 z_k13_n04_023)).det = (-10619269939200000:ℤ) / (100000^4:ℤ))
    (hdet_k13_n04_024 : (fullMatrix (scaleRows 50000 z_k13_n04_024)).det = (215273344000000:ℤ) / (50000^4:ℤ))
    (hdet_k13_n04_025 : (fullMatrix (scaleRows 50000 z_k13_n04_025)).det = (-135192695000000:ℤ) / (50000^4:ℤ))
    (hdet_k13_n04_026 : (fullMatrix (scaleRows 100000 z_k13_n04_026)).det = (-446413572000000:ℤ) / (100000^4:ℤ))
    (hdet_k13_n04_027 : (fullMatrix (scaleRows 100000 z_k13_n04_027)).det = (526520412000000:ℤ) / (100000^4:ℤ))
    (hdet_k13_n04_028 : (fullMatrix (scaleRows 100000 z_k13_n04_028)).det = (-621002052000000:ℤ) / (100000^4:ℤ))
    (hdet_k13_n04_029 : (fullMatrix (scaleRows 100000 z_k13_n04_029)).det = (-829247029200000:ℤ) / (100000^4:ℤ))
    (hdet_k13_n04_030 : (fullMatrix (scaleRows 300000 z_k13_n04_030)).det = (-14913060265800000:ℤ) / (300000^4:ℤ)) :
    (jac (scaleRows 100000 z_k13_n04_000) * (normVol 3 * ((320497389133696653573217093346035105008076800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k13_n04_001) * (normVol 3 * ((330136714345854886459064996240486621904076800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k13_n04_002) * (normVol 3 * ((342575515408404158854399707301992462850252800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k13_n04_003) * (normVol 3 * ((345245953008037621091132800102924453450752000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 50000 z_k13_n04_004) * (normVol 3 * ((87170704834662257137322712287360131032883200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k13_n04_005) * (normVol 3 * ((87850647170490706578752102760535615092787200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k13_n04_006) * (normVol 3 * ((92516731768099248826462040765940316272691200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 5000 z_k13_n04_007) * (normVol 3 * ((966897636546415937448264380511900158361600000000000000:ℝ) / treeDenom 4 4 (10^18) 30000000000000))+jac (scaleRows 100000 z_k13_n04_008) * (normVol 3 * ((14167020427608935956630279867010812538265600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k13_n04_009) * (normVol 3 * ((19749845011621768196744630174621552387481600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k13_n04_010) * (normVol 3 * ((27994610628627809457425622162416292357734400000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 50000 z_k13_n04_011) * (normVol 3 * ((3367710664600629914277798860706482507059200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k13_n04_012) * (normVol 3 * ((4838159421071743167119347050314318266368000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k13_n04_013) * (normVol 3 * ((7316409735010314700026310946717643320524800000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k13_n04_014) * (normVol 3 * ((6816762423252983955043994595174718252646400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k13_n04_015) * (normVol 3 * ((4701399830282121759286804497987158814259200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k13_n04_016) * (normVol 3 * ((3623190352581156185051197042568482089676800000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k13_n04_017) * (normVol 3 * ((6711144014874603555461486033871498605721600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k13_n04_018) * (normVol 3 * ((5116128274769856556807355415770837774131200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k13_n04_019) * (normVol 3 * ((3970141665860044633733624631366892942272000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k13_n04_020) * (normVol 3 * ((12859075574758308056180077325379498513408000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 100000 z_k13_n04_021) * (normVol 3 * ((21771176778648217413235991329928150186188800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k13_n04_022) * (normVol 3 * ((30400131065476505381043760480927919977267200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k13_n04_023) * (normVol 3 * ((37393247063473985574013283107194697157836800000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 50000 z_k13_n04_024) * (normVol 3 * ((11679983206276643251869245201834645178777600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k13_n04_025) * (normVol 3 * ((9791248838524515062858408931946914234163200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 100000 z_k13_n04_026) * (normVol 3 * ((29775375105182727666690812016476896233984000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k13_n04_027) * (normVol 3 * ((29908009631329130503918871966790444990873600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k13_n04_028) * (normVol 3 * ((23658527459974645864686659891870847985459200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k13_n04_029) * (normVol 3 * ((33092398564100829273366127815442409188915200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 300000 z_k13_n04_030) * (normVol 3 * ((229694292504982921637275429498324752844800000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000))) ≤ (rate 13 2:ℝ) / 10^14 := by
  calc
    _ ≤ ((34397203687:ℝ) / 10^14+(28208622039:ℝ) / 10^14+(29271458804:ℝ) / 10^14+(29499635077:ℝ) / 10^14+(23719634959:ℝ) / 10^14+(23904651061:ℝ) / 10^14+(35195458840:ℝ) / 10^14+(10473150670:ℝ) / 10^14+(12207758943:ℝ) / 10^14+(12779211421:ℝ) / 10^14+(24123029962:ℝ) / 10^14+(6939441707:ℝ) / 10^14+(13276603817:ℝ) / 10^14+(20077278354:ℝ) / 10^14+(26152540596:ℝ) / 10^14+(13543965924:ℝ) / 10^14+(9059476699:ℝ) / 10^14+(4050990276:ℝ) / 10^14+(4196532530:ℝ) / 10^14+(2826496610:ℝ) / 10^14+(176918661323:ℝ) / 10^14+(44724911552:ℝ) / 10^14+(95822347846:ℝ) / 10^14+(374018336610:ℝ) / 10^14+(151571484537:ℝ) / 10^14+(79795121884:ℝ) / 10^14+(12519866151:ℝ) / 10^14+(14832275347:ℝ) / 10^14+(13838397462:ℝ) / 10^14+(25847421527:ℝ) / 10^14+(4425828:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k13_n04_000 hdet_k13_n04_000) (price_k13_n04_001 hdet_k13_n04_001)) (price_k13_n04_002 hdet_k13_n04_002)) (price_k13_n04_003 hdet_k13_n04_003)) (price_k13_n04_004 hdet_k13_n04_004)) (price_k13_n04_005 hdet_k13_n04_005)) (price_k13_n04_006 hdet_k13_n04_006)) (price_k13_n04_007 hdet_k13_n04_007)) (price_k13_n04_008 hdet_k13_n04_008)) (price_k13_n04_009 hdet_k13_n04_009)) (price_k13_n04_010 hdet_k13_n04_010)) (price_k13_n04_011 hdet_k13_n04_011)) (price_k13_n04_012 hdet_k13_n04_012)) (price_k13_n04_013 hdet_k13_n04_013)) (price_k13_n04_014 hdet_k13_n04_014)) (price_k13_n04_015 hdet_k13_n04_015)) (price_k13_n04_016 hdet_k13_n04_016)) (price_k13_n04_017 hdet_k13_n04_017)) (price_k13_n04_018 hdet_k13_n04_018)) (price_k13_n04_019 hdet_k13_n04_019)) (price_k13_n04_020 hdet_k13_n04_020)) (price_k13_n04_021 hdet_k13_n04_021)) (price_k13_n04_022 hdet_k13_n04_022)) (price_k13_n04_023 hdet_k13_n04_023)) (price_k13_n04_024 hdet_k13_n04_024)) (price_k13_n04_025 hdet_k13_n04_025)) (price_k13_n04_026 hdet_k13_n04_026)) (price_k13_n04_027 hdet_k13_n04_027)) (price_k13_n04_028 hdet_k13_n04_028)) (price_k13_n04_029 hdet_k13_n04_029)) (price_k13_n04_030 hdet_k13_n04_030)
    _ = _ := by rw [←units_k13_n04]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k13_n04

#print axioms price_group_k13_n04

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k13_n04
    (hf : FiniteKK 13 3)
    {D_k13_n04_000 : Set (cube 3)}
    (hmeas_k13_n04_000 : MeasurableSet D_k13_n04_000)
    (hasc_k13_n04_000 : D_k13_n04_000 ⊆ ascending 3)
    (hgeom_k13_n04_000 : ∀ x ∈ D_k13_n04_000, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_000 : (fullMatrix (scaleRows 100000 z_k13_n04_000)).det = (113944557800000:ℤ) / (100000^4:ℤ))
    {D_k13_n04_001 : Set (cube 3)}
    (hmeas_k13_n04_001 : MeasurableSet D_k13_n04_001)
    (hasc_k13_n04_001 : D_k13_n04_001 ⊆ ascending 3)
    (hgeom_k13_n04_001 : ∀ x ∈ D_k13_n04_001, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_001 : (fullMatrix (scaleRows 100000 z_k13_n04_001)).det = (-90715812000000:ℤ) / (100000^4:ℤ))
    {D_k13_n04_002 : Set (cube 3)}
    (hmeas_k13_n04_002 : MeasurableSet D_k13_n04_002)
    (hasc_k13_n04_002 : D_k13_n04_002 ⊆ ascending 3)
    (hgeom_k13_n04_002 : ∀ x ∈ D_k13_n04_002, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_002 : (fullMatrix (scaleRows 100000 z_k13_n04_002)).det = (90715812000000:ℤ) / (100000^4:ℤ))
    {D_k13_n04_003 : Set (cube 3)}
    (hmeas_k13_n04_003 : MeasurableSet D_k13_n04_003)
    (hasc_k13_n04_003 : D_k13_n04_003 ⊆ ascending 3)
    (hgeom_k13_n04_003 : ∀ x ∈ D_k13_n04_003, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_003 : (fullMatrix (scaleRows 100000 z_k13_n04_003)).det = (-90715812000000:ℤ) / (100000^4:ℤ))
    {D_k13_n04_004 : Set (cube 3)}
    (hmeas_k13_n04_004 : MeasurableSet D_k13_n04_004)
    (hasc_k13_n04_004 : D_k13_n04_004 ⊆ ascending 3)
    (hgeom_k13_n04_004 : ∀ x ∈ D_k13_n04_004, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_004 : (fullMatrix (scaleRows 50000 z_k13_n04_004)).det = (-4513905000000:ℤ) / (50000^4:ℤ))
    {D_k13_n04_005 : Set (cube 3)}
    (hmeas_k13_n04_005 : MeasurableSet D_k13_n04_005)
    (hasc_k13_n04_005 : D_k13_n04_005 ⊆ ascending 3)
    (hgeom_k13_n04_005 : ∀ x ∈ D_k13_n04_005, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_005 : (fullMatrix (scaleRows 50000 z_k13_n04_005)).det = (4513905000000:ℤ) / (50000^4:ℤ))
    {D_k13_n04_006 : Set (cube 3)}
    (hmeas_k13_n04_006 : MeasurableSet D_k13_n04_006)
    (hasc_k13_n04_006 : D_k13_n04_006 ⊆ ascending 3)
    (hgeom_k13_n04_006 : ∀ x ∈ D_k13_n04_006, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_006 : (fullMatrix (scaleRows 50000 z_k13_n04_006)).det = (6310755000000:ℤ) / (50000^4:ℤ))
    {D_k13_n04_007 : Set (cube 3)}
    (hmeas_k13_n04_007 : MeasurableSet D_k13_n04_007)
    (hasc_k13_n04_007 : D_k13_n04_007 ⊆ ascending 3)
    (hgeom_k13_n04_007 : ∀ x ∈ D_k13_n04_007, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_007 : (fullMatrix (scaleRows 5000 z_k13_n04_007)).det = (-179685000:ℤ) / (5000^4:ℤ))
    {D_k13_n04_008 : Set (cube 3)}
    (hmeas_k13_n04_008 : MeasurableSet D_k13_n04_008)
    (hasc_k13_n04_008 : D_k13_n04_008 ⊆ ascending 3)
    (hgeom_k13_n04_008 : ∀ x ∈ D_k13_n04_008, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_008 : (fullMatrix (scaleRows 100000 z_k13_n04_008)).det = (-914855219200000:ℤ) / (100000^4:ℤ))
    {D_k13_n04_009 : Set (cube 3)}
    (hmeas_k13_n04_009 : MeasurableSet D_k13_n04_009)
    (hasc_k13_n04_009 : D_k13_n04_009 ⊆ ascending 3)
    (hgeom_k13_n04_009 : ∀ x ∈ D_k13_n04_009, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_009 : (fullMatrix (scaleRows 100000 z_k13_n04_009)).det = (686966103600000:ℤ) / (100000^4:ℤ))
    {D_k13_n04_010 : Set (cube 3)}
    (hmeas_k13_n04_010 : MeasurableSet D_k13_n04_010)
    (hasc_k13_n04_010 : D_k13_n04_010 ⊆ ascending 3)
    (hgeom_k13_n04_010 : ∀ x ∈ D_k13_n04_010, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_010 : (fullMatrix (scaleRows 100000 z_k13_n04_010)).det = (-914855219200000:ℤ) / (100000^4:ℤ))
    {D_k13_n04_011 : Set (cube 3)}
    (hmeas_k13_n04_011 : MeasurableSet D_k13_n04_011)
    (hasc_k13_n04_011 : D_k13_n04_011 ⊆ ascending 3)
    (hgeom_k13_n04_011 : ∀ x ∈ D_k13_n04_011, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_011 : (fullMatrix (scaleRows 50000 z_k13_n04_011)).det = (-34182571500000:ℤ) / (50000^4:ℤ))
    {D_k13_n04_012 : Set (cube 3)}
    (hmeas_k13_n04_012 : MeasurableSet D_k13_n04_012)
    (hasc_k13_n04_012 : D_k13_n04_012 ⊆ ascending 3)
    (hgeom_k13_n04_012 : ∀ x ∈ D_k13_n04_012, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_012 : (fullMatrix (scaleRows 50000 z_k13_n04_012)).det = (45522048000000:ℤ) / (50000^4:ℤ))
    {D_k13_n04_013 : Set (cube 3)}
    (hmeas_k13_n04_013 : MeasurableSet D_k13_n04_013)
    (hasc_k13_n04_013 : D_k13_n04_013 ⊆ ascending 3)
    (hgeom_k13_n04_013 : ∀ x ∈ D_k13_n04_013, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_013 : (fullMatrix (scaleRows 50000 z_k13_n04_013)).det = (-45522048000000:ℤ) / (50000^4:ℤ))
    {D_k13_n04_014 : Set (cube 3)}
    (hmeas_k13_n04_014 : MeasurableSet D_k13_n04_014)
    (hasc_k13_n04_014 : D_k13_n04_014 ⊆ ascending 3)
    (hgeom_k13_n04_014 : ∀ x ∈ D_k13_n04_014, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_014 : (fullMatrix (scaleRows 50000 z_k13_n04_014)).det = (-63643008000000:ℤ) / (50000^4:ℤ))
    {D_k13_n04_015 : Set (cube 3)}
    (hmeas_k13_n04_015 : MeasurableSet D_k13_n04_015)
    (hasc_k13_n04_015 : D_k13_n04_015 ⊆ ascending 3)
    (hgeom_k13_n04_015 : ∀ x ∈ D_k13_n04_015, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_015 : (fullMatrix (scaleRows 50000 z_k13_n04_015)).det = (47789626500000:ℤ) / (50000^4:ℤ))
    {D_k13_n04_016 : Set (cube 3)}
    (hmeas_k13_n04_016 : MeasurableSet D_k13_n04_016)
    (hasc_k13_n04_016 : D_k13_n04_016 ⊆ ascending 3)
    (hgeom_k13_n04_016 : ∀ x ∈ D_k13_n04_016, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_016 : (fullMatrix (scaleRows 50000 z_k13_n04_016)).det = (-41478871500000:ℤ) / (50000^4:ℤ))
    {D_k13_n04_017 : Set (cube 3)}
    (hmeas_k13_n04_017 : MeasurableSet D_k13_n04_017)
    (hasc_k13_n04_017 : D_k13_n04_017 ⊆ ascending 3)
    (hgeom_k13_n04_017 : ∀ x ∈ D_k13_n04_017, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_017 : (fullMatrix (scaleRows 50000 z_k13_n04_017)).det = (10013355000000:ℤ) / (50000^4:ℤ))
    {D_k13_n04_018 : Set (cube 3)}
    (hmeas_k13_n04_018 : MeasurableSet D_k13_n04_018)
    (hasc_k13_n04_018 : D_k13_n04_018 ⊆ ascending 3)
    (hgeom_k13_n04_018 : ∀ x ∈ D_k13_n04_018, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_018 : (fullMatrix (scaleRows 50000 z_k13_n04_018)).det = (-13607055000000:ℤ) / (50000^4:ℤ))
    {D_k13_n04_019 : Set (cube 3)}
    (hmeas_k13_n04_019 : MeasurableSet D_k13_n04_019)
    (hasc_k13_n04_019 : D_k13_n04_019 ⊆ ascending 3)
    (hgeom_k13_n04_019 : ∀ x ∈ D_k13_n04_019, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_019 : (fullMatrix (scaleRows 50000 z_k13_n04_019)).det = (11810205000000:ℤ) / (50000^4:ℤ))
    {D_k13_n04_020 : Set (cube 3)}
    (hmeas_k13_n04_020 : MeasurableSet D_k13_n04_020)
    (hasc_k13_n04_020 : D_k13_n04_020 ⊆ ascending 3)
    (hgeom_k13_n04_020 : ∀ x ∈ D_k13_n04_020, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 2 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 2))
    (hdet_k13_n04_020 : (fullMatrix (scaleRows 50000 z_k13_n04_020)).det = (228233225000000:ℤ) / (50000^4:ℤ))
    {D_k13_n04_021 : Set (cube 3)}
    (hmeas_k13_n04_021 : MeasurableSet D_k13_n04_021)
    (hasc_k13_n04_021 : D_k13_n04_021 ⊆ ascending 3)
    (hgeom_k13_n04_021 : ∀ x ∈ D_k13_n04_021, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 2 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_021 : (fullMatrix (scaleRows 100000 z_k13_n04_021)).det = (2181034479600000:ℤ) / (100000^4:ℤ))
    {D_k13_n04_022 : Set (cube 3)}
    (hmeas_k13_n04_022 : MeasurableSet D_k13_n04_022)
    (hasc_k13_n04_022 : D_k13_n04_022 ⊆ ascending 3)
    (hgeom_k13_n04_022 : ∀ x ∈ D_k13_n04_022, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 2 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_022 : (fullMatrix (scaleRows 100000 z_k13_n04_022)).det = (-3346465075200000:ℤ) / (100000^4:ℤ))
    {D_k13_n04_023 : Set (cube 3)}
    (hmeas_k13_n04_023 : MeasurableSet D_k13_n04_023)
    (hasc_k13_n04_023 : D_k13_n04_023 ⊆ ascending 3)
    (hgeom_k13_n04_023 : ∀ x ∈ D_k13_n04_023, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 2 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_023 : (fullMatrix (scaleRows 100000 z_k13_n04_023)).det = (-10619269939200000:ℤ) / (100000^4:ℤ))
    {D_k13_n04_024 : Set (cube 3)}
    (hmeas_k13_n04_024 : MeasurableSet D_k13_n04_024)
    (hasc_k13_n04_024 : D_k13_n04_024 ⊆ ascending 3)
    (hgeom_k13_n04_024 : ∀ x ∈ D_k13_n04_024, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 2 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_024 : (fullMatrix (scaleRows 50000 z_k13_n04_024)).det = (215273344000000:ℤ) / (50000^4:ℤ))
    {D_k13_n04_025 : Set (cube 3)}
    (hmeas_k13_n04_025 : MeasurableSet D_k13_n04_025)
    (hasc_k13_n04_025 : D_k13_n04_025 ⊆ ascending 3)
    (hgeom_k13_n04_025 : ∀ x ∈ D_k13_n04_025, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 2 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_025 : (fullMatrix (scaleRows 50000 z_k13_n04_025)).det = (-135192695000000:ℤ) / (50000^4:ℤ))
    {D_k13_n04_026 : Set (cube 3)}
    (hmeas_k13_n04_026 : MeasurableSet D_k13_n04_026)
    (hasc_k13_n04_026 : D_k13_n04_026 ⊆ ascending 3)
    (hgeom_k13_n04_026 : ∀ x ∈ D_k13_n04_026, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 2 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_026 : (fullMatrix (scaleRows 100000 z_k13_n04_026)).det = (-446413572000000:ℤ) / (100000^4:ℤ))
    {D_k13_n04_027 : Set (cube 3)}
    (hmeas_k13_n04_027 : MeasurableSet D_k13_n04_027)
    (hasc_k13_n04_027 : D_k13_n04_027 ⊆ ascending 3)
    (hgeom_k13_n04_027 : ∀ x ∈ D_k13_n04_027, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 2 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_027 : (fullMatrix (scaleRows 100000 z_k13_n04_027)).det = (526520412000000:ℤ) / (100000^4:ℤ))
    {D_k13_n04_028 : Set (cube 3)}
    (hmeas_k13_n04_028 : MeasurableSet D_k13_n04_028)
    (hasc_k13_n04_028 : D_k13_n04_028 ⊆ ascending 3)
    (hgeom_k13_n04_028 : ∀ x ∈ D_k13_n04_028, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 2 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_028 : (fullMatrix (scaleRows 100000 z_k13_n04_028)).det = (-621002052000000:ℤ) / (100000^4:ℤ))
    {D_k13_n04_029 : Set (cube 3)}
    (hmeas_k13_n04_029 : MeasurableSet D_k13_n04_029)
    (hasc_k13_n04_029 : D_k13_n04_029 ⊆ ascending 3)
    (hgeom_k13_n04_029 : ∀ x ∈ D_k13_n04_029, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 13) (finish x) 3 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k13_n04_029 : (fullMatrix (scaleRows 100000 z_k13_n04_029)).det = (-829247029200000:ℤ) / (100000^4:ℤ))
    {D_k13_n04_030 : Set (cube 3)}
    (hmeas_k13_n04_030 : MeasurableSet D_k13_n04_030)
    (hasc_k13_n04_030 : D_k13_n04_030 ⊆ ascending 3)
    (hgeom_k13_n04_030 : ∀ x ∈ D_k13_n04_030, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents4_1 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 4 1))
    (hdet_k13_n04_030 : (fullMatrix (scaleRows 300000 z_k13_n04_030)).det = (-14913060265800000:ℤ) / (300000^4:ℤ)) :
    (sheet 13 (shell (scaleRows 100000 z_k13_n04_000) ∩ D_k13_n04_000)+sheet 13 (shell (scaleRows 100000 z_k13_n04_001) ∩ D_k13_n04_001)+sheet 13 (shell (scaleRows 100000 z_k13_n04_002) ∩ D_k13_n04_002)+sheet 13 (shell (scaleRows 100000 z_k13_n04_003) ∩ D_k13_n04_003)+sheet 13 (shell (scaleRows 50000 z_k13_n04_004) ∩ D_k13_n04_004)+sheet 13 (shell (scaleRows 50000 z_k13_n04_005) ∩ D_k13_n04_005)+sheet 13 (shell (scaleRows 50000 z_k13_n04_006) ∩ D_k13_n04_006)+sheet 13 (shell (scaleRows 5000 z_k13_n04_007) ∩ D_k13_n04_007)+sheet 13 (shell (scaleRows 100000 z_k13_n04_008) ∩ D_k13_n04_008)+sheet 13 (shell (scaleRows 100000 z_k13_n04_009) ∩ D_k13_n04_009)+sheet 13 (shell (scaleRows 100000 z_k13_n04_010) ∩ D_k13_n04_010)+sheet 13 (shell (scaleRows 50000 z_k13_n04_011) ∩ D_k13_n04_011)+sheet 13 (shell (scaleRows 50000 z_k13_n04_012) ∩ D_k13_n04_012)+sheet 13 (shell (scaleRows 50000 z_k13_n04_013) ∩ D_k13_n04_013)+sheet 13 (shell (scaleRows 50000 z_k13_n04_014) ∩ D_k13_n04_014)+sheet 13 (shell (scaleRows 50000 z_k13_n04_015) ∩ D_k13_n04_015)+sheet 13 (shell (scaleRows 50000 z_k13_n04_016) ∩ D_k13_n04_016)+sheet 13 (shell (scaleRows 50000 z_k13_n04_017) ∩ D_k13_n04_017)+sheet 13 (shell (scaleRows 50000 z_k13_n04_018) ∩ D_k13_n04_018)+sheet 13 (shell (scaleRows 50000 z_k13_n04_019) ∩ D_k13_n04_019)+sheet 13 (shell (scaleRows 50000 z_k13_n04_020) ∩ D_k13_n04_020)+sheet 13 (shell (scaleRows 100000 z_k13_n04_021) ∩ D_k13_n04_021)+sheet 13 (shell (scaleRows 100000 z_k13_n04_022) ∩ D_k13_n04_022)+sheet 13 (shell (scaleRows 100000 z_k13_n04_023) ∩ D_k13_n04_023)+sheet 13 (shell (scaleRows 50000 z_k13_n04_024) ∩ D_k13_n04_024)+sheet 13 (shell (scaleRows 50000 z_k13_n04_025) ∩ D_k13_n04_025)+sheet 13 (shell (scaleRows 100000 z_k13_n04_026) ∩ D_k13_n04_026)+sheet 13 (shell (scaleRows 100000 z_k13_n04_027) ∩ D_k13_n04_027)+sheet 13 (shell (scaleRows 100000 z_k13_n04_028) ∩ D_k13_n04_028)+sheet 13 (shell (scaleRows 100000 z_k13_n04_029) ∩ D_k13_n04_029)+sheet 13 (shell (scaleRows 300000 z_k13_n04_030) ∩ D_k13_n04_030)) ≤ (rate 13 2:ℝ) / 10^14 := by
  calc
    _ ≤ ((34397203687:ℝ) / 10^14+(28208622039:ℝ) / 10^14+(29271458804:ℝ) / 10^14+(29499635077:ℝ) / 10^14+(23719634959:ℝ) / 10^14+(23904651061:ℝ) / 10^14+(35195458840:ℝ) / 10^14+(10473150670:ℝ) / 10^14+(12207758943:ℝ) / 10^14+(12779211421:ℝ) / 10^14+(24123029962:ℝ) / 10^14+(6939441707:ℝ) / 10^14+(13276603817:ℝ) / 10^14+(20077278354:ℝ) / 10^14+(26152540596:ℝ) / 10^14+(13543965924:ℝ) / 10^14+(9059476699:ℝ) / 10^14+(4050990276:ℝ) / 10^14+(4196532530:ℝ) / 10^14+(2826496610:ℝ) / 10^14+(176918661323:ℝ) / 10^14+(44724911552:ℝ) / 10^14+(95822347846:ℝ) / 10^14+(374018336610:ℝ) / 10^14+(151571484537:ℝ) / 10^14+(79795121884:ℝ) / 10^14+(12519866151:ℝ) / 10^14+(14832275347:ℝ) / 10^14+(13838397462:ℝ) / 10^14+(25847421527:ℝ) / 10^14+(4425828:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k13_n04_000 hf hmeas_k13_n04_000 hasc_k13_n04_000 hgeom_k13_n04_000 hdet_k13_n04_000) (sheet_k13_n04_001 hf hmeas_k13_n04_001 hasc_k13_n04_001 hgeom_k13_n04_001 hdet_k13_n04_001)) (sheet_k13_n04_002 hf hmeas_k13_n04_002 hasc_k13_n04_002 hgeom_k13_n04_002 hdet_k13_n04_002)) (sheet_k13_n04_003 hf hmeas_k13_n04_003 hasc_k13_n04_003 hgeom_k13_n04_003 hdet_k13_n04_003)) (sheet_k13_n04_004 hf hmeas_k13_n04_004 hasc_k13_n04_004 hgeom_k13_n04_004 hdet_k13_n04_004)) (sheet_k13_n04_005 hf hmeas_k13_n04_005 hasc_k13_n04_005 hgeom_k13_n04_005 hdet_k13_n04_005)) (sheet_k13_n04_006 hf hmeas_k13_n04_006 hasc_k13_n04_006 hgeom_k13_n04_006 hdet_k13_n04_006)) (sheet_k13_n04_007 hf hmeas_k13_n04_007 hasc_k13_n04_007 hgeom_k13_n04_007 hdet_k13_n04_007)) (sheet_k13_n04_008 hf hmeas_k13_n04_008 hasc_k13_n04_008 hgeom_k13_n04_008 hdet_k13_n04_008)) (sheet_k13_n04_009 hf hmeas_k13_n04_009 hasc_k13_n04_009 hgeom_k13_n04_009 hdet_k13_n04_009)) (sheet_k13_n04_010 hf hmeas_k13_n04_010 hasc_k13_n04_010 hgeom_k13_n04_010 hdet_k13_n04_010)) (sheet_k13_n04_011 hf hmeas_k13_n04_011 hasc_k13_n04_011 hgeom_k13_n04_011 hdet_k13_n04_011)) (sheet_k13_n04_012 hf hmeas_k13_n04_012 hasc_k13_n04_012 hgeom_k13_n04_012 hdet_k13_n04_012)) (sheet_k13_n04_013 hf hmeas_k13_n04_013 hasc_k13_n04_013 hgeom_k13_n04_013 hdet_k13_n04_013)) (sheet_k13_n04_014 hf hmeas_k13_n04_014 hasc_k13_n04_014 hgeom_k13_n04_014 hdet_k13_n04_014)) (sheet_k13_n04_015 hf hmeas_k13_n04_015 hasc_k13_n04_015 hgeom_k13_n04_015 hdet_k13_n04_015)) (sheet_k13_n04_016 hf hmeas_k13_n04_016 hasc_k13_n04_016 hgeom_k13_n04_016 hdet_k13_n04_016)) (sheet_k13_n04_017 hf hmeas_k13_n04_017 hasc_k13_n04_017 hgeom_k13_n04_017 hdet_k13_n04_017)) (sheet_k13_n04_018 hf hmeas_k13_n04_018 hasc_k13_n04_018 hgeom_k13_n04_018 hdet_k13_n04_018)) (sheet_k13_n04_019 hf hmeas_k13_n04_019 hasc_k13_n04_019 hgeom_k13_n04_019 hdet_k13_n04_019)) (sheet_k13_n04_020 hf hmeas_k13_n04_020 hasc_k13_n04_020 hgeom_k13_n04_020 hdet_k13_n04_020)) (sheet_k13_n04_021 hf hmeas_k13_n04_021 hasc_k13_n04_021 hgeom_k13_n04_021 hdet_k13_n04_021)) (sheet_k13_n04_022 hf hmeas_k13_n04_022 hasc_k13_n04_022 hgeom_k13_n04_022 hdet_k13_n04_022)) (sheet_k13_n04_023 hf hmeas_k13_n04_023 hasc_k13_n04_023 hgeom_k13_n04_023 hdet_k13_n04_023)) (sheet_k13_n04_024 hf hmeas_k13_n04_024 hasc_k13_n04_024 hgeom_k13_n04_024 hdet_k13_n04_024)) (sheet_k13_n04_025 hf hmeas_k13_n04_025 hasc_k13_n04_025 hgeom_k13_n04_025 hdet_k13_n04_025)) (sheet_k13_n04_026 hf hmeas_k13_n04_026 hasc_k13_n04_026 hgeom_k13_n04_026 hdet_k13_n04_026)) (sheet_k13_n04_027 hf hmeas_k13_n04_027 hasc_k13_n04_027 hgeom_k13_n04_027 hdet_k13_n04_027)) (sheet_k13_n04_028 hf hmeas_k13_n04_028 hasc_k13_n04_028 hgeom_k13_n04_028 hdet_k13_n04_028)) (sheet_k13_n04_029 hf hmeas_k13_n04_029 hasc_k13_n04_029 hgeom_k13_n04_029 hdet_k13_n04_029)) (sheet_k13_n04_030 hf hmeas_k13_n04_030 hasc_k13_n04_030 hgeom_k13_n04_030 hdet_k13_n04_030)
    _ = _ := by rw [←units_k13_n04]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k13_n04

end
end PrimeGap37.ExtM

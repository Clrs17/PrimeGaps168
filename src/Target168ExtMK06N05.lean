import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k06_n05_000 : intRows 5 := ![![231820,231820,231820,231820,272720],![232821,232821,232821,232821,268716],![223812,235824,235824,235824,268716],![229818,229818,235824,235824,268716],![231820,231820,231820,235824,268716]]

def a_k06_n05_000 : digs 5 := ![-92628000000000000,-92628000000000000,-92628000000000000,-92628000000000000,-92628000000000000]

def plan_k06_n05_000 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k06_n05_000 : ∀ i, ∑ j, z_k06_n05_000 i j = 1200000 := by
  decide +kernel

theorem normalized_k06_n05_000 : normalized (scaleRows 1200000 z_k06_n05_000) :=
  normalized_of_rows (by decide) rows_k06_n05_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n05_000 : a_k06_n05_000 = fun i => ExtD.bitHeight 6 18290559 4 5 1200000 (z_k06_n05_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n05_000 : wideNumer (10^18) plan_k06_n05_000 1200000 z_k06_n05_000 a_k06_n05_000 = some 5472188210923564770372538773270374400000000000000000000000000 := by
  decide +kernel

theorem chopped_k06_n05_000 : Chopped (scaleRows 1200000 z_k06_n05_000) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 6 18290559 4 5 1200000 (z_k06_n05_000 i))) ((5472188210923564770372538773270374400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000) := by
  rw [←height_k06_n05_000]
  exact run_wide (by decide) (by decide) evaluate_k06_n05_000

theorem price_k06_n05_000 (hdet : (fullMatrix (scaleRows 1200000 z_k06_n05_000)).det = (346984474982745600000:ℤ) / (1200000^5:ℤ)) :
    jac (scaleRows 1200000 z_k06_n05_000) * (normVol 4 * ((5472188210923564770372538773270374400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000)) ≤
      (570426049:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n05_000 hdet (by decide +kernel)

theorem sheet_k06_n05_000 (hf : FiniteKK 6 4) {D_k06_n05_000 : Set (cube 4)} (hmeas : MeasurableSet D_k06_n05_000)
    (hasc : D_k06_n05_000 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k06_n05_000, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 4 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 1200000 z_k06_n05_000)).det = (346984474982745600000:ℤ) / (1200000^5:ℤ)) :
    sheet 6 (shell (scaleRows 1200000 z_k06_n05_000) ∩ D_k06_n05_000) ≤ (570426049:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n05_000 1200000 z_k06_n05_000 (fun i => ExtD.bitHeight 6 18290559 4 5 1200000 (z_k06_n05_000 i)) = some 5472188210923564770372538773270374400000000000000000000000000 := by
    rw [←height_k06_n05_000]
    exact evaluate_k06_n05_000
  have htracks : tracks 6 D_k06_n05_000 (scaleRows 1200000 z_k06_n05_000) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 6 18290559 4 5 1200000 (z_k06_n05_000 i))) := by
    exact ExtD.family5_tracks (k := 6) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 1200000) (Z := z_k06_n05_000) (D := D_k06_n05_000)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k06_n05_000 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 1200000) (e := 7200000000000000)
    (c := 5472188210923564770372538773270374400000000000000000000000000) (A := fun i => ExtD.bitHeight 6 18290559 4 5 1200000 (z_k06_n05_000 i)) (Z := z_k06_n05_000) (D := D_k06_n05_000) (t := plan_k06_n05_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n05_000 htracks
  exact hp.trans (price_k06_n05_000 hdet)

#print axioms rows_k06_n05_000

#print axioms normalized_k06_n05_000

#print axioms height_k06_n05_000

#print axioms evaluate_k06_n05_000

#print axioms chopped_k06_n05_000

#print axioms price_k06_n05_000

#print axioms sheet_k06_n05_000

def z_k06_n05_001 : intRows 5 := ![![6364,8409,8409,8409,8409],![6720,8320,8320,8320,8320],![6453,8320,8409,8409,8409],![6542,8320,8320,8409,8409],![6542,8320,8320,8320,8498]]

def a_k06_n05_001 : digs 5 := ![-3087600000000000,-3087600000000000,-3087600000000000,-3087600000000000,-3087600000000000]

def plan_k06_n05_001 : MidPlan 5 3 := (.node 0 1 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k06_n05_001 : ∀ i, ∑ j, z_k06_n05_001 i j = 40000 := by
  decide +kernel

theorem normalized_k06_n05_001 : normalized (scaleRows 40000 z_k06_n05_001) :=
  normalized_of_rows (by decide) rows_k06_n05_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n05_001 : a_k06_n05_001 = fun i => ExtD.bitHeight 6 18290559 5 5 40000 (z_k06_n05_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n05_001 : wideNumer (10^18) plan_k06_n05_001 40000 z_k06_n05_001 a_k06_n05_001 = some 5322401714931666050858071336014090240000000000000000000000 := by
  decide +kernel

theorem chopped_k06_n05_001 : Chopped (scaleRows 40000 z_k06_n05_001) (scaleVec 240000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 40000 (z_k06_n05_001 i))) ((5322401714931666050858071336014090240000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 240000000000000) := by
  rw [←height_k06_n05_001]
  exact run_wide (by decide) (by decide) evaluate_k06_n05_001

theorem price_k06_n05_001 (hdet : (fullMatrix (scaleRows 40000 z_k06_n05_001)).det = (-5019379280000:ℤ) / (40000^5:ℤ)) :
    jac (scaleRows 40000 z_k06_n05_001) * (normVol 4 * ((5322401714931666050858071336014090240000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 240000000000000)) ≤
      (175523281:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n05_001 hdet (by decide +kernel)

theorem sheet_k06_n05_001 (hf : FiniteKK 6 4) {D_k06_n05_001 : Set (cube 4)} (hmeas : MeasurableSet D_k06_n05_001)
    (hasc : D_k06_n05_001 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k06_n05_001, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 40000 z_k06_n05_001)).det = (-5019379280000:ℤ) / (40000^5:ℤ)) :
    sheet 6 (shell (scaleRows 40000 z_k06_n05_001) ∩ D_k06_n05_001) ≤ (175523281:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n05_001 40000 z_k06_n05_001 (fun i => ExtD.bitHeight 6 18290559 5 5 40000 (z_k06_n05_001 i)) = some 5322401714931666050858071336014090240000000000000000000000 := by
    rw [←height_k06_n05_001]
    exact evaluate_k06_n05_001
  have htracks : tracks 6 D_k06_n05_001 (scaleRows 40000 z_k06_n05_001) (scaleVec 240000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 40000 (z_k06_n05_001 i))) := by
    exact ExtD.family5_tracks (k := 6) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 40000) (Z := z_k06_n05_001) (D := D_k06_n05_001)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k06_n05_001 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 40000) (e := 240000000000000)
    (c := 5322401714931666050858071336014090240000000000000000000000) (A := fun i => ExtD.bitHeight 6 18290559 5 5 40000 (z_k06_n05_001 i)) (Z := z_k06_n05_001) (D := D_k06_n05_001) (t := plan_k06_n05_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n05_001 htracks
  exact hp.trans (price_k06_n05_001 hdet)

#print axioms rows_k06_n05_001

#print axioms normalized_k06_n05_001

#print axioms height_k06_n05_001

#print axioms evaluate_k06_n05_001

#print axioms chopped_k06_n05_001

#print axioms price_k06_n05_001

#print axioms sheet_k06_n05_001

def z_k06_n05_002 : intRows 5 := ![![14773,14773,16818,16818,16818],![13440,16640,16640,16640,16640],![12906,16640,16818,16818,16818],![13084,16640,16640,16818,16818],![13084,16640,16640,16640,16996]]

def a_k06_n05_002 : digs 5 := ![-6175200000000000,-6175200000000000,-6175200000000000,-6175200000000000,-6175200000000000]

def plan_k06_n05_002 : MidPlan 5 3 := (.node 0 2 (.node 0 2 (.node 0 2 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 0 4 (.node 0 3 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k06_n05_002 : ∀ i, ∑ j, z_k06_n05_002 i j = 80000 := by
  decide +kernel

theorem normalized_k06_n05_002 : normalized (scaleRows 80000 z_k06_n05_002) :=
  normalized_of_rows (by decide) rows_k06_n05_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n05_002 : a_k06_n05_002 = fun i => ExtD.bitHeight 6 18290559 5 5 80000 (z_k06_n05_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n05_002 : wideNumer (10^18) plan_k06_n05_002 80000 z_k06_n05_002 a_k06_n05_002 = some 21069179280888203485556487711679610880000000000000000000000 := by
  decide +kernel

theorem chopped_k06_n05_002 : Chopped (scaleRows 80000 z_k06_n05_002) (scaleVec 480000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 80000 (z_k06_n05_002 i))) ((21069179280888203485556487711679610880000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 480000000000000) := by
  rw [←height_k06_n05_002]
  exact run_wide (by decide) (by decide) evaluate_k06_n05_002

theorem price_k06_n05_002 (hdet : (fullMatrix (scaleRows 80000 z_k06_n05_002)).det = (1684706717440000:ℤ) / (80000^5:ℤ)) :
    jac (scaleRows 80000 z_k06_n05_002) * (normVol 4 * ((21069179280888203485556487711679610880000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 480000000000000)) ≤
      (1821960760:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n05_002 hdet (by decide +kernel)

theorem sheet_k06_n05_002 (hf : FiniteKK 6 4) {D_k06_n05_002 : Set (cube 4)} (hmeas : MeasurableSet D_k06_n05_002)
    (hasc : D_k06_n05_002 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k06_n05_002, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 80000 z_k06_n05_002)).det = (1684706717440000:ℤ) / (80000^5:ℤ)) :
    sheet 6 (shell (scaleRows 80000 z_k06_n05_002) ∩ D_k06_n05_002) ≤ (1821960760:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n05_002 80000 z_k06_n05_002 (fun i => ExtD.bitHeight 6 18290559 5 5 80000 (z_k06_n05_002 i)) = some 21069179280888203485556487711679610880000000000000000000000 := by
    rw [←height_k06_n05_002]
    exact evaluate_k06_n05_002
  have htracks : tracks 6 D_k06_n05_002 (scaleRows 80000 z_k06_n05_002) (scaleVec 480000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 80000 (z_k06_n05_002 i))) := by
    exact ExtD.family5_tracks (k := 6) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 80000) (Z := z_k06_n05_002) (D := D_k06_n05_002)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k06_n05_002 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 80000) (e := 480000000000000)
    (c := 21069179280888203485556487711679610880000000000000000000000) (A := fun i => ExtD.bitHeight 6 18290559 5 5 80000 (z_k06_n05_002 i)) (Z := z_k06_n05_002) (D := D_k06_n05_002) (t := plan_k06_n05_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n05_002 htracks
  exact hp.trans (price_k06_n05_002 hdet)

#print axioms rows_k06_n05_002

#print axioms normalized_k06_n05_002

#print axioms height_k06_n05_002

#print axioms evaluate_k06_n05_002

#print axioms chopped_k06_n05_002

#print axioms price_k06_n05_002

#print axioms sheet_k06_n05_002

def z_k06_n05_003 : intRows 5 := ![![14773,14773,16818,16818,16818],![13440,16640,16640,16640,16640],![13084,16640,16640,16818,16818],![13084,16640,16640,16640,16996],![14862,14862,16640,16640,16996]]

def a_k06_n05_003 : digs 5 := ![-6175200000000000,-6175200000000000,-6175200000000000,-6175200000000000,-6175200000000000]

def plan_k06_n05_003 : MidPlan 5 3 := (.node 0 3 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 2 4 (.node 0 1 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k06_n05_003 : ∀ i, ∑ j, z_k06_n05_003 i j = 80000 := by
  decide +kernel

theorem normalized_k06_n05_003 : normalized (scaleRows 80000 z_k06_n05_003) :=
  normalized_of_rows (by decide) rows_k06_n05_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n05_003 : a_k06_n05_003 = fun i => ExtD.bitHeight 6 18290559 5 5 80000 (z_k06_n05_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n05_003 : wideNumer (10^18) plan_k06_n05_003 80000 z_k06_n05_003 a_k06_n05_003 = some 20868930549589918387776249536356515840000000000000000000000 := by
  decide +kernel

theorem chopped_k06_n05_003 : Chopped (scaleRows 80000 z_k06_n05_003) (scaleVec 480000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 80000 (z_k06_n05_003 i))) ((20868930549589918387776249536356515840000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 480000000000000) := by
  rw [←height_k06_n05_003]
  exact run_wide (by decide) (by decide) evaluate_k06_n05_003

theorem price_k06_n05_003 (hdet : (fullMatrix (scaleRows 80000 z_k06_n05_003)).det = (-1604396648960000:ℤ) / (80000^5:ℤ)) :
    jac (scaleRows 80000 z_k06_n05_003) * (normVol 4 * ((20868930549589918387776249536356515840000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 480000000000000)) ≤
      (1718616721:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n05_003 hdet (by decide +kernel)

theorem sheet_k06_n05_003 (hf : FiniteKK 6 4) {D_k06_n05_003 : Set (cube 4)} (hmeas : MeasurableSet D_k06_n05_003)
    (hasc : D_k06_n05_003 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k06_n05_003, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 80000 z_k06_n05_003)).det = (-1604396648960000:ℤ) / (80000^5:ℤ)) :
    sheet 6 (shell (scaleRows 80000 z_k06_n05_003) ∩ D_k06_n05_003) ≤ (1718616721:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n05_003 80000 z_k06_n05_003 (fun i => ExtD.bitHeight 6 18290559 5 5 80000 (z_k06_n05_003 i)) = some 20868930549589918387776249536356515840000000000000000000000 := by
    rw [←height_k06_n05_003]
    exact evaluate_k06_n05_003
  have htracks : tracks 6 D_k06_n05_003 (scaleRows 80000 z_k06_n05_003) (scaleVec 480000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 80000 (z_k06_n05_003 i))) := by
    exact ExtD.family5_tracks (k := 6) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 80000) (Z := z_k06_n05_003) (D := D_k06_n05_003)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k06_n05_003 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 80000) (e := 480000000000000)
    (c := 20868930549589918387776249536356515840000000000000000000000) (A := fun i => ExtD.bitHeight 6 18290559 5 5 80000 (z_k06_n05_003 i)) (Z := z_k06_n05_003) (D := D_k06_n05_003) (t := plan_k06_n05_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n05_003 htracks
  exact hp.trans (price_k06_n05_003 hdet)

#print axioms rows_k06_n05_003

#print axioms normalized_k06_n05_003

#print axioms height_k06_n05_003

#print axioms evaluate_k06_n05_003

#print axioms chopped_k06_n05_003

#print axioms price_k06_n05_003

#print axioms sheet_k06_n05_003

def z_k06_n05_004 : intRows 5 := ![![14773,14773,16818,16818,16818],![13440,16640,16640,16640,16640],![13084,16640,16640,16818,16818],![14862,14862,16640,16818,16818],![14862,14862,16640,16640,16996]]

def a_k06_n05_004 : digs 5 := ![-6175200000000000,-6175200000000000,-6175200000000000,-6175200000000000,-6175200000000000]

def plan_k06_n05_004 : MidPlan 5 3 := (.node 2 4 (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k06_n05_004 : ∀ i, ∑ j, z_k06_n05_004 i j = 80000 := by
  decide +kernel

theorem normalized_k06_n05_004 : normalized (scaleRows 80000 z_k06_n05_004) :=
  normalized_of_rows (by decide) rows_k06_n05_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n05_004 : a_k06_n05_004 = fun i => ExtD.bitHeight 6 18290559 5 5 80000 (z_k06_n05_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n05_004 : wideNumer (10^18) plan_k06_n05_004 80000 z_k06_n05_004 a_k06_n05_004 = some 20808022631091033863224881538467102720000000000000000000000 := by
  decide +kernel

theorem chopped_k06_n05_004 : Chopped (scaleRows 80000 z_k06_n05_004) (scaleVec 480000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 80000 (z_k06_n05_004 i))) ((20808022631091033863224881538467102720000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 480000000000000) := by
  rw [←height_k06_n05_004]
  exact run_wide (by decide) (by decide) evaluate_k06_n05_004

theorem price_k06_n05_004 (hdet : (fullMatrix (scaleRows 80000 z_k06_n05_004)).det = (1604396648960000:ℤ) / (80000^5:ℤ)) :
    jac (scaleRows 80000 z_k06_n05_004) * (normVol 4 * ((20808022631091033863224881538467102720000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 480000000000000)) ≤
      (1713600778:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n05_004 hdet (by decide +kernel)

theorem sheet_k06_n05_004 (hf : FiniteKK 6 4) {D_k06_n05_004 : Set (cube 4)} (hmeas : MeasurableSet D_k06_n05_004)
    (hasc : D_k06_n05_004 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k06_n05_004, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 80000 z_k06_n05_004)).det = (1604396648960000:ℤ) / (80000^5:ℤ)) :
    sheet 6 (shell (scaleRows 80000 z_k06_n05_004) ∩ D_k06_n05_004) ≤ (1713600778:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n05_004 80000 z_k06_n05_004 (fun i => ExtD.bitHeight 6 18290559 5 5 80000 (z_k06_n05_004 i)) = some 20808022631091033863224881538467102720000000000000000000000 := by
    rw [←height_k06_n05_004]
    exact evaluate_k06_n05_004
  have htracks : tracks 6 D_k06_n05_004 (scaleRows 80000 z_k06_n05_004) (scaleVec 480000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 80000 (z_k06_n05_004 i))) := by
    exact ExtD.family5_tracks (k := 6) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 80000) (Z := z_k06_n05_004) (D := D_k06_n05_004)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k06_n05_004 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 80000) (e := 480000000000000)
    (c := 20808022631091033863224881538467102720000000000000000000000) (A := fun i => ExtD.bitHeight 6 18290559 5 5 80000 (z_k06_n05_004 i)) (Z := z_k06_n05_004) (D := D_k06_n05_004) (t := plan_k06_n05_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n05_004 htracks
  exact hp.trans (price_k06_n05_004 hdet)

#print axioms rows_k06_n05_004

#print axioms normalized_k06_n05_004

#print axioms height_k06_n05_004

#print axioms evaluate_k06_n05_004

#print axioms chopped_k06_n05_004

#print axioms price_k06_n05_004

#print axioms sheet_k06_n05_004

def z_k06_n05_005 : intRows 5 := ![![14773,14773,16818,16818,16818],![13440,16640,16640,16640,16640],![15040,15040,16640,16640,16640],![14862,14862,16640,16818,16818],![14862,14862,16640,16640,16996]]

def a_k06_n05_005 : digs 5 := ![-6175200000000000,-6175200000000000,-6175200000000000,-6175200000000000,-6175200000000000]

def plan_k06_n05_005 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 4 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k06_n05_005 : ∀ i, ∑ j, z_k06_n05_005 i j = 80000 := by
  decide +kernel

theorem normalized_k06_n05_005 : normalized (scaleRows 80000 z_k06_n05_005) :=
  normalized_of_rows (by decide) rows_k06_n05_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n05_005 : a_k06_n05_005 = fun i => ExtD.bitHeight 6 18290559 5 5 80000 (z_k06_n05_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n05_005 : wideNumer (10^18) plan_k06_n05_005 80000 z_k06_n05_005 a_k06_n05_005 = some 20533880644649918014442841502462033920000000000000000000000 := by
  decide +kernel

theorem chopped_k06_n05_005 : Chopped (scaleRows 80000 z_k06_n05_005) (scaleVec 480000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 80000 (z_k06_n05_005 i))) ((20533880644649918014442841502462033920000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 480000000000000) := by
  rw [←height_k06_n05_005]
  exact run_wide (by decide) (by decide) evaluate_k06_n05_005

theorem price_k06_n05_005 (hdet : (fullMatrix (scaleRows 80000 z_k06_n05_005)).det = (-1443776512000000:ℤ) / (80000^5:ℤ)) :
    jac (scaleRows 80000 z_k06_n05_005) * (normVol 4 * ((20533880644649918014442841502462033920000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 480000000000000)) ≤
      (1521731738:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n05_005 hdet (by decide +kernel)

theorem sheet_k06_n05_005 (hf : FiniteKK 6 4) {D_k06_n05_005 : Set (cube 4)} (hmeas : MeasurableSet D_k06_n05_005)
    (hasc : D_k06_n05_005 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k06_n05_005, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 80000 z_k06_n05_005)).det = (-1443776512000000:ℤ) / (80000^5:ℤ)) :
    sheet 6 (shell (scaleRows 80000 z_k06_n05_005) ∩ D_k06_n05_005) ≤ (1521731738:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n05_005 80000 z_k06_n05_005 (fun i => ExtD.bitHeight 6 18290559 5 5 80000 (z_k06_n05_005 i)) = some 20533880644649918014442841502462033920000000000000000000000 := by
    rw [←height_k06_n05_005]
    exact evaluate_k06_n05_005
  have htracks : tracks 6 D_k06_n05_005 (scaleRows 80000 z_k06_n05_005) (scaleVec 480000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 80000 (z_k06_n05_005 i))) := by
    exact ExtD.family5_tracks (k := 6) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 80000) (Z := z_k06_n05_005) (D := D_k06_n05_005)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k06_n05_005 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 80000) (e := 480000000000000)
    (c := 20533880644649918014442841502462033920000000000000000000000) (A := fun i => ExtD.bitHeight 6 18290559 5 5 80000 (z_k06_n05_005 i)) (Z := z_k06_n05_005) (D := D_k06_n05_005) (t := plan_k06_n05_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n05_005 htracks
  exact hp.trans (price_k06_n05_005 hdet)

#print axioms rows_k06_n05_005

#print axioms normalized_k06_n05_005

#print axioms height_k06_n05_005

#print axioms evaluate_k06_n05_005

#print axioms chopped_k06_n05_005

#print axioms price_k06_n05_005

#print axioms sheet_k06_n05_005

def z_k06_n05_006 : intRows 5 := ![![23182,23182,23182,25227,25227],![20160,24960,24960,24960,24960],![19626,24960,24960,25227,25227],![19626,24960,24960,24960,25494],![22293,22293,24960,24960,25494]]

def a_k06_n05_006 : digs 5 := ![-9262800000000000,-9262800000000000,-9262800000000000,-9262800000000000,-9262800000000000]

def plan_k06_n05_006 : MidPlan 5 3 := (.node 0 3 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k06_n05_006 : ∀ i, ∑ j, z_k06_n05_006 i j = 120000 := by
  decide +kernel

theorem normalized_k06_n05_006 : normalized (scaleRows 120000 z_k06_n05_006) :=
  normalized_of_rows (by decide) rows_k06_n05_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n05_006 : a_k06_n05_006 = fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n05_006 : wideNumer (10^18) plan_k06_n05_006 120000 z_k06_n05_006 a_k06_n05_006 = some 46625589739536711937567782080240701440000000000000000000000 := by
  decide +kernel

theorem chopped_k06_n05_006 : Chopped (scaleRows 120000 z_k06_n05_006) (scaleVec 720000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_006 i))) ((46625589739536711937567782080240701440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 720000000000000) := by
  rw [←height_k06_n05_006]
  exact run_wide (by decide) (by decide) evaluate_k06_n05_006

theorem price_k06_n05_006 (hdet : (fullMatrix (scaleRows 120000 z_k06_n05_006)).det = (81131319027360000:ℤ) / (120000^5:ℤ)) :
    jac (scaleRows 120000 z_k06_n05_006) * (normVol 4 * ((46625589739536711937567782080240701440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 720000000000000)) ≤
      (11364259816:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n05_006 hdet (by decide +kernel)

theorem sheet_k06_n05_006 (hf : FiniteKK 6 4) {D_k06_n05_006 : Set (cube 4)} (hmeas : MeasurableSet D_k06_n05_006)
    (hasc : D_k06_n05_006 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k06_n05_006, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 120000 z_k06_n05_006)).det = (81131319027360000:ℤ) / (120000^5:ℤ)) :
    sheet 6 (shell (scaleRows 120000 z_k06_n05_006) ∩ D_k06_n05_006) ≤ (11364259816:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n05_006 120000 z_k06_n05_006 (fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_006 i)) = some 46625589739536711937567782080240701440000000000000000000000 := by
    rw [←height_k06_n05_006]
    exact evaluate_k06_n05_006
  have htracks : tracks 6 D_k06_n05_006 (scaleRows 120000 z_k06_n05_006) (scaleVec 720000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_006 i))) := by
    exact ExtD.family5_tracks (k := 6) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 120000) (Z := z_k06_n05_006) (D := D_k06_n05_006)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k06_n05_006 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 120000) (e := 720000000000000)
    (c := 46625589739536711937567782080240701440000000000000000000000) (A := fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_006 i)) (Z := z_k06_n05_006) (D := D_k06_n05_006) (t := plan_k06_n05_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n05_006 htracks
  exact hp.trans (price_k06_n05_006 hdet)

#print axioms rows_k06_n05_006

#print axioms normalized_k06_n05_006

#print axioms height_k06_n05_006

#print axioms evaluate_k06_n05_006

#print axioms chopped_k06_n05_006

#print axioms price_k06_n05_006

#print axioms sheet_k06_n05_006

def z_k06_n05_007 : intRows 5 := ![![23182,23182,23182,25227,25227],![20160,24960,24960,24960,24960],![19626,24960,24960,25227,25227],![22293,22293,24960,25227,25227],![22293,22293,24960,24960,25494]]

def a_k06_n05_007 : digs 5 := ![-9262800000000000,-9262800000000000,-9262800000000000,-9262800000000000,-9262800000000000]

def plan_k06_n05_007 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k06_n05_007 : ∀ i, ∑ j, z_k06_n05_007 i j = 120000 := by
  decide +kernel

theorem normalized_k06_n05_007 : normalized (scaleRows 120000 z_k06_n05_007) :=
  normalized_of_rows (by decide) rows_k06_n05_007

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n05_007 : a_k06_n05_007 = fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_007 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n05_007 : wideNumer (10^18) plan_k06_n05_007 120000 z_k06_n05_007 a_k06_n05_007 = some 46495720921610145751242788084175175680000000000000000000000 := by
  decide +kernel

theorem chopped_k06_n05_007 : Chopped (scaleRows 120000 z_k06_n05_007) (scaleVec 720000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_007 i))) ((46495720921610145751242788084175175680000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 720000000000000) := by
  rw [←height_k06_n05_007]
  exact run_wide (by decide) (by decide) evaluate_k06_n05_007

theorem price_k06_n05_007 (hdet : (fullMatrix (scaleRows 120000 z_k06_n05_007)).det = (-81131319027360000:ℤ) / (120000^5:ℤ)) :
    jac (scaleRows 120000 z_k06_n05_007) * (normVol 4 * ((46495720921610145751242788084175175680000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 720000000000000)) ≤
      (11332606319:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n05_007 hdet (by decide +kernel)

theorem sheet_k06_n05_007 (hf : FiniteKK 6 4) {D_k06_n05_007 : Set (cube 4)} (hmeas : MeasurableSet D_k06_n05_007)
    (hasc : D_k06_n05_007 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k06_n05_007, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 120000 z_k06_n05_007)).det = (-81131319027360000:ℤ) / (120000^5:ℤ)) :
    sheet 6 (shell (scaleRows 120000 z_k06_n05_007) ∩ D_k06_n05_007) ≤ (11332606319:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n05_007 120000 z_k06_n05_007 (fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_007 i)) = some 46495720921610145751242788084175175680000000000000000000000 := by
    rw [←height_k06_n05_007]
    exact evaluate_k06_n05_007
  have htracks : tracks 6 D_k06_n05_007 (scaleRows 120000 z_k06_n05_007) (scaleVec 720000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_007 i))) := by
    exact ExtD.family5_tracks (k := 6) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 120000) (Z := z_k06_n05_007) (D := D_k06_n05_007)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k06_n05_007 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 120000) (e := 720000000000000)
    (c := 46495720921610145751242788084175175680000000000000000000000) (A := fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_007 i)) (Z := z_k06_n05_007) (D := D_k06_n05_007) (t := plan_k06_n05_007)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n05_007 htracks
  exact hp.trans (price_k06_n05_007 hdet)

#print axioms rows_k06_n05_007

#print axioms normalized_k06_n05_007

#print axioms height_k06_n05_007

#print axioms evaluate_k06_n05_007

#print axioms chopped_k06_n05_007

#print axioms price_k06_n05_007

#print axioms sheet_k06_n05_007

def z_k06_n05_008 : intRows 5 := ![![23182,23182,23182,25227,25227],![20160,24960,24960,24960,24960],![22560,22560,24960,24960,24960],![22293,22293,24960,25227,25227],![22293,22293,24960,24960,25494]]

def a_k06_n05_008 : digs 5 := ![-9262800000000000,-9262800000000000,-9262800000000000,-9262800000000000,-9262800000000000]

def plan_k06_n05_008 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k06_n05_008 : ∀ i, ∑ j, z_k06_n05_008 i j = 120000 := by
  decide +kernel

theorem normalized_k06_n05_008 : normalized (scaleRows 120000 z_k06_n05_008) :=
  normalized_of_rows (by decide) rows_k06_n05_008

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n05_008 : a_k06_n05_008 = fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_008 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n05_008 : wideNumer (10^18) plan_k06_n05_008 120000 z_k06_n05_008 a_k06_n05_008 = some 45883925751058050034152213663777361920000000000000000000000 := by
  decide +kernel

theorem chopped_k06_n05_008 : Chopped (scaleRows 120000 z_k06_n05_008) (scaleVec 720000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_008 i))) ((45883925751058050034152213663777361920000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 720000000000000) := by
  rw [←height_k06_n05_008]
  exact run_wide (by decide) (by decide) evaluate_k06_n05_008

theorem price_k06_n05_008 (hdet : (fullMatrix (scaleRows 120000 z_k06_n05_008)).det = (73009060992000000:ℤ) / (120000^5:ℤ)) :
    jac (scaleRows 120000 z_k06_n05_008) * (normVol 4 * ((45883925751058050034152213663777361920000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 720000000000000)) ≤
      (10063883729:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n05_008 hdet (by decide +kernel)

theorem sheet_k06_n05_008 (hf : FiniteKK 6 4) {D_k06_n05_008 : Set (cube 4)} (hmeas : MeasurableSet D_k06_n05_008)
    (hasc : D_k06_n05_008 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k06_n05_008, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 120000 z_k06_n05_008)).det = (73009060992000000:ℤ) / (120000^5:ℤ)) :
    sheet 6 (shell (scaleRows 120000 z_k06_n05_008) ∩ D_k06_n05_008) ≤ (10063883729:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n05_008 120000 z_k06_n05_008 (fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_008 i)) = some 45883925751058050034152213663777361920000000000000000000000 := by
    rw [←height_k06_n05_008]
    exact evaluate_k06_n05_008
  have htracks : tracks 6 D_k06_n05_008 (scaleRows 120000 z_k06_n05_008) (scaleVec 720000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_008 i))) := by
    exact ExtD.family5_tracks (k := 6) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 120000) (Z := z_k06_n05_008) (D := D_k06_n05_008)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k06_n05_008 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 120000) (e := 720000000000000)
    (c := 45883925751058050034152213663777361920000000000000000000000) (A := fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_008 i)) (Z := z_k06_n05_008) (D := D_k06_n05_008) (t := plan_k06_n05_008)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n05_008 htracks
  exact hp.trans (price_k06_n05_008 hdet)

#print axioms rows_k06_n05_008

#print axioms normalized_k06_n05_008

#print axioms height_k06_n05_008

#print axioms evaluate_k06_n05_008

#print axioms chopped_k06_n05_008

#print axioms price_k06_n05_008

#print axioms sheet_k06_n05_008

def z_k06_n05_009 : intRows 5 := ![![23182,23182,23182,25227,25227],![20160,24960,24960,24960,24960],![19626,24960,24960,24960,25494],![22293,22293,24960,24960,25494],![23182,23182,23182,24960,25494]]

def a_k06_n05_009 : digs 5 := ![-9262800000000000,-9262800000000000,-9262800000000000,-9262800000000000,-9262800000000000]

def plan_k06_n05_009 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 4 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k06_n05_009 : ∀ i, ∑ j, z_k06_n05_009 i j = 120000 := by
  decide +kernel

theorem normalized_k06_n05_009 : normalized (scaleRows 120000 z_k06_n05_009) :=
  normalized_of_rows (by decide) rows_k06_n05_009

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n05_009 : a_k06_n05_009 = fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_009 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n05_009 : wideNumer (10^18) plan_k06_n05_009 120000 z_k06_n05_009 a_k06_n05_009 = some 46447528773488270140545054398370754560000000000000000000000 := by
  decide +kernel

theorem chopped_k06_n05_009 : Chopped (scaleRows 120000 z_k06_n05_009) (scaleVec 720000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_009 i))) ((46447528773488270140545054398370754560000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 720000000000000) := by
  rw [←height_k06_n05_009]
  exact run_wide (by decide) (by decide) evaluate_k06_n05_009

theorem price_k06_n05_009 (hdet : (fullMatrix (scaleRows 120000 z_k06_n05_009)).det = (-81131319027360000:ℤ) / (120000^5:ℤ)) :
    jac (scaleRows 120000 z_k06_n05_009) * (normVol 4 * ((46447528773488270140545054398370754560000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 720000000000000)) ≤
      (11320860235:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n05_009 hdet (by decide +kernel)

theorem sheet_k06_n05_009 (hf : FiniteKK 6 4) {D_k06_n05_009 : Set (cube 4)} (hmeas : MeasurableSet D_k06_n05_009)
    (hasc : D_k06_n05_009 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k06_n05_009, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 120000 z_k06_n05_009)).det = (-81131319027360000:ℤ) / (120000^5:ℤ)) :
    sheet 6 (shell (scaleRows 120000 z_k06_n05_009) ∩ D_k06_n05_009) ≤ (11320860235:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n05_009 120000 z_k06_n05_009 (fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_009 i)) = some 46447528773488270140545054398370754560000000000000000000000 := by
    rw [←height_k06_n05_009]
    exact evaluate_k06_n05_009
  have htracks : tracks 6 D_k06_n05_009 (scaleRows 120000 z_k06_n05_009) (scaleVec 720000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_009 i))) := by
    exact ExtD.family5_tracks (k := 6) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 120000) (Z := z_k06_n05_009) (D := D_k06_n05_009)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k06_n05_009 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 120000) (e := 720000000000000)
    (c := 46447528773488270140545054398370754560000000000000000000000) (A := fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_009 i)) (Z := z_k06_n05_009) (D := D_k06_n05_009) (t := plan_k06_n05_009)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n05_009 htracks
  exact hp.trans (price_k06_n05_009 hdet)

#print axioms rows_k06_n05_009

#print axioms normalized_k06_n05_009

#print axioms height_k06_n05_009

#print axioms evaluate_k06_n05_009

#print axioms chopped_k06_n05_009

#print axioms price_k06_n05_009

#print axioms sheet_k06_n05_009

def z_k06_n05_010 : intRows 5 := ![![23182,23182,23182,25227,25227],![20160,24960,24960,24960,24960],![22560,22560,24960,24960,24960],![22293,22293,24960,24960,25494],![23182,23182,23182,24960,25494]]

def a_k06_n05_010 : digs 5 := ![-9262800000000000,-9262800000000000,-9262800000000000,-9262800000000000,-9262800000000000]

def plan_k06_n05_010 : MidPlan 5 3 := (.node 1 4 (.node 0 3 (.node 3 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k06_n05_010 : ∀ i, ∑ j, z_k06_n05_010 i j = 120000 := by
  decide +kernel

theorem normalized_k06_n05_010 : normalized (scaleRows 120000 z_k06_n05_010) :=
  normalized_of_rows (by decide) rows_k06_n05_010

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n05_010 : a_k06_n05_010 = fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_010 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n05_010 : wideNumer (10^18) plan_k06_n05_010 120000 z_k06_n05_010 a_k06_n05_010 = some 45840014133758834839287671236582010880000000000000000000000 := by
  decide +kernel

theorem chopped_k06_n05_010 : Chopped (scaleRows 120000 z_k06_n05_010) (scaleVec 720000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_010 i))) ((45840014133758834839287671236582010880000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 720000000000000) := by
  rw [←height_k06_n05_010]
  exact run_wide (by decide) (by decide) evaluate_k06_n05_010

theorem price_k06_n05_010 (hdet : (fullMatrix (scaleRows 120000 z_k06_n05_010)).det = (73009060992000000:ℤ) / (120000^5:ℤ)) :
    jac (scaleRows 120000 z_k06_n05_010) * (normVol 4 * ((45840014133758834839287671236582010880000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 720000000000000)) ≤
      (10054252439:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n05_010 hdet (by decide +kernel)

theorem sheet_k06_n05_010 (hf : FiniteKK 6 4) {D_k06_n05_010 : Set (cube 4)} (hmeas : MeasurableSet D_k06_n05_010)
    (hasc : D_k06_n05_010 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k06_n05_010, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 120000 z_k06_n05_010)).det = (73009060992000000:ℤ) / (120000^5:ℤ)) :
    sheet 6 (shell (scaleRows 120000 z_k06_n05_010) ∩ D_k06_n05_010) ≤ (10054252439:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n05_010 120000 z_k06_n05_010 (fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_010 i)) = some 45840014133758834839287671236582010880000000000000000000000 := by
    rw [←height_k06_n05_010]
    exact evaluate_k06_n05_010
  have htracks : tracks 6 D_k06_n05_010 (scaleRows 120000 z_k06_n05_010) (scaleVec 720000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_010 i))) := by
    exact ExtD.family5_tracks (k := 6) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 120000) (Z := z_k06_n05_010) (D := D_k06_n05_010)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k06_n05_010 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 120000) (e := 720000000000000)
    (c := 45840014133758834839287671236582010880000000000000000000000) (A := fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_010 i)) (Z := z_k06_n05_010) (D := D_k06_n05_010) (t := plan_k06_n05_010)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n05_010 htracks
  exact hp.trans (price_k06_n05_010 hdet)

#print axioms rows_k06_n05_010

#print axioms normalized_k06_n05_010

#print axioms height_k06_n05_010

#print axioms evaluate_k06_n05_010

#print axioms chopped_k06_n05_010

#print axioms price_k06_n05_010

#print axioms sheet_k06_n05_010

def z_k06_n05_011 : intRows 5 := ![![23182,23182,23182,25227,25227],![20160,24960,24960,24960,24960],![22560,22560,24960,24960,24960],![23360,23360,23360,24960,24960],![23182,23182,23182,24960,25494]]

def a_k06_n05_011 : digs 5 := ![-9262800000000000,-9262800000000000,-9262800000000000,-9262800000000000,-9262800000000000]

def plan_k06_n05_011 : MidPlan 5 3 := (.node 1 4 (.node 2 4 (.node 0 1 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k06_n05_011 : ∀ i, ∑ j, z_k06_n05_011 i j = 120000 := by
  decide +kernel

theorem normalized_k06_n05_011 : normalized (scaleRows 120000 z_k06_n05_011) :=
  normalized_of_rows (by decide) rows_k06_n05_011

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n05_011 : a_k06_n05_011 = fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_011 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n05_011 : wideNumer (10^18) plan_k06_n05_011 120000 z_k06_n05_011 a_k06_n05_011 = some 45295694110609126381946184822007050240000000000000000000000 := by
  decide +kernel

theorem chopped_k06_n05_011 : Chopped (scaleRows 120000 z_k06_n05_011) (scaleVec 720000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_011 i))) ((45295694110609126381946184822007050240000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 720000000000000) := by
  rw [←height_k06_n05_011]
  exact run_wide (by decide) (by decide) evaluate_k06_n05_011

theorem price_k06_n05_011 (hdet : (fullMatrix (scaleRows 120000 z_k06_n05_011)).det = (-65699942400000000:ℤ) / (120000^5:ℤ)) :
    jac (scaleRows 120000 z_k06_n05_011) * (normVol 4 * ((45295694110609126381946184822007050240000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 720000000000000)) ≤
      (8940260790:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n05_011 hdet (by decide +kernel)

theorem sheet_k06_n05_011 (hf : FiniteKK 6 4) {D_k06_n05_011 : Set (cube 4)} (hmeas : MeasurableSet D_k06_n05_011)
    (hasc : D_k06_n05_011 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k06_n05_011, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 120000 z_k06_n05_011)).det = (-65699942400000000:ℤ) / (120000^5:ℤ)) :
    sheet 6 (shell (scaleRows 120000 z_k06_n05_011) ∩ D_k06_n05_011) ≤ (8940260790:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n05_011 120000 z_k06_n05_011 (fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_011 i)) = some 45295694110609126381946184822007050240000000000000000000000 := by
    rw [←height_k06_n05_011]
    exact evaluate_k06_n05_011
  have htracks : tracks 6 D_k06_n05_011 (scaleRows 120000 z_k06_n05_011) (scaleVec 720000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_011 i))) := by
    exact ExtD.family5_tracks (k := 6) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 120000) (Z := z_k06_n05_011) (D := D_k06_n05_011)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k06_n05_011 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 120000) (e := 720000000000000)
    (c := 45295694110609126381946184822007050240000000000000000000000) (A := fun i => ExtD.bitHeight 6 18290559 5 5 120000 (z_k06_n05_011 i)) (Z := z_k06_n05_011) (D := D_k06_n05_011) (t := plan_k06_n05_011)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n05_011 htracks
  exact hp.trans (price_k06_n05_011 hdet)

#print axioms rows_k06_n05_011

#print axioms normalized_k06_n05_011

#print axioms height_k06_n05_011

#print axioms evaluate_k06_n05_011

#print axioms chopped_k06_n05_011

#print axioms price_k06_n05_011

#print axioms sheet_k06_n05_011

def z_k06_n05_012 : intRows 5 := ![![232821,232821,232821,232821,268716],![223812,235824,235824,235824,268716],![229818,229818,235824,235824,268716],![231820,231820,231820,235824,268716],![231820,231820,231820,249600,254940]]

def a_k06_n05_012 : digs 5 := ![-92628000000000000,-92628000000000000,-92628000000000000,-92628000000000000,-92628000000000000]

def plan_k06_n05_012 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k06_n05_012 : ∀ i, ∑ j, z_k06_n05_012 i j = 1200000 := by
  decide +kernel

theorem normalized_k06_n05_012 : normalized (scaleRows 1200000 z_k06_n05_012) :=
  normalized_of_rows (by decide) rows_k06_n05_012

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n05_012 : a_k06_n05_012 = fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_012 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n05_012 : wideNumer (10^18) plan_k06_n05_012 1200000 z_k06_n05_012 a_k06_n05_012 = some 5261871845609301992523668069697773568000000000000000000000000 := by
  decide +kernel

theorem chopped_k06_n05_012 : Chopped (scaleRows 1200000 z_k06_n05_012) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_012 i))) ((5261871845609301992523668069697773568000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000) := by
  rw [←height_k06_n05_012]
  exact run_wide (by decide) (by decide) evaluate_k06_n05_012

theorem price_k06_n05_012 (hdet : (fullMatrix (scaleRows 1200000 z_k06_n05_012)).det = (-1193820711129446400000:ℤ) / (1200000^5:ℤ)) :
    jac (scaleRows 1200000 z_k06_n05_012) * (normVol 4 * ((5261871845609301992523668069697773568000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000)) ≤
      (1887155361:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n05_012 hdet (by decide +kernel)

theorem sheet_k06_n05_012 (hf : FiniteKK 6 4) {D_k06_n05_012 : Set (cube 4)} (hmeas : MeasurableSet D_k06_n05_012)
    (hasc : D_k06_n05_012 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k06_n05_012, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 1200000 z_k06_n05_012)).det = (-1193820711129446400000:ℤ) / (1200000^5:ℤ)) :
    sheet 6 (shell (scaleRows 1200000 z_k06_n05_012) ∩ D_k06_n05_012) ≤ (1887155361:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n05_012 1200000 z_k06_n05_012 (fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_012 i)) = some 5261871845609301992523668069697773568000000000000000000000000 := by
    rw [←height_k06_n05_012]
    exact evaluate_k06_n05_012
  have htracks : tracks 6 D_k06_n05_012 (scaleRows 1200000 z_k06_n05_012) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_012 i))) := by
    exact ExtD.family5_tracks (k := 6) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 1200000) (Z := z_k06_n05_012) (D := D_k06_n05_012)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k06_n05_012 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 1200000) (e := 7200000000000000)
    (c := 5261871845609301992523668069697773568000000000000000000000000) (A := fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_012 i)) (Z := z_k06_n05_012) (D := D_k06_n05_012) (t := plan_k06_n05_012)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n05_012 htracks
  exact hp.trans (price_k06_n05_012 hdet)

#print axioms rows_k06_n05_012

#print axioms normalized_k06_n05_012

#print axioms height_k06_n05_012

#print axioms evaluate_k06_n05_012

#print axioms chopped_k06_n05_012

#print axioms price_k06_n05_012

#print axioms sheet_k06_n05_012

def z_k06_n05_013 : intRows 5 := ![![232821,232821,232821,232821,268716],![223812,235824,235824,235824,268716],![229818,229818,235824,235824,268716],![222930,222930,249600,249600,254940],![231820,231820,231820,249600,254940]]

def a_k06_n05_013 : digs 5 := ![-92628000000000000,-92628000000000000,-92628000000000000,-92628000000000000,-92628000000000000]

def plan_k06_n05_013 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 1 4 (.node 0 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k06_n05_013 : ∀ i, ∑ j, z_k06_n05_013 i j = 1200000 := by
  decide +kernel

theorem normalized_k06_n05_013 : normalized (scaleRows 1200000 z_k06_n05_013) :=
  normalized_of_rows (by decide) rows_k06_n05_013

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n05_013 : a_k06_n05_013 = fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_013 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n05_013 : wideNumer (10^18) plan_k06_n05_013 1200000 z_k06_n05_013 a_k06_n05_013 = some 5110921196824153564220919484556316672000000000000000000000000 := by
  decide +kernel

theorem chopped_k06_n05_013 : Chopped (scaleRows 1200000 z_k06_n05_013) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_013 i))) ((5110921196824153564220919484556316672000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000) := by
  rw [←height_k06_n05_013]
  exact run_wide (by decide) (by decide) evaluate_k06_n05_013

theorem price_k06_n05_013 (hdet : (fullMatrix (scaleRows 1200000 z_k06_n05_013)).det = (5301231829141248000000:ℤ) / (1200000^5:ℤ)) :
    jac (scaleRows 1200000 z_k06_n05_013) * (normVol 4 * ((5110921196824153564220919484556316672000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000)) ≤
      (8139622454:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n05_013 hdet (by decide +kernel)

theorem sheet_k06_n05_013 (hf : FiniteKK 6 4) {D_k06_n05_013 : Set (cube 4)} (hmeas : MeasurableSet D_k06_n05_013)
    (hasc : D_k06_n05_013 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k06_n05_013, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 1200000 z_k06_n05_013)).det = (5301231829141248000000:ℤ) / (1200000^5:ℤ)) :
    sheet 6 (shell (scaleRows 1200000 z_k06_n05_013) ∩ D_k06_n05_013) ≤ (8139622454:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n05_013 1200000 z_k06_n05_013 (fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_013 i)) = some 5110921196824153564220919484556316672000000000000000000000000 := by
    rw [←height_k06_n05_013]
    exact evaluate_k06_n05_013
  have htracks : tracks 6 D_k06_n05_013 (scaleRows 1200000 z_k06_n05_013) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_013 i))) := by
    exact ExtD.family5_tracks (k := 6) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 1200000) (Z := z_k06_n05_013) (D := D_k06_n05_013)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k06_n05_013 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 1200000) (e := 7200000000000000)
    (c := 5110921196824153564220919484556316672000000000000000000000000) (A := fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_013 i)) (Z := z_k06_n05_013) (D := D_k06_n05_013) (t := plan_k06_n05_013)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n05_013 htracks
  exact hp.trans (price_k06_n05_013 hdet)

#print axioms rows_k06_n05_013

#print axioms normalized_k06_n05_013

#print axioms height_k06_n05_013

#print axioms evaluate_k06_n05_013

#print axioms chopped_k06_n05_013

#print axioms price_k06_n05_013

#print axioms sheet_k06_n05_013

def z_k06_n05_014 : intRows 5 := ![![232821,232821,232821,232821,268716],![223812,235824,235824,235824,268716],![196260,249600,249600,249600,254940],![222930,222930,249600,249600,254940],![231820,231820,231820,249600,254940]]

def a_k06_n05_014 : digs 5 := ![-92628000000000000,-92628000000000000,-92628000000000000,-92628000000000000,-92628000000000000]

def plan_k06_n05_014 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k06_n05_014 : ∀ i, ∑ j, z_k06_n05_014 i j = 1200000 := by
  decide +kernel

theorem normalized_k06_n05_014 : normalized (scaleRows 1200000 z_k06_n05_014) :=
  normalized_of_rows (by decide) rows_k06_n05_014

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n05_014 : a_k06_n05_014 = fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_014 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n05_014 : wideNumer (10^18) plan_k06_n05_014 1200000 z_k06_n05_014 a_k06_n05_014 = some 4974304073576256879703137538770696192000000000000000000000000 := by
  decide +kernel

theorem chopped_k06_n05_014 : Chopped (scaleRows 1200000 z_k06_n05_014) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_014 i))) ((4974304073576256879703137538770696192000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000) := by
  rw [←height_k06_n05_014]
  exact run_wide (by decide) (by decide) evaluate_k06_n05_014

theorem price_k06_n05_014 (hdet : (fullMatrix (scaleRows 1200000 z_k06_n05_014)).det = (-23540435045487360000000:ℤ) / (1200000^5:ℤ)) :
    jac (scaleRows 1200000 z_k06_n05_014) * (normVol 4 * ((4974304073576256879703137538770696192000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000)) ≤
      (35178319894:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n05_014 hdet (by decide +kernel)

theorem sheet_k06_n05_014 (hf : FiniteKK 6 4) {D_k06_n05_014 : Set (cube 4)} (hmeas : MeasurableSet D_k06_n05_014)
    (hasc : D_k06_n05_014 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k06_n05_014, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 1200000 z_k06_n05_014)).det = (-23540435045487360000000:ℤ) / (1200000^5:ℤ)) :
    sheet 6 (shell (scaleRows 1200000 z_k06_n05_014) ∩ D_k06_n05_014) ≤ (35178319894:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n05_014 1200000 z_k06_n05_014 (fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_014 i)) = some 4974304073576256879703137538770696192000000000000000000000000 := by
    rw [←height_k06_n05_014]
    exact evaluate_k06_n05_014
  have htracks : tracks 6 D_k06_n05_014 (scaleRows 1200000 z_k06_n05_014) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_014 i))) := by
    exact ExtD.family5_tracks (k := 6) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 1200000) (Z := z_k06_n05_014) (D := D_k06_n05_014)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k06_n05_014 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 1200000) (e := 7200000000000000)
    (c := 4974304073576256879703137538770696192000000000000000000000000) (A := fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_014 i)) (Z := z_k06_n05_014) (D := D_k06_n05_014) (t := plan_k06_n05_014)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n05_014 htracks
  exact hp.trans (price_k06_n05_014 hdet)

#print axioms rows_k06_n05_014

#print axioms normalized_k06_n05_014

#print axioms height_k06_n05_014

#print axioms evaluate_k06_n05_014

#print axioms chopped_k06_n05_014

#print axioms price_k06_n05_014

#print axioms sheet_k06_n05_014

def z_k06_n05_015 : intRows 5 := ![![232821,232821,232821,232821,268716],![201600,249600,249600,249600,249600],![196260,249600,249600,249600,254940],![222930,222930,249600,249600,254940],![231820,231820,231820,249600,254940]]

def a_k06_n05_015 : digs 5 := ![-92628000000000000,-92628000000000000,-92628000000000000,-92628000000000000,-92628000000000000]

def plan_k06_n05_015 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k06_n05_015 : ∀ i, ∑ j, z_k06_n05_015 i j = 1200000 := by
  decide +kernel

theorem normalized_k06_n05_015 : normalized (scaleRows 1200000 z_k06_n05_015) :=
  normalized_of_rows (by decide) rows_k06_n05_015

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n05_015 : a_k06_n05_015 = fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_015 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n05_015 : wideNumer (10^18) plan_k06_n05_015 1200000 z_k06_n05_015 a_k06_n05_015 = some 4784613034644141251758296807489693696000000000000000000000000 := by
  decide +kernel

theorem chopped_k06_n05_015 : Chopped (scaleRows 1200000 z_k06_n05_015) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_015 i))) ((4784613034644141251758296807489693696000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000) := by
  rw [←height_k06_n05_015]
  exact run_wide (by decide) (by decide) evaluate_k06_n05_015

theorem price_k06_n05_015 (hdet : (fullMatrix (scaleRows 1200000 z_k06_n05_015)).det = (50985108687643200000000:ℤ) / (1200000^5:ℤ)) :
    jac (scaleRows 1200000 z_k06_n05_015) * (normVol 4 * ((4784613034644141251758296807489693696000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000)) ≤
      (73285566280:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n05_015 hdet (by decide +kernel)

theorem sheet_k06_n05_015 (hf : FiniteKK 6 4) {D_k06_n05_015 : Set (cube 4)} (hmeas : MeasurableSet D_k06_n05_015)
    (hasc : D_k06_n05_015 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k06_n05_015, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 1200000 z_k06_n05_015)).det = (50985108687643200000000:ℤ) / (1200000^5:ℤ)) :
    sheet 6 (shell (scaleRows 1200000 z_k06_n05_015) ∩ D_k06_n05_015) ≤ (73285566280:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n05_015 1200000 z_k06_n05_015 (fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_015 i)) = some 4784613034644141251758296807489693696000000000000000000000000 := by
    rw [←height_k06_n05_015]
    exact evaluate_k06_n05_015
  have htracks : tracks 6 D_k06_n05_015 (scaleRows 1200000 z_k06_n05_015) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_015 i))) := by
    exact ExtD.family5_tracks (k := 6) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 1200000) (Z := z_k06_n05_015) (D := D_k06_n05_015)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k06_n05_015 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 1200000) (e := 7200000000000000)
    (c := 4784613034644141251758296807489693696000000000000000000000000) (A := fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_015 i)) (Z := z_k06_n05_015) (D := D_k06_n05_015) (t := plan_k06_n05_015)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n05_015 htracks
  exact hp.trans (price_k06_n05_015 hdet)

#print axioms rows_k06_n05_015

#print axioms normalized_k06_n05_015

#print axioms height_k06_n05_015

#print axioms evaluate_k06_n05_015

#print axioms chopped_k06_n05_015

#print axioms price_k06_n05_015

#print axioms sheet_k06_n05_015

def z_k06_n05_016 : intRows 5 := ![![232821,232821,232821,232821,268716],![201600,249600,249600,249600,249600],![225600,225600,249600,249600,249600],![222930,222930,249600,249600,254940],![231820,231820,231820,249600,254940]]

def a_k06_n05_016 : digs 5 := ![-92628000000000000,-92628000000000000,-92628000000000000,-92628000000000000,-92628000000000000]

def plan_k06_n05_016 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k06_n05_016 : ∀ i, ∑ j, z_k06_n05_016 i j = 1200000 := by
  decide +kernel

theorem normalized_k06_n05_016 : normalized (scaleRows 1200000 z_k06_n05_016) :=
  normalized_of_rows (by decide) rows_k06_n05_016

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n05_016 : a_k06_n05_016 = fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_016 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n05_016 : wideNumer (10^18) plan_k06_n05_016 1200000 z_k06_n05_016 a_k06_n05_016 = some 4719616800816359505778580609689946112000000000000000000000000 := by
  decide +kernel

theorem chopped_k06_n05_016 : Chopped (scaleRows 1200000 z_k06_n05_016) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_016 i))) ((4719616800816359505778580609689946112000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000) := by
  rw [←height_k06_n05_016]
  exact run_wide (by decide) (by decide) evaluate_k06_n05_016

theorem price_k06_n05_016 (hdet : (fullMatrix (scaleRows 1200000 z_k06_n05_016)).det = (-45880862711040000000000:ℤ) / (1200000^5:ℤ)) :
    jac (scaleRows 1200000 z_k06_n05_016) * (normVol 4 * ((4719616800816359505778580609689946112000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000)) ≤
      (65052889757:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n05_016 hdet (by decide +kernel)

theorem sheet_k06_n05_016 (hf : FiniteKK 6 4) {D_k06_n05_016 : Set (cube 4)} (hmeas : MeasurableSet D_k06_n05_016)
    (hasc : D_k06_n05_016 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k06_n05_016, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 1200000 z_k06_n05_016)).det = (-45880862711040000000000:ℤ) / (1200000^5:ℤ)) :
    sheet 6 (shell (scaleRows 1200000 z_k06_n05_016) ∩ D_k06_n05_016) ≤ (65052889757:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n05_016 1200000 z_k06_n05_016 (fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_016 i)) = some 4719616800816359505778580609689946112000000000000000000000000 := by
    rw [←height_k06_n05_016]
    exact evaluate_k06_n05_016
  have htracks : tracks 6 D_k06_n05_016 (scaleRows 1200000 z_k06_n05_016) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_016 i))) := by
    exact ExtD.family5_tracks (k := 6) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 1200000) (Z := z_k06_n05_016) (D := D_k06_n05_016)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k06_n05_016 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 1200000) (e := 7200000000000000)
    (c := 4719616800816359505778580609689946112000000000000000000000000) (A := fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_016 i)) (Z := z_k06_n05_016) (D := D_k06_n05_016) (t := plan_k06_n05_016)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n05_016 htracks
  exact hp.trans (price_k06_n05_016 hdet)

#print axioms rows_k06_n05_016

#print axioms normalized_k06_n05_016

#print axioms height_k06_n05_016

#print axioms evaluate_k06_n05_016

#print axioms chopped_k06_n05_016

#print axioms price_k06_n05_016

#print axioms sheet_k06_n05_016

def z_k06_n05_017 : intRows 5 := ![![232821,232821,232821,232821,268716],![201600,249600,249600,249600,249600],![225600,225600,249600,249600,249600],![233600,233600,233600,249600,249600],![231820,231820,231820,249600,254940]]

def a_k06_n05_017 : digs 5 := ![-92628000000000000,-92628000000000000,-92628000000000000,-92628000000000000,-92628000000000000]

def plan_k06_n05_017 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k06_n05_017 : ∀ i, ∑ j, z_k06_n05_017 i j = 1200000 := by
  decide +kernel

theorem normalized_k06_n05_017 : normalized (scaleRows 1200000 z_k06_n05_017) :=
  normalized_of_rows (by decide) rows_k06_n05_017

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n05_017 : a_k06_n05_017 = fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_017 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n05_017 : wideNumer (10^18) plan_k06_n05_017 1200000 z_k06_n05_017 a_k06_n05_017 = some 4664688550203442805236571808942729216000000000000000000000000 := by
  decide +kernel

theorem chopped_k06_n05_017 : Chopped (scaleRows 1200000 z_k06_n05_017) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_017 i))) ((4664688550203442805236571808942729216000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000) := by
  rw [←height_k06_n05_017]
  exact run_wide (by decide) (by decide) evaluate_k06_n05_017

theorem price_k06_n05_017 (hdet : (fullMatrix (scaleRows 1200000 z_k06_n05_017)).det = (41287615488000000000000:ℤ) / (1200000^5:ℤ)) :
    jac (scaleRows 1200000 z_k06_n05_017) * (normVol 4 * ((4664688550203442805236571808942729216000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000)) ≤
      (57858974681:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n05_017 hdet (by decide +kernel)

theorem sheet_k06_n05_017 (hf : FiniteKK 6 4) {D_k06_n05_017 : Set (cube 4)} (hmeas : MeasurableSet D_k06_n05_017)
    (hasc : D_k06_n05_017 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k06_n05_017, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 1200000 z_k06_n05_017)).det = (41287615488000000000000:ℤ) / (1200000^5:ℤ)) :
    sheet 6 (shell (scaleRows 1200000 z_k06_n05_017) ∩ D_k06_n05_017) ≤ (57858974681:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n05_017 1200000 z_k06_n05_017 (fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_017 i)) = some 4664688550203442805236571808942729216000000000000000000000000 := by
    rw [←height_k06_n05_017]
    exact evaluate_k06_n05_017
  have htracks : tracks 6 D_k06_n05_017 (scaleRows 1200000 z_k06_n05_017) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_017 i))) := by
    exact ExtD.family5_tracks (k := 6) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 1200000) (Z := z_k06_n05_017) (D := D_k06_n05_017)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k06_n05_017 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 1200000) (e := 7200000000000000)
    (c := 4664688550203442805236571808942729216000000000000000000000000) (A := fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_017 i)) (Z := z_k06_n05_017) (D := D_k06_n05_017) (t := plan_k06_n05_017)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n05_017 htracks
  exact hp.trans (price_k06_n05_017 hdet)

#print axioms rows_k06_n05_017

#print axioms normalized_k06_n05_017

#print axioms height_k06_n05_017

#print axioms evaluate_k06_n05_017

#print axioms chopped_k06_n05_017

#print axioms price_k06_n05_017

#print axioms sheet_k06_n05_017

def z_k06_n05_018 : intRows 5 := ![![232821,232821,232821,232821,268716],![201600,249600,249600,249600,249600],![225600,225600,249600,249600,249600],![233600,233600,233600,249600,249600],![237600,237600,237600,237600,249600]]

def a_k06_n05_018 : digs 5 := ![-92628000000000000,-92628000000000000,-92628000000000000,-92628000000000000,-92628000000000000]

def plan_k06_n05_018 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k06_n05_018 : ∀ i, ∑ j, z_k06_n05_018 i j = 1200000 := by
  decide +kernel

theorem normalized_k06_n05_018 : normalized (scaleRows 1200000 z_k06_n05_018) :=
  normalized_of_rows (by decide) rows_k06_n05_018

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n05_018 : a_k06_n05_018 = fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_018 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n05_018 : wideNumer (10^18) plan_k06_n05_018 1200000 z_k06_n05_018 a_k06_n05_018 = some 4613946382145336209497282938568431616000000000000000000000000 := by
  decide +kernel

theorem chopped_k06_n05_018 : Chopped (scaleRows 1200000 z_k06_n05_018) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_018 i))) ((4613946382145336209497282938568431616000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000) := by
  rw [←height_k06_n05_018]
  exact run_wide (by decide) (by decide) evaluate_k06_n05_018

theorem price_k06_n05_018 (hdet : (fullMatrix (scaleRows 1200000 z_k06_n05_018)).det = (-105703833600000000000000:ℤ) / (1200000^5:ℤ)) :
    jac (scaleRows 1200000 z_k06_n05_018) * (normVol 4 * ((4613946382145336209497282938568431616000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000)) ≤
      (146518195445:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n05_018 hdet (by decide +kernel)

theorem sheet_k06_n05_018 (hf : FiniteKK 6 4) {D_k06_n05_018 : Set (cube 4)} (hmeas : MeasurableSet D_k06_n05_018)
    (hasc : D_k06_n05_018 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k06_n05_018, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 1200000 z_k06_n05_018)).det = (-105703833600000000000000:ℤ) / (1200000^5:ℤ)) :
    sheet 6 (shell (scaleRows 1200000 z_k06_n05_018) ∩ D_k06_n05_018) ≤ (146518195445:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n05_018 1200000 z_k06_n05_018 (fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_018 i)) = some 4613946382145336209497282938568431616000000000000000000000000 := by
    rw [←height_k06_n05_018]
    exact evaluate_k06_n05_018
  have htracks : tracks 6 D_k06_n05_018 (scaleRows 1200000 z_k06_n05_018) (scaleVec 7200000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_018 i))) := by
    exact ExtD.family5_tracks (k := 6) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 1200000) (Z := z_k06_n05_018) (D := D_k06_n05_018)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k06_n05_018 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 1200000) (e := 7200000000000000)
    (c := 4613946382145336209497282938568431616000000000000000000000000) (A := fun i => ExtD.bitHeight 6 18290559 5 5 1200000 (z_k06_n05_018 i)) (Z := z_k06_n05_018) (D := D_k06_n05_018) (t := plan_k06_n05_018)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n05_018 htracks
  exact hp.trans (price_k06_n05_018 hdet)

#print axioms rows_k06_n05_018

#print axioms normalized_k06_n05_018

#print axioms height_k06_n05_018

#print axioms evaluate_k06_n05_018

#print axioms chopped_k06_n05_018

#print axioms price_k06_n05_018

#print axioms sheet_k06_n05_018

def z_k06_n05_019 : intRows 5 := ![![300,300,300,300,300],![252,312,312,312,312],![282,282,312,312,312],![292,292,292,312,312],![297,297,297,297,312]]

def a_k06_n05_019 : digs 5 := ![-115785000000000,-115785000000000,-115785000000000,-115785000000000,-115785000000000]

def plan_k06_n05_019 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k06_n05_019 : ∀ i, ∑ j, z_k06_n05_019 i j = 1500 := by
  decide +kernel

theorem normalized_k06_n05_019 : normalized (scaleRows 1500 z_k06_n05_019) :=
  normalized_of_rows (by decide) rows_k06_n05_019

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n05_019 : a_k06_n05_019 = fun i => ExtD.bitHeight 6 18290559 5 5 1500 (z_k06_n05_019 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n05_019 : wideNumer (10^18) plan_k06_n05_019 1500 z_k06_n05_019 a_k06_n05_019 = some 6914805282489155069363054539783968000000000000000000000 := by
  decide +kernel

theorem chopped_k06_n05_019 : Chopped (scaleRows 1500 z_k06_n05_019) (scaleVec 9000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 1500 (z_k06_n05_019 i))) ((6914805282489155069363054539783968000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 9000000000000) := by
  rw [←height_k06_n05_019]
  exact run_wide (by decide) (by decide) evaluate_k06_n05_019

theorem price_k06_n05_019 (hdet : (fullMatrix (scaleRows 1500 z_k06_n05_019)).det = (162000000:ℤ) / (1500^5:ℤ)) :
    jac (scaleRows 1500 z_k06_n05_019) * (normVol 4 * ((6914805282489155069363054539783968000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 9000000000000)) ≤
      (70575369090:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n05_019 hdet (by decide +kernel)

theorem sheet_k06_n05_019 (hf : FiniteKK 6 4) {D_k06_n05_019 : Set (cube 4)} (hmeas : MeasurableSet D_k06_n05_019)
    (hasc : D_k06_n05_019 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k06_n05_019, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 1500 z_k06_n05_019)).det = (162000000:ℤ) / (1500^5:ℤ)) :
    sheet 6 (shell (scaleRows 1500 z_k06_n05_019) ∩ D_k06_n05_019) ≤ (70575369090:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n05_019 1500 z_k06_n05_019 (fun i => ExtD.bitHeight 6 18290559 5 5 1500 (z_k06_n05_019 i)) = some 6914805282489155069363054539783968000000000000000000000 := by
    rw [←height_k06_n05_019]
    exact evaluate_k06_n05_019
  have htracks : tracks 6 D_k06_n05_019 (scaleRows 1500 z_k06_n05_019) (scaleVec 9000000000000 (fun i => ExtD.bitHeight 6 18290559 5 5 1500 (z_k06_n05_019 i))) := by
    exact ExtD.family5_tracks (k := 6) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 1500) (Z := z_k06_n05_019) (D := D_k06_n05_019)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k06_n05_019 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 1500) (e := 9000000000000)
    (c := 6914805282489155069363054539783968000000000000000000000) (A := fun i => ExtD.bitHeight 6 18290559 5 5 1500 (z_k06_n05_019 i)) (Z := z_k06_n05_019) (D := D_k06_n05_019) (t := plan_k06_n05_019)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n05_019 htracks
  exact hp.trans (price_k06_n05_019 hdet)

#print axioms rows_k06_n05_019

#print axioms normalized_k06_n05_019

#print axioms height_k06_n05_019

#print axioms evaluate_k06_n05_019

#print axioms chopped_k06_n05_019

#print axioms price_k06_n05_019

#print axioms sheet_k06_n05_019

set_option maxRecDepth 16384 in
theorem units_k06_n05 : (570426049+175523281+1821960760+1718616721+1713600778+1521731738+11364259816+11332606319+10063883729+11320860235+10054252439+8940260790+1887155361+8139622454+35178319894+73285566280+65052889757+57858974681+146518195445+70575369090) = rate 6 3 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k06_n05
    (hdet_k06_n05_000 : (fullMatrix (scaleRows 1200000 z_k06_n05_000)).det = (346984474982745600000:ℤ) / (1200000^5:ℤ))
    (hdet_k06_n05_001 : (fullMatrix (scaleRows 40000 z_k06_n05_001)).det = (-5019379280000:ℤ) / (40000^5:ℤ))
    (hdet_k06_n05_002 : (fullMatrix (scaleRows 80000 z_k06_n05_002)).det = (1684706717440000:ℤ) / (80000^5:ℤ))
    (hdet_k06_n05_003 : (fullMatrix (scaleRows 80000 z_k06_n05_003)).det = (-1604396648960000:ℤ) / (80000^5:ℤ))
    (hdet_k06_n05_004 : (fullMatrix (scaleRows 80000 z_k06_n05_004)).det = (1604396648960000:ℤ) / (80000^5:ℤ))
    (hdet_k06_n05_005 : (fullMatrix (scaleRows 80000 z_k06_n05_005)).det = (-1443776512000000:ℤ) / (80000^5:ℤ))
    (hdet_k06_n05_006 : (fullMatrix (scaleRows 120000 z_k06_n05_006)).det = (81131319027360000:ℤ) / (120000^5:ℤ))
    (hdet_k06_n05_007 : (fullMatrix (scaleRows 120000 z_k06_n05_007)).det = (-81131319027360000:ℤ) / (120000^5:ℤ))
    (hdet_k06_n05_008 : (fullMatrix (scaleRows 120000 z_k06_n05_008)).det = (73009060992000000:ℤ) / (120000^5:ℤ))
    (hdet_k06_n05_009 : (fullMatrix (scaleRows 120000 z_k06_n05_009)).det = (-81131319027360000:ℤ) / (120000^5:ℤ))
    (hdet_k06_n05_010 : (fullMatrix (scaleRows 120000 z_k06_n05_010)).det = (73009060992000000:ℤ) / (120000^5:ℤ))
    (hdet_k06_n05_011 : (fullMatrix (scaleRows 120000 z_k06_n05_011)).det = (-65699942400000000:ℤ) / (120000^5:ℤ))
    (hdet_k06_n05_012 : (fullMatrix (scaleRows 1200000 z_k06_n05_012)).det = (-1193820711129446400000:ℤ) / (1200000^5:ℤ))
    (hdet_k06_n05_013 : (fullMatrix (scaleRows 1200000 z_k06_n05_013)).det = (5301231829141248000000:ℤ) / (1200000^5:ℤ))
    (hdet_k06_n05_014 : (fullMatrix (scaleRows 1200000 z_k06_n05_014)).det = (-23540435045487360000000:ℤ) / (1200000^5:ℤ))
    (hdet_k06_n05_015 : (fullMatrix (scaleRows 1200000 z_k06_n05_015)).det = (50985108687643200000000:ℤ) / (1200000^5:ℤ))
    (hdet_k06_n05_016 : (fullMatrix (scaleRows 1200000 z_k06_n05_016)).det = (-45880862711040000000000:ℤ) / (1200000^5:ℤ))
    (hdet_k06_n05_017 : (fullMatrix (scaleRows 1200000 z_k06_n05_017)).det = (41287615488000000000000:ℤ) / (1200000^5:ℤ))
    (hdet_k06_n05_018 : (fullMatrix (scaleRows 1200000 z_k06_n05_018)).det = (-105703833600000000000000:ℤ) / (1200000^5:ℤ))
    (hdet_k06_n05_019 : (fullMatrix (scaleRows 1500 z_k06_n05_019)).det = (162000000:ℤ) / (1500^5:ℤ)) :
    (jac (scaleRows 1200000 z_k06_n05_000) * (normVol 4 * ((5472188210923564770372538773270374400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000))+jac (scaleRows 40000 z_k06_n05_001) * (normVol 4 * ((5322401714931666050858071336014090240000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 240000000000000))+jac (scaleRows 80000 z_k06_n05_002) * (normVol 4 * ((21069179280888203485556487711679610880000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 480000000000000))+jac (scaleRows 80000 z_k06_n05_003) * (normVol 4 * ((20868930549589918387776249536356515840000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 480000000000000))+jac (scaleRows 80000 z_k06_n05_004) * (normVol 4 * ((20808022631091033863224881538467102720000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 480000000000000))+jac (scaleRows 80000 z_k06_n05_005) * (normVol 4 * ((20533880644649918014442841502462033920000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 480000000000000))+jac (scaleRows 120000 z_k06_n05_006) * (normVol 4 * ((46625589739536711937567782080240701440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 720000000000000))+jac (scaleRows 120000 z_k06_n05_007) * (normVol 4 * ((46495720921610145751242788084175175680000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 720000000000000))+jac (scaleRows 120000 z_k06_n05_008) * (normVol 4 * ((45883925751058050034152213663777361920000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 720000000000000))+jac (scaleRows 120000 z_k06_n05_009) * (normVol 4 * ((46447528773488270140545054398370754560000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 720000000000000))+jac (scaleRows 120000 z_k06_n05_010) * (normVol 4 * ((45840014133758834839287671236582010880000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 720000000000000))+jac (scaleRows 120000 z_k06_n05_011) * (normVol 4 * ((45295694110609126381946184822007050240000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 720000000000000))+jac (scaleRows 1200000 z_k06_n05_012) * (normVol 4 * ((5261871845609301992523668069697773568000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000))+jac (scaleRows 1200000 z_k06_n05_013) * (normVol 4 * ((5110921196824153564220919484556316672000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000))+jac (scaleRows 1200000 z_k06_n05_014) * (normVol 4 * ((4974304073576256879703137538770696192000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000))+jac (scaleRows 1200000 z_k06_n05_015) * (normVol 4 * ((4784613034644141251758296807489693696000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000))+jac (scaleRows 1200000 z_k06_n05_016) * (normVol 4 * ((4719616800816359505778580609689946112000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000))+jac (scaleRows 1200000 z_k06_n05_017) * (normVol 4 * ((4664688550203442805236571808942729216000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000))+jac (scaleRows 1200000 z_k06_n05_018) * (normVol 4 * ((4613946382145336209497282938568431616000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 7200000000000000))+jac (scaleRows 1500 z_k06_n05_019) * (normVol 4 * ((6914805282489155069363054539783968000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 9000000000000))) ≤ (rate 6 3:ℝ) / 10^14 := by
  calc
    _ ≤ ((570426049:ℝ) / 10^14+(175523281:ℝ) / 10^14+(1821960760:ℝ) / 10^14+(1718616721:ℝ) / 10^14+(1713600778:ℝ) / 10^14+(1521731738:ℝ) / 10^14+(11364259816:ℝ) / 10^14+(11332606319:ℝ) / 10^14+(10063883729:ℝ) / 10^14+(11320860235:ℝ) / 10^14+(10054252439:ℝ) / 10^14+(8940260790:ℝ) / 10^14+(1887155361:ℝ) / 10^14+(8139622454:ℝ) / 10^14+(35178319894:ℝ) / 10^14+(73285566280:ℝ) / 10^14+(65052889757:ℝ) / 10^14+(57858974681:ℝ) / 10^14+(146518195445:ℝ) / 10^14+(70575369090:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k06_n05_000 hdet_k06_n05_000) (price_k06_n05_001 hdet_k06_n05_001)) (price_k06_n05_002 hdet_k06_n05_002)) (price_k06_n05_003 hdet_k06_n05_003)) (price_k06_n05_004 hdet_k06_n05_004)) (price_k06_n05_005 hdet_k06_n05_005)) (price_k06_n05_006 hdet_k06_n05_006)) (price_k06_n05_007 hdet_k06_n05_007)) (price_k06_n05_008 hdet_k06_n05_008)) (price_k06_n05_009 hdet_k06_n05_009)) (price_k06_n05_010 hdet_k06_n05_010)) (price_k06_n05_011 hdet_k06_n05_011)) (price_k06_n05_012 hdet_k06_n05_012)) (price_k06_n05_013 hdet_k06_n05_013)) (price_k06_n05_014 hdet_k06_n05_014)) (price_k06_n05_015 hdet_k06_n05_015)) (price_k06_n05_016 hdet_k06_n05_016)) (price_k06_n05_017 hdet_k06_n05_017)) (price_k06_n05_018 hdet_k06_n05_018)) (price_k06_n05_019 hdet_k06_n05_019)
    _ = _ := by rw [←units_k06_n05]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k06_n05

#print axioms price_group_k06_n05

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k06_n05
    (hf : FiniteKK 6 4)
    {D_k06_n05_000 : Set (cube 4)}
    (hmeas_k06_n05_000 : MeasurableSet D_k06_n05_000)
    (hasc_k06_n05_000 : D_k06_n05_000 ⊆ ascending 4)
    (hgeom_k06_n05_000 : ∀ x ∈ D_k06_n05_000, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 4 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k06_n05_000 : (fullMatrix (scaleRows 1200000 z_k06_n05_000)).det = (346984474982745600000:ℤ) / (1200000^5:ℤ))
    {D_k06_n05_001 : Set (cube 4)}
    (hmeas_k06_n05_001 : MeasurableSet D_k06_n05_001)
    (hasc_k06_n05_001 : D_k06_n05_001 ⊆ ascending 4)
    (hgeom_k06_n05_001 : ∀ x ∈ D_k06_n05_001, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k06_n05_001 : (fullMatrix (scaleRows 40000 z_k06_n05_001)).det = (-5019379280000:ℤ) / (40000^5:ℤ))
    {D_k06_n05_002 : Set (cube 4)}
    (hmeas_k06_n05_002 : MeasurableSet D_k06_n05_002)
    (hasc_k06_n05_002 : D_k06_n05_002 ⊆ ascending 4)
    (hgeom_k06_n05_002 : ∀ x ∈ D_k06_n05_002, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k06_n05_002 : (fullMatrix (scaleRows 80000 z_k06_n05_002)).det = (1684706717440000:ℤ) / (80000^5:ℤ))
    {D_k06_n05_003 : Set (cube 4)}
    (hmeas_k06_n05_003 : MeasurableSet D_k06_n05_003)
    (hasc_k06_n05_003 : D_k06_n05_003 ⊆ ascending 4)
    (hgeom_k06_n05_003 : ∀ x ∈ D_k06_n05_003, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k06_n05_003 : (fullMatrix (scaleRows 80000 z_k06_n05_003)).det = (-1604396648960000:ℤ) / (80000^5:ℤ))
    {D_k06_n05_004 : Set (cube 4)}
    (hmeas_k06_n05_004 : MeasurableSet D_k06_n05_004)
    (hasc_k06_n05_004 : D_k06_n05_004 ⊆ ascending 4)
    (hgeom_k06_n05_004 : ∀ x ∈ D_k06_n05_004, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k06_n05_004 : (fullMatrix (scaleRows 80000 z_k06_n05_004)).det = (1604396648960000:ℤ) / (80000^5:ℤ))
    {D_k06_n05_005 : Set (cube 4)}
    (hmeas_k06_n05_005 : MeasurableSet D_k06_n05_005)
    (hasc_k06_n05_005 : D_k06_n05_005 ⊆ ascending 4)
    (hgeom_k06_n05_005 : ∀ x ∈ D_k06_n05_005, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k06_n05_005 : (fullMatrix (scaleRows 80000 z_k06_n05_005)).det = (-1443776512000000:ℤ) / (80000^5:ℤ))
    {D_k06_n05_006 : Set (cube 4)}
    (hmeas_k06_n05_006 : MeasurableSet D_k06_n05_006)
    (hasc_k06_n05_006 : D_k06_n05_006 ⊆ ascending 4)
    (hgeom_k06_n05_006 : ∀ x ∈ D_k06_n05_006, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k06_n05_006 : (fullMatrix (scaleRows 120000 z_k06_n05_006)).det = (81131319027360000:ℤ) / (120000^5:ℤ))
    {D_k06_n05_007 : Set (cube 4)}
    (hmeas_k06_n05_007 : MeasurableSet D_k06_n05_007)
    (hasc_k06_n05_007 : D_k06_n05_007 ⊆ ascending 4)
    (hgeom_k06_n05_007 : ∀ x ∈ D_k06_n05_007, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k06_n05_007 : (fullMatrix (scaleRows 120000 z_k06_n05_007)).det = (-81131319027360000:ℤ) / (120000^5:ℤ))
    {D_k06_n05_008 : Set (cube 4)}
    (hmeas_k06_n05_008 : MeasurableSet D_k06_n05_008)
    (hasc_k06_n05_008 : D_k06_n05_008 ⊆ ascending 4)
    (hgeom_k06_n05_008 : ∀ x ∈ D_k06_n05_008, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k06_n05_008 : (fullMatrix (scaleRows 120000 z_k06_n05_008)).det = (73009060992000000:ℤ) / (120000^5:ℤ))
    {D_k06_n05_009 : Set (cube 4)}
    (hmeas_k06_n05_009 : MeasurableSet D_k06_n05_009)
    (hasc_k06_n05_009 : D_k06_n05_009 ⊆ ascending 4)
    (hgeom_k06_n05_009 : ∀ x ∈ D_k06_n05_009, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k06_n05_009 : (fullMatrix (scaleRows 120000 z_k06_n05_009)).det = (-81131319027360000:ℤ) / (120000^5:ℤ))
    {D_k06_n05_010 : Set (cube 4)}
    (hmeas_k06_n05_010 : MeasurableSet D_k06_n05_010)
    (hasc_k06_n05_010 : D_k06_n05_010 ⊆ ascending 4)
    (hgeom_k06_n05_010 : ∀ x ∈ D_k06_n05_010, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k06_n05_010 : (fullMatrix (scaleRows 120000 z_k06_n05_010)).det = (73009060992000000:ℤ) / (120000^5:ℤ))
    {D_k06_n05_011 : Set (cube 4)}
    (hmeas_k06_n05_011 : MeasurableSet D_k06_n05_011)
    (hasc_k06_n05_011 : D_k06_n05_011 ⊆ ascending 4)
    (hgeom_k06_n05_011 : ∀ x ∈ D_k06_n05_011, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k06_n05_011 : (fullMatrix (scaleRows 120000 z_k06_n05_011)).det = (-65699942400000000:ℤ) / (120000^5:ℤ))
    {D_k06_n05_012 : Set (cube 4)}
    (hmeas_k06_n05_012 : MeasurableSet D_k06_n05_012)
    (hasc_k06_n05_012 : D_k06_n05_012 ⊆ ascending 4)
    (hgeom_k06_n05_012 : ∀ x ∈ D_k06_n05_012, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k06_n05_012 : (fullMatrix (scaleRows 1200000 z_k06_n05_012)).det = (-1193820711129446400000:ℤ) / (1200000^5:ℤ))
    {D_k06_n05_013 : Set (cube 4)}
    (hmeas_k06_n05_013 : MeasurableSet D_k06_n05_013)
    (hasc_k06_n05_013 : D_k06_n05_013 ⊆ ascending 4)
    (hgeom_k06_n05_013 : ∀ x ∈ D_k06_n05_013, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k06_n05_013 : (fullMatrix (scaleRows 1200000 z_k06_n05_013)).det = (5301231829141248000000:ℤ) / (1200000^5:ℤ))
    {D_k06_n05_014 : Set (cube 4)}
    (hmeas_k06_n05_014 : MeasurableSet D_k06_n05_014)
    (hasc_k06_n05_014 : D_k06_n05_014 ⊆ ascending 4)
    (hgeom_k06_n05_014 : ∀ x ∈ D_k06_n05_014, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k06_n05_014 : (fullMatrix (scaleRows 1200000 z_k06_n05_014)).det = (-23540435045487360000000:ℤ) / (1200000^5:ℤ))
    {D_k06_n05_015 : Set (cube 4)}
    (hmeas_k06_n05_015 : MeasurableSet D_k06_n05_015)
    (hasc_k06_n05_015 : D_k06_n05_015 ⊆ ascending 4)
    (hgeom_k06_n05_015 : ∀ x ∈ D_k06_n05_015, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k06_n05_015 : (fullMatrix (scaleRows 1200000 z_k06_n05_015)).det = (50985108687643200000000:ℤ) / (1200000^5:ℤ))
    {D_k06_n05_016 : Set (cube 4)}
    (hmeas_k06_n05_016 : MeasurableSet D_k06_n05_016)
    (hasc_k06_n05_016 : D_k06_n05_016 ⊆ ascending 4)
    (hgeom_k06_n05_016 : ∀ x ∈ D_k06_n05_016, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k06_n05_016 : (fullMatrix (scaleRows 1200000 z_k06_n05_016)).det = (-45880862711040000000000:ℤ) / (1200000^5:ℤ))
    {D_k06_n05_017 : Set (cube 4)}
    (hmeas_k06_n05_017 : MeasurableSet D_k06_n05_017)
    (hasc_k06_n05_017 : D_k06_n05_017 ⊆ ascending 4)
    (hgeom_k06_n05_017 : ∀ x ∈ D_k06_n05_017, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k06_n05_017 : (fullMatrix (scaleRows 1200000 z_k06_n05_017)).det = (41287615488000000000000:ℤ) / (1200000^5:ℤ))
    {D_k06_n05_018 : Set (cube 4)}
    (hmeas_k06_n05_018 : MeasurableSet D_k06_n05_018)
    (hasc_k06_n05_018 : D_k06_n05_018 ⊆ ascending 4)
    (hgeom_k06_n05_018 : ∀ x ∈ D_k06_n05_018, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k06_n05_018 : (fullMatrix (scaleRows 1200000 z_k06_n05_018)).det = (-105703833600000000000000:ℤ) / (1200000^5:ℤ))
    {D_k06_n05_019 : Set (cube 4)}
    (hmeas_k06_n05_019 : MeasurableSet D_k06_n05_019)
    (hasc_k06_n05_019 : D_k06_n05_019 ⊆ ascending 4)
    (hgeom_k06_n05_019 : ∀ x ∈ D_k06_n05_019, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 6) (finish x) 5 ∧ readsCut 6 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k06_n05_019 : (fullMatrix (scaleRows 1500 z_k06_n05_019)).det = (162000000:ℤ) / (1500^5:ℤ)) :
    (sheet 6 (shell (scaleRows 1200000 z_k06_n05_000) ∩ D_k06_n05_000)+sheet 6 (shell (scaleRows 40000 z_k06_n05_001) ∩ D_k06_n05_001)+sheet 6 (shell (scaleRows 80000 z_k06_n05_002) ∩ D_k06_n05_002)+sheet 6 (shell (scaleRows 80000 z_k06_n05_003) ∩ D_k06_n05_003)+sheet 6 (shell (scaleRows 80000 z_k06_n05_004) ∩ D_k06_n05_004)+sheet 6 (shell (scaleRows 80000 z_k06_n05_005) ∩ D_k06_n05_005)+sheet 6 (shell (scaleRows 120000 z_k06_n05_006) ∩ D_k06_n05_006)+sheet 6 (shell (scaleRows 120000 z_k06_n05_007) ∩ D_k06_n05_007)+sheet 6 (shell (scaleRows 120000 z_k06_n05_008) ∩ D_k06_n05_008)+sheet 6 (shell (scaleRows 120000 z_k06_n05_009) ∩ D_k06_n05_009)+sheet 6 (shell (scaleRows 120000 z_k06_n05_010) ∩ D_k06_n05_010)+sheet 6 (shell (scaleRows 120000 z_k06_n05_011) ∩ D_k06_n05_011)+sheet 6 (shell (scaleRows 1200000 z_k06_n05_012) ∩ D_k06_n05_012)+sheet 6 (shell (scaleRows 1200000 z_k06_n05_013) ∩ D_k06_n05_013)+sheet 6 (shell (scaleRows 1200000 z_k06_n05_014) ∩ D_k06_n05_014)+sheet 6 (shell (scaleRows 1200000 z_k06_n05_015) ∩ D_k06_n05_015)+sheet 6 (shell (scaleRows 1200000 z_k06_n05_016) ∩ D_k06_n05_016)+sheet 6 (shell (scaleRows 1200000 z_k06_n05_017) ∩ D_k06_n05_017)+sheet 6 (shell (scaleRows 1200000 z_k06_n05_018) ∩ D_k06_n05_018)+sheet 6 (shell (scaleRows 1500 z_k06_n05_019) ∩ D_k06_n05_019)) ≤ (rate 6 3:ℝ) / 10^14 := by
  calc
    _ ≤ ((570426049:ℝ) / 10^14+(175523281:ℝ) / 10^14+(1821960760:ℝ) / 10^14+(1718616721:ℝ) / 10^14+(1713600778:ℝ) / 10^14+(1521731738:ℝ) / 10^14+(11364259816:ℝ) / 10^14+(11332606319:ℝ) / 10^14+(10063883729:ℝ) / 10^14+(11320860235:ℝ) / 10^14+(10054252439:ℝ) / 10^14+(8940260790:ℝ) / 10^14+(1887155361:ℝ) / 10^14+(8139622454:ℝ) / 10^14+(35178319894:ℝ) / 10^14+(73285566280:ℝ) / 10^14+(65052889757:ℝ) / 10^14+(57858974681:ℝ) / 10^14+(146518195445:ℝ) / 10^14+(70575369090:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k06_n05_000 hf hmeas_k06_n05_000 hasc_k06_n05_000 hgeom_k06_n05_000 hdet_k06_n05_000) (sheet_k06_n05_001 hf hmeas_k06_n05_001 hasc_k06_n05_001 hgeom_k06_n05_001 hdet_k06_n05_001)) (sheet_k06_n05_002 hf hmeas_k06_n05_002 hasc_k06_n05_002 hgeom_k06_n05_002 hdet_k06_n05_002)) (sheet_k06_n05_003 hf hmeas_k06_n05_003 hasc_k06_n05_003 hgeom_k06_n05_003 hdet_k06_n05_003)) (sheet_k06_n05_004 hf hmeas_k06_n05_004 hasc_k06_n05_004 hgeom_k06_n05_004 hdet_k06_n05_004)) (sheet_k06_n05_005 hf hmeas_k06_n05_005 hasc_k06_n05_005 hgeom_k06_n05_005 hdet_k06_n05_005)) (sheet_k06_n05_006 hf hmeas_k06_n05_006 hasc_k06_n05_006 hgeom_k06_n05_006 hdet_k06_n05_006)) (sheet_k06_n05_007 hf hmeas_k06_n05_007 hasc_k06_n05_007 hgeom_k06_n05_007 hdet_k06_n05_007)) (sheet_k06_n05_008 hf hmeas_k06_n05_008 hasc_k06_n05_008 hgeom_k06_n05_008 hdet_k06_n05_008)) (sheet_k06_n05_009 hf hmeas_k06_n05_009 hasc_k06_n05_009 hgeom_k06_n05_009 hdet_k06_n05_009)) (sheet_k06_n05_010 hf hmeas_k06_n05_010 hasc_k06_n05_010 hgeom_k06_n05_010 hdet_k06_n05_010)) (sheet_k06_n05_011 hf hmeas_k06_n05_011 hasc_k06_n05_011 hgeom_k06_n05_011 hdet_k06_n05_011)) (sheet_k06_n05_012 hf hmeas_k06_n05_012 hasc_k06_n05_012 hgeom_k06_n05_012 hdet_k06_n05_012)) (sheet_k06_n05_013 hf hmeas_k06_n05_013 hasc_k06_n05_013 hgeom_k06_n05_013 hdet_k06_n05_013)) (sheet_k06_n05_014 hf hmeas_k06_n05_014 hasc_k06_n05_014 hgeom_k06_n05_014 hdet_k06_n05_014)) (sheet_k06_n05_015 hf hmeas_k06_n05_015 hasc_k06_n05_015 hgeom_k06_n05_015 hdet_k06_n05_015)) (sheet_k06_n05_016 hf hmeas_k06_n05_016 hasc_k06_n05_016 hgeom_k06_n05_016 hdet_k06_n05_016)) (sheet_k06_n05_017 hf hmeas_k06_n05_017 hasc_k06_n05_017 hgeom_k06_n05_017 hdet_k06_n05_017)) (sheet_k06_n05_018 hf hmeas_k06_n05_018 hasc_k06_n05_018 hgeom_k06_n05_018 hdet_k06_n05_018)) (sheet_k06_n05_019 hf hmeas_k06_n05_019 hasc_k06_n05_019 hgeom_k06_n05_019 hdet_k06_n05_019)
    _ = _ := by rw [←units_k06_n05]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k06_n05

end
end PrimeGap37.ExtM

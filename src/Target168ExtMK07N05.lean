import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k07_n05_000 : intRows 5 := ![![19272,19272,19272,19272,22912],![19459,19459,19459,19459,22164],![17776,20020,20020,20020,22164],![18898,18898,20020,20020,22164],![19272,19272,19272,20020,22164]]

def a_k07_n05_000 : digs 5 := ![-7326000000000000,-7326000000000000,-7326000000000000,-7326000000000000,-7326000000000000]

def plan_k07_n05_000 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k07_n05_000 : ∀ i, ∑ j, z_k07_n05_000 i j = 100000 := by
  decide +kernel

theorem normalized_k07_n05_000 : normalized (scaleRows 100000 z_k07_n05_000) :=
  normalized_of_rows (by decide) rows_k07_n05_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n05_000 : a_k07_n05_000 = fun i => ExtD.bitHeight 7 18290559 4 5 100000 (z_k07_n05_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n05_000 : wideNumer (10^18) plan_k07_n05_000 100000 z_k07_n05_000 a_k07_n05_000 = some 33593511875459796653499774105951744000000000000000000000000 := by
  decide +kernel

theorem chopped_k07_n05_000 : Chopped (scaleRows 100000 z_k07_n05_000) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 7 18290559 4 5 100000 (z_k07_n05_000 i))) ((33593511875459796653499774105951744000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k07_n05_000]
  exact run_wide (by decide) (by decide) evaluate_k07_n05_000

theorem price_k07_n05_000 (hdet : (fullMatrix (scaleRows 100000 z_k07_n05_000)).det = (35217531676800000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k07_n05_000) * (normVol 4 * ((33593511875459796653499774105951744000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (12735362851:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n05_000 hdet (by decide +kernel)

theorem sheet_k07_n05_000 (hf : FiniteKK 7 4) {D_k07_n05_000 : Set (cube 4)} (hmeas : MeasurableSet D_k07_n05_000)
    (hasc : D_k07_n05_000 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k07_n05_000, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 4 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k07_n05_000)).det = (35217531676800000:ℤ) / (100000^5:ℤ)) :
    sheet 7 (shell (scaleRows 100000 z_k07_n05_000) ∩ D_k07_n05_000) ≤ (12735362851:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n05_000 100000 z_k07_n05_000 (fun i => ExtD.bitHeight 7 18290559 4 5 100000 (z_k07_n05_000 i)) = some 33593511875459796653499774105951744000000000000000000000000 := by
    rw [←height_k07_n05_000]
    exact evaluate_k07_n05_000
  have htracks : tracks 7 D_k07_n05_000 (scaleRows 100000 z_k07_n05_000) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 7 18290559 4 5 100000 (z_k07_n05_000 i))) := by
    exact ExtD.family5_tracks (k := 7) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k07_n05_000) (D := D_k07_n05_000)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k07_n05_000 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 33593511875459796653499774105951744000000000000000000000000) (A := fun i => ExtD.bitHeight 7 18290559 4 5 100000 (z_k07_n05_000 i)) (Z := z_k07_n05_000) (D := D_k07_n05_000) (t := plan_k07_n05_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n05_000 htracks
  exact hp.trans (price_k07_n05_000 hdet)

#print axioms rows_k07_n05_000

#print axioms normalized_k07_n05_000

#print axioms height_k07_n05_000

#print axioms evaluate_k07_n05_000

#print axioms chopped_k07_n05_000

#print axioms price_k07_n05_000

#print axioms sheet_k07_n05_000

def z_k07_n05_001 : intRows 5 := ![![3908,5273,5273,5273,5273],![4200,5200,5200,5200,5200],![3981,5200,5273,5273,5273],![4054,5200,5200,5273,5273],![4054,5200,5200,5200,5346]]

def a_k07_n05_001 : digs 5 := ![-1831500000000000,-1831500000000000,-1831500000000000,-1831500000000000,-1831500000000000]

def plan_k07_n05_001 : MidPlan 5 3 := (.node 0 1 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k07_n05_001 : ∀ i, ∑ j, z_k07_n05_001 i j = 25000 := by
  decide +kernel

theorem normalized_k07_n05_001 : normalized (scaleRows 25000 z_k07_n05_001) :=
  normalized_of_rows (by decide) rows_k07_n05_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n05_001 : a_k07_n05_001 = fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n05_001 : wideNumer (10^18) plan_k07_n05_001 25000 z_k07_n05_001 a_k07_n05_001 = some 1912774555168230852664091887572288000000000000000000000000 := by
  decide +kernel

theorem chopped_k07_n05_001 : Chopped (scaleRows 25000 z_k07_n05_001) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_001 i))) ((1912774555168230852664091887572288000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000) := by
  rw [←height_k07_n05_001]
  exact run_wide (by decide) (by decide) evaluate_k07_n05_001

theorem price_k07_n05_001 (hdet : (fullMatrix (scaleRows 25000 z_k07_n05_001)).det = (-1419912050000:ℤ) / (25000^5:ℤ)) :
    jac (scaleRows 25000 z_k07_n05_001) * (normVol 4 * ((1912774555168230852664091887572288000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000)) ≤
      (479007344:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n05_001 hdet (by decide +kernel)

theorem sheet_k07_n05_001 (hf : FiniteKK 7 4) {D_k07_n05_001 : Set (cube 4)} (hmeas : MeasurableSet D_k07_n05_001)
    (hasc : D_k07_n05_001 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k07_n05_001, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 25000 z_k07_n05_001)).det = (-1419912050000:ℤ) / (25000^5:ℤ)) :
    sheet 7 (shell (scaleRows 25000 z_k07_n05_001) ∩ D_k07_n05_001) ≤ (479007344:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n05_001 25000 z_k07_n05_001 (fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_001 i)) = some 1912774555168230852664091887572288000000000000000000000000 := by
    rw [←height_k07_n05_001]
    exact evaluate_k07_n05_001
  have htracks : tracks 7 D_k07_n05_001 (scaleRows 25000 z_k07_n05_001) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_001 i))) := by
    exact ExtD.family5_tracks (k := 7) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 25000) (Z := z_k07_n05_001) (D := D_k07_n05_001)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k07_n05_001 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 25000) (e := 150000000000000)
    (c := 1912774555168230852664091887572288000000000000000000000000) (A := fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_001 i)) (Z := z_k07_n05_001) (D := D_k07_n05_001) (t := plan_k07_n05_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n05_001 htracks
  exact hp.trans (price_k07_n05_001 hdet)

#print axioms rows_k07_n05_001

#print axioms normalized_k07_n05_001

#print axioms height_k07_n05_001

#print axioms evaluate_k07_n05_001

#print axioms chopped_k07_n05_001

#print axioms price_k07_n05_001

#print axioms sheet_k07_n05_001

def z_k07_n05_002 : intRows 5 := ![![9181,9181,10546,10546,10546],![8400,10400,10400,10400,10400],![7962,10400,10546,10546,10546],![8108,10400,10400,10546,10546],![8108,10400,10400,10400,10692]]

def a_k07_n05_002 : digs 5 := ![-3663000000000000,-3663000000000000,-3663000000000000,-3663000000000000,-3663000000000000]

def plan_k07_n05_002 : MidPlan 5 3 := (.node 0 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 0 4 (.node 0 3 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k07_n05_002 : ∀ i, ∑ j, z_k07_n05_002 i j = 50000 := by
  decide +kernel

theorem normalized_k07_n05_002 : normalized (scaleRows 50000 z_k07_n05_002) :=
  normalized_of_rows (by decide) rows_k07_n05_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n05_002 : a_k07_n05_002 = fun i => ExtD.bitHeight 7 18290559 5 5 50000 (z_k07_n05_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n05_002 : wideNumer (10^18) plan_k07_n05_002 50000 z_k07_n05_002 a_k07_n05_002 = some 7554601634918229670824149685267456000000000000000000000000 := by
  decide +kernel

theorem chopped_k07_n05_002 : Chopped (scaleRows 50000 z_k07_n05_002) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 50000 (z_k07_n05_002 i))) ((7554601634918229670824149685267456000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k07_n05_002]
  exact run_wide (by decide) (by decide) evaluate_k07_n05_002

theorem price_k07_n05_002 (hdet : (fullMatrix (scaleRows 50000 z_k07_n05_002)).det = (379369378400000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k07_n05_002) * (normVol 4 * ((7554601634918229670824149685267456000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (3948942525:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n05_002 hdet (by decide +kernel)

theorem sheet_k07_n05_002 (hf : FiniteKK 7 4) {D_k07_n05_002 : Set (cube 4)} (hmeas : MeasurableSet D_k07_n05_002)
    (hasc : D_k07_n05_002 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k07_n05_002, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k07_n05_002)).det = (379369378400000:ℤ) / (50000^5:ℤ)) :
    sheet 7 (shell (scaleRows 50000 z_k07_n05_002) ∩ D_k07_n05_002) ≤ (3948942525:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n05_002 50000 z_k07_n05_002 (fun i => ExtD.bitHeight 7 18290559 5 5 50000 (z_k07_n05_002 i)) = some 7554601634918229670824149685267456000000000000000000000000 := by
    rw [←height_k07_n05_002]
    exact evaluate_k07_n05_002
  have htracks : tracks 7 D_k07_n05_002 (scaleRows 50000 z_k07_n05_002) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 50000 (z_k07_n05_002 i))) := by
    exact ExtD.family5_tracks (k := 7) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k07_n05_002) (D := D_k07_n05_002)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k07_n05_002 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 7554601634918229670824149685267456000000000000000000000000) (A := fun i => ExtD.bitHeight 7 18290559 5 5 50000 (z_k07_n05_002 i)) (Z := z_k07_n05_002) (D := D_k07_n05_002) (t := plan_k07_n05_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n05_002 htracks
  exact hp.trans (price_k07_n05_002 hdet)

#print axioms rows_k07_n05_002

#print axioms normalized_k07_n05_002

#print axioms height_k07_n05_002

#print axioms evaluate_k07_n05_002

#print axioms chopped_k07_n05_002

#print axioms price_k07_n05_002

#print axioms sheet_k07_n05_002

def z_k07_n05_003 : intRows 5 := ![![9181,9181,10546,10546,10546],![8400,10400,10400,10400,10400],![8108,10400,10400,10546,10546],![8108,10400,10400,10400,10692],![9254,9254,10400,10400,10692]]

def a_k07_n05_003 : digs 5 := ![-3663000000000000,-3663000000000000,-3663000000000000,-3663000000000000,-3663000000000000]

def plan_k07_n05_003 : MidPlan 5 3 := (.node 0 3 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 2 4 (.node 0 1 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k07_n05_003 : ∀ i, ∑ j, z_k07_n05_003 i j = 50000 := by
  decide +kernel

theorem normalized_k07_n05_003 : normalized (scaleRows 50000 z_k07_n05_003) :=
  normalized_of_rows (by decide) rows_k07_n05_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n05_003 : a_k07_n05_003 = fun i => ExtD.bitHeight 7 18290559 5 5 50000 (z_k07_n05_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n05_003 : wideNumer (10^18) plan_k07_n05_003 50000 z_k07_n05_003 a_k07_n05_003 = some 7466255286206677397681668140157056000000000000000000000000 := by
  decide +kernel

theorem chopped_k07_n05_003 : Chopped (scaleRows 50000 z_k07_n05_003) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 50000 (z_k07_n05_003 i))) ((7466255286206677397681668140157056000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k07_n05_003]
  exact run_wide (by decide) (by decide) evaluate_k07_n05_003

theorem price_k07_n05_003 (hdet : (fullMatrix (scaleRows 50000 z_k07_n05_003)).det = (-356650785600000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k07_n05_003) * (normVol 4 * ((7466255286206677397681668140157056000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (3669044607:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n05_003 hdet (by decide +kernel)

theorem sheet_k07_n05_003 (hf : FiniteKK 7 4) {D_k07_n05_003 : Set (cube 4)} (hmeas : MeasurableSet D_k07_n05_003)
    (hasc : D_k07_n05_003 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k07_n05_003, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k07_n05_003)).det = (-356650785600000:ℤ) / (50000^5:ℤ)) :
    sheet 7 (shell (scaleRows 50000 z_k07_n05_003) ∩ D_k07_n05_003) ≤ (3669044607:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n05_003 50000 z_k07_n05_003 (fun i => ExtD.bitHeight 7 18290559 5 5 50000 (z_k07_n05_003 i)) = some 7466255286206677397681668140157056000000000000000000000000 := by
    rw [←height_k07_n05_003]
    exact evaluate_k07_n05_003
  have htracks : tracks 7 D_k07_n05_003 (scaleRows 50000 z_k07_n05_003) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 50000 (z_k07_n05_003 i))) := by
    exact ExtD.family5_tracks (k := 7) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k07_n05_003) (D := D_k07_n05_003)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k07_n05_003 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 7466255286206677397681668140157056000000000000000000000000) (A := fun i => ExtD.bitHeight 7 18290559 5 5 50000 (z_k07_n05_003 i)) (Z := z_k07_n05_003) (D := D_k07_n05_003) (t := plan_k07_n05_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n05_003 htracks
  exact hp.trans (price_k07_n05_003 hdet)

#print axioms rows_k07_n05_003

#print axioms normalized_k07_n05_003

#print axioms height_k07_n05_003

#print axioms evaluate_k07_n05_003

#print axioms chopped_k07_n05_003

#print axioms price_k07_n05_003

#print axioms sheet_k07_n05_003

def z_k07_n05_004 : intRows 5 := ![![9181,9181,10546,10546,10546],![8400,10400,10400,10400,10400],![8108,10400,10400,10546,10546],![9254,9254,10400,10546,10546],![9254,9254,10400,10400,10692]]

def a_k07_n05_004 : digs 5 := ![-3663000000000000,-3663000000000000,-3663000000000000,-3663000000000000,-3663000000000000]

def plan_k07_n05_004 : MidPlan 5 3 := (.node 2 4 (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k07_n05_004 : ∀ i, ∑ j, z_k07_n05_004 i j = 50000 := by
  decide +kernel

theorem normalized_k07_n05_004 : normalized (scaleRows 50000 z_k07_n05_004) :=
  normalized_of_rows (by decide) rows_k07_n05_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n05_004 : a_k07_n05_004 = fun i => ExtD.bitHeight 7 18290559 5 5 50000 (z_k07_n05_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n05_004 : wideNumer (10^18) plan_k07_n05_004 50000 z_k07_n05_004 a_k07_n05_004 = some 7442307361175908297341049933623552000000000000000000000000 := by
  decide +kernel

theorem chopped_k07_n05_004 : Chopped (scaleRows 50000 z_k07_n05_004) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 50000 (z_k07_n05_004 i))) ((7442307361175908297341049933623552000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k07_n05_004]
  exact run_wide (by decide) (by decide) evaluate_k07_n05_004

theorem price_k07_n05_004 (hdet : (fullMatrix (scaleRows 50000 z_k07_n05_004)).det = (356650785600000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k07_n05_004) * (normVol 4 * ((7442307361175908297341049933623552000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (3657276190:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n05_004 hdet (by decide +kernel)

theorem sheet_k07_n05_004 (hf : FiniteKK 7 4) {D_k07_n05_004 : Set (cube 4)} (hmeas : MeasurableSet D_k07_n05_004)
    (hasc : D_k07_n05_004 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k07_n05_004, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k07_n05_004)).det = (356650785600000:ℤ) / (50000^5:ℤ)) :
    sheet 7 (shell (scaleRows 50000 z_k07_n05_004) ∩ D_k07_n05_004) ≤ (3657276190:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n05_004 50000 z_k07_n05_004 (fun i => ExtD.bitHeight 7 18290559 5 5 50000 (z_k07_n05_004 i)) = some 7442307361175908297341049933623552000000000000000000000000 := by
    rw [←height_k07_n05_004]
    exact evaluate_k07_n05_004
  have htracks : tracks 7 D_k07_n05_004 (scaleRows 50000 z_k07_n05_004) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 50000 (z_k07_n05_004 i))) := by
    exact ExtD.family5_tracks (k := 7) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k07_n05_004) (D := D_k07_n05_004)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k07_n05_004 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 7442307361175908297341049933623552000000000000000000000000) (A := fun i => ExtD.bitHeight 7 18290559 5 5 50000 (z_k07_n05_004 i)) (Z := z_k07_n05_004) (D := D_k07_n05_004) (t := plan_k07_n05_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n05_004 htracks
  exact hp.trans (price_k07_n05_004 hdet)

#print axioms rows_k07_n05_004

#print axioms normalized_k07_n05_004

#print axioms height_k07_n05_004

#print axioms evaluate_k07_n05_004

#print axioms chopped_k07_n05_004

#print axioms price_k07_n05_004

#print axioms sheet_k07_n05_004

def z_k07_n05_005 : intRows 5 := ![![9181,9181,10546,10546,10546],![8400,10400,10400,10400,10400],![9400,9400,10400,10400,10400],![9254,9254,10400,10546,10546],![9254,9254,10400,10400,10692]]

def a_k07_n05_005 : digs 5 := ![-3663000000000000,-3663000000000000,-3663000000000000,-3663000000000000,-3663000000000000]

def plan_k07_n05_005 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 4 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k07_n05_005 : ∀ i, ∑ j, z_k07_n05_005 i j = 50000 := by
  decide +kernel

theorem normalized_k07_n05_005 : normalized (scaleRows 50000 z_k07_n05_005) :=
  normalized_of_rows (by decide) rows_k07_n05_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n05_005 : a_k07_n05_005 = fun i => ExtD.bitHeight 7 18290559 5 5 50000 (z_k07_n05_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n05_005 : wideNumer (10^18) plan_k07_n05_005 50000 z_k07_n05_005 a_k07_n05_005 = some 7317503092827189944166578038678656000000000000000000000000 := by
  decide +kernel

theorem chopped_k07_n05_005 : Chopped (scaleRows 50000 z_k07_n05_005) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 50000 (z_k07_n05_005 i))) ((7317503092827189944166578038678656000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k07_n05_005]
  exact run_wide (by decide) (by decide) evaluate_k07_n05_005

theorem price_k07_n05_005 (hdet : (fullMatrix (scaleRows 50000 z_k07_n05_005)).det = (-311213600000000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k07_n05_005) * (normVol 4 * ((7317503092827189944166578038678656000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (3137823083:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n05_005 hdet (by decide +kernel)

theorem sheet_k07_n05_005 (hf : FiniteKK 7 4) {D_k07_n05_005 : Set (cube 4)} (hmeas : MeasurableSet D_k07_n05_005)
    (hasc : D_k07_n05_005 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k07_n05_005, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k07_n05_005)).det = (-311213600000000:ℤ) / (50000^5:ℤ)) :
    sheet 7 (shell (scaleRows 50000 z_k07_n05_005) ∩ D_k07_n05_005) ≤ (3137823083:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n05_005 50000 z_k07_n05_005 (fun i => ExtD.bitHeight 7 18290559 5 5 50000 (z_k07_n05_005 i)) = some 7317503092827189944166578038678656000000000000000000000000 := by
    rw [←height_k07_n05_005]
    exact evaluate_k07_n05_005
  have htracks : tracks 7 D_k07_n05_005 (scaleRows 50000 z_k07_n05_005) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 50000 (z_k07_n05_005 i))) := by
    exact ExtD.family5_tracks (k := 7) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k07_n05_005) (D := D_k07_n05_005)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k07_n05_005 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 7317503092827189944166578038678656000000000000000000000000) (A := fun i => ExtD.bitHeight 7 18290559 5 5 50000 (z_k07_n05_005 i)) (Z := z_k07_n05_005) (D := D_k07_n05_005) (t := plan_k07_n05_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n05_005 htracks
  exact hp.trans (price_k07_n05_005 hdet)

#print axioms rows_k07_n05_005

#print axioms normalized_k07_n05_005

#print axioms height_k07_n05_005

#print axioms evaluate_k07_n05_005

#print axioms chopped_k07_n05_005

#print axioms price_k07_n05_005

#print axioms sheet_k07_n05_005

def z_k07_n05_006 : intRows 5 := ![![4818,4818,4818,5273,5273],![4200,5200,5200,5200,5200],![4054,5200,5200,5273,5273],![4054,5200,5200,5200,5346],![4627,4627,5200,5200,5346]]

def a_k07_n05_006 : digs 5 := ![-1831500000000000,-1831500000000000,-1831500000000000,-1831500000000000,-1831500000000000]

def plan_k07_n05_006 : MidPlan 5 3 := (.node 0 3 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k07_n05_006 : ∀ i, ∑ j, z_k07_n05_006 i j = 25000 := by
  decide +kernel

theorem normalized_k07_n05_006 : normalized (scaleRows 25000 z_k07_n05_006) :=
  normalized_of_rows (by decide) rows_k07_n05_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n05_006 : a_k07_n05_006 = fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n05_006 : wideNumer (10^18) plan_k07_n05_006 25000 z_k07_n05_006 a_k07_n05_006 = some 1849763545993913360798310435338688000000000000000000000000 := by
  decide +kernel

theorem chopped_k07_n05_006 : Chopped (scaleRows 25000 z_k07_n05_006) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_006 i))) ((1849763545993913360798310435338688000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000) := by
  rw [←height_k07_n05_006]
  exact run_wide (by decide) (by decide) evaluate_k07_n05_006

theorem price_k07_n05_006 (hdet : (fullMatrix (scaleRows 25000 z_k07_n05_006)).det = (58322174700000:ℤ) / (25000^5:ℤ)) :
    jac (scaleRows 25000 z_k07_n05_006) * (normVol 4 * ((1849763545993913360798310435338688000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000)) ≤
      (19026848798:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n05_006 hdet (by decide +kernel)

theorem sheet_k07_n05_006 (hf : FiniteKK 7 4) {D_k07_n05_006 : Set (cube 4)} (hmeas : MeasurableSet D_k07_n05_006)
    (hasc : D_k07_n05_006 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k07_n05_006, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 25000 z_k07_n05_006)).det = (58322174700000:ℤ) / (25000^5:ℤ)) :
    sheet 7 (shell (scaleRows 25000 z_k07_n05_006) ∩ D_k07_n05_006) ≤ (19026848798:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n05_006 25000 z_k07_n05_006 (fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_006 i)) = some 1849763545993913360798310435338688000000000000000000000000 := by
    rw [←height_k07_n05_006]
    exact evaluate_k07_n05_006
  have htracks : tracks 7 D_k07_n05_006 (scaleRows 25000 z_k07_n05_006) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_006 i))) := by
    exact ExtD.family5_tracks (k := 7) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 25000) (Z := z_k07_n05_006) (D := D_k07_n05_006)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k07_n05_006 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 25000) (e := 150000000000000)
    (c := 1849763545993913360798310435338688000000000000000000000000) (A := fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_006 i)) (Z := z_k07_n05_006) (D := D_k07_n05_006) (t := plan_k07_n05_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n05_006 htracks
  exact hp.trans (price_k07_n05_006 hdet)

#print axioms rows_k07_n05_006

#print axioms normalized_k07_n05_006

#print axioms height_k07_n05_006

#print axioms evaluate_k07_n05_006

#print axioms chopped_k07_n05_006

#print axioms price_k07_n05_006

#print axioms sheet_k07_n05_006

def z_k07_n05_007 : intRows 5 := ![![4818,4818,4818,5273,5273],![4200,5200,5200,5200,5200],![4054,5200,5200,5273,5273],![4627,4627,5200,5273,5273],![4627,4627,5200,5200,5346]]

def a_k07_n05_007 : digs 5 := ![-1831500000000000,-1831500000000000,-1831500000000000,-1831500000000000,-1831500000000000]

def plan_k07_n05_007 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k07_n05_007 : ∀ i, ∑ j, z_k07_n05_007 i j = 25000 := by
  decide +kernel

theorem normalized_k07_n05_007 : normalized (scaleRows 25000 z_k07_n05_007) :=
  normalized_of_rows (by decide) rows_k07_n05_007

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n05_007 : a_k07_n05_007 = fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_007 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n05_007 : wideNumer (10^18) plan_k07_n05_007 25000 z_k07_n05_007 a_k07_n05_007 = some 1844171789692182083737482535183296000000000000000000000000 := by
  decide +kernel

theorem chopped_k07_n05_007 : Chopped (scaleRows 25000 z_k07_n05_007) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_007 i))) ((1844171789692182083737482535183296000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000) := by
  rw [←height_k07_n05_007]
  exact run_wide (by decide) (by decide) evaluate_k07_n05_007

theorem price_k07_n05_007 (hdet : (fullMatrix (scaleRows 25000 z_k07_n05_007)).det = (-58322174700000:ℤ) / (25000^5:ℤ)) :
    jac (scaleRows 25000 z_k07_n05_007) * (normVol 4 * ((1844171789692182083737482535183296000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000)) ≤
      (18969331446:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n05_007 hdet (by decide +kernel)

theorem sheet_k07_n05_007 (hf : FiniteKK 7 4) {D_k07_n05_007 : Set (cube 4)} (hmeas : MeasurableSet D_k07_n05_007)
    (hasc : D_k07_n05_007 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k07_n05_007, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 25000 z_k07_n05_007)).det = (-58322174700000:ℤ) / (25000^5:ℤ)) :
    sheet 7 (shell (scaleRows 25000 z_k07_n05_007) ∩ D_k07_n05_007) ≤ (18969331446:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n05_007 25000 z_k07_n05_007 (fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_007 i)) = some 1844171789692182083737482535183296000000000000000000000000 := by
    rw [←height_k07_n05_007]
    exact evaluate_k07_n05_007
  have htracks : tracks 7 D_k07_n05_007 (scaleRows 25000 z_k07_n05_007) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_007 i))) := by
    exact ExtD.family5_tracks (k := 7) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 25000) (Z := z_k07_n05_007) (D := D_k07_n05_007)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k07_n05_007 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 25000) (e := 150000000000000)
    (c := 1844171789692182083737482535183296000000000000000000000000) (A := fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_007 i)) (Z := z_k07_n05_007) (D := D_k07_n05_007) (t := plan_k07_n05_007)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n05_007 htracks
  exact hp.trans (price_k07_n05_007 hdet)

#print axioms rows_k07_n05_007

#print axioms normalized_k07_n05_007

#print axioms height_k07_n05_007

#print axioms evaluate_k07_n05_007

#print axioms chopped_k07_n05_007

#print axioms price_k07_n05_007

#print axioms sheet_k07_n05_007

def z_k07_n05_008 : intRows 5 := ![![4818,4818,4818,5273,5273],![4200,5200,5200,5200,5200],![4700,4700,5200,5200,5200],![4627,4627,5200,5273,5273],![4627,4627,5200,5200,5346]]

def a_k07_n05_008 : digs 5 := ![-1831500000000000,-1831500000000000,-1831500000000000,-1831500000000000,-1831500000000000]

def plan_k07_n05_008 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k07_n05_008 : ∀ i, ∑ j, z_k07_n05_008 i j = 25000 := by
  decide +kernel

theorem normalized_k07_n05_008 : normalized (scaleRows 25000 z_k07_n05_008) :=
  normalized_of_rows (by decide) rows_k07_n05_008

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n05_008 : a_k07_n05_008 = fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_008 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n05_008 : wideNumer (10^18) plan_k07_n05_008 25000 z_k07_n05_008 a_k07_n05_008 = some 1813250573889589152191914895175552000000000000000000000000 := by
  decide +kernel

theorem chopped_k07_n05_008 : Chopped (scaleRows 25000 z_k07_n05_008) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_008 i))) ((1813250573889589152191914895175552000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000) := by
  rw [←height_k07_n05_008]
  exact run_wide (by decide) (by decide) evaluate_k07_n05_008

theorem price_k07_n05_008 (hdet : (fullMatrix (scaleRows 25000 z_k07_n05_008)).det = (50891950000000:ℤ) / (25000^5:ℤ)) :
    jac (scaleRows 25000 z_k07_n05_008) * (normVol 4 * ((1813250573889589152191914895175552000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000)) ≤
      (16275107151:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n05_008 hdet (by decide +kernel)

theorem sheet_k07_n05_008 (hf : FiniteKK 7 4) {D_k07_n05_008 : Set (cube 4)} (hmeas : MeasurableSet D_k07_n05_008)
    (hasc : D_k07_n05_008 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k07_n05_008, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 25000 z_k07_n05_008)).det = (50891950000000:ℤ) / (25000^5:ℤ)) :
    sheet 7 (shell (scaleRows 25000 z_k07_n05_008) ∩ D_k07_n05_008) ≤ (16275107151:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n05_008 25000 z_k07_n05_008 (fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_008 i)) = some 1813250573889589152191914895175552000000000000000000000000 := by
    rw [←height_k07_n05_008]
    exact evaluate_k07_n05_008
  have htracks : tracks 7 D_k07_n05_008 (scaleRows 25000 z_k07_n05_008) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_008 i))) := by
    exact ExtD.family5_tracks (k := 7) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 25000) (Z := z_k07_n05_008) (D := D_k07_n05_008)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k07_n05_008 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 25000) (e := 150000000000000)
    (c := 1813250573889589152191914895175552000000000000000000000000) (A := fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_008 i)) (Z := z_k07_n05_008) (D := D_k07_n05_008) (t := plan_k07_n05_008)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n05_008 htracks
  exact hp.trans (price_k07_n05_008 hdet)

#print axioms rows_k07_n05_008

#print axioms normalized_k07_n05_008

#print axioms height_k07_n05_008

#print axioms evaluate_k07_n05_008

#print axioms chopped_k07_n05_008

#print axioms price_k07_n05_008

#print axioms sheet_k07_n05_008

def z_k07_n05_009 : intRows 5 := ![![4818,4818,4818,5273,5273],![4200,5200,5200,5200,5200],![4054,5200,5200,5200,5346],![4627,4627,5200,5200,5346],![4818,4818,4818,5200,5346]]

def a_k07_n05_009 : digs 5 := ![-1831500000000000,-1831500000000000,-1831500000000000,-1831500000000000,-1831500000000000]

def plan_k07_n05_009 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 4 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k07_n05_009 : ∀ i, ∑ j, z_k07_n05_009 i j = 25000 := by
  decide +kernel

theorem normalized_k07_n05_009 : normalized (scaleRows 25000 z_k07_n05_009) :=
  normalized_of_rows (by decide) rows_k07_n05_009

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n05_009 : a_k07_n05_009 = fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_009 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n05_009 : wideNumer (10^18) plan_k07_n05_009 25000 z_k07_n05_009 a_k07_n05_009 = some 1842189830347938034722814178611488000000000000000000000000 := by
  decide +kernel

theorem chopped_k07_n05_009 : Chopped (scaleRows 25000 z_k07_n05_009) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_009 i))) ((1842189830347938034722814178611488000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000) := by
  rw [←height_k07_n05_009]
  exact run_wide (by decide) (by decide) evaluate_k07_n05_009

theorem price_k07_n05_009 (hdet : (fullMatrix (scaleRows 25000 z_k07_n05_009)).det = (-58322174700000:ℤ) / (25000^5:ℤ)) :
    jac (scaleRows 25000 z_k07_n05_009) * (normVol 4 * ((1842189830347938034722814178611488000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000)) ≤
      (18948944818:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n05_009 hdet (by decide +kernel)

theorem sheet_k07_n05_009 (hf : FiniteKK 7 4) {D_k07_n05_009 : Set (cube 4)} (hmeas : MeasurableSet D_k07_n05_009)
    (hasc : D_k07_n05_009 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k07_n05_009, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 25000 z_k07_n05_009)).det = (-58322174700000:ℤ) / (25000^5:ℤ)) :
    sheet 7 (shell (scaleRows 25000 z_k07_n05_009) ∩ D_k07_n05_009) ≤ (18948944818:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n05_009 25000 z_k07_n05_009 (fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_009 i)) = some 1842189830347938034722814178611488000000000000000000000000 := by
    rw [←height_k07_n05_009]
    exact evaluate_k07_n05_009
  have htracks : tracks 7 D_k07_n05_009 (scaleRows 25000 z_k07_n05_009) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_009 i))) := by
    exact ExtD.family5_tracks (k := 7) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 25000) (Z := z_k07_n05_009) (D := D_k07_n05_009)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k07_n05_009 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 25000) (e := 150000000000000)
    (c := 1842189830347938034722814178611488000000000000000000000000) (A := fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_009 i)) (Z := z_k07_n05_009) (D := D_k07_n05_009) (t := plan_k07_n05_009)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n05_009 htracks
  exact hp.trans (price_k07_n05_009 hdet)

#print axioms rows_k07_n05_009

#print axioms normalized_k07_n05_009

#print axioms height_k07_n05_009

#print axioms evaluate_k07_n05_009

#print axioms chopped_k07_n05_009

#print axioms price_k07_n05_009

#print axioms sheet_k07_n05_009

def z_k07_n05_010 : intRows 5 := ![![4818,4818,4818,5273,5273],![4200,5200,5200,5200,5200],![4700,4700,5200,5200,5200],![4627,4627,5200,5200,5346],![4818,4818,4818,5200,5346]]

def a_k07_n05_010 : digs 5 := ![-1831500000000000,-1831500000000000,-1831500000000000,-1831500000000000,-1831500000000000]

def plan_k07_n05_010 : MidPlan 5 3 := (.node 1 4 (.node 0 3 (.node 3 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k07_n05_010 : ∀ i, ∑ j, z_k07_n05_010 i j = 25000 := by
  decide +kernel

theorem normalized_k07_n05_010 : normalized (scaleRows 25000 z_k07_n05_010) :=
  normalized_of_rows (by decide) rows_k07_n05_010

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n05_010 : a_k07_n05_010 = fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_010 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n05_010 : wideNumer (10^18) plan_k07_n05_010 25000 z_k07_n05_010 a_k07_n05_010 = some 1811409613232336674384637226352320000000000000000000000000 := by
  decide +kernel

theorem chopped_k07_n05_010 : Chopped (scaleRows 25000 z_k07_n05_010) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_010 i))) ((1811409613232336674384637226352320000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000) := by
  rw [←height_k07_n05_010]
  exact run_wide (by decide) (by decide) evaluate_k07_n05_010

theorem price_k07_n05_010 (hdet : (fullMatrix (scaleRows 25000 z_k07_n05_010)).det = (50891950000000:ℤ) / (25000^5:ℤ)) :
    jac (scaleRows 25000 z_k07_n05_010) * (normVol 4 * ((1811409613232336674384637226352320000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000)) ≤
      (16258583328:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n05_010 hdet (by decide +kernel)

theorem sheet_k07_n05_010 (hf : FiniteKK 7 4) {D_k07_n05_010 : Set (cube 4)} (hmeas : MeasurableSet D_k07_n05_010)
    (hasc : D_k07_n05_010 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k07_n05_010, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 25000 z_k07_n05_010)).det = (50891950000000:ℤ) / (25000^5:ℤ)) :
    sheet 7 (shell (scaleRows 25000 z_k07_n05_010) ∩ D_k07_n05_010) ≤ (16258583328:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n05_010 25000 z_k07_n05_010 (fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_010 i)) = some 1811409613232336674384637226352320000000000000000000000000 := by
    rw [←height_k07_n05_010]
    exact evaluate_k07_n05_010
  have htracks : tracks 7 D_k07_n05_010 (scaleRows 25000 z_k07_n05_010) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_010 i))) := by
    exact ExtD.family5_tracks (k := 7) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 25000) (Z := z_k07_n05_010) (D := D_k07_n05_010)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k07_n05_010 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 25000) (e := 150000000000000)
    (c := 1811409613232336674384637226352320000000000000000000000000) (A := fun i => ExtD.bitHeight 7 18290559 5 5 25000 (z_k07_n05_010 i)) (Z := z_k07_n05_010) (D := D_k07_n05_010) (t := plan_k07_n05_010)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n05_010 htracks
  exact hp.trans (price_k07_n05_010 hdet)

#print axioms rows_k07_n05_010

#print axioms normalized_k07_n05_010

#print axioms height_k07_n05_010

#print axioms evaluate_k07_n05_010

#print axioms chopped_k07_n05_010

#print axioms price_k07_n05_010

#print axioms sheet_k07_n05_010

def z_k07_n05_011 : intRows 5 := ![![14454,14454,14454,15819,15819],![12600,15600,15600,15600,15600],![14100,14100,15600,15600,15600],![14600,14600,14600,15600,15600],![14454,14454,14454,15600,16038]]

def a_k07_n05_011 : digs 5 := ![-5494500000000000,-5494500000000000,-5494500000000000,-5494500000000000,-5494500000000000]

def plan_k07_n05_011 : MidPlan 5 3 := (.node 1 4 (.node 2 4 (.node 0 1 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k07_n05_011 : ∀ i, ∑ j, z_k07_n05_011 i j = 75000 := by
  decide +kernel

theorem normalized_k07_n05_011 : normalized (scaleRows 75000 z_k07_n05_011) :=
  normalized_of_rows (by decide) rows_k07_n05_011

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n05_011 : a_k07_n05_011 = fun i => ExtD.bitHeight 7 18290559 5 5 75000 (z_k07_n05_011 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n05_011 : wideNumer (10^18) plan_k07_n05_011 75000 z_k07_n05_011 a_k07_n05_011 = some 16050944329592839310787359409391968000000000000000000000000 := by
  decide +kernel

theorem chopped_k07_n05_011 : Chopped (scaleRows 75000 z_k07_n05_011) (scaleVec 450000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 75000 (z_k07_n05_011 i))) ((16050944329592839310787359409391968000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 450000000000000) := by
  rw [←height_k07_n05_011]
  exact run_wide (by decide) (by decide) evaluate_k07_n05_011

theorem price_k07_n05_011 (hdet : (fullMatrix (scaleRows 75000 z_k07_n05_011)).det = (-10791225000000000:ℤ) / (75000^5:ℤ)) :
    jac (scaleRows 75000 z_k07_n05_011) * (normVol 4 * ((16050944329592839310787359409391968000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 450000000000000)) ≤
      (13968169432:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n05_011 hdet (by decide +kernel)

theorem sheet_k07_n05_011 (hf : FiniteKK 7 4) {D_k07_n05_011 : Set (cube 4)} (hmeas : MeasurableSet D_k07_n05_011)
    (hasc : D_k07_n05_011 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k07_n05_011, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 75000 z_k07_n05_011)).det = (-10791225000000000:ℤ) / (75000^5:ℤ)) :
    sheet 7 (shell (scaleRows 75000 z_k07_n05_011) ∩ D_k07_n05_011) ≤ (13968169432:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n05_011 75000 z_k07_n05_011 (fun i => ExtD.bitHeight 7 18290559 5 5 75000 (z_k07_n05_011 i)) = some 16050944329592839310787359409391968000000000000000000000000 := by
    rw [←height_k07_n05_011]
    exact evaluate_k07_n05_011
  have htracks : tracks 7 D_k07_n05_011 (scaleRows 75000 z_k07_n05_011) (scaleVec 450000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 75000 (z_k07_n05_011 i))) := by
    exact ExtD.family5_tracks (k := 7) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 75000) (Z := z_k07_n05_011) (D := D_k07_n05_011)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k07_n05_011 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 75000) (e := 450000000000000)
    (c := 16050944329592839310787359409391968000000000000000000000000) (A := fun i => ExtD.bitHeight 7 18290559 5 5 75000 (z_k07_n05_011 i)) (Z := z_k07_n05_011) (D := D_k07_n05_011) (t := plan_k07_n05_011)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n05_011 htracks
  exact hp.trans (price_k07_n05_011 hdet)

#print axioms rows_k07_n05_011

#print axioms normalized_k07_n05_011

#print axioms height_k07_n05_011

#print axioms evaluate_k07_n05_011

#print axioms chopped_k07_n05_011

#print axioms price_k07_n05_011

#print axioms sheet_k07_n05_011

def z_k07_n05_012 : intRows 5 := ![![19459,19459,19459,19459,22164],![17776,20020,20020,20020,22164],![18898,18898,20020,20020,22164],![19272,19272,19272,20020,22164],![19272,19272,19272,20800,21384]]

def a_k07_n05_012 : digs 5 := ![-7326000000000000,-7326000000000000,-7326000000000000,-7326000000000000,-7326000000000000]

def plan_k07_n05_012 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k07_n05_012 : ∀ i, ∑ j, z_k07_n05_012 i j = 100000 := by
  decide +kernel

theorem normalized_k07_n05_012 : normalized (scaleRows 100000 z_k07_n05_012) :=
  normalized_of_rows (by decide) rows_k07_n05_012

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n05_012 : a_k07_n05_012 = fun i => ExtD.bitHeight 7 18290559 5 5 100000 (z_k07_n05_012 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n05_012 : wideNumer (10^18) plan_k07_n05_012 100000 z_k07_n05_012 a_k07_n05_012 = some 32246043888741354896517200356162560000000000000000000000000 := by
  decide +kernel

theorem chopped_k07_n05_012 : Chopped (scaleRows 100000 z_k07_n05_012) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 100000 (z_k07_n05_012 i))) ((32246043888741354896517200356162560000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k07_n05_012]
  exact run_wide (by decide) (by decide) evaluate_k07_n05_012

theorem price_k07_n05_012 (hdet : (fullMatrix (scaleRows 100000 z_k07_n05_012)).det = (-36724164048000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k07_n05_012) * (normVol 4 * ((32246043888741354896517200356162560000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (12747509999:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n05_012 hdet (by decide +kernel)

theorem sheet_k07_n05_012 (hf : FiniteKK 7 4) {D_k07_n05_012 : Set (cube 4)} (hmeas : MeasurableSet D_k07_n05_012)
    (hasc : D_k07_n05_012 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k07_n05_012, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k07_n05_012)).det = (-36724164048000000:ℤ) / (100000^5:ℤ)) :
    sheet 7 (shell (scaleRows 100000 z_k07_n05_012) ∩ D_k07_n05_012) ≤ (12747509999:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n05_012 100000 z_k07_n05_012 (fun i => ExtD.bitHeight 7 18290559 5 5 100000 (z_k07_n05_012 i)) = some 32246043888741354896517200356162560000000000000000000000000 := by
    rw [←height_k07_n05_012]
    exact evaluate_k07_n05_012
  have htracks : tracks 7 D_k07_n05_012 (scaleRows 100000 z_k07_n05_012) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 100000 (z_k07_n05_012 i))) := by
    exact ExtD.family5_tracks (k := 7) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k07_n05_012) (D := D_k07_n05_012)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k07_n05_012 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 32246043888741354896517200356162560000000000000000000000000) (A := fun i => ExtD.bitHeight 7 18290559 5 5 100000 (z_k07_n05_012 i)) (Z := z_k07_n05_012) (D := D_k07_n05_012) (t := plan_k07_n05_012)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n05_012 htracks
  exact hp.trans (price_k07_n05_012 hdet)

#print axioms rows_k07_n05_012

#print axioms normalized_k07_n05_012

#print axioms height_k07_n05_012

#print axioms evaluate_k07_n05_012

#print axioms chopped_k07_n05_012

#print axioms price_k07_n05_012

#print axioms sheet_k07_n05_012

def z_k07_n05_013 : intRows 5 := ![![19459,19459,19459,19459,22164],![17776,20020,20020,20020,22164],![18898,18898,20020,20020,22164],![18508,18508,20800,20800,21384],![19272,19272,19272,20800,21384]]

def a_k07_n05_013 : digs 5 := ![-7326000000000000,-7326000000000000,-7326000000000000,-7326000000000000,-7326000000000000]

def plan_k07_n05_013 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 3 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 1 4 (.node 0 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k07_n05_013 : ∀ i, ∑ j, z_k07_n05_013 i j = 100000 := by
  decide +kernel

theorem normalized_k07_n05_013 : normalized (scaleRows 100000 z_k07_n05_013) :=
  normalized_of_rows (by decide) rows_k07_n05_013

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n05_013 : a_k07_n05_013 = fun i => ExtD.bitHeight 7 18290559 5 5 100000 (z_k07_n05_013 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n05_013 : wideNumer (10^18) plan_k07_n05_013 100000 z_k07_n05_013 a_k07_n05_013 = some 31631986227278003224573648149677568000000000000000000000000 := by
  decide +kernel

theorem chopped_k07_n05_013 : Chopped (scaleRows 100000 z_k07_n05_013) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 100000 (z_k07_n05_013 i))) ((31631986227278003224573648149677568000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k07_n05_013]
  exact run_wide (by decide) (by decide) evaluate_k07_n05_013

theorem price_k07_n05_013 (hdet : (fullMatrix (scaleRows 100000 z_k07_n05_013)).det = (75019415328000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k07_n05_013) * (normVol 4 * ((31631986227278003224573648149677568000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (25544484322:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n05_013 hdet (by decide +kernel)

theorem sheet_k07_n05_013 (hf : FiniteKK 7 4) {D_k07_n05_013 : Set (cube 4)} (hmeas : MeasurableSet D_k07_n05_013)
    (hasc : D_k07_n05_013 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k07_n05_013, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k07_n05_013)).det = (75019415328000000:ℤ) / (100000^5:ℤ)) :
    sheet 7 (shell (scaleRows 100000 z_k07_n05_013) ∩ D_k07_n05_013) ≤ (25544484322:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n05_013 100000 z_k07_n05_013 (fun i => ExtD.bitHeight 7 18290559 5 5 100000 (z_k07_n05_013 i)) = some 31631986227278003224573648149677568000000000000000000000000 := by
    rw [←height_k07_n05_013]
    exact evaluate_k07_n05_013
  have htracks : tracks 7 D_k07_n05_013 (scaleRows 100000 z_k07_n05_013) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 100000 (z_k07_n05_013 i))) := by
    exact ExtD.family5_tracks (k := 7) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k07_n05_013) (D := D_k07_n05_013)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k07_n05_013 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 31631986227278003224573648149677568000000000000000000000000) (A := fun i => ExtD.bitHeight 7 18290559 5 5 100000 (z_k07_n05_013 i)) (Z := z_k07_n05_013) (D := D_k07_n05_013) (t := plan_k07_n05_013)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n05_013 htracks
  exact hp.trans (price_k07_n05_013 hdet)

#print axioms rows_k07_n05_013

#print axioms normalized_k07_n05_013

#print axioms height_k07_n05_013

#print axioms evaluate_k07_n05_013

#print axioms chopped_k07_n05_013

#print axioms price_k07_n05_013

#print axioms sheet_k07_n05_013

def z_k07_n05_014 : intRows 5 := ![![19459,19459,19459,19459,22164],![17776,20020,20020,20020,22164],![16216,20800,20800,20800,21384],![18508,18508,20800,20800,21384],![19272,19272,19272,20800,21384]]

def a_k07_n05_014 : digs 5 := ![-7326000000000000,-7326000000000000,-7326000000000000,-7326000000000000,-7326000000000000]

def plan_k07_n05_014 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 3 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k07_n05_014 : ∀ i, ∑ j, z_k07_n05_014 i j = 100000 := by
  decide +kernel

theorem normalized_k07_n05_014 : normalized (scaleRows 100000 z_k07_n05_014) :=
  normalized_of_rows (by decide) rows_k07_n05_014

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n05_014 : a_k07_n05_014 = fun i => ExtD.bitHeight 7 18290559 5 5 100000 (z_k07_n05_014 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n05_014 : wideNumer (10^18) plan_k07_n05_014 100000 z_k07_n05_014 a_k07_n05_014 = some 31079787008751315899446535525611008000000000000000000000000 := by
  decide +kernel

theorem chopped_k07_n05_014 : Chopped (scaleRows 100000 z_k07_n05_014) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 100000 (z_k07_n05_014 i))) ((31079787008751315899446535525611008000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k07_n05_014]
  exact run_wide (by decide) (by decide) evaluate_k07_n05_014

theorem price_k07_n05_014 (hdet : (fullMatrix (scaleRows 100000 z_k07_n05_014)).det = (-153248217408000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k07_n05_014) * (normVol 4 * ((31079787008751315899446535525611008000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (51270844061:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n05_014 hdet (by decide +kernel)

theorem sheet_k07_n05_014 (hf : FiniteKK 7 4) {D_k07_n05_014 : Set (cube 4)} (hmeas : MeasurableSet D_k07_n05_014)
    (hasc : D_k07_n05_014 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k07_n05_014, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k07_n05_014)).det = (-153248217408000000:ℤ) / (100000^5:ℤ)) :
    sheet 7 (shell (scaleRows 100000 z_k07_n05_014) ∩ D_k07_n05_014) ≤ (51270844061:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n05_014 100000 z_k07_n05_014 (fun i => ExtD.bitHeight 7 18290559 5 5 100000 (z_k07_n05_014 i)) = some 31079787008751315899446535525611008000000000000000000000000 := by
    rw [←height_k07_n05_014]
    exact evaluate_k07_n05_014
  have htracks : tracks 7 D_k07_n05_014 (scaleRows 100000 z_k07_n05_014) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 100000 (z_k07_n05_014 i))) := by
    exact ExtD.family5_tracks (k := 7) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k07_n05_014) (D := D_k07_n05_014)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k07_n05_014 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 31079787008751315899446535525611008000000000000000000000000) (A := fun i => ExtD.bitHeight 7 18290559 5 5 100000 (z_k07_n05_014 i)) (Z := z_k07_n05_014) (D := D_k07_n05_014) (t := plan_k07_n05_014)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n05_014 htracks
  exact hp.trans (price_k07_n05_014 hdet)

#print axioms rows_k07_n05_014

#print axioms normalized_k07_n05_014

#print axioms height_k07_n05_014

#print axioms evaluate_k07_n05_014

#print axioms chopped_k07_n05_014

#print axioms price_k07_n05_014

#print axioms sheet_k07_n05_014

def z_k07_n05_015 : intRows 5 := ![![19459,19459,19459,19459,22164],![16800,20800,20800,20800,20800],![16216,20800,20800,20800,21384],![18508,18508,20800,20800,21384],![19272,19272,19272,20800,21384]]

def a_k07_n05_015 : digs 5 := ![-7326000000000000,-7326000000000000,-7326000000000000,-7326000000000000,-7326000000000000]

def plan_k07_n05_015 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k07_n05_015 : ∀ i, ∑ j, z_k07_n05_015 i j = 100000 := by
  decide +kernel

theorem normalized_k07_n05_015 : normalized (scaleRows 100000 z_k07_n05_015) :=
  normalized_of_rows (by decide) rows_k07_n05_015

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n05_015 : a_k07_n05_015 = fun i => ExtD.bitHeight 7 18290559 5 5 100000 (z_k07_n05_015 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n05_015 : wideNumer (10^18) plan_k07_n05_015 100000 z_k07_n05_015 a_k07_n05_015 = some 30065379227795503482191537799467520000000000000000000000000 := by
  decide +kernel

theorem chopped_k07_n05_015 : Chopped (scaleRows 100000 z_k07_n05_015) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 100000 (z_k07_n05_015 i))) ((30065379227795503482191537799467520000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k07_n05_015]
  exact run_wide (by decide) (by decide) evaluate_k07_n05_015

theorem price_k07_n05_015 (hdet : (fullMatrix (scaleRows 100000 z_k07_n05_015)).det = (274270812134400000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k07_n05_015) * (normVol 4 * ((30065379227795503482191537799467520000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (88765311298:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n05_015 hdet (by decide +kernel)

theorem sheet_k07_n05_015 (hf : FiniteKK 7 4) {D_k07_n05_015 : Set (cube 4)} (hmeas : MeasurableSet D_k07_n05_015)
    (hasc : D_k07_n05_015 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k07_n05_015, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k07_n05_015)).det = (274270812134400000:ℤ) / (100000^5:ℤ)) :
    sheet 7 (shell (scaleRows 100000 z_k07_n05_015) ∩ D_k07_n05_015) ≤ (88765311298:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n05_015 100000 z_k07_n05_015 (fun i => ExtD.bitHeight 7 18290559 5 5 100000 (z_k07_n05_015 i)) = some 30065379227795503482191537799467520000000000000000000000000 := by
    rw [←height_k07_n05_015]
    exact evaluate_k07_n05_015
  have htracks : tracks 7 D_k07_n05_015 (scaleRows 100000 z_k07_n05_015) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 100000 (z_k07_n05_015 i))) := by
    exact ExtD.family5_tracks (k := 7) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k07_n05_015) (D := D_k07_n05_015)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k07_n05_015 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 30065379227795503482191537799467520000000000000000000000000) (A := fun i => ExtD.bitHeight 7 18290559 5 5 100000 (z_k07_n05_015 i)) (Z := z_k07_n05_015) (D := D_k07_n05_015) (t := plan_k07_n05_015)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n05_015 htracks
  exact hp.trans (price_k07_n05_015 hdet)

#print axioms rows_k07_n05_015

#print axioms normalized_k07_n05_015

#print axioms height_k07_n05_015

#print axioms evaluate_k07_n05_015

#print axioms chopped_k07_n05_015

#print axioms price_k07_n05_015

#print axioms sheet_k07_n05_015

def z_k07_n05_016 : intRows 5 := ![![19459,19459,19459,19459,22164],![16800,20800,20800,20800,20800],![18800,18800,20800,20800,20800],![18508,18508,20800,20800,21384],![19272,19272,19272,20800,21384]]

def a_k07_n05_016 : digs 5 := ![-7326000000000000,-7326000000000000,-7326000000000000,-7326000000000000,-7326000000000000]

def plan_k07_n05_016 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k07_n05_016 : ∀ i, ∑ j, z_k07_n05_016 i j = 100000 := by
  decide +kernel

theorem normalized_k07_n05_016 : normalized (scaleRows 100000 z_k07_n05_016) :=
  normalized_of_rows (by decide) rows_k07_n05_016

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n05_016 : a_k07_n05_016 = fun i => ExtD.bitHeight 7 18290559 5 5 100000 (z_k07_n05_016 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n05_016 : wideNumer (10^18) plan_k07_n05_016 100000 z_k07_n05_016 a_k07_n05_016 = some 29553849049902532972910201315506176000000000000000000000000 := by
  decide +kernel

theorem chopped_k07_n05_016 : Chopped (scaleRows 100000 z_k07_n05_016) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 100000 (z_k07_n05_016 i))) ((29553849049902532972910201315506176000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k07_n05_016]
  exact run_wide (by decide) (by decide) evaluate_k07_n05_016

theorem price_k07_n05_016 (hdet : (fullMatrix (scaleRows 100000 z_k07_n05_016)).det = (-239328806400000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k07_n05_016) * (normVol 4 * ((29553849049902532972910201315506176000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (76138799949:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n05_016 hdet (by decide +kernel)

theorem sheet_k07_n05_016 (hf : FiniteKK 7 4) {D_k07_n05_016 : Set (cube 4)} (hmeas : MeasurableSet D_k07_n05_016)
    (hasc : D_k07_n05_016 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k07_n05_016, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k07_n05_016)).det = (-239328806400000000:ℤ) / (100000^5:ℤ)) :
    sheet 7 (shell (scaleRows 100000 z_k07_n05_016) ∩ D_k07_n05_016) ≤ (76138799949:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n05_016 100000 z_k07_n05_016 (fun i => ExtD.bitHeight 7 18290559 5 5 100000 (z_k07_n05_016 i)) = some 29553849049902532972910201315506176000000000000000000000000 := by
    rw [←height_k07_n05_016]
    exact evaluate_k07_n05_016
  have htracks : tracks 7 D_k07_n05_016 (scaleRows 100000 z_k07_n05_016) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 100000 (z_k07_n05_016 i))) := by
    exact ExtD.family5_tracks (k := 7) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k07_n05_016) (D := D_k07_n05_016)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k07_n05_016 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 29553849049902532972910201315506176000000000000000000000000) (A := fun i => ExtD.bitHeight 7 18290559 5 5 100000 (z_k07_n05_016 i)) (Z := z_k07_n05_016) (D := D_k07_n05_016) (t := plan_k07_n05_016)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n05_016 htracks
  exact hp.trans (price_k07_n05_016 hdet)

#print axioms rows_k07_n05_016

#print axioms normalized_k07_n05_016

#print axioms height_k07_n05_016

#print axioms evaluate_k07_n05_016

#print axioms chopped_k07_n05_016

#print axioms price_k07_n05_016

#print axioms sheet_k07_n05_016

def z_k07_n05_017 : intRows 5 := ![![58377,58377,58377,58377,66492],![50400,62400,62400,62400,62400],![56400,56400,62400,62400,62400],![58400,58400,58400,62400,62400],![57816,57816,57816,62400,64152]]

def a_k07_n05_017 : digs 5 := ![-21978000000000000,-21978000000000000,-21978000000000000,-21978000000000000,-21978000000000000]

def plan_k07_n05_017 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k07_n05_017 : ∀ i, ∑ j, z_k07_n05_017 i j = 300000 := by
  decide +kernel

theorem normalized_k07_n05_017 : normalized (scaleRows 300000 z_k07_n05_017) :=
  normalized_of_rows (by decide) rows_k07_n05_017

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n05_017 : a_k07_n05_017 = fun i => ExtD.bitHeight 7 18290559 5 5 300000 (z_k07_n05_017 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n05_017 : wideNumer (10^18) plan_k07_n05_017 300000 z_k07_n05_017 a_k07_n05_017 = some 261912817300936125700593982586916864000000000000000000000000 := by
  decide +kernel

theorem chopped_k07_n05_017 : Chopped (scaleRows 300000 z_k07_n05_017) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 300000 (z_k07_n05_017 i))) ((261912817300936125700593982586916864000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k07_n05_017]
  exact run_wide (by decide) (by decide) evaluate_k07_n05_017

theorem price_k07_n05_017 (hdet : (fullMatrix (scaleRows 300000 z_k07_n05_017)).det = (50747731200000000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k07_n05_017) * (normVol 4 * ((261912817300936125700593982586916864000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (65421666341:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n05_017 hdet (by decide +kernel)

theorem sheet_k07_n05_017 (hf : FiniteKK 7 4) {D_k07_n05_017 : Set (cube 4)} (hmeas : MeasurableSet D_k07_n05_017)
    (hasc : D_k07_n05_017 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k07_n05_017, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k07_n05_017)).det = (50747731200000000000:ℤ) / (300000^5:ℤ)) :
    sheet 7 (shell (scaleRows 300000 z_k07_n05_017) ∩ D_k07_n05_017) ≤ (65421666341:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n05_017 300000 z_k07_n05_017 (fun i => ExtD.bitHeight 7 18290559 5 5 300000 (z_k07_n05_017 i)) = some 261912817300936125700593982586916864000000000000000000000000 := by
    rw [←height_k07_n05_017]
    exact evaluate_k07_n05_017
  have htracks : tracks 7 D_k07_n05_017 (scaleRows 300000 z_k07_n05_017) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 300000 (z_k07_n05_017 i))) := by
    exact ExtD.family5_tracks (k := 7) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k07_n05_017) (D := D_k07_n05_017)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k07_n05_017 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 261912817300936125700593982586916864000000000000000000000000) (A := fun i => ExtD.bitHeight 7 18290559 5 5 300000 (z_k07_n05_017 i)) (Z := z_k07_n05_017) (D := D_k07_n05_017) (t := plan_k07_n05_017)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n05_017 htracks
  exact hp.trans (price_k07_n05_017 hdet)

#print axioms rows_k07_n05_017

#print axioms normalized_k07_n05_017

#print axioms height_k07_n05_017

#print axioms evaluate_k07_n05_017

#print axioms chopped_k07_n05_017

#print axioms price_k07_n05_017

#print axioms sheet_k07_n05_017

def z_k07_n05_018 : intRows 5 := ![![58377,58377,58377,58377,66492],![50400,62400,62400,62400,62400],![56400,56400,62400,62400,62400],![58400,58400,58400,62400,62400],![59400,59400,59400,59400,62400]]

def a_k07_n05_018 : digs 5 := ![-21978000000000000,-21978000000000000,-21978000000000000,-21978000000000000,-21978000000000000]

def plan_k07_n05_018 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k07_n05_018 : ∀ i, ∑ j, z_k07_n05_018 i j = 300000 := by
  decide +kernel

theorem normalized_k07_n05_018 : normalized (scaleRows 300000 z_k07_n05_018) :=
  normalized_of_rows (by decide) rows_k07_n05_018

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n05_018 : a_k07_n05_018 = fun i => ExtD.bitHeight 7 18290559 5 5 300000 (z_k07_n05_018 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n05_018 : wideNumer (10^18) plan_k07_n05_018 300000 z_k07_n05_018 a_k07_n05_018 = some 258116108319268931232459032324253696000000000000000000000000 := by
  decide +kernel

theorem chopped_k07_n05_018 : Chopped (scaleRows 300000 z_k07_n05_018) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 300000 (z_k07_n05_018 i))) ((258116108319268931232459032324253696000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k07_n05_018]
  exact run_wide (by decide) (by decide) evaluate_k07_n05_018

theorem price_k07_n05_018 (hdet : (fullMatrix (scaleRows 300000 z_k07_n05_018)).det = (-88387200000000000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k07_n05_018) * (normVol 4 * ((258116108319268931232459032324253696000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (112293004903:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n05_018 hdet (by decide +kernel)

theorem sheet_k07_n05_018 (hf : FiniteKK 7 4) {D_k07_n05_018 : Set (cube 4)} (hmeas : MeasurableSet D_k07_n05_018)
    (hasc : D_k07_n05_018 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k07_n05_018, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k07_n05_018)).det = (-88387200000000000000:ℤ) / (300000^5:ℤ)) :
    sheet 7 (shell (scaleRows 300000 z_k07_n05_018) ∩ D_k07_n05_018) ≤ (112293004903:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n05_018 300000 z_k07_n05_018 (fun i => ExtD.bitHeight 7 18290559 5 5 300000 (z_k07_n05_018 i)) = some 258116108319268931232459032324253696000000000000000000000000 := by
    rw [←height_k07_n05_018]
    exact evaluate_k07_n05_018
  have htracks : tracks 7 D_k07_n05_018 (scaleRows 300000 z_k07_n05_018) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 300000 (z_k07_n05_018 i))) := by
    exact ExtD.family5_tracks (k := 7) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k07_n05_018) (D := D_k07_n05_018)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k07_n05_018 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 258116108319268931232459032324253696000000000000000000000000) (A := fun i => ExtD.bitHeight 7 18290559 5 5 300000 (z_k07_n05_018 i)) (Z := z_k07_n05_018) (D := D_k07_n05_018) (t := plan_k07_n05_018)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n05_018 htracks
  exact hp.trans (price_k07_n05_018 hdet)

#print axioms rows_k07_n05_018

#print axioms normalized_k07_n05_018

#print axioms height_k07_n05_018

#print axioms evaluate_k07_n05_018

#print axioms chopped_k07_n05_018

#print axioms price_k07_n05_018

#print axioms sheet_k07_n05_018

def z_k07_n05_019 : intRows 5 := ![![300,300,300,300,300],![252,312,312,312,312],![282,282,312,312,312],![292,292,292,312,312],![297,297,297,297,312]]

def a_k07_n05_019 : digs 5 := ![-109890000000000,-109890000000000,-109890000000000,-109890000000000,-109890000000000]

def plan_k07_n05_019 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k07_n05_019 : ∀ i, ∑ j, z_k07_n05_019 i j = 1500 := by
  decide +kernel

theorem normalized_k07_n05_019 : normalized (scaleRows 1500 z_k07_n05_019) :=
  normalized_of_rows (by decide) rows_k07_n05_019

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n05_019 : a_k07_n05_019 = fun i => ExtD.bitHeight 7 18290559 5 5 1500 (z_k07_n05_019 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n05_019 : wideNumer (10^18) plan_k07_n05_019 1500 z_k07_n05_019 a_k07_n05_019 = some 6228618077531442581034438374978688000000000000000000000 := by
  decide +kernel

theorem chopped_k07_n05_019 : Chopped (scaleRows 1500 z_k07_n05_019) (scaleVec 9000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 1500 (z_k07_n05_019 i))) ((6228618077531442581034438374978688000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 9000000000000) := by
  rw [←height_k07_n05_019]
  exact run_wide (by decide) (by decide) evaluate_k07_n05_019

theorem price_k07_n05_019 (hdet : (fullMatrix (scaleRows 1500 z_k07_n05_019)).det = (162000000:ℤ) / (1500^5:ℤ)) :
    jac (scaleRows 1500 z_k07_n05_019) * (normVol 4 * ((6228618077531442581034438374978688000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 9000000000000)) ≤
      (63571858033:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n05_019 hdet (by decide +kernel)

theorem sheet_k07_n05_019 (hf : FiniteKK 7 4) {D_k07_n05_019 : Set (cube 4)} (hmeas : MeasurableSet D_k07_n05_019)
    (hasc : D_k07_n05_019 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k07_n05_019, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 1500 z_k07_n05_019)).det = (162000000:ℤ) / (1500^5:ℤ)) :
    sheet 7 (shell (scaleRows 1500 z_k07_n05_019) ∩ D_k07_n05_019) ≤ (63571858033:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n05_019 1500 z_k07_n05_019 (fun i => ExtD.bitHeight 7 18290559 5 5 1500 (z_k07_n05_019 i)) = some 6228618077531442581034438374978688000000000000000000000 := by
    rw [←height_k07_n05_019]
    exact evaluate_k07_n05_019
  have htracks : tracks 7 D_k07_n05_019 (scaleRows 1500 z_k07_n05_019) (scaleVec 9000000000000 (fun i => ExtD.bitHeight 7 18290559 5 5 1500 (z_k07_n05_019 i))) := by
    exact ExtD.family5_tracks (k := 7) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 1500) (Z := z_k07_n05_019) (D := D_k07_n05_019)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k07_n05_019 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 1500) (e := 9000000000000)
    (c := 6228618077531442581034438374978688000000000000000000000) (A := fun i => ExtD.bitHeight 7 18290559 5 5 1500 (z_k07_n05_019 i)) (Z := z_k07_n05_019) (D := D_k07_n05_019) (t := plan_k07_n05_019)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n05_019 htracks
  exact hp.trans (price_k07_n05_019 hdet)

#print axioms rows_k07_n05_019

#print axioms normalized_k07_n05_019

#print axioms height_k07_n05_019

#print axioms evaluate_k07_n05_019

#print axioms chopped_k07_n05_019

#print axioms price_k07_n05_019

#print axioms sheet_k07_n05_019

set_option maxRecDepth 16384 in
theorem units_k07_n05 : (12735362851+479007344+3948942525+3669044607+3657276190+3137823083+19026848798+18969331446+16275107151+18948944818+16258583328+13968169432+12747509999+25544484322+51270844061+88765311298+76138799949+65421666341+112293004903+63571858033) = rate 7 3 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k07_n05
    (hdet_k07_n05_000 : (fullMatrix (scaleRows 100000 z_k07_n05_000)).det = (35217531676800000:ℤ) / (100000^5:ℤ))
    (hdet_k07_n05_001 : (fullMatrix (scaleRows 25000 z_k07_n05_001)).det = (-1419912050000:ℤ) / (25000^5:ℤ))
    (hdet_k07_n05_002 : (fullMatrix (scaleRows 50000 z_k07_n05_002)).det = (379369378400000:ℤ) / (50000^5:ℤ))
    (hdet_k07_n05_003 : (fullMatrix (scaleRows 50000 z_k07_n05_003)).det = (-356650785600000:ℤ) / (50000^5:ℤ))
    (hdet_k07_n05_004 : (fullMatrix (scaleRows 50000 z_k07_n05_004)).det = (356650785600000:ℤ) / (50000^5:ℤ))
    (hdet_k07_n05_005 : (fullMatrix (scaleRows 50000 z_k07_n05_005)).det = (-311213600000000:ℤ) / (50000^5:ℤ))
    (hdet_k07_n05_006 : (fullMatrix (scaleRows 25000 z_k07_n05_006)).det = (58322174700000:ℤ) / (25000^5:ℤ))
    (hdet_k07_n05_007 : (fullMatrix (scaleRows 25000 z_k07_n05_007)).det = (-58322174700000:ℤ) / (25000^5:ℤ))
    (hdet_k07_n05_008 : (fullMatrix (scaleRows 25000 z_k07_n05_008)).det = (50891950000000:ℤ) / (25000^5:ℤ))
    (hdet_k07_n05_009 : (fullMatrix (scaleRows 25000 z_k07_n05_009)).det = (-58322174700000:ℤ) / (25000^5:ℤ))
    (hdet_k07_n05_010 : (fullMatrix (scaleRows 25000 z_k07_n05_010)).det = (50891950000000:ℤ) / (25000^5:ℤ))
    (hdet_k07_n05_011 : (fullMatrix (scaleRows 75000 z_k07_n05_011)).det = (-10791225000000000:ℤ) / (75000^5:ℤ))
    (hdet_k07_n05_012 : (fullMatrix (scaleRows 100000 z_k07_n05_012)).det = (-36724164048000000:ℤ) / (100000^5:ℤ))
    (hdet_k07_n05_013 : (fullMatrix (scaleRows 100000 z_k07_n05_013)).det = (75019415328000000:ℤ) / (100000^5:ℤ))
    (hdet_k07_n05_014 : (fullMatrix (scaleRows 100000 z_k07_n05_014)).det = (-153248217408000000:ℤ) / (100000^5:ℤ))
    (hdet_k07_n05_015 : (fullMatrix (scaleRows 100000 z_k07_n05_015)).det = (274270812134400000:ℤ) / (100000^5:ℤ))
    (hdet_k07_n05_016 : (fullMatrix (scaleRows 100000 z_k07_n05_016)).det = (-239328806400000000:ℤ) / (100000^5:ℤ))
    (hdet_k07_n05_017 : (fullMatrix (scaleRows 300000 z_k07_n05_017)).det = (50747731200000000000:ℤ) / (300000^5:ℤ))
    (hdet_k07_n05_018 : (fullMatrix (scaleRows 300000 z_k07_n05_018)).det = (-88387200000000000000:ℤ) / (300000^5:ℤ))
    (hdet_k07_n05_019 : (fullMatrix (scaleRows 1500 z_k07_n05_019)).det = (162000000:ℤ) / (1500^5:ℤ)) :
    (jac (scaleRows 100000 z_k07_n05_000) * (normVol 4 * ((33593511875459796653499774105951744000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 25000 z_k07_n05_001) * (normVol 4 * ((1912774555168230852664091887572288000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000))+jac (scaleRows 50000 z_k07_n05_002) * (normVol 4 * ((7554601634918229670824149685267456000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k07_n05_003) * (normVol 4 * ((7466255286206677397681668140157056000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k07_n05_004) * (normVol 4 * ((7442307361175908297341049933623552000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k07_n05_005) * (normVol 4 * ((7317503092827189944166578038678656000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 25000 z_k07_n05_006) * (normVol 4 * ((1849763545993913360798310435338688000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000))+jac (scaleRows 25000 z_k07_n05_007) * (normVol 4 * ((1844171789692182083737482535183296000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000))+jac (scaleRows 25000 z_k07_n05_008) * (normVol 4 * ((1813250573889589152191914895175552000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000))+jac (scaleRows 25000 z_k07_n05_009) * (normVol 4 * ((1842189830347938034722814178611488000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000))+jac (scaleRows 25000 z_k07_n05_010) * (normVol 4 * ((1811409613232336674384637226352320000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000))+jac (scaleRows 75000 z_k07_n05_011) * (normVol 4 * ((16050944329592839310787359409391968000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 450000000000000))+jac (scaleRows 100000 z_k07_n05_012) * (normVol 4 * ((32246043888741354896517200356162560000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k07_n05_013) * (normVol 4 * ((31631986227278003224573648149677568000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k07_n05_014) * (normVol 4 * ((31079787008751315899446535525611008000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k07_n05_015) * (normVol 4 * ((30065379227795503482191537799467520000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k07_n05_016) * (normVol 4 * ((29553849049902532972910201315506176000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 300000 z_k07_n05_017) * (normVol 4 * ((261912817300936125700593982586916864000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k07_n05_018) * (normVol 4 * ((258116108319268931232459032324253696000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 1500 z_k07_n05_019) * (normVol 4 * ((6228618077531442581034438374978688000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 9000000000000))) ≤ (rate 7 3:ℝ) / 10^14 := by
  calc
    _ ≤ ((12735362851:ℝ) / 10^14+(479007344:ℝ) / 10^14+(3948942525:ℝ) / 10^14+(3669044607:ℝ) / 10^14+(3657276190:ℝ) / 10^14+(3137823083:ℝ) / 10^14+(19026848798:ℝ) / 10^14+(18969331446:ℝ) / 10^14+(16275107151:ℝ) / 10^14+(18948944818:ℝ) / 10^14+(16258583328:ℝ) / 10^14+(13968169432:ℝ) / 10^14+(12747509999:ℝ) / 10^14+(25544484322:ℝ) / 10^14+(51270844061:ℝ) / 10^14+(88765311298:ℝ) / 10^14+(76138799949:ℝ) / 10^14+(65421666341:ℝ) / 10^14+(112293004903:ℝ) / 10^14+(63571858033:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k07_n05_000 hdet_k07_n05_000) (price_k07_n05_001 hdet_k07_n05_001)) (price_k07_n05_002 hdet_k07_n05_002)) (price_k07_n05_003 hdet_k07_n05_003)) (price_k07_n05_004 hdet_k07_n05_004)) (price_k07_n05_005 hdet_k07_n05_005)) (price_k07_n05_006 hdet_k07_n05_006)) (price_k07_n05_007 hdet_k07_n05_007)) (price_k07_n05_008 hdet_k07_n05_008)) (price_k07_n05_009 hdet_k07_n05_009)) (price_k07_n05_010 hdet_k07_n05_010)) (price_k07_n05_011 hdet_k07_n05_011)) (price_k07_n05_012 hdet_k07_n05_012)) (price_k07_n05_013 hdet_k07_n05_013)) (price_k07_n05_014 hdet_k07_n05_014)) (price_k07_n05_015 hdet_k07_n05_015)) (price_k07_n05_016 hdet_k07_n05_016)) (price_k07_n05_017 hdet_k07_n05_017)) (price_k07_n05_018 hdet_k07_n05_018)) (price_k07_n05_019 hdet_k07_n05_019)
    _ = _ := by rw [←units_k07_n05]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k07_n05

#print axioms price_group_k07_n05

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k07_n05
    (hf : FiniteKK 7 4)
    {D_k07_n05_000 : Set (cube 4)}
    (hmeas_k07_n05_000 : MeasurableSet D_k07_n05_000)
    (hasc_k07_n05_000 : D_k07_n05_000 ⊆ ascending 4)
    (hgeom_k07_n05_000 : ∀ x ∈ D_k07_n05_000, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 4 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k07_n05_000 : (fullMatrix (scaleRows 100000 z_k07_n05_000)).det = (35217531676800000:ℤ) / (100000^5:ℤ))
    {D_k07_n05_001 : Set (cube 4)}
    (hmeas_k07_n05_001 : MeasurableSet D_k07_n05_001)
    (hasc_k07_n05_001 : D_k07_n05_001 ⊆ ascending 4)
    (hgeom_k07_n05_001 : ∀ x ∈ D_k07_n05_001, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k07_n05_001 : (fullMatrix (scaleRows 25000 z_k07_n05_001)).det = (-1419912050000:ℤ) / (25000^5:ℤ))
    {D_k07_n05_002 : Set (cube 4)}
    (hmeas_k07_n05_002 : MeasurableSet D_k07_n05_002)
    (hasc_k07_n05_002 : D_k07_n05_002 ⊆ ascending 4)
    (hgeom_k07_n05_002 : ∀ x ∈ D_k07_n05_002, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k07_n05_002 : (fullMatrix (scaleRows 50000 z_k07_n05_002)).det = (379369378400000:ℤ) / (50000^5:ℤ))
    {D_k07_n05_003 : Set (cube 4)}
    (hmeas_k07_n05_003 : MeasurableSet D_k07_n05_003)
    (hasc_k07_n05_003 : D_k07_n05_003 ⊆ ascending 4)
    (hgeom_k07_n05_003 : ∀ x ∈ D_k07_n05_003, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k07_n05_003 : (fullMatrix (scaleRows 50000 z_k07_n05_003)).det = (-356650785600000:ℤ) / (50000^5:ℤ))
    {D_k07_n05_004 : Set (cube 4)}
    (hmeas_k07_n05_004 : MeasurableSet D_k07_n05_004)
    (hasc_k07_n05_004 : D_k07_n05_004 ⊆ ascending 4)
    (hgeom_k07_n05_004 : ∀ x ∈ D_k07_n05_004, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k07_n05_004 : (fullMatrix (scaleRows 50000 z_k07_n05_004)).det = (356650785600000:ℤ) / (50000^5:ℤ))
    {D_k07_n05_005 : Set (cube 4)}
    (hmeas_k07_n05_005 : MeasurableSet D_k07_n05_005)
    (hasc_k07_n05_005 : D_k07_n05_005 ⊆ ascending 4)
    (hgeom_k07_n05_005 : ∀ x ∈ D_k07_n05_005, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k07_n05_005 : (fullMatrix (scaleRows 50000 z_k07_n05_005)).det = (-311213600000000:ℤ) / (50000^5:ℤ))
    {D_k07_n05_006 : Set (cube 4)}
    (hmeas_k07_n05_006 : MeasurableSet D_k07_n05_006)
    (hasc_k07_n05_006 : D_k07_n05_006 ⊆ ascending 4)
    (hgeom_k07_n05_006 : ∀ x ∈ D_k07_n05_006, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k07_n05_006 : (fullMatrix (scaleRows 25000 z_k07_n05_006)).det = (58322174700000:ℤ) / (25000^5:ℤ))
    {D_k07_n05_007 : Set (cube 4)}
    (hmeas_k07_n05_007 : MeasurableSet D_k07_n05_007)
    (hasc_k07_n05_007 : D_k07_n05_007 ⊆ ascending 4)
    (hgeom_k07_n05_007 : ∀ x ∈ D_k07_n05_007, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k07_n05_007 : (fullMatrix (scaleRows 25000 z_k07_n05_007)).det = (-58322174700000:ℤ) / (25000^5:ℤ))
    {D_k07_n05_008 : Set (cube 4)}
    (hmeas_k07_n05_008 : MeasurableSet D_k07_n05_008)
    (hasc_k07_n05_008 : D_k07_n05_008 ⊆ ascending 4)
    (hgeom_k07_n05_008 : ∀ x ∈ D_k07_n05_008, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k07_n05_008 : (fullMatrix (scaleRows 25000 z_k07_n05_008)).det = (50891950000000:ℤ) / (25000^5:ℤ))
    {D_k07_n05_009 : Set (cube 4)}
    (hmeas_k07_n05_009 : MeasurableSet D_k07_n05_009)
    (hasc_k07_n05_009 : D_k07_n05_009 ⊆ ascending 4)
    (hgeom_k07_n05_009 : ∀ x ∈ D_k07_n05_009, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k07_n05_009 : (fullMatrix (scaleRows 25000 z_k07_n05_009)).det = (-58322174700000:ℤ) / (25000^5:ℤ))
    {D_k07_n05_010 : Set (cube 4)}
    (hmeas_k07_n05_010 : MeasurableSet D_k07_n05_010)
    (hasc_k07_n05_010 : D_k07_n05_010 ⊆ ascending 4)
    (hgeom_k07_n05_010 : ∀ x ∈ D_k07_n05_010, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k07_n05_010 : (fullMatrix (scaleRows 25000 z_k07_n05_010)).det = (50891950000000:ℤ) / (25000^5:ℤ))
    {D_k07_n05_011 : Set (cube 4)}
    (hmeas_k07_n05_011 : MeasurableSet D_k07_n05_011)
    (hasc_k07_n05_011 : D_k07_n05_011 ⊆ ascending 4)
    (hgeom_k07_n05_011 : ∀ x ∈ D_k07_n05_011, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k07_n05_011 : (fullMatrix (scaleRows 75000 z_k07_n05_011)).det = (-10791225000000000:ℤ) / (75000^5:ℤ))
    {D_k07_n05_012 : Set (cube 4)}
    (hmeas_k07_n05_012 : MeasurableSet D_k07_n05_012)
    (hasc_k07_n05_012 : D_k07_n05_012 ⊆ ascending 4)
    (hgeom_k07_n05_012 : ∀ x ∈ D_k07_n05_012, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k07_n05_012 : (fullMatrix (scaleRows 100000 z_k07_n05_012)).det = (-36724164048000000:ℤ) / (100000^5:ℤ))
    {D_k07_n05_013 : Set (cube 4)}
    (hmeas_k07_n05_013 : MeasurableSet D_k07_n05_013)
    (hasc_k07_n05_013 : D_k07_n05_013 ⊆ ascending 4)
    (hgeom_k07_n05_013 : ∀ x ∈ D_k07_n05_013, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k07_n05_013 : (fullMatrix (scaleRows 100000 z_k07_n05_013)).det = (75019415328000000:ℤ) / (100000^5:ℤ))
    {D_k07_n05_014 : Set (cube 4)}
    (hmeas_k07_n05_014 : MeasurableSet D_k07_n05_014)
    (hasc_k07_n05_014 : D_k07_n05_014 ⊆ ascending 4)
    (hgeom_k07_n05_014 : ∀ x ∈ D_k07_n05_014, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k07_n05_014 : (fullMatrix (scaleRows 100000 z_k07_n05_014)).det = (-153248217408000000:ℤ) / (100000^5:ℤ))
    {D_k07_n05_015 : Set (cube 4)}
    (hmeas_k07_n05_015 : MeasurableSet D_k07_n05_015)
    (hasc_k07_n05_015 : D_k07_n05_015 ⊆ ascending 4)
    (hgeom_k07_n05_015 : ∀ x ∈ D_k07_n05_015, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k07_n05_015 : (fullMatrix (scaleRows 100000 z_k07_n05_015)).det = (274270812134400000:ℤ) / (100000^5:ℤ))
    {D_k07_n05_016 : Set (cube 4)}
    (hmeas_k07_n05_016 : MeasurableSet D_k07_n05_016)
    (hasc_k07_n05_016 : D_k07_n05_016 ⊆ ascending 4)
    (hgeom_k07_n05_016 : ∀ x ∈ D_k07_n05_016, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k07_n05_016 : (fullMatrix (scaleRows 100000 z_k07_n05_016)).det = (-239328806400000000:ℤ) / (100000^5:ℤ))
    {D_k07_n05_017 : Set (cube 4)}
    (hmeas_k07_n05_017 : MeasurableSet D_k07_n05_017)
    (hasc_k07_n05_017 : D_k07_n05_017 ⊆ ascending 4)
    (hgeom_k07_n05_017 : ∀ x ∈ D_k07_n05_017, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k07_n05_017 : (fullMatrix (scaleRows 300000 z_k07_n05_017)).det = (50747731200000000000:ℤ) / (300000^5:ℤ))
    {D_k07_n05_018 : Set (cube 4)}
    (hmeas_k07_n05_018 : MeasurableSet D_k07_n05_018)
    (hasc_k07_n05_018 : D_k07_n05_018 ⊆ ascending 4)
    (hgeom_k07_n05_018 : ∀ x ∈ D_k07_n05_018, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k07_n05_018 : (fullMatrix (scaleRows 300000 z_k07_n05_018)).det = (-88387200000000000000:ℤ) / (300000^5:ℤ))
    {D_k07_n05_019 : Set (cube 4)}
    (hmeas_k07_n05_019 : MeasurableSet D_k07_n05_019)
    (hasc_k07_n05_019 : D_k07_n05_019 ⊆ ascending 4)
    (hgeom_k07_n05_019 : ∀ x ∈ D_k07_n05_019, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 7) (finish x) 5 ∧ readsCut 7 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k07_n05_019 : (fullMatrix (scaleRows 1500 z_k07_n05_019)).det = (162000000:ℤ) / (1500^5:ℤ)) :
    (sheet 7 (shell (scaleRows 100000 z_k07_n05_000) ∩ D_k07_n05_000)+sheet 7 (shell (scaleRows 25000 z_k07_n05_001) ∩ D_k07_n05_001)+sheet 7 (shell (scaleRows 50000 z_k07_n05_002) ∩ D_k07_n05_002)+sheet 7 (shell (scaleRows 50000 z_k07_n05_003) ∩ D_k07_n05_003)+sheet 7 (shell (scaleRows 50000 z_k07_n05_004) ∩ D_k07_n05_004)+sheet 7 (shell (scaleRows 50000 z_k07_n05_005) ∩ D_k07_n05_005)+sheet 7 (shell (scaleRows 25000 z_k07_n05_006) ∩ D_k07_n05_006)+sheet 7 (shell (scaleRows 25000 z_k07_n05_007) ∩ D_k07_n05_007)+sheet 7 (shell (scaleRows 25000 z_k07_n05_008) ∩ D_k07_n05_008)+sheet 7 (shell (scaleRows 25000 z_k07_n05_009) ∩ D_k07_n05_009)+sheet 7 (shell (scaleRows 25000 z_k07_n05_010) ∩ D_k07_n05_010)+sheet 7 (shell (scaleRows 75000 z_k07_n05_011) ∩ D_k07_n05_011)+sheet 7 (shell (scaleRows 100000 z_k07_n05_012) ∩ D_k07_n05_012)+sheet 7 (shell (scaleRows 100000 z_k07_n05_013) ∩ D_k07_n05_013)+sheet 7 (shell (scaleRows 100000 z_k07_n05_014) ∩ D_k07_n05_014)+sheet 7 (shell (scaleRows 100000 z_k07_n05_015) ∩ D_k07_n05_015)+sheet 7 (shell (scaleRows 100000 z_k07_n05_016) ∩ D_k07_n05_016)+sheet 7 (shell (scaleRows 300000 z_k07_n05_017) ∩ D_k07_n05_017)+sheet 7 (shell (scaleRows 300000 z_k07_n05_018) ∩ D_k07_n05_018)+sheet 7 (shell (scaleRows 1500 z_k07_n05_019) ∩ D_k07_n05_019)) ≤ (rate 7 3:ℝ) / 10^14 := by
  calc
    _ ≤ ((12735362851:ℝ) / 10^14+(479007344:ℝ) / 10^14+(3948942525:ℝ) / 10^14+(3669044607:ℝ) / 10^14+(3657276190:ℝ) / 10^14+(3137823083:ℝ) / 10^14+(19026848798:ℝ) / 10^14+(18969331446:ℝ) / 10^14+(16275107151:ℝ) / 10^14+(18948944818:ℝ) / 10^14+(16258583328:ℝ) / 10^14+(13968169432:ℝ) / 10^14+(12747509999:ℝ) / 10^14+(25544484322:ℝ) / 10^14+(51270844061:ℝ) / 10^14+(88765311298:ℝ) / 10^14+(76138799949:ℝ) / 10^14+(65421666341:ℝ) / 10^14+(112293004903:ℝ) / 10^14+(63571858033:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k07_n05_000 hf hmeas_k07_n05_000 hasc_k07_n05_000 hgeom_k07_n05_000 hdet_k07_n05_000) (sheet_k07_n05_001 hf hmeas_k07_n05_001 hasc_k07_n05_001 hgeom_k07_n05_001 hdet_k07_n05_001)) (sheet_k07_n05_002 hf hmeas_k07_n05_002 hasc_k07_n05_002 hgeom_k07_n05_002 hdet_k07_n05_002)) (sheet_k07_n05_003 hf hmeas_k07_n05_003 hasc_k07_n05_003 hgeom_k07_n05_003 hdet_k07_n05_003)) (sheet_k07_n05_004 hf hmeas_k07_n05_004 hasc_k07_n05_004 hgeom_k07_n05_004 hdet_k07_n05_004)) (sheet_k07_n05_005 hf hmeas_k07_n05_005 hasc_k07_n05_005 hgeom_k07_n05_005 hdet_k07_n05_005)) (sheet_k07_n05_006 hf hmeas_k07_n05_006 hasc_k07_n05_006 hgeom_k07_n05_006 hdet_k07_n05_006)) (sheet_k07_n05_007 hf hmeas_k07_n05_007 hasc_k07_n05_007 hgeom_k07_n05_007 hdet_k07_n05_007)) (sheet_k07_n05_008 hf hmeas_k07_n05_008 hasc_k07_n05_008 hgeom_k07_n05_008 hdet_k07_n05_008)) (sheet_k07_n05_009 hf hmeas_k07_n05_009 hasc_k07_n05_009 hgeom_k07_n05_009 hdet_k07_n05_009)) (sheet_k07_n05_010 hf hmeas_k07_n05_010 hasc_k07_n05_010 hgeom_k07_n05_010 hdet_k07_n05_010)) (sheet_k07_n05_011 hf hmeas_k07_n05_011 hasc_k07_n05_011 hgeom_k07_n05_011 hdet_k07_n05_011)) (sheet_k07_n05_012 hf hmeas_k07_n05_012 hasc_k07_n05_012 hgeom_k07_n05_012 hdet_k07_n05_012)) (sheet_k07_n05_013 hf hmeas_k07_n05_013 hasc_k07_n05_013 hgeom_k07_n05_013 hdet_k07_n05_013)) (sheet_k07_n05_014 hf hmeas_k07_n05_014 hasc_k07_n05_014 hgeom_k07_n05_014 hdet_k07_n05_014)) (sheet_k07_n05_015 hf hmeas_k07_n05_015 hasc_k07_n05_015 hgeom_k07_n05_015 hdet_k07_n05_015)) (sheet_k07_n05_016 hf hmeas_k07_n05_016 hasc_k07_n05_016 hgeom_k07_n05_016 hdet_k07_n05_016)) (sheet_k07_n05_017 hf hmeas_k07_n05_017 hasc_k07_n05_017 hgeom_k07_n05_017 hdet_k07_n05_017)) (sheet_k07_n05_018 hf hmeas_k07_n05_018 hasc_k07_n05_018 hgeom_k07_n05_018 hdet_k07_n05_018)) (sheet_k07_n05_019 hf hmeas_k07_n05_019 hasc_k07_n05_019 hgeom_k07_n05_019 hdet_k07_n05_019)
    _ = _ := by rw [←units_k07_n05]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k07_n05

end
end PrimeGap37.ExtM

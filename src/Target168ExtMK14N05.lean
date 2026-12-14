import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k14_n05_000 : intRows 5 := ![![29108,29108,29108,29108,83568],![25352,29108,29108,29108,87324],![25352,25352,30986,30986,87324],![25352,25352,25352,36620,87324],![28169,28169,28169,28169,87324]]

def a_k14_n05_000 : digs 5 := ![45563520000000,16717440000000,16717440000000,16717440000000,16717440000000]

def plan_k14_n05_000 : MidPlan 5 3 := (.node 0 3 (.node 3 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k14_n05_000 : ∀ i, ∑ j, z_k14_n05_000 i j = 200000 := by
  decide +kernel

theorem normalized_k14_n05_000 : normalized (scaleRows 200000 z_k14_n05_000) :=
  normalized_of_rows (by decide) rows_k14_n05_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_000 : a_k14_n05_000 = fun i => ExtD.bitHeight 14 98303 4 4 200000 (z_k14_n05_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_000 : wideNumer (10^18) plan_k14_n05_000 200000 z_k14_n05_000 a_k14_n05_000 = some 81389958052270241801030531708598640548249600000000000000 := by
  decide +kernel

theorem chopped_k14_n05_000 : Chopped (scaleRows 200000 z_k14_n05_000) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 14 98303 4 4 200000 (z_k14_n05_000 i))) ((81389958052270241801030531708598640548249600000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k14_n05_000]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_000

theorem price_k14_n05_000 (hdet : (fullMatrix (scaleRows 200000 z_k14_n05_000)).det = (44780078698041600000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k14_n05_000) * (normVol 4 * ((81389958052270241801030531708598640548249600000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (306508632:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_000 hdet (by decide +kernel)

theorem sheet_k14_n05_000 (hf : FiniteKK 14 4) {D_k14_n05_000 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_000)
    (hasc : D_k14_n05_000 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_000, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 14) (finish x) 4 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 4))
    (hdet : (fullMatrix (scaleRows 200000 z_k14_n05_000)).det = (44780078698041600000:ℤ) / (200000^5:ℤ)) :
    sheet 14 (shell (scaleRows 200000 z_k14_n05_000) ∩ D_k14_n05_000) ≤ (306508632:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_000 200000 z_k14_n05_000 (fun i => ExtD.bitHeight 14 98303 4 4 200000 (z_k14_n05_000 i)) = some 81389958052270241801030531708598640548249600000000000000 := by
    rw [←height_k14_n05_000]
    exact evaluate_k14_n05_000
  have htracks : tracks 14 D_k14_n05_000 (scaleRows 200000 z_k14_n05_000) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 14 98303 4 4 200000 (z_k14_n05_000 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 98303) (q := 4) (r := 4)
      (P := ExtD.parents5_0) (d := 200000) (Z := z_k14_n05_000) (D := D_k14_n05_000)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k14_n05_000 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 81389958052270241801030531708598640548249600000000000000) (A := fun i => ExtD.bitHeight 14 98303 4 4 200000 (z_k14_n05_000 i)) (Z := z_k14_n05_000) (D := D_k14_n05_000) (t := plan_k14_n05_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_000 htracks
  exact hp.trans (price_k14_n05_000 hdet)

#print axioms rows_k14_n05_000

#print axioms normalized_k14_n05_000

#print axioms height_k14_n05_000

#print axioms evaluate_k14_n05_000

#print axioms chopped_k14_n05_000

#print axioms price_k14_n05_000

#print axioms sheet_k14_n05_000

def z_k14_n05_001 : intRows 5 := ![![25352,25352,25352,61972,61972],![29108,29108,29108,56338,56338],![25352,30986,30986,56338,56338],![28169,28169,30986,56338,56338],![29108,29108,29108,54460,58216]]

def a_k14_n05_001 : digs 5 := ![-1978483200000000,-2151559680000000,-2151559680000000,-2151559680000000,-2151559680000000]

def plan_k14_n05_001 : MidPlan 5 3 := (.node 0 2 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k14_n05_001 : ∀ i, ∑ j, z_k14_n05_001 i j = 200000 := by
  decide +kernel

theorem normalized_k14_n05_001 : normalized (scaleRows 200000 z_k14_n05_001) :=
  normalized_of_rows (by decide) rows_k14_n05_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_001 : a_k14_n05_001 = fun i => ExtD.bitHeight 14 1513471 3 3 200000 (z_k14_n05_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_001 : wideNumer (10^18) plan_k14_n05_001 200000 z_k14_n05_001 a_k14_n05_001 = some 514587713821182421968212685966337777343869747200000000000000 := by
  decide +kernel

theorem chopped_k14_n05_001 : Chopped (scaleRows 200000 z_k14_n05_001) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 14 1513471 3 3 200000 (z_k14_n05_001 i))) ((514587713821182421968212685966337777343869747200000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k14_n05_001]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_001

theorem price_k14_n05_001 (hdet : (fullMatrix (scaleRows 200000 z_k14_n05_001)).det = (-22390039349020800000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k14_n05_001) * (normVol 4 * ((514587713821182421968212685966337777343869747200000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (968949854562:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_001 hdet (by decide +kernel)

theorem sheet_k14_n05_001 (hf : FiniteKK 14 4) {D_k14_n05_001 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_001)
    (hasc : D_k14_n05_001 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_001, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 14) (finish x) 3 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 3))
    (hdet : (fullMatrix (scaleRows 200000 z_k14_n05_001)).det = (-22390039349020800000:ℤ) / (200000^5:ℤ)) :
    sheet 14 (shell (scaleRows 200000 z_k14_n05_001) ∩ D_k14_n05_001) ≤ (968949854562:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_001 200000 z_k14_n05_001 (fun i => ExtD.bitHeight 14 1513471 3 3 200000 (z_k14_n05_001 i)) = some 514587713821182421968212685966337777343869747200000000000000 := by
    rw [←height_k14_n05_001]
    exact evaluate_k14_n05_001
  have htracks : tracks 14 D_k14_n05_001 (scaleRows 200000 z_k14_n05_001) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 14 1513471 3 3 200000 (z_k14_n05_001 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 1513471) (q := 3) (r := 3)
      (P := ExtD.parents5_2) (d := 200000) (Z := z_k14_n05_001) (D := D_k14_n05_001)
      (by decide) (by decide) (by decide) ExtD.parents5_2_link
      (by decide) normalized_k14_n05_001 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 514587713821182421968212685966337777343869747200000000000000) (A := fun i => ExtD.bitHeight 14 1513471 3 3 200000 (z_k14_n05_001 i)) (Z := z_k14_n05_001) (D := D_k14_n05_001) (t := plan_k14_n05_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_001 htracks
  exact hp.trans (price_k14_n05_001 hdet)

#print axioms rows_k14_n05_001

#print axioms normalized_k14_n05_001

#print axioms height_k14_n05_001

#print axioms evaluate_k14_n05_001

#print axioms chopped_k14_n05_001

#print axioms price_k14_n05_001

#print axioms sheet_k14_n05_001

def z_k14_n05_002 : intRows 5 := ![![58158,58158,58158,62763,62763],![58400,58400,58400,62400,62400],![58158,58521,58521,62400,62400],![58158,58158,58884,62400,62400],![58158,58158,58158,62400,63126]]

def a_k14_n05_002 : digs 5 := ![18252000000000000,18252000000000000,18252000000000000,18252000000000000,18252000000000000]

def plan_k14_n05_002 : MidPlan 5 3 := (.node 3 4 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k14_n05_002 : ∀ i, ∑ j, z_k14_n05_002 i j = 300000 := by
  decide +kernel

theorem normalized_k14_n05_002 : normalized (scaleRows 300000 z_k14_n05_002) :=
  normalized_of_rows (by decide) rows_k14_n05_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_002 : a_k14_n05_002 = fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_002 : wideNumer (10^18) plan_k14_n05_002 300000 z_k14_n05_002 a_k14_n05_002 = some 173723841234141274186246210589319168000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_002 : Chopped (scaleRows 300000 z_k14_n05_002) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_002 i))) ((173723841234141274186246210589319168000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k14_n05_002]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_002

theorem price_k14_n05_002 (hdet : (fullMatrix (scaleRows 300000 z_k14_n05_002)).det = (-6945227744400000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k14_n05_002) * (normVol 4 * ((173723841234141274186246210589319168000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (5938738:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_002 hdet (by decide +kernel)

theorem sheet_k14_n05_002 (hf : FiniteKK 14 4) {D_k14_n05_002 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_002)
    (hasc : D_k14_n05_002 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_002, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 0 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k14_n05_002)).det = (-6945227744400000:ℤ) / (300000^5:ℤ)) :
    sheet 14 (shell (scaleRows 300000 z_k14_n05_002) ∩ D_k14_n05_002) ≤ (5938738:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_002 300000 z_k14_n05_002 (fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_002 i)) = some 173723841234141274186246210589319168000000000000000000000000 := by
    rw [←height_k14_n05_002]
    exact evaluate_k14_n05_002
  have htracks : tracks 14 D_k14_n05_002 (scaleRows 300000 z_k14_n05_002) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_002 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 0) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k14_n05_002) (D := D_k14_n05_002)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_002 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 173723841234141274186246210589319168000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_002 i)) (Z := z_k14_n05_002) (D := D_k14_n05_002) (t := plan_k14_n05_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_002 htracks
  exact hp.trans (price_k14_n05_002 hdet)

#print axioms rows_k14_n05_002

#print axioms normalized_k14_n05_002

#print axioms height_k14_n05_002

#print axioms evaluate_k14_n05_002

#print axioms chopped_k14_n05_002

#print axioms price_k14_n05_002

#print axioms sheet_k14_n05_002

def z_k14_n05_003 : intRows 5 := ![![58158,58158,58158,58158,67368],![58400,58400,58400,62400,62400],![58158,58521,58521,62400,62400],![58158,58158,58884,62400,62400],![58158,58158,58158,62400,63126]]

def a_k14_n05_003 : digs 5 := ![18252000000000000,18252000000000000,18252000000000000,18252000000000000,18252000000000000]

def plan_k14_n05_003 : MidPlan 5 3 := (.node 0 3 (.node 0 1 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k14_n05_003 : ∀ i, ∑ j, z_k14_n05_003 i j = 300000 := by
  decide +kernel

theorem normalized_k14_n05_003 : normalized (scaleRows 300000 z_k14_n05_003) :=
  normalized_of_rows (by decide) rows_k14_n05_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_003 : a_k14_n05_003 = fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_003 : wideNumer (10^18) plan_k14_n05_003 300000 z_k14_n05_003 a_k14_n05_003 = some 180100667332437437147038042513618944000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_003 : Chopped (scaleRows 300000 z_k14_n05_003) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_003 i))) ((180100667332437437147038042513618944000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k14_n05_003]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_003

theorem price_k14_n05_003 (hdet : (fullMatrix (scaleRows 300000 z_k14_n05_003)).det = (81161587029600000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k14_n05_003) * (normVol 4 * ((180100667332437437147038042513618944000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (71947229:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_003 hdet (by decide +kernel)

theorem sheet_k14_n05_003 (hf : FiniteKK 14 4) {D_k14_n05_003 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_003)
    (hasc : D_k14_n05_003 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_003, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 0 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k14_n05_003)).det = (81161587029600000:ℤ) / (300000^5:ℤ)) :
    sheet 14 (shell (scaleRows 300000 z_k14_n05_003) ∩ D_k14_n05_003) ≤ (71947229:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_003 300000 z_k14_n05_003 (fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_003 i)) = some 180100667332437437147038042513618944000000000000000000000000 := by
    rw [←height_k14_n05_003]
    exact evaluate_k14_n05_003
  have htracks : tracks 14 D_k14_n05_003 (scaleRows 300000 z_k14_n05_003) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_003 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 0) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k14_n05_003) (D := D_k14_n05_003)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_003 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 180100667332437437147038042513618944000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_003 i)) (Z := z_k14_n05_003) (D := D_k14_n05_003) (t := plan_k14_n05_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_003 htracks
  exact hp.trans (price_k14_n05_003 hdet)

#print axioms rows_k14_n05_003

#print axioms normalized_k14_n05_003

#print axioms height_k14_n05_003

#print axioms evaluate_k14_n05_003

#print axioms chopped_k14_n05_003

#print axioms price_k14_n05_003

#print axioms sheet_k14_n05_003

def z_k14_n05_004 : intRows 5 := ![![58158,58158,58158,58158,67368],![58400,58400,58400,62400,62400],![58158,58521,58521,62400,62400],![58158,58158,58884,62400,62400],![58158,58158,60642,60642,62400]]

def a_k14_n05_004 : digs 5 := ![18252000000000000,18252000000000000,18252000000000000,18252000000000000,18252000000000000]

def plan_k14_n05_004 : MidPlan 5 3 := (.node 0 3 (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 0 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k14_n05_004 : ∀ i, ∑ j, z_k14_n05_004 i j = 300000 := by
  decide +kernel

theorem normalized_k14_n05_004 : normalized (scaleRows 300000 z_k14_n05_004) :=
  normalized_of_rows (by decide) rows_k14_n05_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_004 : a_k14_n05_004 = fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_004 : wideNumer (10^18) plan_k14_n05_004 300000 z_k14_n05_004 a_k14_n05_004 = some 179039513941567715071193759548139520000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_004 : Chopped (scaleRows 300000 z_k14_n05_004) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_004 i))) ((179039513941567715071193759548139520000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k14_n05_004]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_004

theorem price_k14_n05_004 (hdet : (fullMatrix (scaleRows 300000 z_k14_n05_004)).det = (-230167342627200000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k14_n05_004) * (normVol 4 * ((179039513941567715071193759548139520000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (202834027:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_004 hdet (by decide +kernel)

theorem sheet_k14_n05_004 (hf : FiniteKK 14 4) {D_k14_n05_004 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_004)
    (hasc : D_k14_n05_004 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_004, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 0 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k14_n05_004)).det = (-230167342627200000:ℤ) / (300000^5:ℤ)) :
    sheet 14 (shell (scaleRows 300000 z_k14_n05_004) ∩ D_k14_n05_004) ≤ (202834027:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_004 300000 z_k14_n05_004 (fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_004 i)) = some 179039513941567715071193759548139520000000000000000000000000 := by
    rw [←height_k14_n05_004]
    exact evaluate_k14_n05_004
  have htracks : tracks 14 D_k14_n05_004 (scaleRows 300000 z_k14_n05_004) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_004 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 0) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k14_n05_004) (D := D_k14_n05_004)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_004 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 179039513941567715071193759548139520000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_004 i)) (Z := z_k14_n05_004) (D := D_k14_n05_004) (t := plan_k14_n05_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_004 htracks
  exact hp.trans (price_k14_n05_004 hdet)

#print axioms rows_k14_n05_004

#print axioms normalized_k14_n05_004

#print axioms height_k14_n05_004

#print axioms evaluate_k14_n05_004

#print axioms chopped_k14_n05_004

#print axioms price_k14_n05_004

#print axioms sheet_k14_n05_004

def z_k14_n05_005 : intRows 5 := ![![58158,58158,58158,58158,67368],![58400,58400,58400,62400,62400],![58158,58521,58521,62400,62400],![58158,59814,59814,59814,62400],![58158,58158,60642,60642,62400]]

def a_k14_n05_005 : digs 5 := ![18252000000000000,18252000000000000,18252000000000000,18252000000000000,18252000000000000]

def plan_k14_n05_005 : MidPlan 5 3 := (.node 0 2 (.node 0 4 (.node 1 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 1 (.node 0 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k14_n05_005 : ∀ i, ∑ j, z_k14_n05_005 i j = 300000 := by
  decide +kernel

theorem normalized_k14_n05_005 : normalized (scaleRows 300000 z_k14_n05_005) :=
  normalized_of_rows (by decide) rows_k14_n05_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_005 : a_k14_n05_005 = fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_005 : wideNumer (10^18) plan_k14_n05_005 300000 z_k14_n05_005 a_k14_n05_005 = some 179008054604697558722485636697186304000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_005 : Chopped (scaleRows 300000 z_k14_n05_005) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_005 i))) ((179008054604697558722485636697186304000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k14_n05_005]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_005

theorem price_k14_n05_005 (hdet : (fullMatrix (scaleRows 300000 z_k14_n05_005)).det = (1158426074361600000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k14_n05_005) * (normVol 4 * ((179008054604697558722485636697186304000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (1020678851:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_005 hdet (by decide +kernel)

theorem sheet_k14_n05_005 (hf : FiniteKK 14 4) {D_k14_n05_005 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_005)
    (hasc : D_k14_n05_005 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_005, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 0 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k14_n05_005)).det = (1158426074361600000:ℤ) / (300000^5:ℤ)) :
    sheet 14 (shell (scaleRows 300000 z_k14_n05_005) ∩ D_k14_n05_005) ≤ (1020678851:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_005 300000 z_k14_n05_005 (fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_005 i)) = some 179008054604697558722485636697186304000000000000000000000000 := by
    rw [←height_k14_n05_005]
    exact evaluate_k14_n05_005
  have htracks : tracks 14 D_k14_n05_005 (scaleRows 300000 z_k14_n05_005) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_005 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 0) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k14_n05_005) (D := D_k14_n05_005)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_005 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 179008054604697558722485636697186304000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_005 i)) (Z := z_k14_n05_005) (D := D_k14_n05_005) (t := plan_k14_n05_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_005 htracks
  exact hp.trans (price_k14_n05_005 hdet)

#print axioms rows_k14_n05_005

#print axioms normalized_k14_n05_005

#print axioms height_k14_n05_005

#print axioms evaluate_k14_n05_005

#print axioms chopped_k14_n05_005

#print axioms price_k14_n05_005

#print axioms sheet_k14_n05_005

def z_k14_n05_006 : intRows 5 := ![![29079,29079,29079,29079,33684],![29200,29200,29200,31200,31200],![29700,29700,29700,29700,31200],![29079,29907,29907,29907,31200],![29079,29079,30321,30321,31200]]

def a_k14_n05_006 : digs 5 := ![9126000000000000,9126000000000000,9126000000000000,9126000000000000,9126000000000000]

def plan_k14_n05_006 : MidPlan 5 3 := (.node 0 1 (.node 1 2 (.node 0 4 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k14_n05_006 : ∀ i, ∑ j, z_k14_n05_006 i j = 150000 := by
  decide +kernel

theorem normalized_k14_n05_006 : normalized (scaleRows 150000 z_k14_n05_006) :=
  normalized_of_rows (by decide) rows_k14_n05_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_006 : a_k14_n05_006 = fun i => ExtD.bitHeight 14 18290559 0 5 150000 (z_k14_n05_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_006 : wideNumer (10^18) plan_k14_n05_006 150000 z_k14_n05_006 a_k14_n05_006 = some 44738413034164723848509114422542336000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_006 : Chopped (scaleRows 150000 z_k14_n05_006) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 14 18290559 0 5 150000 (z_k14_n05_006 i))) ((44738413034164723848509114422542336000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k14_n05_006]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_006

theorem price_k14_n05_006 (hdet : (fullMatrix (scaleRows 150000 z_k14_n05_006)).det = (-191586448800000000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k14_n05_006) * (normVol 4 * ((44738413034164723848509114422542336000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (5400121740:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_006 hdet (by decide +kernel)

theorem sheet_k14_n05_006 (hf : FiniteKK 14 4) {D_k14_n05_006 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_006)
    (hasc : D_k14_n05_006 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_006, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 0 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 150000 z_k14_n05_006)).det = (-191586448800000000:ℤ) / (150000^5:ℤ)) :
    sheet 14 (shell (scaleRows 150000 z_k14_n05_006) ∩ D_k14_n05_006) ≤ (5400121740:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_006 150000 z_k14_n05_006 (fun i => ExtD.bitHeight 14 18290559 0 5 150000 (z_k14_n05_006 i)) = some 44738413034164723848509114422542336000000000000000000000000 := by
    rw [←height_k14_n05_006]
    exact evaluate_k14_n05_006
  have htracks : tracks 14 D_k14_n05_006 (scaleRows 150000 z_k14_n05_006) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 14 18290559 0 5 150000 (z_k14_n05_006 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 0) (r := 5)
      (P := ExtD.parents5_3) (d := 150000) (Z := z_k14_n05_006) (D := D_k14_n05_006)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_006 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 44738413034164723848509114422542336000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 0 5 150000 (z_k14_n05_006 i)) (Z := z_k14_n05_006) (D := D_k14_n05_006) (t := plan_k14_n05_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_006 htracks
  exact hp.trans (price_k14_n05_006 hdet)

#print axioms rows_k14_n05_006

#print axioms normalized_k14_n05_006

#print axioms height_k14_n05_006

#print axioms evaluate_k14_n05_006

#print axioms chopped_k14_n05_006

#print axioms price_k14_n05_006

#print axioms sheet_k14_n05_006

def z_k14_n05_007 : intRows 5 := ![![120000,120000,120000,120000,120000],![116316,120921,120921,120921,120921],![116316,116316,122456,122456,122456],![116316,116316,117768,124800,124800],![116316,116316,121284,121284,124800]]

def a_k14_n05_007 : digs 5 := ![36504000000000000,36504000000000000,36504000000000000,36504000000000000,36504000000000000]

def plan_k14_n05_007 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k14_n05_007 : ∀ i, ∑ j, z_k14_n05_007 i j = 600000 := by
  decide +kernel

theorem normalized_k14_n05_007 : normalized (scaleRows 600000 z_k14_n05_007) :=
  normalized_of_rows (by decide) rows_k14_n05_007

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_007 : a_k14_n05_007 = fun i => ExtD.bitHeight 14 18290559 0 5 600000 (z_k14_n05_007 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_007 : wideNumer (10^18) plan_k14_n05_007 600000 z_k14_n05_007 a_k14_n05_007 = some 685580845428913865334987627921162240000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_007 : Chopped (scaleRows 600000 z_k14_n05_007) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 14 18290559 0 5 600000 (z_k14_n05_007 i))) ((685580845428913865334987627921162240000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k14_n05_007]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_007

theorem price_k14_n05_007 (hdet : (fullMatrix (scaleRows 600000 z_k14_n05_007)).det = (83889379133568000000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k14_n05_007) * (normVol 4 * ((685580845428913865334987627921162240000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (2211586370:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_007 hdet (by decide +kernel)

theorem sheet_k14_n05_007 (hf : FiniteKK 14 4) {D_k14_n05_007 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_007)
    (hasc : D_k14_n05_007 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_007, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 0 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k14_n05_007)).det = (83889379133568000000:ℤ) / (600000^5:ℤ)) :
    sheet 14 (shell (scaleRows 600000 z_k14_n05_007) ∩ D_k14_n05_007) ≤ (2211586370:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_007 600000 z_k14_n05_007 (fun i => ExtD.bitHeight 14 18290559 0 5 600000 (z_k14_n05_007 i)) = some 685580845428913865334987627921162240000000000000000000000000 := by
    rw [←height_k14_n05_007]
    exact evaluate_k14_n05_007
  have htracks : tracks 14 D_k14_n05_007 (scaleRows 600000 z_k14_n05_007) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 14 18290559 0 5 600000 (z_k14_n05_007 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 0) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k14_n05_007) (D := D_k14_n05_007)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_007 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 685580845428913865334987627921162240000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 0 5 600000 (z_k14_n05_007 i)) (Z := z_k14_n05_007) (D := D_k14_n05_007) (t := plan_k14_n05_007)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_007 htracks
  exact hp.trans (price_k14_n05_007 hdet)

#print axioms rows_k14_n05_007

#print axioms normalized_k14_n05_007

#print axioms height_k14_n05_007

#print axioms evaluate_k14_n05_007

#print axioms chopped_k14_n05_007

#print axioms price_k14_n05_007

#print axioms sheet_k14_n05_007

def z_k14_n05_008 : intRows 5 := ![![40000,40000,40000,40000,40000],![38772,40307,40307,40307,40307],![38772,39014,39014,41600,41600],![38772,38772,39256,41600,41600],![38772,38772,40428,40428,41600]]

def a_k14_n05_008 : digs 5 := ![12168000000000000,12168000000000000,12168000000000000,12168000000000000,12168000000000000]

def plan_k14_n05_008 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 2 4 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k14_n05_008 : ∀ i, ∑ j, z_k14_n05_008 i j = 200000 := by
  decide +kernel

theorem normalized_k14_n05_008 : normalized (scaleRows 200000 z_k14_n05_008) :=
  normalized_of_rows (by decide) rows_k14_n05_008

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_008 : a_k14_n05_008 = fun i => ExtD.bitHeight 14 18290559 0 5 200000 (z_k14_n05_008 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_008 : wideNumer (10^18) plan_k14_n05_008 200000 z_k14_n05_008 a_k14_n05_008 = some 76188814437340039935576889086124032000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_008 : Chopped (scaleRows 200000 z_k14_n05_008) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 14 18290559 0 5 200000 (z_k14_n05_008 i))) ((76188814437340039935576889086124032000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k14_n05_008]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_008

theorem price_k14_n05_008 (hdet : (fullMatrix (scaleRows 200000 z_k14_n05_008)).det = (-90067864339200000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k14_n05_008) * (normVol 4 * ((76188814437340039935576889086124032000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (577096065:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_008 hdet (by decide +kernel)

theorem sheet_k14_n05_008 (hf : FiniteKK 14 4) {D_k14_n05_008 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_008)
    (hasc : D_k14_n05_008 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_008, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 0 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k14_n05_008)).det = (-90067864339200000:ℤ) / (200000^5:ℤ)) :
    sheet 14 (shell (scaleRows 200000 z_k14_n05_008) ∩ D_k14_n05_008) ≤ (577096065:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_008 200000 z_k14_n05_008 (fun i => ExtD.bitHeight 14 18290559 0 5 200000 (z_k14_n05_008 i)) = some 76188814437340039935576889086124032000000000000000000000000 := by
    rw [←height_k14_n05_008]
    exact evaluate_k14_n05_008
  have htracks : tracks 14 D_k14_n05_008 (scaleRows 200000 z_k14_n05_008) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 14 18290559 0 5 200000 (z_k14_n05_008 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 0) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k14_n05_008) (D := D_k14_n05_008)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_008 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 76188814437340039935576889086124032000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 0 5 200000 (z_k14_n05_008 i)) (Z := z_k14_n05_008) (D := D_k14_n05_008) (t := plan_k14_n05_008)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_008 htracks
  exact hp.trans (price_k14_n05_008 hdet)

#print axioms rows_k14_n05_008

#print axioms normalized_k14_n05_008

#print axioms height_k14_n05_008

#print axioms evaluate_k14_n05_008

#print axioms chopped_k14_n05_008

#print axioms price_k14_n05_008

#print axioms sheet_k14_n05_008

def z_k14_n05_009 : intRows 5 := ![![40000,40000,40000,40000,40000],![38772,40307,40307,40307,40307],![38772,39014,39014,41600,41600],![38772,39876,39876,39876,41600],![38772,38772,40428,40428,41600]]

def a_k14_n05_009 : digs 5 := ![12168000000000000,12168000000000000,12168000000000000,12168000000000000,12168000000000000]

def plan_k14_n05_009 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k14_n05_009 : ∀ i, ∑ j, z_k14_n05_009 i j = 200000 := by
  decide +kernel

theorem normalized_k14_n05_009 : normalized (scaleRows 200000 z_k14_n05_009) :=
  normalized_of_rows (by decide) rows_k14_n05_009

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_009 : a_k14_n05_009 = fun i => ExtD.bitHeight 14 18290559 0 5 200000 (z_k14_n05_009 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_009 : wideNumer (10^18) plan_k14_n05_009 200000 z_k14_n05_009 a_k14_n05_009 = some 76170669178838513003400983411220480000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_009 : Chopped (scaleRows 200000 z_k14_n05_009) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 14 18290559 0 5 200000 (z_k14_n05_009 i))) ((76170669178838513003400983411220480000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k14_n05_009]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_009

theorem price_k14_n05_009 (hdet : (fullMatrix (scaleRows 200000 z_k14_n05_009)).det = (453309150297600000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k14_n05_009) * (normVol 4 * ((76170669178838513003400983411220480000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (2903817304:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_009 hdet (by decide +kernel)

theorem sheet_k14_n05_009 (hf : FiniteKK 14 4) {D_k14_n05_009 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_009)
    (hasc : D_k14_n05_009 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_009, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 0 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k14_n05_009)).det = (453309150297600000:ℤ) / (200000^5:ℤ)) :
    sheet 14 (shell (scaleRows 200000 z_k14_n05_009) ∩ D_k14_n05_009) ≤ (2903817304:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_009 200000 z_k14_n05_009 (fun i => ExtD.bitHeight 14 18290559 0 5 200000 (z_k14_n05_009 i)) = some 76170669178838513003400983411220480000000000000000000000000 := by
    rw [←height_k14_n05_009]
    exact evaluate_k14_n05_009
  have htracks : tracks 14 D_k14_n05_009 (scaleRows 200000 z_k14_n05_009) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 14 18290559 0 5 200000 (z_k14_n05_009 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 0) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k14_n05_009) (D := D_k14_n05_009)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_009 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 76170669178838513003400983411220480000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 0 5 200000 (z_k14_n05_009 i)) (Z := z_k14_n05_009) (D := D_k14_n05_009) (t := plan_k14_n05_009)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_009 htracks
  exact hp.trans (price_k14_n05_009 hdet)

#print axioms rows_k14_n05_009

#print axioms normalized_k14_n05_009

#print axioms height_k14_n05_009

#print axioms evaluate_k14_n05_009

#print axioms chopped_k14_n05_009

#print axioms price_k14_n05_009

#print axioms sheet_k14_n05_009

def z_k14_n05_010 : intRows 5 := ![![60000,60000,60000,60000,60000],![58400,58400,58400,62400,62400],![58158,58521,58521,62400,62400],![58158,58158,58884,62400,62400],![58158,58158,60642,60642,62400]]

def a_k14_n05_010 : digs 5 := ![18252000000000000,18252000000000000,18252000000000000,18252000000000000,18252000000000000]

def plan_k14_n05_010 : MidPlan 5 3 := (.node 0 3 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k14_n05_010 : ∀ i, ∑ j, z_k14_n05_010 i j = 300000 := by
  decide +kernel

theorem normalized_k14_n05_010 : normalized (scaleRows 300000 z_k14_n05_010) :=
  normalized_of_rows (by decide) rows_k14_n05_010

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_010 : a_k14_n05_010 = fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_010 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_010 : wideNumer (10^18) plan_k14_n05_010 300000 z_k14_n05_010 a_k14_n05_010 = some 171502450368458286952021513741240320000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_010 : Chopped (scaleRows 300000 z_k14_n05_010) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_010 i))) ((171502450368458286952021513741240320000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k14_n05_010]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_010

theorem price_k14_n05_010 (hdet : (fullMatrix (scaleRows 300000 z_k14_n05_010)).det = (111191952960000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k14_n05_010) * (normVol 4 * ((171502450368458286952021513741240320000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (93862455:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_010 hdet (by decide +kernel)

theorem sheet_k14_n05_010 (hf : FiniteKK 14 4) {D_k14_n05_010 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_010)
    (hasc : D_k14_n05_010 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_010, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 0 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k14_n05_010)).det = (111191952960000000:ℤ) / (300000^5:ℤ)) :
    sheet 14 (shell (scaleRows 300000 z_k14_n05_010) ∩ D_k14_n05_010) ≤ (93862455:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_010 300000 z_k14_n05_010 (fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_010 i)) = some 171502450368458286952021513741240320000000000000000000000000 := by
    rw [←height_k14_n05_010]
    exact evaluate_k14_n05_010
  have htracks : tracks 14 D_k14_n05_010 (scaleRows 300000 z_k14_n05_010) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_010 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 0) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k14_n05_010) (D := D_k14_n05_010)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_010 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 171502450368458286952021513741240320000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_010 i)) (Z := z_k14_n05_010) (D := D_k14_n05_010) (t := plan_k14_n05_010)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_010 htracks
  exact hp.trans (price_k14_n05_010 hdet)

#print axioms rows_k14_n05_010

#print axioms normalized_k14_n05_010

#print axioms height_k14_n05_010

#print axioms evaluate_k14_n05_010

#print axioms chopped_k14_n05_010

#print axioms price_k14_n05_010

#print axioms sheet_k14_n05_010

def z_k14_n05_011 : intRows 5 := ![![60000,60000,60000,60000,60000],![58400,58400,58400,62400,62400],![58158,58521,58521,62400,62400],![58158,59814,59814,59814,62400],![58158,58158,60642,60642,62400]]

def a_k14_n05_011 : digs 5 := ![18252000000000000,18252000000000000,18252000000000000,18252000000000000,18252000000000000]

def plan_k14_n05_011 : MidPlan 5 3 := (.node 0 2 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k14_n05_011 : ∀ i, ∑ j, z_k14_n05_011 i j = 300000 := by
  decide +kernel

theorem normalized_k14_n05_011 : normalized (scaleRows 300000 z_k14_n05_011) :=
  normalized_of_rows (by decide) rows_k14_n05_011

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_011 : a_k14_n05_011 = fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_011 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_011 : wideNumer (10^18) plan_k14_n05_011 300000 z_k14_n05_011 a_k14_n05_011 = some 171451892466013095339610121597749248000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_011 : Chopped (scaleRows 300000 z_k14_n05_011) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_011 i))) ((171451892466013095339610121597749248000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k14_n05_011]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_011

theorem price_k14_n05_011 (hdet : (fullMatrix (scaleRows 300000 z_k14_n05_011)).det = (-559626122880000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k14_n05_011) * (normVol 4 * ((171451892466013095339610121597749248000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (472267958:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_011 hdet (by decide +kernel)

theorem sheet_k14_n05_011 (hf : FiniteKK 14 4) {D_k14_n05_011 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_011)
    (hasc : D_k14_n05_011 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_011, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 0 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k14_n05_011)).det = (-559626122880000000:ℤ) / (300000^5:ℤ)) :
    sheet 14 (shell (scaleRows 300000 z_k14_n05_011) ∩ D_k14_n05_011) ≤ (472267958:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_011 300000 z_k14_n05_011 (fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_011 i)) = some 171451892466013095339610121597749248000000000000000000000000 := by
    rw [←height_k14_n05_011]
    exact evaluate_k14_n05_011
  have htracks : tracks 14 D_k14_n05_011 (scaleRows 300000 z_k14_n05_011) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_011 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 0) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k14_n05_011) (D := D_k14_n05_011)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_011 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 171451892466013095339610121597749248000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 0 5 300000 (z_k14_n05_011 i)) (Z := z_k14_n05_011) (D := D_k14_n05_011) (t := plan_k14_n05_011)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_011 htracks
  exact hp.trans (price_k14_n05_011 hdet)

#print axioms rows_k14_n05_011

#print axioms normalized_k14_n05_011

#print axioms height_k14_n05_011

#print axioms evaluate_k14_n05_011

#print axioms chopped_k14_n05_011

#print axioms price_k14_n05_011

#print axioms sheet_k14_n05_011

def z_k14_n05_012 : intRows 5 := ![![30000,30000,30000,30000,30000],![29200,29200,29200,31200,31200],![29700,29700,29700,29700,31200],![29079,29907,29907,29907,31200],![29079,29079,30321,30321,31200]]

def a_k14_n05_012 : digs 5 := ![9126000000000000,9126000000000000,9126000000000000,9126000000000000,9126000000000000]

def plan_k14_n05_012 : MidPlan 5 3 := (.node 0 1 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k14_n05_012 : ∀ i, ∑ j, z_k14_n05_012 i j = 150000 := by
  decide +kernel

theorem normalized_k14_n05_012 : normalized (scaleRows 150000 z_k14_n05_012) :=
  normalized_of_rows (by decide) rows_k14_n05_012

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_012 : a_k14_n05_012 = fun i => ExtD.bitHeight 14 18290559 0 5 150000 (z_k14_n05_012 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_012 : wideNumer (10^18) plan_k14_n05_012 150000 z_k14_n05_012 a_k14_n05_012 = some 42849997259588888072622530257271808000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_012 : Chopped (scaleRows 150000 z_k14_n05_012) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 14 18290559 0 5 150000 (z_k14_n05_012 i))) ((42849997259588888072622530257271808000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k14_n05_012]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_012

theorem price_k14_n05_012 (hdet : (fullMatrix (scaleRows 150000 z_k14_n05_012)).det = (92553840000000000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k14_n05_012) * (normVol 4 * ((42849997259588888072622530257271808000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (2498638509:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_012 hdet (by decide +kernel)

theorem sheet_k14_n05_012 (hf : FiniteKK 14 4) {D_k14_n05_012 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_012)
    (hasc : D_k14_n05_012 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_012, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 0 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 150000 z_k14_n05_012)).det = (92553840000000000:ℤ) / (150000^5:ℤ)) :
    sheet 14 (shell (scaleRows 150000 z_k14_n05_012) ∩ D_k14_n05_012) ≤ (2498638509:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_012 150000 z_k14_n05_012 (fun i => ExtD.bitHeight 14 18290559 0 5 150000 (z_k14_n05_012 i)) = some 42849997259588888072622530257271808000000000000000000000000 := by
    rw [←height_k14_n05_012]
    exact evaluate_k14_n05_012
  have htracks : tracks 14 D_k14_n05_012 (scaleRows 150000 z_k14_n05_012) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 14 18290559 0 5 150000 (z_k14_n05_012 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 0) (r := 5)
      (P := ExtD.parents5_3) (d := 150000) (Z := z_k14_n05_012) (D := D_k14_n05_012)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_012 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 42849997259588888072622530257271808000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 0 5 150000 (z_k14_n05_012 i)) (Z := z_k14_n05_012) (D := D_k14_n05_012) (t := plan_k14_n05_012)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_012 htracks
  exact hp.trans (price_k14_n05_012 hdet)

#print axioms rows_k14_n05_012

#print axioms normalized_k14_n05_012

#print axioms height_k14_n05_012

#print axioms evaluate_k14_n05_012

#print axioms chopped_k14_n05_012

#print axioms price_k14_n05_012

#print axioms sheet_k14_n05_012

def z_k14_n05_013 : intRows 5 := ![![12676,21831,21831,21831,21831],![16800,20800,20800,20800,20800],![13707,20800,21831,21831,21831],![14738,20800,20800,21831,21831],![14738,20800,20800,20800,22862]]

def a_k14_n05_013 : digs 5 := ![1908000000000000,1908000000000000,1908000000000000,1908000000000000,1908000000000000]

def plan_k14_n05_013 : MidPlan 5 3 := (.node 0 1 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k14_n05_013 : ∀ i, ∑ j, z_k14_n05_013 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_013 : normalized (scaleRows 100000 z_k14_n05_013) :=
  normalized_of_rows (by decide) rows_k14_n05_013

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_013 : a_k14_n05_013 = fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_013 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_013 : wideNumer (10^18) plan_k14_n05_013 100000 z_k14_n05_013 a_k14_n05_013 = some 2666980309921515320422132478601216000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_013 : Chopped (scaleRows 100000 z_k14_n05_013) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_013 i))) ((2666980309921515320422132478601216000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_013]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_013

theorem price_k14_n05_013 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_013)).det = (-225977217504200000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_013) * (normVol 4 * ((2666980309921515320422132478601216000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (6487561203:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_013 hdet (by decide +kernel)

theorem sheet_k14_n05_013 (hf : FiniteKK 14 4) {D_k14_n05_013 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_013)
    (hasc : D_k14_n05_013 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_013, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_013)).det = (-225977217504200000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_013) ∩ D_k14_n05_013) ≤ (6487561203:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_013 100000 z_k14_n05_013 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_013 i)) = some 2666980309921515320422132478601216000000000000000000000000 := by
    rw [←height_k14_n05_013]
    exact evaluate_k14_n05_013
  have htracks : tracks 14 D_k14_n05_013 (scaleRows 100000 z_k14_n05_013) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_013 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_013) (D := D_k14_n05_013)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_013 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 2666980309921515320422132478601216000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_013 i)) (Z := z_k14_n05_013) (D := D_k14_n05_013) (t := plan_k14_n05_013)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_013 htracks
  exact hp.trans (price_k14_n05_013 hdet)

#print axioms rows_k14_n05_013

#print axioms normalized_k14_n05_013

#print axioms height_k14_n05_013

#print axioms evaluate_k14_n05_013

#print axioms chopped_k14_n05_013

#print axioms price_k14_n05_013

#print axioms sheet_k14_n05_013

def z_k14_n05_014 : intRows 5 := ![![15121,19386,21831,21831,21831],![16800,20800,20800,20800,20800],![13707,20800,21831,21831,21831],![14738,20800,20800,21831,21831],![14738,20800,20800,20800,22862]]

def a_k14_n05_014 : digs 5 := ![1908000000000000,1908000000000000,1908000000000000,1908000000000000,1908000000000000]

def plan_k14_n05_014 : MidPlan 5 3 := (.node 1 2 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 4 (.node 0 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k14_n05_014 : ∀ i, ∑ j, z_k14_n05_014 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_014 : normalized (scaleRows 100000 z_k14_n05_014) :=
  normalized_of_rows (by decide) rows_k14_n05_014

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_014 : a_k14_n05_014 = fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_014 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_014 : wideNumer (10^18) plan_k14_n05_014 100000 z_k14_n05_014 a_k14_n05_014 = some 2564408277281065278654114473263104000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_014 : Chopped (scaleRows 100000 z_k14_n05_014) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_014 i))) ((2564408277281065278654114473263104000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_014]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_014

theorem price_k14_n05_014 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_014)).det = (309924137294800000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_014) * (normVol 4 * ((2564408277281065278654114473263104000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (8555385293:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_014 hdet (by decide +kernel)

theorem sheet_k14_n05_014 (hf : FiniteKK 14 4) {D_k14_n05_014 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_014)
    (hasc : D_k14_n05_014 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_014, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_014)).det = (309924137294800000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_014) ∩ D_k14_n05_014) ≤ (8555385293:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_014 100000 z_k14_n05_014 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_014 i)) = some 2564408277281065278654114473263104000000000000000000000000 := by
    rw [←height_k14_n05_014]
    exact evaluate_k14_n05_014
  have htracks : tracks 14 D_k14_n05_014 (scaleRows 100000 z_k14_n05_014) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_014 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_014) (D := D_k14_n05_014)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_014 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 2564408277281065278654114473263104000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_014 i)) (Z := z_k14_n05_014) (D := D_k14_n05_014) (t := plan_k14_n05_014)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_014 htracks
  exact hp.trans (price_k14_n05_014 hdet)

#print axioms rows_k14_n05_014

#print axioms normalized_k14_n05_014

#print axioms height_k14_n05_014

#print axioms evaluate_k14_n05_014

#print axioms chopped_k14_n05_014

#print axioms price_k14_n05_014

#print axioms sheet_k14_n05_014

def z_k14_n05_015 : intRows 5 := ![![15121,19386,21831,21831,21831],![16800,20800,20800,20800,20800],![14738,20800,20800,21831,21831],![14738,20800,20800,20800,22862],![16152,19386,20800,20800,22862]]

def a_k14_n05_015 : digs 5 := ![1908000000000000,1908000000000000,1908000000000000,1908000000000000,1908000000000000]

def plan_k14_n05_015 : MidPlan 5 3 := (.node 1 3 (.node 2 4 (.node 0 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 2 4 .leaf .leaf)))

theorem rows_k14_n05_015 : ∀ i, ∑ j, z_k14_n05_015 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_015 : normalized (scaleRows 100000 z_k14_n05_015) :=
  normalized_of_rows (by decide) rows_k14_n05_015

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_015 : a_k14_n05_015 = fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_015 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_015 : wideNumer (10^18) plan_k14_n05_015 100000 z_k14_n05_015 a_k14_n05_015 = some 2472789366033826523164270811062272000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_015 : Chopped (scaleRows 100000 z_k14_n05_015) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_015 i))) ((2472789366033826523164270811062272000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_015]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_015

theorem price_k14_n05_015 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_015)).det = (-309924137294800000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_015) * (normVol 4 * ((2472789366033826523164270811062272000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (8249726053:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_015 hdet (by decide +kernel)

theorem sheet_k14_n05_015 (hf : FiniteKK 14 4) {D_k14_n05_015 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_015)
    (hasc : D_k14_n05_015 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_015, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_015)).det = (-309924137294800000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_015) ∩ D_k14_n05_015) ≤ (8249726053:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_015 100000 z_k14_n05_015 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_015 i)) = some 2472789366033826523164270811062272000000000000000000000000 := by
    rw [←height_k14_n05_015]
    exact evaluate_k14_n05_015
  have htracks : tracks 14 D_k14_n05_015 (scaleRows 100000 z_k14_n05_015) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_015 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_015) (D := D_k14_n05_015)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_015 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 2472789366033826523164270811062272000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_015 i)) (Z := z_k14_n05_015) (D := D_k14_n05_015) (t := plan_k14_n05_015)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_015 htracks
  exact hp.trans (price_k14_n05_015 hdet)

#print axioms rows_k14_n05_015

#print axioms normalized_k14_n05_015

#print axioms height_k14_n05_015

#print axioms evaluate_k14_n05_015

#print axioms chopped_k14_n05_015

#print axioms price_k14_n05_015

#print axioms sheet_k14_n05_015

def z_k14_n05_016 : intRows 5 := ![![15121,19386,21831,21831,21831],![16800,20800,20800,20800,20800],![14738,20800,20800,21831,21831],![16152,19386,20800,21831,21831],![16152,19386,20800,20800,22862]]

def a_k14_n05_016 : digs 5 := ![1908000000000000,1908000000000000,1908000000000000,1908000000000000,1908000000000000]

def plan_k14_n05_016 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 2 4 (.node 0 4 .leaf .leaf) (.node 2 3 .leaf .leaf)))

theorem rows_k14_n05_016 : ∀ i, ∑ j, z_k14_n05_016 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_016 : normalized (scaleRows 100000 z_k14_n05_016) :=
  normalized_of_rows (by decide) rows_k14_n05_016

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_016 : a_k14_n05_016 = fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_016 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_016 : wideNumer (10^18) plan_k14_n05_016 100000 z_k14_n05_016 a_k14_n05_016 = some 2457164016860916651442494526642176000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_016 : Chopped (scaleRows 100000 z_k14_n05_016) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_016 i))) ((2457164016860916651442494526642176000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_016]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_016

theorem price_k14_n05_016 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_016)).det = (309924137294800000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_016) * (normVol 4 * ((2457164016860916651442494526642176000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (8197596724:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_016 hdet (by decide +kernel)

theorem sheet_k14_n05_016 (hf : FiniteKK 14 4) {D_k14_n05_016 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_016)
    (hasc : D_k14_n05_016 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_016, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_016)).det = (309924137294800000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_016) ∩ D_k14_n05_016) ≤ (8197596724:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_016 100000 z_k14_n05_016 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_016 i)) = some 2457164016860916651442494526642176000000000000000000000000 := by
    rw [←height_k14_n05_016]
    exact evaluate_k14_n05_016
  have htracks : tracks 14 D_k14_n05_016 (scaleRows 100000 z_k14_n05_016) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_016 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_016) (D := D_k14_n05_016)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_016 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 2457164016860916651442494526642176000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_016 i)) (Z := z_k14_n05_016) (D := D_k14_n05_016) (t := plan_k14_n05_016)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_016 htracks
  exact hp.trans (price_k14_n05_016 hdet)

#print axioms rows_k14_n05_016

#print axioms normalized_k14_n05_016

#print axioms height_k14_n05_016

#print axioms evaluate_k14_n05_016

#print axioms chopped_k14_n05_016

#print axioms price_k14_n05_016

#print axioms sheet_k14_n05_016

def z_k14_n05_017 : intRows 5 := ![![15121,19386,21831,21831,21831],![16800,20800,20800,20800,20800],![18214,19386,20800,20800,20800],![16152,19386,20800,21831,21831],![16152,19386,20800,20800,22862]]

def a_k14_n05_017 : digs 5 := ![1908000000000000,1908000000000000,1908000000000000,1908000000000000,1908000000000000]

def plan_k14_n05_017 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k14_n05_017 : ∀ i, ∑ j, z_k14_n05_017 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_017 : normalized (scaleRows 100000 z_k14_n05_017) :=
  normalized_of_rows (by decide) rows_k14_n05_017

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_017 : a_k14_n05_017 = fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_017 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_017 : wideNumer (10^18) plan_k14_n05_017 100000 z_k14_n05_017 a_k14_n05_017 = some 2310219487682529928868185231288320000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_017 : Chopped (scaleRows 100000 z_k14_n05_017) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_017 i))) ((2310219487682529928868185231288320000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_017]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_017

theorem price_k14_n05_017 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_017)).det = (-309924137294800000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_017) * (normVol 4 * ((2310219487682529928868185231288320000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (7707360019:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_017 hdet (by decide +kernel)

theorem sheet_k14_n05_017 (hf : FiniteKK 14 4) {D_k14_n05_017 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_017)
    (hasc : D_k14_n05_017 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_017, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_017)).det = (-309924137294800000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_017) ∩ D_k14_n05_017) ≤ (7707360019:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_017 100000 z_k14_n05_017 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_017 i)) = some 2310219487682529928868185231288320000000000000000000000000 := by
    rw [←height_k14_n05_017]
    exact evaluate_k14_n05_017
  have htracks : tracks 14 D_k14_n05_017 (scaleRows 100000 z_k14_n05_017) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_017 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_017) (D := D_k14_n05_017)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_017 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 2310219487682529928868185231288320000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_017 i)) (Z := z_k14_n05_017) (D := D_k14_n05_017) (t := plan_k14_n05_017)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_017 htracks
  exact hp.trans (price_k14_n05_017 hdet)

#print axioms rows_k14_n05_017

#print axioms normalized_k14_n05_017

#print axioms height_k14_n05_017

#print axioms evaluate_k14_n05_017

#print axioms chopped_k14_n05_017

#print axioms price_k14_n05_017

#print axioms sheet_k14_n05_017

def z_k14_n05_018 : intRows 5 := ![![19386,19386,19386,20921,20921],![16800,20800,20800,20800,20800],![14738,20800,20800,21831,21831],![14738,20800,20800,20800,22862],![16152,19386,20800,20800,22862]]

def a_k14_n05_018 : digs 5 := ![1908000000000000,1908000000000000,1908000000000000,1908000000000000,1908000000000000]

def plan_k14_n05_018 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k14_n05_018 : ∀ i, ∑ j, z_k14_n05_018 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_018 : normalized (scaleRows 100000 z_k14_n05_018) :=
  normalized_of_rows (by decide) rows_k14_n05_018

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_018 : a_k14_n05_018 = fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_018 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_018 : wideNumer (10^18) plan_k14_n05_018 100000 z_k14_n05_018 a_k14_n05_018 = some 2267246151560809928256956448307200000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_018 : Chopped (scaleRows 100000 z_k14_n05_018) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_018 i))) ((2267246151560809928256956448307200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_018]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_018

theorem price_k14_n05_018 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_018)).det = (425055994311200000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_018) * (normVol 4 * ((2267246151560809928256956448307200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (10373894342:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_018 hdet (by decide +kernel)

theorem sheet_k14_n05_018 (hf : FiniteKK 14 4) {D_k14_n05_018 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_018)
    (hasc : D_k14_n05_018 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_018, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_018)).det = (425055994311200000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_018) ∩ D_k14_n05_018) ≤ (10373894342:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_018 100000 z_k14_n05_018 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_018 i)) = some 2267246151560809928256956448307200000000000000000000000000 := by
    rw [←height_k14_n05_018]
    exact evaluate_k14_n05_018
  have htracks : tracks 14 D_k14_n05_018 (scaleRows 100000 z_k14_n05_018) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_018 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_018) (D := D_k14_n05_018)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_018 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 2267246151560809928256956448307200000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_018 i)) (Z := z_k14_n05_018) (D := D_k14_n05_018) (t := plan_k14_n05_018)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_018 htracks
  exact hp.trans (price_k14_n05_018 hdet)

#print axioms rows_k14_n05_018

#print axioms normalized_k14_n05_018

#print axioms height_k14_n05_018

#print axioms evaluate_k14_n05_018

#print axioms chopped_k14_n05_018

#print axioms price_k14_n05_018

#print axioms sheet_k14_n05_018

def z_k14_n05_019 : intRows 5 := ![![19386,19386,19386,20921,20921],![16800,20800,20800,20800,20800],![14738,20800,20800,21831,21831],![16152,19386,20800,21831,21831],![16152,19386,20800,20800,22862]]

def a_k14_n05_019 : digs 5 := ![1908000000000000,1908000000000000,1908000000000000,1908000000000000,1908000000000000]

def plan_k14_n05_019 : MidPlan 5 3 := (.node 0 2 (.node 0 2 (.node 1 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k14_n05_019 : ∀ i, ∑ j, z_k14_n05_019 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_019 : normalized (scaleRows 100000 z_k14_n05_019) :=
  normalized_of_rows (by decide) rows_k14_n05_019

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_019 : a_k14_n05_019 = fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_019 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_019 : wideNumer (10^18) plan_k14_n05_019 100000 z_k14_n05_019 a_k14_n05_019 = some 2257078071677430766954911093098496000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_019 : Chopped (scaleRows 100000 z_k14_n05_019) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_019 i))) ((2257078071677430766954911093098496000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_019]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_019

theorem price_k14_n05_019 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_019)).det = (-425055994311200000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_019) * (normVol 4 * ((2257078071677430766954911093098496000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (10327369801:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_019 hdet (by decide +kernel)

theorem sheet_k14_n05_019 (hf : FiniteKK 14 4) {D_k14_n05_019 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_019)
    (hasc : D_k14_n05_019 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_019, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_019)).det = (-425055994311200000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_019) ∩ D_k14_n05_019) ≤ (10327369801:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_019 100000 z_k14_n05_019 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_019 i)) = some 2257078071677430766954911093098496000000000000000000000000 := by
    rw [←height_k14_n05_019]
    exact evaluate_k14_n05_019
  have htracks : tracks 14 D_k14_n05_019 (scaleRows 100000 z_k14_n05_019) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_019 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_019) (D := D_k14_n05_019)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_019 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 2257078071677430766954911093098496000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_019 i)) (Z := z_k14_n05_019) (D := D_k14_n05_019) (t := plan_k14_n05_019)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_019 htracks
  exact hp.trans (price_k14_n05_019 hdet)

#print axioms rows_k14_n05_019

#print axioms normalized_k14_n05_019

#print axioms height_k14_n05_019

#print axioms evaluate_k14_n05_019

#print axioms chopped_k14_n05_019

#print axioms price_k14_n05_019

#print axioms sheet_k14_n05_019

def z_k14_n05_020 : intRows 5 := ![![19386,19386,19386,20921,20921],![16800,20800,20800,20800,20800],![18214,19386,20800,20800,20800],![16152,19386,20800,21831,21831],![16152,19386,20800,20800,22862]]

def a_k14_n05_020 : digs 5 := ![1908000000000000,1908000000000000,1908000000000000,1908000000000000,1908000000000000]

def plan_k14_n05_020 : MidPlan 5 3 := (.node 0 4 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k14_n05_020 : ∀ i, ∑ j, z_k14_n05_020 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_020 : normalized (scaleRows 100000 z_k14_n05_020) :=
  normalized_of_rows (by decide) rows_k14_n05_020

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_020 : a_k14_n05_020 = fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_020 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_020 : wideNumer (10^18) plan_k14_n05_020 100000 z_k14_n05_020 a_k14_n05_020 = some 2125125288076773892786602150555648000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_020 : Chopped (scaleRows 100000 z_k14_n05_020) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_020 i))) ((2125125288076773892786602150555648000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_020]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_020

theorem price_k14_n05_020 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_020)).det = (425055994311200000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_020) * (normVol 4 * ((2125125288076773892786602150555648000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (9723613462:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_020 hdet (by decide +kernel)

theorem sheet_k14_n05_020 (hf : FiniteKK 14 4) {D_k14_n05_020 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_020)
    (hasc : D_k14_n05_020 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_020, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_020)).det = (425055994311200000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_020) ∩ D_k14_n05_020) ≤ (9723613462:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_020 100000 z_k14_n05_020 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_020 i)) = some 2125125288076773892786602150555648000000000000000000000000 := by
    rw [←height_k14_n05_020]
    exact evaluate_k14_n05_020
  have htracks : tracks 14 D_k14_n05_020 (scaleRows 100000 z_k14_n05_020) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_020 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_020) (D := D_k14_n05_020)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_020 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 2125125288076773892786602150555648000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_020 i)) (Z := z_k14_n05_020) (D := D_k14_n05_020) (t := plan_k14_n05_020)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_020 htracks
  exact hp.trans (price_k14_n05_020 hdet)

#print axioms rows_k14_n05_020

#print axioms normalized_k14_n05_020

#print axioms height_k14_n05_020

#print axioms evaluate_k14_n05_020

#print axioms chopped_k14_n05_020

#print axioms price_k14_n05_020

#print axioms sheet_k14_n05_020

def z_k14_n05_021 : intRows 5 := ![![19386,19386,19386,20921,20921],![17566,19386,19386,21831,21831],![14738,20800,20800,21831,21831],![14738,20800,20800,20800,22862],![16152,19386,20800,20800,22862]]

def a_k14_n05_021 : digs 5 := ![1908000000000000,1908000000000000,1908000000000000,1908000000000000,1908000000000000]

def plan_k14_n05_021 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 0 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k14_n05_021 : ∀ i, ∑ j, z_k14_n05_021 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_021 : normalized (scaleRows 100000 z_k14_n05_021) :=
  normalized_of_rows (by decide) rows_k14_n05_021

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_021 : a_k14_n05_021 = fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_021 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_021 : wideNumer (10^18) plan_k14_n05_021 100000 z_k14_n05_021 a_k14_n05_021 = some 2383054919018432240591093166802944000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_021 : Chopped (scaleRows 100000 z_k14_n05_021) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_021 i))) ((2383054919018432240591093166802944000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_021]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_021

theorem price_k14_n05_021 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_021)).det = (-375170664232000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_021) * (normVol 4 * ((2383054919018432240591093166802944000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (9624095527:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_021 hdet (by decide +kernel)

theorem sheet_k14_n05_021 (hf : FiniteKK 14 4) {D_k14_n05_021 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_021)
    (hasc : D_k14_n05_021 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_021, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_021)).det = (-375170664232000000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_021) ∩ D_k14_n05_021) ≤ (9624095527:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_021 100000 z_k14_n05_021 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_021 i)) = some 2383054919018432240591093166802944000000000000000000000000 := by
    rw [←height_k14_n05_021]
    exact evaluate_k14_n05_021
  have htracks : tracks 14 D_k14_n05_021 (scaleRows 100000 z_k14_n05_021) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_021 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_021) (D := D_k14_n05_021)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_021 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 2383054919018432240591093166802944000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_021 i)) (Z := z_k14_n05_021) (D := D_k14_n05_021) (t := plan_k14_n05_021)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_021 htracks
  exact hp.trans (price_k14_n05_021 hdet)

#print axioms rows_k14_n05_021

#print axioms normalized_k14_n05_021

#print axioms height_k14_n05_021

#print axioms evaluate_k14_n05_021

#print axioms chopped_k14_n05_021

#print axioms price_k14_n05_021

#print axioms sheet_k14_n05_021

def z_k14_n05_022 : intRows 5 := ![![19386,19386,19386,20921,20921],![17566,19386,19386,21831,21831],![14738,20800,20800,21831,21831],![16152,19386,20800,21831,21831],![16152,19386,20800,20800,22862]]

def a_k14_n05_022 : digs 5 := ![1908000000000000,1908000000000000,1908000000000000,1908000000000000,1908000000000000]

def plan_k14_n05_022 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k14_n05_022 : ∀ i, ∑ j, z_k14_n05_022 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_022 : normalized (scaleRows 100000 z_k14_n05_022) :=
  normalized_of_rows (by decide) rows_k14_n05_022

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_022 : a_k14_n05_022 = fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_022 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_022 : wideNumer (10^18) plan_k14_n05_022 100000 z_k14_n05_022 a_k14_n05_022 = some 2374015892685492808484500125321216000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_022 : Chopped (scaleRows 100000 z_k14_n05_022) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_022 i))) ((2374015892685492808484500125321216000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_022]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_022

theorem price_k14_n05_022 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_022)).det = (375170664232000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_022) * (normVol 4 * ((2374015892685492808484500125321216000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (9587590933:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_022 hdet (by decide +kernel)

theorem sheet_k14_n05_022 (hf : FiniteKK 14 4) {D_k14_n05_022 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_022)
    (hasc : D_k14_n05_022 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_022, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_022)).det = (375170664232000000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_022) ∩ D_k14_n05_022) ≤ (9587590933:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_022 100000 z_k14_n05_022 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_022 i)) = some 2374015892685492808484500125321216000000000000000000000000 := by
    rw [←height_k14_n05_022]
    exact evaluate_k14_n05_022
  have htracks : tracks 14 D_k14_n05_022 (scaleRows 100000 z_k14_n05_022) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_022 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_022) (D := D_k14_n05_022)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_022 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 2374015892685492808484500125321216000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_022 i)) (Z := z_k14_n05_022) (D := D_k14_n05_022) (t := plan_k14_n05_022)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_022 htracks
  exact hp.trans (price_k14_n05_022 hdet)

#print axioms rows_k14_n05_022

#print axioms normalized_k14_n05_022

#print axioms height_k14_n05_022

#print axioms evaluate_k14_n05_022

#print axioms chopped_k14_n05_022

#print axioms price_k14_n05_022

#print axioms sheet_k14_n05_022

def z_k14_n05_023 : intRows 5 := ![![19386,19386,19386,20921,20921],![17566,19386,19386,21831,21831],![14738,20800,20800,20800,22862],![16152,19386,20800,20800,22862],![17566,19386,19386,20800,22862]]

def a_k14_n05_023 : digs 5 := ![1908000000000000,1908000000000000,1908000000000000,1908000000000000,1908000000000000]

def plan_k14_n05_023 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k14_n05_023 : ∀ i, ∑ j, z_k14_n05_023 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_023 : normalized (scaleRows 100000 z_k14_n05_023) :=
  normalized_of_rows (by decide) rows_k14_n05_023

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_023 : a_k14_n05_023 = fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_023 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_023 : wideNumer (10^18) plan_k14_n05_023 100000 z_k14_n05_023 a_k14_n05_023 = some 2370541920973643848909153394073600000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_023 : Chopped (scaleRows 100000 z_k14_n05_023) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_023 i))) ((2370541920973643848909153394073600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_023]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_023

theorem price_k14_n05_023 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_023)).det = (375170664232000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_023) * (normVol 4 * ((2370541920973643848909153394073600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (9573561111:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_023 hdet (by decide +kernel)

theorem sheet_k14_n05_023 (hf : FiniteKK 14 4) {D_k14_n05_023 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_023)
    (hasc : D_k14_n05_023 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_023, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_023)).det = (375170664232000000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_023) ∩ D_k14_n05_023) ≤ (9573561111:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_023 100000 z_k14_n05_023 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_023 i)) = some 2370541920973643848909153394073600000000000000000000000000 := by
    rw [←height_k14_n05_023]
    exact evaluate_k14_n05_023
  have htracks : tracks 14 D_k14_n05_023 (scaleRows 100000 z_k14_n05_023) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_023 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_023) (D := D_k14_n05_023)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_023 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 2370541920973643848909153394073600000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_023 i)) (Z := z_k14_n05_023) (D := D_k14_n05_023) (t := plan_k14_n05_023)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_023 htracks
  exact hp.trans (price_k14_n05_023 hdet)

#print axioms rows_k14_n05_023

#print axioms normalized_k14_n05_023

#print axioms height_k14_n05_023

#print axioms evaluate_k14_n05_023

#print axioms chopped_k14_n05_023

#print axioms price_k14_n05_023

#print axioms sheet_k14_n05_023

def z_k14_n05_024 : intRows 5 := ![![19386,19386,19386,20921,20921],![16800,20800,20800,20800,20800],![19386,19507,19507,20800,20800],![19386,19386,19628,20800,20800],![19386,19386,19386,20800,21042]]

def a_k14_n05_024 : digs 5 := ![1908000000000000,1908000000000000,1908000000000000,1908000000000000,1908000000000000]

def plan_k14_n05_024 : MidPlan 5 3 := (.node 1 4 (.node 0 1 (.node 1 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k14_n05_024 : ∀ i, ∑ j, z_k14_n05_024 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_024 : normalized (scaleRows 100000 z_k14_n05_024) :=
  normalized_of_rows (by decide) rows_k14_n05_024

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_024 : a_k14_n05_024 = fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_024 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_024 : wideNumer (10^18) plan_k14_n05_024 100000 z_k14_n05_024 a_k14_n05_024 = some 1901271723319358632404329397866496000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_024 : Chopped (scaleRows 100000 z_k14_n05_024) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_024 i))) ((1901271723319358632404329397866496000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_024]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_024

theorem price_k14_n05_024 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_024)).det = (916251349200000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_024) * (normVol 4 * ((1901271723319358632404329397866496000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (18752356:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_024 hdet (by decide +kernel)

theorem sheet_k14_n05_024 (hf : FiniteKK 14 4) {D_k14_n05_024 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_024)
    (hasc : D_k14_n05_024 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_024, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_024)).det = (916251349200000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_024) ∩ D_k14_n05_024) ≤ (18752356:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_024 100000 z_k14_n05_024 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_024 i)) = some 1901271723319358632404329397866496000000000000000000000000 := by
    rw [←height_k14_n05_024]
    exact evaluate_k14_n05_024
  have htracks : tracks 14 D_k14_n05_024 (scaleRows 100000 z_k14_n05_024) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_024 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_024) (D := D_k14_n05_024)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_024 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 1901271723319358632404329397866496000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_024 i)) (Z := z_k14_n05_024) (D := D_k14_n05_024) (t := plan_k14_n05_024)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_024 htracks
  exact hp.trans (price_k14_n05_024 hdet)

#print axioms rows_k14_n05_024

#print axioms normalized_k14_n05_024

#print axioms height_k14_n05_024

#print axioms evaluate_k14_n05_024

#print axioms chopped_k14_n05_024

#print axioms price_k14_n05_024

#print axioms sheet_k14_n05_024

def z_k14_n05_025 : intRows 5 := ![![19386,19386,19386,20921,20921],![16800,20800,20800,20800,20800],![14738,20800,20800,20800,22862],![16152,19386,20800,20800,22862],![17566,19386,19386,20800,22862]]

def a_k14_n05_025 : digs 5 := ![1908000000000000,1908000000000000,1908000000000000,1908000000000000,1908000000000000]

def plan_k14_n05_025 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 3 (.node 1 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k14_n05_025 : ∀ i, ∑ j, z_k14_n05_025 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_025 : normalized (scaleRows 100000 z_k14_n05_025) :=
  normalized_of_rows (by decide) rows_k14_n05_025

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_025 : a_k14_n05_025 = fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_025 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_025 : wideNumer (10^18) plan_k14_n05_025 100000 z_k14_n05_025 a_k14_n05_025 = some 2253836433094572041236338788726784000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_025 : Chopped (scaleRows 100000 z_k14_n05_025) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_025 i))) ((2253836433094572041236338788726784000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_025]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_025

theorem price_k14_n05_025 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_025)).det = (-49885330079200000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_025) * (normVol 4 * ((2253836433094572041236338788726784000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (1210297809:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_025 hdet (by decide +kernel)

theorem sheet_k14_n05_025 (hf : FiniteKK 14 4) {D_k14_n05_025 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_025)
    (hasc : D_k14_n05_025 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_025, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_025)).det = (-49885330079200000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_025) ∩ D_k14_n05_025) ≤ (1210297809:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_025 100000 z_k14_n05_025 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_025 i)) = some 2253836433094572041236338788726784000000000000000000000000 := by
    rw [←height_k14_n05_025]
    exact evaluate_k14_n05_025
  have htracks : tracks 14 D_k14_n05_025 (scaleRows 100000 z_k14_n05_025) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_025 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_025) (D := D_k14_n05_025)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_025 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 2253836433094572041236338788726784000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_025 i)) (Z := z_k14_n05_025) (D := D_k14_n05_025) (t := plan_k14_n05_025)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_025 htracks
  exact hp.trans (price_k14_n05_025 hdet)

#print axioms rows_k14_n05_025

#print axioms normalized_k14_n05_025

#print axioms height_k14_n05_025

#print axioms evaluate_k14_n05_025

#print axioms chopped_k14_n05_025

#print axioms price_k14_n05_025

#print axioms sheet_k14_n05_025

def z_k14_n05_026 : intRows 5 := ![![19386,19386,19386,20921,20921],![16800,20800,20800,20800,20800],![18214,19386,20800,20800,20800],![19386,19386,19628,20800,20800],![19386,19386,19386,20800,21042]]

def a_k14_n05_026 : digs 5 := ![1908000000000000,1908000000000000,1908000000000000,1908000000000000,1908000000000000]

def plan_k14_n05_026 : MidPlan 5 3 := (.node 1 4 (.node 2 4 (.node 0 1 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k14_n05_026 : ∀ i, ∑ j, z_k14_n05_026 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_026 : normalized (scaleRows 100000 z_k14_n05_026) :=
  normalized_of_rows (by decide) rows_k14_n05_026

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_026 : a_k14_n05_026 = fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_026 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_026 : wideNumer (10^18) plan_k14_n05_026 100000 z_k14_n05_026 a_k14_n05_026 = some 1902747363155435860769525987284992000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_026 : Chopped (scaleRows 100000 z_k14_n05_026) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_026 i))) ((1902747363155435860769525987284992000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_026]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_026

theorem price_k14_n05_026 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_026)).det = (-4852636465600000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_026) * (normVol 4 * ((1902747363155435860769525987284992000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (99393021:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_026 hdet (by decide +kernel)

theorem sheet_k14_n05_026 (hf : FiniteKK 14 4) {D_k14_n05_026 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_026)
    (hasc : D_k14_n05_026 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_026, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_026)).det = (-4852636465600000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_026) ∩ D_k14_n05_026) ≤ (99393021:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_026 100000 z_k14_n05_026 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_026 i)) = some 1902747363155435860769525987284992000000000000000000000000 := by
    rw [←height_k14_n05_026]
    exact evaluate_k14_n05_026
  have htracks : tracks 14 D_k14_n05_026 (scaleRows 100000 z_k14_n05_026) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_026 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_026) (D := D_k14_n05_026)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_026 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 1902747363155435860769525987284992000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_026 i)) (Z := z_k14_n05_026) (D := D_k14_n05_026) (t := plan_k14_n05_026)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_026 htracks
  exact hp.trans (price_k14_n05_026 hdet)

#print axioms rows_k14_n05_026

#print axioms normalized_k14_n05_026

#print axioms height_k14_n05_026

#print axioms evaluate_k14_n05_026

#print axioms chopped_k14_n05_026

#print axioms price_k14_n05_026

#print axioms sheet_k14_n05_026

def z_k14_n05_027 : intRows 5 := ![![19386,19386,19386,20921,20921],![16800,20800,20800,20800,20800],![18214,19386,20800,20800,20800],![16152,19386,20800,20800,22862],![17566,19386,19386,20800,22862]]

def a_k14_n05_027 : digs 5 := ![1908000000000000,1908000000000000,1908000000000000,1908000000000000,1908000000000000]

def plan_k14_n05_027 : MidPlan 5 3 := (.node 0 3 (.node 1 4 (.node 2 3 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k14_n05_027 : ∀ i, ∑ j, z_k14_n05_027 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_027 : normalized (scaleRows 100000 z_k14_n05_027) :=
  normalized_of_rows (by decide) rows_k14_n05_027

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_027 : a_k14_n05_027 = fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_027 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_027 : wideNumer (10^18) plan_k14_n05_027 100000 z_k14_n05_027 a_k14_n05_027 = some 2121722382330149744454046989705216000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_027 : Chopped (scaleRows 100000 z_k14_n05_027) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_027 i))) ((2121722382330149744454046989705216000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_027]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_027

theorem price_k14_n05_027 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_027)).det = (49885330079200000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_027) * (normVol 4 * ((2121722382330149744454046989705216000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (1139353288:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_027 hdet (by decide +kernel)

theorem sheet_k14_n05_027 (hf : FiniteKK 14 4) {D_k14_n05_027 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_027)
    (hasc : D_k14_n05_027 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_027, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_027)).det = (49885330079200000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_027) ∩ D_k14_n05_027) ≤ (1139353288:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_027 100000 z_k14_n05_027 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_027 i)) = some 2121722382330149744454046989705216000000000000000000000000 := by
    rw [←height_k14_n05_027]
    exact evaluate_k14_n05_027
  have htracks : tracks 14 D_k14_n05_027 (scaleRows 100000 z_k14_n05_027) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_027 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_027) (D := D_k14_n05_027)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_027 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 2121722382330149744454046989705216000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_027 i)) (Z := z_k14_n05_027) (D := D_k14_n05_027) (t := plan_k14_n05_027)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_027 htracks
  exact hp.trans (price_k14_n05_027 hdet)

#print axioms rows_k14_n05_027

#print axioms normalized_k14_n05_027

#print axioms height_k14_n05_027

#print axioms evaluate_k14_n05_027

#print axioms chopped_k14_n05_027

#print axioms price_k14_n05_027

#print axioms sheet_k14_n05_027

def z_k14_n05_028 : intRows 5 := ![![19386,19386,19386,20921,20921],![16800,20800,20800,20800,20800],![18214,19386,20800,20800,20800],![19386,19386,19386,20800,21042],![17566,19386,19386,20800,22862]]

def a_k14_n05_028 : digs 5 := ![1908000000000000,1908000000000000,1908000000000000,1908000000000000,1908000000000000]

def plan_k14_n05_028 : MidPlan 5 3 := (.node 1 3 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k14_n05_028 : ∀ i, ∑ j, z_k14_n05_028 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_028 : normalized (scaleRows 100000 z_k14_n05_028) :=
  normalized_of_rows (by decide) rows_k14_n05_028

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_028 : a_k14_n05_028 = fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_028 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_028 : wideNumer (10^18) plan_k14_n05_028 100000 z_k14_n05_028 a_k14_n05_028 = some 2015435220904068874886359672307712000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_028 : Chopped (scaleRows 100000 z_k14_n05_028) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_028 i))) ((2015435220904068874886359672307712000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_028]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_028

theorem price_k14_n05_028 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_028)).det = (-44030698712000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_028) * (normVol 4 * ((2015435220904068874886359672307712000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (955259627:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_028 hdet (by decide +kernel)

theorem sheet_k14_n05_028 (hf : FiniteKK 14 4) {D_k14_n05_028 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_028)
    (hasc : D_k14_n05_028 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_028, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_028)).det = (-44030698712000000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_028) ∩ D_k14_n05_028) ≤ (955259627:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_028 100000 z_k14_n05_028 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_028 i)) = some 2015435220904068874886359672307712000000000000000000000000 := by
    rw [←height_k14_n05_028]
    exact evaluate_k14_n05_028
  have htracks : tracks 14 D_k14_n05_028 (scaleRows 100000 z_k14_n05_028) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_028 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_028) (D := D_k14_n05_028)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_028 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 2015435220904068874886359672307712000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_028 i)) (Z := z_k14_n05_028) (D := D_k14_n05_028) (t := plan_k14_n05_028)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_028 htracks
  exact hp.trans (price_k14_n05_028 hdet)

#print axioms rows_k14_n05_028

#print axioms normalized_k14_n05_028

#print axioms height_k14_n05_028

#print axioms evaluate_k14_n05_028

#print axioms chopped_k14_n05_028

#print axioms price_k14_n05_028

#print axioms sheet_k14_n05_028

def z_k14_n05_029 : intRows 5 := ![![9693,9693,9693,9693,11228],![8783,9693,9693,9693,12138],![7369,10400,10400,10400,11431],![8076,9693,10400,10400,11431],![8783,9693,9693,10400,11431]]

def a_k14_n05_029 : digs 5 := ![954000000000000,954000000000000,954000000000000,954000000000000,954000000000000]

def plan_k14_n05_029 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k14_n05_029 : ∀ i, ∑ j, z_k14_n05_029 i j = 50000 := by
  decide +kernel

theorem normalized_k14_n05_029 : normalized (scaleRows 50000 z_k14_n05_029) :=
  normalized_of_rows (by decide) rows_k14_n05_029

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_029 : a_k14_n05_029 = fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_029 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_029 : wideNumer (10^18) plan_k14_n05_029 50000 z_k14_n05_029 a_k14_n05_029 = some 642028809153708625226553679915008000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_029 : Chopped (scaleRows 50000 z_k14_n05_029) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_029 i))) ((642028809153708625226553679915008000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k14_n05_029]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_029

theorem price_k14_n05_029 (hdet : (fullMatrix (scaleRows 50000 z_k14_n05_029)).det = (-16079392556500000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k14_n05_029) * (normVol 4 * ((642028809153708625226553679915008000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (14224307285:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_029 hdet (by decide +kernel)

theorem sheet_k14_n05_029 (hf : FiniteKK 14 4) {D_k14_n05_029 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_029)
    (hasc : D_k14_n05_029 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_029, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k14_n05_029)).det = (-16079392556500000:ℤ) / (50000^5:ℤ)) :
    sheet 14 (shell (scaleRows 50000 z_k14_n05_029) ∩ D_k14_n05_029) ≤ (14224307285:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_029 50000 z_k14_n05_029 (fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_029 i)) = some 642028809153708625226553679915008000000000000000000000000 := by
    rw [←height_k14_n05_029]
    exact evaluate_k14_n05_029
  have htracks : tracks 14 D_k14_n05_029 (scaleRows 50000 z_k14_n05_029) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_029 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k14_n05_029) (D := D_k14_n05_029)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_029 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 642028809153708625226553679915008000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_029 i)) (Z := z_k14_n05_029) (D := D_k14_n05_029) (t := plan_k14_n05_029)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_029 htracks
  exact hp.trans (price_k14_n05_029 hdet)

#print axioms rows_k14_n05_029

#print axioms normalized_k14_n05_029

#print axioms height_k14_n05_029

#print axioms evaluate_k14_n05_029

#print axioms chopped_k14_n05_029

#print axioms price_k14_n05_029

#print axioms sheet_k14_n05_029

def z_k14_n05_030 : intRows 5 := ![![19386,19386,19386,19386,22456],![16800,20800,20800,20800,20800],![19386,19507,19507,20800,20800],![19386,19386,19628,20800,20800],![19386,19386,19386,20800,21042]]

def a_k14_n05_030 : digs 5 := ![1908000000000000,1908000000000000,1908000000000000,1908000000000000,1908000000000000]

def plan_k14_n05_030 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k14_n05_030 : ∀ i, ∑ j, z_k14_n05_030 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_030 : normalized (scaleRows 100000 z_k14_n05_030) :=
  normalized_of_rows (by decide) rows_k14_n05_030

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_030 : a_k14_n05_030 = fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_030 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_030 : wideNumer (10^18) plan_k14_n05_030 100000 z_k14_n05_030 a_k14_n05_030 = some 1971664155852946929051741016031232000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_030 : Chopped (scaleRows 100000 z_k14_n05_030) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_030 i))) ((1971664155852946929051741016031232000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_030]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_030

theorem price_k14_n05_030 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_030)).det = (-10707267832800000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_030) * (normVol 4 * ((1971664155852946929051741016031232000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (227252469:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_030 hdet (by decide +kernel)

theorem sheet_k14_n05_030 (hf : FiniteKK 14 4) {D_k14_n05_030 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_030)
    (hasc : D_k14_n05_030 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_030, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_030)).det = (-10707267832800000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_030) ∩ D_k14_n05_030) ≤ (227252469:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_030 100000 z_k14_n05_030 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_030 i)) = some 1971664155852946929051741016031232000000000000000000000000 := by
    rw [←height_k14_n05_030]
    exact evaluate_k14_n05_030
  have htracks : tracks 14 D_k14_n05_030 (scaleRows 100000 z_k14_n05_030) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_030 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_030) (D := D_k14_n05_030)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_030 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 1971664155852946929051741016031232000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_030 i)) (Z := z_k14_n05_030) (D := D_k14_n05_030) (t := plan_k14_n05_030)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_030 htracks
  exact hp.trans (price_k14_n05_030 hdet)

#print axioms rows_k14_n05_030

#print axioms normalized_k14_n05_030

#print axioms height_k14_n05_030

#print axioms evaluate_k14_n05_030

#print axioms chopped_k14_n05_030

#print axioms price_k14_n05_030

#print axioms sheet_k14_n05_030

def z_k14_n05_031 : intRows 5 := ![![9693,9693,9693,9693,11228],![8400,10400,10400,10400,10400],![7369,10400,10400,10400,11431],![8076,9693,10400,10400,11431],![8783,9693,9693,10400,11431]]

def a_k14_n05_031 : digs 5 := ![954000000000000,954000000000000,954000000000000,954000000000000,954000000000000]

def plan_k14_n05_031 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k14_n05_031 : ∀ i, ∑ j, z_k14_n05_031 i j = 50000 := by
  decide +kernel

theorem normalized_k14_n05_031 : normalized (scaleRows 50000 z_k14_n05_031) :=
  normalized_of_rows (by decide) rows_k14_n05_031

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_031 : a_k14_n05_031 = fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_031 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_031 : wideNumer (10^18) plan_k14_n05_031 50000 z_k14_n05_031 a_k14_n05_031 = some 584244536019233808141077676585984000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_031 : Chopped (scaleRows 50000 z_k14_n05_031) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_031 i))) ((584244536019233808141077676585984000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k14_n05_031]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_031

theorem price_k14_n05_031 (hdet : (fullMatrix (scaleRows 50000 z_k14_n05_031)).det = (18217421676650000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k14_n05_031) * (normVol 4 * ((584244536019233808141077676585984000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (14665218633:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_031 hdet (by decide +kernel)

theorem sheet_k14_n05_031 (hf : FiniteKK 14 4) {D_k14_n05_031 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_031)
    (hasc : D_k14_n05_031 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_031, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k14_n05_031)).det = (18217421676650000:ℤ) / (50000^5:ℤ)) :
    sheet 14 (shell (scaleRows 50000 z_k14_n05_031) ∩ D_k14_n05_031) ≤ (14665218633:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_031 50000 z_k14_n05_031 (fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_031 i)) = some 584244536019233808141077676585984000000000000000000000000 := by
    rw [←height_k14_n05_031]
    exact evaluate_k14_n05_031
  have htracks : tracks 14 D_k14_n05_031 (scaleRows 50000 z_k14_n05_031) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_031 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k14_n05_031) (D := D_k14_n05_031)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_031 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 584244536019233808141077676585984000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_031 i)) (Z := z_k14_n05_031) (D := D_k14_n05_031) (t := plan_k14_n05_031)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_031 htracks
  exact hp.trans (price_k14_n05_031 hdet)

#print axioms rows_k14_n05_031

#print axioms normalized_k14_n05_031

#print axioms height_k14_n05_031

#print axioms evaluate_k14_n05_031

#print axioms chopped_k14_n05_031

#print axioms price_k14_n05_031

#print axioms sheet_k14_n05_031

def z_k14_n05_032 : intRows 5 := ![![9693,9693,9693,9693,11228],![8400,10400,10400,10400,10400],![9107,9693,10400,10400,10400],![9693,9693,9814,10400,10400],![9693,9693,9693,10400,10521]]

def a_k14_n05_032 : digs 5 := ![954000000000000,954000000000000,954000000000000,954000000000000,954000000000000]

def plan_k14_n05_032 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k14_n05_032 : ∀ i, ∑ j, z_k14_n05_032 i j = 50000 := by
  decide +kernel

theorem normalized_k14_n05_032 : normalized (scaleRows 50000 z_k14_n05_032) :=
  normalized_of_rows (by decide) rows_k14_n05_032

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_032 : a_k14_n05_032 = fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_032 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_032 : wideNumer (10^18) plan_k14_n05_032 50000 z_k14_n05_032 a_k14_n05_032 = some 493284166126827290859957337253376000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_032 : Chopped (scaleRows 50000 z_k14_n05_032) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_032 i))) ((493284166126827290859957337253376000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k14_n05_032]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_032

theorem price_k14_n05_032 (hdet : (fullMatrix (scaleRows 50000 z_k14_n05_032)).det = (1772114659700000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k14_n05_032) * (normVol 4 * ((493284166126827290859957337253376000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (1204469938:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_032 hdet (by decide +kernel)

theorem sheet_k14_n05_032 (hf : FiniteKK 14 4) {D_k14_n05_032 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_032)
    (hasc : D_k14_n05_032 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_032, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k14_n05_032)).det = (1772114659700000:ℤ) / (50000^5:ℤ)) :
    sheet 14 (shell (scaleRows 50000 z_k14_n05_032) ∩ D_k14_n05_032) ≤ (1204469938:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_032 50000 z_k14_n05_032 (fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_032 i)) = some 493284166126827290859957337253376000000000000000000000000 := by
    rw [←height_k14_n05_032]
    exact evaluate_k14_n05_032
  have htracks : tracks 14 D_k14_n05_032 (scaleRows 50000 z_k14_n05_032) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_032 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k14_n05_032) (D := D_k14_n05_032)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_032 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 493284166126827290859957337253376000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_032 i)) (Z := z_k14_n05_032) (D := D_k14_n05_032) (t := plan_k14_n05_032)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_032 htracks
  exact hp.trans (price_k14_n05_032 hdet)

#print axioms rows_k14_n05_032

#print axioms normalized_k14_n05_032

#print axioms height_k14_n05_032

#print axioms evaluate_k14_n05_032

#print axioms chopped_k14_n05_032

#print axioms price_k14_n05_032

#print axioms sheet_k14_n05_032

def z_k14_n05_033 : intRows 5 := ![![9693,9693,9693,9693,11228],![8400,10400,10400,10400,10400],![9107,9693,10400,10400,10400],![8076,9693,10400,10400,11431],![8783,9693,9693,10400,11431]]

def a_k14_n05_033 : digs 5 := ![954000000000000,954000000000000,954000000000000,954000000000000,954000000000000]

def plan_k14_n05_033 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 3 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k14_n05_033 : ∀ i, ∑ j, z_k14_n05_033 i j = 50000 := by
  decide +kernel

theorem normalized_k14_n05_033 : normalized (scaleRows 50000 z_k14_n05_033) :=
  normalized_of_rows (by decide) rows_k14_n05_033

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_033 : a_k14_n05_033 = fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_033 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_033 : wideNumer (10^18) plan_k14_n05_033 50000 z_k14_n05_033 a_k14_n05_033 = some 550233978709896624843105290454528000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_033 : Chopped (scaleRows 50000 z_k14_n05_033) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_033 i))) ((550233978709896624843105290454528000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k14_n05_033]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_033

theorem price_k14_n05_033 (hdet : (fullMatrix (scaleRows 50000 z_k14_n05_033)).det = (-18217421676650000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k14_n05_033) * (normVol 4 * ((550233978709896624843105290454528000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (13811514015:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_033 hdet (by decide +kernel)

theorem sheet_k14_n05_033 (hf : FiniteKK 14 4) {D_k14_n05_033 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_033)
    (hasc : D_k14_n05_033 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_033, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k14_n05_033)).det = (-18217421676650000:ℤ) / (50000^5:ℤ)) :
    sheet 14 (shell (scaleRows 50000 z_k14_n05_033) ∩ D_k14_n05_033) ≤ (13811514015:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_033 50000 z_k14_n05_033 (fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_033 i)) = some 550233978709896624843105290454528000000000000000000000000 := by
    rw [←height_k14_n05_033]
    exact evaluate_k14_n05_033
  have htracks : tracks 14 D_k14_n05_033 (scaleRows 50000 z_k14_n05_033) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_033 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k14_n05_033) (D := D_k14_n05_033)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_033 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 550233978709896624843105290454528000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_033 i)) (Z := z_k14_n05_033) (D := D_k14_n05_033) (t := plan_k14_n05_033)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_033 htracks
  exact hp.trans (price_k14_n05_033 hdet)

#print axioms rows_k14_n05_033

#print axioms normalized_k14_n05_033

#print axioms height_k14_n05_033

#print axioms evaluate_k14_n05_033

#print axioms chopped_k14_n05_033

#print axioms price_k14_n05_033

#print axioms sheet_k14_n05_033

def z_k14_n05_034 : intRows 5 := ![![9693,9693,9693,9693,11228],![8400,10400,10400,10400,10400],![9107,9693,10400,10400,10400],![9693,9693,9693,10400,10521],![8783,9693,9693,10400,11431]]

def a_k14_n05_034 : digs 5 := ![954000000000000,954000000000000,954000000000000,954000000000000,954000000000000]

def plan_k14_n05_034 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 3 4 .leaf .leaf)))

theorem rows_k14_n05_034 : ∀ i, ∑ j, z_k14_n05_034 i j = 50000 := by
  decide +kernel

theorem normalized_k14_n05_034 : normalized (scaleRows 50000 z_k14_n05_034) :=
  normalized_of_rows (by decide) rows_k14_n05_034

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_034 : a_k14_n05_034 = fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_034 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_034 : wideNumer (10^18) plan_k14_n05_034 50000 z_k14_n05_034 a_k14_n05_034 = some 522060233186678381585991124134912000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_034 : Chopped (scaleRows 50000 z_k14_n05_034) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_034 i))) ((522060233186678381585991124134912000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k14_n05_034]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_034

theorem price_k14_n05_034 (hdet : (fullMatrix (scaleRows 50000 z_k14_n05_034)).det = (16079392556500000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k14_n05_034) * (normVol 4 * ((522060233186678381585991124134912000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (11566373771:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_034 hdet (by decide +kernel)

theorem sheet_k14_n05_034 (hf : FiniteKK 14 4) {D_k14_n05_034 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_034)
    (hasc : D_k14_n05_034 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_034, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k14_n05_034)).det = (16079392556500000:ℤ) / (50000^5:ℤ)) :
    sheet 14 (shell (scaleRows 50000 z_k14_n05_034) ∩ D_k14_n05_034) ≤ (11566373771:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_034 50000 z_k14_n05_034 (fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_034 i)) = some 522060233186678381585991124134912000000000000000000000000 := by
    rw [←height_k14_n05_034]
    exact evaluate_k14_n05_034
  have htracks : tracks 14 D_k14_n05_034 (scaleRows 50000 z_k14_n05_034) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_034 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k14_n05_034) (D := D_k14_n05_034)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_034 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 522060233186678381585991124134912000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_034 i)) (Z := z_k14_n05_034) (D := D_k14_n05_034) (t := plan_k14_n05_034)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_034 htracks
  exact hp.trans (price_k14_n05_034 hdet)

#print axioms rows_k14_n05_034

#print axioms normalized_k14_n05_034

#print axioms height_k14_n05_034

#print axioms evaluate_k14_n05_034

#print axioms chopped_k14_n05_034

#print axioms price_k14_n05_034

#print axioms sheet_k14_n05_034

def z_k14_n05_035 : intRows 5 := ![![9693,9693,9693,9693,11228],![8400,10400,10400,10400,10400],![9107,9693,10400,10400,10400],![9693,9693,9814,10400,10400],![9693,9693,10107,10107,10400]]

def a_k14_n05_035 : digs 5 := ![954000000000000,954000000000000,954000000000000,954000000000000,954000000000000]

def plan_k14_n05_035 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 2 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k14_n05_035 : ∀ i, ∑ j, z_k14_n05_035 i j = 50000 := by
  decide +kernel

theorem normalized_k14_n05_035 : normalized (scaleRows 50000 z_k14_n05_035) :=
  normalized_of_rows (by decide) rows_k14_n05_035

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_035 : a_k14_n05_035 = fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_035 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_035 : wideNumer (10^18) plan_k14_n05_035 50000 z_k14_n05_035 a_k14_n05_035 = some 490400165634291735900718787822592000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_035 : Chopped (scaleRows 50000 z_k14_n05_035) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_035 i))) ((490400165634291735900718787822592000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k14_n05_035]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_035

theorem price_k14_n05_035 (hdet : (fullMatrix (scaleRows 50000 z_k14_n05_035)).det = (-5025566120400000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k14_n05_035) * (normVol 4 * ((490400165634291735900718787822592000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (3395803652:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_035 hdet (by decide +kernel)

theorem sheet_k14_n05_035 (hf : FiniteKK 14 4) {D_k14_n05_035 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_035)
    (hasc : D_k14_n05_035 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_035, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k14_n05_035)).det = (-5025566120400000:ℤ) / (50000^5:ℤ)) :
    sheet 14 (shell (scaleRows 50000 z_k14_n05_035) ∩ D_k14_n05_035) ≤ (3395803652:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_035 50000 z_k14_n05_035 (fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_035 i)) = some 490400165634291735900718787822592000000000000000000000000 := by
    rw [←height_k14_n05_035]
    exact evaluate_k14_n05_035
  have htracks : tracks 14 D_k14_n05_035 (scaleRows 50000 z_k14_n05_035) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_035 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k14_n05_035) (D := D_k14_n05_035)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_035 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 490400165634291735900718787822592000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 50000 (z_k14_n05_035 i)) (Z := z_k14_n05_035) (D := D_k14_n05_035) (t := plan_k14_n05_035)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_035 htracks
  exact hp.trans (price_k14_n05_035 hdet)

#print axioms rows_k14_n05_035

#print axioms normalized_k14_n05_035

#print axioms height_k14_n05_035

#print axioms evaluate_k14_n05_035

#print axioms chopped_k14_n05_035

#print axioms price_k14_n05_035

#print axioms sheet_k14_n05_035

def z_k14_n05_036 : intRows 5 := ![![19386,19386,19386,19386,22456],![16800,20800,20800,20800,20800],![19386,19507,19507,20800,20800],![19386,19386,19628,20800,20800],![19386,19386,20214,20214,20800]]

def a_k14_n05_036 : digs 5 := ![1908000000000000,1908000000000000,1908000000000000,1908000000000000,1908000000000000]

def plan_k14_n05_036 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k14_n05_036 : ∀ i, ∑ j, z_k14_n05_036 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_036 : normalized (scaleRows 100000 z_k14_n05_036) :=
  normalized_of_rows (by decide) rows_k14_n05_036

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_036 : a_k14_n05_036 = fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_036 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_036 : wideNumer (10^18) plan_k14_n05_036 100000 z_k14_n05_036 a_k14_n05_036 = some 1960108915059311253792768793294848000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_036 : Chopped (scaleRows 100000 z_k14_n05_036) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_036 i))) ((1960108915059311253792768793294848000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_036]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_036

theorem price_k14_n05_036 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_036)).det = (30364898889600000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_036) * (normVol 4 * ((1960108915059311253792768793294848000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (640691623:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_036 hdet (by decide +kernel)

theorem sheet_k14_n05_036 (hf : FiniteKK 14 4) {D_k14_n05_036 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_036)
    (hasc : D_k14_n05_036 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_036, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_036)).det = (30364898889600000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_036) ∩ D_k14_n05_036) ≤ (640691623:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_036 100000 z_k14_n05_036 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_036 i)) = some 1960108915059311253792768793294848000000000000000000000000 := by
    rw [←height_k14_n05_036]
    exact evaluate_k14_n05_036
  have htracks : tracks 14 D_k14_n05_036 (scaleRows 100000 z_k14_n05_036) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_036 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_036) (D := D_k14_n05_036)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_036 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 1960108915059311253792768793294848000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_036 i)) (Z := z_k14_n05_036) (D := D_k14_n05_036) (t := plan_k14_n05_036)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_036 htracks
  exact hp.trans (price_k14_n05_036 hdet)

#print axioms rows_k14_n05_036

#print axioms normalized_k14_n05_036

#print axioms height_k14_n05_036

#print axioms evaluate_k14_n05_036

#print axioms chopped_k14_n05_036

#print axioms price_k14_n05_036

#print axioms sheet_k14_n05_036

def z_k14_n05_037 : intRows 5 := ![![19386,19386,19386,19386,22456],![16800,20800,20800,20800,20800],![19386,19507,19507,20800,20800],![19386,19938,19938,19938,20800],![19386,19386,20214,20214,20800]]

def a_k14_n05_037 : digs 5 := ![1908000000000000,1908000000000000,1908000000000000,1908000000000000,1908000000000000]

def plan_k14_n05_037 : MidPlan 5 3 := (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k14_n05_037 : ∀ i, ∑ j, z_k14_n05_037 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_037 : normalized (scaleRows 100000 z_k14_n05_037) :=
  normalized_of_rows (by decide) rows_k14_n05_037

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_037 : a_k14_n05_037 = fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_037 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_037 : wideNumer (10^18) plan_k14_n05_037 100000 z_k14_n05_037 a_k14_n05_037 = some 1959616451972002319205998626953216000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_037 : Chopped (scaleRows 100000 z_k14_n05_037) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_037 i))) ((1959616451972002319205998626953216000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_037]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_037

theorem price_k14_n05_037 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_037)).det = (-152825723308800000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_037) * (normVol 4 * ((1959616451972002319205998626953216000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (3223773632:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_037 hdet (by decide +kernel)

theorem sheet_k14_n05_037 (hf : FiniteKK 14 4) {D_k14_n05_037 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_037)
    (hasc : D_k14_n05_037 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_037, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_037)).det = (-152825723308800000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_037) ∩ D_k14_n05_037) ≤ (3223773632:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_037 100000 z_k14_n05_037 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_037 i)) = some 1959616451972002319205998626953216000000000000000000000000 := by
    rw [←height_k14_n05_037]
    exact evaluate_k14_n05_037
  have htracks : tracks 14 D_k14_n05_037 (scaleRows 100000 z_k14_n05_037) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_037 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_037) (D := D_k14_n05_037)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_037 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 1959616451972002319205998626953216000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 100000 (z_k14_n05_037 i)) (Z := z_k14_n05_037) (D := D_k14_n05_037) (t := plan_k14_n05_037)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_037 htracks
  exact hp.trans (price_k14_n05_037 hdet)

#print axioms rows_k14_n05_037

#print axioms normalized_k14_n05_037

#print axioms height_k14_n05_037

#print axioms evaluate_k14_n05_037

#print axioms chopped_k14_n05_037

#print axioms price_k14_n05_037

#print axioms sheet_k14_n05_037

def z_k14_n05_038 : intRows 5 := ![![116316,120921,120921,120921,120921],![116316,116316,122456,122456,122456],![109284,116316,124800,124800,124800],![116316,116316,117768,124800,124800],![116316,116316,121284,121284,124800]]

def a_k14_n05_038 : digs 5 := ![11448000000000000,11448000000000000,11448000000000000,11448000000000000,11448000000000000]

def plan_k14_n05_038 : MidPlan 5 3 := (.node 0 2 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k14_n05_038 : ∀ i, ∑ j, z_k14_n05_038 i j = 600000 := by
  decide +kernel

theorem normalized_k14_n05_038 : normalized (scaleRows 600000 z_k14_n05_038) :=
  normalized_of_rows (by decide) rows_k14_n05_038

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_038 : a_k14_n05_038 = fun i => ExtD.bitHeight 14 18290559 1 5 600000 (z_k14_n05_038 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_038 : wideNumer (10^18) plan_k14_n05_038 600000 z_k14_n05_038 a_k14_n05_038 = some 67512713019850377348356685993025536000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_038 : Chopped (scaleRows 600000 z_k14_n05_038) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 600000 (z_k14_n05_038 i))) ((67512713019850377348356685993025536000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k14_n05_038]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_038

theorem price_k14_n05_038 (hdet : (fullMatrix (scaleRows 600000 z_k14_n05_038)).det = (-160127609681664000000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k14_n05_038) * (normVol 4 * ((67512713019850377348356685993025536000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (415709578:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_038 hdet (by decide +kernel)

theorem sheet_k14_n05_038 (hf : FiniteKK 14 4) {D_k14_n05_038 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_038)
    (hasc : D_k14_n05_038 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_038, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 600000 z_k14_n05_038)).det = (-160127609681664000000:ℤ) / (600000^5:ℤ)) :
    sheet 14 (shell (scaleRows 600000 z_k14_n05_038) ∩ D_k14_n05_038) ≤ (415709578:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_038 600000 z_k14_n05_038 (fun i => ExtD.bitHeight 14 18290559 1 5 600000 (z_k14_n05_038 i)) = some 67512713019850377348356685993025536000000000000000000000000 := by
    rw [←height_k14_n05_038]
    exact evaluate_k14_n05_038
  have htracks : tracks 14 D_k14_n05_038 (scaleRows 600000 z_k14_n05_038) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 600000 (z_k14_n05_038 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 600000) (Z := z_k14_n05_038) (D := D_k14_n05_038)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_038 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 67512713019850377348356685993025536000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 600000 (z_k14_n05_038 i)) (Z := z_k14_n05_038) (D := D_k14_n05_038) (t := plan_k14_n05_038)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_038 htracks
  exact hp.trans (price_k14_n05_038 hdet)

#print axioms rows_k14_n05_038

#print axioms normalized_k14_n05_038

#print axioms height_k14_n05_038

#print axioms evaluate_k14_n05_038

#print axioms chopped_k14_n05_038

#print axioms price_k14_n05_038

#print axioms sheet_k14_n05_038

def z_k14_n05_039 : intRows 5 := ![![38772,40307,40307,40307,40307],![33600,41600,41600,41600,41600],![36428,38772,41600,41600,41600],![38772,38772,39256,41600,41600],![38772,38772,40428,40428,41600]]

def a_k14_n05_039 : digs 5 := ![3816000000000000,3816000000000000,3816000000000000,3816000000000000,3816000000000000]

def plan_k14_n05_039 : MidPlan 5 3 := (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 1 4 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k14_n05_039 : ∀ i, ∑ j, z_k14_n05_039 i j = 200000 := by
  decide +kernel

theorem normalized_k14_n05_039 : normalized (scaleRows 200000 z_k14_n05_039) :=
  normalized_of_rows (by decide) rows_k14_n05_039

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_039 : a_k14_n05_039 = fun i => ExtD.bitHeight 14 18290559 1 5 200000 (z_k14_n05_039 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_039 : wideNumer (10^18) plan_k14_n05_039 200000 z_k14_n05_039 a_k14_n05_039 = some 7517734423360672382026098938265600000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_039 : Chopped (scaleRows 200000 z_k14_n05_039) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 200000 (z_k14_n05_039 i))) ((7517734423360672382026098938265600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k14_n05_039]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_039

theorem price_k14_n05_039 (hdet : (fullMatrix (scaleRows 200000 z_k14_n05_039)).det = (2009061099494400000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k14_n05_039) * (normVol 4 * ((7517734423360672382026098938265600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (1270185517:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_039 hdet (by decide +kernel)

theorem sheet_k14_n05_039 (hf : FiniteKK 14 4) {D_k14_n05_039 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_039)
    (hasc : D_k14_n05_039 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_039, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k14_n05_039)).det = (2009061099494400000:ℤ) / (200000^5:ℤ)) :
    sheet 14 (shell (scaleRows 200000 z_k14_n05_039) ∩ D_k14_n05_039) ≤ (1270185517:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_039 200000 z_k14_n05_039 (fun i => ExtD.bitHeight 14 18290559 1 5 200000 (z_k14_n05_039 i)) = some 7517734423360672382026098938265600000000000000000000000000 := by
    rw [←height_k14_n05_039]
    exact evaluate_k14_n05_039
  have htracks : tracks 14 D_k14_n05_039 (scaleRows 200000 z_k14_n05_039) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 200000 (z_k14_n05_039 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k14_n05_039) (D := D_k14_n05_039)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_039 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 7517734423360672382026098938265600000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 200000 (z_k14_n05_039 i)) (Z := z_k14_n05_039) (D := D_k14_n05_039) (t := plan_k14_n05_039)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_039 htracks
  exact hp.trans (price_k14_n05_039 hdet)

#print axioms rows_k14_n05_039

#print axioms normalized_k14_n05_039

#print axioms height_k14_n05_039

#print axioms evaluate_k14_n05_039

#print axioms chopped_k14_n05_039

#print axioms price_k14_n05_039

#print axioms sheet_k14_n05_039

def z_k14_n05_040 : intRows 5 := ![![38772,40307,40307,40307,40307],![33600,41600,41600,41600,41600],![38772,39014,39014,41600,41600],![38772,38772,39256,41600,41600],![38772,38772,40428,40428,41600]]

def a_k14_n05_040 : digs 5 := ![3816000000000000,3816000000000000,3816000000000000,3816000000000000,3816000000000000]

def plan_k14_n05_040 : MidPlan 5 3 := (.node 1 3 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 2 (.node 1 4 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k14_n05_040 : ∀ i, ∑ j, z_k14_n05_040 i j = 200000 := by
  decide +kernel

theorem normalized_k14_n05_040 : normalized (scaleRows 200000 z_k14_n05_040) :=
  normalized_of_rows (by decide) rows_k14_n05_040

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_040 : a_k14_n05_040 = fun i => ExtD.bitHeight 14 18290559 1 5 200000 (z_k14_n05_040 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_040 : wideNumer (10^18) plan_k14_n05_040 200000 z_k14_n05_040 a_k14_n05_040 = some 7511188757008334607910261352300544000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_040 : Chopped (scaleRows 200000 z_k14_n05_040) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 200000 (z_k14_n05_040 i))) ((7511188757008334607910261352300544000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k14_n05_040]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_040

theorem price_k14_n05_040 (hdet : (fullMatrix (scaleRows 200000 z_k14_n05_040)).det = (-379341200620800000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k14_n05_040) * (normVol 4 * ((7511188757008334607910261352300544000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (239621467:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_040 hdet (by decide +kernel)

theorem sheet_k14_n05_040 (hf : FiniteKK 14 4) {D_k14_n05_040 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_040)
    (hasc : D_k14_n05_040 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_040, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k14_n05_040)).det = (-379341200620800000:ℤ) / (200000^5:ℤ)) :
    sheet 14 (shell (scaleRows 200000 z_k14_n05_040) ∩ D_k14_n05_040) ≤ (239621467:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_040 200000 z_k14_n05_040 (fun i => ExtD.bitHeight 14 18290559 1 5 200000 (z_k14_n05_040 i)) = some 7511188757008334607910261352300544000000000000000000000000 := by
    rw [←height_k14_n05_040]
    exact evaluate_k14_n05_040
  have htracks : tracks 14 D_k14_n05_040 (scaleRows 200000 z_k14_n05_040) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 200000 (z_k14_n05_040 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k14_n05_040) (D := D_k14_n05_040)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_040 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 7511188757008334607910261352300544000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 200000 (z_k14_n05_040 i)) (Z := z_k14_n05_040) (D := D_k14_n05_040) (t := plan_k14_n05_040)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_040 htracks
  exact hp.trans (price_k14_n05_040 hdet)

#print axioms rows_k14_n05_040

#print axioms normalized_k14_n05_040

#print axioms height_k14_n05_040

#print axioms evaluate_k14_n05_040

#print axioms chopped_k14_n05_040

#print axioms price_k14_n05_040

#print axioms sheet_k14_n05_040

def z_k14_n05_041 : intRows 5 := ![![38772,40307,40307,40307,40307],![33600,41600,41600,41600,41600],![38772,39014,39014,41600,41600],![38772,39876,39876,39876,41600],![38772,38772,40428,40428,41600]]

def a_k14_n05_041 : digs 5 := ![3816000000000000,3816000000000000,3816000000000000,3816000000000000,3816000000000000]

def plan_k14_n05_041 : MidPlan 5 3 := (.node 1 2 (.node 1 4 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)))

theorem rows_k14_n05_041 : ∀ i, ∑ j, z_k14_n05_041 i j = 200000 := by
  decide +kernel

theorem normalized_k14_n05_041 : normalized (scaleRows 200000 z_k14_n05_041) :=
  normalized_of_rows (by decide) rows_k14_n05_041

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_041 : a_k14_n05_041 = fun i => ExtD.bitHeight 14 18290559 1 5 200000 (z_k14_n05_041 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_041 : wideNumer (10^18) plan_k14_n05_041 200000 z_k14_n05_041 a_k14_n05_041 = some 7509264108063735288080472058109952000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_041 : Chopped (scaleRows 200000 z_k14_n05_041) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 200000 (z_k14_n05_041 i))) ((7509264108063735288080472058109952000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k14_n05_041]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_041

theorem price_k14_n05_041 (hdet : (fullMatrix (scaleRows 200000 z_k14_n05_041)).det = (1909214108582400000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k14_n05_041) * (normVol 4 * ((7509264108063735288080472058109952000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (1205699405:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_041 hdet (by decide +kernel)

theorem sheet_k14_n05_041 (hf : FiniteKK 14 4) {D_k14_n05_041 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_041)
    (hasc : D_k14_n05_041 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_041, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k14_n05_041)).det = (1909214108582400000:ℤ) / (200000^5:ℤ)) :
    sheet 14 (shell (scaleRows 200000 z_k14_n05_041) ∩ D_k14_n05_041) ≤ (1205699405:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_041 200000 z_k14_n05_041 (fun i => ExtD.bitHeight 14 18290559 1 5 200000 (z_k14_n05_041 i)) = some 7509264108063735288080472058109952000000000000000000000000 := by
    rw [←height_k14_n05_041]
    exact evaluate_k14_n05_041
  have htracks : tracks 14 D_k14_n05_041 (scaleRows 200000 z_k14_n05_041) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 14 18290559 1 5 200000 (z_k14_n05_041 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k14_n05_041) (D := D_k14_n05_041)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_041 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 7509264108063735288080472058109952000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 1 5 200000 (z_k14_n05_041 i)) (Z := z_k14_n05_041) (D := D_k14_n05_041) (t := plan_k14_n05_041)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_041 htracks
  exact hp.trans (price_k14_n05_041 hdet)

#print axioms rows_k14_n05_041

#print axioms normalized_k14_n05_041

#print axioms height_k14_n05_041

#print axioms evaluate_k14_n05_041

#print axioms chopped_k14_n05_041

#print axioms price_k14_n05_041

#print axioms sheet_k14_n05_041

def z_k14_n05_042 : intRows 5 := ![![34507,34507,43662,43662,43662],![30242,38772,43662,43662,43662],![36428,38772,41600,41600,41600],![32304,38772,41600,43662,43662],![32304,38772,41600,41600,45724]]

def a_k14_n05_042 : digs 5 := ![-360000000000000,-360000000000000,-360000000000000,-360000000000000,-360000000000000]

def plan_k14_n05_042 : MidPlan 5 3 := (.node 1 2 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 0 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k14_n05_042 : ∀ i, ∑ j, z_k14_n05_042 i j = 200000 := by
  decide +kernel

theorem normalized_k14_n05_042 : normalized (scaleRows 200000 z_k14_n05_042) :=
  normalized_of_rows (by decide) rows_k14_n05_042

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_042 : a_k14_n05_042 = fun i => ExtD.bitHeight 14 18290559 2 5 200000 (z_k14_n05_042 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_042 : wideNumer (10^18) plan_k14_n05_042 200000 z_k14_n05_042 a_k14_n05_042 = some 89572848517828269440156943360000000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_042 : Chopped (scaleRows 200000 z_k14_n05_042) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 200000 (z_k14_n05_042 i))) ((89572848517828269440156943360000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k14_n05_042]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_042

theorem price_k14_n05_042 (hdet : (fullMatrix (scaleRows 200000 z_k14_n05_042)).det = (-14957017771568000000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k14_n05_042) * (normVol 4 * ((89572848517828269440156943360000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (112670035:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_042 hdet (by decide +kernel)

theorem sheet_k14_n05_042 (hf : FiniteKK 14 4) {D_k14_n05_042 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_042)
    (hasc : D_k14_n05_042 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_042, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k14_n05_042)).det = (-14957017771568000000:ℤ) / (200000^5:ℤ)) :
    sheet 14 (shell (scaleRows 200000 z_k14_n05_042) ∩ D_k14_n05_042) ≤ (112670035:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_042 200000 z_k14_n05_042 (fun i => ExtD.bitHeight 14 18290559 2 5 200000 (z_k14_n05_042 i)) = some 89572848517828269440156943360000000000000000000000000000 := by
    rw [←height_k14_n05_042]
    exact evaluate_k14_n05_042
  have htracks : tracks 14 D_k14_n05_042 (scaleRows 200000 z_k14_n05_042) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 200000 (z_k14_n05_042 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k14_n05_042) (D := D_k14_n05_042)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_042 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 89572848517828269440156943360000000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 200000 (z_k14_n05_042 i)) (Z := z_k14_n05_042) (D := D_k14_n05_042) (t := plan_k14_n05_042)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_042 htracks
  exact hp.trans (price_k14_n05_042 hdet)

#print axioms rows_k14_n05_042

#print axioms normalized_k14_n05_042

#print axioms height_k14_n05_042

#print axioms evaluate_k14_n05_042

#print axioms chopped_k14_n05_042

#print axioms price_k14_n05_042

#print axioms sheet_k14_n05_042

def z_k14_n05_043 : intRows 5 := ![![34507,34507,43662,43662,43662],![37600,37600,41600,41600,41600],![36428,38772,41600,41600,41600],![32304,38772,41600,43662,43662],![32304,38772,41600,41600,45724]]

def a_k14_n05_043 : digs 5 := ![-360000000000000,-360000000000000,-360000000000000,-360000000000000,-360000000000000]

def plan_k14_n05_043 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k14_n05_043 : ∀ i, ∑ j, z_k14_n05_043 i j = 200000 := by
  decide +kernel

theorem normalized_k14_n05_043 : normalized (scaleRows 200000 z_k14_n05_043) :=
  normalized_of_rows (by decide) rows_k14_n05_043

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_043 : a_k14_n05_043 = fun i => ExtD.bitHeight 14 18290559 2 5 200000 (z_k14_n05_043 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_043 : wideNumer (10^18) plan_k14_n05_043 200000 z_k14_n05_043 a_k14_n05_043 = some 82087753829641020472633664716800000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_043 : Chopped (scaleRows 200000 z_k14_n05_043) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 200000 (z_k14_n05_043 i))) ((82087753829641020472633664716800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k14_n05_043]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_043

theorem price_k14_n05_043 (hdet : (fullMatrix (scaleRows 200000 z_k14_n05_043)).det = (4110111331366400000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k14_n05_043) * (normVol 4 * ((82087753829641020472633664716800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (28373898:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_043 hdet (by decide +kernel)

theorem sheet_k14_n05_043 (hf : FiniteKK 14 4) {D_k14_n05_043 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_043)
    (hasc : D_k14_n05_043 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_043, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k14_n05_043)).det = (4110111331366400000:ℤ) / (200000^5:ℤ)) :
    sheet 14 (shell (scaleRows 200000 z_k14_n05_043) ∩ D_k14_n05_043) ≤ (28373898:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_043 200000 z_k14_n05_043 (fun i => ExtD.bitHeight 14 18290559 2 5 200000 (z_k14_n05_043 i)) = some 82087753829641020472633664716800000000000000000000000000 := by
    rw [←height_k14_n05_043]
    exact evaluate_k14_n05_043
  have htracks : tracks 14 D_k14_n05_043 (scaleRows 200000 z_k14_n05_043) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 200000 (z_k14_n05_043 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k14_n05_043) (D := D_k14_n05_043)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_043 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 82087753829641020472633664716800000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 200000 (z_k14_n05_043 i)) (Z := z_k14_n05_043) (D := D_k14_n05_043) (t := plan_k14_n05_043)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_043 htracks
  exact hp.trans (price_k14_n05_043 hdet)

#print axioms rows_k14_n05_043

#print axioms normalized_k14_n05_043

#print axioms height_k14_n05_043

#print axioms evaluate_k14_n05_043

#print axioms chopped_k14_n05_043

#print axioms price_k14_n05_043

#print axioms sheet_k14_n05_043

def z_k14_n05_044 : intRows 5 := ![![34507,34507,43662,43662,43662],![37600,37600,41600,41600,41600],![32304,38772,41600,43662,43662],![32304,38772,41600,41600,45724],![35538,35538,41600,41600,45724]]

def a_k14_n05_044 : digs 5 := ![-360000000000000,-360000000000000,-360000000000000,-360000000000000,-360000000000000]

def plan_k14_n05_044 : MidPlan 5 3 := (.node 1 3 (.node 0 3 (.node 2 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 1 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k14_n05_044 : ∀ i, ∑ j, z_k14_n05_044 i j = 200000 := by
  decide +kernel

theorem normalized_k14_n05_044 : normalized (scaleRows 200000 z_k14_n05_044) :=
  normalized_of_rows (by decide) rows_k14_n05_044

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_044 : a_k14_n05_044 = fun i => ExtD.bitHeight 14 18290559 2 5 200000 (z_k14_n05_044 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_044 : wideNumer (10^18) plan_k14_n05_044 200000 z_k14_n05_044 a_k14_n05_044 = some 86708819177613838773576633139200000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_044 : Chopped (scaleRows 200000 z_k14_n05_044) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 200000 (z_k14_n05_044 i))) ((86708819177613838773576633139200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k14_n05_044]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_044

theorem price_k14_n05_044 (hdet : (fullMatrix (scaleRows 200000 z_k14_n05_044)).det = (-11341382291500800000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k14_n05_044) * (normVol 4 * ((86708819177613838773576633139200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (82702054:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_044 hdet (by decide +kernel)

theorem sheet_k14_n05_044 (hf : FiniteKK 14 4) {D_k14_n05_044 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_044)
    (hasc : D_k14_n05_044 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_044, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k14_n05_044)).det = (-11341382291500800000:ℤ) / (200000^5:ℤ)) :
    sheet 14 (shell (scaleRows 200000 z_k14_n05_044) ∩ D_k14_n05_044) ≤ (82702054:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_044 200000 z_k14_n05_044 (fun i => ExtD.bitHeight 14 18290559 2 5 200000 (z_k14_n05_044 i)) = some 86708819177613838773576633139200000000000000000000000000 := by
    rw [←height_k14_n05_044]
    exact evaluate_k14_n05_044
  have htracks : tracks 14 D_k14_n05_044 (scaleRows 200000 z_k14_n05_044) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 200000 (z_k14_n05_044 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k14_n05_044) (D := D_k14_n05_044)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_044 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 86708819177613838773576633139200000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 200000 (z_k14_n05_044 i)) (Z := z_k14_n05_044) (D := D_k14_n05_044) (t := plan_k14_n05_044)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_044 htracks
  exact hp.trans (price_k14_n05_044 hdet)

#print axioms rows_k14_n05_044

#print axioms normalized_k14_n05_044

#print axioms height_k14_n05_044

#print axioms evaluate_k14_n05_044

#print axioms chopped_k14_n05_044

#print axioms price_k14_n05_044

#print axioms sheet_k14_n05_044

def z_k14_n05_045 : intRows 5 := ![![34507,34507,43662,43662,43662],![37600,37600,41600,41600,41600],![32304,38772,41600,43662,43662],![35538,35538,41600,43662,43662],![35538,35538,41600,41600,45724]]

def a_k14_n05_045 : digs 5 := ![-360000000000000,-360000000000000,-360000000000000,-360000000000000,-360000000000000]

def plan_k14_n05_045 : MidPlan 5 3 := (.node 1 2 (.node 2 4 (.node 0 1 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k14_n05_045 : ∀ i, ∑ j, z_k14_n05_045 i j = 200000 := by
  decide +kernel

theorem normalized_k14_n05_045 : normalized (scaleRows 200000 z_k14_n05_045) :=
  normalized_of_rows (by decide) rows_k14_n05_045

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_045 : a_k14_n05_045 = fun i => ExtD.bitHeight 14 18290559 2 5 200000 (z_k14_n05_045 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_045 : wideNumer (10^18) plan_k14_n05_045 200000 z_k14_n05_045 a_k14_n05_045 = some 86352224068826427771049000550400000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_045 : Chopped (scaleRows 200000 z_k14_n05_045) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 200000 (z_k14_n05_045 i))) ((86352224068826427771049000550400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k14_n05_045]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_045

theorem price_k14_n05_045 (hdet : (fullMatrix (scaleRows 200000 z_k14_n05_045)).det = (11341382291500800000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k14_n05_045) * (normVol 4 * ((86352224068826427771049000550400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (82361937:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_045 hdet (by decide +kernel)

theorem sheet_k14_n05_045 (hf : FiniteKK 14 4) {D_k14_n05_045 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_045)
    (hasc : D_k14_n05_045 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_045, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k14_n05_045)).det = (11341382291500800000:ℤ) / (200000^5:ℤ)) :
    sheet 14 (shell (scaleRows 200000 z_k14_n05_045) ∩ D_k14_n05_045) ≤ (82361937:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_045 200000 z_k14_n05_045 (fun i => ExtD.bitHeight 14 18290559 2 5 200000 (z_k14_n05_045 i)) = some 86352224068826427771049000550400000000000000000000000000 := by
    rw [←height_k14_n05_045]
    exact evaluate_k14_n05_045
  have htracks : tracks 14 D_k14_n05_045 (scaleRows 200000 z_k14_n05_045) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 200000 (z_k14_n05_045 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k14_n05_045) (D := D_k14_n05_045)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_045 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 86352224068826427771049000550400000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 200000 (z_k14_n05_045 i)) (Z := z_k14_n05_045) (D := D_k14_n05_045) (t := plan_k14_n05_045)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_045 htracks
  exact hp.trans (price_k14_n05_045 hdet)

#print axioms rows_k14_n05_045

#print axioms normalized_k14_n05_045

#print axioms height_k14_n05_045

#print axioms evaluate_k14_n05_045

#print axioms chopped_k14_n05_045

#print axioms price_k14_n05_045

#print axioms sheet_k14_n05_045

def z_k14_n05_046 : intRows 5 := ![![19386,19386,19386,20921,20921],![18800,18800,20800,20800,20800],![18214,19386,20800,20800,20800],![16152,19386,20800,21831,21831],![16152,19386,20800,20800,22862]]

def a_k14_n05_046 : digs 5 := ![-180000000000000,-180000000000000,-180000000000000,-180000000000000,-180000000000000]

def plan_k14_n05_046 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k14_n05_046 : ∀ i, ∑ j, z_k14_n05_046 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_046 : normalized (scaleRows 100000 z_k14_n05_046) :=
  normalized_of_rows (by decide) rows_k14_n05_046

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_046 : a_k14_n05_046 = fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_046 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_046 : wideNumer (10^18) plan_k14_n05_046 100000 z_k14_n05_046 a_k14_n05_046 = some 18868464179189339929887904358400000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_046 : Chopped (scaleRows 100000 z_k14_n05_046) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_046 i))) ((18868464179189339929887904358400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_046]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_046

theorem price_k14_n05_046 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_046)).det = (-176154747288800000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_046) * (normVol 4 * ((18868464179189339929887904358400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (35778976:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_046 hdet (by decide +kernel)

theorem sheet_k14_n05_046 (hf : FiniteKK 14 4) {D_k14_n05_046 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_046)
    (hasc : D_k14_n05_046 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_046, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_046)).det = (-176154747288800000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_046) ∩ D_k14_n05_046) ≤ (35778976:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_046 100000 z_k14_n05_046 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_046 i)) = some 18868464179189339929887904358400000000000000000000000000 := by
    rw [←height_k14_n05_046]
    exact evaluate_k14_n05_046
  have htracks : tracks 14 D_k14_n05_046 (scaleRows 100000 z_k14_n05_046) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_046 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_046) (D := D_k14_n05_046)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_046 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 18868464179189339929887904358400000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_046 i)) (Z := z_k14_n05_046) (D := D_k14_n05_046) (t := plan_k14_n05_046)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_046 htracks
  exact hp.trans (price_k14_n05_046 hdet)

#print axioms rows_k14_n05_046

#print axioms normalized_k14_n05_046

#print axioms height_k14_n05_046

#print axioms evaluate_k14_n05_046

#print axioms chopped_k14_n05_046

#print axioms price_k14_n05_046

#print axioms sheet_k14_n05_046

def z_k14_n05_047 : intRows 5 := ![![19386,19386,19386,20921,20921],![18800,18800,20800,20800,20800],![16152,19386,20800,21831,21831],![16152,19386,20800,20800,22862],![17769,17769,20800,20800,22862]]

def a_k14_n05_047 : digs 5 := ![-180000000000000,-180000000000000,-180000000000000,-180000000000000,-180000000000000]

def plan_k14_n05_047 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 2 4 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k14_n05_047 : ∀ i, ∑ j, z_k14_n05_047 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_047 : normalized (scaleRows 100000 z_k14_n05_047) :=
  normalized_of_rows (by decide) rows_k14_n05_047

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_047 : a_k14_n05_047 = fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_047 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_047 : wideNumer (10^18) plan_k14_n05_047 100000 z_k14_n05_047 a_k14_n05_047 = some 19943673876913335999630879283200000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_047 : Chopped (scaleRows 100000 z_k14_n05_047) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_047 i))) ((19943673876913335999630879283200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_047]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_047

theorem price_k14_n05_047 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_047)).det = (486078884583600000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_047) * (normVol 4 * ((19943673876913335999630879283200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (104353957:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_047 hdet (by decide +kernel)

theorem sheet_k14_n05_047 (hf : FiniteKK 14 4) {D_k14_n05_047 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_047)
    (hasc : D_k14_n05_047 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_047, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_047)).det = (486078884583600000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_047) ∩ D_k14_n05_047) ≤ (104353957:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_047 100000 z_k14_n05_047 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_047 i)) = some 19943673876913335999630879283200000000000000000000000000 := by
    rw [←height_k14_n05_047]
    exact evaluate_k14_n05_047
  have htracks : tracks 14 D_k14_n05_047 (scaleRows 100000 z_k14_n05_047) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_047 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_047) (D := D_k14_n05_047)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_047 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 19943673876913335999630879283200000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_047 i)) (Z := z_k14_n05_047) (D := D_k14_n05_047) (t := plan_k14_n05_047)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_047 htracks
  exact hp.trans (price_k14_n05_047 hdet)

#print axioms rows_k14_n05_047

#print axioms normalized_k14_n05_047

#print axioms height_k14_n05_047

#print axioms evaluate_k14_n05_047

#print axioms chopped_k14_n05_047

#print axioms price_k14_n05_047

#print axioms sheet_k14_n05_047

def z_k14_n05_048 : intRows 5 := ![![19386,19386,19386,20921,20921],![18800,18800,20800,20800,20800],![16152,19386,20800,21831,21831],![17769,17769,20800,21831,21831],![17769,17769,20800,20800,22862]]

def a_k14_n05_048 : digs 5 := ![-180000000000000,-180000000000000,-180000000000000,-180000000000000,-180000000000000]

def plan_k14_n05_048 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k14_n05_048 : ∀ i, ∑ j, z_k14_n05_048 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_048 : normalized (scaleRows 100000 z_k14_n05_048) :=
  normalized_of_rows (by decide) rows_k14_n05_048

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_048 : a_k14_n05_048 = fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_048 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_048 : wideNumer (10^18) plan_k14_n05_048 100000 z_k14_n05_048 a_k14_n05_048 = some 19909925672417365988547089971200000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_048 : Chopped (scaleRows 100000 z_k14_n05_048) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_048 i))) ((19909925672417365988547089971200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_048]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_048

theorem price_k14_n05_048 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_048)).det = (-486078884583600000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_048) * (normVol 4 * ((19909925672417365988547089971200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (104177372:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_048 hdet (by decide +kernel)

theorem sheet_k14_n05_048 (hf : FiniteKK 14 4) {D_k14_n05_048 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_048)
    (hasc : D_k14_n05_048 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_048, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_048)).det = (-486078884583600000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_048) ∩ D_k14_n05_048) ≤ (104177372:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_048 100000 z_k14_n05_048 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_048 i)) = some 19909925672417365988547089971200000000000000000000000000 := by
    rw [←height_k14_n05_048]
    exact evaluate_k14_n05_048
  have htracks : tracks 14 D_k14_n05_048 (scaleRows 100000 z_k14_n05_048) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_048 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_048) (D := D_k14_n05_048)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_048 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 19909925672417365988547089971200000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_048 i)) (Z := z_k14_n05_048) (D := D_k14_n05_048) (t := plan_k14_n05_048)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_048 htracks
  exact hp.trans (price_k14_n05_048 hdet)

#print axioms rows_k14_n05_048

#print axioms normalized_k14_n05_048

#print axioms height_k14_n05_048

#print axioms evaluate_k14_n05_048

#print axioms chopped_k14_n05_048

#print axioms price_k14_n05_048

#print axioms sheet_k14_n05_048

def z_k14_n05_049 : intRows 5 := ![![19386,19386,19386,20921,20921],![17566,19386,19386,21831,21831],![16152,19386,20800,21831,21831],![16152,19386,20800,20800,22862],![17769,17769,20800,20800,22862]]

def a_k14_n05_049 : digs 5 := ![-180000000000000,-180000000000000,-180000000000000,-180000000000000,-180000000000000]

def plan_k14_n05_049 : MidPlan 5 3 := (.node 0 3 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k14_n05_049 : ∀ i, ∑ j, z_k14_n05_049 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_049 : normalized (scaleRows 100000 z_k14_n05_049) :=
  normalized_of_rows (by decide) rows_k14_n05_049

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_049 : a_k14_n05_049 = fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_049 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_049 : wideNumer (10^18) plan_k14_n05_049 100000 z_k14_n05_049 a_k14_n05_049 = some 21046160484200332003404991334400000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_049 : Chopped (scaleRows 100000 z_k14_n05_049) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_049 i))) ((21046160484200332003404991334400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_049]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_049

theorem price_k14_n05_049 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_049)).det = (-429031799196000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_049) * (normVol 4 * ((21046160484200332003404991334400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (97198456:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_049 hdet (by decide +kernel)

theorem sheet_k14_n05_049 (hf : FiniteKK 14 4) {D_k14_n05_049 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_049)
    (hasc : D_k14_n05_049 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_049, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_049)).det = (-429031799196000000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_049) ∩ D_k14_n05_049) ≤ (97198456:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_049 100000 z_k14_n05_049 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_049 i)) = some 21046160484200332003404991334400000000000000000000000000 := by
    rw [←height_k14_n05_049]
    exact evaluate_k14_n05_049
  have htracks : tracks 14 D_k14_n05_049 (scaleRows 100000 z_k14_n05_049) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_049 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_049) (D := D_k14_n05_049)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_049 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 21046160484200332003404991334400000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_049 i)) (Z := z_k14_n05_049) (D := D_k14_n05_049) (t := plan_k14_n05_049)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_049 htracks
  exact hp.trans (price_k14_n05_049 hdet)

#print axioms rows_k14_n05_049

#print axioms normalized_k14_n05_049

#print axioms height_k14_n05_049

#print axioms evaluate_k14_n05_049

#print axioms chopped_k14_n05_049

#print axioms price_k14_n05_049

#print axioms sheet_k14_n05_049

def z_k14_n05_050 : intRows 5 := ![![19386,19386,19386,20921,20921],![17566,19386,19386,21831,21831],![16152,19386,20800,21831,21831],![17769,17769,20800,21831,21831],![17769,17769,20800,20800,22862]]

def a_k14_n05_050 : digs 5 := ![-180000000000000,-180000000000000,-180000000000000,-180000000000000,-180000000000000]

def plan_k14_n05_050 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k14_n05_050 : ∀ i, ∑ j, z_k14_n05_050 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_050 : normalized (scaleRows 100000 z_k14_n05_050) :=
  normalized_of_rows (by decide) rows_k14_n05_050

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_050 : a_k14_n05_050 = fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_050 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_050 : wideNumer (10^18) plan_k14_n05_050 100000 z_k14_n05_050 a_k14_n05_050 = some 21007481667060987454642272000000000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_050 : Chopped (scaleRows 100000 z_k14_n05_050) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_050 i))) ((21007481667060987454642272000000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_050]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_050

theorem price_k14_n05_050 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_050)).det = (429031799196000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_050) * (normVol 4 * ((21007481667060987454642272000000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (97019823:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_050 hdet (by decide +kernel)

theorem sheet_k14_n05_050 (hf : FiniteKK 14 4) {D_k14_n05_050 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_050)
    (hasc : D_k14_n05_050 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_050, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_050)).det = (429031799196000000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_050) ∩ D_k14_n05_050) ≤ (97019823:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_050 100000 z_k14_n05_050 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_050 i)) = some 21007481667060987454642272000000000000000000000000000000 := by
    rw [←height_k14_n05_050]
    exact evaluate_k14_n05_050
  have htracks : tracks 14 D_k14_n05_050 (scaleRows 100000 z_k14_n05_050) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_050 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_050) (D := D_k14_n05_050)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_050 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 21007481667060987454642272000000000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_050 i)) (Z := z_k14_n05_050) (D := D_k14_n05_050) (t := plan_k14_n05_050)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_050 htracks
  exact hp.trans (price_k14_n05_050 hdet)

#print axioms rows_k14_n05_050

#print axioms normalized_k14_n05_050

#print axioms height_k14_n05_050

#print axioms evaluate_k14_n05_050

#print axioms chopped_k14_n05_050

#print axioms price_k14_n05_050

#print axioms sheet_k14_n05_050

def z_k14_n05_051 : intRows 5 := ![![19386,19386,19386,20921,20921],![17566,19386,19386,21831,21831],![18476,18476,19386,21831,21831],![17769,17769,20800,21831,21831],![17769,17769,20800,20800,22862]]

def a_k14_n05_051 : digs 5 := ![-180000000000000,-180000000000000,-180000000000000,-180000000000000,-180000000000000]

def plan_k14_n05_051 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k14_n05_051 : ∀ i, ∑ j, z_k14_n05_051 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_051 : normalized (scaleRows 100000 z_k14_n05_051) :=
  normalized_of_rows (by decide) rows_k14_n05_051

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_051 : a_k14_n05_051 = fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_051 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_051 : wideNumer (10^18) plan_k14_n05_051 100000 z_k14_n05_051 a_k14_n05_051 = some 20951348440073395679450538393600000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_051 : Chopped (scaleRows 100000 z_k14_n05_051) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_051 i))) ((20951348440073395679450538393600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_051]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_051

theorem price_k14_n05_051 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_051)).det = (-241446467080000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_051) * (normVol 4 * ((20951348440073395679450538393600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (54454007:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_051 hdet (by decide +kernel)

theorem sheet_k14_n05_051 (hf : FiniteKK 14 4) {D_k14_n05_051 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_051)
    (hasc : D_k14_n05_051 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_051, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_051)).det = (-241446467080000000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_051) ∩ D_k14_n05_051) ≤ (54454007:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_051 100000 z_k14_n05_051 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_051 i)) = some 20951348440073395679450538393600000000000000000000000000 := by
    rw [←height_k14_n05_051]
    exact evaluate_k14_n05_051
  have htracks : tracks 14 D_k14_n05_051 (scaleRows 100000 z_k14_n05_051) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_051 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_051) (D := D_k14_n05_051)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_051 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 20951348440073395679450538393600000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_051 i)) (Z := z_k14_n05_051) (D := D_k14_n05_051) (t := plan_k14_n05_051)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_051 htracks
  exact hp.trans (price_k14_n05_051 hdet)

#print axioms rows_k14_n05_051

#print axioms normalized_k14_n05_051

#print axioms height_k14_n05_051

#print axioms evaluate_k14_n05_051

#print axioms chopped_k14_n05_051

#print axioms price_k14_n05_051

#print axioms sheet_k14_n05_051

def z_k14_n05_052 : intRows 5 := ![![19386,19386,19386,20921,20921],![17566,19386,19386,21831,21831],![18476,18476,19386,21831,21831],![17769,17769,20800,20800,22862],![18476,18476,19386,20800,22862]]

def a_k14_n05_052 : digs 5 := ![-180000000000000,-180000000000000,-180000000000000,-180000000000000,-180000000000000]

def plan_k14_n05_052 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k14_n05_052 : ∀ i, ∑ j, z_k14_n05_052 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_052 : normalized (scaleRows 100000 z_k14_n05_052) :=
  normalized_of_rows (by decide) rows_k14_n05_052

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_052 : a_k14_n05_052 = fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_052 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_052 : wideNumer (10^18) plan_k14_n05_052 100000 z_k14_n05_052 a_k14_n05_052 = some 20931933291299050184316678758400000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_052 : Chopped (scaleRows 100000 z_k14_n05_052) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_052 i))) ((20931933291299050184316678758400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_052]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_052

theorem price_k14_n05_052 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_052)).det = (-241446467080000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_052) * (normVol 4 * ((20931933291299050184316678758400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (54403545:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_052 hdet (by decide +kernel)

theorem sheet_k14_n05_052 (hf : FiniteKK 14 4) {D_k14_n05_052 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_052)
    (hasc : D_k14_n05_052 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_052, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_052)).det = (-241446467080000000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_052) ∩ D_k14_n05_052) ≤ (54403545:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_052 100000 z_k14_n05_052 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_052 i)) = some 20931933291299050184316678758400000000000000000000000000 := by
    rw [←height_k14_n05_052]
    exact evaluate_k14_n05_052
  have htracks : tracks 14 D_k14_n05_052 (scaleRows 100000 z_k14_n05_052) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_052 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_052) (D := D_k14_n05_052)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_052 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 20931933291299050184316678758400000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_052 i)) (Z := z_k14_n05_052) (D := D_k14_n05_052) (t := plan_k14_n05_052)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_052 htracks
  exact hp.trans (price_k14_n05_052 hdet)

#print axioms rows_k14_n05_052

#print axioms normalized_k14_n05_052

#print axioms height_k14_n05_052

#print axioms evaluate_k14_n05_052

#print axioms chopped_k14_n05_052

#print axioms price_k14_n05_052

#print axioms sheet_k14_n05_052

def z_k14_n05_053 : intRows 5 := ![![19386,19386,19386,20921,20921],![17566,19386,19386,21831,21831],![16152,19386,20800,20800,22862],![17769,17769,20800,20800,22862],![18476,18476,19386,20800,22862]]

def a_k14_n05_053 : digs 5 := ![-180000000000000,-180000000000000,-180000000000000,-180000000000000,-180000000000000]

def plan_k14_n05_053 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k14_n05_053 : ∀ i, ∑ j, z_k14_n05_053 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_053 : normalized (scaleRows 100000 z_k14_n05_053) :=
  normalized_of_rows (by decide) rows_k14_n05_053

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_053 : a_k14_n05_053 = fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_053 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_053 : wideNumer (10^18) plan_k14_n05_053 100000 z_k14_n05_053 a_k14_n05_053 = some 20991408505334478413435568384000000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_053 : Chopped (scaleRows 100000 z_k14_n05_053) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_053 i))) ((20991408505334478413435568384000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_053]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_053

theorem price_k14_n05_053 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_053)).det = (429031799196000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_053) * (normVol 4 * ((20991408505334478413435568384000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (96945592:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_053 hdet (by decide +kernel)

theorem sheet_k14_n05_053 (hf : FiniteKK 14 4) {D_k14_n05_053 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_053)
    (hasc : D_k14_n05_053 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_053, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_053)).det = (429031799196000000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_053) ∩ D_k14_n05_053) ≤ (96945592:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_053 100000 z_k14_n05_053 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_053 i)) = some 20991408505334478413435568384000000000000000000000000000 := by
    rw [←height_k14_n05_053]
    exact evaluate_k14_n05_053
  have htracks : tracks 14 D_k14_n05_053 (scaleRows 100000 z_k14_n05_053) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_053 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_053) (D := D_k14_n05_053)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_053 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 20991408505334478413435568384000000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_053 i)) (Z := z_k14_n05_053) (D := D_k14_n05_053) (t := plan_k14_n05_053)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_053 htracks
  exact hp.trans (price_k14_n05_053 hdet)

#print axioms rows_k14_n05_053

#print axioms normalized_k14_n05_053

#print axioms height_k14_n05_053

#print axioms evaluate_k14_n05_053

#print axioms chopped_k14_n05_053

#print axioms price_k14_n05_053

#print axioms sheet_k14_n05_053

def z_k14_n05_054 : intRows 5 := ![![19386,19386,19386,20921,20921],![17566,19386,19386,21831,21831],![16152,19386,20800,20800,22862],![17566,19386,19386,20800,22862],![18476,18476,19386,20800,22862]]

def a_k14_n05_054 : digs 5 := ![-180000000000000,-180000000000000,-180000000000000,-180000000000000,-180000000000000]

def plan_k14_n05_054 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 3 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k14_n05_054 : ∀ i, ∑ j, z_k14_n05_054 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_054 : normalized (scaleRows 100000 z_k14_n05_054) :=
  normalized_of_rows (by decide) rows_k14_n05_054

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_054 : a_k14_n05_054 = fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_054 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_054 : wideNumer (10^18) plan_k14_n05_054 100000 z_k14_n05_054 a_k14_n05_054 = some 20973889414604656453054405478400000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_054 : Chopped (scaleRows 100000 z_k14_n05_054) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_054 i))) ((20973889414604656453054405478400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_054]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_054

theorem price_k14_n05_054 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_054)).det = (-241446467080000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_054) * (normVol 4 * ((20973889414604656453054405478400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (54512592:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_054 hdet (by decide +kernel)

theorem sheet_k14_n05_054 (hf : FiniteKK 14 4) {D_k14_n05_054 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_054)
    (hasc : D_k14_n05_054 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_054, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_054)).det = (-241446467080000000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_054) ∩ D_k14_n05_054) ≤ (54512592:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_054 100000 z_k14_n05_054 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_054 i)) = some 20973889414604656453054405478400000000000000000000000000 := by
    rw [←height_k14_n05_054]
    exact evaluate_k14_n05_054
  have htracks : tracks 14 D_k14_n05_054 (scaleRows 100000 z_k14_n05_054) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_054 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_054) (D := D_k14_n05_054)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_054 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 20973889414604656453054405478400000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_054 i)) (Z := z_k14_n05_054) (D := D_k14_n05_054) (t := plan_k14_n05_054)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_054 htracks
  exact hp.trans (price_k14_n05_054 hdet)

#print axioms rows_k14_n05_054

#print axioms normalized_k14_n05_054

#print axioms height_k14_n05_054

#print axioms evaluate_k14_n05_054

#print axioms chopped_k14_n05_054

#print axioms price_k14_n05_054

#print axioms sheet_k14_n05_054

def z_k14_n05_055 : intRows 5 := ![![19386,19386,19386,20921,20921],![18800,18800,20800,20800,20800],![18214,19386,20800,20800,20800],![19386,19386,19628,20800,20800],![19386,19386,19386,20800,21042]]

def a_k14_n05_055 : digs 5 := ![-180000000000000,-180000000000000,-180000000000000,-180000000000000,-180000000000000]

def plan_k14_n05_055 : MidPlan 5 3 := (.node 2 4 (.node 1 4 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k14_n05_055 : ∀ i, ∑ j, z_k14_n05_055 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_055 : normalized (scaleRows 100000 z_k14_n05_055) :=
  normalized_of_rows (by decide) rows_k14_n05_055

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_055 : a_k14_n05_055 = fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_055 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_055 : wideNumer (10^18) plan_k14_n05_055 100000 z_k14_n05_055 a_k14_n05_055 = some 16913208430371456790975880755200000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_055 : Chopped (scaleRows 100000 z_k14_n05_055) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_055 i))) ((16913208430371456790975880755200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_055]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_055

theorem price_k14_n05_055 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_055)).det = (2011064334400000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_055) * (normVol 4 * ((16913208430371456790975880755200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (366142:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_055 hdet (by decide +kernel)

theorem sheet_k14_n05_055 (hf : FiniteKK 14 4) {D_k14_n05_055 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_055)
    (hasc : D_k14_n05_055 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_055, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_055)).det = (2011064334400000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_055) ∩ D_k14_n05_055) ≤ (366142:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_055 100000 z_k14_n05_055 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_055 i)) = some 16913208430371456790975880755200000000000000000000000000 := by
    rw [←height_k14_n05_055]
    exact evaluate_k14_n05_055
  have htracks : tracks 14 D_k14_n05_055 (scaleRows 100000 z_k14_n05_055) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_055 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_055) (D := D_k14_n05_055)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_055 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 16913208430371456790975880755200000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_055 i)) (Z := z_k14_n05_055) (D := D_k14_n05_055) (t := plan_k14_n05_055)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_055 htracks
  exact hp.trans (price_k14_n05_055 hdet)

#print axioms rows_k14_n05_055

#print axioms normalized_k14_n05_055

#print axioms height_k14_n05_055

#print axioms evaluate_k14_n05_055

#print axioms chopped_k14_n05_055

#print axioms price_k14_n05_055

#print axioms sheet_k14_n05_055

def z_k14_n05_056 : intRows 5 := ![![19386,19386,19386,20921,20921],![18800,18800,20800,20800,20800],![18214,19386,20800,20800,20800],![16152,19386,20800,20800,22862],![17566,19386,19386,20800,22862]]

def a_k14_n05_056 : digs 5 := ![-180000000000000,-180000000000000,-180000000000000,-180000000000000,-180000000000000]

def plan_k14_n05_056 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 1 4 (.node 0 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k14_n05_056 : ∀ i, ∑ j, z_k14_n05_056 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_056 : normalized (scaleRows 100000 z_k14_n05_056) :=
  normalized_of_rows (by decide) rows_k14_n05_056

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_056 : a_k14_n05_056 = fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_056 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_056 : wideNumer (10^18) plan_k14_n05_056 100000 z_k14_n05_056 a_k14_n05_056 = some 18827285469867867186556466227200000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_056 : Chopped (scaleRows 100000 z_k14_n05_056) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_056 i))) ((18827285469867867186556466227200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_056]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_056

theorem price_k14_n05_056 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_056)).det = (-20673835520800000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_056) * (normVol 4 * ((18827285469867867186556466227200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (4189921:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_056 hdet (by decide +kernel)

theorem sheet_k14_n05_056 (hf : FiniteKK 14 4) {D_k14_n05_056 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_056)
    (hasc : D_k14_n05_056 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_056, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_056)).det = (-20673835520800000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_056) ∩ D_k14_n05_056) ≤ (4189921:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_056 100000 z_k14_n05_056 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_056 i)) = some 18827285469867867186556466227200000000000000000000000000 := by
    rw [←height_k14_n05_056]
    exact evaluate_k14_n05_056
  have htracks : tracks 14 D_k14_n05_056 (scaleRows 100000 z_k14_n05_056) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_056 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_056) (D := D_k14_n05_056)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_056 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 18827285469867867186556466227200000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_056 i)) (Z := z_k14_n05_056) (D := D_k14_n05_056) (t := plan_k14_n05_056)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_056 htracks
  exact hp.trans (price_k14_n05_056 hdet)

#print axioms rows_k14_n05_056

#print axioms normalized_k14_n05_056

#print axioms height_k14_n05_056

#print axioms evaluate_k14_n05_056

#print axioms chopped_k14_n05_056

#print axioms price_k14_n05_056

#print axioms sheet_k14_n05_056

def z_k14_n05_057 : intRows 5 := ![![19386,19386,19386,20921,20921],![18800,18800,20800,20800,20800],![18214,19386,20800,20800,20800],![19386,19386,19386,20800,21042],![17566,19386,19386,20800,22862]]

def a_k14_n05_057 : digs 5 := ![-180000000000000,-180000000000000,-180000000000000,-180000000000000,-180000000000000]

def plan_k14_n05_057 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 2 3 (.node 0 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k14_n05_057 : ∀ i, ∑ j, z_k14_n05_057 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_057 : normalized (scaleRows 100000 z_k14_n05_057) :=
  normalized_of_rows (by decide) rows_k14_n05_057

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_057 : a_k14_n05_057 = fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_057 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_057 : wideNumer (10^18) plan_k14_n05_057 100000 z_k14_n05_057 a_k14_n05_057 = some 17879432165927801569122923980800000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_057 : Chopped (scaleRows 100000 z_k14_n05_057) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_057 i))) ((17879432165927801569122923980800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_057]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_057

theorem price_k14_n05_057 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_057)).det = (18247517288000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_057) * (normVol 4 * ((17879432165927801569122923980800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (3512001:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_057 hdet (by decide +kernel)

theorem sheet_k14_n05_057 (hf : FiniteKK 14 4) {D_k14_n05_057 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_057)
    (hasc : D_k14_n05_057 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_057, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_057)).det = (18247517288000000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_057) ∩ D_k14_n05_057) ≤ (3512001:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_057 100000 z_k14_n05_057 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_057 i)) = some 17879432165927801569122923980800000000000000000000000000 := by
    rw [←height_k14_n05_057]
    exact evaluate_k14_n05_057
  have htracks : tracks 14 D_k14_n05_057 (scaleRows 100000 z_k14_n05_057) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_057 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_057) (D := D_k14_n05_057)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_057 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 17879432165927801569122923980800000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_057 i)) (Z := z_k14_n05_057) (D := D_k14_n05_057) (t := plan_k14_n05_057)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_057 htracks
  exact hp.trans (price_k14_n05_057 hdet)

#print axioms rows_k14_n05_057

#print axioms normalized_k14_n05_057

#print axioms height_k14_n05_057

#print axioms evaluate_k14_n05_057

#print axioms chopped_k14_n05_057

#print axioms price_k14_n05_057

#print axioms sheet_k14_n05_057

def z_k14_n05_058 : intRows 5 := ![![19386,19386,19386,20921,20921],![18800,18800,20800,20800,20800],![16152,19386,20800,20800,22862],![17769,17769,20800,20800,22862],![18476,18476,19386,20800,22862]]

def a_k14_n05_058 : digs 5 := ![-180000000000000,-180000000000000,-180000000000000,-180000000000000,-180000000000000]

def plan_k14_n05_058 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 3 (.node 1 4 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k14_n05_058 : ∀ i, ∑ j, z_k14_n05_058 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_058 : normalized (scaleRows 100000 z_k14_n05_058) :=
  normalized_of_rows (by decide) rows_k14_n05_058

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_058 : a_k14_n05_058 = fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_058 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_058 : wideNumer (10^18) plan_k14_n05_058 100000 z_k14_n05_058 a_k14_n05_058 = some 19891904066283676267376902195200000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_058 : Chopped (scaleRows 100000 z_k14_n05_058) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_058 i))) ((19891904066283676267376902195200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_058]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_058

theorem price_k14_n05_058 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_058)).det = (-57047085387600000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_058) * (normVol 4 * ((19891904066283676267376902195200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (12215376:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_058 hdet (by decide +kernel)

theorem sheet_k14_n05_058 (hf : FiniteKK 14 4) {D_k14_n05_058 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_058)
    (hasc : D_k14_n05_058 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_058, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_058)).det = (-57047085387600000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_058) ∩ D_k14_n05_058) ≤ (12215376:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_058 100000 z_k14_n05_058 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_058 i)) = some 19891904066283676267376902195200000000000000000000000000 := by
    rw [←height_k14_n05_058]
    exact evaluate_k14_n05_058
  have htracks : tracks 14 D_k14_n05_058 (scaleRows 100000 z_k14_n05_058) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_058 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_058) (D := D_k14_n05_058)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_058 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 19891904066283676267376902195200000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_058 i)) (Z := z_k14_n05_058) (D := D_k14_n05_058) (t := plan_k14_n05_058)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_058 htracks
  exact hp.trans (price_k14_n05_058 hdet)

#print axioms rows_k14_n05_058

#print axioms normalized_k14_n05_058

#print axioms height_k14_n05_058

#print axioms evaluate_k14_n05_058

#print axioms chopped_k14_n05_058

#print axioms price_k14_n05_058

#print axioms sheet_k14_n05_058

def z_k14_n05_059 : intRows 5 := ![![19386,19386,19386,20921,20921],![18800,18800,20800,20800,20800],![16152,19386,20800,20800,22862],![17566,19386,19386,20800,22862],![18476,18476,19386,20800,22862]]

def a_k14_n05_059 : digs 5 := ![-180000000000000,-180000000000000,-180000000000000,-180000000000000,-180000000000000]

def plan_k14_n05_059 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k14_n05_059 : ∀ i, ∑ j, z_k14_n05_059 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_059 : normalized (scaleRows 100000 z_k14_n05_059) :=
  normalized_of_rows (by decide) rows_k14_n05_059

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_059 : a_k14_n05_059 = fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_059 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_059 : wideNumer (10^18) plan_k14_n05_059 100000 z_k14_n05_059 a_k14_n05_059 = some 19868089128048396577006614835200000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_059 : Chopped (scaleRows 100000 z_k14_n05_059) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_059 i))) ((19868089128048396577006614835200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_059]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_059

theorem price_k14_n05_059 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_059)).det = (32104420348000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_059) * (normVol 4 * ((19868089128048396577006614835200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (6866224:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_059 hdet (by decide +kernel)

theorem sheet_k14_n05_059 (hf : FiniteKK 14 4) {D_k14_n05_059 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_059)
    (hasc : D_k14_n05_059 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_059, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_059)).det = (32104420348000000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_059) ∩ D_k14_n05_059) ≤ (6866224:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_059 100000 z_k14_n05_059 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_059 i)) = some 19868089128048396577006614835200000000000000000000000000 := by
    rw [←height_k14_n05_059]
    exact evaluate_k14_n05_059
  have htracks : tracks 14 D_k14_n05_059 (scaleRows 100000 z_k14_n05_059) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_059 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_059) (D := D_k14_n05_059)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_059 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 19868089128048396577006614835200000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_059 i)) (Z := z_k14_n05_059) (D := D_k14_n05_059) (t := plan_k14_n05_059)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_059 htracks
  exact hp.trans (price_k14_n05_059 hdet)

#print axioms rows_k14_n05_059

#print axioms normalized_k14_n05_059

#print axioms height_k14_n05_059

#print axioms evaluate_k14_n05_059

#print axioms chopped_k14_n05_059

#print axioms price_k14_n05_059

#print axioms sheet_k14_n05_059

def z_k14_n05_060 : intRows 5 := ![![19386,19386,19386,20921,20921],![18800,18800,20800,20800,20800],![19386,19386,19386,20800,21042],![17566,19386,19386,20800,22862],![18476,18476,19386,20800,22862]]

def a_k14_n05_060 : digs 5 := ![-180000000000000,-180000000000000,-180000000000000,-180000000000000,-180000000000000]

def plan_k14_n05_060 : MidPlan 5 3 := (.node 1 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 1 4 (.node 0 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k14_n05_060 : ∀ i, ∑ j, z_k14_n05_060 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_060 : normalized (scaleRows 100000 z_k14_n05_060) :=
  normalized_of_rows (by decide) rows_k14_n05_060

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_060 : a_k14_n05_060 = fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_060 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_060 : wideNumer (10^18) plan_k14_n05_060 100000 z_k14_n05_060 a_k14_n05_060 = some 18871189755437977385614924953600000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_060 : Chopped (scaleRows 100000 z_k14_n05_060) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_060 i))) ((18871189755437977385614924953600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_060]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_060

theorem price_k14_n05_060 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_060)).det = (-28336588280000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_060) * (normVol 4 * ((18871189755437977385614924953600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (5756306:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_060 hdet (by decide +kernel)

theorem sheet_k14_n05_060 (hf : FiniteKK 14 4) {D_k14_n05_060 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_060)
    (hasc : D_k14_n05_060 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_060, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_060)).det = (-28336588280000000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_060) ∩ D_k14_n05_060) ≤ (5756306:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_060 100000 z_k14_n05_060 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_060 i)) = some 18871189755437977385614924953600000000000000000000000000 := by
    rw [←height_k14_n05_060]
    exact evaluate_k14_n05_060
  have htracks : tracks 14 D_k14_n05_060 (scaleRows 100000 z_k14_n05_060) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_060 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_060) (D := D_k14_n05_060)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_060 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 18871189755437977385614924953600000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_060 i)) (Z := z_k14_n05_060) (D := D_k14_n05_060) (t := plan_k14_n05_060)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_060 htracks
  exact hp.trans (price_k14_n05_060 hdet)

#print axioms rows_k14_n05_060

#print axioms normalized_k14_n05_060

#print axioms height_k14_n05_060

#print axioms evaluate_k14_n05_060

#print axioms chopped_k14_n05_060

#print axioms price_k14_n05_060

#print axioms sheet_k14_n05_060

def z_k14_n05_061 : intRows 5 := ![![19386,19386,19386,19386,22456],![17566,19386,19386,19386,24276],![18476,18476,19386,19386,24276],![17769,17769,20800,20800,22862],![18476,18476,19386,20800,22862]]

def a_k14_n05_061 : digs 5 := ![-180000000000000,-180000000000000,-180000000000000,-180000000000000,-180000000000000]

def plan_k14_n05_061 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k14_n05_061 : ∀ i, ∑ j, z_k14_n05_061 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_061 : normalized (scaleRows 100000 z_k14_n05_061) :=
  normalized_of_rows (by decide) rows_k14_n05_061

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_061 : a_k14_n05_061 = fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_061 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_061 : wideNumer (10^18) plan_k14_n05_061 100000 z_k14_n05_061 a_k14_n05_061 = some 23671005614047689911586526464000000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_061 : Chopped (scaleRows 100000 z_k14_n05_061) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_061 i))) ((23671005614047689911586526464000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_061]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_061

theorem price_k14_n05_061 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_061)).det = (331139965520000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_061) * (normVol 4 * ((23671005614047689911586526464000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (84377239:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_061 hdet (by decide +kernel)

theorem sheet_k14_n05_061 (hf : FiniteKK 14 4) {D_k14_n05_061 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_061)
    (hasc : D_k14_n05_061 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_061, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_061)).det = (331139965520000000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_061) ∩ D_k14_n05_061) ≤ (84377239:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_061 100000 z_k14_n05_061 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_061 i)) = some 23671005614047689911586526464000000000000000000000000000 := by
    rw [←height_k14_n05_061]
    exact evaluate_k14_n05_061
  have htracks : tracks 14 D_k14_n05_061 (scaleRows 100000 z_k14_n05_061) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_061 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_061) (D := D_k14_n05_061)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_061 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 23671005614047689911586526464000000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_061 i)) (Z := z_k14_n05_061) (D := D_k14_n05_061) (t := plan_k14_n05_061)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_061 htracks
  exact hp.trans (price_k14_n05_061 hdet)

#print axioms rows_k14_n05_061

#print axioms normalized_k14_n05_061

#print axioms height_k14_n05_061

#print axioms evaluate_k14_n05_061

#print axioms chopped_k14_n05_061

#print axioms price_k14_n05_061

#print axioms sheet_k14_n05_061

def z_k14_n05_062 : intRows 5 := ![![19386,19386,19386,19386,22456],![17566,19386,19386,19386,24276],![16152,19386,20800,20800,22862],![17769,17769,20800,20800,22862],![18476,18476,19386,20800,22862]]

def a_k14_n05_062 : digs 5 := ![-180000000000000,-180000000000000,-180000000000000,-180000000000000,-180000000000000]

def plan_k14_n05_062 : MidPlan 5 3 := (.node 0 2 (.node 1 3 (.node 2 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k14_n05_062 : ∀ i, ∑ j, z_k14_n05_062 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_062 : normalized (scaleRows 100000 z_k14_n05_062) :=
  normalized_of_rows (by decide) rows_k14_n05_062

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_062 : a_k14_n05_062 = fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_062 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_062 : wideNumer (10^18) plan_k14_n05_062 100000 z_k14_n05_062 a_k14_n05_062 = some 22745972835522632853394730035200000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_062 : Chopped (scaleRows 100000 z_k14_n05_062) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_062 i))) ((22745972835522632853394730035200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_062]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_062

theorem price_k14_n05_062 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_062)).det = (-588410246424000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_062) * (normVol 4 * ((22745972835522632853394730035200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (144072717:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_062 hdet (by decide +kernel)

theorem sheet_k14_n05_062 (hf : FiniteKK 14 4) {D_k14_n05_062 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_062)
    (hasc : D_k14_n05_062 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_062, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_062)).det = (-588410246424000000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_062) ∩ D_k14_n05_062) ≤ (144072717:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_062 100000 z_k14_n05_062 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_062 i)) = some 22745972835522632853394730035200000000000000000000000000 := by
    rw [←height_k14_n05_062]
    exact evaluate_k14_n05_062
  have htracks : tracks 14 D_k14_n05_062 (scaleRows 100000 z_k14_n05_062) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_062 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_062) (D := D_k14_n05_062)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_062 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 22745972835522632853394730035200000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_062 i)) (Z := z_k14_n05_062) (D := D_k14_n05_062) (t := plan_k14_n05_062)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_062 htracks
  exact hp.trans (price_k14_n05_062 hdet)

#print axioms rows_k14_n05_062

#print axioms normalized_k14_n05_062

#print axioms height_k14_n05_062

#print axioms evaluate_k14_n05_062

#print axioms chopped_k14_n05_062

#print axioms price_k14_n05_062

#print axioms sheet_k14_n05_062

def z_k14_n05_063 : intRows 5 := ![![9693,9693,9693,9693,11228],![8783,9693,9693,9693,12138],![8076,9693,10400,10400,11431],![8783,9693,9693,10400,11431],![9238,9238,9693,10400,11431]]

def a_k14_n05_063 : digs 5 := ![-90000000000000,-90000000000000,-90000000000000,-90000000000000,-90000000000000]

def plan_k14_n05_063 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k14_n05_063 : ∀ i, ∑ j, z_k14_n05_063 i j = 50000 := by
  decide +kernel

theorem normalized_k14_n05_063 : normalized (scaleRows 50000 z_k14_n05_063) :=
  normalized_of_rows (by decide) rows_k14_n05_063

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_063 : a_k14_n05_063 = fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_063 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_063 : wideNumer (10^18) plan_k14_n05_063 50000 z_k14_n05_063 a_k14_n05_063 = some 5678138147082393753743066380800000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_063 : Chopped (scaleRows 50000 z_k14_n05_063) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_063 i))) ((5678138147082393753743066380800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k14_n05_063]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_063

theorem price_k14_n05_063 (hdet : (fullMatrix (scaleRows 50000 z_k14_n05_063)).det = (10348123922500000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k14_n05_063) * (normVol 4 * ((5678138147082393753743066380800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (80960755:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_063 hdet (by decide +kernel)

theorem sheet_k14_n05_063 (hf : FiniteKK 14 4) {D_k14_n05_063 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_063)
    (hasc : D_k14_n05_063 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_063, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k14_n05_063)).det = (10348123922500000:ℤ) / (50000^5:ℤ)) :
    sheet 14 (shell (scaleRows 50000 z_k14_n05_063) ∩ D_k14_n05_063) ≤ (80960755:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_063 50000 z_k14_n05_063 (fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_063 i)) = some 5678138147082393753743066380800000000000000000000000000 := by
    rw [←height_k14_n05_063]
    exact evaluate_k14_n05_063
  have htracks : tracks 14 D_k14_n05_063 (scaleRows 50000 z_k14_n05_063) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_063 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k14_n05_063) (D := D_k14_n05_063)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_063 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 5678138147082393753743066380800000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_063 i)) (Z := z_k14_n05_063) (D := D_k14_n05_063) (t := plan_k14_n05_063)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_063 htracks
  exact hp.trans (price_k14_n05_063 hdet)

#print axioms rows_k14_n05_063

#print axioms normalized_k14_n05_063

#print axioms height_k14_n05_063

#print axioms evaluate_k14_n05_063

#print axioms chopped_k14_n05_063

#print axioms price_k14_n05_063

#print axioms sheet_k14_n05_063

def z_k14_n05_064 : intRows 5 := ![![9693,9693,9693,9693,11228],![9400,9400,10400,10400,10400],![9107,9693,10400,10400,10400],![9693,9693,9814,10400,10400],![9693,9693,9693,10400,10521]]

def a_k14_n05_064 : digs 5 := ![-90000000000000,-90000000000000,-90000000000000,-90000000000000,-90000000000000]

def plan_k14_n05_064 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k14_n05_064 : ∀ i, ∑ j, z_k14_n05_064 i j = 50000 := by
  decide +kernel

theorem normalized_k14_n05_064 : normalized (scaleRows 50000 z_k14_n05_064) :=
  normalized_of_rows (by decide) rows_k14_n05_064

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_064 : a_k14_n05_064 = fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_064 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_064 : wideNumer (10^18) plan_k14_n05_064 50000 z_k14_n05_064 a_k14_n05_064 = some 4385449774459450956266589657600000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_064 : Chopped (scaleRows 50000 z_k14_n05_064) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_064 i))) ((4385449774459450956266589657600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k14_n05_064]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_064

theorem price_k14_n05_064 (hdet : (fullMatrix (scaleRows 50000 z_k14_n05_064)).det = (-734412440300000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k14_n05_064) * (normVol 4 * ((4385449774459450956266589657600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (4437733:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_064 hdet (by decide +kernel)

theorem sheet_k14_n05_064 (hf : FiniteKK 14 4) {D_k14_n05_064 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_064)
    (hasc : D_k14_n05_064 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_064, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k14_n05_064)).det = (-734412440300000:ℤ) / (50000^5:ℤ)) :
    sheet 14 (shell (scaleRows 50000 z_k14_n05_064) ∩ D_k14_n05_064) ≤ (4437733:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_064 50000 z_k14_n05_064 (fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_064 i)) = some 4385449774459450956266589657600000000000000000000000000 := by
    rw [←height_k14_n05_064]
    exact evaluate_k14_n05_064
  have htracks : tracks 14 D_k14_n05_064 (scaleRows 50000 z_k14_n05_064) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_064 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k14_n05_064) (D := D_k14_n05_064)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_064 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 4385449774459450956266589657600000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_064 i)) (Z := z_k14_n05_064) (D := D_k14_n05_064) (t := plan_k14_n05_064)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_064 htracks
  exact hp.trans (price_k14_n05_064 hdet)

#print axioms rows_k14_n05_064

#print axioms normalized_k14_n05_064

#print axioms height_k14_n05_064

#print axioms evaluate_k14_n05_064

#print axioms chopped_k14_n05_064

#print axioms price_k14_n05_064

#print axioms sheet_k14_n05_064

def z_k14_n05_065 : intRows 5 := ![![9693,9693,9693,9693,11228],![9400,9400,10400,10400,10400],![9107,9693,10400,10400,10400],![8076,9693,10400,10400,11431],![8783,9693,9693,10400,11431]]

def a_k14_n05_065 : digs 5 := ![-90000000000000,-90000000000000,-90000000000000,-90000000000000,-90000000000000]

def plan_k14_n05_065 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 1 4 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k14_n05_065 : ∀ i, ∑ j, z_k14_n05_065 i j = 50000 := by
  decide +kernel

theorem normalized_k14_n05_065 : normalized (scaleRows 50000 z_k14_n05_065) :=
  normalized_of_rows (by decide) rows_k14_n05_065

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_065 : a_k14_n05_065 = fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_065 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_065 : wideNumer (10^18) plan_k14_n05_065 50000 z_k14_n05_065 a_k14_n05_065 = some 4888774078000382220502490150400000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_065 : Chopped (scaleRows 50000 z_k14_n05_065) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_065 i))) ((4888774078000382220502490150400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k14_n05_065]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_065

theorem price_k14_n05_065 (hdet : (fullMatrix (scaleRows 50000 z_k14_n05_065)).det = (7549794273350000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k14_n05_065) * (normVol 4 * ((4888774078000382220502490150400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (50855984:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_065 hdet (by decide +kernel)

theorem sheet_k14_n05_065 (hf : FiniteKK 14 4) {D_k14_n05_065 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_065)
    (hasc : D_k14_n05_065 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_065, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k14_n05_065)).det = (7549794273350000:ℤ) / (50000^5:ℤ)) :
    sheet 14 (shell (scaleRows 50000 z_k14_n05_065) ∩ D_k14_n05_065) ≤ (50855984:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_065 50000 z_k14_n05_065 (fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_065 i)) = some 4888774078000382220502490150400000000000000000000000000 := by
    rw [←height_k14_n05_065]
    exact evaluate_k14_n05_065
  have htracks : tracks 14 D_k14_n05_065 (scaleRows 50000 z_k14_n05_065) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_065 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k14_n05_065) (D := D_k14_n05_065)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_065 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 4888774078000382220502490150400000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_065 i)) (Z := z_k14_n05_065) (D := D_k14_n05_065) (t := plan_k14_n05_065)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_065 htracks
  exact hp.trans (price_k14_n05_065 hdet)

#print axioms rows_k14_n05_065

#print axioms normalized_k14_n05_065

#print axioms height_k14_n05_065

#print axioms evaluate_k14_n05_065

#print axioms chopped_k14_n05_065

#print axioms price_k14_n05_065

#print axioms sheet_k14_n05_065

def z_k14_n05_066 : intRows 5 := ![![9693,9693,9693,9693,11228],![9400,9400,10400,10400,10400],![9107,9693,10400,10400,10400],![9693,9693,9693,10400,10521],![8783,9693,9693,10400,11431]]

def a_k14_n05_066 : digs 5 := ![-90000000000000,-90000000000000,-90000000000000,-90000000000000,-90000000000000]

def plan_k14_n05_066 : MidPlan 5 3 := (.node 1 4 (.node 0 2 (.node 2 4 .leaf .leaf) (.node 3 4 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k14_n05_066 : ∀ i, ∑ j, z_k14_n05_066 i j = 50000 := by
  decide +kernel

theorem normalized_k14_n05_066 : normalized (scaleRows 50000 z_k14_n05_066) :=
  normalized_of_rows (by decide) rows_k14_n05_066

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_066 : a_k14_n05_066 = fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_066 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_066 : wideNumer (10^18) plan_k14_n05_066 50000 z_k14_n05_066 a_k14_n05_066 = some 4634753310198337694298674688000000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_066 : Chopped (scaleRows 50000 z_k14_n05_066) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_066 i))) ((4634753310198337694298674688000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k14_n05_066]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_066

theorem price_k14_n05_066 (hdet : (fullMatrix (scaleRows 50000 z_k14_n05_066)).det = (-6663736943500000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k14_n05_066) * (normVol 4 * ((4634753310198337694298674688000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (42555083:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_066 hdet (by decide +kernel)

theorem sheet_k14_n05_066 (hf : FiniteKK 14 4) {D_k14_n05_066 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_066)
    (hasc : D_k14_n05_066 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_066, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k14_n05_066)).det = (-6663736943500000:ℤ) / (50000^5:ℤ)) :
    sheet 14 (shell (scaleRows 50000 z_k14_n05_066) ∩ D_k14_n05_066) ≤ (42555083:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_066 50000 z_k14_n05_066 (fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_066 i)) = some 4634753310198337694298674688000000000000000000000000000 := by
    rw [←height_k14_n05_066]
    exact evaluate_k14_n05_066
  have htracks : tracks 14 D_k14_n05_066 (scaleRows 50000 z_k14_n05_066) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_066 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k14_n05_066) (D := D_k14_n05_066)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_066 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 4634753310198337694298674688000000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_066 i)) (Z := z_k14_n05_066) (D := D_k14_n05_066) (t := plan_k14_n05_066)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_066 htracks
  exact hp.trans (price_k14_n05_066 hdet)

#print axioms rows_k14_n05_066

#print axioms normalized_k14_n05_066

#print axioms height_k14_n05_066

#print axioms evaluate_k14_n05_066

#print axioms chopped_k14_n05_066

#print axioms price_k14_n05_066

#print axioms sheet_k14_n05_066

def z_k14_n05_067 : intRows 5 := ![![19386,19386,19386,19386,22456],![18800,18800,20800,20800,20800],![16152,19386,20800,20800,22862],![17769,17769,20800,20800,22862],![18476,18476,19386,20800,22862]]

def a_k14_n05_067 : digs 5 := ![-180000000000000,-180000000000000,-180000000000000,-180000000000000,-180000000000000]

def plan_k14_n05_067 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 3 (.node 1 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k14_n05_067 : ∀ i, ∑ j, z_k14_n05_067 i j = 100000 := by
  decide +kernel

theorem normalized_k14_n05_067 : normalized (scaleRows 100000 z_k14_n05_067) :=
  normalized_of_rows (by decide) rows_k14_n05_067

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_067 : a_k14_n05_067 = fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_067 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_067 : wideNumer (10^18) plan_k14_n05_067 100000 z_k14_n05_067 a_k14_n05_067 = some 20648126751456703418763430809600000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_067 : Chopped (scaleRows 100000 z_k14_n05_067) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_067 i))) ((20648126751456703418763430809600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k14_n05_067]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_067

theorem price_k14_n05_067 (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_067)).det = (666649411058400000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k14_n05_067) * (normVol 4 * ((20648126751456703418763430809600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (148175077:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_067 hdet (by decide +kernel)

theorem sheet_k14_n05_067 (hf : FiniteKK 14 4) {D_k14_n05_067 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_067)
    (hasc : D_k14_n05_067 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_067, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k14_n05_067)).det = (666649411058400000:ℤ) / (100000^5:ℤ)) :
    sheet 14 (shell (scaleRows 100000 z_k14_n05_067) ∩ D_k14_n05_067) ≤ (148175077:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_067 100000 z_k14_n05_067 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_067 i)) = some 20648126751456703418763430809600000000000000000000000000 := by
    rw [←height_k14_n05_067]
    exact evaluate_k14_n05_067
  have htracks : tracks 14 D_k14_n05_067 (scaleRows 100000 z_k14_n05_067) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_067 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k14_n05_067) (D := D_k14_n05_067)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_067 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 20648126751456703418763430809600000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 100000 (z_k14_n05_067 i)) (Z := z_k14_n05_067) (D := D_k14_n05_067) (t := plan_k14_n05_067)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_067 htracks
  exact hp.trans (price_k14_n05_067 hdet)

#print axioms rows_k14_n05_067

#print axioms normalized_k14_n05_067

#print axioms height_k14_n05_067

#print axioms evaluate_k14_n05_067

#print axioms chopped_k14_n05_067

#print axioms price_k14_n05_067

#print axioms sheet_k14_n05_067

def z_k14_n05_068 : intRows 5 := ![![9693,9693,9693,9693,11228],![9400,9400,10400,10400,10400],![8076,9693,10400,10400,11431],![8783,9693,9693,10400,11431],![9238,9238,9693,10400,11431]]

def a_k14_n05_068 : digs 5 := ![-90000000000000,-90000000000000,-90000000000000,-90000000000000,-90000000000000]

def plan_k14_n05_068 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k14_n05_068 : ∀ i, ∑ j, z_k14_n05_068 i j = 50000 := by
  decide +kernel

theorem normalized_k14_n05_068 : normalized (scaleRows 50000 z_k14_n05_068) :=
  normalized_of_rows (by decide) rows_k14_n05_068

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_068 : a_k14_n05_068 = fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_068 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_068 : wideNumer (10^18) plan_k14_n05_068 50000 z_k14_n05_068 a_k14_n05_068 = some 5153505206382662711431662489600000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_068 : Chopped (scaleRows 50000 z_k14_n05_068) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_068 i))) ((5153505206382662711431662489600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k14_n05_068]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_068

theorem price_k14_n05_068 (hdet : (fullMatrix (scaleRows 50000 z_k14_n05_068)).det = (-11724083257250000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k14_n05_068) * (normVol 4 * ((5153505206382662711431662489600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (83250833:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_068 hdet (by decide +kernel)

theorem sheet_k14_n05_068 (hf : FiniteKK 14 4) {D_k14_n05_068 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_068)
    (hasc : D_k14_n05_068 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_068, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k14_n05_068)).det = (-11724083257250000:ℤ) / (50000^5:ℤ)) :
    sheet 14 (shell (scaleRows 50000 z_k14_n05_068) ∩ D_k14_n05_068) ≤ (83250833:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_068 50000 z_k14_n05_068 (fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_068 i)) = some 5153505206382662711431662489600000000000000000000000000 := by
    rw [←height_k14_n05_068]
    exact evaluate_k14_n05_068
  have htracks : tracks 14 D_k14_n05_068 (scaleRows 50000 z_k14_n05_068) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_068 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k14_n05_068) (D := D_k14_n05_068)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_068 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 5153505206382662711431662489600000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_068 i)) (Z := z_k14_n05_068) (D := D_k14_n05_068) (t := plan_k14_n05_068)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_068 htracks
  exact hp.trans (price_k14_n05_068 hdet)

#print axioms rows_k14_n05_068

#print axioms normalized_k14_n05_068

#print axioms height_k14_n05_068

#print axioms evaluate_k14_n05_068

#print axioms chopped_k14_n05_068

#print axioms price_k14_n05_068

#print axioms sheet_k14_n05_068

def z_k14_n05_069 : intRows 5 := ![![9693,9693,9693,9693,11228],![9400,9400,10400,10400,10400],![9693,9693,9693,10400,10521],![8783,9693,9693,10400,11431],![9238,9238,9693,10400,11431]]

def a_k14_n05_069 : digs 5 := ![-90000000000000,-90000000000000,-90000000000000,-90000000000000,-90000000000000]

def plan_k14_n05_069 : MidPlan 5 3 := (.node 1 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 2 4 .leaf .leaf)))

theorem rows_k14_n05_069 : ∀ i, ∑ j, z_k14_n05_069 i j = 50000 := by
  decide +kernel

theorem normalized_k14_n05_069 : normalized (scaleRows 50000 z_k14_n05_069) :=
  normalized_of_rows (by decide) rows_k14_n05_069

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_069 : a_k14_n05_069 = fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_069 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_069 : wideNumer (10^18) plan_k14_n05_069 50000 z_k14_n05_069 a_k14_n05_069 = some 4892280222333987314945793792000000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_069 : Chopped (scaleRows 50000 z_k14_n05_069) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_069 i))) ((4892280222333987314945793792000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k14_n05_069]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_069

theorem price_k14_n05_069 (hdet : (fullMatrix (scaleRows 50000 z_k14_n05_069)).det = (10348123922500000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k14_n05_069) * (normVol 4 * ((4892280222333987314945793792000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (69755735:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_069 hdet (by decide +kernel)

theorem sheet_k14_n05_069 (hf : FiniteKK 14 4) {D_k14_n05_069 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_069)
    (hasc : D_k14_n05_069 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_069, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k14_n05_069)).det = (10348123922500000:ℤ) / (50000^5:ℤ)) :
    sheet 14 (shell (scaleRows 50000 z_k14_n05_069) ∩ D_k14_n05_069) ≤ (69755735:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_069 50000 z_k14_n05_069 (fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_069 i)) = some 4892280222333987314945793792000000000000000000000000000 := by
    rw [←height_k14_n05_069]
    exact evaluate_k14_n05_069
  have htracks : tracks 14 D_k14_n05_069 (scaleRows 50000 z_k14_n05_069) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_069 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k14_n05_069) (D := D_k14_n05_069)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_069 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 4892280222333987314945793792000000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_069 i)) (Z := z_k14_n05_069) (D := D_k14_n05_069) (t := plan_k14_n05_069)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_069 htracks
  exact hp.trans (price_k14_n05_069 hdet)

#print axioms rows_k14_n05_069

#print axioms normalized_k14_n05_069

#print axioms height_k14_n05_069

#print axioms evaluate_k14_n05_069

#print axioms chopped_k14_n05_069

#print axioms price_k14_n05_069

#print axioms sheet_k14_n05_069

def z_k14_n05_070 : intRows 5 := ![![9693,9693,9693,9693,11228],![9400,9400,10400,10400,10400],![9107,9693,10400,10400,10400],![9693,9693,9814,10400,10400],![9693,9693,10107,10107,10400]]

def a_k14_n05_070 : digs 5 := ![-90000000000000,-90000000000000,-90000000000000,-90000000000000,-90000000000000]

def plan_k14_n05_070 : MidPlan 5 3 := (.node 0 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k14_n05_070 : ∀ i, ∑ j, z_k14_n05_070 i j = 50000 := by
  decide +kernel

theorem normalized_k14_n05_070 : normalized (scaleRows 50000 z_k14_n05_070) :=
  normalized_of_rows (by decide) rows_k14_n05_070

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_070 : a_k14_n05_070 = fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_070 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_070 : wideNumer (10^18) plan_k14_n05_070 50000 z_k14_n05_070 a_k14_n05_070 = some 4359951354927157069732954444800000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_070 : Chopped (scaleRows 50000 z_k14_n05_070) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_070 i))) ((4359951354927157069732954444800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k14_n05_070]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_070

theorem price_k14_n05_070 (hdet : (fullMatrix (scaleRows 50000 z_k14_n05_070)).det = (2082731079600000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k14_n05_070) * (normVol 4 * ((4359951354927157069732954444800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (12511859:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_070 hdet (by decide +kernel)

theorem sheet_k14_n05_070 (hf : FiniteKK 14 4) {D_k14_n05_070 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_070)
    (hasc : D_k14_n05_070 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_070, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k14_n05_070)).det = (2082731079600000:ℤ) / (50000^5:ℤ)) :
    sheet 14 (shell (scaleRows 50000 z_k14_n05_070) ∩ D_k14_n05_070) ≤ (12511859:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_070 50000 z_k14_n05_070 (fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_070 i)) = some 4359951354927157069732954444800000000000000000000000000 := by
    rw [←height_k14_n05_070]
    exact evaluate_k14_n05_070
  have htracks : tracks 14 D_k14_n05_070 (scaleRows 50000 z_k14_n05_070) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_070 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k14_n05_070) (D := D_k14_n05_070)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_070 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 4359951354927157069732954444800000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 50000 (z_k14_n05_070 i)) (Z := z_k14_n05_070) (D := D_k14_n05_070) (t := plan_k14_n05_070)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_070 htracks
  exact hp.trans (price_k14_n05_070 hdet)

#print axioms rows_k14_n05_070

#print axioms normalized_k14_n05_070

#print axioms height_k14_n05_070

#print axioms evaluate_k14_n05_070

#print axioms chopped_k14_n05_070

#print axioms price_k14_n05_070

#print axioms sheet_k14_n05_070

def z_k14_n05_071 : intRows 5 := ![![29079,29079,30614,30614,30614],![28200,28200,31200,31200,31200],![27321,29079,31200,31200,31200],![29079,29079,29442,31200,31200],![29079,29079,30321,30321,31200]]

def a_k14_n05_071 : digs 5 := ![-270000000000000,-270000000000000,-270000000000000,-270000000000000,-270000000000000]

def plan_k14_n05_071 : MidPlan 5 3 := (.node 2 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 2 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k14_n05_071 : ∀ i, ∑ j, z_k14_n05_071 i j = 150000 := by
  decide +kernel

theorem normalized_k14_n05_071 : normalized (scaleRows 150000 z_k14_n05_071) :=
  normalized_of_rows (by decide) rows_k14_n05_071

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_071 : a_k14_n05_071 = fun i => ExtD.bitHeight 14 18290559 2 5 150000 (z_k14_n05_071 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_071 : wideNumer (10^18) plan_k14_n05_071 150000 z_k14_n05_071 a_k14_n05_071 = some 37596693014562360980328739891200000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_071 : Chopped (scaleRows 150000 z_k14_n05_071) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 150000 (z_k14_n05_071 i))) ((37596693014562360980328739891200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k14_n05_071]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_071

theorem price_k14_n05_071 (hdet : (fullMatrix (scaleRows 150000 z_k14_n05_071)).det = (-119394822976200000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k14_n05_071) * (normVol 4 * ((37596693014562360980328739891200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (2828091:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_071 hdet (by decide +kernel)

theorem sheet_k14_n05_071 (hf : FiniteKK 14 4) {D_k14_n05_071 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_071)
    (hasc : D_k14_n05_071 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_071, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 150000 z_k14_n05_071)).det = (-119394822976200000:ℤ) / (150000^5:ℤ)) :
    sheet 14 (shell (scaleRows 150000 z_k14_n05_071) ∩ D_k14_n05_071) ≤ (2828091:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_071 150000 z_k14_n05_071 (fun i => ExtD.bitHeight 14 18290559 2 5 150000 (z_k14_n05_071 i)) = some 37596693014562360980328739891200000000000000000000000000 := by
    rw [←height_k14_n05_071]
    exact evaluate_k14_n05_071
  have htracks : tracks 14 D_k14_n05_071 (scaleRows 150000 z_k14_n05_071) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 14 18290559 2 5 150000 (z_k14_n05_071 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 150000) (Z := z_k14_n05_071) (D := D_k14_n05_071)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_071 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 37596693014562360980328739891200000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 2 5 150000 (z_k14_n05_071 i)) (Z := z_k14_n05_071) (D := D_k14_n05_071) (t := plan_k14_n05_071)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_071 htracks
  exact hp.trans (price_k14_n05_071 hdet)

#print axioms rows_k14_n05_071

#print axioms normalized_k14_n05_071

#print axioms height_k14_n05_071

#print axioms evaluate_k14_n05_071

#print axioms chopped_k14_n05_071

#print axioms price_k14_n05_071

#print axioms sheet_k14_n05_071

def z_k14_n05_072 : intRows 5 := ![![56338,56338,56338,65493,65493],![58158,58158,58158,62763,62763],![52698,58158,58158,65493,65493],![55428,55428,58158,65493,65493],![55428,55428,58158,62400,68586]]

def a_k14_n05_072 : digs 5 := ![-2628000000000000,-2628000000000000,-2628000000000000,-2628000000000000,-2628000000000000]

def plan_k14_n05_072 : MidPlan 5 3 := (.node 1 4 (.node 2 4 (.node 0 4 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)))

theorem rows_k14_n05_072 : ∀ i, ∑ j, z_k14_n05_072 i j = 300000 := by
  decide +kernel

theorem normalized_k14_n05_072 : normalized (scaleRows 300000 z_k14_n05_072) :=
  normalized_of_rows (by decide) rows_k14_n05_072

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_072 : a_k14_n05_072 = fun i => ExtD.bitHeight 14 18290559 3 5 300000 (z_k14_n05_072 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_072 : wideNumer (10^18) plan_k14_n05_072 300000 z_k14_n05_072 a_k14_n05_072 = some 4453493251288622765243912505188352000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_072 : Chopped (scaleRows 300000 z_k14_n05_072) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 14 18290559 3 5 300000 (z_k14_n05_072 i))) ((4453493251288622765243912505188352000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k14_n05_072]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_072

theorem price_k14_n05_072 (hdet : (fullMatrix (scaleRows 300000 z_k14_n05_072)).det = (-25172587112400000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k14_n05_072) * (normVol 4 * ((4453493251288622765243912505188352000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (551793868:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_072 hdet (by decide +kernel)

theorem sheet_k14_n05_072 (hf : FiniteKK 14 4) {D_k14_n05_072 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_072)
    (hasc : D_k14_n05_072 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_072, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 3 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k14_n05_072)).det = (-25172587112400000000:ℤ) / (300000^5:ℤ)) :
    sheet 14 (shell (scaleRows 300000 z_k14_n05_072) ∩ D_k14_n05_072) ≤ (551793868:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_072 300000 z_k14_n05_072 (fun i => ExtD.bitHeight 14 18290559 3 5 300000 (z_k14_n05_072 i)) = some 4453493251288622765243912505188352000000000000000000000000 := by
    rw [←height_k14_n05_072]
    exact evaluate_k14_n05_072
  have htracks : tracks 14 D_k14_n05_072 (scaleRows 300000 z_k14_n05_072) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 14 18290559 3 5 300000 (z_k14_n05_072 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k14_n05_072) (D := D_k14_n05_072)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_072 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 4453493251288622765243912505188352000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 3 5 300000 (z_k14_n05_072 i)) (Z := z_k14_n05_072) (D := D_k14_n05_072) (t := plan_k14_n05_072)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_072 htracks
  exact hp.trans (price_k14_n05_072 hdet)

#print axioms rows_k14_n05_072

#print axioms normalized_k14_n05_072

#print axioms height_k14_n05_072

#print axioms evaluate_k14_n05_072

#print axioms chopped_k14_n05_072

#print axioms price_k14_n05_072

#print axioms sheet_k14_n05_072

def z_k14_n05_073 : intRows 5 := ![![56338,56338,56338,65493,65493],![58158,58158,58158,62763,62763],![52698,58158,58158,65493,65493],![52698,58158,58158,62400,68586],![55428,55428,58158,62400,68586]]

def a_k14_n05_073 : digs 5 := ![-2628000000000000,-2628000000000000,-2628000000000000,-2628000000000000,-2628000000000000]

def plan_k14_n05_073 : MidPlan 5 3 := (.node 1 3 (.node 0 3 (.node 2 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 2 .leaf .leaf)))

theorem rows_k14_n05_073 : ∀ i, ∑ j, z_k14_n05_073 i j = 300000 := by
  decide +kernel

theorem normalized_k14_n05_073 : normalized (scaleRows 300000 z_k14_n05_073) :=
  normalized_of_rows (by decide) rows_k14_n05_073

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_073 : a_k14_n05_073 = fun i => ExtD.bitHeight 14 18290559 3 5 300000 (z_k14_n05_073 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_073 : wideNumer (10^18) plan_k14_n05_073 300000 z_k14_n05_073 a_k14_n05_073 = some 4458067635874283860651899071238144000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_073 : Chopped (scaleRows 300000 z_k14_n05_073) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 14 18290559 3 5 300000 (z_k14_n05_073 i))) ((4458067635874283860651899071238144000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k14_n05_073]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_073

theorem price_k14_n05_073 (hdet : (fullMatrix (scaleRows 300000 z_k14_n05_073)).det = (25172587112400000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k14_n05_073) * (normVol 4 * ((4458067635874283860651899071238144000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (552360641:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_073 hdet (by decide +kernel)

theorem sheet_k14_n05_073 (hf : FiniteKK 14 4) {D_k14_n05_073 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_073)
    (hasc : D_k14_n05_073 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_073, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 3 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k14_n05_073)).det = (25172587112400000000:ℤ) / (300000^5:ℤ)) :
    sheet 14 (shell (scaleRows 300000 z_k14_n05_073) ∩ D_k14_n05_073) ≤ (552360641:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_073 300000 z_k14_n05_073 (fun i => ExtD.bitHeight 14 18290559 3 5 300000 (z_k14_n05_073 i)) = some 4458067635874283860651899071238144000000000000000000000000 := by
    rw [←height_k14_n05_073]
    exact evaluate_k14_n05_073
  have htracks : tracks 14 D_k14_n05_073 (scaleRows 300000 z_k14_n05_073) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 14 18290559 3 5 300000 (z_k14_n05_073 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k14_n05_073) (D := D_k14_n05_073)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_073 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 4458067635874283860651899071238144000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 3 5 300000 (z_k14_n05_073 i)) (Z := z_k14_n05_073) (D := D_k14_n05_073) (t := plan_k14_n05_073)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_073 htracks
  exact hp.trans (price_k14_n05_073 hdet)

#print axioms rows_k14_n05_073

#print axioms normalized_k14_n05_073

#print axioms height_k14_n05_073

#print axioms evaluate_k14_n05_073

#print axioms chopped_k14_n05_073

#print axioms price_k14_n05_073

#print axioms sheet_k14_n05_073

def z_k14_n05_074 : intRows 5 := ![![56338,56338,56338,65493,65493],![58158,58158,58158,62763,62763],![58158,58158,58158,62400,63126],![52698,58158,58158,62400,68586],![55428,55428,58158,62400,68586]]

def a_k14_n05_074 : digs 5 := ![-2628000000000000,-2628000000000000,-2628000000000000,-2628000000000000,-2628000000000000]

def plan_k14_n05_074 : MidPlan 5 3 := (.node 1 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k14_n05_074 : ∀ i, ∑ j, z_k14_n05_074 i j = 300000 := by
  decide +kernel

theorem normalized_k14_n05_074 : normalized (scaleRows 300000 z_k14_n05_074) :=
  normalized_of_rows (by decide) rows_k14_n05_074

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_074 : a_k14_n05_074 = fun i => ExtD.bitHeight 14 18290559 3 5 300000 (z_k14_n05_074 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_074 : wideNumer (10^18) plan_k14_n05_074 300000 z_k14_n05_074 a_k14_n05_074 = some 4245743635164188008410712973266944000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_074 : Chopped (scaleRows 300000 z_k14_n05_074) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 14 18290559 3 5 300000 (z_k14_n05_074 i))) ((4245743635164188008410712973266944000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k14_n05_074]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_074

theorem price_k14_n05_074 (hdet : (fullMatrix (scaleRows 300000 z_k14_n05_074)).det = (-2954299748400000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k14_n05_074) * (normVol 4 * ((4245743635164188008410712973266944000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (61738567:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_074 hdet (by decide +kernel)

theorem sheet_k14_n05_074 (hf : FiniteKK 14 4) {D_k14_n05_074 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_074)
    (hasc : D_k14_n05_074 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_074, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 3 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k14_n05_074)).det = (-2954299748400000000:ℤ) / (300000^5:ℤ)) :
    sheet 14 (shell (scaleRows 300000 z_k14_n05_074) ∩ D_k14_n05_074) ≤ (61738567:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_074 300000 z_k14_n05_074 (fun i => ExtD.bitHeight 14 18290559 3 5 300000 (z_k14_n05_074 i)) = some 4245743635164188008410712973266944000000000000000000000000 := by
    rw [←height_k14_n05_074]
    exact evaluate_k14_n05_074
  have htracks : tracks 14 D_k14_n05_074 (scaleRows 300000 z_k14_n05_074) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 14 18290559 3 5 300000 (z_k14_n05_074 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k14_n05_074) (D := D_k14_n05_074)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_074 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 4245743635164188008410712973266944000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 3 5 300000 (z_k14_n05_074 i)) (Z := z_k14_n05_074) (D := D_k14_n05_074) (t := plan_k14_n05_074)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_074 htracks
  exact hp.trans (price_k14_n05_074 hdet)

#print axioms rows_k14_n05_074

#print axioms normalized_k14_n05_074

#print axioms height_k14_n05_074

#print axioms evaluate_k14_n05_074

#print axioms chopped_k14_n05_074

#print axioms price_k14_n05_074

#print axioms sheet_k14_n05_074

def z_k14_n05_075 : intRows 5 := ![![56338,56338,56338,65493,65493],![58158,58158,58158,62400,63126],![52698,58158,58158,62400,68586],![55428,55428,58158,62400,68586],![56338,56338,56338,62400,68586]]

def a_k14_n05_075 : digs 5 := ![-2628000000000000,-2628000000000000,-2628000000000000,-2628000000000000,-2628000000000000]

def plan_k14_n05_075 : MidPlan 5 3 := (.node 1 2 (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k14_n05_075 : ∀ i, ∑ j, z_k14_n05_075 i j = 300000 := by
  decide +kernel

theorem normalized_k14_n05_075 : normalized (scaleRows 300000 z_k14_n05_075) :=
  normalized_of_rows (by decide) rows_k14_n05_075

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_075 : a_k14_n05_075 = fun i => ExtD.bitHeight 14 18290559 3 5 300000 (z_k14_n05_075 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_075 : wideNumer (10^18) plan_k14_n05_075 300000 z_k14_n05_075 a_k14_n05_075 = some 4457723539070623376247495854542848000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_075 : Chopped (scaleRows 300000 z_k14_n05_075) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 14 18290559 3 5 300000 (z_k14_n05_075 i))) ((4457723539070623376247495854542848000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k14_n05_075]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_075

theorem price_k14_n05_075 (hdet : (fullMatrix (scaleRows 300000 z_k14_n05_075)).det = (-25172587112400000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k14_n05_075) * (normVol 4 * ((4457723539070623376247495854542848000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (552318007:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_075 hdet (by decide +kernel)

theorem sheet_k14_n05_075 (hf : FiniteKK 14 4) {D_k14_n05_075 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_075)
    (hasc : D_k14_n05_075 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_075, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 3 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k14_n05_075)).det = (-25172587112400000000:ℤ) / (300000^5:ℤ)) :
    sheet 14 (shell (scaleRows 300000 z_k14_n05_075) ∩ D_k14_n05_075) ≤ (552318007:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_075 300000 z_k14_n05_075 (fun i => ExtD.bitHeight 14 18290559 3 5 300000 (z_k14_n05_075 i)) = some 4457723539070623376247495854542848000000000000000000000000 := by
    rw [←height_k14_n05_075]
    exact evaluate_k14_n05_075
  have htracks : tracks 14 D_k14_n05_075 (scaleRows 300000 z_k14_n05_075) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 14 18290559 3 5 300000 (z_k14_n05_075 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k14_n05_075) (D := D_k14_n05_075)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_075 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 4457723539070623376247495854542848000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 3 5 300000 (z_k14_n05_075 i)) (Z := z_k14_n05_075) (D := D_k14_n05_075) (t := plan_k14_n05_075)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_075 htracks
  exact hp.trans (price_k14_n05_075 hdet)

#print axioms rows_k14_n05_075

#print axioms normalized_k14_n05_075

#print axioms height_k14_n05_075

#print axioms evaluate_k14_n05_075

#print axioms chopped_k14_n05_075

#print axioms price_k14_n05_075

#print axioms sheet_k14_n05_075

def z_k14_n05_076 : intRows 5 := ![![29079,29079,29079,29079,33684],![26349,29079,29079,29079,36414],![27714,27714,29079,29079,36414],![28169,28169,28169,29079,36414],![28169,28169,28169,31200,34293]]

def a_k14_n05_076 : digs 5 := ![-1314000000000000,-1314000000000000,-1314000000000000,-1314000000000000,-1314000000000000]

def plan_k14_n05_076 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k14_n05_076 : ∀ i, ∑ j, z_k14_n05_076 i j = 150000 := by
  decide +kernel

theorem normalized_k14_n05_076 : normalized (scaleRows 150000 z_k14_n05_076) :=
  normalized_of_rows (by decide) rows_k14_n05_076

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_076 : a_k14_n05_076 = fun i => ExtD.bitHeight 14 18290559 3 5 150000 (z_k14_n05_076 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_076 : wideNumer (10^18) plan_k14_n05_076 150000 z_k14_n05_076 a_k14_n05_076 = some 1311851798682235030170806836280832000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_076 : Chopped (scaleRows 150000 z_k14_n05_076) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 14 18290559 3 5 150000 (z_k14_n05_076 i))) ((1311851798682235030170806836280832000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k14_n05_076]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_076

theorem price_k14_n05_076 (hdet : (fullMatrix (scaleRows 150000 z_k14_n05_076)).det = (-1078868761425000000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k14_n05_076) * (normVol 4 * ((1311851798682235030170806836280832000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (891685249:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_076 hdet (by decide +kernel)

theorem sheet_k14_n05_076 (hf : FiniteKK 14 4) {D_k14_n05_076 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_076)
    (hasc : D_k14_n05_076 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_076, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 3 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 150000 z_k14_n05_076)).det = (-1078868761425000000:ℤ) / (150000^5:ℤ)) :
    sheet 14 (shell (scaleRows 150000 z_k14_n05_076) ∩ D_k14_n05_076) ≤ (891685249:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_076 150000 z_k14_n05_076 (fun i => ExtD.bitHeight 14 18290559 3 5 150000 (z_k14_n05_076 i)) = some 1311851798682235030170806836280832000000000000000000000000 := by
    rw [←height_k14_n05_076]
    exact evaluate_k14_n05_076
  have htracks : tracks 14 D_k14_n05_076 (scaleRows 150000 z_k14_n05_076) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 14 18290559 3 5 150000 (z_k14_n05_076 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 150000) (Z := z_k14_n05_076) (D := D_k14_n05_076)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_076 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 1311851798682235030170806836280832000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 3 5 150000 (z_k14_n05_076 i)) (Z := z_k14_n05_076) (D := D_k14_n05_076) (t := plan_k14_n05_076)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_076 htracks
  exact hp.trans (price_k14_n05_076 hdet)

#print axioms rows_k14_n05_076

#print axioms normalized_k14_n05_076

#print axioms height_k14_n05_076

#print axioms evaluate_k14_n05_076

#print axioms chopped_k14_n05_076

#print axioms price_k14_n05_076

#print axioms sheet_k14_n05_076

def z_k14_n05_077 : intRows 5 := ![![29079,29079,29079,29079,33684],![26349,29079,29079,29079,36414],![27714,27714,29079,29079,36414],![27714,27714,29079,31200,34293],![28169,28169,28169,31200,34293]]

def a_k14_n05_077 : digs 5 := ![-1314000000000000,-1314000000000000,-1314000000000000,-1314000000000000,-1314000000000000]

def plan_k14_n05_077 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k14_n05_077 : ∀ i, ∑ j, z_k14_n05_077 i j = 150000 := by
  decide +kernel

theorem normalized_k14_n05_077 : normalized (scaleRows 150000 z_k14_n05_077) :=
  normalized_of_rows (by decide) rows_k14_n05_077

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_077 : a_k14_n05_077 = fun i => ExtD.bitHeight 14 18290559 3 5 150000 (z_k14_n05_077 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_077 : wideNumer (10^18) plan_k14_n05_077 150000 z_k14_n05_077 a_k14_n05_077 = some 1257493894475318062055239234199040000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_077 : Chopped (scaleRows 150000 z_k14_n05_077) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 14 18290559 3 5 150000 (z_k14_n05_077 i))) ((1257493894475318062055239234199040000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k14_n05_077]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_077

theorem price_k14_n05_077 (hdet : (fullMatrix (scaleRows 150000 z_k14_n05_077)).det = (1078868761425000000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k14_n05_077) * (normVol 4 * ((1257493894475318062055239234199040000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (854737370:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_077 hdet (by decide +kernel)

theorem sheet_k14_n05_077 (hf : FiniteKK 14 4) {D_k14_n05_077 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_077)
    (hasc : D_k14_n05_077 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_077, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 3 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 150000 z_k14_n05_077)).det = (1078868761425000000:ℤ) / (150000^5:ℤ)) :
    sheet 14 (shell (scaleRows 150000 z_k14_n05_077) ∩ D_k14_n05_077) ≤ (854737370:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_077 150000 z_k14_n05_077 (fun i => ExtD.bitHeight 14 18290559 3 5 150000 (z_k14_n05_077 i)) = some 1257493894475318062055239234199040000000000000000000000000 := by
    rw [←height_k14_n05_077]
    exact evaluate_k14_n05_077
  have htracks : tracks 14 D_k14_n05_077 (scaleRows 150000 z_k14_n05_077) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 14 18290559 3 5 150000 (z_k14_n05_077 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 150000) (Z := z_k14_n05_077) (D := D_k14_n05_077)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_077 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 1257493894475318062055239234199040000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 3 5 150000 (z_k14_n05_077 i)) (Z := z_k14_n05_077) (D := D_k14_n05_077) (t := plan_k14_n05_077)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_077 htracks
  exact hp.trans (price_k14_n05_077 hdet)

#print axioms rows_k14_n05_077

#print axioms normalized_k14_n05_077

#print axioms height_k14_n05_077

#print axioms evaluate_k14_n05_077

#print axioms chopped_k14_n05_077

#print axioms price_k14_n05_077

#print axioms sheet_k14_n05_077

def z_k14_n05_078 : intRows 5 := ![![29079,29079,29079,29079,33684],![26349,29079,29079,29079,36414],![26349,29079,29079,31200,34293],![27714,27714,29079,31200,34293],![28169,28169,28169,31200,34293]]

def a_k14_n05_078 : digs 5 := ![-1314000000000000,-1314000000000000,-1314000000000000,-1314000000000000,-1314000000000000]

def plan_k14_n05_078 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k14_n05_078 : ∀ i, ∑ j, z_k14_n05_078 i j = 150000 := by
  decide +kernel

theorem normalized_k14_n05_078 : normalized (scaleRows 150000 z_k14_n05_078) :=
  normalized_of_rows (by decide) rows_k14_n05_078

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_078 : a_k14_n05_078 = fun i => ExtD.bitHeight 14 18290559 3 5 150000 (z_k14_n05_078 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_078 : wideNumer (10^18) plan_k14_n05_078 150000 z_k14_n05_078 a_k14_n05_078 = some 1205797035062820627607489316872704000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_078 : Chopped (scaleRows 150000 z_k14_n05_078) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 14 18290559 3 5 150000 (z_k14_n05_078 i))) ((1205797035062820627607489316872704000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k14_n05_078]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_078

theorem price_k14_n05_078 (hdet : (fullMatrix (scaleRows 150000 z_k14_n05_078)).det = (-1078868761425000000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k14_n05_078) * (normVol 4 * ((1205797035062820627607489316872704000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (819598243:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_078 hdet (by decide +kernel)

theorem sheet_k14_n05_078 (hf : FiniteKK 14 4) {D_k14_n05_078 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_078)
    (hasc : D_k14_n05_078 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_078, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 3 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 150000 z_k14_n05_078)).det = (-1078868761425000000:ℤ) / (150000^5:ℤ)) :
    sheet 14 (shell (scaleRows 150000 z_k14_n05_078) ∩ D_k14_n05_078) ≤ (819598243:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_078 150000 z_k14_n05_078 (fun i => ExtD.bitHeight 14 18290559 3 5 150000 (z_k14_n05_078 i)) = some 1205797035062820627607489316872704000000000000000000000000 := by
    rw [←height_k14_n05_078]
    exact evaluate_k14_n05_078
  have htracks : tracks 14 D_k14_n05_078 (scaleRows 150000 z_k14_n05_078) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 14 18290559 3 5 150000 (z_k14_n05_078 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 150000) (Z := z_k14_n05_078) (D := D_k14_n05_078)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_078 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 1205797035062820627607489316872704000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 3 5 150000 (z_k14_n05_078 i)) (Z := z_k14_n05_078) (D := D_k14_n05_078) (t := plan_k14_n05_078)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_078 htracks
  exact hp.trans (price_k14_n05_078 hdet)

#print axioms rows_k14_n05_078

#print axioms normalized_k14_n05_078

#print axioms height_k14_n05_078

#print axioms evaluate_k14_n05_078

#print axioms chopped_k14_n05_078

#print axioms price_k14_n05_078

#print axioms sheet_k14_n05_078

def z_k14_n05_079 : intRows 5 := ![![29079,29079,29079,29079,33684],![29079,29079,29079,31200,31563],![26349,29079,29079,31200,34293],![27714,27714,29079,31200,34293],![28169,28169,28169,31200,34293]]

def a_k14_n05_079 : digs 5 := ![-1314000000000000,-1314000000000000,-1314000000000000,-1314000000000000,-1314000000000000]

def plan_k14_n05_079 : MidPlan 5 3 := (.node 1 2 (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k14_n05_079 : ∀ i, ∑ j, z_k14_n05_079 i j = 150000 := by
  decide +kernel

theorem normalized_k14_n05_079 : normalized (scaleRows 150000 z_k14_n05_079) :=
  normalized_of_rows (by decide) rows_k14_n05_079

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_079 : a_k14_n05_079 = fun i => ExtD.bitHeight 14 18290559 3 5 150000 (z_k14_n05_079 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_079 : wideNumer (10^18) plan_k14_n05_079 150000 z_k14_n05_079 a_k14_n05_079 = some 1100854717134017828174575683664896000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_079 : Chopped (scaleRows 150000 z_k14_n05_079) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 14 18290559 3 5 150000 (z_k14_n05_079 i))) ((1100854717134017828174575683664896000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k14_n05_079]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_079

theorem price_k14_n05_079 (hdet : (fullMatrix (scaleRows 150000 z_k14_n05_079)).det = (1078868761425000000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k14_n05_079) * (normVol 4 * ((1100854717134017828174575683664896000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (748267383:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_079 hdet (by decide +kernel)

theorem sheet_k14_n05_079 (hf : FiniteKK 14 4) {D_k14_n05_079 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_079)
    (hasc : D_k14_n05_079 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_079, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 3 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 150000 z_k14_n05_079)).det = (1078868761425000000:ℤ) / (150000^5:ℤ)) :
    sheet 14 (shell (scaleRows 150000 z_k14_n05_079) ∩ D_k14_n05_079) ≤ (748267383:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_079 150000 z_k14_n05_079 (fun i => ExtD.bitHeight 14 18290559 3 5 150000 (z_k14_n05_079 i)) = some 1100854717134017828174575683664896000000000000000000000000 := by
    rw [←height_k14_n05_079]
    exact evaluate_k14_n05_079
  have htracks : tracks 14 D_k14_n05_079 (scaleRows 150000 z_k14_n05_079) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 14 18290559 3 5 150000 (z_k14_n05_079 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 150000) (Z := z_k14_n05_079) (D := D_k14_n05_079)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_079 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 1100854717134017828174575683664896000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 3 5 150000 (z_k14_n05_079 i)) (Z := z_k14_n05_079) (D := D_k14_n05_079) (t := plan_k14_n05_079)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_079 htracks
  exact hp.trans (price_k14_n05_079 hdet)

#print axioms rows_k14_n05_079

#print axioms normalized_k14_n05_079

#print axioms height_k14_n05_079

#print axioms evaluate_k14_n05_079

#print axioms chopped_k14_n05_079

#print axioms price_k14_n05_079

#print axioms sheet_k14_n05_079

def z_k14_n05_080 : intRows 5 := ![![56338,56338,56338,56338,74648],![56613,56613,56613,56613,73548],![54138,57438,57438,57438,73548],![55788,55788,57438,57438,73548],![56338,56338,56338,57438,73548]]

def a_k14_n05_080 : digs 5 := ![-5005656000000000,-5031000000000000,-5031000000000000,-5031000000000000,-5031000000000000]

def plan_k14_n05_080 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k14_n05_080 : ∀ i, ∑ j, z_k14_n05_080 i j = 300000 := by
  decide +kernel

theorem normalized_k14_n05_080 : normalized (scaleRows 300000 z_k14_n05_080) :=
  normalized_of_rows (by decide) rows_k14_n05_080

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_080 : a_k14_n05_080 = fun i => ExtD.bitHeight 14 18290559 4 4 300000 (z_k14_n05_080 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_080 : wideNumer (10^18) plan_k14_n05_080 300000 z_k14_n05_080 a_k14_n05_080 = some 22218334084706476206487643511105648033792000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_080 : Chopped (scaleRows 300000 z_k14_n05_080) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 14 18290559 4 4 300000 (z_k14_n05_080 i))) ((22218334084706476206487643511105648033792000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k14_n05_080]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_080

theorem price_k14_n05_080 (hdet : (fullMatrix (scaleRows 300000 z_k14_n05_080)).det = (494133750000000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k14_n05_080) * (normVol 4 * ((22218334084706476206487643511105648033792000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (54038618:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_080 hdet (by decide +kernel)

theorem sheet_k14_n05_080 (hf : FiniteKK 14 4) {D_k14_n05_080 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_080)
    (hasc : D_k14_n05_080 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_080, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 4 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 4))
    (hdet : (fullMatrix (scaleRows 300000 z_k14_n05_080)).det = (494133750000000000:ℤ) / (300000^5:ℤ)) :
    sheet 14 (shell (scaleRows 300000 z_k14_n05_080) ∩ D_k14_n05_080) ≤ (54038618:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_080 300000 z_k14_n05_080 (fun i => ExtD.bitHeight 14 18290559 4 4 300000 (z_k14_n05_080 i)) = some 22218334084706476206487643511105648033792000000000000000000 := by
    rw [←height_k14_n05_080]
    exact evaluate_k14_n05_080
  have htracks : tracks 14 D_k14_n05_080 (scaleRows 300000 z_k14_n05_080) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 14 18290559 4 4 300000 (z_k14_n05_080 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 4) (r := 4)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k14_n05_080) (D := D_k14_n05_080)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_080 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 22218334084706476206487643511105648033792000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 4 4 300000 (z_k14_n05_080 i)) (Z := z_k14_n05_080) (D := D_k14_n05_080) (t := plan_k14_n05_080)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_080 htracks
  exact hp.trans (price_k14_n05_080 hdet)

#print axioms rows_k14_n05_080

#print axioms normalized_k14_n05_080

#print axioms height_k14_n05_080

#print axioms evaluate_k14_n05_080

#print axioms chopped_k14_n05_080

#print axioms price_k14_n05_080

#print axioms sheet_k14_n05_080

def z_k14_n05_081 : intRows 5 := ![![29079,29079,29079,29079,33684],![26349,29079,29079,29079,36414],![27714,27714,29079,29079,36414],![28169,28169,28169,29079,36414],![28169,28169,28169,28719,36774]]

def a_k14_n05_081 : digs 5 := ![-1314000000000000,-1314000000000000,-1314000000000000,-1314000000000000,-1314000000000000]

def plan_k14_n05_081 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k14_n05_081 : ∀ i, ∑ j, z_k14_n05_081 i j = 150000 := by
  decide +kernel

theorem normalized_k14_n05_081 : normalized (scaleRows 150000 z_k14_n05_081) :=
  normalized_of_rows (by decide) rows_k14_n05_081

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_081 : a_k14_n05_081 = fun i => ExtD.bitHeight 14 18290559 4 5 150000 (z_k14_n05_081 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_081 : wideNumer (10^18) plan_k14_n05_081 150000 z_k14_n05_081 a_k14_n05_081 = some 1378900385433135456970207350606336000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_081 : Chopped (scaleRows 150000 z_k14_n05_081) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 14 18290559 4 5 150000 (z_k14_n05_081 i))) ((1378900385433135456970207350606336000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k14_n05_081]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_081

theorem price_k14_n05_081 (hdet : (fullMatrix (scaleRows 150000 z_k14_n05_081)).det = (183117753000000000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k14_n05_081) * (normVol 4 * ((1378900385433135456970207350606336000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (159082180:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_081 hdet (by decide +kernel)

theorem sheet_k14_n05_081 (hf : FiniteKK 14 4) {D_k14_n05_081 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_081)
    (hasc : D_k14_n05_081 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_081, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 4 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 150000 z_k14_n05_081)).det = (183117753000000000:ℤ) / (150000^5:ℤ)) :
    sheet 14 (shell (scaleRows 150000 z_k14_n05_081) ∩ D_k14_n05_081) ≤ (159082180:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_081 150000 z_k14_n05_081 (fun i => ExtD.bitHeight 14 18290559 4 5 150000 (z_k14_n05_081 i)) = some 1378900385433135456970207350606336000000000000000000000000 := by
    rw [←height_k14_n05_081]
    exact evaluate_k14_n05_081
  have htracks : tracks 14 D_k14_n05_081 (scaleRows 150000 z_k14_n05_081) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 14 18290559 4 5 150000 (z_k14_n05_081 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 150000) (Z := z_k14_n05_081) (D := D_k14_n05_081)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_081 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 1378900385433135456970207350606336000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 4 5 150000 (z_k14_n05_081 i)) (Z := z_k14_n05_081) (D := D_k14_n05_081) (t := plan_k14_n05_081)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_081 htracks
  exact hp.trans (price_k14_n05_081 hdet)

#print axioms rows_k14_n05_081

#print axioms normalized_k14_n05_081

#print axioms height_k14_n05_081

#print axioms evaluate_k14_n05_081

#print axioms chopped_k14_n05_081

#print axioms price_k14_n05_081

#print axioms sheet_k14_n05_081

def z_k14_n05_082 : intRows 5 := ![![29079,29079,29079,29079,33684],![26349,29079,29079,29079,36414],![27714,27714,29079,29079,36414],![27894,27894,28719,28719,36774],![28169,28169,28169,28719,36774]]

def a_k14_n05_082 : digs 5 := ![-1314000000000000,-1314000000000000,-1314000000000000,-1314000000000000,-1314000000000000]

def plan_k14_n05_082 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 3 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k14_n05_082 : ∀ i, ∑ j, z_k14_n05_082 i j = 150000 := by
  decide +kernel

theorem normalized_k14_n05_082 : normalized (scaleRows 150000 z_k14_n05_082) :=
  normalized_of_rows (by decide) rows_k14_n05_082

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_082 : a_k14_n05_082 = fun i => ExtD.bitHeight 14 18290559 4 5 150000 (z_k14_n05_082 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_082 : wideNumer (10^18) plan_k14_n05_082 150000 z_k14_n05_082 a_k14_n05_082 = some 1389691434009858078831517436700672000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_082 : Chopped (scaleRows 150000 z_k14_n05_082) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 14 18290559 4 5 150000 (z_k14_n05_082 i))) ((1389691434009858078831517436700672000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k14_n05_082]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_082

theorem price_k14_n05_082 (hdet : (fullMatrix (scaleRows 150000 z_k14_n05_082)).det = (-110675565000000000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k14_n05_082) * (normVol 4 * ((1389691434009858078831517436700672000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (96901013:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_082 hdet (by decide +kernel)

theorem sheet_k14_n05_082 (hf : FiniteKK 14 4) {D_k14_n05_082 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_082)
    (hasc : D_k14_n05_082 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_082, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 4 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 150000 z_k14_n05_082)).det = (-110675565000000000:ℤ) / (150000^5:ℤ)) :
    sheet 14 (shell (scaleRows 150000 z_k14_n05_082) ∩ D_k14_n05_082) ≤ (96901013:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_082 150000 z_k14_n05_082 (fun i => ExtD.bitHeight 14 18290559 4 5 150000 (z_k14_n05_082 i)) = some 1389691434009858078831517436700672000000000000000000000000 := by
    rw [←height_k14_n05_082]
    exact evaluate_k14_n05_082
  have htracks : tracks 14 D_k14_n05_082 (scaleRows 150000 z_k14_n05_082) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 14 18290559 4 5 150000 (z_k14_n05_082 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 150000) (Z := z_k14_n05_082) (D := D_k14_n05_082)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_082 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 1389691434009858078831517436700672000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 4 5 150000 (z_k14_n05_082 i)) (Z := z_k14_n05_082) (D := D_k14_n05_082) (t := plan_k14_n05_082)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_082 htracks
  exact hp.trans (price_k14_n05_082 hdet)

#print axioms rows_k14_n05_082

#print axioms normalized_k14_n05_082

#print axioms height_k14_n05_082

#print axioms evaluate_k14_n05_082

#print axioms chopped_k14_n05_082

#print axioms price_k14_n05_082

#print axioms sheet_k14_n05_082

def z_k14_n05_083 : intRows 5 := ![![29079,29079,29079,29079,33684],![26349,29079,29079,29079,36414],![27069,28719,28719,28719,36774],![27894,27894,28719,28719,36774],![28169,28169,28169,28719,36774]]

def a_k14_n05_083 : digs 5 := ![-1314000000000000,-1314000000000000,-1314000000000000,-1314000000000000,-1314000000000000]

def plan_k14_n05_083 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 2 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k14_n05_083 : ∀ i, ∑ j, z_k14_n05_083 i j = 150000 := by
  decide +kernel

theorem normalized_k14_n05_083 : normalized (scaleRows 150000 z_k14_n05_083) :=
  normalized_of_rows (by decide) rows_k14_n05_083

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_083 : a_k14_n05_083 = fun i => ExtD.bitHeight 14 18290559 4 5 150000 (z_k14_n05_083 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_083 : wideNumer (10^18) plan_k14_n05_083 150000 z_k14_n05_083 a_k14_n05_083 = some 1401134658868124491803155709373440000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_083 : Chopped (scaleRows 150000 z_k14_n05_083) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 14 18290559 4 5 150000 (z_k14_n05_083 i))) ((1401134658868124491803155709373440000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k14_n05_083]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_083

theorem price_k14_n05_083 (hdet : (fullMatrix (scaleRows 150000 z_k14_n05_083)).det = (66891825000000000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k14_n05_083) * (normVol 4 * ((1401134658868124491803155709373440000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (59048805:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_083 hdet (by decide +kernel)

theorem sheet_k14_n05_083 (hf : FiniteKK 14 4) {D_k14_n05_083 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_083)
    (hasc : D_k14_n05_083 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_083, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 4 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 150000 z_k14_n05_083)).det = (66891825000000000:ℤ) / (150000^5:ℤ)) :
    sheet 14 (shell (scaleRows 150000 z_k14_n05_083) ∩ D_k14_n05_083) ≤ (59048805:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_083 150000 z_k14_n05_083 (fun i => ExtD.bitHeight 14 18290559 4 5 150000 (z_k14_n05_083 i)) = some 1401134658868124491803155709373440000000000000000000000000 := by
    rw [←height_k14_n05_083]
    exact evaluate_k14_n05_083
  have htracks : tracks 14 D_k14_n05_083 (scaleRows 150000 z_k14_n05_083) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 14 18290559 4 5 150000 (z_k14_n05_083 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 150000) (Z := z_k14_n05_083) (D := D_k14_n05_083)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_083 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 1401134658868124491803155709373440000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 4 5 150000 (z_k14_n05_083 i)) (Z := z_k14_n05_083) (D := D_k14_n05_083) (t := plan_k14_n05_083)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_083 htracks
  exact hp.trans (price_k14_n05_083 hdet)

#print axioms rows_k14_n05_083

#print axioms normalized_k14_n05_083

#print axioms height_k14_n05_083

#print axioms evaluate_k14_n05_083

#print axioms chopped_k14_n05_083

#print axioms price_k14_n05_083

#print axioms sheet_k14_n05_083

def z_k14_n05_084 : intRows 5 := ![![58158,58158,58158,58158,67368],![56613,56613,56613,56613,73548],![54138,57438,57438,57438,73548],![55788,55788,57438,57438,73548],![56338,56338,56338,57438,73548]]

def a_k14_n05_084 : digs 5 := ![-2628000000000000,-2628000000000000,-2628000000000000,-2628000000000000,-2628000000000000]

def plan_k14_n05_084 : MidPlan 5 3 := (.node 0 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 3 (.node 1 2 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k14_n05_084 : ∀ i, ∑ j, z_k14_n05_084 i j = 300000 := by
  decide +kernel

theorem normalized_k14_n05_084 : normalized (scaleRows 300000 z_k14_n05_084) :=
  normalized_of_rows (by decide) rows_k14_n05_084

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n05_084 : a_k14_n05_084 = fun i => ExtD.bitHeight 14 18290559 4 5 300000 (z_k14_n05_084 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n05_084 : wideNumer (10^18) plan_k14_n05_084 300000 z_k14_n05_084 a_k14_n05_084 = some 5642456958473038706676109297526784000000000000000000000000 := by
  decide +kernel

theorem chopped_k14_n05_084 : Chopped (scaleRows 300000 z_k14_n05_084) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 14 18290559 4 5 300000 (z_k14_n05_084 i))) ((5642456958473038706676109297526784000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k14_n05_084]
  exact run_wide (by decide) (by decide) evaluate_k14_n05_084

theorem price_k14_n05_084 (hdet : (fullMatrix (scaleRows 300000 z_k14_n05_084)).det = (-2776133250000000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k14_n05_084) * (normVol 4 * ((5642456958473038706676109297526784000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (77100427:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n05_084 hdet (by decide +kernel)

theorem sheet_k14_n05_084 (hf : FiniteKK 14 4) {D_k14_n05_084 : Set (cube 4)} (hmeas : MeasurableSet D_k14_n05_084)
    (hasc : D_k14_n05_084 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k14_n05_084, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 4 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k14_n05_084)).det = (-2776133250000000000:ℤ) / (300000^5:ℤ)) :
    sheet 14 (shell (scaleRows 300000 z_k14_n05_084) ∩ D_k14_n05_084) ≤ (77100427:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n05_084 300000 z_k14_n05_084 (fun i => ExtD.bitHeight 14 18290559 4 5 300000 (z_k14_n05_084 i)) = some 5642456958473038706676109297526784000000000000000000000000 := by
    rw [←height_k14_n05_084]
    exact evaluate_k14_n05_084
  have htracks : tracks 14 D_k14_n05_084 (scaleRows 300000 z_k14_n05_084) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 14 18290559 4 5 300000 (z_k14_n05_084 i))) := by
    exact ExtD.family5_tracks (k := 14) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k14_n05_084) (D := D_k14_n05_084)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k14_n05_084 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 5642456958473038706676109297526784000000000000000000000000) (A := fun i => ExtD.bitHeight 14 18290559 4 5 300000 (z_k14_n05_084 i)) (Z := z_k14_n05_084) (D := D_k14_n05_084) (t := plan_k14_n05_084)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n05_084 htracks
  exact hp.trans (price_k14_n05_084 hdet)

#print axioms rows_k14_n05_084

#print axioms normalized_k14_n05_084

#print axioms height_k14_n05_084

#print axioms evaluate_k14_n05_084

#print axioms chopped_k14_n05_084

#print axioms price_k14_n05_084

#print axioms sheet_k14_n05_084

set_option maxRecDepth 16384 in
theorem units_k14_n05 : (306508632+968949854562+5938738+71947229+202834027+1020678851+5400121740+2211586370+577096065+2903817304+93862455+472267958+2498638509+6487561203+8555385293+8249726053+8197596724+7707360019+10373894342+10327369801+9723613462+9624095527+9587590933+9573561111+18752356+1210297809+99393021+1139353288+955259627+14224307285+227252469+14665218633+1204469938+13811514015+11566373771+3395803652+640691623+3223773632+415709578+1270185517+239621467+1205699405+112670035+28373898+82702054+82361937+35778976+104353957+104177372+97198456+97019823+54454007+54403545+96945592+54512592+366142+4189921+3512001+12215376+6866224+5756306+84377239+144072717+80960755+4437733+50855984+42555083+148175077+83250833+69755735+12511859+2828091+551793868+552360641+61738567+552318007+891685249+854737370+819598243+748267383+54038618+159082180+96901013+59048805+77100427) = rate 14 3 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k14_n05
    (hdet_k14_n05_000 : (fullMatrix (scaleRows 200000 z_k14_n05_000)).det = (44780078698041600000:ℤ) / (200000^5:ℤ))
    (hdet_k14_n05_001 : (fullMatrix (scaleRows 200000 z_k14_n05_001)).det = (-22390039349020800000:ℤ) / (200000^5:ℤ))
    (hdet_k14_n05_002 : (fullMatrix (scaleRows 300000 z_k14_n05_002)).det = (-6945227744400000:ℤ) / (300000^5:ℤ))
    (hdet_k14_n05_003 : (fullMatrix (scaleRows 300000 z_k14_n05_003)).det = (81161587029600000:ℤ) / (300000^5:ℤ))
    (hdet_k14_n05_004 : (fullMatrix (scaleRows 300000 z_k14_n05_004)).det = (-230167342627200000:ℤ) / (300000^5:ℤ))
    (hdet_k14_n05_005 : (fullMatrix (scaleRows 300000 z_k14_n05_005)).det = (1158426074361600000:ℤ) / (300000^5:ℤ))
    (hdet_k14_n05_006 : (fullMatrix (scaleRows 150000 z_k14_n05_006)).det = (-191586448800000000:ℤ) / (150000^5:ℤ))
    (hdet_k14_n05_007 : (fullMatrix (scaleRows 600000 z_k14_n05_007)).det = (83889379133568000000:ℤ) / (600000^5:ℤ))
    (hdet_k14_n05_008 : (fullMatrix (scaleRows 200000 z_k14_n05_008)).det = (-90067864339200000:ℤ) / (200000^5:ℤ))
    (hdet_k14_n05_009 : (fullMatrix (scaleRows 200000 z_k14_n05_009)).det = (453309150297600000:ℤ) / (200000^5:ℤ))
    (hdet_k14_n05_010 : (fullMatrix (scaleRows 300000 z_k14_n05_010)).det = (111191952960000000:ℤ) / (300000^5:ℤ))
    (hdet_k14_n05_011 : (fullMatrix (scaleRows 300000 z_k14_n05_011)).det = (-559626122880000000:ℤ) / (300000^5:ℤ))
    (hdet_k14_n05_012 : (fullMatrix (scaleRows 150000 z_k14_n05_012)).det = (92553840000000000:ℤ) / (150000^5:ℤ))
    (hdet_k14_n05_013 : (fullMatrix (scaleRows 100000 z_k14_n05_013)).det = (-225977217504200000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_014 : (fullMatrix (scaleRows 100000 z_k14_n05_014)).det = (309924137294800000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_015 : (fullMatrix (scaleRows 100000 z_k14_n05_015)).det = (-309924137294800000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_016 : (fullMatrix (scaleRows 100000 z_k14_n05_016)).det = (309924137294800000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_017 : (fullMatrix (scaleRows 100000 z_k14_n05_017)).det = (-309924137294800000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_018 : (fullMatrix (scaleRows 100000 z_k14_n05_018)).det = (425055994311200000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_019 : (fullMatrix (scaleRows 100000 z_k14_n05_019)).det = (-425055994311200000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_020 : (fullMatrix (scaleRows 100000 z_k14_n05_020)).det = (425055994311200000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_021 : (fullMatrix (scaleRows 100000 z_k14_n05_021)).det = (-375170664232000000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_022 : (fullMatrix (scaleRows 100000 z_k14_n05_022)).det = (375170664232000000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_023 : (fullMatrix (scaleRows 100000 z_k14_n05_023)).det = (375170664232000000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_024 : (fullMatrix (scaleRows 100000 z_k14_n05_024)).det = (916251349200000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_025 : (fullMatrix (scaleRows 100000 z_k14_n05_025)).det = (-49885330079200000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_026 : (fullMatrix (scaleRows 100000 z_k14_n05_026)).det = (-4852636465600000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_027 : (fullMatrix (scaleRows 100000 z_k14_n05_027)).det = (49885330079200000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_028 : (fullMatrix (scaleRows 100000 z_k14_n05_028)).det = (-44030698712000000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_029 : (fullMatrix (scaleRows 50000 z_k14_n05_029)).det = (-16079392556500000:ℤ) / (50000^5:ℤ))
    (hdet_k14_n05_030 : (fullMatrix (scaleRows 100000 z_k14_n05_030)).det = (-10707267832800000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_031 : (fullMatrix (scaleRows 50000 z_k14_n05_031)).det = (18217421676650000:ℤ) / (50000^5:ℤ))
    (hdet_k14_n05_032 : (fullMatrix (scaleRows 50000 z_k14_n05_032)).det = (1772114659700000:ℤ) / (50000^5:ℤ))
    (hdet_k14_n05_033 : (fullMatrix (scaleRows 50000 z_k14_n05_033)).det = (-18217421676650000:ℤ) / (50000^5:ℤ))
    (hdet_k14_n05_034 : (fullMatrix (scaleRows 50000 z_k14_n05_034)).det = (16079392556500000:ℤ) / (50000^5:ℤ))
    (hdet_k14_n05_035 : (fullMatrix (scaleRows 50000 z_k14_n05_035)).det = (-5025566120400000:ℤ) / (50000^5:ℤ))
    (hdet_k14_n05_036 : (fullMatrix (scaleRows 100000 z_k14_n05_036)).det = (30364898889600000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_037 : (fullMatrix (scaleRows 100000 z_k14_n05_037)).det = (-152825723308800000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_038 : (fullMatrix (scaleRows 600000 z_k14_n05_038)).det = (-160127609681664000000:ℤ) / (600000^5:ℤ))
    (hdet_k14_n05_039 : (fullMatrix (scaleRows 200000 z_k14_n05_039)).det = (2009061099494400000:ℤ) / (200000^5:ℤ))
    (hdet_k14_n05_040 : (fullMatrix (scaleRows 200000 z_k14_n05_040)).det = (-379341200620800000:ℤ) / (200000^5:ℤ))
    (hdet_k14_n05_041 : (fullMatrix (scaleRows 200000 z_k14_n05_041)).det = (1909214108582400000:ℤ) / (200000^5:ℤ))
    (hdet_k14_n05_042 : (fullMatrix (scaleRows 200000 z_k14_n05_042)).det = (-14957017771568000000:ℤ) / (200000^5:ℤ))
    (hdet_k14_n05_043 : (fullMatrix (scaleRows 200000 z_k14_n05_043)).det = (4110111331366400000:ℤ) / (200000^5:ℤ))
    (hdet_k14_n05_044 : (fullMatrix (scaleRows 200000 z_k14_n05_044)).det = (-11341382291500800000:ℤ) / (200000^5:ℤ))
    (hdet_k14_n05_045 : (fullMatrix (scaleRows 200000 z_k14_n05_045)).det = (11341382291500800000:ℤ) / (200000^5:ℤ))
    (hdet_k14_n05_046 : (fullMatrix (scaleRows 100000 z_k14_n05_046)).det = (-176154747288800000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_047 : (fullMatrix (scaleRows 100000 z_k14_n05_047)).det = (486078884583600000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_048 : (fullMatrix (scaleRows 100000 z_k14_n05_048)).det = (-486078884583600000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_049 : (fullMatrix (scaleRows 100000 z_k14_n05_049)).det = (-429031799196000000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_050 : (fullMatrix (scaleRows 100000 z_k14_n05_050)).det = (429031799196000000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_051 : (fullMatrix (scaleRows 100000 z_k14_n05_051)).det = (-241446467080000000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_052 : (fullMatrix (scaleRows 100000 z_k14_n05_052)).det = (-241446467080000000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_053 : (fullMatrix (scaleRows 100000 z_k14_n05_053)).det = (429031799196000000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_054 : (fullMatrix (scaleRows 100000 z_k14_n05_054)).det = (-241446467080000000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_055 : (fullMatrix (scaleRows 100000 z_k14_n05_055)).det = (2011064334400000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_056 : (fullMatrix (scaleRows 100000 z_k14_n05_056)).det = (-20673835520800000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_057 : (fullMatrix (scaleRows 100000 z_k14_n05_057)).det = (18247517288000000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_058 : (fullMatrix (scaleRows 100000 z_k14_n05_058)).det = (-57047085387600000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_059 : (fullMatrix (scaleRows 100000 z_k14_n05_059)).det = (32104420348000000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_060 : (fullMatrix (scaleRows 100000 z_k14_n05_060)).det = (-28336588280000000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_061 : (fullMatrix (scaleRows 100000 z_k14_n05_061)).det = (331139965520000000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_062 : (fullMatrix (scaleRows 100000 z_k14_n05_062)).det = (-588410246424000000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_063 : (fullMatrix (scaleRows 50000 z_k14_n05_063)).det = (10348123922500000:ℤ) / (50000^5:ℤ))
    (hdet_k14_n05_064 : (fullMatrix (scaleRows 50000 z_k14_n05_064)).det = (-734412440300000:ℤ) / (50000^5:ℤ))
    (hdet_k14_n05_065 : (fullMatrix (scaleRows 50000 z_k14_n05_065)).det = (7549794273350000:ℤ) / (50000^5:ℤ))
    (hdet_k14_n05_066 : (fullMatrix (scaleRows 50000 z_k14_n05_066)).det = (-6663736943500000:ℤ) / (50000^5:ℤ))
    (hdet_k14_n05_067 : (fullMatrix (scaleRows 100000 z_k14_n05_067)).det = (666649411058400000:ℤ) / (100000^5:ℤ))
    (hdet_k14_n05_068 : (fullMatrix (scaleRows 50000 z_k14_n05_068)).det = (-11724083257250000:ℤ) / (50000^5:ℤ))
    (hdet_k14_n05_069 : (fullMatrix (scaleRows 50000 z_k14_n05_069)).det = (10348123922500000:ℤ) / (50000^5:ℤ))
    (hdet_k14_n05_070 : (fullMatrix (scaleRows 50000 z_k14_n05_070)).det = (2082731079600000:ℤ) / (50000^5:ℤ))
    (hdet_k14_n05_071 : (fullMatrix (scaleRows 150000 z_k14_n05_071)).det = (-119394822976200000:ℤ) / (150000^5:ℤ))
    (hdet_k14_n05_072 : (fullMatrix (scaleRows 300000 z_k14_n05_072)).det = (-25172587112400000000:ℤ) / (300000^5:ℤ))
    (hdet_k14_n05_073 : (fullMatrix (scaleRows 300000 z_k14_n05_073)).det = (25172587112400000000:ℤ) / (300000^5:ℤ))
    (hdet_k14_n05_074 : (fullMatrix (scaleRows 300000 z_k14_n05_074)).det = (-2954299748400000000:ℤ) / (300000^5:ℤ))
    (hdet_k14_n05_075 : (fullMatrix (scaleRows 300000 z_k14_n05_075)).det = (-25172587112400000000:ℤ) / (300000^5:ℤ))
    (hdet_k14_n05_076 : (fullMatrix (scaleRows 150000 z_k14_n05_076)).det = (-1078868761425000000:ℤ) / (150000^5:ℤ))
    (hdet_k14_n05_077 : (fullMatrix (scaleRows 150000 z_k14_n05_077)).det = (1078868761425000000:ℤ) / (150000^5:ℤ))
    (hdet_k14_n05_078 : (fullMatrix (scaleRows 150000 z_k14_n05_078)).det = (-1078868761425000000:ℤ) / (150000^5:ℤ))
    (hdet_k14_n05_079 : (fullMatrix (scaleRows 150000 z_k14_n05_079)).det = (1078868761425000000:ℤ) / (150000^5:ℤ))
    (hdet_k14_n05_080 : (fullMatrix (scaleRows 300000 z_k14_n05_080)).det = (494133750000000000:ℤ) / (300000^5:ℤ))
    (hdet_k14_n05_081 : (fullMatrix (scaleRows 150000 z_k14_n05_081)).det = (183117753000000000:ℤ) / (150000^5:ℤ))
    (hdet_k14_n05_082 : (fullMatrix (scaleRows 150000 z_k14_n05_082)).det = (-110675565000000000:ℤ) / (150000^5:ℤ))
    (hdet_k14_n05_083 : (fullMatrix (scaleRows 150000 z_k14_n05_083)).det = (66891825000000000:ℤ) / (150000^5:ℤ))
    (hdet_k14_n05_084 : (fullMatrix (scaleRows 300000 z_k14_n05_084)).det = (-2776133250000000000:ℤ) / (300000^5:ℤ)) :
    (jac (scaleRows 200000 z_k14_n05_000) * (normVol 4 * ((81389958052270241801030531708598640548249600000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k14_n05_001) * (normVol 4 * ((514587713821182421968212685966337777343869747200000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 300000 z_k14_n05_002) * (normVol 4 * ((173723841234141274186246210589319168000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k14_n05_003) * (normVol 4 * ((180100667332437437147038042513618944000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k14_n05_004) * (normVol 4 * ((179039513941567715071193759548139520000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k14_n05_005) * (normVol 4 * ((179008054604697558722485636697186304000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 150000 z_k14_n05_006) * (normVol 4 * ((44738413034164723848509114422542336000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 600000 z_k14_n05_007) * (normVol 4 * ((685580845428913865334987627921162240000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 200000 z_k14_n05_008) * (normVol 4 * ((76188814437340039935576889086124032000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k14_n05_009) * (normVol 4 * ((76170669178838513003400983411220480000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 300000 z_k14_n05_010) * (normVol 4 * ((171502450368458286952021513741240320000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k14_n05_011) * (normVol 4 * ((171451892466013095339610121597749248000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 150000 z_k14_n05_012) * (normVol 4 * ((42849997259588888072622530257271808000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 100000 z_k14_n05_013) * (normVol 4 * ((2666980309921515320422132478601216000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_014) * (normVol 4 * ((2564408277281065278654114473263104000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_015) * (normVol 4 * ((2472789366033826523164270811062272000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_016) * (normVol 4 * ((2457164016860916651442494526642176000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_017) * (normVol 4 * ((2310219487682529928868185231288320000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_018) * (normVol 4 * ((2267246151560809928256956448307200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_019) * (normVol 4 * ((2257078071677430766954911093098496000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_020) * (normVol 4 * ((2125125288076773892786602150555648000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_021) * (normVol 4 * ((2383054919018432240591093166802944000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_022) * (normVol 4 * ((2374015892685492808484500125321216000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_023) * (normVol 4 * ((2370541920973643848909153394073600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_024) * (normVol 4 * ((1901271723319358632404329397866496000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_025) * (normVol 4 * ((2253836433094572041236338788726784000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_026) * (normVol 4 * ((1902747363155435860769525987284992000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_027) * (normVol 4 * ((2121722382330149744454046989705216000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_028) * (normVol 4 * ((2015435220904068874886359672307712000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 50000 z_k14_n05_029) * (normVol 4 * ((642028809153708625226553679915008000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 100000 z_k14_n05_030) * (normVol 4 * ((1971664155852946929051741016031232000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 50000 z_k14_n05_031) * (normVol 4 * ((584244536019233808141077676585984000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k14_n05_032) * (normVol 4 * ((493284166126827290859957337253376000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k14_n05_033) * (normVol 4 * ((550233978709896624843105290454528000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k14_n05_034) * (normVol 4 * ((522060233186678381585991124134912000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k14_n05_035) * (normVol 4 * ((490400165634291735900718787822592000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 100000 z_k14_n05_036) * (normVol 4 * ((1960108915059311253792768793294848000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_037) * (normVol 4 * ((1959616451972002319205998626953216000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 600000 z_k14_n05_038) * (normVol 4 * ((67512713019850377348356685993025536000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 200000 z_k14_n05_039) * (normVol 4 * ((7517734423360672382026098938265600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k14_n05_040) * (normVol 4 * ((7511188757008334607910261352300544000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k14_n05_041) * (normVol 4 * ((7509264108063735288080472058109952000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k14_n05_042) * (normVol 4 * ((89572848517828269440156943360000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k14_n05_043) * (normVol 4 * ((82087753829641020472633664716800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k14_n05_044) * (normVol 4 * ((86708819177613838773576633139200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k14_n05_045) * (normVol 4 * ((86352224068826427771049000550400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 100000 z_k14_n05_046) * (normVol 4 * ((18868464179189339929887904358400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_047) * (normVol 4 * ((19943673876913335999630879283200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_048) * (normVol 4 * ((19909925672417365988547089971200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_049) * (normVol 4 * ((21046160484200332003404991334400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_050) * (normVol 4 * ((21007481667060987454642272000000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_051) * (normVol 4 * ((20951348440073395679450538393600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_052) * (normVol 4 * ((20931933291299050184316678758400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_053) * (normVol 4 * ((20991408505334478413435568384000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_054) * (normVol 4 * ((20973889414604656453054405478400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_055) * (normVol 4 * ((16913208430371456790975880755200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_056) * (normVol 4 * ((18827285469867867186556466227200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_057) * (normVol 4 * ((17879432165927801569122923980800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_058) * (normVol 4 * ((19891904066283676267376902195200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_059) * (normVol 4 * ((19868089128048396577006614835200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_060) * (normVol 4 * ((18871189755437977385614924953600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_061) * (normVol 4 * ((23671005614047689911586526464000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k14_n05_062) * (normVol 4 * ((22745972835522632853394730035200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 50000 z_k14_n05_063) * (normVol 4 * ((5678138147082393753743066380800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k14_n05_064) * (normVol 4 * ((4385449774459450956266589657600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k14_n05_065) * (normVol 4 * ((4888774078000382220502490150400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k14_n05_066) * (normVol 4 * ((4634753310198337694298674688000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 100000 z_k14_n05_067) * (normVol 4 * ((20648126751456703418763430809600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 50000 z_k14_n05_068) * (normVol 4 * ((5153505206382662711431662489600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k14_n05_069) * (normVol 4 * ((4892280222333987314945793792000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k14_n05_070) * (normVol 4 * ((4359951354927157069732954444800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 150000 z_k14_n05_071) * (normVol 4 * ((37596693014562360980328739891200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 300000 z_k14_n05_072) * (normVol 4 * ((4453493251288622765243912505188352000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k14_n05_073) * (normVol 4 * ((4458067635874283860651899071238144000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k14_n05_074) * (normVol 4 * ((4245743635164188008410712973266944000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k14_n05_075) * (normVol 4 * ((4457723539070623376247495854542848000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 150000 z_k14_n05_076) * (normVol 4 * ((1311851798682235030170806836280832000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 150000 z_k14_n05_077) * (normVol 4 * ((1257493894475318062055239234199040000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 150000 z_k14_n05_078) * (normVol 4 * ((1205797035062820627607489316872704000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 150000 z_k14_n05_079) * (normVol 4 * ((1100854717134017828174575683664896000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 300000 z_k14_n05_080) * (normVol 4 * ((22218334084706476206487643511105648033792000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 150000 z_k14_n05_081) * (normVol 4 * ((1378900385433135456970207350606336000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 150000 z_k14_n05_082) * (normVol 4 * ((1389691434009858078831517436700672000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 150000 z_k14_n05_083) * (normVol 4 * ((1401134658868124491803155709373440000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 300000 z_k14_n05_084) * (normVol 4 * ((5642456958473038706676109297526784000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))) ≤ (rate 14 3:ℝ) / 10^14 := by
  calc
    _ ≤ ((306508632:ℝ) / 10^14+(968949854562:ℝ) / 10^14+(5938738:ℝ) / 10^14+(71947229:ℝ) / 10^14+(202834027:ℝ) / 10^14+(1020678851:ℝ) / 10^14+(5400121740:ℝ) / 10^14+(2211586370:ℝ) / 10^14+(577096065:ℝ) / 10^14+(2903817304:ℝ) / 10^14+(93862455:ℝ) / 10^14+(472267958:ℝ) / 10^14+(2498638509:ℝ) / 10^14+(6487561203:ℝ) / 10^14+(8555385293:ℝ) / 10^14+(8249726053:ℝ) / 10^14+(8197596724:ℝ) / 10^14+(7707360019:ℝ) / 10^14+(10373894342:ℝ) / 10^14+(10327369801:ℝ) / 10^14+(9723613462:ℝ) / 10^14+(9624095527:ℝ) / 10^14+(9587590933:ℝ) / 10^14+(9573561111:ℝ) / 10^14+(18752356:ℝ) / 10^14+(1210297809:ℝ) / 10^14+(99393021:ℝ) / 10^14+(1139353288:ℝ) / 10^14+(955259627:ℝ) / 10^14+(14224307285:ℝ) / 10^14+(227252469:ℝ) / 10^14+(14665218633:ℝ) / 10^14+(1204469938:ℝ) / 10^14+(13811514015:ℝ) / 10^14+(11566373771:ℝ) / 10^14+(3395803652:ℝ) / 10^14+(640691623:ℝ) / 10^14+(3223773632:ℝ) / 10^14+(415709578:ℝ) / 10^14+(1270185517:ℝ) / 10^14+(239621467:ℝ) / 10^14+(1205699405:ℝ) / 10^14+(112670035:ℝ) / 10^14+(28373898:ℝ) / 10^14+(82702054:ℝ) / 10^14+(82361937:ℝ) / 10^14+(35778976:ℝ) / 10^14+(104353957:ℝ) / 10^14+(104177372:ℝ) / 10^14+(97198456:ℝ) / 10^14+(97019823:ℝ) / 10^14+(54454007:ℝ) / 10^14+(54403545:ℝ) / 10^14+(96945592:ℝ) / 10^14+(54512592:ℝ) / 10^14+(366142:ℝ) / 10^14+(4189921:ℝ) / 10^14+(3512001:ℝ) / 10^14+(12215376:ℝ) / 10^14+(6866224:ℝ) / 10^14+(5756306:ℝ) / 10^14+(84377239:ℝ) / 10^14+(144072717:ℝ) / 10^14+(80960755:ℝ) / 10^14+(4437733:ℝ) / 10^14+(50855984:ℝ) / 10^14+(42555083:ℝ) / 10^14+(148175077:ℝ) / 10^14+(83250833:ℝ) / 10^14+(69755735:ℝ) / 10^14+(12511859:ℝ) / 10^14+(2828091:ℝ) / 10^14+(551793868:ℝ) / 10^14+(552360641:ℝ) / 10^14+(61738567:ℝ) / 10^14+(552318007:ℝ) / 10^14+(891685249:ℝ) / 10^14+(854737370:ℝ) / 10^14+(819598243:ℝ) / 10^14+(748267383:ℝ) / 10^14+(54038618:ℝ) / 10^14+(159082180:ℝ) / 10^14+(96901013:ℝ) / 10^14+(59048805:ℝ) / 10^14+(77100427:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k14_n05_000 hdet_k14_n05_000) (price_k14_n05_001 hdet_k14_n05_001)) (price_k14_n05_002 hdet_k14_n05_002)) (price_k14_n05_003 hdet_k14_n05_003)) (price_k14_n05_004 hdet_k14_n05_004)) (price_k14_n05_005 hdet_k14_n05_005)) (price_k14_n05_006 hdet_k14_n05_006)) (price_k14_n05_007 hdet_k14_n05_007)) (price_k14_n05_008 hdet_k14_n05_008)) (price_k14_n05_009 hdet_k14_n05_009)) (price_k14_n05_010 hdet_k14_n05_010)) (price_k14_n05_011 hdet_k14_n05_011)) (price_k14_n05_012 hdet_k14_n05_012)) (price_k14_n05_013 hdet_k14_n05_013)) (price_k14_n05_014 hdet_k14_n05_014)) (price_k14_n05_015 hdet_k14_n05_015)) (price_k14_n05_016 hdet_k14_n05_016)) (price_k14_n05_017 hdet_k14_n05_017)) (price_k14_n05_018 hdet_k14_n05_018)) (price_k14_n05_019 hdet_k14_n05_019)) (price_k14_n05_020 hdet_k14_n05_020)) (price_k14_n05_021 hdet_k14_n05_021)) (price_k14_n05_022 hdet_k14_n05_022)) (price_k14_n05_023 hdet_k14_n05_023)) (price_k14_n05_024 hdet_k14_n05_024)) (price_k14_n05_025 hdet_k14_n05_025)) (price_k14_n05_026 hdet_k14_n05_026)) (price_k14_n05_027 hdet_k14_n05_027)) (price_k14_n05_028 hdet_k14_n05_028)) (price_k14_n05_029 hdet_k14_n05_029)) (price_k14_n05_030 hdet_k14_n05_030)) (price_k14_n05_031 hdet_k14_n05_031)) (price_k14_n05_032 hdet_k14_n05_032)) (price_k14_n05_033 hdet_k14_n05_033)) (price_k14_n05_034 hdet_k14_n05_034)) (price_k14_n05_035 hdet_k14_n05_035)) (price_k14_n05_036 hdet_k14_n05_036)) (price_k14_n05_037 hdet_k14_n05_037)) (price_k14_n05_038 hdet_k14_n05_038)) (price_k14_n05_039 hdet_k14_n05_039)) (price_k14_n05_040 hdet_k14_n05_040)) (price_k14_n05_041 hdet_k14_n05_041)) (price_k14_n05_042 hdet_k14_n05_042)) (price_k14_n05_043 hdet_k14_n05_043)) (price_k14_n05_044 hdet_k14_n05_044)) (price_k14_n05_045 hdet_k14_n05_045)) (price_k14_n05_046 hdet_k14_n05_046)) (price_k14_n05_047 hdet_k14_n05_047)) (price_k14_n05_048 hdet_k14_n05_048)) (price_k14_n05_049 hdet_k14_n05_049)) (price_k14_n05_050 hdet_k14_n05_050)) (price_k14_n05_051 hdet_k14_n05_051)) (price_k14_n05_052 hdet_k14_n05_052)) (price_k14_n05_053 hdet_k14_n05_053)) (price_k14_n05_054 hdet_k14_n05_054)) (price_k14_n05_055 hdet_k14_n05_055)) (price_k14_n05_056 hdet_k14_n05_056)) (price_k14_n05_057 hdet_k14_n05_057)) (price_k14_n05_058 hdet_k14_n05_058)) (price_k14_n05_059 hdet_k14_n05_059)) (price_k14_n05_060 hdet_k14_n05_060)) (price_k14_n05_061 hdet_k14_n05_061)) (price_k14_n05_062 hdet_k14_n05_062)) (price_k14_n05_063 hdet_k14_n05_063)) (price_k14_n05_064 hdet_k14_n05_064)) (price_k14_n05_065 hdet_k14_n05_065)) (price_k14_n05_066 hdet_k14_n05_066)) (price_k14_n05_067 hdet_k14_n05_067)) (price_k14_n05_068 hdet_k14_n05_068)) (price_k14_n05_069 hdet_k14_n05_069)) (price_k14_n05_070 hdet_k14_n05_070)) (price_k14_n05_071 hdet_k14_n05_071)) (price_k14_n05_072 hdet_k14_n05_072)) (price_k14_n05_073 hdet_k14_n05_073)) (price_k14_n05_074 hdet_k14_n05_074)) (price_k14_n05_075 hdet_k14_n05_075)) (price_k14_n05_076 hdet_k14_n05_076)) (price_k14_n05_077 hdet_k14_n05_077)) (price_k14_n05_078 hdet_k14_n05_078)) (price_k14_n05_079 hdet_k14_n05_079)) (price_k14_n05_080 hdet_k14_n05_080)) (price_k14_n05_081 hdet_k14_n05_081)) (price_k14_n05_082 hdet_k14_n05_082)) (price_k14_n05_083 hdet_k14_n05_083)) (price_k14_n05_084 hdet_k14_n05_084)
    _ = _ := by rw [←units_k14_n05]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k14_n05

#print axioms price_group_k14_n05

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k14_n05
    (hf : FiniteKK 14 4)
    {D_k14_n05_000 : Set (cube 4)}
    (hmeas_k14_n05_000 : MeasurableSet D_k14_n05_000)
    (hasc_k14_n05_000 : D_k14_n05_000 ⊆ ascending 4)
    (hgeom_k14_n05_000 : ∀ x ∈ D_k14_n05_000, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 14) (finish x) 4 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 4))
    (hdet_k14_n05_000 : (fullMatrix (scaleRows 200000 z_k14_n05_000)).det = (44780078698041600000:ℤ) / (200000^5:ℤ))
    {D_k14_n05_001 : Set (cube 4)}
    (hmeas_k14_n05_001 : MeasurableSet D_k14_n05_001)
    (hasc_k14_n05_001 : D_k14_n05_001 ⊆ ascending 4)
    (hgeom_k14_n05_001 : ∀ x ∈ D_k14_n05_001, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 14) (finish x) 3 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 3))
    (hdet_k14_n05_001 : (fullMatrix (scaleRows 200000 z_k14_n05_001)).det = (-22390039349020800000:ℤ) / (200000^5:ℤ))
    {D_k14_n05_002 : Set (cube 4)}
    (hmeas_k14_n05_002 : MeasurableSet D_k14_n05_002)
    (hasc_k14_n05_002 : D_k14_n05_002 ⊆ ascending 4)
    (hgeom_k14_n05_002 : ∀ x ∈ D_k14_n05_002, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 0 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_002 : (fullMatrix (scaleRows 300000 z_k14_n05_002)).det = (-6945227744400000:ℤ) / (300000^5:ℤ))
    {D_k14_n05_003 : Set (cube 4)}
    (hmeas_k14_n05_003 : MeasurableSet D_k14_n05_003)
    (hasc_k14_n05_003 : D_k14_n05_003 ⊆ ascending 4)
    (hgeom_k14_n05_003 : ∀ x ∈ D_k14_n05_003, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 0 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_003 : (fullMatrix (scaleRows 300000 z_k14_n05_003)).det = (81161587029600000:ℤ) / (300000^5:ℤ))
    {D_k14_n05_004 : Set (cube 4)}
    (hmeas_k14_n05_004 : MeasurableSet D_k14_n05_004)
    (hasc_k14_n05_004 : D_k14_n05_004 ⊆ ascending 4)
    (hgeom_k14_n05_004 : ∀ x ∈ D_k14_n05_004, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 0 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_004 : (fullMatrix (scaleRows 300000 z_k14_n05_004)).det = (-230167342627200000:ℤ) / (300000^5:ℤ))
    {D_k14_n05_005 : Set (cube 4)}
    (hmeas_k14_n05_005 : MeasurableSet D_k14_n05_005)
    (hasc_k14_n05_005 : D_k14_n05_005 ⊆ ascending 4)
    (hgeom_k14_n05_005 : ∀ x ∈ D_k14_n05_005, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 0 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_005 : (fullMatrix (scaleRows 300000 z_k14_n05_005)).det = (1158426074361600000:ℤ) / (300000^5:ℤ))
    {D_k14_n05_006 : Set (cube 4)}
    (hmeas_k14_n05_006 : MeasurableSet D_k14_n05_006)
    (hasc_k14_n05_006 : D_k14_n05_006 ⊆ ascending 4)
    (hgeom_k14_n05_006 : ∀ x ∈ D_k14_n05_006, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 0 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_006 : (fullMatrix (scaleRows 150000 z_k14_n05_006)).det = (-191586448800000000:ℤ) / (150000^5:ℤ))
    {D_k14_n05_007 : Set (cube 4)}
    (hmeas_k14_n05_007 : MeasurableSet D_k14_n05_007)
    (hasc_k14_n05_007 : D_k14_n05_007 ⊆ ascending 4)
    (hgeom_k14_n05_007 : ∀ x ∈ D_k14_n05_007, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 0 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_007 : (fullMatrix (scaleRows 600000 z_k14_n05_007)).det = (83889379133568000000:ℤ) / (600000^5:ℤ))
    {D_k14_n05_008 : Set (cube 4)}
    (hmeas_k14_n05_008 : MeasurableSet D_k14_n05_008)
    (hasc_k14_n05_008 : D_k14_n05_008 ⊆ ascending 4)
    (hgeom_k14_n05_008 : ∀ x ∈ D_k14_n05_008, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 0 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_008 : (fullMatrix (scaleRows 200000 z_k14_n05_008)).det = (-90067864339200000:ℤ) / (200000^5:ℤ))
    {D_k14_n05_009 : Set (cube 4)}
    (hmeas_k14_n05_009 : MeasurableSet D_k14_n05_009)
    (hasc_k14_n05_009 : D_k14_n05_009 ⊆ ascending 4)
    (hgeom_k14_n05_009 : ∀ x ∈ D_k14_n05_009, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 0 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_009 : (fullMatrix (scaleRows 200000 z_k14_n05_009)).det = (453309150297600000:ℤ) / (200000^5:ℤ))
    {D_k14_n05_010 : Set (cube 4)}
    (hmeas_k14_n05_010 : MeasurableSet D_k14_n05_010)
    (hasc_k14_n05_010 : D_k14_n05_010 ⊆ ascending 4)
    (hgeom_k14_n05_010 : ∀ x ∈ D_k14_n05_010, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 0 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_010 : (fullMatrix (scaleRows 300000 z_k14_n05_010)).det = (111191952960000000:ℤ) / (300000^5:ℤ))
    {D_k14_n05_011 : Set (cube 4)}
    (hmeas_k14_n05_011 : MeasurableSet D_k14_n05_011)
    (hasc_k14_n05_011 : D_k14_n05_011 ⊆ ascending 4)
    (hgeom_k14_n05_011 : ∀ x ∈ D_k14_n05_011, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 0 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_011 : (fullMatrix (scaleRows 300000 z_k14_n05_011)).det = (-559626122880000000:ℤ) / (300000^5:ℤ))
    {D_k14_n05_012 : Set (cube 4)}
    (hmeas_k14_n05_012 : MeasurableSet D_k14_n05_012)
    (hasc_k14_n05_012 : D_k14_n05_012 ⊆ ascending 4)
    (hgeom_k14_n05_012 : ∀ x ∈ D_k14_n05_012, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 0 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_012 : (fullMatrix (scaleRows 150000 z_k14_n05_012)).det = (92553840000000000:ℤ) / (150000^5:ℤ))
    {D_k14_n05_013 : Set (cube 4)}
    (hmeas_k14_n05_013 : MeasurableSet D_k14_n05_013)
    (hasc_k14_n05_013 : D_k14_n05_013 ⊆ ascending 4)
    (hgeom_k14_n05_013 : ∀ x ∈ D_k14_n05_013, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_013 : (fullMatrix (scaleRows 100000 z_k14_n05_013)).det = (-225977217504200000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_014 : Set (cube 4)}
    (hmeas_k14_n05_014 : MeasurableSet D_k14_n05_014)
    (hasc_k14_n05_014 : D_k14_n05_014 ⊆ ascending 4)
    (hgeom_k14_n05_014 : ∀ x ∈ D_k14_n05_014, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_014 : (fullMatrix (scaleRows 100000 z_k14_n05_014)).det = (309924137294800000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_015 : Set (cube 4)}
    (hmeas_k14_n05_015 : MeasurableSet D_k14_n05_015)
    (hasc_k14_n05_015 : D_k14_n05_015 ⊆ ascending 4)
    (hgeom_k14_n05_015 : ∀ x ∈ D_k14_n05_015, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_015 : (fullMatrix (scaleRows 100000 z_k14_n05_015)).det = (-309924137294800000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_016 : Set (cube 4)}
    (hmeas_k14_n05_016 : MeasurableSet D_k14_n05_016)
    (hasc_k14_n05_016 : D_k14_n05_016 ⊆ ascending 4)
    (hgeom_k14_n05_016 : ∀ x ∈ D_k14_n05_016, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_016 : (fullMatrix (scaleRows 100000 z_k14_n05_016)).det = (309924137294800000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_017 : Set (cube 4)}
    (hmeas_k14_n05_017 : MeasurableSet D_k14_n05_017)
    (hasc_k14_n05_017 : D_k14_n05_017 ⊆ ascending 4)
    (hgeom_k14_n05_017 : ∀ x ∈ D_k14_n05_017, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_017 : (fullMatrix (scaleRows 100000 z_k14_n05_017)).det = (-309924137294800000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_018 : Set (cube 4)}
    (hmeas_k14_n05_018 : MeasurableSet D_k14_n05_018)
    (hasc_k14_n05_018 : D_k14_n05_018 ⊆ ascending 4)
    (hgeom_k14_n05_018 : ∀ x ∈ D_k14_n05_018, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_018 : (fullMatrix (scaleRows 100000 z_k14_n05_018)).det = (425055994311200000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_019 : Set (cube 4)}
    (hmeas_k14_n05_019 : MeasurableSet D_k14_n05_019)
    (hasc_k14_n05_019 : D_k14_n05_019 ⊆ ascending 4)
    (hgeom_k14_n05_019 : ∀ x ∈ D_k14_n05_019, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_019 : (fullMatrix (scaleRows 100000 z_k14_n05_019)).det = (-425055994311200000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_020 : Set (cube 4)}
    (hmeas_k14_n05_020 : MeasurableSet D_k14_n05_020)
    (hasc_k14_n05_020 : D_k14_n05_020 ⊆ ascending 4)
    (hgeom_k14_n05_020 : ∀ x ∈ D_k14_n05_020, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_020 : (fullMatrix (scaleRows 100000 z_k14_n05_020)).det = (425055994311200000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_021 : Set (cube 4)}
    (hmeas_k14_n05_021 : MeasurableSet D_k14_n05_021)
    (hasc_k14_n05_021 : D_k14_n05_021 ⊆ ascending 4)
    (hgeom_k14_n05_021 : ∀ x ∈ D_k14_n05_021, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_021 : (fullMatrix (scaleRows 100000 z_k14_n05_021)).det = (-375170664232000000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_022 : Set (cube 4)}
    (hmeas_k14_n05_022 : MeasurableSet D_k14_n05_022)
    (hasc_k14_n05_022 : D_k14_n05_022 ⊆ ascending 4)
    (hgeom_k14_n05_022 : ∀ x ∈ D_k14_n05_022, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_022 : (fullMatrix (scaleRows 100000 z_k14_n05_022)).det = (375170664232000000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_023 : Set (cube 4)}
    (hmeas_k14_n05_023 : MeasurableSet D_k14_n05_023)
    (hasc_k14_n05_023 : D_k14_n05_023 ⊆ ascending 4)
    (hgeom_k14_n05_023 : ∀ x ∈ D_k14_n05_023, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_023 : (fullMatrix (scaleRows 100000 z_k14_n05_023)).det = (375170664232000000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_024 : Set (cube 4)}
    (hmeas_k14_n05_024 : MeasurableSet D_k14_n05_024)
    (hasc_k14_n05_024 : D_k14_n05_024 ⊆ ascending 4)
    (hgeom_k14_n05_024 : ∀ x ∈ D_k14_n05_024, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_024 : (fullMatrix (scaleRows 100000 z_k14_n05_024)).det = (916251349200000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_025 : Set (cube 4)}
    (hmeas_k14_n05_025 : MeasurableSet D_k14_n05_025)
    (hasc_k14_n05_025 : D_k14_n05_025 ⊆ ascending 4)
    (hgeom_k14_n05_025 : ∀ x ∈ D_k14_n05_025, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_025 : (fullMatrix (scaleRows 100000 z_k14_n05_025)).det = (-49885330079200000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_026 : Set (cube 4)}
    (hmeas_k14_n05_026 : MeasurableSet D_k14_n05_026)
    (hasc_k14_n05_026 : D_k14_n05_026 ⊆ ascending 4)
    (hgeom_k14_n05_026 : ∀ x ∈ D_k14_n05_026, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_026 : (fullMatrix (scaleRows 100000 z_k14_n05_026)).det = (-4852636465600000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_027 : Set (cube 4)}
    (hmeas_k14_n05_027 : MeasurableSet D_k14_n05_027)
    (hasc_k14_n05_027 : D_k14_n05_027 ⊆ ascending 4)
    (hgeom_k14_n05_027 : ∀ x ∈ D_k14_n05_027, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_027 : (fullMatrix (scaleRows 100000 z_k14_n05_027)).det = (49885330079200000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_028 : Set (cube 4)}
    (hmeas_k14_n05_028 : MeasurableSet D_k14_n05_028)
    (hasc_k14_n05_028 : D_k14_n05_028 ⊆ ascending 4)
    (hgeom_k14_n05_028 : ∀ x ∈ D_k14_n05_028, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_028 : (fullMatrix (scaleRows 100000 z_k14_n05_028)).det = (-44030698712000000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_029 : Set (cube 4)}
    (hmeas_k14_n05_029 : MeasurableSet D_k14_n05_029)
    (hasc_k14_n05_029 : D_k14_n05_029 ⊆ ascending 4)
    (hgeom_k14_n05_029 : ∀ x ∈ D_k14_n05_029, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_029 : (fullMatrix (scaleRows 50000 z_k14_n05_029)).det = (-16079392556500000:ℤ) / (50000^5:ℤ))
    {D_k14_n05_030 : Set (cube 4)}
    (hmeas_k14_n05_030 : MeasurableSet D_k14_n05_030)
    (hasc_k14_n05_030 : D_k14_n05_030 ⊆ ascending 4)
    (hgeom_k14_n05_030 : ∀ x ∈ D_k14_n05_030, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_030 : (fullMatrix (scaleRows 100000 z_k14_n05_030)).det = (-10707267832800000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_031 : Set (cube 4)}
    (hmeas_k14_n05_031 : MeasurableSet D_k14_n05_031)
    (hasc_k14_n05_031 : D_k14_n05_031 ⊆ ascending 4)
    (hgeom_k14_n05_031 : ∀ x ∈ D_k14_n05_031, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_031 : (fullMatrix (scaleRows 50000 z_k14_n05_031)).det = (18217421676650000:ℤ) / (50000^5:ℤ))
    {D_k14_n05_032 : Set (cube 4)}
    (hmeas_k14_n05_032 : MeasurableSet D_k14_n05_032)
    (hasc_k14_n05_032 : D_k14_n05_032 ⊆ ascending 4)
    (hgeom_k14_n05_032 : ∀ x ∈ D_k14_n05_032, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_032 : (fullMatrix (scaleRows 50000 z_k14_n05_032)).det = (1772114659700000:ℤ) / (50000^5:ℤ))
    {D_k14_n05_033 : Set (cube 4)}
    (hmeas_k14_n05_033 : MeasurableSet D_k14_n05_033)
    (hasc_k14_n05_033 : D_k14_n05_033 ⊆ ascending 4)
    (hgeom_k14_n05_033 : ∀ x ∈ D_k14_n05_033, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_033 : (fullMatrix (scaleRows 50000 z_k14_n05_033)).det = (-18217421676650000:ℤ) / (50000^5:ℤ))
    {D_k14_n05_034 : Set (cube 4)}
    (hmeas_k14_n05_034 : MeasurableSet D_k14_n05_034)
    (hasc_k14_n05_034 : D_k14_n05_034 ⊆ ascending 4)
    (hgeom_k14_n05_034 : ∀ x ∈ D_k14_n05_034, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_034 : (fullMatrix (scaleRows 50000 z_k14_n05_034)).det = (16079392556500000:ℤ) / (50000^5:ℤ))
    {D_k14_n05_035 : Set (cube 4)}
    (hmeas_k14_n05_035 : MeasurableSet D_k14_n05_035)
    (hasc_k14_n05_035 : D_k14_n05_035 ⊆ ascending 4)
    (hgeom_k14_n05_035 : ∀ x ∈ D_k14_n05_035, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_035 : (fullMatrix (scaleRows 50000 z_k14_n05_035)).det = (-5025566120400000:ℤ) / (50000^5:ℤ))
    {D_k14_n05_036 : Set (cube 4)}
    (hmeas_k14_n05_036 : MeasurableSet D_k14_n05_036)
    (hasc_k14_n05_036 : D_k14_n05_036 ⊆ ascending 4)
    (hgeom_k14_n05_036 : ∀ x ∈ D_k14_n05_036, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_036 : (fullMatrix (scaleRows 100000 z_k14_n05_036)).det = (30364898889600000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_037 : Set (cube 4)}
    (hmeas_k14_n05_037 : MeasurableSet D_k14_n05_037)
    (hasc_k14_n05_037 : D_k14_n05_037 ⊆ ascending 4)
    (hgeom_k14_n05_037 : ∀ x ∈ D_k14_n05_037, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_037 : (fullMatrix (scaleRows 100000 z_k14_n05_037)).det = (-152825723308800000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_038 : Set (cube 4)}
    (hmeas_k14_n05_038 : MeasurableSet D_k14_n05_038)
    (hasc_k14_n05_038 : D_k14_n05_038 ⊆ ascending 4)
    (hgeom_k14_n05_038 : ∀ x ∈ D_k14_n05_038, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_038 : (fullMatrix (scaleRows 600000 z_k14_n05_038)).det = (-160127609681664000000:ℤ) / (600000^5:ℤ))
    {D_k14_n05_039 : Set (cube 4)}
    (hmeas_k14_n05_039 : MeasurableSet D_k14_n05_039)
    (hasc_k14_n05_039 : D_k14_n05_039 ⊆ ascending 4)
    (hgeom_k14_n05_039 : ∀ x ∈ D_k14_n05_039, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_039 : (fullMatrix (scaleRows 200000 z_k14_n05_039)).det = (2009061099494400000:ℤ) / (200000^5:ℤ))
    {D_k14_n05_040 : Set (cube 4)}
    (hmeas_k14_n05_040 : MeasurableSet D_k14_n05_040)
    (hasc_k14_n05_040 : D_k14_n05_040 ⊆ ascending 4)
    (hgeom_k14_n05_040 : ∀ x ∈ D_k14_n05_040, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_040 : (fullMatrix (scaleRows 200000 z_k14_n05_040)).det = (-379341200620800000:ℤ) / (200000^5:ℤ))
    {D_k14_n05_041 : Set (cube 4)}
    (hmeas_k14_n05_041 : MeasurableSet D_k14_n05_041)
    (hasc_k14_n05_041 : D_k14_n05_041 ⊆ ascending 4)
    (hgeom_k14_n05_041 : ∀ x ∈ D_k14_n05_041, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 1 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_041 : (fullMatrix (scaleRows 200000 z_k14_n05_041)).det = (1909214108582400000:ℤ) / (200000^5:ℤ))
    {D_k14_n05_042 : Set (cube 4)}
    (hmeas_k14_n05_042 : MeasurableSet D_k14_n05_042)
    (hasc_k14_n05_042 : D_k14_n05_042 ⊆ ascending 4)
    (hgeom_k14_n05_042 : ∀ x ∈ D_k14_n05_042, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_042 : (fullMatrix (scaleRows 200000 z_k14_n05_042)).det = (-14957017771568000000:ℤ) / (200000^5:ℤ))
    {D_k14_n05_043 : Set (cube 4)}
    (hmeas_k14_n05_043 : MeasurableSet D_k14_n05_043)
    (hasc_k14_n05_043 : D_k14_n05_043 ⊆ ascending 4)
    (hgeom_k14_n05_043 : ∀ x ∈ D_k14_n05_043, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_043 : (fullMatrix (scaleRows 200000 z_k14_n05_043)).det = (4110111331366400000:ℤ) / (200000^5:ℤ))
    {D_k14_n05_044 : Set (cube 4)}
    (hmeas_k14_n05_044 : MeasurableSet D_k14_n05_044)
    (hasc_k14_n05_044 : D_k14_n05_044 ⊆ ascending 4)
    (hgeom_k14_n05_044 : ∀ x ∈ D_k14_n05_044, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_044 : (fullMatrix (scaleRows 200000 z_k14_n05_044)).det = (-11341382291500800000:ℤ) / (200000^5:ℤ))
    {D_k14_n05_045 : Set (cube 4)}
    (hmeas_k14_n05_045 : MeasurableSet D_k14_n05_045)
    (hasc_k14_n05_045 : D_k14_n05_045 ⊆ ascending 4)
    (hgeom_k14_n05_045 : ∀ x ∈ D_k14_n05_045, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_045 : (fullMatrix (scaleRows 200000 z_k14_n05_045)).det = (11341382291500800000:ℤ) / (200000^5:ℤ))
    {D_k14_n05_046 : Set (cube 4)}
    (hmeas_k14_n05_046 : MeasurableSet D_k14_n05_046)
    (hasc_k14_n05_046 : D_k14_n05_046 ⊆ ascending 4)
    (hgeom_k14_n05_046 : ∀ x ∈ D_k14_n05_046, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_046 : (fullMatrix (scaleRows 100000 z_k14_n05_046)).det = (-176154747288800000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_047 : Set (cube 4)}
    (hmeas_k14_n05_047 : MeasurableSet D_k14_n05_047)
    (hasc_k14_n05_047 : D_k14_n05_047 ⊆ ascending 4)
    (hgeom_k14_n05_047 : ∀ x ∈ D_k14_n05_047, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_047 : (fullMatrix (scaleRows 100000 z_k14_n05_047)).det = (486078884583600000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_048 : Set (cube 4)}
    (hmeas_k14_n05_048 : MeasurableSet D_k14_n05_048)
    (hasc_k14_n05_048 : D_k14_n05_048 ⊆ ascending 4)
    (hgeom_k14_n05_048 : ∀ x ∈ D_k14_n05_048, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_048 : (fullMatrix (scaleRows 100000 z_k14_n05_048)).det = (-486078884583600000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_049 : Set (cube 4)}
    (hmeas_k14_n05_049 : MeasurableSet D_k14_n05_049)
    (hasc_k14_n05_049 : D_k14_n05_049 ⊆ ascending 4)
    (hgeom_k14_n05_049 : ∀ x ∈ D_k14_n05_049, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_049 : (fullMatrix (scaleRows 100000 z_k14_n05_049)).det = (-429031799196000000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_050 : Set (cube 4)}
    (hmeas_k14_n05_050 : MeasurableSet D_k14_n05_050)
    (hasc_k14_n05_050 : D_k14_n05_050 ⊆ ascending 4)
    (hgeom_k14_n05_050 : ∀ x ∈ D_k14_n05_050, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_050 : (fullMatrix (scaleRows 100000 z_k14_n05_050)).det = (429031799196000000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_051 : Set (cube 4)}
    (hmeas_k14_n05_051 : MeasurableSet D_k14_n05_051)
    (hasc_k14_n05_051 : D_k14_n05_051 ⊆ ascending 4)
    (hgeom_k14_n05_051 : ∀ x ∈ D_k14_n05_051, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_051 : (fullMatrix (scaleRows 100000 z_k14_n05_051)).det = (-241446467080000000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_052 : Set (cube 4)}
    (hmeas_k14_n05_052 : MeasurableSet D_k14_n05_052)
    (hasc_k14_n05_052 : D_k14_n05_052 ⊆ ascending 4)
    (hgeom_k14_n05_052 : ∀ x ∈ D_k14_n05_052, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_052 : (fullMatrix (scaleRows 100000 z_k14_n05_052)).det = (-241446467080000000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_053 : Set (cube 4)}
    (hmeas_k14_n05_053 : MeasurableSet D_k14_n05_053)
    (hasc_k14_n05_053 : D_k14_n05_053 ⊆ ascending 4)
    (hgeom_k14_n05_053 : ∀ x ∈ D_k14_n05_053, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_053 : (fullMatrix (scaleRows 100000 z_k14_n05_053)).det = (429031799196000000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_054 : Set (cube 4)}
    (hmeas_k14_n05_054 : MeasurableSet D_k14_n05_054)
    (hasc_k14_n05_054 : D_k14_n05_054 ⊆ ascending 4)
    (hgeom_k14_n05_054 : ∀ x ∈ D_k14_n05_054, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_054 : (fullMatrix (scaleRows 100000 z_k14_n05_054)).det = (-241446467080000000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_055 : Set (cube 4)}
    (hmeas_k14_n05_055 : MeasurableSet D_k14_n05_055)
    (hasc_k14_n05_055 : D_k14_n05_055 ⊆ ascending 4)
    (hgeom_k14_n05_055 : ∀ x ∈ D_k14_n05_055, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_055 : (fullMatrix (scaleRows 100000 z_k14_n05_055)).det = (2011064334400000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_056 : Set (cube 4)}
    (hmeas_k14_n05_056 : MeasurableSet D_k14_n05_056)
    (hasc_k14_n05_056 : D_k14_n05_056 ⊆ ascending 4)
    (hgeom_k14_n05_056 : ∀ x ∈ D_k14_n05_056, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_056 : (fullMatrix (scaleRows 100000 z_k14_n05_056)).det = (-20673835520800000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_057 : Set (cube 4)}
    (hmeas_k14_n05_057 : MeasurableSet D_k14_n05_057)
    (hasc_k14_n05_057 : D_k14_n05_057 ⊆ ascending 4)
    (hgeom_k14_n05_057 : ∀ x ∈ D_k14_n05_057, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_057 : (fullMatrix (scaleRows 100000 z_k14_n05_057)).det = (18247517288000000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_058 : Set (cube 4)}
    (hmeas_k14_n05_058 : MeasurableSet D_k14_n05_058)
    (hasc_k14_n05_058 : D_k14_n05_058 ⊆ ascending 4)
    (hgeom_k14_n05_058 : ∀ x ∈ D_k14_n05_058, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_058 : (fullMatrix (scaleRows 100000 z_k14_n05_058)).det = (-57047085387600000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_059 : Set (cube 4)}
    (hmeas_k14_n05_059 : MeasurableSet D_k14_n05_059)
    (hasc_k14_n05_059 : D_k14_n05_059 ⊆ ascending 4)
    (hgeom_k14_n05_059 : ∀ x ∈ D_k14_n05_059, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_059 : (fullMatrix (scaleRows 100000 z_k14_n05_059)).det = (32104420348000000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_060 : Set (cube 4)}
    (hmeas_k14_n05_060 : MeasurableSet D_k14_n05_060)
    (hasc_k14_n05_060 : D_k14_n05_060 ⊆ ascending 4)
    (hgeom_k14_n05_060 : ∀ x ∈ D_k14_n05_060, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_060 : (fullMatrix (scaleRows 100000 z_k14_n05_060)).det = (-28336588280000000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_061 : Set (cube 4)}
    (hmeas_k14_n05_061 : MeasurableSet D_k14_n05_061)
    (hasc_k14_n05_061 : D_k14_n05_061 ⊆ ascending 4)
    (hgeom_k14_n05_061 : ∀ x ∈ D_k14_n05_061, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_061 : (fullMatrix (scaleRows 100000 z_k14_n05_061)).det = (331139965520000000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_062 : Set (cube 4)}
    (hmeas_k14_n05_062 : MeasurableSet D_k14_n05_062)
    (hasc_k14_n05_062 : D_k14_n05_062 ⊆ ascending 4)
    (hgeom_k14_n05_062 : ∀ x ∈ D_k14_n05_062, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_062 : (fullMatrix (scaleRows 100000 z_k14_n05_062)).det = (-588410246424000000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_063 : Set (cube 4)}
    (hmeas_k14_n05_063 : MeasurableSet D_k14_n05_063)
    (hasc_k14_n05_063 : D_k14_n05_063 ⊆ ascending 4)
    (hgeom_k14_n05_063 : ∀ x ∈ D_k14_n05_063, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_063 : (fullMatrix (scaleRows 50000 z_k14_n05_063)).det = (10348123922500000:ℤ) / (50000^5:ℤ))
    {D_k14_n05_064 : Set (cube 4)}
    (hmeas_k14_n05_064 : MeasurableSet D_k14_n05_064)
    (hasc_k14_n05_064 : D_k14_n05_064 ⊆ ascending 4)
    (hgeom_k14_n05_064 : ∀ x ∈ D_k14_n05_064, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_064 : (fullMatrix (scaleRows 50000 z_k14_n05_064)).det = (-734412440300000:ℤ) / (50000^5:ℤ))
    {D_k14_n05_065 : Set (cube 4)}
    (hmeas_k14_n05_065 : MeasurableSet D_k14_n05_065)
    (hasc_k14_n05_065 : D_k14_n05_065 ⊆ ascending 4)
    (hgeom_k14_n05_065 : ∀ x ∈ D_k14_n05_065, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_065 : (fullMatrix (scaleRows 50000 z_k14_n05_065)).det = (7549794273350000:ℤ) / (50000^5:ℤ))
    {D_k14_n05_066 : Set (cube 4)}
    (hmeas_k14_n05_066 : MeasurableSet D_k14_n05_066)
    (hasc_k14_n05_066 : D_k14_n05_066 ⊆ ascending 4)
    (hgeom_k14_n05_066 : ∀ x ∈ D_k14_n05_066, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_066 : (fullMatrix (scaleRows 50000 z_k14_n05_066)).det = (-6663736943500000:ℤ) / (50000^5:ℤ))
    {D_k14_n05_067 : Set (cube 4)}
    (hmeas_k14_n05_067 : MeasurableSet D_k14_n05_067)
    (hasc_k14_n05_067 : D_k14_n05_067 ⊆ ascending 4)
    (hgeom_k14_n05_067 : ∀ x ∈ D_k14_n05_067, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_067 : (fullMatrix (scaleRows 100000 z_k14_n05_067)).det = (666649411058400000:ℤ) / (100000^5:ℤ))
    {D_k14_n05_068 : Set (cube 4)}
    (hmeas_k14_n05_068 : MeasurableSet D_k14_n05_068)
    (hasc_k14_n05_068 : D_k14_n05_068 ⊆ ascending 4)
    (hgeom_k14_n05_068 : ∀ x ∈ D_k14_n05_068, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_068 : (fullMatrix (scaleRows 50000 z_k14_n05_068)).det = (-11724083257250000:ℤ) / (50000^5:ℤ))
    {D_k14_n05_069 : Set (cube 4)}
    (hmeas_k14_n05_069 : MeasurableSet D_k14_n05_069)
    (hasc_k14_n05_069 : D_k14_n05_069 ⊆ ascending 4)
    (hgeom_k14_n05_069 : ∀ x ∈ D_k14_n05_069, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_069 : (fullMatrix (scaleRows 50000 z_k14_n05_069)).det = (10348123922500000:ℤ) / (50000^5:ℤ))
    {D_k14_n05_070 : Set (cube 4)}
    (hmeas_k14_n05_070 : MeasurableSet D_k14_n05_070)
    (hasc_k14_n05_070 : D_k14_n05_070 ⊆ ascending 4)
    (hgeom_k14_n05_070 : ∀ x ∈ D_k14_n05_070, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_070 : (fullMatrix (scaleRows 50000 z_k14_n05_070)).det = (2082731079600000:ℤ) / (50000^5:ℤ))
    {D_k14_n05_071 : Set (cube 4)}
    (hmeas_k14_n05_071 : MeasurableSet D_k14_n05_071)
    (hasc_k14_n05_071 : D_k14_n05_071 ⊆ ascending 4)
    (hgeom_k14_n05_071 : ∀ x ∈ D_k14_n05_071, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 2 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_071 : (fullMatrix (scaleRows 150000 z_k14_n05_071)).det = (-119394822976200000:ℤ) / (150000^5:ℤ))
    {D_k14_n05_072 : Set (cube 4)}
    (hmeas_k14_n05_072 : MeasurableSet D_k14_n05_072)
    (hasc_k14_n05_072 : D_k14_n05_072 ⊆ ascending 4)
    (hgeom_k14_n05_072 : ∀ x ∈ D_k14_n05_072, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 3 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_072 : (fullMatrix (scaleRows 300000 z_k14_n05_072)).det = (-25172587112400000000:ℤ) / (300000^5:ℤ))
    {D_k14_n05_073 : Set (cube 4)}
    (hmeas_k14_n05_073 : MeasurableSet D_k14_n05_073)
    (hasc_k14_n05_073 : D_k14_n05_073 ⊆ ascending 4)
    (hgeom_k14_n05_073 : ∀ x ∈ D_k14_n05_073, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 3 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_073 : (fullMatrix (scaleRows 300000 z_k14_n05_073)).det = (25172587112400000000:ℤ) / (300000^5:ℤ))
    {D_k14_n05_074 : Set (cube 4)}
    (hmeas_k14_n05_074 : MeasurableSet D_k14_n05_074)
    (hasc_k14_n05_074 : D_k14_n05_074 ⊆ ascending 4)
    (hgeom_k14_n05_074 : ∀ x ∈ D_k14_n05_074, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 3 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_074 : (fullMatrix (scaleRows 300000 z_k14_n05_074)).det = (-2954299748400000000:ℤ) / (300000^5:ℤ))
    {D_k14_n05_075 : Set (cube 4)}
    (hmeas_k14_n05_075 : MeasurableSet D_k14_n05_075)
    (hasc_k14_n05_075 : D_k14_n05_075 ⊆ ascending 4)
    (hgeom_k14_n05_075 : ∀ x ∈ D_k14_n05_075, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 3 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_075 : (fullMatrix (scaleRows 300000 z_k14_n05_075)).det = (-25172587112400000000:ℤ) / (300000^5:ℤ))
    {D_k14_n05_076 : Set (cube 4)}
    (hmeas_k14_n05_076 : MeasurableSet D_k14_n05_076)
    (hasc_k14_n05_076 : D_k14_n05_076 ⊆ ascending 4)
    (hgeom_k14_n05_076 : ∀ x ∈ D_k14_n05_076, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 3 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_076 : (fullMatrix (scaleRows 150000 z_k14_n05_076)).det = (-1078868761425000000:ℤ) / (150000^5:ℤ))
    {D_k14_n05_077 : Set (cube 4)}
    (hmeas_k14_n05_077 : MeasurableSet D_k14_n05_077)
    (hasc_k14_n05_077 : D_k14_n05_077 ⊆ ascending 4)
    (hgeom_k14_n05_077 : ∀ x ∈ D_k14_n05_077, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 3 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_077 : (fullMatrix (scaleRows 150000 z_k14_n05_077)).det = (1078868761425000000:ℤ) / (150000^5:ℤ))
    {D_k14_n05_078 : Set (cube 4)}
    (hmeas_k14_n05_078 : MeasurableSet D_k14_n05_078)
    (hasc_k14_n05_078 : D_k14_n05_078 ⊆ ascending 4)
    (hgeom_k14_n05_078 : ∀ x ∈ D_k14_n05_078, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 3 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_078 : (fullMatrix (scaleRows 150000 z_k14_n05_078)).det = (-1078868761425000000:ℤ) / (150000^5:ℤ))
    {D_k14_n05_079 : Set (cube 4)}
    (hmeas_k14_n05_079 : MeasurableSet D_k14_n05_079)
    (hasc_k14_n05_079 : D_k14_n05_079 ⊆ ascending 4)
    (hgeom_k14_n05_079 : ∀ x ∈ D_k14_n05_079, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 3 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_079 : (fullMatrix (scaleRows 150000 z_k14_n05_079)).det = (1078868761425000000:ℤ) / (150000^5:ℤ))
    {D_k14_n05_080 : Set (cube 4)}
    (hmeas_k14_n05_080 : MeasurableSet D_k14_n05_080)
    (hasc_k14_n05_080 : D_k14_n05_080 ⊆ ascending 4)
    (hgeom_k14_n05_080 : ∀ x ∈ D_k14_n05_080, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 4 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 4))
    (hdet_k14_n05_080 : (fullMatrix (scaleRows 300000 z_k14_n05_080)).det = (494133750000000000:ℤ) / (300000^5:ℤ))
    {D_k14_n05_081 : Set (cube 4)}
    (hmeas_k14_n05_081 : MeasurableSet D_k14_n05_081)
    (hasc_k14_n05_081 : D_k14_n05_081 ⊆ ascending 4)
    (hgeom_k14_n05_081 : ∀ x ∈ D_k14_n05_081, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 4 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_081 : (fullMatrix (scaleRows 150000 z_k14_n05_081)).det = (183117753000000000:ℤ) / (150000^5:ℤ))
    {D_k14_n05_082 : Set (cube 4)}
    (hmeas_k14_n05_082 : MeasurableSet D_k14_n05_082)
    (hasc_k14_n05_082 : D_k14_n05_082 ⊆ ascending 4)
    (hgeom_k14_n05_082 : ∀ x ∈ D_k14_n05_082, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 4 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_082 : (fullMatrix (scaleRows 150000 z_k14_n05_082)).det = (-110675565000000000:ℤ) / (150000^5:ℤ))
    {D_k14_n05_083 : Set (cube 4)}
    (hmeas_k14_n05_083 : MeasurableSet D_k14_n05_083)
    (hasc_k14_n05_083 : D_k14_n05_083 ⊆ ascending 4)
    (hgeom_k14_n05_083 : ∀ x ∈ D_k14_n05_083, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 4 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_083 : (fullMatrix (scaleRows 150000 z_k14_n05_083)).det = (66891825000000000:ℤ) / (150000^5:ℤ))
    {D_k14_n05_084 : Set (cube 4)}
    (hmeas_k14_n05_084 : MeasurableSet D_k14_n05_084)
    (hasc_k14_n05_084 : D_k14_n05_084 ⊆ ascending 4)
    (hgeom_k14_n05_084 : ∀ x ∈ D_k14_n05_084, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 14) (finish x) 4 ∧ readsCut 14 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k14_n05_084 : (fullMatrix (scaleRows 300000 z_k14_n05_084)).det = (-2776133250000000000:ℤ) / (300000^5:ℤ)) :
    (sheet 14 (shell (scaleRows 200000 z_k14_n05_000) ∩ D_k14_n05_000)+sheet 14 (shell (scaleRows 200000 z_k14_n05_001) ∩ D_k14_n05_001)+sheet 14 (shell (scaleRows 300000 z_k14_n05_002) ∩ D_k14_n05_002)+sheet 14 (shell (scaleRows 300000 z_k14_n05_003) ∩ D_k14_n05_003)+sheet 14 (shell (scaleRows 300000 z_k14_n05_004) ∩ D_k14_n05_004)+sheet 14 (shell (scaleRows 300000 z_k14_n05_005) ∩ D_k14_n05_005)+sheet 14 (shell (scaleRows 150000 z_k14_n05_006) ∩ D_k14_n05_006)+sheet 14 (shell (scaleRows 600000 z_k14_n05_007) ∩ D_k14_n05_007)+sheet 14 (shell (scaleRows 200000 z_k14_n05_008) ∩ D_k14_n05_008)+sheet 14 (shell (scaleRows 200000 z_k14_n05_009) ∩ D_k14_n05_009)+sheet 14 (shell (scaleRows 300000 z_k14_n05_010) ∩ D_k14_n05_010)+sheet 14 (shell (scaleRows 300000 z_k14_n05_011) ∩ D_k14_n05_011)+sheet 14 (shell (scaleRows 150000 z_k14_n05_012) ∩ D_k14_n05_012)+sheet 14 (shell (scaleRows 100000 z_k14_n05_013) ∩ D_k14_n05_013)+sheet 14 (shell (scaleRows 100000 z_k14_n05_014) ∩ D_k14_n05_014)+sheet 14 (shell (scaleRows 100000 z_k14_n05_015) ∩ D_k14_n05_015)+sheet 14 (shell (scaleRows 100000 z_k14_n05_016) ∩ D_k14_n05_016)+sheet 14 (shell (scaleRows 100000 z_k14_n05_017) ∩ D_k14_n05_017)+sheet 14 (shell (scaleRows 100000 z_k14_n05_018) ∩ D_k14_n05_018)+sheet 14 (shell (scaleRows 100000 z_k14_n05_019) ∩ D_k14_n05_019)+sheet 14 (shell (scaleRows 100000 z_k14_n05_020) ∩ D_k14_n05_020)+sheet 14 (shell (scaleRows 100000 z_k14_n05_021) ∩ D_k14_n05_021)+sheet 14 (shell (scaleRows 100000 z_k14_n05_022) ∩ D_k14_n05_022)+sheet 14 (shell (scaleRows 100000 z_k14_n05_023) ∩ D_k14_n05_023)+sheet 14 (shell (scaleRows 100000 z_k14_n05_024) ∩ D_k14_n05_024)+sheet 14 (shell (scaleRows 100000 z_k14_n05_025) ∩ D_k14_n05_025)+sheet 14 (shell (scaleRows 100000 z_k14_n05_026) ∩ D_k14_n05_026)+sheet 14 (shell (scaleRows 100000 z_k14_n05_027) ∩ D_k14_n05_027)+sheet 14 (shell (scaleRows 100000 z_k14_n05_028) ∩ D_k14_n05_028)+sheet 14 (shell (scaleRows 50000 z_k14_n05_029) ∩ D_k14_n05_029)+sheet 14 (shell (scaleRows 100000 z_k14_n05_030) ∩ D_k14_n05_030)+sheet 14 (shell (scaleRows 50000 z_k14_n05_031) ∩ D_k14_n05_031)+sheet 14 (shell (scaleRows 50000 z_k14_n05_032) ∩ D_k14_n05_032)+sheet 14 (shell (scaleRows 50000 z_k14_n05_033) ∩ D_k14_n05_033)+sheet 14 (shell (scaleRows 50000 z_k14_n05_034) ∩ D_k14_n05_034)+sheet 14 (shell (scaleRows 50000 z_k14_n05_035) ∩ D_k14_n05_035)+sheet 14 (shell (scaleRows 100000 z_k14_n05_036) ∩ D_k14_n05_036)+sheet 14 (shell (scaleRows 100000 z_k14_n05_037) ∩ D_k14_n05_037)+sheet 14 (shell (scaleRows 600000 z_k14_n05_038) ∩ D_k14_n05_038)+sheet 14 (shell (scaleRows 200000 z_k14_n05_039) ∩ D_k14_n05_039)+sheet 14 (shell (scaleRows 200000 z_k14_n05_040) ∩ D_k14_n05_040)+sheet 14 (shell (scaleRows 200000 z_k14_n05_041) ∩ D_k14_n05_041)+sheet 14 (shell (scaleRows 200000 z_k14_n05_042) ∩ D_k14_n05_042)+sheet 14 (shell (scaleRows 200000 z_k14_n05_043) ∩ D_k14_n05_043)+sheet 14 (shell (scaleRows 200000 z_k14_n05_044) ∩ D_k14_n05_044)+sheet 14 (shell (scaleRows 200000 z_k14_n05_045) ∩ D_k14_n05_045)+sheet 14 (shell (scaleRows 100000 z_k14_n05_046) ∩ D_k14_n05_046)+sheet 14 (shell (scaleRows 100000 z_k14_n05_047) ∩ D_k14_n05_047)+sheet 14 (shell (scaleRows 100000 z_k14_n05_048) ∩ D_k14_n05_048)+sheet 14 (shell (scaleRows 100000 z_k14_n05_049) ∩ D_k14_n05_049)+sheet 14 (shell (scaleRows 100000 z_k14_n05_050) ∩ D_k14_n05_050)+sheet 14 (shell (scaleRows 100000 z_k14_n05_051) ∩ D_k14_n05_051)+sheet 14 (shell (scaleRows 100000 z_k14_n05_052) ∩ D_k14_n05_052)+sheet 14 (shell (scaleRows 100000 z_k14_n05_053) ∩ D_k14_n05_053)+sheet 14 (shell (scaleRows 100000 z_k14_n05_054) ∩ D_k14_n05_054)+sheet 14 (shell (scaleRows 100000 z_k14_n05_055) ∩ D_k14_n05_055)+sheet 14 (shell (scaleRows 100000 z_k14_n05_056) ∩ D_k14_n05_056)+sheet 14 (shell (scaleRows 100000 z_k14_n05_057) ∩ D_k14_n05_057)+sheet 14 (shell (scaleRows 100000 z_k14_n05_058) ∩ D_k14_n05_058)+sheet 14 (shell (scaleRows 100000 z_k14_n05_059) ∩ D_k14_n05_059)+sheet 14 (shell (scaleRows 100000 z_k14_n05_060) ∩ D_k14_n05_060)+sheet 14 (shell (scaleRows 100000 z_k14_n05_061) ∩ D_k14_n05_061)+sheet 14 (shell (scaleRows 100000 z_k14_n05_062) ∩ D_k14_n05_062)+sheet 14 (shell (scaleRows 50000 z_k14_n05_063) ∩ D_k14_n05_063)+sheet 14 (shell (scaleRows 50000 z_k14_n05_064) ∩ D_k14_n05_064)+sheet 14 (shell (scaleRows 50000 z_k14_n05_065) ∩ D_k14_n05_065)+sheet 14 (shell (scaleRows 50000 z_k14_n05_066) ∩ D_k14_n05_066)+sheet 14 (shell (scaleRows 100000 z_k14_n05_067) ∩ D_k14_n05_067)+sheet 14 (shell (scaleRows 50000 z_k14_n05_068) ∩ D_k14_n05_068)+sheet 14 (shell (scaleRows 50000 z_k14_n05_069) ∩ D_k14_n05_069)+sheet 14 (shell (scaleRows 50000 z_k14_n05_070) ∩ D_k14_n05_070)+sheet 14 (shell (scaleRows 150000 z_k14_n05_071) ∩ D_k14_n05_071)+sheet 14 (shell (scaleRows 300000 z_k14_n05_072) ∩ D_k14_n05_072)+sheet 14 (shell (scaleRows 300000 z_k14_n05_073) ∩ D_k14_n05_073)+sheet 14 (shell (scaleRows 300000 z_k14_n05_074) ∩ D_k14_n05_074)+sheet 14 (shell (scaleRows 300000 z_k14_n05_075) ∩ D_k14_n05_075)+sheet 14 (shell (scaleRows 150000 z_k14_n05_076) ∩ D_k14_n05_076)+sheet 14 (shell (scaleRows 150000 z_k14_n05_077) ∩ D_k14_n05_077)+sheet 14 (shell (scaleRows 150000 z_k14_n05_078) ∩ D_k14_n05_078)+sheet 14 (shell (scaleRows 150000 z_k14_n05_079) ∩ D_k14_n05_079)+sheet 14 (shell (scaleRows 300000 z_k14_n05_080) ∩ D_k14_n05_080)+sheet 14 (shell (scaleRows 150000 z_k14_n05_081) ∩ D_k14_n05_081)+sheet 14 (shell (scaleRows 150000 z_k14_n05_082) ∩ D_k14_n05_082)+sheet 14 (shell (scaleRows 150000 z_k14_n05_083) ∩ D_k14_n05_083)+sheet 14 (shell (scaleRows 300000 z_k14_n05_084) ∩ D_k14_n05_084)) ≤ (rate 14 3:ℝ) / 10^14 := by
  calc
    _ ≤ ((306508632:ℝ) / 10^14+(968949854562:ℝ) / 10^14+(5938738:ℝ) / 10^14+(71947229:ℝ) / 10^14+(202834027:ℝ) / 10^14+(1020678851:ℝ) / 10^14+(5400121740:ℝ) / 10^14+(2211586370:ℝ) / 10^14+(577096065:ℝ) / 10^14+(2903817304:ℝ) / 10^14+(93862455:ℝ) / 10^14+(472267958:ℝ) / 10^14+(2498638509:ℝ) / 10^14+(6487561203:ℝ) / 10^14+(8555385293:ℝ) / 10^14+(8249726053:ℝ) / 10^14+(8197596724:ℝ) / 10^14+(7707360019:ℝ) / 10^14+(10373894342:ℝ) / 10^14+(10327369801:ℝ) / 10^14+(9723613462:ℝ) / 10^14+(9624095527:ℝ) / 10^14+(9587590933:ℝ) / 10^14+(9573561111:ℝ) / 10^14+(18752356:ℝ) / 10^14+(1210297809:ℝ) / 10^14+(99393021:ℝ) / 10^14+(1139353288:ℝ) / 10^14+(955259627:ℝ) / 10^14+(14224307285:ℝ) / 10^14+(227252469:ℝ) / 10^14+(14665218633:ℝ) / 10^14+(1204469938:ℝ) / 10^14+(13811514015:ℝ) / 10^14+(11566373771:ℝ) / 10^14+(3395803652:ℝ) / 10^14+(640691623:ℝ) / 10^14+(3223773632:ℝ) / 10^14+(415709578:ℝ) / 10^14+(1270185517:ℝ) / 10^14+(239621467:ℝ) / 10^14+(1205699405:ℝ) / 10^14+(112670035:ℝ) / 10^14+(28373898:ℝ) / 10^14+(82702054:ℝ) / 10^14+(82361937:ℝ) / 10^14+(35778976:ℝ) / 10^14+(104353957:ℝ) / 10^14+(104177372:ℝ) / 10^14+(97198456:ℝ) / 10^14+(97019823:ℝ) / 10^14+(54454007:ℝ) / 10^14+(54403545:ℝ) / 10^14+(96945592:ℝ) / 10^14+(54512592:ℝ) / 10^14+(366142:ℝ) / 10^14+(4189921:ℝ) / 10^14+(3512001:ℝ) / 10^14+(12215376:ℝ) / 10^14+(6866224:ℝ) / 10^14+(5756306:ℝ) / 10^14+(84377239:ℝ) / 10^14+(144072717:ℝ) / 10^14+(80960755:ℝ) / 10^14+(4437733:ℝ) / 10^14+(50855984:ℝ) / 10^14+(42555083:ℝ) / 10^14+(148175077:ℝ) / 10^14+(83250833:ℝ) / 10^14+(69755735:ℝ) / 10^14+(12511859:ℝ) / 10^14+(2828091:ℝ) / 10^14+(551793868:ℝ) / 10^14+(552360641:ℝ) / 10^14+(61738567:ℝ) / 10^14+(552318007:ℝ) / 10^14+(891685249:ℝ) / 10^14+(854737370:ℝ) / 10^14+(819598243:ℝ) / 10^14+(748267383:ℝ) / 10^14+(54038618:ℝ) / 10^14+(159082180:ℝ) / 10^14+(96901013:ℝ) / 10^14+(59048805:ℝ) / 10^14+(77100427:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k14_n05_000 hf hmeas_k14_n05_000 hasc_k14_n05_000 hgeom_k14_n05_000 hdet_k14_n05_000) (sheet_k14_n05_001 hf hmeas_k14_n05_001 hasc_k14_n05_001 hgeom_k14_n05_001 hdet_k14_n05_001)) (sheet_k14_n05_002 hf hmeas_k14_n05_002 hasc_k14_n05_002 hgeom_k14_n05_002 hdet_k14_n05_002)) (sheet_k14_n05_003 hf hmeas_k14_n05_003 hasc_k14_n05_003 hgeom_k14_n05_003 hdet_k14_n05_003)) (sheet_k14_n05_004 hf hmeas_k14_n05_004 hasc_k14_n05_004 hgeom_k14_n05_004 hdet_k14_n05_004)) (sheet_k14_n05_005 hf hmeas_k14_n05_005 hasc_k14_n05_005 hgeom_k14_n05_005 hdet_k14_n05_005)) (sheet_k14_n05_006 hf hmeas_k14_n05_006 hasc_k14_n05_006 hgeom_k14_n05_006 hdet_k14_n05_006)) (sheet_k14_n05_007 hf hmeas_k14_n05_007 hasc_k14_n05_007 hgeom_k14_n05_007 hdet_k14_n05_007)) (sheet_k14_n05_008 hf hmeas_k14_n05_008 hasc_k14_n05_008 hgeom_k14_n05_008 hdet_k14_n05_008)) (sheet_k14_n05_009 hf hmeas_k14_n05_009 hasc_k14_n05_009 hgeom_k14_n05_009 hdet_k14_n05_009)) (sheet_k14_n05_010 hf hmeas_k14_n05_010 hasc_k14_n05_010 hgeom_k14_n05_010 hdet_k14_n05_010)) (sheet_k14_n05_011 hf hmeas_k14_n05_011 hasc_k14_n05_011 hgeom_k14_n05_011 hdet_k14_n05_011)) (sheet_k14_n05_012 hf hmeas_k14_n05_012 hasc_k14_n05_012 hgeom_k14_n05_012 hdet_k14_n05_012)) (sheet_k14_n05_013 hf hmeas_k14_n05_013 hasc_k14_n05_013 hgeom_k14_n05_013 hdet_k14_n05_013)) (sheet_k14_n05_014 hf hmeas_k14_n05_014 hasc_k14_n05_014 hgeom_k14_n05_014 hdet_k14_n05_014)) (sheet_k14_n05_015 hf hmeas_k14_n05_015 hasc_k14_n05_015 hgeom_k14_n05_015 hdet_k14_n05_015)) (sheet_k14_n05_016 hf hmeas_k14_n05_016 hasc_k14_n05_016 hgeom_k14_n05_016 hdet_k14_n05_016)) (sheet_k14_n05_017 hf hmeas_k14_n05_017 hasc_k14_n05_017 hgeom_k14_n05_017 hdet_k14_n05_017)) (sheet_k14_n05_018 hf hmeas_k14_n05_018 hasc_k14_n05_018 hgeom_k14_n05_018 hdet_k14_n05_018)) (sheet_k14_n05_019 hf hmeas_k14_n05_019 hasc_k14_n05_019 hgeom_k14_n05_019 hdet_k14_n05_019)) (sheet_k14_n05_020 hf hmeas_k14_n05_020 hasc_k14_n05_020 hgeom_k14_n05_020 hdet_k14_n05_020)) (sheet_k14_n05_021 hf hmeas_k14_n05_021 hasc_k14_n05_021 hgeom_k14_n05_021 hdet_k14_n05_021)) (sheet_k14_n05_022 hf hmeas_k14_n05_022 hasc_k14_n05_022 hgeom_k14_n05_022 hdet_k14_n05_022)) (sheet_k14_n05_023 hf hmeas_k14_n05_023 hasc_k14_n05_023 hgeom_k14_n05_023 hdet_k14_n05_023)) (sheet_k14_n05_024 hf hmeas_k14_n05_024 hasc_k14_n05_024 hgeom_k14_n05_024 hdet_k14_n05_024)) (sheet_k14_n05_025 hf hmeas_k14_n05_025 hasc_k14_n05_025 hgeom_k14_n05_025 hdet_k14_n05_025)) (sheet_k14_n05_026 hf hmeas_k14_n05_026 hasc_k14_n05_026 hgeom_k14_n05_026 hdet_k14_n05_026)) (sheet_k14_n05_027 hf hmeas_k14_n05_027 hasc_k14_n05_027 hgeom_k14_n05_027 hdet_k14_n05_027)) (sheet_k14_n05_028 hf hmeas_k14_n05_028 hasc_k14_n05_028 hgeom_k14_n05_028 hdet_k14_n05_028)) (sheet_k14_n05_029 hf hmeas_k14_n05_029 hasc_k14_n05_029 hgeom_k14_n05_029 hdet_k14_n05_029)) (sheet_k14_n05_030 hf hmeas_k14_n05_030 hasc_k14_n05_030 hgeom_k14_n05_030 hdet_k14_n05_030)) (sheet_k14_n05_031 hf hmeas_k14_n05_031 hasc_k14_n05_031 hgeom_k14_n05_031 hdet_k14_n05_031)) (sheet_k14_n05_032 hf hmeas_k14_n05_032 hasc_k14_n05_032 hgeom_k14_n05_032 hdet_k14_n05_032)) (sheet_k14_n05_033 hf hmeas_k14_n05_033 hasc_k14_n05_033 hgeom_k14_n05_033 hdet_k14_n05_033)) (sheet_k14_n05_034 hf hmeas_k14_n05_034 hasc_k14_n05_034 hgeom_k14_n05_034 hdet_k14_n05_034)) (sheet_k14_n05_035 hf hmeas_k14_n05_035 hasc_k14_n05_035 hgeom_k14_n05_035 hdet_k14_n05_035)) (sheet_k14_n05_036 hf hmeas_k14_n05_036 hasc_k14_n05_036 hgeom_k14_n05_036 hdet_k14_n05_036)) (sheet_k14_n05_037 hf hmeas_k14_n05_037 hasc_k14_n05_037 hgeom_k14_n05_037 hdet_k14_n05_037)) (sheet_k14_n05_038 hf hmeas_k14_n05_038 hasc_k14_n05_038 hgeom_k14_n05_038 hdet_k14_n05_038)) (sheet_k14_n05_039 hf hmeas_k14_n05_039 hasc_k14_n05_039 hgeom_k14_n05_039 hdet_k14_n05_039)) (sheet_k14_n05_040 hf hmeas_k14_n05_040 hasc_k14_n05_040 hgeom_k14_n05_040 hdet_k14_n05_040)) (sheet_k14_n05_041 hf hmeas_k14_n05_041 hasc_k14_n05_041 hgeom_k14_n05_041 hdet_k14_n05_041)) (sheet_k14_n05_042 hf hmeas_k14_n05_042 hasc_k14_n05_042 hgeom_k14_n05_042 hdet_k14_n05_042)) (sheet_k14_n05_043 hf hmeas_k14_n05_043 hasc_k14_n05_043 hgeom_k14_n05_043 hdet_k14_n05_043)) (sheet_k14_n05_044 hf hmeas_k14_n05_044 hasc_k14_n05_044 hgeom_k14_n05_044 hdet_k14_n05_044)) (sheet_k14_n05_045 hf hmeas_k14_n05_045 hasc_k14_n05_045 hgeom_k14_n05_045 hdet_k14_n05_045)) (sheet_k14_n05_046 hf hmeas_k14_n05_046 hasc_k14_n05_046 hgeom_k14_n05_046 hdet_k14_n05_046)) (sheet_k14_n05_047 hf hmeas_k14_n05_047 hasc_k14_n05_047 hgeom_k14_n05_047 hdet_k14_n05_047)) (sheet_k14_n05_048 hf hmeas_k14_n05_048 hasc_k14_n05_048 hgeom_k14_n05_048 hdet_k14_n05_048)) (sheet_k14_n05_049 hf hmeas_k14_n05_049 hasc_k14_n05_049 hgeom_k14_n05_049 hdet_k14_n05_049)) (sheet_k14_n05_050 hf hmeas_k14_n05_050 hasc_k14_n05_050 hgeom_k14_n05_050 hdet_k14_n05_050)) (sheet_k14_n05_051 hf hmeas_k14_n05_051 hasc_k14_n05_051 hgeom_k14_n05_051 hdet_k14_n05_051)) (sheet_k14_n05_052 hf hmeas_k14_n05_052 hasc_k14_n05_052 hgeom_k14_n05_052 hdet_k14_n05_052)) (sheet_k14_n05_053 hf hmeas_k14_n05_053 hasc_k14_n05_053 hgeom_k14_n05_053 hdet_k14_n05_053)) (sheet_k14_n05_054 hf hmeas_k14_n05_054 hasc_k14_n05_054 hgeom_k14_n05_054 hdet_k14_n05_054)) (sheet_k14_n05_055 hf hmeas_k14_n05_055 hasc_k14_n05_055 hgeom_k14_n05_055 hdet_k14_n05_055)) (sheet_k14_n05_056 hf hmeas_k14_n05_056 hasc_k14_n05_056 hgeom_k14_n05_056 hdet_k14_n05_056)) (sheet_k14_n05_057 hf hmeas_k14_n05_057 hasc_k14_n05_057 hgeom_k14_n05_057 hdet_k14_n05_057)) (sheet_k14_n05_058 hf hmeas_k14_n05_058 hasc_k14_n05_058 hgeom_k14_n05_058 hdet_k14_n05_058)) (sheet_k14_n05_059 hf hmeas_k14_n05_059 hasc_k14_n05_059 hgeom_k14_n05_059 hdet_k14_n05_059)) (sheet_k14_n05_060 hf hmeas_k14_n05_060 hasc_k14_n05_060 hgeom_k14_n05_060 hdet_k14_n05_060)) (sheet_k14_n05_061 hf hmeas_k14_n05_061 hasc_k14_n05_061 hgeom_k14_n05_061 hdet_k14_n05_061)) (sheet_k14_n05_062 hf hmeas_k14_n05_062 hasc_k14_n05_062 hgeom_k14_n05_062 hdet_k14_n05_062)) (sheet_k14_n05_063 hf hmeas_k14_n05_063 hasc_k14_n05_063 hgeom_k14_n05_063 hdet_k14_n05_063)) (sheet_k14_n05_064 hf hmeas_k14_n05_064 hasc_k14_n05_064 hgeom_k14_n05_064 hdet_k14_n05_064)) (sheet_k14_n05_065 hf hmeas_k14_n05_065 hasc_k14_n05_065 hgeom_k14_n05_065 hdet_k14_n05_065)) (sheet_k14_n05_066 hf hmeas_k14_n05_066 hasc_k14_n05_066 hgeom_k14_n05_066 hdet_k14_n05_066)) (sheet_k14_n05_067 hf hmeas_k14_n05_067 hasc_k14_n05_067 hgeom_k14_n05_067 hdet_k14_n05_067)) (sheet_k14_n05_068 hf hmeas_k14_n05_068 hasc_k14_n05_068 hgeom_k14_n05_068 hdet_k14_n05_068)) (sheet_k14_n05_069 hf hmeas_k14_n05_069 hasc_k14_n05_069 hgeom_k14_n05_069 hdet_k14_n05_069)) (sheet_k14_n05_070 hf hmeas_k14_n05_070 hasc_k14_n05_070 hgeom_k14_n05_070 hdet_k14_n05_070)) (sheet_k14_n05_071 hf hmeas_k14_n05_071 hasc_k14_n05_071 hgeom_k14_n05_071 hdet_k14_n05_071)) (sheet_k14_n05_072 hf hmeas_k14_n05_072 hasc_k14_n05_072 hgeom_k14_n05_072 hdet_k14_n05_072)) (sheet_k14_n05_073 hf hmeas_k14_n05_073 hasc_k14_n05_073 hgeom_k14_n05_073 hdet_k14_n05_073)) (sheet_k14_n05_074 hf hmeas_k14_n05_074 hasc_k14_n05_074 hgeom_k14_n05_074 hdet_k14_n05_074)) (sheet_k14_n05_075 hf hmeas_k14_n05_075 hasc_k14_n05_075 hgeom_k14_n05_075 hdet_k14_n05_075)) (sheet_k14_n05_076 hf hmeas_k14_n05_076 hasc_k14_n05_076 hgeom_k14_n05_076 hdet_k14_n05_076)) (sheet_k14_n05_077 hf hmeas_k14_n05_077 hasc_k14_n05_077 hgeom_k14_n05_077 hdet_k14_n05_077)) (sheet_k14_n05_078 hf hmeas_k14_n05_078 hasc_k14_n05_078 hgeom_k14_n05_078 hdet_k14_n05_078)) (sheet_k14_n05_079 hf hmeas_k14_n05_079 hasc_k14_n05_079 hgeom_k14_n05_079 hdet_k14_n05_079)) (sheet_k14_n05_080 hf hmeas_k14_n05_080 hasc_k14_n05_080 hgeom_k14_n05_080 hdet_k14_n05_080)) (sheet_k14_n05_081 hf hmeas_k14_n05_081 hasc_k14_n05_081 hgeom_k14_n05_081 hdet_k14_n05_081)) (sheet_k14_n05_082 hf hmeas_k14_n05_082 hasc_k14_n05_082 hgeom_k14_n05_082 hdet_k14_n05_082)) (sheet_k14_n05_083 hf hmeas_k14_n05_083 hasc_k14_n05_083 hgeom_k14_n05_083 hdet_k14_n05_083)) (sheet_k14_n05_084 hf hmeas_k14_n05_084 hasc_k14_n05_084 hgeom_k14_n05_084 hdet_k14_n05_084)
    _ = _ := by rw [←units_k14_n05]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k14_n05

end
end PrimeGap37.ExtM

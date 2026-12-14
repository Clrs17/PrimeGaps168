import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k09_n03_000 : intRows 3 := ![![12500,12500,12500],![10791,10791,15918],![10389,11193,15918]]

def a_k09_n03_000 : digs 3 := ![-224351730000000,-224351730000000,-224351730000000]

def plan_k09_n03_000 : MidPlan 3 5 := (.node 0 2 (.node 0 1 (.node 0 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 0 1 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k09_n03_000 : ∀ i, ∑ j, z_k09_n03_000 i j = 37500 := by
  decide +kernel

theorem normalized_k09_n03_000 : normalized (scaleRows 37500 z_k09_n03_000) :=
  normalized_of_rows (by decide) rows_k09_n03_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n03_000 : a_k09_n03_000 = fun i => ExtD.bitHeight 9 23 0 0 37500 (z_k09_n03_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n03_000 : wideNumer (10^18) plan_k09_n03_000 37500 z_k09_n03_000 a_k09_n03_000 = some 2744885343218474795889110684073753452544000000000000000 := by
  decide +kernel

theorem chopped_k09_n03_000 : Chopped (scaleRows 37500 z_k09_n03_000) (scaleVec 225000000000000 (fun i => ExtD.bitHeight 9 23 0 0 37500 (z_k09_n03_000 i))) ((2744885343218474795889110684073753452544000000000000000:ℝ) / treeDenom 3 5 (10^18) 225000000000000) := by
  rw [←height_k09_n03_000]
  exact run_wide (by decide) (by decide) evaluate_k09_n03_000

theorem price_k09_n03_000 (hdet : (fullMatrix (scaleRows 37500 z_k09_n03_000)).det = (-51526350000:ℤ) / (37500^3:ℤ)) :
    jac (scaleRows 37500 z_k09_n03_000) * (normVol 2 * ((2744885343218474795889110684073753452544000000000000000:ℝ) / treeDenom 3 5 (10^18) 225000000000000)) ≤
      (1347297695708:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n03_000 hdet (by decide +kernel)

theorem sheet_k09_n03_000 (hf : FiniteKK 9 2) {D_k09_n03_000 : Set (cube 2)} (hmeas : MeasurableSet D_k09_n03_000)
    (hasc : D_k09_n03_000 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k09_n03_000, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 9) (finish x) 0 ∧ readsCut 9 (finish x) (ExtD.rankFlag 3 0))
    (hdet : (fullMatrix (scaleRows 37500 z_k09_n03_000)).det = (-51526350000:ℤ) / (37500^3:ℤ)) :
    sheet 9 (shell (scaleRows 37500 z_k09_n03_000) ∩ D_k09_n03_000) ≤ (1347297695708:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n03_000 37500 z_k09_n03_000 (fun i => ExtD.bitHeight 9 23 0 0 37500 (z_k09_n03_000 i)) = some 2744885343218474795889110684073753452544000000000000000 := by
    rw [←height_k09_n03_000]
    exact evaluate_k09_n03_000
  have htracks : tracks 9 D_k09_n03_000 (scaleRows 37500 z_k09_n03_000) (scaleVec 225000000000000 (fun i => ExtD.bitHeight 9 23 0 0 37500 (z_k09_n03_000 i))) := by
    exact ExtD.family3_tracks (k := 9) (T := 23) (q := 0) (r := 0)
      (P := ExtD.parents3_0) (d := 37500) (Z := z_k09_n03_000) (D := D_k09_n03_000)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k09_n03_000 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 37500) (e := 225000000000000)
    (c := 2744885343218474795889110684073753452544000000000000000) (A := fun i => ExtD.bitHeight 9 23 0 0 37500 (z_k09_n03_000 i)) (Z := z_k09_n03_000) (D := D_k09_n03_000) (t := plan_k09_n03_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n03_000 htracks
  exact hp.trans (price_k09_n03_000 hdet)

#print axioms rows_k09_n03_000

#print axioms normalized_k09_n03_000

#print axioms height_k09_n03_000

#print axioms evaluate_k09_n03_000

#print axioms chopped_k09_n03_000

#print axioms price_k09_n03_000

#print axioms sheet_k09_n03_000

def z_k09_n03_001 : intRows 3 := ![![25000,25000,25000],![20778,27111,27111],![20778,22386,31836]]

def a_k09_n03_001 : digs 3 := ![-448703460000000,-448703460000000,-448703460000000]

def plan_k09_n03_001 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k09_n03_001 : ∀ i, ∑ j, z_k09_n03_001 i j = 75000 := by
  decide +kernel

theorem normalized_k09_n03_001 : normalized (scaleRows 75000 z_k09_n03_001) :=
  normalized_of_rows (by decide) rows_k09_n03_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n03_001 : a_k09_n03_001 = fun i => ExtD.bitHeight 9 23 0 0 75000 (z_k09_n03_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n03_001 : wideNumer (10^18) plan_k09_n03_001 75000 z_k09_n03_001 a_k09_n03_001 = some 10869661852936431288547222000238422450176000000000000000 := by
  decide +kernel

theorem chopped_k09_n03_001 : Chopped (scaleRows 75000 z_k09_n03_001) (scaleVec 450000000000000 (fun i => ExtD.bitHeight 9 23 0 0 75000 (z_k09_n03_001 i))) ((10869661852936431288547222000238422450176000000000000000:ℝ) / treeDenom 3 5 (10^18) 450000000000000) := by
  rw [←height_k09_n03_001]
  exact run_wide (by decide) (by decide) evaluate_k09_n03_001

theorem price_k09_n03_001 (hdet : (fullMatrix (scaleRows 75000 z_k09_n03_001)).det = (1496171250000:ℤ) / (75000^3:ℤ)) :
    jac (scaleRows 75000 z_k09_n03_001) * (normVol 2 * ((10869661852936431288547222000238422450176000000000000000:ℝ) / treeDenom 3 5 (10^18) 450000000000000)) ≤
      (4841248107183:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n03_001 hdet (by decide +kernel)

theorem sheet_k09_n03_001 (hf : FiniteKK 9 2) {D_k09_n03_001 : Set (cube 2)} (hmeas : MeasurableSet D_k09_n03_001)
    (hasc : D_k09_n03_001 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k09_n03_001, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 9) (finish x) 0 ∧ readsCut 9 (finish x) (ExtD.rankFlag 3 0))
    (hdet : (fullMatrix (scaleRows 75000 z_k09_n03_001)).det = (1496171250000:ℤ) / (75000^3:ℤ)) :
    sheet 9 (shell (scaleRows 75000 z_k09_n03_001) ∩ D_k09_n03_001) ≤ (4841248107183:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n03_001 75000 z_k09_n03_001 (fun i => ExtD.bitHeight 9 23 0 0 75000 (z_k09_n03_001 i)) = some 10869661852936431288547222000238422450176000000000000000 := by
    rw [←height_k09_n03_001]
    exact evaluate_k09_n03_001
  have htracks : tracks 9 D_k09_n03_001 (scaleRows 75000 z_k09_n03_001) (scaleVec 450000000000000 (fun i => ExtD.bitHeight 9 23 0 0 75000 (z_k09_n03_001 i))) := by
    exact ExtD.family3_tracks (k := 9) (T := 23) (q := 0) (r := 0)
      (P := ExtD.parents3_0) (d := 75000) (Z := z_k09_n03_001) (D := D_k09_n03_001)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k09_n03_001 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 75000) (e := 450000000000000)
    (c := 10869661852936431288547222000238422450176000000000000000) (A := fun i => ExtD.bitHeight 9 23 0 0 75000 (z_k09_n03_001 i)) (Z := z_k09_n03_001) (D := D_k09_n03_001) (t := plan_k09_n03_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n03_001 htracks
  exact hp.trans (price_k09_n03_001 hdet)

#print axioms rows_k09_n03_001

#print axioms normalized_k09_n03_001

#print axioms height_k09_n03_001

#print axioms evaluate_k09_n03_001

#print axioms chopped_k09_n03_001

#print axioms price_k09_n03_001

#print axioms sheet_k09_n03_001

def z_k09_n03_002 : intRows 3 := ![![21650,39175,39175],![21650,35902,42448],![27704,29848,42448]]

def a_k09_n03_002 : digs 3 := ![-51661020000000,-51661020000000,7728720000000]

def plan_k09_n03_002 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))))

theorem rows_k09_n03_002 : ∀ i, ∑ j, z_k09_n03_002 i j = 100000 := by
  decide +kernel

theorem normalized_k09_n03_002 : normalized (scaleRows 100000 z_k09_n03_002) :=
  normalized_of_rows (by decide) rows_k09_n03_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n03_002 : a_k09_n03_002 = fun i => ExtD.bitHeight 9 23 0 1 100000 (z_k09_n03_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n03_002 : wideNumer (10^18) plan_k09_n03_002 100000 z_k09_n03_002 a_k09_n03_002 = some 70601892032510125255694090433082226112000000000000000 := by
  decide +kernel

theorem chopped_k09_n03_002 : Chopped (scaleRows 100000 z_k09_n03_002) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 9 23 0 1 100000 (z_k09_n03_002 i))) ((70601892032510125255694090433082226112000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000) := by
  rw [←height_k09_n03_002]
  exact run_wide (by decide) (by decide) evaluate_k09_n03_002

theorem price_k09_n03_002 (hdet : (fullMatrix (scaleRows 100000 z_k09_n03_002)).det = (1981474200000:ℤ) / (100000^3:ℤ)) :
    jac (scaleRows 100000 z_k09_n03_002) * (normVol 2 * ((70601892032510125255694090433082226112000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000)) ≤
      (9882596867:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n03_002 hdet (by decide +kernel)

theorem sheet_k09_n03_002 (hf : FiniteKK 9 2) {D_k09_n03_002 : Set (cube 2)} (hmeas : MeasurableSet D_k09_n03_002)
    (hasc : D_k09_n03_002 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k09_n03_002, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 9) (finish x) 0 ∧ readsCut 9 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 100000 z_k09_n03_002)).det = (1981474200000:ℤ) / (100000^3:ℤ)) :
    sheet 9 (shell (scaleRows 100000 z_k09_n03_002) ∩ D_k09_n03_002) ≤ (9882596867:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n03_002 100000 z_k09_n03_002 (fun i => ExtD.bitHeight 9 23 0 1 100000 (z_k09_n03_002 i)) = some 70601892032510125255694090433082226112000000000000000 := by
    rw [←height_k09_n03_002]
    exact evaluate_k09_n03_002
  have htracks : tracks 9 D_k09_n03_002 (scaleRows 100000 z_k09_n03_002) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 9 23 0 1 100000 (z_k09_n03_002 i))) := by
    exact ExtD.family3_tracks (k := 9) (T := 23) (q := 0) (r := 1)
      (P := ExtD.parents3_0) (d := 100000) (Z := z_k09_n03_002) (D := D_k09_n03_002)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k09_n03_002 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 70601892032510125255694090433082226112000000000000000) (A := fun i => ExtD.bitHeight 9 23 0 1 100000 (z_k09_n03_002 i)) (Z := z_k09_n03_002) (D := D_k09_n03_002) (t := plan_k09_n03_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n03_002 htracks
  exact hp.trans (price_k09_n03_002 hdet)

#print axioms rows_k09_n03_002

#print axioms normalized_k09_n03_002

#print axioms height_k09_n03_002

#print axioms evaluate_k09_n03_002

#print axioms chopped_k09_n03_002

#print axioms price_k09_n03_002

#print axioms sheet_k09_n03_002

def z_k09_n03_003 : intRows 3 := ![![21650,39175,39175],![27704,36148,36148],![27704,29848,42448]]

def a_k09_n03_003 : digs 3 := ![-51661020000000,7728720000000,7728720000000]

def plan_k09_n03_003 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k09_n03_003 : ∀ i, ∑ j, z_k09_n03_003 i j = 100000 := by
  decide +kernel

theorem normalized_k09_n03_003 : normalized (scaleRows 100000 z_k09_n03_003) :=
  normalized_of_rows (by decide) rows_k09_n03_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n03_003 : a_k09_n03_003 = fun i => ExtD.bitHeight 9 23 0 1 100000 (z_k09_n03_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n03_003 : wideNumer (10^18) plan_k09_n03_003 100000 z_k09_n03_003 a_k09_n03_003 = some 19501367283122074322532321614161550284800000000000000 := by
  decide +kernel

theorem chopped_k09_n03_003 : Chopped (scaleRows 100000 z_k09_n03_003) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 9 23 0 1 100000 (z_k09_n03_003 i))) ((19501367283122074322532321614161550284800000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000) := by
  rw [←height_k09_n03_003]
  exact run_wide (by decide) (by decide) evaluate_k09_n03_003

theorem price_k09_n03_003 (hdet : (fullMatrix (scaleRows 100000 z_k09_n03_003)).det = (-3814020000000:ℤ) / (100000^3:ℤ)) :
    jac (scaleRows 100000 z_k09_n03_003) * (normVol 2 * ((19501367283122074322532321614161550284800000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000)) ≤
      (5254293714:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n03_003 hdet (by decide +kernel)

theorem sheet_k09_n03_003 (hf : FiniteKK 9 2) {D_k09_n03_003 : Set (cube 2)} (hmeas : MeasurableSet D_k09_n03_003)
    (hasc : D_k09_n03_003 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k09_n03_003, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 9) (finish x) 0 ∧ readsCut 9 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 100000 z_k09_n03_003)).det = (-3814020000000:ℤ) / (100000^3:ℤ)) :
    sheet 9 (shell (scaleRows 100000 z_k09_n03_003) ∩ D_k09_n03_003) ≤ (5254293714:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n03_003 100000 z_k09_n03_003 (fun i => ExtD.bitHeight 9 23 0 1 100000 (z_k09_n03_003 i)) = some 19501367283122074322532321614161550284800000000000000 := by
    rw [←height_k09_n03_003]
    exact evaluate_k09_n03_003
  have htracks : tracks 9 D_k09_n03_003 (scaleRows 100000 z_k09_n03_003) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 9 23 0 1 100000 (z_k09_n03_003 i))) := by
    exact ExtD.family3_tracks (k := 9) (T := 23) (q := 0) (r := 1)
      (P := ExtD.parents3_0) (d := 100000) (Z := z_k09_n03_003) (D := D_k09_n03_003)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k09_n03_003 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 19501367283122074322532321614161550284800000000000000) (A := fun i => ExtD.bitHeight 9 23 0 1 100000 (z_k09_n03_003 i)) (Z := z_k09_n03_003) (D := D_k09_n03_003) (t := plan_k09_n03_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n03_003 htracks
  exact hp.trans (price_k09_n03_003 hdet)

#print axioms rows_k09_n03_003

#print axioms normalized_k09_n03_003

#print axioms height_k09_n03_003

#print axioms evaluate_k09_n03_003

#print axioms chopped_k09_n03_003

#print axioms price_k09_n03_003

#print axioms sheet_k09_n03_003

def z_k09_n03_004 : intRows 3 := ![![21650,39175,39175],![21650,35902,42448],![20800,36752,42448]]

def a_k09_n03_004 : digs 3 := ![-104461020000000,-104461020000000,-112799520000000]

def plan_k09_n03_004 : MidPlan 3 5 := (.node 0 1 (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))))

theorem rows_k09_n03_004 : ∀ i, ∑ j, z_k09_n03_004 i j = 100000 := by
  decide +kernel

theorem normalized_k09_n03_004 : normalized (scaleRows 100000 z_k09_n03_004) :=
  normalized_of_rows (by decide) rows_k09_n03_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n03_004 : a_k09_n03_004 = fun i => ExtD.bitHeight 9 23 1 1 100000 (z_k09_n03_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n03_004 : wideNumer (10^18) plan_k09_n03_004 100000 z_k09_n03_004 a_k09_n03_004 = some 687094643470346372737578509645834883168000000000000000 := by
  decide +kernel

theorem chopped_k09_n03_004 : Chopped (scaleRows 100000 z_k09_n03_004) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 9 23 1 1 100000 (z_k09_n03_004 i))) ((687094643470346372737578509645834883168000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000) := by
  rw [←height_k09_n03_004]
  exact run_wide (by decide) (by decide) evaluate_k09_n03_004

theorem price_k09_n03_004 (hdet : (fullMatrix (scaleRows 100000 z_k09_n03_004)).det = (-278205000000:ℤ) / (100000^3:ℤ)) :
    jac (scaleRows 100000 z_k09_n03_004) * (normVol 2 * ((687094643470346372737578509645834883168000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000)) ≤
      (13503545499:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n03_004 hdet (by decide +kernel)

theorem sheet_k09_n03_004 (hf : FiniteKK 9 2) {D_k09_n03_004 : Set (cube 2)} (hmeas : MeasurableSet D_k09_n03_004)
    (hasc : D_k09_n03_004 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k09_n03_004, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 9) (finish x) 1 ∧ readsCut 9 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 100000 z_k09_n03_004)).det = (-278205000000:ℤ) / (100000^3:ℤ)) :
    sheet 9 (shell (scaleRows 100000 z_k09_n03_004) ∩ D_k09_n03_004) ≤ (13503545499:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n03_004 100000 z_k09_n03_004 (fun i => ExtD.bitHeight 9 23 1 1 100000 (z_k09_n03_004 i)) = some 687094643470346372737578509645834883168000000000000000 := by
    rw [←height_k09_n03_004]
    exact evaluate_k09_n03_004
  have htracks : tracks 9 D_k09_n03_004 (scaleRows 100000 z_k09_n03_004) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 9 23 1 1 100000 (z_k09_n03_004 i))) := by
    exact ExtD.family3_tracks (k := 9) (T := 23) (q := 1) (r := 1)
      (P := ExtD.parents3_0) (d := 100000) (Z := z_k09_n03_004) (D := D_k09_n03_004)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k09_n03_004 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 687094643470346372737578509645834883168000000000000000) (A := fun i => ExtD.bitHeight 9 23 1 1 100000 (z_k09_n03_004 i)) (Z := z_k09_n03_004) (D := D_k09_n03_004) (t := plan_k09_n03_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n03_004 htracks
  exact hp.trans (price_k09_n03_004 hdet)

#print axioms rows_k09_n03_004

#print axioms normalized_k09_n03_004

#print axioms height_k09_n03_004

#print axioms evaluate_k09_n03_004

#print axioms chopped_k09_n03_004

#print axioms price_k09_n03_004

#print axioms sheet_k09_n03_004

def z_k09_n03_005 : intRows 3 := ![![21650,39175,39175],![20800,39600,39600],![20800,36752,42448]]

def a_k09_n03_005 : digs 3 := ![-104461020000000,-112799520000000,-112799520000000]

def plan_k09_n03_005 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)))) (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k09_n03_005 : ∀ i, ∑ j, z_k09_n03_005 i j = 100000 := by
  decide +kernel

theorem normalized_k09_n03_005 : normalized (scaleRows 100000 z_k09_n03_005) :=
  normalized_of_rows (by decide) rows_k09_n03_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n03_005 : a_k09_n03_005 = fun i => ExtD.bitHeight 9 23 1 1 100000 (z_k09_n03_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n03_005 : wideNumer (10^18) plan_k09_n03_005 100000 z_k09_n03_005 a_k09_n03_005 = some 726037836530161145259130984094225711616000000000000000 := by
  decide +kernel

theorem chopped_k09_n03_005 : Chopped (scaleRows 100000 z_k09_n03_005) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 9 23 1 1 100000 (z_k09_n03_005 i))) ((726037836530161145259130984094225711616000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000) := by
  rw [←height_k09_n03_005]
  exact run_wide (by decide) (by decide) evaluate_k09_n03_005

theorem price_k09_n03_005 (hdet : (fullMatrix (scaleRows 100000 z_k09_n03_005)).det = (242080000000:ℤ) / (100000^3:ℤ)) :
    jac (scaleRows 100000 z_k09_n03_005) * (normVol 2 * ((726037836530161145259130984094225711616000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000)) ≤
      (12416079449:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n03_005 hdet (by decide +kernel)

theorem sheet_k09_n03_005 (hf : FiniteKK 9 2) {D_k09_n03_005 : Set (cube 2)} (hmeas : MeasurableSet D_k09_n03_005)
    (hasc : D_k09_n03_005 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k09_n03_005, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 9) (finish x) 1 ∧ readsCut 9 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 100000 z_k09_n03_005)).det = (242080000000:ℤ) / (100000^3:ℤ)) :
    sheet 9 (shell (scaleRows 100000 z_k09_n03_005) ∩ D_k09_n03_005) ≤ (12416079449:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n03_005 100000 z_k09_n03_005 (fun i => ExtD.bitHeight 9 23 1 1 100000 (z_k09_n03_005 i)) = some 726037836530161145259130984094225711616000000000000000 := by
    rw [←height_k09_n03_005]
    exact evaluate_k09_n03_005
  have htracks : tracks 9 D_k09_n03_005 (scaleRows 100000 z_k09_n03_005) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 9 23 1 1 100000 (z_k09_n03_005 i))) := by
    exact ExtD.family3_tracks (k := 9) (T := 23) (q := 1) (r := 1)
      (P := ExtD.parents3_0) (d := 100000) (Z := z_k09_n03_005) (D := D_k09_n03_005)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k09_n03_005 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 726037836530161145259130984094225711616000000000000000) (A := fun i => ExtD.bitHeight 9 23 1 1 100000 (z_k09_n03_005 i)) (Z := z_k09_n03_005) (D := D_k09_n03_005) (t := plan_k09_n03_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n03_005 htracks
  exact hp.trans (price_k09_n03_005 hdet)

#print axioms rows_k09_n03_005

#print axioms normalized_k09_n03_005

#print axioms height_k09_n03_005

#print axioms evaluate_k09_n03_005

#print axioms chopped_k09_n03_005

#print axioms price_k09_n03_005

#print axioms sheet_k09_n03_005

def z_k09_n03_006 : intRows 3 := ![![944,2653,2653],![1300,2475,2475],![1300,2297,2653]]

def a_k09_n03_006 : digs 3 := ![-10542330000000,-7049970000000,-7049970000000]

def plan_k09_n03_006 : MidPlan 3 5 := (.node 0 2 (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k09_n03_006 : ∀ i, ∑ j, z_k09_n03_006 i j = 6250 := by
  decide +kernel

theorem normalized_k09_n03_006 : normalized (scaleRows 6250 z_k09_n03_006) :=
  normalized_of_rows (by decide) rows_k09_n03_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k09_n03_006 : a_k09_n03_006 = fun i => ExtD.bitHeight 9 23 1 1 6250 (z_k09_n03_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k09_n03_006 : wideNumer (10^18) plan_k09_n03_006 6250 z_k09_n03_006 a_k09_n03_006 = some 5581200111031689535284544746453591705600000000000000 := by
  decide +kernel

theorem chopped_k09_n03_006 : Chopped (scaleRows 6250 z_k09_n03_006) (scaleVec 37500000000000 (fun i => ExtD.bitHeight 9 23 1 1 6250 (z_k09_n03_006 i))) ((5581200111031689535284544746453591705600000000000000:ℝ) / treeDenom 3 5 (10^18) 37500000000000) := by
  rw [←height_k09_n03_006]
  exact run_wide (by decide) (by decide) evaluate_k09_n03_006

theorem price_k09_n03_006 (hdet : (fullMatrix (scaleRows 6250 z_k09_n03_006)).det = (-396050000:ℤ) / (6250^3:ℤ)) :
    jac (scaleRows 6250 z_k09_n03_006) * (normVol 2 * ((5581200111031689535284544746453591705600000000000000:ℝ) / treeDenom 3 5 (10^18) 37500000000000)) ≤
      (163735874369:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k09_n03_006 hdet (by decide +kernel)

theorem sheet_k09_n03_006 (hf : FiniteKK 9 2) {D_k09_n03_006 : Set (cube 2)} (hmeas : MeasurableSet D_k09_n03_006)
    (hasc : D_k09_n03_006 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k09_n03_006, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 9) (finish x) 1 ∧ readsCut 9 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 6250 z_k09_n03_006)).det = (-396050000:ℤ) / (6250^3:ℤ)) :
    sheet 9 (shell (scaleRows 6250 z_k09_n03_006) ∩ D_k09_n03_006) ≤ (163735874369:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k09_n03_006 6250 z_k09_n03_006 (fun i => ExtD.bitHeight 9 23 1 1 6250 (z_k09_n03_006 i)) = some 5581200111031689535284544746453591705600000000000000 := by
    rw [←height_k09_n03_006]
    exact evaluate_k09_n03_006
  have htracks : tracks 9 D_k09_n03_006 (scaleRows 6250 z_k09_n03_006) (scaleVec 37500000000000 (fun i => ExtD.bitHeight 9 23 1 1 6250 (z_k09_n03_006 i))) := by
    exact ExtD.family3_tracks (k := 9) (T := 23) (q := 1) (r := 1)
      (P := ExtD.parents3_0) (d := 6250) (Z := z_k09_n03_006) (D := D_k09_n03_006)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k09_n03_006 hasc hgeom
  have hp := price_wide (k := 9) (P := (10^18 : ℤ)) (d := 6250) (e := 37500000000000)
    (c := 5581200111031689535284544746453591705600000000000000) (A := fun i => ExtD.bitHeight 9 23 1 1 6250 (z_k09_n03_006 i)) (Z := z_k09_n03_006) (D := D_k09_n03_006) (t := plan_k09_n03_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k09_n03_006 htracks
  exact hp.trans (price_k09_n03_006 hdet)

#print axioms rows_k09_n03_006

#print axioms normalized_k09_n03_006

#print axioms height_k09_n03_006

#print axioms evaluate_k09_n03_006

#print axioms chopped_k09_n03_006

#print axioms price_k09_n03_006

#print axioms sheet_k09_n03_006

set_option maxRecDepth 16384 in
theorem units_k09_n03 : (1347297695708+4841248107183+9882596867+5254293714+13503545499+12416079449+163735874369) = rate 9 1 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k09_n03
    (hdet_k09_n03_000 : (fullMatrix (scaleRows 37500 z_k09_n03_000)).det = (-51526350000:ℤ) / (37500^3:ℤ))
    (hdet_k09_n03_001 : (fullMatrix (scaleRows 75000 z_k09_n03_001)).det = (1496171250000:ℤ) / (75000^3:ℤ))
    (hdet_k09_n03_002 : (fullMatrix (scaleRows 100000 z_k09_n03_002)).det = (1981474200000:ℤ) / (100000^3:ℤ))
    (hdet_k09_n03_003 : (fullMatrix (scaleRows 100000 z_k09_n03_003)).det = (-3814020000000:ℤ) / (100000^3:ℤ))
    (hdet_k09_n03_004 : (fullMatrix (scaleRows 100000 z_k09_n03_004)).det = (-278205000000:ℤ) / (100000^3:ℤ))
    (hdet_k09_n03_005 : (fullMatrix (scaleRows 100000 z_k09_n03_005)).det = (242080000000:ℤ) / (100000^3:ℤ))
    (hdet_k09_n03_006 : (fullMatrix (scaleRows 6250 z_k09_n03_006)).det = (-396050000:ℤ) / (6250^3:ℤ)) :
    (jac (scaleRows 37500 z_k09_n03_000) * (normVol 2 * ((2744885343218474795889110684073753452544000000000000000:ℝ) / treeDenom 3 5 (10^18) 225000000000000))+jac (scaleRows 75000 z_k09_n03_001) * (normVol 2 * ((10869661852936431288547222000238422450176000000000000000:ℝ) / treeDenom 3 5 (10^18) 450000000000000))+jac (scaleRows 100000 z_k09_n03_002) * (normVol 2 * ((70601892032510125255694090433082226112000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000))+jac (scaleRows 100000 z_k09_n03_003) * (normVol 2 * ((19501367283122074322532321614161550284800000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000))+jac (scaleRows 100000 z_k09_n03_004) * (normVol 2 * ((687094643470346372737578509645834883168000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000))+jac (scaleRows 100000 z_k09_n03_005) * (normVol 2 * ((726037836530161145259130984094225711616000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000))+jac (scaleRows 6250 z_k09_n03_006) * (normVol 2 * ((5581200111031689535284544746453591705600000000000000:ℝ) / treeDenom 3 5 (10^18) 37500000000000))) ≤ (rate 9 1:ℝ) / 10^14 := by
  calc
    _ ≤ ((1347297695708:ℝ) / 10^14+(4841248107183:ℝ) / 10^14+(9882596867:ℝ) / 10^14+(5254293714:ℝ) / 10^14+(13503545499:ℝ) / 10^14+(12416079449:ℝ) / 10^14+(163735874369:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k09_n03_000 hdet_k09_n03_000) (price_k09_n03_001 hdet_k09_n03_001)) (price_k09_n03_002 hdet_k09_n03_002)) (price_k09_n03_003 hdet_k09_n03_003)) (price_k09_n03_004 hdet_k09_n03_004)) (price_k09_n03_005 hdet_k09_n03_005)) (price_k09_n03_006 hdet_k09_n03_006)
    _ = _ := by rw [←units_k09_n03]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k09_n03

#print axioms price_group_k09_n03

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k09_n03
    (hf : FiniteKK 9 2)
    {D_k09_n03_000 : Set (cube 2)}
    (hmeas_k09_n03_000 : MeasurableSet D_k09_n03_000)
    (hasc_k09_n03_000 : D_k09_n03_000 ⊆ ascending 2)
    (hgeom_k09_n03_000 : ∀ x ∈ D_k09_n03_000, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 9) (finish x) 0 ∧ readsCut 9 (finish x) (ExtD.rankFlag 3 0))
    (hdet_k09_n03_000 : (fullMatrix (scaleRows 37500 z_k09_n03_000)).det = (-51526350000:ℤ) / (37500^3:ℤ))
    {D_k09_n03_001 : Set (cube 2)}
    (hmeas_k09_n03_001 : MeasurableSet D_k09_n03_001)
    (hasc_k09_n03_001 : D_k09_n03_001 ⊆ ascending 2)
    (hgeom_k09_n03_001 : ∀ x ∈ D_k09_n03_001, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 9) (finish x) 0 ∧ readsCut 9 (finish x) (ExtD.rankFlag 3 0))
    (hdet_k09_n03_001 : (fullMatrix (scaleRows 75000 z_k09_n03_001)).det = (1496171250000:ℤ) / (75000^3:ℤ))
    {D_k09_n03_002 : Set (cube 2)}
    (hmeas_k09_n03_002 : MeasurableSet D_k09_n03_002)
    (hasc_k09_n03_002 : D_k09_n03_002 ⊆ ascending 2)
    (hgeom_k09_n03_002 : ∀ x ∈ D_k09_n03_002, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 9) (finish x) 0 ∧ readsCut 9 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k09_n03_002 : (fullMatrix (scaleRows 100000 z_k09_n03_002)).det = (1981474200000:ℤ) / (100000^3:ℤ))
    {D_k09_n03_003 : Set (cube 2)}
    (hmeas_k09_n03_003 : MeasurableSet D_k09_n03_003)
    (hasc_k09_n03_003 : D_k09_n03_003 ⊆ ascending 2)
    (hgeom_k09_n03_003 : ∀ x ∈ D_k09_n03_003, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 9) (finish x) 0 ∧ readsCut 9 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k09_n03_003 : (fullMatrix (scaleRows 100000 z_k09_n03_003)).det = (-3814020000000:ℤ) / (100000^3:ℤ))
    {D_k09_n03_004 : Set (cube 2)}
    (hmeas_k09_n03_004 : MeasurableSet D_k09_n03_004)
    (hasc_k09_n03_004 : D_k09_n03_004 ⊆ ascending 2)
    (hgeom_k09_n03_004 : ∀ x ∈ D_k09_n03_004, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 9) (finish x) 1 ∧ readsCut 9 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k09_n03_004 : (fullMatrix (scaleRows 100000 z_k09_n03_004)).det = (-278205000000:ℤ) / (100000^3:ℤ))
    {D_k09_n03_005 : Set (cube 2)}
    (hmeas_k09_n03_005 : MeasurableSet D_k09_n03_005)
    (hasc_k09_n03_005 : D_k09_n03_005 ⊆ ascending 2)
    (hgeom_k09_n03_005 : ∀ x ∈ D_k09_n03_005, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 9) (finish x) 1 ∧ readsCut 9 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k09_n03_005 : (fullMatrix (scaleRows 100000 z_k09_n03_005)).det = (242080000000:ℤ) / (100000^3:ℤ))
    {D_k09_n03_006 : Set (cube 2)}
    (hmeas_k09_n03_006 : MeasurableSet D_k09_n03_006)
    (hasc_k09_n03_006 : D_k09_n03_006 ⊆ ascending 2)
    (hgeom_k09_n03_006 : ∀ x ∈ D_k09_n03_006, densityKK 9 x ≠ 0 → ExtD.holds 9 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 9) (finish x) 1 ∧ readsCut 9 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k09_n03_006 : (fullMatrix (scaleRows 6250 z_k09_n03_006)).det = (-396050000:ℤ) / (6250^3:ℤ)) :
    (sheet 9 (shell (scaleRows 37500 z_k09_n03_000) ∩ D_k09_n03_000)+sheet 9 (shell (scaleRows 75000 z_k09_n03_001) ∩ D_k09_n03_001)+sheet 9 (shell (scaleRows 100000 z_k09_n03_002) ∩ D_k09_n03_002)+sheet 9 (shell (scaleRows 100000 z_k09_n03_003) ∩ D_k09_n03_003)+sheet 9 (shell (scaleRows 100000 z_k09_n03_004) ∩ D_k09_n03_004)+sheet 9 (shell (scaleRows 100000 z_k09_n03_005) ∩ D_k09_n03_005)+sheet 9 (shell (scaleRows 6250 z_k09_n03_006) ∩ D_k09_n03_006)) ≤ (rate 9 1:ℝ) / 10^14 := by
  calc
    _ ≤ ((1347297695708:ℝ) / 10^14+(4841248107183:ℝ) / 10^14+(9882596867:ℝ) / 10^14+(5254293714:ℝ) / 10^14+(13503545499:ℝ) / 10^14+(12416079449:ℝ) / 10^14+(163735874369:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k09_n03_000 hf hmeas_k09_n03_000 hasc_k09_n03_000 hgeom_k09_n03_000 hdet_k09_n03_000) (sheet_k09_n03_001 hf hmeas_k09_n03_001 hasc_k09_n03_001 hgeom_k09_n03_001 hdet_k09_n03_001)) (sheet_k09_n03_002 hf hmeas_k09_n03_002 hasc_k09_n03_002 hgeom_k09_n03_002 hdet_k09_n03_002)) (sheet_k09_n03_003 hf hmeas_k09_n03_003 hasc_k09_n03_003 hgeom_k09_n03_003 hdet_k09_n03_003)) (sheet_k09_n03_004 hf hmeas_k09_n03_004 hasc_k09_n03_004 hgeom_k09_n03_004 hdet_k09_n03_004)) (sheet_k09_n03_005 hf hmeas_k09_n03_005 hasc_k09_n03_005 hgeom_k09_n03_005 hdet_k09_n03_005)) (sheet_k09_n03_006 hf hmeas_k09_n03_006 hasc_k09_n03_006 hgeom_k09_n03_006 hdet_k09_n03_006)
    _ = _ := by rw [←units_k09_n03]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k09_n03

end
end PrimeGap37.ExtM

import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k15_n03_000 : intRows 3 := ![![100000,100000,100000],![83907,83907,132186],![62400,105414,132186]]

def a_k15_n03_000 : digs 3 := ![-1211400000000000,-1211400000000000,-1211400000000000]

def plan_k15_n03_000 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k15_n03_000 : ∀ i, ∑ j, z_k15_n03_000 i j = 300000 := by
  decide +kernel

theorem normalized_k15_n03_000 : normalized (scaleRows 300000 z_k15_n03_000) :=
  normalized_of_rows (by decide) rows_k15_n03_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n03_000 : a_k15_n03_000 = fun i => ExtD.bitHeight 15 23 0 0 300000 (z_k15_n03_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n03_000 : wideNumer (10^18) plan_k15_n03_000 300000 z_k15_n03_000 a_k15_n03_000 = some 81717347712822830860334903724441600000000000000000000000 := by
  decide +kernel

theorem chopped_k15_n03_000 : Chopped (scaleRows 300000 z_k15_n03_000) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 15 23 0 0 300000 (z_k15_n03_000 i))) ((81717347712822830860334903724441600000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 1800000000000000) := by
  rw [←height_k15_n03_000]
  exact run_wide (by decide) (by decide) evaluate_k15_n03_000

theorem price_k15_n03_000 (hdet : (fullMatrix (scaleRows 300000 z_k15_n03_000)).det = (-207667290600000:ℤ) / (300000^3:ℤ)) :
    jac (scaleRows 300000 z_k15_n03_000) * (normVol 2 * ((81717347712822830860334903724441600000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 1800000000000000)) ≤
      (4933355405709:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n03_000 hdet (by decide +kernel)

theorem sheet_k15_n03_000 (hf : FiniteKK 15 2) {D_k15_n03_000 : Set (cube 2)} (hmeas : MeasurableSet D_k15_n03_000)
    (hasc : D_k15_n03_000 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k15_n03_000, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 3 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k15_n03_000)).det = (-207667290600000:ℤ) / (300000^3:ℤ)) :
    sheet 15 (shell (scaleRows 300000 z_k15_n03_000) ∩ D_k15_n03_000) ≤ (4933355405709:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n03_000 300000 z_k15_n03_000 (fun i => ExtD.bitHeight 15 23 0 0 300000 (z_k15_n03_000 i)) = some 81717347712822830860334903724441600000000000000000000000 := by
    rw [←height_k15_n03_000]
    exact evaluate_k15_n03_000
  have htracks : tracks 15 D_k15_n03_000 (scaleRows 300000 z_k15_n03_000) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 15 23 0 0 300000 (z_k15_n03_000 i))) := by
    exact ExtD.family3_tracks (k := 15) (T := 23) (q := 0) (r := 0)
      (P := ExtD.parents3_0) (d := 300000) (Z := z_k15_n03_000) (D := D_k15_n03_000)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k15_n03_000 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 81717347712822830860334903724441600000000000000000000000) (A := fun i => ExtD.bitHeight 15 23 0 0 300000 (z_k15_n03_000 i)) (Z := z_k15_n03_000) (D := D_k15_n03_000) (t := plan_k15_n03_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n03_000 htracks
  exact hp.trans (price_k15_n03_000 hdet)

#print axioms rows_k15_n03_000

#print axioms normalized_k15_n03_000

#print axioms height_k15_n03_000

#print axioms evaluate_k15_n03_000

#print axioms chopped_k15_n03_000

#print axioms price_k15_n03_000

#print axioms sheet_k15_n03_000

def z_k15_n03_001 : intRows 3 := ![![50000,50000,50000],![31200,59400,59400],![31200,52707,66093]]

def a_k15_n03_001 : digs 3 := ![-605700000000000,-605700000000000,-605700000000000]

def plan_k15_n03_001 : MidPlan 3 5 := (.node 0 2 (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k15_n03_001 : ∀ i, ∑ j, z_k15_n03_001 i j = 150000 := by
  decide +kernel

theorem normalized_k15_n03_001 : normalized (scaleRows 150000 z_k15_n03_001) :=
  normalized_of_rows (by decide) rows_k15_n03_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n03_001 : a_k15_n03_001 = fun i => ExtD.bitHeight 15 23 0 0 150000 (z_k15_n03_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n03_001 : wideNumer (10^18) plan_k15_n03_001 150000 z_k15_n03_001 a_k15_n03_001 = some 20772372575669117378034602529792000000000000000000000000 := by
  decide +kernel

theorem chopped_k15_n03_001 : Chopped (scaleRows 150000 z_k15_n03_001) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 15 23 0 0 150000 (z_k15_n03_001 i))) ((20772372575669117378034602529792000000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 900000000000000) := by
  rw [←height_k15_n03_001]
  exact run_wide (by decide) (by decide) evaluate_k15_n03_001

theorem price_k15_n03_001 (hdet : (fullMatrix (scaleRows 150000 z_k15_n03_001)).det = (18874260000000:ℤ) / (150000^3:ℤ)) :
    jac (scaleRows 150000 z_k15_n03_001) * (normVol 2 * ((20772372575669117378034602529792000000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 900000000000000)) ≤
      (3647254424617:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n03_001 hdet (by decide +kernel)

theorem sheet_k15_n03_001 (hf : FiniteKK 15 2) {D_k15_n03_001 : Set (cube 2)} (hmeas : MeasurableSet D_k15_n03_001)
    (hasc : D_k15_n03_001 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k15_n03_001, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 3 0))
    (hdet : (fullMatrix (scaleRows 150000 z_k15_n03_001)).det = (18874260000000:ℤ) / (150000^3:ℤ)) :
    sheet 15 (shell (scaleRows 150000 z_k15_n03_001) ∩ D_k15_n03_001) ≤ (3647254424617:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n03_001 150000 z_k15_n03_001 (fun i => ExtD.bitHeight 15 23 0 0 150000 (z_k15_n03_001 i)) = some 20772372575669117378034602529792000000000000000000000000 := by
    rw [←height_k15_n03_001]
    exact evaluate_k15_n03_001
  have htracks : tracks 15 D_k15_n03_001 (scaleRows 150000 z_k15_n03_001) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 15 23 0 0 150000 (z_k15_n03_001 i))) := by
    exact ExtD.family3_tracks (k := 15) (T := 23) (q := 0) (r := 0)
      (P := ExtD.parents3_0) (d := 150000) (Z := z_k15_n03_001) (D := D_k15_n03_001)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k15_n03_001 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 20772372575669117378034602529792000000000000000000000000) (A := fun i => ExtD.bitHeight 15 23 0 0 150000 (z_k15_n03_001 i)) (Z := z_k15_n03_001) (D := D_k15_n03_001) (t := plan_k15_n03_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n03_001 htracks
  exact hp.trans (price_k15_n03_001 hdet)

#print axioms rows_k15_n03_001

#print axioms normalized_k15_n03_001

#print axioms height_k15_n03_001

#print axioms evaluate_k15_n03_001

#print axioms chopped_k15_n03_001

#print axioms price_k15_n03_001

#print axioms sheet_k15_n03_001

def z_k15_n03_002 : intRows 3 := ![![9318,20341,20341],![9318,18651,22031],![10400,17569,22031]]

def a_k15_n03_002 : digs 3 := ![-201900000000000,-201900000000000,-201900000000000]

def plan_k15_n03_002 : MidPlan 3 5 := (.node 0 2 (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))) (.node 0 1 (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 0 1 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k15_n03_002 : ∀ i, ∑ j, z_k15_n03_002 i j = 50000 := by
  decide +kernel

theorem normalized_k15_n03_002 : normalized (scaleRows 50000 z_k15_n03_002) :=
  normalized_of_rows (by decide) rows_k15_n03_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n03_002 : a_k15_n03_002 = fun i => ExtD.bitHeight 15 23 0 0 50000 (z_k15_n03_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n03_002 : wideNumer (10^18) plan_k15_n03_002 50000 z_k15_n03_002 a_k15_n03_002 = some 2963754499949671428944771053363200000000000000000000000 := by
  decide +kernel

theorem chopped_k15_n03_002 : Chopped (scaleRows 50000 z_k15_n03_002) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 23 0 0 50000 (z_k15_n03_002 i))) ((2963754499949671428944771053363200000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000) := by
  rw [←height_k15_n03_002]
  exact run_wide (by decide) (by decide) evaluate_k15_n03_002

theorem price_k15_n03_002 (hdet : (fullMatrix (scaleRows 50000 z_k15_n03_002)).det = (91429000000:ℤ) / (50000^3:ℤ)) :
    jac (scaleRows 50000 z_k15_n03_002) * (normVol 2 * ((2963754499949671428944771053363200000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000)) ≤
      (612551337746:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n03_002 hdet (by decide +kernel)

theorem sheet_k15_n03_002 (hf : FiniteKK 15 2) {D_k15_n03_002 : Set (cube 2)} (hmeas : MeasurableSet D_k15_n03_002)
    (hasc : D_k15_n03_002 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k15_n03_002, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 3 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k15_n03_002)).det = (91429000000:ℤ) / (50000^3:ℤ)) :
    sheet 15 (shell (scaleRows 50000 z_k15_n03_002) ∩ D_k15_n03_002) ≤ (612551337746:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n03_002 50000 z_k15_n03_002 (fun i => ExtD.bitHeight 15 23 0 0 50000 (z_k15_n03_002 i)) = some 2963754499949671428944771053363200000000000000000000000 := by
    rw [←height_k15_n03_002]
    exact evaluate_k15_n03_002
  have htracks : tracks 15 D_k15_n03_002 (scaleRows 50000 z_k15_n03_002) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 23 0 0 50000 (z_k15_n03_002 i))) := by
    exact ExtD.family3_tracks (k := 15) (T := 23) (q := 0) (r := 0)
      (P := ExtD.parents3_0) (d := 50000) (Z := z_k15_n03_002) (D := D_k15_n03_002)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k15_n03_002 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 2963754499949671428944771053363200000000000000000000000) (A := fun i => ExtD.bitHeight 15 23 0 0 50000 (z_k15_n03_002 i)) (Z := z_k15_n03_002) (D := D_k15_n03_002) (t := plan_k15_n03_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n03_002 htracks
  exact hp.trans (price_k15_n03_002 hdet)

#print axioms rows_k15_n03_002

#print axioms normalized_k15_n03_002

#print axioms height_k15_n03_002

#print axioms evaluate_k15_n03_002

#print axioms chopped_k15_n03_002

#print axioms price_k15_n03_002

#print axioms sheet_k15_n03_002

def z_k15_n03_003 : intRows 3 := ![![9318,20341,20341],![10400,19800,19800],![10400,17569,22031]]

def a_k15_n03_003 : digs 3 := ![-201900000000000,-201900000000000,-201900000000000]

def plan_k15_n03_003 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))))

theorem rows_k15_n03_003 : ∀ i, ∑ j, z_k15_n03_003 i j = 50000 := by
  decide +kernel

theorem normalized_k15_n03_003 : normalized (scaleRows 50000 z_k15_n03_003) :=
  normalized_of_rows (by decide) rows_k15_n03_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n03_003 : a_k15_n03_003 = fun i => ExtD.bitHeight 15 23 0 0 50000 (z_k15_n03_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n03_003 : wideNumer (10^18) plan_k15_n03_003 50000 z_k15_n03_003 a_k15_n03_003 = some 2697123593516258568370739589734400000000000000000000000 := by
  decide +kernel

theorem chopped_k15_n03_003 : Chopped (scaleRows 50000 z_k15_n03_003) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 23 0 0 50000 (z_k15_n03_003 i))) ((2697123593516258568370739589734400000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000) := by
  rw [←height_k15_n03_003]
  exact run_wide (by decide) (by decide) evaluate_k15_n03_003

theorem price_k15_n03_003 (hdet : (fullMatrix (scaleRows 50000 z_k15_n03_003)).det = (-120697100000:ℤ) / (50000^3:ℤ)) :
    jac (scaleRows 50000 z_k15_n03_003) * (normVol 2 * ((2697123593516258568370739589734400000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000)) ≤
      (735891827798:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n03_003 hdet (by decide +kernel)

theorem sheet_k15_n03_003 (hf : FiniteKK 15 2) {D_k15_n03_003 : Set (cube 2)} (hmeas : MeasurableSet D_k15_n03_003)
    (hasc : D_k15_n03_003 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k15_n03_003, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 3 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k15_n03_003)).det = (-120697100000:ℤ) / (50000^3:ℤ)) :
    sheet 15 (shell (scaleRows 50000 z_k15_n03_003) ∩ D_k15_n03_003) ≤ (735891827798:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n03_003 50000 z_k15_n03_003 (fun i => ExtD.bitHeight 15 23 0 0 50000 (z_k15_n03_003 i)) = some 2697123593516258568370739589734400000000000000000000000 := by
    rw [←height_k15_n03_003]
    exact evaluate_k15_n03_003
  have htracks : tracks 15 D_k15_n03_003 (scaleRows 50000 z_k15_n03_003) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 23 0 0 50000 (z_k15_n03_003 i))) := by
    exact ExtD.family3_tracks (k := 15) (T := 23) (q := 0) (r := 0)
      (P := ExtD.parents3_0) (d := 50000) (Z := z_k15_n03_003) (D := D_k15_n03_003)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k15_n03_003 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 2697123593516258568370739589734400000000000000000000000) (A := fun i => ExtD.bitHeight 15 23 0 0 50000 (z_k15_n03_003 i)) (Z := z_k15_n03_003) (D := D_k15_n03_003) (t := plan_k15_n03_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n03_003 htracks
  exact hp.trans (price_k15_n03_003 hdet)

#print axioms rows_k15_n03_003

#print axioms normalized_k15_n03_003

#print axioms height_k15_n03_003

#print axioms evaluate_k15_n03_003

#print axioms chopped_k15_n03_003

#print axioms price_k15_n03_003

#print axioms sheet_k15_n03_003

def z_k15_n03_004 : intRows 3 := ![![5938,22031,22031],![9318,20341,20341],![9318,18651,22031]]

def a_k15_n03_004 : digs 3 := ![-73500000000000,-73500000000000,-73500000000000]

def plan_k15_n03_004 : MidPlan 3 5 := (.node 0 2 (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k15_n03_004 : ∀ i, ∑ j, z_k15_n03_004 i j = 50000 := by
  decide +kernel

theorem normalized_k15_n03_004 : normalized (scaleRows 50000 z_k15_n03_004) :=
  normalized_of_rows (by decide) rows_k15_n03_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n03_004 : a_k15_n03_004 = fun i => ExtD.bitHeight 15 23 1 0 50000 (z_k15_n03_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n03_004 : wideNumer (10^18) plan_k15_n03_004 50000 z_k15_n03_004 a_k15_n03_004 = some 630981378693797994577785692160000000000000000000000000 := by
  decide +kernel

theorem chopped_k15_n03_004 : Chopped (scaleRows 50000 z_k15_n03_004) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 23 1 0 50000 (z_k15_n03_004 i))) ((630981378693797994577785692160000000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000) := by
  rw [←height_k15_n03_004]
  exact run_wide (by decide) (by decide) evaluate_k15_n03_004

theorem price_k15_n03_004 (hdet : (fullMatrix (scaleRows 50000 z_k15_n03_004)).det = (-285610000000:ℤ) / (50000^3:ℤ)) :
    jac (scaleRows 50000 z_k15_n03_004) * (normVol 2 * ((630981378693797994577785692160000000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000)) ≤
      (407386139072:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n03_004 hdet (by decide +kernel)

theorem sheet_k15_n03_004 (hf : FiniteKK 15 2) {D_k15_n03_004 : Set (cube 2)} (hmeas : MeasurableSet D_k15_n03_004)
    (hasc : D_k15_n03_004 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k15_n03_004, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 3 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k15_n03_004)).det = (-285610000000:ℤ) / (50000^3:ℤ)) :
    sheet 15 (shell (scaleRows 50000 z_k15_n03_004) ∩ D_k15_n03_004) ≤ (407386139072:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n03_004 50000 z_k15_n03_004 (fun i => ExtD.bitHeight 15 23 1 0 50000 (z_k15_n03_004 i)) = some 630981378693797994577785692160000000000000000000000000 := by
    rw [←height_k15_n03_004]
    exact evaluate_k15_n03_004
  have htracks : tracks 15 D_k15_n03_004 (scaleRows 50000 z_k15_n03_004) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 15 23 1 0 50000 (z_k15_n03_004 i))) := by
    exact ExtD.family3_tracks (k := 15) (T := 23) (q := 1) (r := 0)
      (P := ExtD.parents3_0) (d := 50000) (Z := z_k15_n03_004) (D := D_k15_n03_004)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k15_n03_004 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 630981378693797994577785692160000000000000000000000000) (A := fun i => ExtD.bitHeight 15 23 1 0 50000 (z_k15_n03_004 i)) (Z := z_k15_n03_004) (D := D_k15_n03_004) (t := plan_k15_n03_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n03_004 htracks
  exact hp.trans (price_k15_n03_004 hdet)

#print axioms rows_k15_n03_004

#print axioms normalized_k15_n03_004

#print axioms height_k15_n03_004

#print axioms evaluate_k15_n03_004

#print axioms chopped_k15_n03_004

#print axioms price_k15_n03_004

#print axioms sheet_k15_n03_004

set_option maxRecDepth 16384 in
theorem units_k15_n03 : (4933355405709+3647254424617+612551337746+735891827798+407386139072) = rate 15 1 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k15_n03
    (hdet_k15_n03_000 : (fullMatrix (scaleRows 300000 z_k15_n03_000)).det = (-207667290600000:ℤ) / (300000^3:ℤ))
    (hdet_k15_n03_001 : (fullMatrix (scaleRows 150000 z_k15_n03_001)).det = (18874260000000:ℤ) / (150000^3:ℤ))
    (hdet_k15_n03_002 : (fullMatrix (scaleRows 50000 z_k15_n03_002)).det = (91429000000:ℤ) / (50000^3:ℤ))
    (hdet_k15_n03_003 : (fullMatrix (scaleRows 50000 z_k15_n03_003)).det = (-120697100000:ℤ) / (50000^3:ℤ))
    (hdet_k15_n03_004 : (fullMatrix (scaleRows 50000 z_k15_n03_004)).det = (-285610000000:ℤ) / (50000^3:ℤ)) :
    (jac (scaleRows 300000 z_k15_n03_000) * (normVol 2 * ((81717347712822830860334903724441600000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 1800000000000000))+jac (scaleRows 150000 z_k15_n03_001) * (normVol 2 * ((20772372575669117378034602529792000000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 900000000000000))+jac (scaleRows 50000 z_k15_n03_002) * (normVol 2 * ((2963754499949671428944771053363200000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000))+jac (scaleRows 50000 z_k15_n03_003) * (normVol 2 * ((2697123593516258568370739589734400000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000))+jac (scaleRows 50000 z_k15_n03_004) * (normVol 2 * ((630981378693797994577785692160000000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000))) ≤ (rate 15 1:ℝ) / 10^14 := by
  calc
    _ ≤ ((4933355405709:ℝ) / 10^14+(3647254424617:ℝ) / 10^14+(612551337746:ℝ) / 10^14+(735891827798:ℝ) / 10^14+(407386139072:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (price_k15_n03_000 hdet_k15_n03_000) (price_k15_n03_001 hdet_k15_n03_001)) (price_k15_n03_002 hdet_k15_n03_002)) (price_k15_n03_003 hdet_k15_n03_003)) (price_k15_n03_004 hdet_k15_n03_004)
    _ = _ := by rw [←units_k15_n03]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k15_n03

#print axioms price_group_k15_n03

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k15_n03
    (hf : FiniteKK 15 2)
    {D_k15_n03_000 : Set (cube 2)}
    (hmeas_k15_n03_000 : MeasurableSet D_k15_n03_000)
    (hasc_k15_n03_000 : D_k15_n03_000 ⊆ ascending 2)
    (hgeom_k15_n03_000 : ∀ x ∈ D_k15_n03_000, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 3 0))
    (hdet_k15_n03_000 : (fullMatrix (scaleRows 300000 z_k15_n03_000)).det = (-207667290600000:ℤ) / (300000^3:ℤ))
    {D_k15_n03_001 : Set (cube 2)}
    (hmeas_k15_n03_001 : MeasurableSet D_k15_n03_001)
    (hasc_k15_n03_001 : D_k15_n03_001 ⊆ ascending 2)
    (hgeom_k15_n03_001 : ∀ x ∈ D_k15_n03_001, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 3 0))
    (hdet_k15_n03_001 : (fullMatrix (scaleRows 150000 z_k15_n03_001)).det = (18874260000000:ℤ) / (150000^3:ℤ))
    {D_k15_n03_002 : Set (cube 2)}
    (hmeas_k15_n03_002 : MeasurableSet D_k15_n03_002)
    (hasc_k15_n03_002 : D_k15_n03_002 ⊆ ascending 2)
    (hgeom_k15_n03_002 : ∀ x ∈ D_k15_n03_002, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 3 0))
    (hdet_k15_n03_002 : (fullMatrix (scaleRows 50000 z_k15_n03_002)).det = (91429000000:ℤ) / (50000^3:ℤ))
    {D_k15_n03_003 : Set (cube 2)}
    (hmeas_k15_n03_003 : MeasurableSet D_k15_n03_003)
    (hasc_k15_n03_003 : D_k15_n03_003 ⊆ ascending 2)
    (hgeom_k15_n03_003 : ∀ x ∈ D_k15_n03_003, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 15) (finish x) 0 ∧ readsCut 15 (finish x) (ExtD.rankFlag 3 0))
    (hdet_k15_n03_003 : (fullMatrix (scaleRows 50000 z_k15_n03_003)).det = (-120697100000:ℤ) / (50000^3:ℤ))
    {D_k15_n03_004 : Set (cube 2)}
    (hmeas_k15_n03_004 : MeasurableSet D_k15_n03_004)
    (hasc_k15_n03_004 : D_k15_n03_004 ⊆ ascending 2)
    (hgeom_k15_n03_004 : ∀ x ∈ D_k15_n03_004, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 15) (finish x) 1 ∧ readsCut 15 (finish x) (ExtD.rankFlag 3 0))
    (hdet_k15_n03_004 : (fullMatrix (scaleRows 50000 z_k15_n03_004)).det = (-285610000000:ℤ) / (50000^3:ℤ)) :
    (sheet 15 (shell (scaleRows 300000 z_k15_n03_000) ∩ D_k15_n03_000)+sheet 15 (shell (scaleRows 150000 z_k15_n03_001) ∩ D_k15_n03_001)+sheet 15 (shell (scaleRows 50000 z_k15_n03_002) ∩ D_k15_n03_002)+sheet 15 (shell (scaleRows 50000 z_k15_n03_003) ∩ D_k15_n03_003)+sheet 15 (shell (scaleRows 50000 z_k15_n03_004) ∩ D_k15_n03_004)) ≤ (rate 15 1:ℝ) / 10^14 := by
  calc
    _ ≤ ((4933355405709:ℝ) / 10^14+(3647254424617:ℝ) / 10^14+(612551337746:ℝ) / 10^14+(735891827798:ℝ) / 10^14+(407386139072:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (sheet_k15_n03_000 hf hmeas_k15_n03_000 hasc_k15_n03_000 hgeom_k15_n03_000 hdet_k15_n03_000) (sheet_k15_n03_001 hf hmeas_k15_n03_001 hasc_k15_n03_001 hgeom_k15_n03_001 hdet_k15_n03_001)) (sheet_k15_n03_002 hf hmeas_k15_n03_002 hasc_k15_n03_002 hgeom_k15_n03_002 hdet_k15_n03_002)) (sheet_k15_n03_003 hf hmeas_k15_n03_003 hasc_k15_n03_003 hgeom_k15_n03_003 hdet_k15_n03_003)) (sheet_k15_n03_004 hf hmeas_k15_n03_004 hasc_k15_n03_004 hgeom_k15_n03_004 hdet_k15_n03_004)
    _ = _ := by rw [←units_k15_n03]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k15_n03

end
end PrimeGap37.ExtM

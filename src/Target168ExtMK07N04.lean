import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k07_n04_000 : intRows 4 := ![![7816,7816,13276,21092],![10010,10010,11082,18898],![7816,10010,11082,21092],![8913,8913,11082,21092]]

def a_k07_n04_000 : digs 4 := ![150985440000000,184422000000000,150985440000000,150985440000000]

def plan_k07_n04_000 : MidPlan 4 4 := (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k07_n04_000 : ∀ i, ∑ j, z_k07_n04_000 i j = 50000 := by
  decide +kernel

theorem normalized_k07_n04_000 : normalized (scaleRows 50000 z_k07_n04_000) :=
  normalized_of_rows (by decide) rows_k07_n04_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n04_000 : a_k07_n04_000 = fun i => ExtD.bitHeight 7 383 2 3 50000 (z_k07_n04_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n04_000 : wideNumer (10^18) plan_k07_n04_000 50000 z_k07_n04_000 a_k07_n04_000 = some 8324496023059069771021021182769461203558400000000000000 := by
  decide +kernel

theorem chopped_k07_n04_000 : Chopped (scaleRows 50000 z_k07_n04_000) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 7 383 2 3 50000 (z_k07_n04_000 i))) ((8324496023059069771021021182769461203558400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k07_n04_000]
  exact run_wide (by decide) (by decide) evaluate_k07_n04_000

theorem price_k07_n04_000 (hdet : (fullMatrix (scaleRows 50000 z_k07_n04_000)).det = (264027934600000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k07_n04_000) * (normVol 3 * ((8324496023059069771021021182769461203558400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (132492976681:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n04_000 hdet (by decide +kernel)

theorem sheet_k07_n04_000 (hf : FiniteKK 7 3) {D_k07_n04_000 : Set (cube 3)} (hmeas : MeasurableSet D_k07_n04_000)
    (hasc : D_k07_n04_000 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k07_n04_000, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 7) (finish x) 2 ∧ readsCut 7 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 50000 z_k07_n04_000)).det = (264027934600000:ℤ) / (50000^4:ℤ)) :
    sheet 7 (shell (scaleRows 50000 z_k07_n04_000) ∩ D_k07_n04_000) ≤ (132492976681:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n04_000 50000 z_k07_n04_000 (fun i => ExtD.bitHeight 7 383 2 3 50000 (z_k07_n04_000 i)) = some 8324496023059069771021021182769461203558400000000000000 := by
    rw [←height_k07_n04_000]
    exact evaluate_k07_n04_000
  have htracks : tracks 7 D_k07_n04_000 (scaleRows 50000 z_k07_n04_000) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 7 383 2 3 50000 (z_k07_n04_000 i))) := by
    exact ExtD.family4_tracks (k := 7) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k07_n04_000) (D := D_k07_n04_000)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k07_n04_000 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 8324496023059069771021021182769461203558400000000000000) (A := fun i => ExtD.bitHeight 7 383 2 3 50000 (z_k07_n04_000 i)) (Z := z_k07_n04_000) (D := D_k07_n04_000) (t := plan_k07_n04_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n04_000 htracks
  exact hp.trans (price_k07_n04_000 hdet)

#print axioms rows_k07_n04_000

#print axioms normalized_k07_n04_000

#print axioms height_k07_n04_000

#print axioms evaluate_k07_n04_000

#print axioms chopped_k07_n04_000

#print axioms price_k07_n04_000

#print axioms sheet_k07_n04_000

def z_k07_n04_001 : intRows 4 := ![![5273,5273,5273,9181],![5200,5273,5273,9254],![5200,5200,5200,9400],![5200,5200,5346,9254]]

def a_k07_n04_001 : digs 4 := ![93445320000000,92332800000000,90107760000000,92332800000000]

def plan_k07_n04_001 : MidPlan 4 4 := (.node 0 2 (.node 2 3 (.node 0 3 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 0 3 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k07_n04_001 : ∀ i, ∑ j, z_k07_n04_001 i j = 25000 := by
  decide +kernel

theorem normalized_k07_n04_001 : normalized (scaleRows 25000 z_k07_n04_001) :=
  normalized_of_rows (by decide) rows_k07_n04_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n04_001 : a_k07_n04_001 = fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n04_001 : wideNumer (10^18) plan_k07_n04_001 25000 z_k07_n04_001 a_k07_n04_001 = some 1217879637476562590434461533134444696473600000000000000 := by
  decide +kernel

theorem chopped_k07_n04_001 : Chopped (scaleRows 25000 z_k07_n04_001) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_001 i))) ((1217879637476562590434461533134444696473600000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000) := by
  rw [←height_k07_n04_001]
  exact run_wide (by decide) (by decide) evaluate_k07_n04_001

theorem price_k07_n04_001 (hdet : (fullMatrix (scaleRows 25000 z_k07_n04_001)).det = (-19450850000:ℤ) / (25000^4:ℤ)) :
    jac (scaleRows 25000 z_k07_n04_001) * (normVol 3 * ((1217879637476562590434461533134444696473600000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000)) ≤
      (91391953:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n04_001 hdet (by decide +kernel)

theorem sheet_k07_n04_001 (hf : FiniteKK 7 3) {D_k07_n04_001 : Set (cube 3)} (hmeas : MeasurableSet D_k07_n04_001)
    (hasc : D_k07_n04_001 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k07_n04_001, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 7) (finish x) 3 ∧ readsCut 7 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 25000 z_k07_n04_001)).det = (-19450850000:ℤ) / (25000^4:ℤ)) :
    sheet 7 (shell (scaleRows 25000 z_k07_n04_001) ∩ D_k07_n04_001) ≤ (91391953:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n04_001 25000 z_k07_n04_001 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_001 i)) = some 1217879637476562590434461533134444696473600000000000000 := by
    rw [←height_k07_n04_001]
    exact evaluate_k07_n04_001
  have htracks : tracks 7 D_k07_n04_001 (scaleRows 25000 z_k07_n04_001) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_001 i))) := by
    exact ExtD.family4_tracks (k := 7) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 25000) (Z := z_k07_n04_001) (D := D_k07_n04_001)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k07_n04_001 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 25000) (e := 150000000000000)
    (c := 1217879637476562590434461533134444696473600000000000000) (A := fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_001 i)) (Z := z_k07_n04_001) (D := D_k07_n04_001) (t := plan_k07_n04_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n04_001 htracks
  exact hp.trans (price_k07_n04_001 hdet)

#print axioms rows_k07_n04_001

#print axioms normalized_k07_n04_001

#print axioms height_k07_n04_001

#print axioms evaluate_k07_n04_001

#print axioms chopped_k07_n04_001

#print axioms price_k07_n04_001

#print axioms sheet_k07_n04_001

def z_k07_n04_002 : intRows 4 := ![![3908,5273,5273,10546],![5200,5273,5273,9254],![5200,5200,5200,9400],![5200,5200,5346,9254]]

def a_k07_n04_002 : digs 4 := ![72642720000000,92332800000000,90107760000000,92332800000000]

def plan_k07_n04_002 : MidPlan 4 4 := (.node 0 3 (.node 0 1 (.node 0 3 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 0 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k07_n04_002 : ∀ i, ∑ j, z_k07_n04_002 i j = 25000 := by
  decide +kernel

theorem normalized_k07_n04_002 : normalized (scaleRows 25000 z_k07_n04_002) :=
  normalized_of_rows (by decide) rows_k07_n04_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n04_002 : a_k07_n04_002 = fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n04_002 : wideNumer (10^18) plan_k07_n04_002 25000 z_k07_n04_002 a_k07_n04_002 = some 1281566868094226759777823102178297325414400000000000000 := by
  decide +kernel

theorem chopped_k07_n04_002 : Chopped (scaleRows 25000 z_k07_n04_002) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_002 i))) ((1281566868094226759777823102178297325414400000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000) := by
  rw [←height_k07_n04_002]
  exact run_wide (by decide) (by decide) evaluate_k07_n04_002

theorem price_k07_n04_002 (hdet : (fullMatrix (scaleRows 25000 z_k07_n04_002)).det = (344253400000:ℤ) / (25000^4:ℤ)) :
    jac (scaleRows 25000 z_k07_n04_002) * (normVol 3 * ((1281566868094226759777823102178297325414400000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000)) ≤
      (1702097808:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n04_002 hdet (by decide +kernel)

theorem sheet_k07_n04_002 (hf : FiniteKK 7 3) {D_k07_n04_002 : Set (cube 3)} (hmeas : MeasurableSet D_k07_n04_002)
    (hasc : D_k07_n04_002 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k07_n04_002, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 7) (finish x) 3 ∧ readsCut 7 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 25000 z_k07_n04_002)).det = (344253400000:ℤ) / (25000^4:ℤ)) :
    sheet 7 (shell (scaleRows 25000 z_k07_n04_002) ∩ D_k07_n04_002) ≤ (1702097808:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n04_002 25000 z_k07_n04_002 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_002 i)) = some 1281566868094226759777823102178297325414400000000000000 := by
    rw [←height_k07_n04_002]
    exact evaluate_k07_n04_002
  have htracks : tracks 7 D_k07_n04_002 (scaleRows 25000 z_k07_n04_002) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_002 i))) := by
    exact ExtD.family4_tracks (k := 7) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 25000) (Z := z_k07_n04_002) (D := D_k07_n04_002)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k07_n04_002 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 25000) (e := 150000000000000)
    (c := 1281566868094226759777823102178297325414400000000000000) (A := fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_002 i)) (Z := z_k07_n04_002) (D := D_k07_n04_002) (t := plan_k07_n04_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n04_002 htracks
  exact hp.trans (price_k07_n04_002 hdet)

#print axioms rows_k07_n04_002

#print axioms normalized_k07_n04_002

#print axioms height_k07_n04_002

#print axioms evaluate_k07_n04_002

#print axioms chopped_k07_n04_002

#print axioms price_k07_n04_002

#print axioms sheet_k07_n04_002

def z_k07_n04_003 : intRows 4 := ![![3908,5273,5273,10546],![5200,5200,5200,9400],![5200,5200,5346,9254],![3908,5200,5346,10546]]

def a_k07_n04_003 : digs 4 := ![72642720000000,90107760000000,92332800000000,72642720000000]

def plan_k07_n04_003 : MidPlan 4 4 := (.node 0 2 (.node 2 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k07_n04_003 : ∀ i, ∑ j, z_k07_n04_003 i j = 25000 := by
  decide +kernel

theorem normalized_k07_n04_003 : normalized (scaleRows 25000 z_k07_n04_003) :=
  normalized_of_rows (by decide) rows_k07_n04_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n04_003 : a_k07_n04_003 = fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n04_003 : wideNumer (10^18) plan_k07_n04_003 25000 z_k07_n04_003 a_k07_n04_003 = some 1361392241009307555906210988551599535513600000000000000 := by
  decide +kernel

theorem chopped_k07_n04_003 : Chopped (scaleRows 25000 z_k07_n04_003) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_003 i))) ((1361392241009307555906210988551599535513600000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000) := by
  rw [←height_k07_n04_003]
  exact run_wide (by decide) (by decide) evaluate_k07_n04_003

theorem price_k07_n04_003 (hdet : (fullMatrix (scaleRows 25000 z_k07_n04_003)).det = (-344253400000:ℤ) / (25000^4:ℤ)) :
    jac (scaleRows 25000 z_k07_n04_003) * (normVol 3 * ((1361392241009307555906210988551599535513600000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000)) ≤
      (1808116928:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n04_003 hdet (by decide +kernel)

theorem sheet_k07_n04_003 (hf : FiniteKK 7 3) {D_k07_n04_003 : Set (cube 3)} (hmeas : MeasurableSet D_k07_n04_003)
    (hasc : D_k07_n04_003 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k07_n04_003, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 7) (finish x) 3 ∧ readsCut 7 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 25000 z_k07_n04_003)).det = (-344253400000:ℤ) / (25000^4:ℤ)) :
    sheet 7 (shell (scaleRows 25000 z_k07_n04_003) ∩ D_k07_n04_003) ≤ (1808116928:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n04_003 25000 z_k07_n04_003 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_003 i)) = some 1361392241009307555906210988551599535513600000000000000 := by
    rw [←height_k07_n04_003]
    exact evaluate_k07_n04_003
  have htracks : tracks 7 D_k07_n04_003 (scaleRows 25000 z_k07_n04_003) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_003 i))) := by
    exact ExtD.family4_tracks (k := 7) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 25000) (Z := z_k07_n04_003) (D := D_k07_n04_003)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k07_n04_003 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 25000) (e := 150000000000000)
    (c := 1361392241009307555906210988551599535513600000000000000) (A := fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_003 i)) (Z := z_k07_n04_003) (D := D_k07_n04_003) (t := plan_k07_n04_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n04_003 htracks
  exact hp.trans (price_k07_n04_003 hdet)

#print axioms rows_k07_n04_003

#print axioms normalized_k07_n04_003

#print axioms height_k07_n04_003

#print axioms evaluate_k07_n04_003

#print axioms chopped_k07_n04_003

#print axioms price_k07_n04_003

#print axioms sheet_k07_n04_003

def z_k07_n04_004 : intRows 4 := ![![3908,5273,5273,10546],![5200,5200,5200,9400],![4054,5200,5200,10546],![3908,5200,5346,10546]]

def a_k07_n04_004 : digs 4 := ![72642720000000,90107760000000,72642720000000,72642720000000]

def plan_k07_n04_004 : MidPlan 4 4 := (.node 1 3 (.node 0 1 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 3 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 1 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k07_n04_004 : ∀ i, ∑ j, z_k07_n04_004 i j = 25000 := by
  decide +kernel

theorem normalized_k07_n04_004 : normalized (scaleRows 25000 z_k07_n04_004) :=
  normalized_of_rows (by decide) rows_k07_n04_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n04_004 : a_k07_n04_004 = fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n04_004 : wideNumer (10^18) plan_k07_n04_004 25000 z_k07_n04_004 a_k07_n04_004 = some 1417184622727829915606290762657894772467200000000000000 := by
  decide +kernel

theorem chopped_k07_n04_004 : Chopped (scaleRows 25000 z_k07_n04_004) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_004 i))) ((1417184622727829915606290762657894772467200000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000) := by
  rw [←height_k07_n04_004]
  exact run_wide (by decide) (by decide) evaluate_k07_n04_004

theorem price_k07_n04_004 (hdet : (fullMatrix (scaleRows 25000 z_k07_n04_004)).det = (305351700000:ℤ) / (25000^4:ℤ)) :
    jac (scaleRows 25000 z_k07_n04_004) * (normVol 3 * ((1417184622727829915606290762657894772467200000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000)) ≤
      (1669520578:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n04_004 hdet (by decide +kernel)

theorem sheet_k07_n04_004 (hf : FiniteKK 7 3) {D_k07_n04_004 : Set (cube 3)} (hmeas : MeasurableSet D_k07_n04_004)
    (hasc : D_k07_n04_004 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k07_n04_004, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 7) (finish x) 3 ∧ readsCut 7 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 25000 z_k07_n04_004)).det = (305351700000:ℤ) / (25000^4:ℤ)) :
    sheet 7 (shell (scaleRows 25000 z_k07_n04_004) ∩ D_k07_n04_004) ≤ (1669520578:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n04_004 25000 z_k07_n04_004 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_004 i)) = some 1417184622727829915606290762657894772467200000000000000 := by
    rw [←height_k07_n04_004]
    exact evaluate_k07_n04_004
  have htracks : tracks 7 D_k07_n04_004 (scaleRows 25000 z_k07_n04_004) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_004 i))) := by
    exact ExtD.family4_tracks (k := 7) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 25000) (Z := z_k07_n04_004) (D := D_k07_n04_004)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k07_n04_004 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 25000) (e := 150000000000000)
    (c := 1417184622727829915606290762657894772467200000000000000) (A := fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_004 i)) (Z := z_k07_n04_004) (D := D_k07_n04_004) (t := plan_k07_n04_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n04_004 htracks
  exact hp.trans (price_k07_n04_004 hdet)

#print axioms rows_k07_n04_004

#print axioms normalized_k07_n04_004

#print axioms height_k07_n04_004

#print axioms evaluate_k07_n04_004

#print axioms chopped_k07_n04_004

#print axioms price_k07_n04_004

#print axioms sheet_k07_n04_004

def z_k07_n04_005 : intRows 4 := ![![5005,5005,5541,9449],![5200,5200,5200,9400],![5200,5200,5346,9254],![3908,5200,5346,10546]]

def a_k07_n04_005 : digs 4 := ![89361000000000,90107760000000,92332800000000,72642720000000]

def plan_k07_n04_005 : MidPlan 4 4 := (.node 2 3 (.node 1 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf))) (.node 2 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 2 3 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k07_n04_005 : ∀ i, ∑ j, z_k07_n04_005 i j = 25000 := by
  decide +kernel

theorem normalized_k07_n04_005 : normalized (scaleRows 25000 z_k07_n04_005) :=
  normalized_of_rows (by decide) rows_k07_n04_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n04_005 : a_k07_n04_005 = fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n04_005 : wideNumer (10^18) plan_k07_n04_005 25000 z_k07_n04_005 a_k07_n04_005 = some 1316382403013471059050083019189580258560000000000000000 := by
  decide +kernel

theorem chopped_k07_n04_005 : Chopped (scaleRows 25000 z_k07_n04_005) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_005 i))) ((1316382403013471059050083019189580258560000000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000) := by
  rw [←height_k07_n04_005]
  exact run_wide (by decide) (by decide) evaluate_k07_n04_005

theorem price_k07_n04_005 (hdet : (fullMatrix (scaleRows 25000 z_k07_n04_005)).det = (919581000000:ℤ) / (25000^4:ℤ)) :
    jac (scaleRows 25000 z_k07_n04_005) * (normVol 3 * ((1316382403013471059050083019189580258560000000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000)) ≤
      (4670217001:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n04_005 hdet (by decide +kernel)

theorem sheet_k07_n04_005 (hf : FiniteKK 7 3) {D_k07_n04_005 : Set (cube 3)} (hmeas : MeasurableSet D_k07_n04_005)
    (hasc : D_k07_n04_005 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k07_n04_005, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 7) (finish x) 3 ∧ readsCut 7 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 25000 z_k07_n04_005)).det = (919581000000:ℤ) / (25000^4:ℤ)) :
    sheet 7 (shell (scaleRows 25000 z_k07_n04_005) ∩ D_k07_n04_005) ≤ (4670217001:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n04_005 25000 z_k07_n04_005 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_005 i)) = some 1316382403013471059050083019189580258560000000000000000 := by
    rw [←height_k07_n04_005]
    exact evaluate_k07_n04_005
  have htracks : tracks 7 D_k07_n04_005 (scaleRows 25000 z_k07_n04_005) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_005 i))) := by
    exact ExtD.family4_tracks (k := 7) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 25000) (Z := z_k07_n04_005) (D := D_k07_n04_005)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k07_n04_005 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 25000) (e := 150000000000000)
    (c := 1316382403013471059050083019189580258560000000000000000) (A := fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_005 i)) (Z := z_k07_n04_005) (D := D_k07_n04_005) (t := plan_k07_n04_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n04_005 htracks
  exact hp.trans (price_k07_n04_005 hdet)

#print axioms rows_k07_n04_005

#print axioms normalized_k07_n04_005

#print axioms height_k07_n04_005

#print axioms evaluate_k07_n04_005

#print axioms chopped_k07_n04_005

#print axioms price_k07_n04_005

#print axioms sheet_k07_n04_005

def z_k07_n04_006 : intRows 4 := ![![5005,5005,5541,9449],![5200,5200,5200,9400],![4054,5200,5200,10546],![3908,5200,5346,10546]]

def a_k07_n04_006 : digs 4 := ![89361000000000,90107760000000,72642720000000,72642720000000]

def plan_k07_n04_006 : MidPlan 4 4 := (.node 1 3 (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf))))

theorem rows_k07_n04_006 : ∀ i, ∑ j, z_k07_n04_006 i j = 25000 := by
  decide +kernel

theorem normalized_k07_n04_006 : normalized (scaleRows 25000 z_k07_n04_006) :=
  normalized_of_rows (by decide) rows_k07_n04_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n04_006 : a_k07_n04_006 = fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n04_006 : wideNumer (10^18) plan_k07_n04_006 25000 z_k07_n04_006 a_k07_n04_006 = some 1371345944458797463940900609281068593664000000000000000 := by
  decide +kernel

theorem chopped_k07_n04_006 : Chopped (scaleRows 25000 z_k07_n04_006) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_006 i))) ((1371345944458797463940900609281068593664000000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000) := by
  rw [←height_k07_n04_006]
  exact run_wide (by decide) (by decide) evaluate_k07_n04_006

theorem price_k07_n04_006 (hdet : (fullMatrix (scaleRows 25000 z_k07_n04_006)).det = (-815665500000:ℤ) / (25000^4:ℤ)) :
    jac (scaleRows 25000 z_k07_n04_006) * (normVol 3 * ((1371345944458797463940900609281068593664000000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000)) ≤
      (4315430461:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n04_006 hdet (by decide +kernel)

theorem sheet_k07_n04_006 (hf : FiniteKK 7 3) {D_k07_n04_006 : Set (cube 3)} (hmeas : MeasurableSet D_k07_n04_006)
    (hasc : D_k07_n04_006 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k07_n04_006, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 7) (finish x) 3 ∧ readsCut 7 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 25000 z_k07_n04_006)).det = (-815665500000:ℤ) / (25000^4:ℤ)) :
    sheet 7 (shell (scaleRows 25000 z_k07_n04_006) ∩ D_k07_n04_006) ≤ (4315430461:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n04_006 25000 z_k07_n04_006 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_006 i)) = some 1371345944458797463940900609281068593664000000000000000 := by
    rw [←height_k07_n04_006]
    exact evaluate_k07_n04_006
  have htracks : tracks 7 D_k07_n04_006 (scaleRows 25000 z_k07_n04_006) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_006 i))) := by
    exact ExtD.family4_tracks (k := 7) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 25000) (Z := z_k07_n04_006) (D := D_k07_n04_006)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k07_n04_006 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 25000) (e := 150000000000000)
    (c := 1371345944458797463940900609281068593664000000000000000) (A := fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_006 i)) (Z := z_k07_n04_006) (D := D_k07_n04_006) (t := plan_k07_n04_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n04_006 htracks
  exact hp.trans (price_k07_n04_006 hdet)

#print axioms rows_k07_n04_006

#print axioms normalized_k07_n04_006

#print axioms height_k07_n04_006

#print axioms evaluate_k07_n04_006

#print axioms chopped_k07_n04_006

#print axioms price_k07_n04_006

#print axioms sheet_k07_n04_006

def z_k07_n04_007 : intRows 4 := ![![5005,5005,5541,9449],![5200,5200,5200,9400],![4054,5200,5200,10546],![4627,4627,5200,10546]]

def a_k07_n04_007 : digs 4 := ![89361000000000,90107760000000,72642720000000,72642720000000]

def plan_k07_n04_007 : MidPlan 4 4 := (.node 1 2 (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 1 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf))))

theorem rows_k07_n04_007 : ∀ i, ∑ j, z_k07_n04_007 i j = 25000 := by
  decide +kernel

theorem normalized_k07_n04_007 : normalized (scaleRows 25000 z_k07_n04_007) :=
  normalized_of_rows (by decide) rows_k07_n04_007

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n04_007 : a_k07_n04_007 = fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_007 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n04_007 : wideNumer (10^18) plan_k07_n04_007 25000 z_k07_n04_007 a_k07_n04_007 = some 1343667390000948457749693900649873257062400000000000000 := by
  decide +kernel

theorem chopped_k07_n04_007 : Chopped (scaleRows 25000 z_k07_n04_007) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_007 i))) ((1343667390000948457749693900649873257062400000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000) := by
  rw [←height_k07_n04_007]
  exact run_wide (by decide) (by decide) evaluate_k07_n04_007

theorem price_k07_n04_007 (hdet : (fullMatrix (scaleRows 25000 z_k07_n04_007)).det = (5598009450000:ℤ) / (25000^4:ℤ)) :
    jac (scaleRows 25000 z_k07_n04_007) * (normVol 3 * ((1343667390000948457749693900649873257062400000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000)) ≤
      (29019532203:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n04_007 hdet (by decide +kernel)

theorem sheet_k07_n04_007 (hf : FiniteKK 7 3) {D_k07_n04_007 : Set (cube 3)} (hmeas : MeasurableSet D_k07_n04_007)
    (hasc : D_k07_n04_007 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k07_n04_007, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 7) (finish x) 3 ∧ readsCut 7 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 25000 z_k07_n04_007)).det = (5598009450000:ℤ) / (25000^4:ℤ)) :
    sheet 7 (shell (scaleRows 25000 z_k07_n04_007) ∩ D_k07_n04_007) ≤ (29019532203:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n04_007 25000 z_k07_n04_007 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_007 i)) = some 1343667390000948457749693900649873257062400000000000000 := by
    rw [←height_k07_n04_007]
    exact evaluate_k07_n04_007
  have htracks : tracks 7 D_k07_n04_007 (scaleRows 25000 z_k07_n04_007) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_007 i))) := by
    exact ExtD.family4_tracks (k := 7) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 25000) (Z := z_k07_n04_007) (D := D_k07_n04_007)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k07_n04_007 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 25000) (e := 150000000000000)
    (c := 1343667390000948457749693900649873257062400000000000000) (A := fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_007 i)) (Z := z_k07_n04_007) (D := D_k07_n04_007) (t := plan_k07_n04_007)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n04_007 htracks
  exact hp.trans (price_k07_n04_007 hdet)

#print axioms rows_k07_n04_007

#print axioms normalized_k07_n04_007

#print axioms height_k07_n04_007

#print axioms evaluate_k07_n04_007

#print axioms chopped_k07_n04_007

#print axioms price_k07_n04_007

#print axioms sheet_k07_n04_007

def z_k07_n04_008 : intRows 4 := ![![5005,5005,5541,9449],![3908,5005,5541,10546],![4054,5200,5200,10546],![3908,5200,5346,10546]]

def a_k07_n04_008 : digs 4 := ![89361000000000,72642720000000,72642720000000,72642720000000]

def plan_k07_n04_008 : MidPlan 4 4 := (.node 0 3 (.node 0 1 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 3 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k07_n04_008 : ∀ i, ∑ j, z_k07_n04_008 i j = 25000 := by
  decide +kernel

theorem normalized_k07_n04_008 : normalized (scaleRows 25000 z_k07_n04_008) :=
  normalized_of_rows (by decide) rows_k07_n04_008

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n04_008 : a_k07_n04_008 = fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_008 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n04_008 : wideNumer (10^18) plan_k07_n04_008 25000 z_k07_n04_008 a_k07_n04_008 = some 1515109182968068736268111343618583017958400000000000000 := by
  decide +kernel

theorem chopped_k07_n04_008 : Chopped (scaleRows 25000 z_k07_n04_008) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_008 i))) ((1515109182968068736268111343618583017958400000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000) := by
  rw [←height_k07_n04_008]
  exact run_wide (by decide) (by decide) evaluate_k07_n04_008

theorem price_k07_n04_008 (hdet : (fullMatrix (scaleRows 25000 z_k07_n04_008)).det = (780789750000:ℤ) / (25000^4:ℤ)) :
    jac (scaleRows 25000 z_k07_n04_008) * (normVol 3 * ((1515109182968068736268111343618583017958400000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000)) ≤
      (4563972686:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n04_008 hdet (by decide +kernel)

theorem sheet_k07_n04_008 (hf : FiniteKK 7 3) {D_k07_n04_008 : Set (cube 3)} (hmeas : MeasurableSet D_k07_n04_008)
    (hasc : D_k07_n04_008 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k07_n04_008, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 7) (finish x) 3 ∧ readsCut 7 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 25000 z_k07_n04_008)).det = (780789750000:ℤ) / (25000^4:ℤ)) :
    sheet 7 (shell (scaleRows 25000 z_k07_n04_008) ∩ D_k07_n04_008) ≤ (4563972686:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n04_008 25000 z_k07_n04_008 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_008 i)) = some 1515109182968068736268111343618583017958400000000000000 := by
    rw [←height_k07_n04_008]
    exact evaluate_k07_n04_008
  have htracks : tracks 7 D_k07_n04_008 (scaleRows 25000 z_k07_n04_008) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_008 i))) := by
    exact ExtD.family4_tracks (k := 7) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 25000) (Z := z_k07_n04_008) (D := D_k07_n04_008)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k07_n04_008 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 25000) (e := 150000000000000)
    (c := 1515109182968068736268111343618583017958400000000000000) (A := fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_008 i)) (Z := z_k07_n04_008) (D := D_k07_n04_008) (t := plan_k07_n04_008)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n04_008 htracks
  exact hp.trans (price_k07_n04_008 hdet)

#print axioms rows_k07_n04_008

#print axioms normalized_k07_n04_008

#print axioms height_k07_n04_008

#print axioms evaluate_k07_n04_008

#print axioms chopped_k07_n04_008

#print axioms price_k07_n04_008

#print axioms sheet_k07_n04_008

def z_k07_n04_009 : intRows 4 := ![![10010,10010,11082,18898],![7816,10010,11082,21092],![8913,8913,11082,21092],![9254,9254,10400,21092]]

def a_k07_n04_009 : digs 4 := ![178722000000000,145285440000000,145285440000000,145285440000000]

def plan_k07_n04_009 : MidPlan 4 4 := (.node 0 1 (.node 1 3 (.node 0 2 (.node 0 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k07_n04_009 : ∀ i, ∑ j, z_k07_n04_009 i j = 50000 := by
  decide +kernel

theorem normalized_k07_n04_009 : normalized (scaleRows 50000 z_k07_n04_009) :=
  normalized_of_rows (by decide) rows_k07_n04_009

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n04_009 : a_k07_n04_009 = fun i => ExtD.bitHeight 7 383 3 3 50000 (z_k07_n04_009 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n04_009 : wideNumer (10^18) plan_k07_n04_009 50000 z_k07_n04_009 a_k07_n04_009 = some 6166921553093919206976903549334688948582400000000000000 := by
  decide +kernel

theorem chopped_k07_n04_009 : Chopped (scaleRows 50000 z_k07_n04_009) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 7 383 3 3 50000 (z_k07_n04_009 i))) ((6166921553093919206976903549334688948582400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k07_n04_009]
  exact run_wide (by decide) (by decide) evaluate_k07_n04_009

theorem price_k07_n04_009 (hdet : (fullMatrix (scaleRows 50000 z_k07_n04_009)).det = (82072493800000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k07_n04_009) * (normVol 3 * ((6166921553093919206976903549334688948582400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (30510623489:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n04_009 hdet (by decide +kernel)

theorem sheet_k07_n04_009 (hf : FiniteKK 7 3) {D_k07_n04_009 : Set (cube 3)} (hmeas : MeasurableSet D_k07_n04_009)
    (hasc : D_k07_n04_009 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k07_n04_009, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 7) (finish x) 3 ∧ readsCut 7 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 50000 z_k07_n04_009)).det = (82072493800000:ℤ) / (50000^4:ℤ)) :
    sheet 7 (shell (scaleRows 50000 z_k07_n04_009) ∩ D_k07_n04_009) ≤ (30510623489:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n04_009 50000 z_k07_n04_009 (fun i => ExtD.bitHeight 7 383 3 3 50000 (z_k07_n04_009 i)) = some 6166921553093919206976903549334688948582400000000000000 := by
    rw [←height_k07_n04_009]
    exact evaluate_k07_n04_009
  have htracks : tracks 7 D_k07_n04_009 (scaleRows 50000 z_k07_n04_009) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 7 383 3 3 50000 (z_k07_n04_009 i))) := by
    exact ExtD.family4_tracks (k := 7) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k07_n04_009) (D := D_k07_n04_009)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k07_n04_009 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 6166921553093919206976903549334688948582400000000000000) (A := fun i => ExtD.bitHeight 7 383 3 3 50000 (z_k07_n04_009 i)) (Z := z_k07_n04_009) (D := D_k07_n04_009) (t := plan_k07_n04_009)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n04_009 htracks
  exact hp.trans (price_k07_n04_009 hdet)

#print axioms rows_k07_n04_009

#print axioms normalized_k07_n04_009

#print axioms height_k07_n04_009

#print axioms evaluate_k07_n04_009

#print axioms chopped_k07_n04_009

#print axioms price_k07_n04_009

#print axioms sheet_k07_n04_009

def z_k07_n04_010 : intRows 4 := ![![5005,5005,5541,9449],![3908,5005,5541,10546],![4054,5200,5200,10546],![4627,4627,5200,10546]]

def a_k07_n04_010 : digs 4 := ![89361000000000,72642720000000,72642720000000,72642720000000]

def plan_k07_n04_010 : MidPlan 4 4 := (.node 0 1 (.node 1 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k07_n04_010 : ∀ i, ∑ j, z_k07_n04_010 i j = 25000 := by
  decide +kernel

theorem normalized_k07_n04_010 : normalized (scaleRows 25000 z_k07_n04_010) :=
  normalized_of_rows (by decide) rows_k07_n04_010

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n04_010 : a_k07_n04_010 = fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_010 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n04_010 : wideNumer (10^18) plan_k07_n04_010 25000 z_k07_n04_010 a_k07_n04_010 = some 1479624921117753117213363291800236906675200000000000000 := by
  decide +kernel

theorem chopped_k07_n04_010 : Chopped (scaleRows 25000 z_k07_n04_010) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_010 i))) ((1479624921117753117213363291800236906675200000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000) := by
  rw [←height_k07_n04_010]
  exact run_wide (by decide) (by decide) evaluate_k07_n04_010

theorem price_k07_n04_010 (hdet : (fullMatrix (scaleRows 25000 z_k07_n04_010)).det = (-5358653025000:ℤ) / (25000^4:ℤ)) :
    jac (scaleRows 25000 z_k07_n04_010) * (normVol 3 * ((1479624921117753117213363291800236906675200000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000)) ≤
      (30589492899:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n04_010 hdet (by decide +kernel)

theorem sheet_k07_n04_010 (hf : FiniteKK 7 3) {D_k07_n04_010 : Set (cube 3)} (hmeas : MeasurableSet D_k07_n04_010)
    (hasc : D_k07_n04_010 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k07_n04_010, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 7) (finish x) 3 ∧ readsCut 7 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 25000 z_k07_n04_010)).det = (-5358653025000:ℤ) / (25000^4:ℤ)) :
    sheet 7 (shell (scaleRows 25000 z_k07_n04_010) ∩ D_k07_n04_010) ≤ (30589492899:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n04_010 25000 z_k07_n04_010 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_010 i)) = some 1479624921117753117213363291800236906675200000000000000 := by
    rw [←height_k07_n04_010]
    exact evaluate_k07_n04_010
  have htracks : tracks 7 D_k07_n04_010 (scaleRows 25000 z_k07_n04_010) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_010 i))) := by
    exact ExtD.family4_tracks (k := 7) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 25000) (Z := z_k07_n04_010) (D := D_k07_n04_010)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k07_n04_010 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 25000) (e := 150000000000000)
    (c := 1479624921117753117213363291800236906675200000000000000) (A := fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_010 i)) (Z := z_k07_n04_010) (D := D_k07_n04_010) (t := plan_k07_n04_010)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n04_010 htracks
  exact hp.trans (price_k07_n04_010 hdet)

#print axioms rows_k07_n04_010

#print axioms normalized_k07_n04_010

#print axioms height_k07_n04_010

#print axioms evaluate_k07_n04_010

#print axioms chopped_k07_n04_010

#print axioms price_k07_n04_010

#print axioms sheet_k07_n04_010

def z_k07_n04_011 : intRows 4 := ![![4818,4818,4818,10546],![5200,5200,5200,9400],![4054,5200,5200,10546],![4627,4627,5200,10546]]

def a_k07_n04_011 : digs 4 := ![72642720000000,90107760000000,72642720000000,72642720000000]

def plan_k07_n04_011 : MidPlan 4 4 := (.node 1 2 (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k07_n04_011 : ∀ i, ∑ j, z_k07_n04_011 i j = 25000 := by
  decide +kernel

theorem normalized_k07_n04_011 : normalized (scaleRows 25000 z_k07_n04_011) :=
  normalized_of_rows (by decide) rows_k07_n04_011

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n04_011 : a_k07_n04_011 = fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_011 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n04_011 : wideNumer (10^18) plan_k07_n04_011 25000 z_k07_n04_011 a_k07_n04_011 = some 1354066296270327884753381854083451885977600000000000000 := by
  decide +kernel

theorem chopped_k07_n04_011 : Chopped (scaleRows 25000 z_k07_n04_011) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_011 i))) ((1354066296270327884753381854083451885977600000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000) := by
  rw [←height_k07_n04_011]
  exact run_wide (by decide) (by decide) evaluate_k07_n04_011

theorem price_k07_n04_011 (hdet : (fullMatrix (scaleRows 25000 z_k07_n04_011)).det = (-6271083900000:ℤ) / (25000^4:ℤ)) :
    jac (scaleRows 25000 z_k07_n04_011) * (normVol 3 * ((1354066296270327884753381854083451885977600000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000)) ≤
      (32760275271:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n04_011 hdet (by decide +kernel)

theorem sheet_k07_n04_011 (hf : FiniteKK 7 3) {D_k07_n04_011 : Set (cube 3)} (hmeas : MeasurableSet D_k07_n04_011)
    (hasc : D_k07_n04_011 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k07_n04_011, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 7) (finish x) 3 ∧ readsCut 7 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 25000 z_k07_n04_011)).det = (-6271083900000:ℤ) / (25000^4:ℤ)) :
    sheet 7 (shell (scaleRows 25000 z_k07_n04_011) ∩ D_k07_n04_011) ≤ (32760275271:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n04_011 25000 z_k07_n04_011 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_011 i)) = some 1354066296270327884753381854083451885977600000000000000 := by
    rw [←height_k07_n04_011]
    exact evaluate_k07_n04_011
  have htracks : tracks 7 D_k07_n04_011 (scaleRows 25000 z_k07_n04_011) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_011 i))) := by
    exact ExtD.family4_tracks (k := 7) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 25000) (Z := z_k07_n04_011) (D := D_k07_n04_011)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k07_n04_011 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 25000) (e := 150000000000000)
    (c := 1354066296270327884753381854083451885977600000000000000) (A := fun i => ExtD.bitHeight 7 383 3 3 25000 (z_k07_n04_011 i)) (Z := z_k07_n04_011) (D := D_k07_n04_011) (t := plan_k07_n04_011)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n04_011 htracks
  exact hp.trans (price_k07_n04_011 hdet)

#print axioms rows_k07_n04_011

#print axioms normalized_k07_n04_011

#print axioms height_k07_n04_011

#print axioms evaluate_k07_n04_011

#print axioms chopped_k07_n04_011

#print axioms price_k07_n04_011

#print axioms sheet_k07_n04_011

set_option maxRecDepth 16384 in
theorem units_k07_n04 : (132492976681+91391953+1702097808+1808116928+1669520578+4670217001+4315430461+29019532203+4563972686+30510623489+30589492899+32760275271) = rate 7 2 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k07_n04
    (hdet_k07_n04_000 : (fullMatrix (scaleRows 50000 z_k07_n04_000)).det = (264027934600000:ℤ) / (50000^4:ℤ))
    (hdet_k07_n04_001 : (fullMatrix (scaleRows 25000 z_k07_n04_001)).det = (-19450850000:ℤ) / (25000^4:ℤ))
    (hdet_k07_n04_002 : (fullMatrix (scaleRows 25000 z_k07_n04_002)).det = (344253400000:ℤ) / (25000^4:ℤ))
    (hdet_k07_n04_003 : (fullMatrix (scaleRows 25000 z_k07_n04_003)).det = (-344253400000:ℤ) / (25000^4:ℤ))
    (hdet_k07_n04_004 : (fullMatrix (scaleRows 25000 z_k07_n04_004)).det = (305351700000:ℤ) / (25000^4:ℤ))
    (hdet_k07_n04_005 : (fullMatrix (scaleRows 25000 z_k07_n04_005)).det = (919581000000:ℤ) / (25000^4:ℤ))
    (hdet_k07_n04_006 : (fullMatrix (scaleRows 25000 z_k07_n04_006)).det = (-815665500000:ℤ) / (25000^4:ℤ))
    (hdet_k07_n04_007 : (fullMatrix (scaleRows 25000 z_k07_n04_007)).det = (5598009450000:ℤ) / (25000^4:ℤ))
    (hdet_k07_n04_008 : (fullMatrix (scaleRows 25000 z_k07_n04_008)).det = (780789750000:ℤ) / (25000^4:ℤ))
    (hdet_k07_n04_009 : (fullMatrix (scaleRows 50000 z_k07_n04_009)).det = (82072493800000:ℤ) / (50000^4:ℤ))
    (hdet_k07_n04_010 : (fullMatrix (scaleRows 25000 z_k07_n04_010)).det = (-5358653025000:ℤ) / (25000^4:ℤ))
    (hdet_k07_n04_011 : (fullMatrix (scaleRows 25000 z_k07_n04_011)).det = (-6271083900000:ℤ) / (25000^4:ℤ)) :
    (jac (scaleRows 50000 z_k07_n04_000) * (normVol 3 * ((8324496023059069771021021182769461203558400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 25000 z_k07_n04_001) * (normVol 3 * ((1217879637476562590434461533134444696473600000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000))+jac (scaleRows 25000 z_k07_n04_002) * (normVol 3 * ((1281566868094226759777823102178297325414400000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000))+jac (scaleRows 25000 z_k07_n04_003) * (normVol 3 * ((1361392241009307555906210988551599535513600000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000))+jac (scaleRows 25000 z_k07_n04_004) * (normVol 3 * ((1417184622727829915606290762657894772467200000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000))+jac (scaleRows 25000 z_k07_n04_005) * (normVol 3 * ((1316382403013471059050083019189580258560000000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000))+jac (scaleRows 25000 z_k07_n04_006) * (normVol 3 * ((1371345944458797463940900609281068593664000000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000))+jac (scaleRows 25000 z_k07_n04_007) * (normVol 3 * ((1343667390000948457749693900649873257062400000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000))+jac (scaleRows 25000 z_k07_n04_008) * (normVol 3 * ((1515109182968068736268111343618583017958400000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000))+jac (scaleRows 50000 z_k07_n04_009) * (normVol 3 * ((6166921553093919206976903549334688948582400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 25000 z_k07_n04_010) * (normVol 3 * ((1479624921117753117213363291800236906675200000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000))+jac (scaleRows 25000 z_k07_n04_011) * (normVol 3 * ((1354066296270327884753381854083451885977600000000000000:ℝ) / treeDenom 4 4 (10^18) 150000000000000))) ≤ (rate 7 2:ℝ) / 10^14 := by
  calc
    _ ≤ ((132492976681:ℝ) / 10^14+(91391953:ℝ) / 10^14+(1702097808:ℝ) / 10^14+(1808116928:ℝ) / 10^14+(1669520578:ℝ) / 10^14+(4670217001:ℝ) / 10^14+(4315430461:ℝ) / 10^14+(29019532203:ℝ) / 10^14+(4563972686:ℝ) / 10^14+(30510623489:ℝ) / 10^14+(30589492899:ℝ) / 10^14+(32760275271:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k07_n04_000 hdet_k07_n04_000) (price_k07_n04_001 hdet_k07_n04_001)) (price_k07_n04_002 hdet_k07_n04_002)) (price_k07_n04_003 hdet_k07_n04_003)) (price_k07_n04_004 hdet_k07_n04_004)) (price_k07_n04_005 hdet_k07_n04_005)) (price_k07_n04_006 hdet_k07_n04_006)) (price_k07_n04_007 hdet_k07_n04_007)) (price_k07_n04_008 hdet_k07_n04_008)) (price_k07_n04_009 hdet_k07_n04_009)) (price_k07_n04_010 hdet_k07_n04_010)) (price_k07_n04_011 hdet_k07_n04_011)
    _ = _ := by rw [←units_k07_n04]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k07_n04

#print axioms price_group_k07_n04

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k07_n04
    (hf : FiniteKK 7 3)
    {D_k07_n04_000 : Set (cube 3)}
    (hmeas_k07_n04_000 : MeasurableSet D_k07_n04_000)
    (hasc_k07_n04_000 : D_k07_n04_000 ⊆ ascending 3)
    (hgeom_k07_n04_000 : ∀ x ∈ D_k07_n04_000, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 7) (finish x) 2 ∧ readsCut 7 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k07_n04_000 : (fullMatrix (scaleRows 50000 z_k07_n04_000)).det = (264027934600000:ℤ) / (50000^4:ℤ))
    {D_k07_n04_001 : Set (cube 3)}
    (hmeas_k07_n04_001 : MeasurableSet D_k07_n04_001)
    (hasc_k07_n04_001 : D_k07_n04_001 ⊆ ascending 3)
    (hgeom_k07_n04_001 : ∀ x ∈ D_k07_n04_001, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 7) (finish x) 3 ∧ readsCut 7 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k07_n04_001 : (fullMatrix (scaleRows 25000 z_k07_n04_001)).det = (-19450850000:ℤ) / (25000^4:ℤ))
    {D_k07_n04_002 : Set (cube 3)}
    (hmeas_k07_n04_002 : MeasurableSet D_k07_n04_002)
    (hasc_k07_n04_002 : D_k07_n04_002 ⊆ ascending 3)
    (hgeom_k07_n04_002 : ∀ x ∈ D_k07_n04_002, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 7) (finish x) 3 ∧ readsCut 7 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k07_n04_002 : (fullMatrix (scaleRows 25000 z_k07_n04_002)).det = (344253400000:ℤ) / (25000^4:ℤ))
    {D_k07_n04_003 : Set (cube 3)}
    (hmeas_k07_n04_003 : MeasurableSet D_k07_n04_003)
    (hasc_k07_n04_003 : D_k07_n04_003 ⊆ ascending 3)
    (hgeom_k07_n04_003 : ∀ x ∈ D_k07_n04_003, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 7) (finish x) 3 ∧ readsCut 7 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k07_n04_003 : (fullMatrix (scaleRows 25000 z_k07_n04_003)).det = (-344253400000:ℤ) / (25000^4:ℤ))
    {D_k07_n04_004 : Set (cube 3)}
    (hmeas_k07_n04_004 : MeasurableSet D_k07_n04_004)
    (hasc_k07_n04_004 : D_k07_n04_004 ⊆ ascending 3)
    (hgeom_k07_n04_004 : ∀ x ∈ D_k07_n04_004, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 7) (finish x) 3 ∧ readsCut 7 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k07_n04_004 : (fullMatrix (scaleRows 25000 z_k07_n04_004)).det = (305351700000:ℤ) / (25000^4:ℤ))
    {D_k07_n04_005 : Set (cube 3)}
    (hmeas_k07_n04_005 : MeasurableSet D_k07_n04_005)
    (hasc_k07_n04_005 : D_k07_n04_005 ⊆ ascending 3)
    (hgeom_k07_n04_005 : ∀ x ∈ D_k07_n04_005, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 7) (finish x) 3 ∧ readsCut 7 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k07_n04_005 : (fullMatrix (scaleRows 25000 z_k07_n04_005)).det = (919581000000:ℤ) / (25000^4:ℤ))
    {D_k07_n04_006 : Set (cube 3)}
    (hmeas_k07_n04_006 : MeasurableSet D_k07_n04_006)
    (hasc_k07_n04_006 : D_k07_n04_006 ⊆ ascending 3)
    (hgeom_k07_n04_006 : ∀ x ∈ D_k07_n04_006, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 7) (finish x) 3 ∧ readsCut 7 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k07_n04_006 : (fullMatrix (scaleRows 25000 z_k07_n04_006)).det = (-815665500000:ℤ) / (25000^4:ℤ))
    {D_k07_n04_007 : Set (cube 3)}
    (hmeas_k07_n04_007 : MeasurableSet D_k07_n04_007)
    (hasc_k07_n04_007 : D_k07_n04_007 ⊆ ascending 3)
    (hgeom_k07_n04_007 : ∀ x ∈ D_k07_n04_007, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 7) (finish x) 3 ∧ readsCut 7 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k07_n04_007 : (fullMatrix (scaleRows 25000 z_k07_n04_007)).det = (5598009450000:ℤ) / (25000^4:ℤ))
    {D_k07_n04_008 : Set (cube 3)}
    (hmeas_k07_n04_008 : MeasurableSet D_k07_n04_008)
    (hasc_k07_n04_008 : D_k07_n04_008 ⊆ ascending 3)
    (hgeom_k07_n04_008 : ∀ x ∈ D_k07_n04_008, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 7) (finish x) 3 ∧ readsCut 7 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k07_n04_008 : (fullMatrix (scaleRows 25000 z_k07_n04_008)).det = (780789750000:ℤ) / (25000^4:ℤ))
    {D_k07_n04_009 : Set (cube 3)}
    (hmeas_k07_n04_009 : MeasurableSet D_k07_n04_009)
    (hasc_k07_n04_009 : D_k07_n04_009 ⊆ ascending 3)
    (hgeom_k07_n04_009 : ∀ x ∈ D_k07_n04_009, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 7) (finish x) 3 ∧ readsCut 7 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k07_n04_009 : (fullMatrix (scaleRows 50000 z_k07_n04_009)).det = (82072493800000:ℤ) / (50000^4:ℤ))
    {D_k07_n04_010 : Set (cube 3)}
    (hmeas_k07_n04_010 : MeasurableSet D_k07_n04_010)
    (hasc_k07_n04_010 : D_k07_n04_010 ⊆ ascending 3)
    (hgeom_k07_n04_010 : ∀ x ∈ D_k07_n04_010, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 7) (finish x) 3 ∧ readsCut 7 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k07_n04_010 : (fullMatrix (scaleRows 25000 z_k07_n04_010)).det = (-5358653025000:ℤ) / (25000^4:ℤ))
    {D_k07_n04_011 : Set (cube 3)}
    (hmeas_k07_n04_011 : MeasurableSet D_k07_n04_011)
    (hasc_k07_n04_011 : D_k07_n04_011 ⊆ ascending 3)
    (hgeom_k07_n04_011 : ∀ x ∈ D_k07_n04_011, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 7) (finish x) 3 ∧ readsCut 7 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k07_n04_011 : (fullMatrix (scaleRows 25000 z_k07_n04_011)).det = (-6271083900000:ℤ) / (25000^4:ℤ)) :
    (sheet 7 (shell (scaleRows 50000 z_k07_n04_000) ∩ D_k07_n04_000)+sheet 7 (shell (scaleRows 25000 z_k07_n04_001) ∩ D_k07_n04_001)+sheet 7 (shell (scaleRows 25000 z_k07_n04_002) ∩ D_k07_n04_002)+sheet 7 (shell (scaleRows 25000 z_k07_n04_003) ∩ D_k07_n04_003)+sheet 7 (shell (scaleRows 25000 z_k07_n04_004) ∩ D_k07_n04_004)+sheet 7 (shell (scaleRows 25000 z_k07_n04_005) ∩ D_k07_n04_005)+sheet 7 (shell (scaleRows 25000 z_k07_n04_006) ∩ D_k07_n04_006)+sheet 7 (shell (scaleRows 25000 z_k07_n04_007) ∩ D_k07_n04_007)+sheet 7 (shell (scaleRows 25000 z_k07_n04_008) ∩ D_k07_n04_008)+sheet 7 (shell (scaleRows 50000 z_k07_n04_009) ∩ D_k07_n04_009)+sheet 7 (shell (scaleRows 25000 z_k07_n04_010) ∩ D_k07_n04_010)+sheet 7 (shell (scaleRows 25000 z_k07_n04_011) ∩ D_k07_n04_011)) ≤ (rate 7 2:ℝ) / 10^14 := by
  calc
    _ ≤ ((132492976681:ℝ) / 10^14+(91391953:ℝ) / 10^14+(1702097808:ℝ) / 10^14+(1808116928:ℝ) / 10^14+(1669520578:ℝ) / 10^14+(4670217001:ℝ) / 10^14+(4315430461:ℝ) / 10^14+(29019532203:ℝ) / 10^14+(4563972686:ℝ) / 10^14+(30510623489:ℝ) / 10^14+(30589492899:ℝ) / 10^14+(32760275271:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k07_n04_000 hf hmeas_k07_n04_000 hasc_k07_n04_000 hgeom_k07_n04_000 hdet_k07_n04_000) (sheet_k07_n04_001 hf hmeas_k07_n04_001 hasc_k07_n04_001 hgeom_k07_n04_001 hdet_k07_n04_001)) (sheet_k07_n04_002 hf hmeas_k07_n04_002 hasc_k07_n04_002 hgeom_k07_n04_002 hdet_k07_n04_002)) (sheet_k07_n04_003 hf hmeas_k07_n04_003 hasc_k07_n04_003 hgeom_k07_n04_003 hdet_k07_n04_003)) (sheet_k07_n04_004 hf hmeas_k07_n04_004 hasc_k07_n04_004 hgeom_k07_n04_004 hdet_k07_n04_004)) (sheet_k07_n04_005 hf hmeas_k07_n04_005 hasc_k07_n04_005 hgeom_k07_n04_005 hdet_k07_n04_005)) (sheet_k07_n04_006 hf hmeas_k07_n04_006 hasc_k07_n04_006 hgeom_k07_n04_006 hdet_k07_n04_006)) (sheet_k07_n04_007 hf hmeas_k07_n04_007 hasc_k07_n04_007 hgeom_k07_n04_007 hdet_k07_n04_007)) (sheet_k07_n04_008 hf hmeas_k07_n04_008 hasc_k07_n04_008 hgeom_k07_n04_008 hdet_k07_n04_008)) (sheet_k07_n04_009 hf hmeas_k07_n04_009 hasc_k07_n04_009 hgeom_k07_n04_009 hdet_k07_n04_009)) (sheet_k07_n04_010 hf hmeas_k07_n04_010 hasc_k07_n04_010 hgeom_k07_n04_010 hdet_k07_n04_010)) (sheet_k07_n04_011 hf hmeas_k07_n04_011 hasc_k07_n04_011 hgeom_k07_n04_011 hdet_k07_n04_011)
    _ = _ := by rw [←units_k07_n04]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k07_n04

end
end PrimeGap37.ExtM

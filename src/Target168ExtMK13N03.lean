import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k13_n03_000 : intRows 3 := ![![100000,100000,100000],![85113,85113,129774],![76782,93444,129774]]

def a_k13_n03_000 : digs 3 := ![-1546524000000000,-1546524000000000,-1546524000000000]

def plan_k13_n03_000 : MidPlan 3 5 := (.node 0 2 (.node 0 1 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 0 1 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k13_n03_000 : ∀ i, ∑ j, z_k13_n03_000 i j = 300000 := by
  decide +kernel

theorem normalized_k13_n03_000 : normalized (scaleRows 300000 z_k13_n03_000) :=
  normalized_of_rows (by decide) rows_k13_n03_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n03_000 : a_k13_n03_000 = fun i => ExtD.bitHeight 13 23 0 0 300000 (z_k13_n03_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n03_000 : wideNumer (10^18) plan_k13_n03_000 300000 z_k13_n03_000 a_k13_n03_000 = some 131251120790518477724347811084145131520000000000000000000 := by
  decide +kernel

theorem chopped_k13_n03_000 : Chopped (scaleRows 300000 z_k13_n03_000) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 13 23 0 0 300000 (z_k13_n03_000 i))) ((131251120790518477724347811084145131520000000000000000000:ℝ) / treeDenom 3 5 (10^18) 1800000000000000) := by
  rw [←height_k13_n03_000]
  exact run_wide (by decide) (by decide) evaluate_k13_n03_000

theorem price_k13_n03_000 (hdet : (fullMatrix (scaleRows 300000 z_k13_n03_000)).det = (-74414158200000:ℤ) / (300000^3:ℤ)) :
    jac (scaleRows 300000 z_k13_n03_000) * (normVol 2 * ((131251120790518477724347811084145131520000000000000000000:ℝ) / treeDenom 3 5 (10^18) 1800000000000000)) ≤
      (2839348092400:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n03_000 hdet (by decide +kernel)

theorem sheet_k13_n03_000 (hf : FiniteKK 13 2) {D_k13_n03_000 : Set (cube 2)} (hmeas : MeasurableSet D_k13_n03_000)
    (hasc : D_k13_n03_000 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k13_n03_000, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 3 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k13_n03_000)).det = (-74414158200000:ℤ) / (300000^3:ℤ)) :
    sheet 13 (shell (scaleRows 300000 z_k13_n03_000) ∩ D_k13_n03_000) ≤ (2839348092400:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n03_000 300000 z_k13_n03_000 (fun i => ExtD.bitHeight 13 23 0 0 300000 (z_k13_n03_000 i)) = some 131251120790518477724347811084145131520000000000000000000 := by
    rw [←height_k13_n03_000]
    exact evaluate_k13_n03_000
  have htracks : tracks 13 D_k13_n03_000 (scaleRows 300000 z_k13_n03_000) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 13 23 0 0 300000 (z_k13_n03_000 i))) := by
    exact ExtD.family3_tracks (k := 13) (T := 23) (q := 0) (r := 0)
      (P := ExtD.parents3_0) (d := 300000) (Z := z_k13_n03_000) (D := D_k13_n03_000)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k13_n03_000 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 131251120790518477724347811084145131520000000000000000000) (A := fun i => ExtD.bitHeight 13 23 0 0 300000 (z_k13_n03_000 i)) (Z := z_k13_n03_000) (D := D_k13_n03_000) (t := plan_k13_n03_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n03_000 htracks
  exact hp.trans (price_k13_n03_000 hdet)

#print axioms rows_k13_n03_000

#print axioms normalized_k13_n03_000

#print axioms height_k13_n03_000

#print axioms evaluate_k13_n03_000

#print axioms chopped_k13_n03_000

#print axioms price_k13_n03_000

#print axioms sheet_k13_n03_000

def z_k13_n03_001 : intRows 3 := ![![100000,100000,100000],![76782,111609,111609],![76782,93444,129774]]

def a_k13_n03_001 : digs 3 := ![-1546524000000000,-1546524000000000,-1546524000000000]

def plan_k13_n03_001 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k13_n03_001 : ∀ i, ∑ j, z_k13_n03_001 i j = 300000 := by
  decide +kernel

theorem normalized_k13_n03_001 : normalized (scaleRows 300000 z_k13_n03_001) :=
  normalized_of_rows (by decide) rows_k13_n03_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n03_001 : a_k13_n03_001 = fun i => ExtD.bitHeight 13 23 0 0 300000 (z_k13_n03_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n03_001 : wideNumer (10^18) plan_k13_n03_001 300000 z_k13_n03_001 a_k13_n03_001 = some 130434059391324150968994558435186769920000000000000000000 := by
  decide +kernel

theorem chopped_k13_n03_001 : Chopped (scaleRows 300000 z_k13_n03_001) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 13 23 0 0 300000 (z_k13_n03_001 i))) ((130434059391324150968994558435186769920000000000000000000:ℝ) / treeDenom 3 5 (10^18) 1800000000000000) := by
  rw [←height_k13_n03_001]
  exact run_wide (by decide) (by decide) evaluate_k13_n03_001

theorem price_k13_n03_001 (hdet : (fullMatrix (scaleRows 300000 z_k13_n03_001)).det = (126526491000000:ℤ) / (300000^3:ℤ)) :
    jac (scaleRows 300000 z_k13_n03_001) * (normVol 2 * ((130434059391324150968994558435186769920000000000000000000:ℝ) / treeDenom 3 5 (10^18) 1800000000000000)) ≤
      (4797693714406:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n03_001 hdet (by decide +kernel)

theorem sheet_k13_n03_001 (hf : FiniteKK 13 2) {D_k13_n03_001 : Set (cube 2)} (hmeas : MeasurableSet D_k13_n03_001)
    (hasc : D_k13_n03_001 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k13_n03_001, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 3 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k13_n03_001)).det = (126526491000000:ℤ) / (300000^3:ℤ)) :
    sheet 13 (shell (scaleRows 300000 z_k13_n03_001) ∩ D_k13_n03_001) ≤ (4797693714406:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n03_001 300000 z_k13_n03_001 (fun i => ExtD.bitHeight 13 23 0 0 300000 (z_k13_n03_001 i)) = some 130434059391324150968994558435186769920000000000000000000 := by
    rw [←height_k13_n03_001]
    exact evaluate_k13_n03_001
  have htracks : tracks 13 D_k13_n03_001 (scaleRows 300000 z_k13_n03_001) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 13 23 0 0 300000 (z_k13_n03_001 i))) := by
    exact ExtD.family3_tracks (k := 13) (T := 23) (q := 0) (r := 0)
      (P := ExtD.parents3_0) (d := 300000) (Z := z_k13_n03_001) (D := D_k13_n03_001)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k13_n03_001 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 130434059391324150968994558435186769920000000000000000000) (A := fun i => ExtD.bitHeight 13 23 0 0 300000 (z_k13_n03_001 i)) (Z := z_k13_n03_001) (D := D_k13_n03_001) (t := plan_k13_n03_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n03_001 htracks
  exact hp.trans (price_k13_n03_001 hdet)

#print axioms rows_k13_n03_001

#print axioms normalized_k13_n03_001

#print axioms height_k13_n03_001

#print axioms evaluate_k13_n03_001

#print axioms chopped_k13_n03_001

#print axioms price_k13_n03_001

#print axioms sheet_k13_n03_001

def z_k13_n03_002 : intRows 3 := ![![10400,19800,19800],![10400,17971,21629],![12797,15574,21629]]

def a_k13_n03_002 : digs 3 := ![-80736000000000,-80736000000000,-66354000000000]

def plan_k13_n03_002 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 2 (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf)))))

theorem rows_k13_n03_002 : ∀ i, ∑ j, z_k13_n03_002 i j = 50000 := by
  decide +kernel

theorem normalized_k13_n03_002 : normalized (scaleRows 50000 z_k13_n03_002) :=
  normalized_of_rows (by decide) rows_k13_n03_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n03_002 : a_k13_n03_002 = fun i => ExtD.bitHeight 13 23 0 1 50000 (z_k13_n03_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n03_002 : wideNumer (10^18) plan_k13_n03_002 50000 z_k13_n03_002 a_k13_n03_002 = some 340782932006914012488302608961576640000000000000000000 := by
  decide +kernel

theorem chopped_k13_n03_002 : Chopped (scaleRows 50000 z_k13_n03_002) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 23 0 1 50000 (z_k13_n03_002 i))) ((340782932006914012488302608961576640000000000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000) := by
  rw [←height_k13_n03_002]
  exact run_wide (by decide) (by decide) evaluate_k13_n03_002

theorem price_k13_n03_002 (hdet : (fullMatrix (scaleRows 50000 z_k13_n03_002)).det = (219205650000:ℤ) / (50000^3:ℤ)) :
    jac (scaleRows 50000 z_k13_n03_002) * (normVol 2 * ((340782932006914012488302608961576640000000000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000)) ≤
      (168867422869:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n03_002 hdet (by decide +kernel)

theorem sheet_k13_n03_002 (hf : FiniteKK 13 2) {D_k13_n03_002 : Set (cube 2)} (hmeas : MeasurableSet D_k13_n03_002)
    (hasc : D_k13_n03_002 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k13_n03_002, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 50000 z_k13_n03_002)).det = (219205650000:ℤ) / (50000^3:ℤ)) :
    sheet 13 (shell (scaleRows 50000 z_k13_n03_002) ∩ D_k13_n03_002) ≤ (168867422869:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n03_002 50000 z_k13_n03_002 (fun i => ExtD.bitHeight 13 23 0 1 50000 (z_k13_n03_002 i)) = some 340782932006914012488302608961576640000000000000000000 := by
    rw [←height_k13_n03_002]
    exact evaluate_k13_n03_002
  have htracks : tracks 13 D_k13_n03_002 (scaleRows 50000 z_k13_n03_002) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 23 0 1 50000 (z_k13_n03_002 i))) := by
    exact ExtD.family3_tracks (k := 13) (T := 23) (q := 0) (r := 1)
      (P := ExtD.parents3_0) (d := 50000) (Z := z_k13_n03_002) (D := D_k13_n03_002)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k13_n03_002 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 340782932006914012488302608961576640000000000000000000) (A := fun i => ExtD.bitHeight 13 23 0 1 50000 (z_k13_n03_002 i)) (Z := z_k13_n03_002) (D := D_k13_n03_002) (t := plan_k13_n03_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n03_002 htracks
  exact hp.trans (price_k13_n03_002 hdet)

#print axioms rows_k13_n03_002

#print axioms normalized_k13_n03_002

#print axioms height_k13_n03_002

#print axioms evaluate_k13_n03_002

#print axioms chopped_k13_n03_002

#print axioms price_k13_n03_002

#print axioms sheet_k13_n03_002

def z_k13_n03_003 : intRows 3 := ![![20800,39600,39600],![25594,37203,37203],![25594,31148,43258]]

def a_k13_n03_003 : digs 3 := ![-161472000000000,-132708000000000,-132708000000000]

def plan_k13_n03_003 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k13_n03_003 : ∀ i, ∑ j, z_k13_n03_003 i j = 100000 := by
  decide +kernel

theorem normalized_k13_n03_003 : normalized (scaleRows 100000 z_k13_n03_003) :=
  normalized_of_rows (by decide) rows_k13_n03_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n03_003 : a_k13_n03_003 = fun i => ExtD.bitHeight 13 23 0 1 100000 (z_k13_n03_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n03_003 : wideNumer (10^18) plan_k13_n03_003 100000 z_k13_n03_003 a_k13_n03_003 = some 1160183326101729576923027686949724672000000000000000000 := by
  decide +kernel

theorem chopped_k13_n03_003 : Chopped (scaleRows 100000 z_k13_n03_003) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 23 0 1 100000 (z_k13_n03_003 i))) ((1160183326101729576923027686949724672000000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000) := by
  rw [←height_k13_n03_003]
  exact run_wide (by decide) (by decide) evaluate_k13_n03_003

theorem price_k13_n03_003 (hdet : (fullMatrix (scaleRows 100000 z_k13_n03_003)).det = (-2902767000000:ℤ) / (100000^3:ℤ)) :
    jac (scaleRows 100000 z_k13_n03_003) * (normVol 2 * ((1160183326101729576923027686949724672000000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000)) ≤
      (237905846558:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n03_003 hdet (by decide +kernel)

theorem sheet_k13_n03_003 (hf : FiniteKK 13 2) {D_k13_n03_003 : Set (cube 2)} (hmeas : MeasurableSet D_k13_n03_003)
    (hasc : D_k13_n03_003 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k13_n03_003, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 100000 z_k13_n03_003)).det = (-2902767000000:ℤ) / (100000^3:ℤ)) :
    sheet 13 (shell (scaleRows 100000 z_k13_n03_003) ∩ D_k13_n03_003) ≤ (237905846558:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n03_003 100000 z_k13_n03_003 (fun i => ExtD.bitHeight 13 23 0 1 100000 (z_k13_n03_003 i)) = some 1160183326101729576923027686949724672000000000000000000 := by
    rw [←height_k13_n03_003]
    exact evaluate_k13_n03_003
  have htracks : tracks 13 D_k13_n03_003 (scaleRows 100000 z_k13_n03_003) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 13 23 0 1 100000 (z_k13_n03_003 i))) := by
    exact ExtD.family3_tracks (k := 13) (T := 23) (q := 0) (r := 1)
      (P := ExtD.parents3_0) (d := 100000) (Z := z_k13_n03_003) (D := D_k13_n03_003)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k13_n03_003 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 1160183326101729576923027686949724672000000000000000000) (A := fun i => ExtD.bitHeight 13 23 0 1 100000 (z_k13_n03_003 i)) (Z := z_k13_n03_003) (D := D_k13_n03_003) (t := plan_k13_n03_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n03_003 htracks
  exact hp.trans (price_k13_n03_003 hdet)

#print axioms rows_k13_n03_003

#print axioms normalized_k13_n03_003

#print axioms height_k13_n03_003

#print axioms evaluate_k13_n03_003

#print axioms chopped_k13_n03_003

#print axioms price_k13_n03_003

#print axioms sheet_k13_n03_003

def z_k13_n03_004 : intRows 3 := ![![10070,19965,19965],![10070,18301,21629],![10400,17971,21629]]

def a_k13_n03_004 : digs 3 := ![-82716000000000,-82716000000000,-80736000000000]

def plan_k13_n03_004 : MidPlan 3 5 := (.node 0 2 (.node 0 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))) (.node 0 1 (.node 0 1 (.node 1 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 0 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 0 1 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k13_n03_004 : ∀ i, ∑ j, z_k13_n03_004 i j = 50000 := by
  decide +kernel

theorem normalized_k13_n03_004 : normalized (scaleRows 50000 z_k13_n03_004) :=
  normalized_of_rows (by decide) rows_k13_n03_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n03_004 : a_k13_n03_004 = fun i => ExtD.bitHeight 13 23 0 1 50000 (z_k13_n03_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n03_004 : wideNumer (10^18) plan_k13_n03_004 50000 z_k13_n03_004 a_k13_n03_004 = some 429814164078781070819280318622437120000000000000000000 := by
  decide +kernel

theorem chopped_k13_n03_004 : Chopped (scaleRows 50000 z_k13_n03_004) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 23 0 1 50000 (z_k13_n03_004 i))) ((429814164078781070819280318622437120000000000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000) := by
  rw [←height_k13_n03_004]
  exact run_wide (by decide) (by decide) evaluate_k13_n03_004

theorem price_k13_n03_004 (hdet : (fullMatrix (scaleRows 50000 z_k13_n03_004)).det = (27456000000:ℤ) / (50000^3:ℤ)) :
    jac (scaleRows 50000 z_k13_n03_004) * (normVol 2 * ((429814164078781070819280318622437120000000000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000)) ≤
      (26676833969:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n03_004 hdet (by decide +kernel)

theorem sheet_k13_n03_004 (hf : FiniteKK 13 2) {D_k13_n03_004 : Set (cube 2)} (hmeas : MeasurableSet D_k13_n03_004)
    (hasc : D_k13_n03_004 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k13_n03_004, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 50000 z_k13_n03_004)).det = (27456000000:ℤ) / (50000^3:ℤ)) :
    sheet 13 (shell (scaleRows 50000 z_k13_n03_004) ∩ D_k13_n03_004) ≤ (26676833969:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n03_004 50000 z_k13_n03_004 (fun i => ExtD.bitHeight 13 23 0 1 50000 (z_k13_n03_004 i)) = some 429814164078781070819280318622437120000000000000000000 := by
    rw [←height_k13_n03_004]
    exact evaluate_k13_n03_004
  have htracks : tracks 13 D_k13_n03_004 (scaleRows 50000 z_k13_n03_004) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 23 0 1 50000 (z_k13_n03_004 i))) := by
    exact ExtD.family3_tracks (k := 13) (T := 23) (q := 0) (r := 1)
      (P := ExtD.parents3_0) (d := 50000) (Z := z_k13_n03_004) (D := D_k13_n03_004)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k13_n03_004 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 429814164078781070819280318622437120000000000000000000) (A := fun i => ExtD.bitHeight 13 23 0 1 50000 (z_k13_n03_004 i)) (Z := z_k13_n03_004) (D := D_k13_n03_004) (t := plan_k13_n03_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n03_004 htracks
  exact hp.trans (price_k13_n03_004 hdet)

#print axioms rows_k13_n03_004

#print axioms normalized_k13_n03_004

#print axioms height_k13_n03_004

#print axioms evaluate_k13_n03_004

#print axioms chopped_k13_n03_004

#print axioms price_k13_n03_004

#print axioms sheet_k13_n03_004

def z_k13_n03_005 : intRows 3 := ![![10070,19965,19965],![10400,19800,19800],![10400,17971,21629]]

def a_k13_n03_005 : digs 3 := ![-82716000000000,-80736000000000,-80736000000000]

def plan_k13_n03_005 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)))) (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))))

theorem rows_k13_n03_005 : ∀ i, ∑ j, z_k13_n03_005 i j = 50000 := by
  decide +kernel

theorem normalized_k13_n03_005 : normalized (scaleRows 50000 z_k13_n03_005) :=
  normalized_of_rows (by decide) rows_k13_n03_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n03_005 : a_k13_n03_005 = fun i => ExtD.bitHeight 13 23 0 1 50000 (z_k13_n03_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n03_005 : wideNumer (10^18) plan_k13_n03_005 50000 z_k13_n03_005 a_k13_n03_005 = some 410808582524132131829642140189795200000000000000000000 := by
  decide +kernel

theorem chopped_k13_n03_005 : Chopped (scaleRows 50000 z_k13_n03_005) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 23 0 1 50000 (z_k13_n03_005 i))) ((410808582524132131829642140189795200000000000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000) := by
  rw [←height_k13_n03_005]
  exact run_wide (by decide) (by decide) evaluate_k13_n03_005

theorem price_k13_n03_005 (hdet : (fullMatrix (scaleRows 50000 z_k13_n03_005)).det = (-30178500000:ℤ) / (50000^3:ℤ)) :
    jac (scaleRows 50000 z_k13_n03_005) * (normVol 2 * ((410808582524132131829642140189795200000000000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000)) ≤
      (28025505479:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n03_005 hdet (by decide +kernel)

theorem sheet_k13_n03_005 (hf : FiniteKK 13 2) {D_k13_n03_005 : Set (cube 2)} (hmeas : MeasurableSet D_k13_n03_005)
    (hasc : D_k13_n03_005 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k13_n03_005, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 50000 z_k13_n03_005)).det = (-30178500000:ℤ) / (50000^3:ℤ)) :
    sheet 13 (shell (scaleRows 50000 z_k13_n03_005) ∩ D_k13_n03_005) ≤ (28025505479:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n03_005 50000 z_k13_n03_005 (fun i => ExtD.bitHeight 13 23 0 1 50000 (z_k13_n03_005 i)) = some 410808582524132131829642140189795200000000000000000000 := by
    rw [←height_k13_n03_005]
    exact evaluate_k13_n03_005
  have htracks : tracks 13 D_k13_n03_005 (scaleRows 50000 z_k13_n03_005) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 23 0 1 50000 (z_k13_n03_005 i))) := by
    exact ExtD.family3_tracks (k := 13) (T := 23) (q := 0) (r := 1)
      (P := ExtD.parents3_0) (d := 50000) (Z := z_k13_n03_005) (D := D_k13_n03_005)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k13_n03_005 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 410808582524132131829642140189795200000000000000000000) (A := fun i => ExtD.bitHeight 13 23 0 1 50000 (z_k13_n03_005 i)) (Z := z_k13_n03_005) (D := D_k13_n03_005) (t := plan_k13_n03_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n03_005 htracks
  exact hp.trans (price_k13_n03_005 hdet)

#print axioms rows_k13_n03_005

#print axioms normalized_k13_n03_005

#print axioms height_k13_n03_005

#print axioms evaluate_k13_n03_005

#print axioms chopped_k13_n03_005

#print axioms price_k13_n03_005

#print axioms sheet_k13_n03_005

def z_k13_n03_006 : intRows 3 := ![![6742,21629,21629],![10070,19965,19965],![10070,18301,21629]]

def a_k13_n03_006 : digs 3 := ![-84684000000000,-64716000000000,-64716000000000]

def plan_k13_n03_006 : MidPlan 3 5 := (.node 0 2 (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k13_n03_006 : ∀ i, ∑ j, z_k13_n03_006 i j = 50000 := by
  decide +kernel

theorem normalized_k13_n03_006 : normalized (scaleRows 50000 z_k13_n03_006) :=
  normalized_of_rows (by decide) rows_k13_n03_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n03_006 : a_k13_n03_006 = fun i => ExtD.bitHeight 13 23 1 1 50000 (z_k13_n03_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n03_006 : wideNumer (10^18) plan_k13_n03_006 50000 z_k13_n03_006 a_k13_n03_006 = some 484321745370338898222667202326167552000000000000000000 := by
  decide +kernel

theorem chopped_k13_n03_006 : Chopped (scaleRows 50000 z_k13_n03_006) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 23 1 1 50000 (z_k13_n03_006 i))) ((484321745370338898222667202326167552000000000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000) := by
  rw [←height_k13_n03_006]
  exact run_wide (by decide) (by decide) evaluate_k13_n03_006

theorem price_k13_n03_006 (hdet : (fullMatrix (scaleRows 50000 z_k13_n03_006)).det = (-276889600000:ℤ) / (50000^3:ℤ)) :
    jac (scaleRows 50000 z_k13_n03_006) * (normVol 2 * ((484321745370338898222667202326167552000000000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000)) ≤
      (303149536917:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n03_006 hdet (by decide +kernel)

theorem sheet_k13_n03_006 (hf : FiniteKK 13 2) {D_k13_n03_006 : Set (cube 2)} (hmeas : MeasurableSet D_k13_n03_006)
    (hasc : D_k13_n03_006 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k13_n03_006, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 50000 z_k13_n03_006)).det = (-276889600000:ℤ) / (50000^3:ℤ)) :
    sheet 13 (shell (scaleRows 50000 z_k13_n03_006) ∩ D_k13_n03_006) ≤ (303149536917:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n03_006 50000 z_k13_n03_006 (fun i => ExtD.bitHeight 13 23 1 1 50000 (z_k13_n03_006 i)) = some 484321745370338898222667202326167552000000000000000000 := by
    rw [←height_k13_n03_006]
    exact evaluate_k13_n03_006
  have htracks : tracks 13 D_k13_n03_006 (scaleRows 50000 z_k13_n03_006) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 13 23 1 1 50000 (z_k13_n03_006 i))) := by
    exact ExtD.family3_tracks (k := 13) (T := 23) (q := 1) (r := 1)
      (P := ExtD.parents3_0) (d := 50000) (Z := z_k13_n03_006) (D := D_k13_n03_006)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k13_n03_006 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 484321745370338898222667202326167552000000000000000000) (A := fun i => ExtD.bitHeight 13 23 1 1 50000 (z_k13_n03_006 i)) (Z := z_k13_n03_006) (D := D_k13_n03_006) (t := plan_k13_n03_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n03_006 htracks
  exact hp.trans (price_k13_n03_006 hdet)

#print axioms rows_k13_n03_006

#print axioms normalized_k13_n03_006

#print axioms height_k13_n03_006

#print axioms evaluate_k13_n03_006

#print axioms chopped_k13_n03_006

#print axioms price_k13_n03_006

#print axioms sheet_k13_n03_006

set_option maxRecDepth 16384 in
theorem units_k13_n03 : (2839348092400+4797693714406+168867422869+237905846558+26676833969+28025505479+303149536917) = rate 13 1 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k13_n03
    (hdet_k13_n03_000 : (fullMatrix (scaleRows 300000 z_k13_n03_000)).det = (-74414158200000:ℤ) / (300000^3:ℤ))
    (hdet_k13_n03_001 : (fullMatrix (scaleRows 300000 z_k13_n03_001)).det = (126526491000000:ℤ) / (300000^3:ℤ))
    (hdet_k13_n03_002 : (fullMatrix (scaleRows 50000 z_k13_n03_002)).det = (219205650000:ℤ) / (50000^3:ℤ))
    (hdet_k13_n03_003 : (fullMatrix (scaleRows 100000 z_k13_n03_003)).det = (-2902767000000:ℤ) / (100000^3:ℤ))
    (hdet_k13_n03_004 : (fullMatrix (scaleRows 50000 z_k13_n03_004)).det = (27456000000:ℤ) / (50000^3:ℤ))
    (hdet_k13_n03_005 : (fullMatrix (scaleRows 50000 z_k13_n03_005)).det = (-30178500000:ℤ) / (50000^3:ℤ))
    (hdet_k13_n03_006 : (fullMatrix (scaleRows 50000 z_k13_n03_006)).det = (-276889600000:ℤ) / (50000^3:ℤ)) :
    (jac (scaleRows 300000 z_k13_n03_000) * (normVol 2 * ((131251120790518477724347811084145131520000000000000000000:ℝ) / treeDenom 3 5 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k13_n03_001) * (normVol 2 * ((130434059391324150968994558435186769920000000000000000000:ℝ) / treeDenom 3 5 (10^18) 1800000000000000))+jac (scaleRows 50000 z_k13_n03_002) * (normVol 2 * ((340782932006914012488302608961576640000000000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000))+jac (scaleRows 100000 z_k13_n03_003) * (normVol 2 * ((1160183326101729576923027686949724672000000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000))+jac (scaleRows 50000 z_k13_n03_004) * (normVol 2 * ((429814164078781070819280318622437120000000000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000))+jac (scaleRows 50000 z_k13_n03_005) * (normVol 2 * ((410808582524132131829642140189795200000000000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000))+jac (scaleRows 50000 z_k13_n03_006) * (normVol 2 * ((484321745370338898222667202326167552000000000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000))) ≤ (rate 13 1:ℝ) / 10^14 := by
  calc
    _ ≤ ((2839348092400:ℝ) / 10^14+(4797693714406:ℝ) / 10^14+(168867422869:ℝ) / 10^14+(237905846558:ℝ) / 10^14+(26676833969:ℝ) / 10^14+(28025505479:ℝ) / 10^14+(303149536917:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k13_n03_000 hdet_k13_n03_000) (price_k13_n03_001 hdet_k13_n03_001)) (price_k13_n03_002 hdet_k13_n03_002)) (price_k13_n03_003 hdet_k13_n03_003)) (price_k13_n03_004 hdet_k13_n03_004)) (price_k13_n03_005 hdet_k13_n03_005)) (price_k13_n03_006 hdet_k13_n03_006)
    _ = _ := by rw [←units_k13_n03]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k13_n03

#print axioms price_group_k13_n03

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k13_n03
    (hf : FiniteKK 13 2)
    {D_k13_n03_000 : Set (cube 2)}
    (hmeas_k13_n03_000 : MeasurableSet D_k13_n03_000)
    (hasc_k13_n03_000 : D_k13_n03_000 ⊆ ascending 2)
    (hgeom_k13_n03_000 : ∀ x ∈ D_k13_n03_000, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 3 0))
    (hdet_k13_n03_000 : (fullMatrix (scaleRows 300000 z_k13_n03_000)).det = (-74414158200000:ℤ) / (300000^3:ℤ))
    {D_k13_n03_001 : Set (cube 2)}
    (hmeas_k13_n03_001 : MeasurableSet D_k13_n03_001)
    (hasc_k13_n03_001 : D_k13_n03_001 ⊆ ascending 2)
    (hgeom_k13_n03_001 : ∀ x ∈ D_k13_n03_001, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 3 0))
    (hdet_k13_n03_001 : (fullMatrix (scaleRows 300000 z_k13_n03_001)).det = (126526491000000:ℤ) / (300000^3:ℤ))
    {D_k13_n03_002 : Set (cube 2)}
    (hmeas_k13_n03_002 : MeasurableSet D_k13_n03_002)
    (hasc_k13_n03_002 : D_k13_n03_002 ⊆ ascending 2)
    (hgeom_k13_n03_002 : ∀ x ∈ D_k13_n03_002, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k13_n03_002 : (fullMatrix (scaleRows 50000 z_k13_n03_002)).det = (219205650000:ℤ) / (50000^3:ℤ))
    {D_k13_n03_003 : Set (cube 2)}
    (hmeas_k13_n03_003 : MeasurableSet D_k13_n03_003)
    (hasc_k13_n03_003 : D_k13_n03_003 ⊆ ascending 2)
    (hgeom_k13_n03_003 : ∀ x ∈ D_k13_n03_003, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k13_n03_003 : (fullMatrix (scaleRows 100000 z_k13_n03_003)).det = (-2902767000000:ℤ) / (100000^3:ℤ))
    {D_k13_n03_004 : Set (cube 2)}
    (hmeas_k13_n03_004 : MeasurableSet D_k13_n03_004)
    (hasc_k13_n03_004 : D_k13_n03_004 ⊆ ascending 2)
    (hgeom_k13_n03_004 : ∀ x ∈ D_k13_n03_004, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k13_n03_004 : (fullMatrix (scaleRows 50000 z_k13_n03_004)).det = (27456000000:ℤ) / (50000^3:ℤ))
    {D_k13_n03_005 : Set (cube 2)}
    (hmeas_k13_n03_005 : MeasurableSet D_k13_n03_005)
    (hasc_k13_n03_005 : D_k13_n03_005 ⊆ ascending 2)
    (hgeom_k13_n03_005 : ∀ x ∈ D_k13_n03_005, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 13) (finish x) 0 ∧ readsCut 13 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k13_n03_005 : (fullMatrix (scaleRows 50000 z_k13_n03_005)).det = (-30178500000:ℤ) / (50000^3:ℤ))
    {D_k13_n03_006 : Set (cube 2)}
    (hmeas_k13_n03_006 : MeasurableSet D_k13_n03_006)
    (hasc_k13_n03_006 : D_k13_n03_006 ⊆ ascending 2)
    (hgeom_k13_n03_006 : ∀ x ∈ D_k13_n03_006, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 13) (finish x) 1 ∧ readsCut 13 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k13_n03_006 : (fullMatrix (scaleRows 50000 z_k13_n03_006)).det = (-276889600000:ℤ) / (50000^3:ℤ)) :
    (sheet 13 (shell (scaleRows 300000 z_k13_n03_000) ∩ D_k13_n03_000)+sheet 13 (shell (scaleRows 300000 z_k13_n03_001) ∩ D_k13_n03_001)+sheet 13 (shell (scaleRows 50000 z_k13_n03_002) ∩ D_k13_n03_002)+sheet 13 (shell (scaleRows 100000 z_k13_n03_003) ∩ D_k13_n03_003)+sheet 13 (shell (scaleRows 50000 z_k13_n03_004) ∩ D_k13_n03_004)+sheet 13 (shell (scaleRows 50000 z_k13_n03_005) ∩ D_k13_n03_005)+sheet 13 (shell (scaleRows 50000 z_k13_n03_006) ∩ D_k13_n03_006)) ≤ (rate 13 1:ℝ) / 10^14 := by
  calc
    _ ≤ ((2839348092400:ℝ) / 10^14+(4797693714406:ℝ) / 10^14+(168867422869:ℝ) / 10^14+(237905846558:ℝ) / 10^14+(26676833969:ℝ) / 10^14+(28025505479:ℝ) / 10^14+(303149536917:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k13_n03_000 hf hmeas_k13_n03_000 hasc_k13_n03_000 hgeom_k13_n03_000 hdet_k13_n03_000) (sheet_k13_n03_001 hf hmeas_k13_n03_001 hasc_k13_n03_001 hgeom_k13_n03_001 hdet_k13_n03_001)) (sheet_k13_n03_002 hf hmeas_k13_n03_002 hasc_k13_n03_002 hgeom_k13_n03_002 hdet_k13_n03_002)) (sheet_k13_n03_003 hf hmeas_k13_n03_003 hasc_k13_n03_003 hgeom_k13_n03_003 hdet_k13_n03_003)) (sheet_k13_n03_004 hf hmeas_k13_n03_004 hasc_k13_n03_004 hgeom_k13_n03_004 hdet_k13_n03_004)) (sheet_k13_n03_005 hf hmeas_k13_n03_005 hasc_k13_n03_005 hgeom_k13_n03_005 hdet_k13_n03_005)) (sheet_k13_n03_006 hf hmeas_k13_n03_006 hasc_k13_n03_006 hgeom_k13_n03_006 hdet_k13_n03_006)
    _ = _ := by rw [←units_k13_n03]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k13_n03

end
end PrimeGap37.ExtM

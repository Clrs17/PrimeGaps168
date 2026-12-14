import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k16_n03_000 : intRows 3 := ![![10000,10000,10000],![8331,8331,13338],![6240,10422,13338]]

def a_k16_n03_000 : digs 3 := ![-114570000000000,-114570000000000,-114570000000000]

def plan_k16_n03_000 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k16_n03_000 : ∀ i, ∑ j, z_k16_n03_000 i j = 30000 := by
  decide +kernel

theorem normalized_k16_n03_000 : normalized (scaleRows 30000 z_k16_n03_000) :=
  normalized_of_rows (by decide) rows_k16_n03_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n03_000 : a_k16_n03_000 = fun i => ExtD.bitHeight 16 23 0 0 30000 (z_k16_n03_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n03_000 : wideNumer (10^18) plan_k16_n03_000 30000 z_k16_n03_000 a_k16_n03_000 = some 732596042530714883656903074680832000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n03_000 : Chopped (scaleRows 30000 z_k16_n03_000) (scaleVec 180000000000000 (fun i => ExtD.bitHeight 16 23 0 0 30000 (z_k16_n03_000 i))) ((732596042530714883656903074680832000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 180000000000000) := by
  rw [←height_k16_n03_000]
  exact run_wide (by decide) (by decide) evaluate_k16_n03_000

theorem price_k16_n03_000 (hdet : (fullMatrix (scaleRows 30000 z_k16_n03_000)).det = (-209392740000:ℤ) / (30000^3:ℤ)) :
    jac (scaleRows 30000 z_k16_n03_000) * (normVol 2 * ((732596042530714883656903074680832000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 180000000000000)) ≤
      (4459500662636:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n03_000 hdet (by decide +kernel)

theorem sheet_k16_n03_000 (hf : FiniteKK 16 2) {D_k16_n03_000 : Set (cube 2)} (hmeas : MeasurableSet D_k16_n03_000)
    (hasc : D_k16_n03_000 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k16_n03_000, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 3 0))
    (hdet : (fullMatrix (scaleRows 30000 z_k16_n03_000)).det = (-209392740000:ℤ) / (30000^3:ℤ)) :
    sheet 16 (shell (scaleRows 30000 z_k16_n03_000) ∩ D_k16_n03_000) ≤ (4459500662636:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n03_000 30000 z_k16_n03_000 (fun i => ExtD.bitHeight 16 23 0 0 30000 (z_k16_n03_000 i)) = some 732596042530714883656903074680832000000000000000000000 := by
    rw [←height_k16_n03_000]
    exact evaluate_k16_n03_000
  have htracks : tracks 16 D_k16_n03_000 (scaleRows 30000 z_k16_n03_000) (scaleVec 180000000000000 (fun i => ExtD.bitHeight 16 23 0 0 30000 (z_k16_n03_000 i))) := by
    exact ExtD.family3_tracks (k := 16) (T := 23) (q := 0) (r := 0)
      (P := ExtD.parents3_0) (d := 30000) (Z := z_k16_n03_000) (D := D_k16_n03_000)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k16_n03_000 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 30000) (e := 180000000000000)
    (c := 732596042530714883656903074680832000000000000000000000) (A := fun i => ExtD.bitHeight 16 23 0 0 30000 (z_k16_n03_000 i)) (Z := z_k16_n03_000) (D := D_k16_n03_000) (t := plan_k16_n03_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n03_000 htracks
  exact hp.trans (price_k16_n03_000 hdet)

#print axioms rows_k16_n03_000

#print axioms normalized_k16_n03_000

#print axioms height_k16_n03_000

#print axioms evaluate_k16_n03_000

#print axioms chopped_k16_n03_000

#print axioms price_k16_n03_000

#print axioms sheet_k16_n03_000

def z_k16_n03_001 : intRows 3 := ![![5000,5000,5000],![3120,5940,5940],![3120,5211,6669]]

def a_k16_n03_001 : digs 3 := ![-57285000000000,-57285000000000,-57285000000000]

def plan_k16_n03_001 : MidPlan 3 5 := (.node 0 2 (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k16_n03_001 : ∀ i, ∑ j, z_k16_n03_001 i j = 15000 := by
  decide +kernel

theorem normalized_k16_n03_001 : normalized (scaleRows 15000 z_k16_n03_001) :=
  normalized_of_rows (by decide) rows_k16_n03_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n03_001 : a_k16_n03_001 = fun i => ExtD.bitHeight 16 23 0 0 15000 (z_k16_n03_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n03_001 : wideNumer (10^18) plan_k16_n03_001 15000 z_k16_n03_001 a_k16_n03_001 = some 185889098716268794188859249219584000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n03_001 : Chopped (scaleRows 15000 z_k16_n03_001) (scaleVec 90000000000000 (fun i => ExtD.bitHeight 16 23 0 0 15000 (z_k16_n03_001 i))) ((185889098716268794188859249219584000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 90000000000000) := by
  rw [←height_k16_n03_001]
  exact run_wide (by decide) (by decide) evaluate_k16_n03_001

theorem price_k16_n03_001 (hdet : (fullMatrix (scaleRows 15000 z_k16_n03_001)).det = (20557800000:ℤ) / (15000^3:ℤ)) :
    jac (scaleRows 15000 z_k16_n03_001) * (normVol 2 * ((185889098716268794188859249219584000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 90000000000000)) ≤
      (3555007991400:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n03_001 hdet (by decide +kernel)

theorem sheet_k16_n03_001 (hf : FiniteKK 16 2) {D_k16_n03_001 : Set (cube 2)} (hmeas : MeasurableSet D_k16_n03_001)
    (hasc : D_k16_n03_001 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k16_n03_001, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 3 0))
    (hdet : (fullMatrix (scaleRows 15000 z_k16_n03_001)).det = (20557800000:ℤ) / (15000^3:ℤ)) :
    sheet 16 (shell (scaleRows 15000 z_k16_n03_001) ∩ D_k16_n03_001) ≤ (3555007991400:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n03_001 15000 z_k16_n03_001 (fun i => ExtD.bitHeight 16 23 0 0 15000 (z_k16_n03_001 i)) = some 185889098716268794188859249219584000000000000000000000 := by
    rw [←height_k16_n03_001]
    exact evaluate_k16_n03_001
  have htracks : tracks 16 D_k16_n03_001 (scaleRows 15000 z_k16_n03_001) (scaleVec 90000000000000 (fun i => ExtD.bitHeight 16 23 0 0 15000 (z_k16_n03_001 i))) := by
    exact ExtD.family3_tracks (k := 16) (T := 23) (q := 0) (r := 0)
      (P := ExtD.parents3_0) (d := 15000) (Z := z_k16_n03_001) (D := D_k16_n03_001)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k16_n03_001 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 15000) (e := 90000000000000)
    (c := 185889098716268794188859249219584000000000000000000000) (A := fun i => ExtD.bitHeight 16 23 0 0 15000 (z_k16_n03_001 i)) (Z := z_k16_n03_001) (D := D_k16_n03_001) (t := plan_k16_n03_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n03_001 htracks
  exact hp.trans (price_k16_n03_001 hdet)

#print axioms rows_k16_n03_001

#print axioms normalized_k16_n03_001

#print axioms height_k16_n03_001

#print axioms evaluate_k16_n03_001

#print axioms chopped_k16_n03_001

#print axioms price_k16_n03_001

#print axioms sheet_k16_n03_001

def z_k16_n03_002 : intRows 3 := ![![17858,41071,41071],![17858,37682,44460],![20800,34740,44460]]

def a_k16_n03_002 : digs 3 := ![-381900000000000,-381900000000000,-381900000000000]

def plan_k16_n03_002 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 0 1 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 1 (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 0 1 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k16_n03_002 : ∀ i, ∑ j, z_k16_n03_002 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n03_002 : normalized (scaleRows 100000 z_k16_n03_002) :=
  normalized_of_rows (by decide) rows_k16_n03_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n03_002 : a_k16_n03_002 = fun i => ExtD.bitHeight 16 23 0 0 100000 (z_k16_n03_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n03_002 : wideNumer (10^18) plan_k16_n03_002 100000 z_k16_n03_002 a_k16_n03_002 = some 11398061305045693595376141618585600000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n03_002 : Chopped (scaleRows 100000 z_k16_n03_002) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 23 0 0 100000 (z_k16_n03_002 i))) ((11398061305045693595376141618585600000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000) := by
  rw [←height_k16_n03_002]
  exact run_wide (by decide) (by decide) evaluate_k16_n03_002

theorem price_k16_n03_002 (hdet : (fullMatrix (scaleRows 100000 z_k16_n03_002)).det = (997043800000:ℤ) / (100000^3:ℤ)) :
    jac (scaleRows 100000 z_k16_n03_002) * (normVol 2 * ((11398061305045693595376141618585600000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000)) ≤
      (802807727123:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n03_002 hdet (by decide +kernel)

theorem sheet_k16_n03_002 (hf : FiniteKK 16 2) {D_k16_n03_002 : Set (cube 2)} (hmeas : MeasurableSet D_k16_n03_002)
    (hasc : D_k16_n03_002 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k16_n03_002, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 3 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n03_002)).det = (997043800000:ℤ) / (100000^3:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n03_002) ∩ D_k16_n03_002) ≤ (802807727123:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n03_002 100000 z_k16_n03_002 (fun i => ExtD.bitHeight 16 23 0 0 100000 (z_k16_n03_002 i)) = some 11398061305045693595376141618585600000000000000000000000 := by
    rw [←height_k16_n03_002]
    exact evaluate_k16_n03_002
  have htracks : tracks 16 D_k16_n03_002 (scaleRows 100000 z_k16_n03_002) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 23 0 0 100000 (z_k16_n03_002 i))) := by
    exact ExtD.family3_tracks (k := 16) (T := 23) (q := 0) (r := 0)
      (P := ExtD.parents3_0) (d := 100000) (Z := z_k16_n03_002) (D := D_k16_n03_002)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k16_n03_002 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 11398061305045693595376141618585600000000000000000000000) (A := fun i => ExtD.bitHeight 16 23 0 0 100000 (z_k16_n03_002 i)) (Z := z_k16_n03_002) (D := D_k16_n03_002) (t := plan_k16_n03_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n03_002 htracks
  exact hp.trans (price_k16_n03_002 hdet)

#print axioms rows_k16_n03_002

#print axioms normalized_k16_n03_002

#print axioms height_k16_n03_002

#print axioms evaluate_k16_n03_002

#print axioms chopped_k16_n03_002

#print axioms price_k16_n03_002

#print axioms sheet_k16_n03_002

def z_k16_n03_003 : intRows 3 := ![![17858,41071,41071],![20800,39600,39600],![20800,34740,44460]]

def a_k16_n03_003 : digs 3 := ![-381900000000000,-381900000000000,-381900000000000]

def plan_k16_n03_003 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))))

theorem rows_k16_n03_003 : ∀ i, ∑ j, z_k16_n03_003 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n03_003 : normalized (scaleRows 100000 z_k16_n03_003) :=
  normalized_of_rows (by decide) rows_k16_n03_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n03_003 : a_k16_n03_003 = fun i => ExtD.bitHeight 16 23 0 0 100000 (z_k16_n03_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n03_003 : wideNumer (10^18) plan_k16_n03_003 100000 z_k16_n03_003 a_k16_n03_003 = some 10005271690865890241570926058496000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n03_003 : Chopped (scaleRows 100000 z_k16_n03_003) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 23 0 0 100000 (z_k16_n03_003 i))) ((10005271690865890241570926058496000000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000) := by
  rw [←height_k16_n03_003]
  exact run_wide (by decide) (by decide) evaluate_k16_n03_003

theorem price_k16_n03_003 (hdet : (fullMatrix (scaleRows 100000 z_k16_n03_003)).det = (-1429812000000:ℤ) / (100000^3:ℤ)) :
    jac (scaleRows 100000 z_k16_n03_003) * (normVol 2 * ((10005271690865890241570926058496000000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000)) ≤
      (1010588012050:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n03_003 hdet (by decide +kernel)

theorem sheet_k16_n03_003 (hf : FiniteKK 16 2) {D_k16_n03_003 : Set (cube 2)} (hmeas : MeasurableSet D_k16_n03_003)
    (hasc : D_k16_n03_003 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k16_n03_003, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 3 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n03_003)).det = (-1429812000000:ℤ) / (100000^3:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n03_003) ∩ D_k16_n03_003) ≤ (1010588012050:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n03_003 100000 z_k16_n03_003 (fun i => ExtD.bitHeight 16 23 0 0 100000 (z_k16_n03_003 i)) = some 10005271690865890241570926058496000000000000000000000000 := by
    rw [←height_k16_n03_003]
    exact evaluate_k16_n03_003
  have htracks : tracks 16 D_k16_n03_003 (scaleRows 100000 z_k16_n03_003) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 23 0 0 100000 (z_k16_n03_003 i))) := by
    exact ExtD.family3_tracks (k := 16) (T := 23) (q := 0) (r := 0)
      (P := ExtD.parents3_0) (d := 100000) (Z := z_k16_n03_003) (D := D_k16_n03_003)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k16_n03_003 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 10005271690865890241570926058496000000000000000000000000) (A := fun i => ExtD.bitHeight 16 23 0 0 100000 (z_k16_n03_003 i)) (Z := z_k16_n03_003) (D := D_k16_n03_003) (t := plan_k16_n03_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n03_003 htracks
  exact hp.trans (price_k16_n03_003 hdet)

#print axioms rows_k16_n03_003

#print axioms normalized_k16_n03_003

#print axioms height_k16_n03_003

#print axioms evaluate_k16_n03_003

#print axioms chopped_k16_n03_003

#print axioms price_k16_n03_003

#print axioms sheet_k16_n03_003

def z_k16_n03_004 : intRows 3 := ![![11080,44460,44460],![17858,41071,41071],![17858,37682,44460]]

def a_k16_n03_004 : digs 3 := ![-167100000000000,-167100000000000,-167100000000000]

def plan_k16_n03_004 : MidPlan 3 5 := (.node 0 2 (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k16_n03_004 : ∀ i, ∑ j, z_k16_n03_004 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n03_004 : normalized (scaleRows 100000 z_k16_n03_004) :=
  normalized_of_rows (by decide) rows_k16_n03_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n03_004 : a_k16_n03_004 = fun i => ExtD.bitHeight 16 23 1 0 100000 (z_k16_n03_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n03_004 : wideNumer (10^18) plan_k16_n03_004 100000 z_k16_n03_004 a_k16_n03_004 = some 3732491689349439044858015032934400000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n03_004 : Chopped (scaleRows 100000 z_k16_n03_004) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 23 1 0 100000 (z_k16_n03_004 i))) ((3732491689349439044858015032934400000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000) := by
  rw [←height_k16_n03_004]
  exact run_wide (by decide) (by decide) evaluate_k16_n03_004

theorem price_k16_n03_004 (hdet : (fullMatrix (scaleRows 100000 z_k16_n03_004)).det = (-2297064200000:ℤ) / (100000^3:ℤ)) :
    jac (scaleRows 100000 z_k16_n03_004) * (normVol 2 * ((3732491689349439044858015032934400000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000)) ≤
      (605673121446:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n03_004 hdet (by decide +kernel)

theorem sheet_k16_n03_004 (hf : FiniteKK 16 2) {D_k16_n03_004 : Set (cube 2)} (hmeas : MeasurableSet D_k16_n03_004)
    (hasc : D_k16_n03_004 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k16_n03_004, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 3 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n03_004)).det = (-2297064200000:ℤ) / (100000^3:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n03_004) ∩ D_k16_n03_004) ≤ (605673121446:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n03_004 100000 z_k16_n03_004 (fun i => ExtD.bitHeight 16 23 1 0 100000 (z_k16_n03_004 i)) = some 3732491689349439044858015032934400000000000000000000000 := by
    rw [←height_k16_n03_004]
    exact evaluate_k16_n03_004
  have htracks : tracks 16 D_k16_n03_004 (scaleRows 100000 z_k16_n03_004) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 23 1 0 100000 (z_k16_n03_004 i))) := by
    exact ExtD.family3_tracks (k := 16) (T := 23) (q := 1) (r := 0)
      (P := ExtD.parents3_0) (d := 100000) (Z := z_k16_n03_004) (D := D_k16_n03_004)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k16_n03_004 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 3732491689349439044858015032934400000000000000000000000) (A := fun i => ExtD.bitHeight 16 23 1 0 100000 (z_k16_n03_004 i)) (Z := z_k16_n03_004) (D := D_k16_n03_004) (t := plan_k16_n03_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n03_004 htracks
  exact hp.trans (price_k16_n03_004 hdet)

#print axioms rows_k16_n03_004

#print axioms normalized_k16_n03_004

#print axioms height_k16_n03_004

#print axioms evaluate_k16_n03_004

#print axioms chopped_k16_n03_004

#print axioms price_k16_n03_004

#print axioms sheet_k16_n03_004

set_option maxRecDepth 16384 in
theorem units_k16_n03 : (4459500662636+3555007991400+802807727123+1010588012050+605673121446) = rate 16 1 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k16_n03
    (hdet_k16_n03_000 : (fullMatrix (scaleRows 30000 z_k16_n03_000)).det = (-209392740000:ℤ) / (30000^3:ℤ))
    (hdet_k16_n03_001 : (fullMatrix (scaleRows 15000 z_k16_n03_001)).det = (20557800000:ℤ) / (15000^3:ℤ))
    (hdet_k16_n03_002 : (fullMatrix (scaleRows 100000 z_k16_n03_002)).det = (997043800000:ℤ) / (100000^3:ℤ))
    (hdet_k16_n03_003 : (fullMatrix (scaleRows 100000 z_k16_n03_003)).det = (-1429812000000:ℤ) / (100000^3:ℤ))
    (hdet_k16_n03_004 : (fullMatrix (scaleRows 100000 z_k16_n03_004)).det = (-2297064200000:ℤ) / (100000^3:ℤ)) :
    (jac (scaleRows 30000 z_k16_n03_000) * (normVol 2 * ((732596042530714883656903074680832000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 180000000000000))+jac (scaleRows 15000 z_k16_n03_001) * (normVol 2 * ((185889098716268794188859249219584000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 90000000000000))+jac (scaleRows 100000 z_k16_n03_002) * (normVol 2 * ((11398061305045693595376141618585600000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n03_003) * (normVol 2 * ((10005271690865890241570926058496000000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n03_004) * (normVol 2 * ((3732491689349439044858015032934400000000000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000))) ≤ (rate 16 1:ℝ) / 10^14 := by
  calc
    _ ≤ ((4459500662636:ℝ) / 10^14+(3555007991400:ℝ) / 10^14+(802807727123:ℝ) / 10^14+(1010588012050:ℝ) / 10^14+(605673121446:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (price_k16_n03_000 hdet_k16_n03_000) (price_k16_n03_001 hdet_k16_n03_001)) (price_k16_n03_002 hdet_k16_n03_002)) (price_k16_n03_003 hdet_k16_n03_003)) (price_k16_n03_004 hdet_k16_n03_004)
    _ = _ := by rw [←units_k16_n03]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k16_n03

#print axioms price_group_k16_n03

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k16_n03
    (hf : FiniteKK 16 2)
    {D_k16_n03_000 : Set (cube 2)}
    (hmeas_k16_n03_000 : MeasurableSet D_k16_n03_000)
    (hasc_k16_n03_000 : D_k16_n03_000 ⊆ ascending 2)
    (hgeom_k16_n03_000 : ∀ x ∈ D_k16_n03_000, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 3 0))
    (hdet_k16_n03_000 : (fullMatrix (scaleRows 30000 z_k16_n03_000)).det = (-209392740000:ℤ) / (30000^3:ℤ))
    {D_k16_n03_001 : Set (cube 2)}
    (hmeas_k16_n03_001 : MeasurableSet D_k16_n03_001)
    (hasc_k16_n03_001 : D_k16_n03_001 ⊆ ascending 2)
    (hgeom_k16_n03_001 : ∀ x ∈ D_k16_n03_001, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 3 0))
    (hdet_k16_n03_001 : (fullMatrix (scaleRows 15000 z_k16_n03_001)).det = (20557800000:ℤ) / (15000^3:ℤ))
    {D_k16_n03_002 : Set (cube 2)}
    (hmeas_k16_n03_002 : MeasurableSet D_k16_n03_002)
    (hasc_k16_n03_002 : D_k16_n03_002 ⊆ ascending 2)
    (hgeom_k16_n03_002 : ∀ x ∈ D_k16_n03_002, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 3 0))
    (hdet_k16_n03_002 : (fullMatrix (scaleRows 100000 z_k16_n03_002)).det = (997043800000:ℤ) / (100000^3:ℤ))
    {D_k16_n03_003 : Set (cube 2)}
    (hmeas_k16_n03_003 : MeasurableSet D_k16_n03_003)
    (hasc_k16_n03_003 : D_k16_n03_003 ⊆ ascending 2)
    (hgeom_k16_n03_003 : ∀ x ∈ D_k16_n03_003, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 3 0))
    (hdet_k16_n03_003 : (fullMatrix (scaleRows 100000 z_k16_n03_003)).det = (-1429812000000:ℤ) / (100000^3:ℤ))
    {D_k16_n03_004 : Set (cube 2)}
    (hmeas_k16_n03_004 : MeasurableSet D_k16_n03_004)
    (hasc_k16_n03_004 : D_k16_n03_004 ⊆ ascending 2)
    (hgeom_k16_n03_004 : ∀ x ∈ D_k16_n03_004, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 3 0))
    (hdet_k16_n03_004 : (fullMatrix (scaleRows 100000 z_k16_n03_004)).det = (-2297064200000:ℤ) / (100000^3:ℤ)) :
    (sheet 16 (shell (scaleRows 30000 z_k16_n03_000) ∩ D_k16_n03_000)+sheet 16 (shell (scaleRows 15000 z_k16_n03_001) ∩ D_k16_n03_001)+sheet 16 (shell (scaleRows 100000 z_k16_n03_002) ∩ D_k16_n03_002)+sheet 16 (shell (scaleRows 100000 z_k16_n03_003) ∩ D_k16_n03_003)+sheet 16 (shell (scaleRows 100000 z_k16_n03_004) ∩ D_k16_n03_004)) ≤ (rate 16 1:ℝ) / 10^14 := by
  calc
    _ ≤ ((4459500662636:ℝ) / 10^14+(3555007991400:ℝ) / 10^14+(802807727123:ℝ) / 10^14+(1010588012050:ℝ) / 10^14+(605673121446:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (sheet_k16_n03_000 hf hmeas_k16_n03_000 hasc_k16_n03_000 hgeom_k16_n03_000 hdet_k16_n03_000) (sheet_k16_n03_001 hf hmeas_k16_n03_001 hasc_k16_n03_001 hgeom_k16_n03_001 hdet_k16_n03_001)) (sheet_k16_n03_002 hf hmeas_k16_n03_002 hasc_k16_n03_002 hgeom_k16_n03_002 hdet_k16_n03_002)) (sheet_k16_n03_003 hf hmeas_k16_n03_003 hasc_k16_n03_003 hgeom_k16_n03_003 hdet_k16_n03_003)) (sheet_k16_n03_004 hf hmeas_k16_n03_004 hasc_k16_n03_004 hgeom_k16_n03_004 hdet_k16_n03_004)
    _ = _ := by rw [←units_k16_n03]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k16_n03

end
end PrimeGap37.ExtM

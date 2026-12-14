import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k06_n03_000 : intRows 3 := ![![40000,40000,40000],![34773,34773,50454],![34548,34998,50454]]

def a_k06_n03_000 : digs 3 := ![-792939600000000,-792939600000000,-792939600000000]

def plan_k06_n03_000 : MidPlan 3 5 := (.node 0 2 (.node 0 1 (.node 0 2 (.node 0 1 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 0 1 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k06_n03_000 : ∀ i, ∑ j, z_k06_n03_000 i j = 120000 := by
  decide +kernel

theorem normalized_k06_n03_000 : normalized (scaleRows 120000 z_k06_n03_000) :=
  normalized_of_rows (by decide) rows_k06_n03_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n03_000 : a_k06_n03_000 = fun i => ExtD.bitHeight 6 23 0 0 120000 (z_k06_n03_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n03_000 : wideNumer (10^18) plan_k06_n03_000 120000 z_k06_n03_000 a_k06_n03_000 = some 34202422208967315766287615570424519065600000000000000000 := by
  decide +kernel

theorem chopped_k06_n03_000 : Chopped (scaleRows 120000 z_k06_n03_000) (scaleVec 720000000000000 (fun i => ExtD.bitHeight 6 23 0 0 120000 (z_k06_n03_000 i))) ((34202422208967315766287615570424519065600000000000000000:ℝ) / treeDenom 3 5 (10^18) 720000000000000) := by
  rw [←height_k06_n03_000]
  exact run_wide (by decide) (by decide) evaluate_k06_n03_000

theorem price_k06_n03_000 (hdet : (fullMatrix (scaleRows 120000 z_k06_n03_000)).det = (-282258000000:ℤ) / (120000^3:ℤ)) :
    jac (scaleRows 120000 z_k06_n03_000) * (normVol 2 * ((34202422208967315766287615570424519065600000000000000000:ℝ) / treeDenom 3 5 (10^18) 720000000000000)) ≤
      (274071080337:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n03_000 hdet (by decide +kernel)

theorem sheet_k06_n03_000 (hf : FiniteKK 6 2) {D_k06_n03_000 : Set (cube 2)} (hmeas : MeasurableSet D_k06_n03_000)
    (hasc : D_k06_n03_000 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k06_n03_000, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 6) (finish x) 0 ∧ readsCut 6 (finish x) (ExtD.rankFlag 3 0))
    (hdet : (fullMatrix (scaleRows 120000 z_k06_n03_000)).det = (-282258000000:ℤ) / (120000^3:ℤ)) :
    sheet 6 (shell (scaleRows 120000 z_k06_n03_000) ∩ D_k06_n03_000) ≤ (274071080337:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n03_000 120000 z_k06_n03_000 (fun i => ExtD.bitHeight 6 23 0 0 120000 (z_k06_n03_000 i)) = some 34202422208967315766287615570424519065600000000000000000 := by
    rw [←height_k06_n03_000]
    exact evaluate_k06_n03_000
  have htracks : tracks 6 D_k06_n03_000 (scaleRows 120000 z_k06_n03_000) (scaleVec 720000000000000 (fun i => ExtD.bitHeight 6 23 0 0 120000 (z_k06_n03_000 i))) := by
    exact ExtD.family3_tracks (k := 6) (T := 23) (q := 0) (r := 0)
      (P := ExtD.parents3_0) (d := 120000) (Z := z_k06_n03_000) (D := D_k06_n03_000)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k06_n03_000 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 120000) (e := 720000000000000)
    (c := 34202422208967315766287615570424519065600000000000000000) (A := fun i => ExtD.bitHeight 6 23 0 0 120000 (z_k06_n03_000 i)) (Z := z_k06_n03_000) (D := D_k06_n03_000) (t := plan_k06_n03_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n03_000 htracks
  exact hp.trans (price_k06_n03_000 hdet)

#print axioms rows_k06_n03_000

#print axioms normalized_k06_n03_000

#print axioms height_k06_n03_000

#print axioms evaluate_k06_n03_000

#print axioms chopped_k06_n03_000

#print axioms price_k06_n03_000

#print axioms sheet_k06_n03_000

def z_k06_n03_001 : intRows 3 := ![![20000,20000,20000],![17274,21363,21363],![17274,17499,25227]]

def a_k06_n03_001 : digs 3 := ![-396469800000000,-396469800000000,-396469800000000]

def plan_k06_n03_001 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k06_n03_001 : ∀ i, ∑ j, z_k06_n03_001 i j = 60000 := by
  decide +kernel

theorem normalized_k06_n03_001 : normalized (scaleRows 60000 z_k06_n03_001) :=
  normalized_of_rows (by decide) rows_k06_n03_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n03_001 : a_k06_n03_001 = fun i => ExtD.bitHeight 6 23 0 0 60000 (z_k06_n03_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n03_001 : wideNumer (10^18) plan_k06_n03_001 60000 z_k06_n03_001 a_k06_n03_001 = some 8455067933923085031281338889769625190400000000000000000 := by
  decide +kernel

theorem chopped_k06_n03_001 : Chopped (scaleRows 60000 z_k06_n03_001) (scaleVec 360000000000000 (fun i => ExtD.bitHeight 6 23 0 0 60000 (z_k06_n03_001 i))) ((8455067933923085031281338889769625190400000000000000000:ℝ) / treeDenom 3 5 (10^18) 360000000000000) := by
  rw [←height_k06_n03_001]
  exact run_wide (by decide) (by decide) evaluate_k06_n03_001

theorem price_k06_n03_001 (hdet : (fullMatrix (scaleRows 60000 z_k06_n03_001)).det = (631995840000:ℤ) / (60000^3:ℤ)) :
    jac (scaleRows 60000 z_k06_n03_001) * (normVol 2 * ((8455067933923085031281338889769625190400000000000000000:ℝ) / treeDenom 3 5 (10^18) 360000000000000)) ≤
      (4854465146121:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n03_001 hdet (by decide +kernel)

theorem sheet_k06_n03_001 (hf : FiniteKK 6 2) {D_k06_n03_001 : Set (cube 2)} (hmeas : MeasurableSet D_k06_n03_001)
    (hasc : D_k06_n03_001 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k06_n03_001, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 6) (finish x) 0 ∧ readsCut 6 (finish x) (ExtD.rankFlag 3 0))
    (hdet : (fullMatrix (scaleRows 60000 z_k06_n03_001)).det = (631995840000:ℤ) / (60000^3:ℤ)) :
    sheet 6 (shell (scaleRows 60000 z_k06_n03_001) ∩ D_k06_n03_001) ≤ (4854465146121:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n03_001 60000 z_k06_n03_001 (fun i => ExtD.bitHeight 6 23 0 0 60000 (z_k06_n03_001 i)) = some 8455067933923085031281338889769625190400000000000000000 := by
    rw [←height_k06_n03_001]
    exact evaluate_k06_n03_001
  have htracks : tracks 6 D_k06_n03_001 (scaleRows 60000 z_k06_n03_001) (scaleVec 360000000000000 (fun i => ExtD.bitHeight 6 23 0 0 60000 (z_k06_n03_001 i))) := by
    exact ExtD.family3_tracks (k := 6) (T := 23) (q := 0) (r := 0)
      (P := ExtD.parents3_0) (d := 60000) (Z := z_k06_n03_001) (D := D_k06_n03_001)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k06_n03_001 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 60000) (e := 360000000000000)
    (c := 8455067933923085031281338889769625190400000000000000000) (A := fun i => ExtD.bitHeight 6 23 0 0 60000 (z_k06_n03_001 i)) (Z := z_k06_n03_001) (D := D_k06_n03_001) (t := plan_k06_n03_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n03_001 htracks
  exact hp.trans (price_k06_n03_001 hdet)

#print axioms rows_k06_n03_001

#print axioms normalized_k06_n03_001

#print axioms height_k06_n03_001

#print axioms evaluate_k06_n03_001

#print axioms chopped_k06_n03_001

#print axioms price_k06_n03_001

#print axioms sheet_k06_n03_001

def z_k06_n03_002 : intRows 3 := ![![44786,77607,77607],![44786,71124,84090],![57580,58330,84090]]

def a_k06_n03_002 : digs 3 := ![-112361400000000,-112361400000000,68034000000000]

def plan_k06_n03_002 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))))

theorem rows_k06_n03_002 : ∀ i, ∑ j, z_k06_n03_002 i j = 200000 := by
  decide +kernel

theorem normalized_k06_n03_002 : normalized (scaleRows 200000 z_k06_n03_002) :=
  normalized_of_rows (by decide) rows_k06_n03_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n03_002 : a_k06_n03_002 = fun i => ExtD.bitHeight 6 23 0 1 200000 (z_k06_n03_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n03_002 : wideNumer (10^18) plan_k06_n03_002 200000 z_k06_n03_002 a_k06_n03_002 = some 261437753440241346812389235380838384640000000000000000 := by
  decide +kernel

theorem chopped_k06_n03_002 : Chopped (scaleRows 200000 z_k06_n03_002) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 6 23 0 1 200000 (z_k06_n03_002 i))) ((261437753440241346812389235380838384640000000000000000:ℝ) / treeDenom 3 5 (10^18) 1200000000000000) := by
  rw [←height_k06_n03_002]
  exact run_wide (by decide) (by decide) evaluate_k06_n03_002

theorem price_k06_n03_002 (hdet : (fullMatrix (scaleRows 200000 z_k06_n03_002)).det = (16588700400000:ℤ) / (200000^3:ℤ)) :
    jac (scaleRows 200000 z_k06_n03_002) * (normVol 2 * ((261437753440241346812389235380838384640000000000000000:ℝ) / treeDenom 3 5 (10^18) 1200000000000000)) ≤
      (9574078995:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n03_002 hdet (by decide +kernel)

theorem sheet_k06_n03_002 (hf : FiniteKK 6 2) {D_k06_n03_002 : Set (cube 2)} (hmeas : MeasurableSet D_k06_n03_002)
    (hasc : D_k06_n03_002 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k06_n03_002, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 6) (finish x) 0 ∧ readsCut 6 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 200000 z_k06_n03_002)).det = (16588700400000:ℤ) / (200000^3:ℤ)) :
    sheet 6 (shell (scaleRows 200000 z_k06_n03_002) ∩ D_k06_n03_002) ≤ (9574078995:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n03_002 200000 z_k06_n03_002 (fun i => ExtD.bitHeight 6 23 0 1 200000 (z_k06_n03_002 i)) = some 261437753440241346812389235380838384640000000000000000 := by
    rw [←height_k06_n03_002]
    exact evaluate_k06_n03_002
  have htracks : tracks 6 D_k06_n03_002 (scaleRows 200000 z_k06_n03_002) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 6 23 0 1 200000 (z_k06_n03_002 i))) := by
    exact ExtD.family3_tracks (k := 6) (T := 23) (q := 0) (r := 1)
      (P := ExtD.parents3_0) (d := 200000) (Z := z_k06_n03_002) (D := D_k06_n03_002)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k06_n03_002 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 261437753440241346812389235380838384640000000000000000) (A := fun i => ExtD.bitHeight 6 23 0 1 200000 (z_k06_n03_002 i)) (Z := z_k06_n03_002) (D := D_k06_n03_002) (t := plan_k06_n03_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n03_002 htracks
  exact hp.trans (price_k06_n03_002 hdet)

#print axioms rows_k06_n03_002

#print axioms normalized_k06_n03_002

#print axioms height_k06_n03_002

#print axioms evaluate_k06_n03_002

#print axioms chopped_k06_n03_002

#print axioms price_k06_n03_002

#print axioms sheet_k06_n03_002

def z_k06_n03_003 : intRows 3 := ![![44786,77607,77607],![57580,71210,71210],![57580,58330,84090]]

def a_k06_n03_003 : digs 3 := ![-112361400000000,68034000000000,68034000000000]

def plan_k06_n03_003 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k06_n03_003 : ∀ i, ∑ j, z_k06_n03_003 i j = 200000 := by
  decide +kernel

theorem normalized_k06_n03_003 : normalized (scaleRows 200000 z_k06_n03_003) :=
  normalized_of_rows (by decide) rows_k06_n03_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n03_003 : a_k06_n03_003 = fun i => ExtD.bitHeight 6 23 0 1 200000 (z_k06_n03_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n03_003 : wideNumer (10^18) plan_k06_n03_003 200000 z_k06_n03_003 a_k06_n03_003 = some 103967996314608999404030220712691742720000000000000000 := by
  decide +kernel

theorem chopped_k06_n03_003 : Chopped (scaleRows 200000 z_k06_n03_003) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 6 23 0 1 200000 (z_k06_n03_003 i))) ((103967996314608999404030220712691742720000000000000000:ℝ) / treeDenom 3 5 (10^18) 1200000000000000) := by
  rw [←height_k06_n03_003]
  exact run_wide (by decide) (by decide) evaluate_k06_n03_003

theorem price_k06_n03_003 (hdet : (fullMatrix (scaleRows 200000 z_k06_n03_003)).det = (-32957344000000:ℤ) / (200000^3:ℤ)) :
    jac (scaleRows 200000 z_k06_n03_003) * (normVol 2 * ((103967996314608999404030220712691742720000000000000000:ℝ) / treeDenom 3 5 (10^18) 1200000000000000)) ≤
      (7564290850:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n03_003 hdet (by decide +kernel)

theorem sheet_k06_n03_003 (hf : FiniteKK 6 2) {D_k06_n03_003 : Set (cube 2)} (hmeas : MeasurableSet D_k06_n03_003)
    (hasc : D_k06_n03_003 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k06_n03_003, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 6) (finish x) 0 ∧ readsCut 6 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 200000 z_k06_n03_003)).det = (-32957344000000:ℤ) / (200000^3:ℤ)) :
    sheet 6 (shell (scaleRows 200000 z_k06_n03_003) ∩ D_k06_n03_003) ≤ (7564290850:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n03_003 200000 z_k06_n03_003 (fun i => ExtD.bitHeight 6 23 0 1 200000 (z_k06_n03_003 i)) = some 103967996314608999404030220712691742720000000000000000 := by
    rw [←height_k06_n03_003]
    exact evaluate_k06_n03_003
  have htracks : tracks 6 D_k06_n03_003 (scaleRows 200000 z_k06_n03_003) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 6 23 0 1 200000 (z_k06_n03_003 i))) := by
    exact ExtD.family3_tracks (k := 6) (T := 23) (q := 0) (r := 1)
      (P := ExtD.parents3_0) (d := 200000) (Z := z_k06_n03_003) (D := D_k06_n03_003)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k06_n03_003 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 103967996314608999404030220712691742720000000000000000) (A := fun i => ExtD.bitHeight 6 23 0 1 200000 (z_k06_n03_003 i)) (Z := z_k06_n03_003) (D := D_k06_n03_003) (t := plan_k06_n03_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n03_003 htracks
  exact hp.trans (price_k06_n03_003 hdet)

#print axioms rows_k06_n03_003

#print axioms normalized_k06_n03_003

#print axioms height_k06_n03_003

#print axioms evaluate_k06_n03_003

#print axioms chopped_k06_n03_003

#print axioms price_k06_n03_003

#print axioms sheet_k06_n03_003

def z_k06_n03_004 : intRows 3 := ![![44786,77607,77607],![44786,71124,84090],![41600,74310,84090]]

def a_k06_n03_004 : digs 3 := ![-121961400000000,-121961400000000,-166884000000000]

def plan_k06_n03_004 : MidPlan 3 5 := (.node 0 1 (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 1 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))))

theorem rows_k06_n03_004 : ∀ i, ∑ j, z_k06_n03_004 i j = 200000 := by
  decide +kernel

theorem normalized_k06_n03_004 : normalized (scaleRows 200000 z_k06_n03_004) :=
  normalized_of_rows (by decide) rows_k06_n03_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n03_004 : a_k06_n03_004 = fun i => ExtD.bitHeight 6 23 1 1 200000 (z_k06_n03_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n03_004 : wideNumer (10^18) plan_k06_n03_004 200000 z_k06_n03_004 a_k06_n03_004 = some 1116079752189465482505348514959644405760000000000000000 := by
  decide +kernel

theorem chopped_k06_n03_004 : Chopped (scaleRows 200000 z_k06_n03_004) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 6 23 1 1 200000 (z_k06_n03_004 i))) ((1116079752189465482505348514959644405760000000000000000:ℝ) / treeDenom 3 5 (10^18) 1200000000000000) := by
  rw [←height_k06_n03_004]
  exact run_wide (by decide) (by decide) evaluate_k06_n03_004

theorem price_k06_n03_004 (hdet : (fullMatrix (scaleRows 200000 z_k06_n03_004)).det = (-4130967600000:ℤ) / (200000^3:ℤ)) :
    jac (scaleRows 200000 z_k06_n03_004) * (normVol 2 * ((1116079752189465482505348514959644405760000000000000000:ℝ) / treeDenom 3 5 (10^18) 1200000000000000)) ≤
      (10178021359:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n03_004 hdet (by decide +kernel)

theorem sheet_k06_n03_004 (hf : FiniteKK 6 2) {D_k06_n03_004 : Set (cube 2)} (hmeas : MeasurableSet D_k06_n03_004)
    (hasc : D_k06_n03_004 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k06_n03_004, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 6) (finish x) 1 ∧ readsCut 6 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 200000 z_k06_n03_004)).det = (-4130967600000:ℤ) / (200000^3:ℤ)) :
    sheet 6 (shell (scaleRows 200000 z_k06_n03_004) ∩ D_k06_n03_004) ≤ (10178021359:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n03_004 200000 z_k06_n03_004 (fun i => ExtD.bitHeight 6 23 1 1 200000 (z_k06_n03_004 i)) = some 1116079752189465482505348514959644405760000000000000000 := by
    rw [←height_k06_n03_004]
    exact evaluate_k06_n03_004
  have htracks : tracks 6 D_k06_n03_004 (scaleRows 200000 z_k06_n03_004) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 6 23 1 1 200000 (z_k06_n03_004 i))) := by
    exact ExtD.family3_tracks (k := 6) (T := 23) (q := 1) (r := 1)
      (P := ExtD.parents3_0) (d := 200000) (Z := z_k06_n03_004) (D := D_k06_n03_004)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k06_n03_004 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 1116079752189465482505348514959644405760000000000000000) (A := fun i => ExtD.bitHeight 6 23 1 1 200000 (z_k06_n03_004 i)) (Z := z_k06_n03_004) (D := D_k06_n03_004) (t := plan_k06_n03_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n03_004 htracks
  exact hp.trans (price_k06_n03_004 hdet)

#print axioms rows_k06_n03_004

#print axioms normalized_k06_n03_004

#print axioms height_k06_n03_004

#print axioms evaluate_k06_n03_004

#print axioms chopped_k06_n03_004

#print axioms price_k06_n03_004

#print axioms sheet_k06_n03_004

def z_k06_n03_005 : intRows 3 := ![![44786,77607,77607],![41600,79200,79200],![41600,74310,84090]]

def a_k06_n03_005 : digs 3 := ![-121961400000000,-166884000000000,-166884000000000]

def plan_k06_n03_005 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))))

theorem rows_k06_n03_005 : ∀ i, ∑ j, z_k06_n03_005 i j = 200000 := by
  decide +kernel

theorem normalized_k06_n03_005 : normalized (scaleRows 200000 z_k06_n03_005) :=
  normalized_of_rows (by decide) rows_k06_n03_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n03_005 : a_k06_n03_005 = fun i => ExtD.bitHeight 6 23 1 1 200000 (z_k06_n03_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n03_005 : wideNumer (10^18) plan_k06_n03_005 200000 z_k06_n03_005 a_k06_n03_005 = some 1384215180225429901018218432406488069120000000000000000 := by
  decide +kernel

theorem chopped_k06_n03_005 : Chopped (scaleRows 200000 z_k06_n03_005) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 6 23 1 1 200000 (z_k06_n03_005 i))) ((1384215180225429901018218432406488069120000000000000000:ℝ) / treeDenom 3 5 (10^18) 1200000000000000) := by
  rw [←height_k06_n03_005]
  exact run_wide (by decide) (by decide) evaluate_k06_n03_005

theorem price_k06_n03_005 (hdet : (fullMatrix (scaleRows 200000 z_k06_n03_005)).det = (3115908000000:ℤ) / (200000^3:ℤ)) :
    jac (scaleRows 200000 z_k06_n03_005) * (normVol 2 * ((1384215180225429901018218432406488069120000000000000000:ℝ) / treeDenom 3 5 (10^18) 1200000000000000)) ≤
      (9521482507:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n03_005 hdet (by decide +kernel)

theorem sheet_k06_n03_005 (hf : FiniteKK 6 2) {D_k06_n03_005 : Set (cube 2)} (hmeas : MeasurableSet D_k06_n03_005)
    (hasc : D_k06_n03_005 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k06_n03_005, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 6) (finish x) 1 ∧ readsCut 6 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 200000 z_k06_n03_005)).det = (3115908000000:ℤ) / (200000^3:ℤ)) :
    sheet 6 (shell (scaleRows 200000 z_k06_n03_005) ∩ D_k06_n03_005) ≤ (9521482507:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n03_005 200000 z_k06_n03_005 (fun i => ExtD.bitHeight 6 23 1 1 200000 (z_k06_n03_005 i)) = some 1384215180225429901018218432406488069120000000000000000 := by
    rw [←height_k06_n03_005]
    exact evaluate_k06_n03_005
  have htracks : tracks 6 D_k06_n03_005 (scaleRows 200000 z_k06_n03_005) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 6 23 1 1 200000 (z_k06_n03_005 i))) := by
    exact ExtD.family3_tracks (k := 6) (T := 23) (q := 1) (r := 1)
      (P := ExtD.parents3_0) (d := 200000) (Z := z_k06_n03_005) (D := D_k06_n03_005)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k06_n03_005 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 1384215180225429901018218432406488069120000000000000000) (A := fun i => ExtD.bitHeight 6 23 1 1 200000 (z_k06_n03_005 i)) (Z := z_k06_n03_005) (D := D_k06_n03_005) (t := plan_k06_n03_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n03_005 htracks
  exact hp.trans (price_k06_n03_005 hdet)

#print axioms rows_k06_n03_005

#print axioms normalized_k06_n03_005

#print axioms height_k06_n03_005

#print axioms evaluate_k06_n03_005

#print axioms chopped_k06_n03_005

#print axioms price_k06_n03_005

#print axioms sheet_k06_n03_005

def z_k06_n03_006 : intRows 3 := ![![3182,8409,8409],![4160,7920,7920],![4160,7431,8409]]

def a_k06_n03_006 : digs 3 := ![-30478200000000,-16688400000000,-16688400000000]

def plan_k06_n03_006 : MidPlan 3 5 := (.node 0 2 (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k06_n03_006 : ∀ i, ∑ j, z_k06_n03_006 i j = 20000 := by
  decide +kernel

theorem normalized_k06_n03_006 : normalized (scaleRows 20000 z_k06_n03_006) :=
  normalized_of_rows (by decide) rows_k06_n03_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k06_n03_006 : a_k06_n03_006 = fun i => ExtD.bitHeight 6 23 1 1 20000 (z_k06_n03_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k06_n03_006 : wideNumer (10^18) plan_k06_n03_006 20000 z_k06_n03_006 a_k06_n03_006 = some 36717815652288328618430235073511523840000000000000000 := by
  decide +kernel

theorem chopped_k06_n03_006 : Chopped (scaleRows 20000 z_k06_n03_006) (scaleVec 120000000000000 (fun i => ExtD.bitHeight 6 23 1 1 20000 (z_k06_n03_006 i))) ((36717815652288328618430235073511523840000000000000000:ℝ) / treeDenom 3 5 (10^18) 120000000000000) := by
  rw [←height_k06_n03_006]
  exact run_wide (by decide) (by decide) evaluate_k06_n03_006

theorem price_k06_n03_006 (hdet : (fullMatrix (scaleRows 20000 z_k06_n03_006)).det = (-9564840000:ℤ) / (20000^3:ℤ)) :
    jac (scaleRows 20000 z_k06_n03_006) * (normVol 2 * ((36717815652288328618430235073511523840000000000000000:ℝ) / treeDenom 3 5 (10^18) 120000000000000)) ≤
      (77530196831:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k06_n03_006 hdet (by decide +kernel)

theorem sheet_k06_n03_006 (hf : FiniteKK 6 2) {D_k06_n03_006 : Set (cube 2)} (hmeas : MeasurableSet D_k06_n03_006)
    (hasc : D_k06_n03_006 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k06_n03_006, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 6) (finish x) 1 ∧ readsCut 6 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 20000 z_k06_n03_006)).det = (-9564840000:ℤ) / (20000^3:ℤ)) :
    sheet 6 (shell (scaleRows 20000 z_k06_n03_006) ∩ D_k06_n03_006) ≤ (77530196831:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k06_n03_006 20000 z_k06_n03_006 (fun i => ExtD.bitHeight 6 23 1 1 20000 (z_k06_n03_006 i)) = some 36717815652288328618430235073511523840000000000000000 := by
    rw [←height_k06_n03_006]
    exact evaluate_k06_n03_006
  have htracks : tracks 6 D_k06_n03_006 (scaleRows 20000 z_k06_n03_006) (scaleVec 120000000000000 (fun i => ExtD.bitHeight 6 23 1 1 20000 (z_k06_n03_006 i))) := by
    exact ExtD.family3_tracks (k := 6) (T := 23) (q := 1) (r := 1)
      (P := ExtD.parents3_0) (d := 20000) (Z := z_k06_n03_006) (D := D_k06_n03_006)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k06_n03_006 hasc hgeom
  have hp := price_wide (k := 6) (P := (10^18 : ℤ)) (d := 20000) (e := 120000000000000)
    (c := 36717815652288328618430235073511523840000000000000000) (A := fun i => ExtD.bitHeight 6 23 1 1 20000 (z_k06_n03_006 i)) (Z := z_k06_n03_006) (D := D_k06_n03_006) (t := plan_k06_n03_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k06_n03_006 htracks
  exact hp.trans (price_k06_n03_006 hdet)

#print axioms rows_k06_n03_006

#print axioms normalized_k06_n03_006

#print axioms height_k06_n03_006

#print axioms evaluate_k06_n03_006

#print axioms chopped_k06_n03_006

#print axioms price_k06_n03_006

#print axioms sheet_k06_n03_006

set_option maxRecDepth 16384 in
theorem units_k06_n03 : (274071080337+4854465146121+9574078995+7564290850+10178021359+9521482507+77530196831) = rate 6 1 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k06_n03
    (hdet_k06_n03_000 : (fullMatrix (scaleRows 120000 z_k06_n03_000)).det = (-282258000000:ℤ) / (120000^3:ℤ))
    (hdet_k06_n03_001 : (fullMatrix (scaleRows 60000 z_k06_n03_001)).det = (631995840000:ℤ) / (60000^3:ℤ))
    (hdet_k06_n03_002 : (fullMatrix (scaleRows 200000 z_k06_n03_002)).det = (16588700400000:ℤ) / (200000^3:ℤ))
    (hdet_k06_n03_003 : (fullMatrix (scaleRows 200000 z_k06_n03_003)).det = (-32957344000000:ℤ) / (200000^3:ℤ))
    (hdet_k06_n03_004 : (fullMatrix (scaleRows 200000 z_k06_n03_004)).det = (-4130967600000:ℤ) / (200000^3:ℤ))
    (hdet_k06_n03_005 : (fullMatrix (scaleRows 200000 z_k06_n03_005)).det = (3115908000000:ℤ) / (200000^3:ℤ))
    (hdet_k06_n03_006 : (fullMatrix (scaleRows 20000 z_k06_n03_006)).det = (-9564840000:ℤ) / (20000^3:ℤ)) :
    (jac (scaleRows 120000 z_k06_n03_000) * (normVol 2 * ((34202422208967315766287615570424519065600000000000000000:ℝ) / treeDenom 3 5 (10^18) 720000000000000))+jac (scaleRows 60000 z_k06_n03_001) * (normVol 2 * ((8455067933923085031281338889769625190400000000000000000:ℝ) / treeDenom 3 5 (10^18) 360000000000000))+jac (scaleRows 200000 z_k06_n03_002) * (normVol 2 * ((261437753440241346812389235380838384640000000000000000:ℝ) / treeDenom 3 5 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k06_n03_003) * (normVol 2 * ((103967996314608999404030220712691742720000000000000000:ℝ) / treeDenom 3 5 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k06_n03_004) * (normVol 2 * ((1116079752189465482505348514959644405760000000000000000:ℝ) / treeDenom 3 5 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k06_n03_005) * (normVol 2 * ((1384215180225429901018218432406488069120000000000000000:ℝ) / treeDenom 3 5 (10^18) 1200000000000000))+jac (scaleRows 20000 z_k06_n03_006) * (normVol 2 * ((36717815652288328618430235073511523840000000000000000:ℝ) / treeDenom 3 5 (10^18) 120000000000000))) ≤ (rate 6 1:ℝ) / 10^14 := by
  calc
    _ ≤ ((274071080337:ℝ) / 10^14+(4854465146121:ℝ) / 10^14+(9574078995:ℝ) / 10^14+(7564290850:ℝ) / 10^14+(10178021359:ℝ) / 10^14+(9521482507:ℝ) / 10^14+(77530196831:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k06_n03_000 hdet_k06_n03_000) (price_k06_n03_001 hdet_k06_n03_001)) (price_k06_n03_002 hdet_k06_n03_002)) (price_k06_n03_003 hdet_k06_n03_003)) (price_k06_n03_004 hdet_k06_n03_004)) (price_k06_n03_005 hdet_k06_n03_005)) (price_k06_n03_006 hdet_k06_n03_006)
    _ = _ := by rw [←units_k06_n03]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k06_n03

#print axioms price_group_k06_n03

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k06_n03
    (hf : FiniteKK 6 2)
    {D_k06_n03_000 : Set (cube 2)}
    (hmeas_k06_n03_000 : MeasurableSet D_k06_n03_000)
    (hasc_k06_n03_000 : D_k06_n03_000 ⊆ ascending 2)
    (hgeom_k06_n03_000 : ∀ x ∈ D_k06_n03_000, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 6) (finish x) 0 ∧ readsCut 6 (finish x) (ExtD.rankFlag 3 0))
    (hdet_k06_n03_000 : (fullMatrix (scaleRows 120000 z_k06_n03_000)).det = (-282258000000:ℤ) / (120000^3:ℤ))
    {D_k06_n03_001 : Set (cube 2)}
    (hmeas_k06_n03_001 : MeasurableSet D_k06_n03_001)
    (hasc_k06_n03_001 : D_k06_n03_001 ⊆ ascending 2)
    (hgeom_k06_n03_001 : ∀ x ∈ D_k06_n03_001, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 6) (finish x) 0 ∧ readsCut 6 (finish x) (ExtD.rankFlag 3 0))
    (hdet_k06_n03_001 : (fullMatrix (scaleRows 60000 z_k06_n03_001)).det = (631995840000:ℤ) / (60000^3:ℤ))
    {D_k06_n03_002 : Set (cube 2)}
    (hmeas_k06_n03_002 : MeasurableSet D_k06_n03_002)
    (hasc_k06_n03_002 : D_k06_n03_002 ⊆ ascending 2)
    (hgeom_k06_n03_002 : ∀ x ∈ D_k06_n03_002, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 6) (finish x) 0 ∧ readsCut 6 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k06_n03_002 : (fullMatrix (scaleRows 200000 z_k06_n03_002)).det = (16588700400000:ℤ) / (200000^3:ℤ))
    {D_k06_n03_003 : Set (cube 2)}
    (hmeas_k06_n03_003 : MeasurableSet D_k06_n03_003)
    (hasc_k06_n03_003 : D_k06_n03_003 ⊆ ascending 2)
    (hgeom_k06_n03_003 : ∀ x ∈ D_k06_n03_003, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 6) (finish x) 0 ∧ readsCut 6 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k06_n03_003 : (fullMatrix (scaleRows 200000 z_k06_n03_003)).det = (-32957344000000:ℤ) / (200000^3:ℤ))
    {D_k06_n03_004 : Set (cube 2)}
    (hmeas_k06_n03_004 : MeasurableSet D_k06_n03_004)
    (hasc_k06_n03_004 : D_k06_n03_004 ⊆ ascending 2)
    (hgeom_k06_n03_004 : ∀ x ∈ D_k06_n03_004, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 6) (finish x) 1 ∧ readsCut 6 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k06_n03_004 : (fullMatrix (scaleRows 200000 z_k06_n03_004)).det = (-4130967600000:ℤ) / (200000^3:ℤ))
    {D_k06_n03_005 : Set (cube 2)}
    (hmeas_k06_n03_005 : MeasurableSet D_k06_n03_005)
    (hasc_k06_n03_005 : D_k06_n03_005 ⊆ ascending 2)
    (hgeom_k06_n03_005 : ∀ x ∈ D_k06_n03_005, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 6) (finish x) 1 ∧ readsCut 6 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k06_n03_005 : (fullMatrix (scaleRows 200000 z_k06_n03_005)).det = (3115908000000:ℤ) / (200000^3:ℤ))
    {D_k06_n03_006 : Set (cube 2)}
    (hmeas_k06_n03_006 : MeasurableSet D_k06_n03_006)
    (hasc_k06_n03_006 : D_k06_n03_006 ⊆ ascending 2)
    (hgeom_k06_n03_006 : ∀ x ∈ D_k06_n03_006, densityKK 6 x ≠ 0 → ExtD.holds 6 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 6) (finish x) 1 ∧ readsCut 6 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k06_n03_006 : (fullMatrix (scaleRows 20000 z_k06_n03_006)).det = (-9564840000:ℤ) / (20000^3:ℤ)) :
    (sheet 6 (shell (scaleRows 120000 z_k06_n03_000) ∩ D_k06_n03_000)+sheet 6 (shell (scaleRows 60000 z_k06_n03_001) ∩ D_k06_n03_001)+sheet 6 (shell (scaleRows 200000 z_k06_n03_002) ∩ D_k06_n03_002)+sheet 6 (shell (scaleRows 200000 z_k06_n03_003) ∩ D_k06_n03_003)+sheet 6 (shell (scaleRows 200000 z_k06_n03_004) ∩ D_k06_n03_004)+sheet 6 (shell (scaleRows 200000 z_k06_n03_005) ∩ D_k06_n03_005)+sheet 6 (shell (scaleRows 20000 z_k06_n03_006) ∩ D_k06_n03_006)) ≤ (rate 6 1:ℝ) / 10^14 := by
  calc
    _ ≤ ((274071080337:ℝ) / 10^14+(4854465146121:ℝ) / 10^14+(9574078995:ℝ) / 10^14+(7564290850:ℝ) / 10^14+(10178021359:ℝ) / 10^14+(9521482507:ℝ) / 10^14+(77530196831:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k06_n03_000 hf hmeas_k06_n03_000 hasc_k06_n03_000 hgeom_k06_n03_000 hdet_k06_n03_000) (sheet_k06_n03_001 hf hmeas_k06_n03_001 hasc_k06_n03_001 hgeom_k06_n03_001 hdet_k06_n03_001)) (sheet_k06_n03_002 hf hmeas_k06_n03_002 hasc_k06_n03_002 hgeom_k06_n03_002 hdet_k06_n03_002)) (sheet_k06_n03_003 hf hmeas_k06_n03_003 hasc_k06_n03_003 hgeom_k06_n03_003 hdet_k06_n03_003)) (sheet_k06_n03_004 hf hmeas_k06_n03_004 hasc_k06_n03_004 hgeom_k06_n03_004 hdet_k06_n03_004)) (sheet_k06_n03_005 hf hmeas_k06_n03_005 hasc_k06_n03_005 hgeom_k06_n03_005 hdet_k06_n03_005)) (sheet_k06_n03_006 hf hmeas_k06_n03_006 hasc_k06_n03_006 hgeom_k06_n03_006 hdet_k06_n03_006)
    _ = _ := by rw [←units_k06_n03]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k06_n03

end
end PrimeGap37.ExtM

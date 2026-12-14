import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k10_n03_000 : intRows 3 := ![![40000,40000,40000],![34401,34401,51198],![32604,36198,51198]]

def a_k10_n03_000 : digs 3 := ![-690046920000000,-690046920000000,-690046920000000]

def plan_k10_n03_000 : MidPlan 3 5 := (.node 0 2 (.node 0 1 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 0 1 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k10_n03_000 : ∀ i, ∑ j, z_k10_n03_000 i j = 120000 := by
  decide +kernel

theorem normalized_k10_n03_000 : normalized (scaleRows 120000 z_k10_n03_000) :=
  normalized_of_rows (by decide) rows_k10_n03_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n03_000 : a_k10_n03_000 = fun i => ExtD.bitHeight 10 23 0 0 120000 (z_k10_n03_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n03_000 : wideNumer (10^18) plan_k10_n03_000 120000 z_k10_n03_000 a_k10_n03_000 = some 26005868814060190405167667666257254842368000000000000000 := by
  decide +kernel

theorem chopped_k10_n03_000 : Chopped (scaleRows 120000 z_k10_n03_000) (scaleVec 720000000000000 (fun i => ExtD.bitHeight 10 23 0 0 120000 (z_k10_n03_000 i))) ((26005868814060190405167667666257254842368000000000000000:ℝ) / treeDenom 3 5 (10^18) 720000000000000) := by
  rw [←height_k10_n03_000]
  exact run_wide (by decide) (by decide) evaluate_k10_n03_000

theorem price_k10_n03_000 (hdet : (fullMatrix (scaleRows 120000 z_k10_n03_000)).det = (-2414736720000:ℤ) / (120000^3:ℤ)) :
    jac (scaleRows 120000 z_k10_n03_000) * (normVol 2 * ((26005868814060190405167667666257254842368000000000000000:ℝ) / treeDenom 3 5 (10^18) 720000000000000)) ≤
      (1782794319931:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n03_000 hdet (by decide +kernel)

theorem sheet_k10_n03_000 (hf : FiniteKK 10 2) {D_k10_n03_000 : Set (cube 2)} (hmeas : MeasurableSet D_k10_n03_000)
    (hasc : D_k10_n03_000 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k10_n03_000, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 10) (finish x) 0 ∧ readsCut 10 (finish x) (ExtD.rankFlag 3 0))
    (hdet : (fullMatrix (scaleRows 120000 z_k10_n03_000)).det = (-2414736720000:ℤ) / (120000^3:ℤ)) :
    sheet 10 (shell (scaleRows 120000 z_k10_n03_000) ∩ D_k10_n03_000) ≤ (1782794319931:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n03_000 120000 z_k10_n03_000 (fun i => ExtD.bitHeight 10 23 0 0 120000 (z_k10_n03_000 i)) = some 26005868814060190405167667666257254842368000000000000000 := by
    rw [←height_k10_n03_000]
    exact evaluate_k10_n03_000
  have htracks : tracks 10 D_k10_n03_000 (scaleRows 120000 z_k10_n03_000) (scaleVec 720000000000000 (fun i => ExtD.bitHeight 10 23 0 0 120000 (z_k10_n03_000 i))) := by
    exact ExtD.family3_tracks (k := 10) (T := 23) (q := 0) (r := 0)
      (P := ExtD.parents3_0) (d := 120000) (Z := z_k10_n03_000) (D := D_k10_n03_000)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k10_n03_000 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 120000) (e := 720000000000000)
    (c := 26005868814060190405167667666257254842368000000000000000) (A := fun i => ExtD.bitHeight 10 23 0 0 120000 (z_k10_n03_000 i)) (Z := z_k10_n03_000) (D := D_k10_n03_000) (t := plan_k10_n03_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n03_000 htracks
  exact hp.trans (price_k10_n03_000 hdet)

#print axioms rows_k10_n03_000

#print axioms normalized_k10_n03_000

#print axioms height_k10_n03_000

#print axioms evaluate_k10_n03_000

#print axioms chopped_k10_n03_000

#print axioms price_k10_n03_000

#print axioms sheet_k10_n03_000

def z_k10_n03_001 : intRows 3 := ![![20000,20000,20000],![16302,21849,21849],![16302,18099,25599]]

def a_k10_n03_001 : digs 3 := ![-345023460000000,-345023460000000,-345023460000000]

def plan_k10_n03_001 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k10_n03_001 : ∀ i, ∑ j, z_k10_n03_001 i j = 60000 := by
  decide +kernel

theorem normalized_k10_n03_001 : normalized (scaleRows 60000 z_k10_n03_001) :=
  normalized_of_rows (by decide) rows_k10_n03_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n03_001 : a_k10_n03_001 = fun i => ExtD.bitHeight 10 23 0 0 60000 (z_k10_n03_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n03_001 : wideNumer (10^18) plan_k10_n03_001 60000 z_k10_n03_001 a_k10_n03_001 = some 6440988355563288344530751582609607745536000000000000000 := by
  decide +kernel

theorem chopped_k10_n03_001 : Chopped (scaleRows 60000 z_k10_n03_001) (scaleVec 360000000000000 (fun i => ExtD.bitHeight 10 23 0 0 60000 (z_k10_n03_001 i))) ((6440988355563288344530751582609607745536000000000000000:ℝ) / treeDenom 3 5 (10^18) 360000000000000) := by
  rw [←height_k10_n03_001]
  exact run_wide (by decide) (by decide) evaluate_k10_n03_001

theorem price_k10_n03_001 (hdet : (fullMatrix (scaleRows 60000 z_k10_n03_001)).det = (832050000000:ℤ) / (60000^3:ℤ)) :
    jac (scaleRows 60000 z_k10_n03_001) * (normVol 2 * ((6440988355563288344530751582609607745536000000000000000:ℝ) / treeDenom 3 5 (10^18) 360000000000000)) ≤
      (4868688680441:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n03_001 hdet (by decide +kernel)

theorem sheet_k10_n03_001 (hf : FiniteKK 10 2) {D_k10_n03_001 : Set (cube 2)} (hmeas : MeasurableSet D_k10_n03_001)
    (hasc : D_k10_n03_001 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k10_n03_001, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 10) (finish x) 0 ∧ readsCut 10 (finish x) (ExtD.rankFlag 3 0))
    (hdet : (fullMatrix (scaleRows 60000 z_k10_n03_001)).det = (832050000000:ℤ) / (60000^3:ℤ)) :
    sheet 10 (shell (scaleRows 60000 z_k10_n03_001) ∩ D_k10_n03_001) ≤ (4868688680441:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n03_001 60000 z_k10_n03_001 (fun i => ExtD.bitHeight 10 23 0 0 60000 (z_k10_n03_001 i)) = some 6440988355563288344530751582609607745536000000000000000 := by
    rw [←height_k10_n03_001]
    exact evaluate_k10_n03_001
  have htracks : tracks 10 D_k10_n03_001 (scaleRows 60000 z_k10_n03_001) (scaleVec 360000000000000 (fun i => ExtD.bitHeight 10 23 0 0 60000 (z_k10_n03_001 i))) := by
    exact ExtD.family3_tracks (k := 10) (T := 23) (q := 0) (r := 0)
      (P := ExtD.parents3_0) (d := 60000) (Z := z_k10_n03_001) (D := D_k10_n03_001)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k10_n03_001 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 60000) (e := 360000000000000)
    (c := 6440988355563288344530751582609607745536000000000000000) (A := fun i => ExtD.bitHeight 10 23 0 0 60000 (z_k10_n03_001 i)) (Z := z_k10_n03_001) (D := D_k10_n03_001) (t := plan_k10_n03_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n03_001 htracks
  exact hp.trans (price_k10_n03_001 hdet)

#print axioms rows_k10_n03_001

#print axioms normalized_k10_n03_001

#print axioms height_k10_n03_001

#print axioms evaluate_k10_n03_001

#print axioms chopped_k10_n03_001

#print axioms price_k10_n03_001

#print axioms sheet_k10_n03_001

def z_k10_n03_002 : intRows 3 := ![![42546,78727,78727],![42546,72124,85330],![54340,60330,85330]]

def a_k10_n03_002 : digs 3 := ![-113994660000000,-113994660000000,-24478200000000]

def plan_k10_n03_002 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))))

theorem rows_k10_n03_002 : ∀ i, ∑ j, z_k10_n03_002 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n03_002 : normalized (scaleRows 200000 z_k10_n03_002) :=
  normalized_of_rows (by decide) rows_k10_n03_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n03_002 : a_k10_n03_002 = fun i => ExtD.bitHeight 10 23 0 1 200000 (z_k10_n03_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n03_002 : wideNumer (10^18) plan_k10_n03_002 200000 z_k10_n03_002 a_k10_n03_002 = some 440328012380170735066376033225558242368000000000000000 := by
  decide +kernel

theorem chopped_k10_n03_002 : Chopped (scaleRows 200000 z_k10_n03_002) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 23 0 1 200000 (z_k10_n03_002 i))) ((440328012380170735066376033225558242368000000000000000:ℝ) / treeDenom 3 5 (10^18) 1200000000000000) := by
  rw [←height_k10_n03_002]
  exact run_wide (by decide) (by decide) evaluate_k10_n03_002

theorem price_k10_n03_002 (hdet : (fullMatrix (scaleRows 200000 z_k10_n03_002)).det = (15575156400000:ℤ) / (200000^3:ℤ)) :
    jac (scaleRows 200000 z_k10_n03_002) * (normVol 2 * ((440328012380170735066376033225558242368000000000000000:ℝ) / treeDenom 3 5 (10^18) 1200000000000000)) ≤
      (15139971972:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n03_002 hdet (by decide +kernel)

theorem sheet_k10_n03_002 (hf : FiniteKK 10 2) {D_k10_n03_002 : Set (cube 2)} (hmeas : MeasurableSet D_k10_n03_002)
    (hasc : D_k10_n03_002 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k10_n03_002, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 10) (finish x) 0 ∧ readsCut 10 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n03_002)).det = (15575156400000:ℤ) / (200000^3:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n03_002) ∩ D_k10_n03_002) ≤ (15139971972:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n03_002 200000 z_k10_n03_002 (fun i => ExtD.bitHeight 10 23 0 1 200000 (z_k10_n03_002 i)) = some 440328012380170735066376033225558242368000000000000000 := by
    rw [←height_k10_n03_002]
    exact evaluate_k10_n03_002
  have htracks : tracks 10 D_k10_n03_002 (scaleRows 200000 z_k10_n03_002) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 23 0 1 200000 (z_k10_n03_002 i))) := by
    exact ExtD.family3_tracks (k := 10) (T := 23) (q := 0) (r := 1)
      (P := ExtD.parents3_0) (d := 200000) (Z := z_k10_n03_002) (D := D_k10_n03_002)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k10_n03_002 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 440328012380170735066376033225558242368000000000000000) (A := fun i => ExtD.bitHeight 10 23 0 1 200000 (z_k10_n03_002 i)) (Z := z_k10_n03_002) (D := D_k10_n03_002) (t := plan_k10_n03_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n03_002 htracks
  exact hp.trans (price_k10_n03_002 hdet)

#print axioms rows_k10_n03_002

#print axioms normalized_k10_n03_002

#print axioms height_k10_n03_002

#print axioms evaluate_k10_n03_002

#print axioms chopped_k10_n03_002

#print axioms price_k10_n03_002

#print axioms sheet_k10_n03_002

def z_k10_n03_003 : intRows 3 := ![![42546,78727,78727],![54340,72830,72830],![54340,60330,85330]]

def a_k10_n03_003 : digs 3 := ![-113994660000000,-24478200000000,-24478200000000]

def plan_k10_n03_003 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k10_n03_003 : ∀ i, ∑ j, z_k10_n03_003 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n03_003 : normalized (scaleRows 200000 z_k10_n03_003) :=
  normalized_of_rows (by decide) rows_k10_n03_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n03_003 : a_k10_n03_003 = fun i => ExtD.bitHeight 10 23 0 1 200000 (z_k10_n03_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n03_003 : wideNumer (10^18) plan_k10_n03_003 200000 z_k10_n03_003 a_k10_n03_003 = some 193178330433642948350236394881703111654400000000000000 := by
  decide +kernel

theorem chopped_k10_n03_003 : Chopped (scaleRows 200000 z_k10_n03_003) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 23 0 1 200000 (z_k10_n03_003 i))) ((193178330433642948350236394881703111654400000000000000:ℝ) / treeDenom 3 5 (10^18) 1200000000000000) := by
  rw [←height_k10_n03_003]
  exact run_wide (by decide) (by decide) evaluate_k10_n03_003

theorem price_k10_n03_003 (hdet : (fullMatrix (scaleRows 200000 z_k10_n03_003)).det = (-29485000000000:ℤ) / (200000^3:ℤ)) :
    jac (scaleRows 200000 z_k10_n03_003) * (normVol 2 * ((193178330433642948350236394881703111654400000000000000:ℝ) / treeDenom 3 5 (10^18) 1200000000000000)) ≤
      (12574070191:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n03_003 hdet (by decide +kernel)

theorem sheet_k10_n03_003 (hf : FiniteKK 10 2) {D_k10_n03_003 : Set (cube 2)} (hmeas : MeasurableSet D_k10_n03_003)
    (hasc : D_k10_n03_003 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k10_n03_003, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 10) (finish x) 0 ∧ readsCut 10 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n03_003)).det = (-29485000000000:ℤ) / (200000^3:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n03_003) ∩ D_k10_n03_003) ≤ (12574070191:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n03_003 200000 z_k10_n03_003 (fun i => ExtD.bitHeight 10 23 0 1 200000 (z_k10_n03_003 i)) = some 193178330433642948350236394881703111654400000000000000 := by
    rw [←height_k10_n03_003]
    exact evaluate_k10_n03_003
  have htracks : tracks 10 D_k10_n03_003 (scaleRows 200000 z_k10_n03_003) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 23 0 1 200000 (z_k10_n03_003 i))) := by
    exact ExtD.family3_tracks (k := 10) (T := 23) (q := 0) (r := 1)
      (P := ExtD.parents3_0) (d := 200000) (Z := z_k10_n03_003) (D := D_k10_n03_003)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k10_n03_003 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 193178330433642948350236394881703111654400000000000000) (A := fun i => ExtD.bitHeight 10 23 0 1 200000 (z_k10_n03_003 i)) (Z := z_k10_n03_003) (D := D_k10_n03_003) (t := plan_k10_n03_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n03_003 htracks
  exact hp.trans (price_k10_n03_003 hdet)

#print axioms rows_k10_n03_003

#print axioms normalized_k10_n03_003

#print axioms height_k10_n03_003

#print axioms evaluate_k10_n03_003

#print axioms chopped_k10_n03_003

#print axioms price_k10_n03_003

#print axioms sheet_k10_n03_003

def z_k10_n03_004 : intRows 3 := ![![42546,78727,78727],![42546,72124,85330],![41600,73070,85330]]

def a_k10_n03_004 : digs 3 := ![-257994660000000,-257994660000000,-265174800000000]

def plan_k10_n03_004 : MidPlan 3 5 := (.node 0 1 (.node 0 1 (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 0 1 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 0 1 (.node 0 1 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))))

theorem rows_k10_n03_004 : ∀ i, ∑ j, z_k10_n03_004 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n03_004 : normalized (scaleRows 200000 z_k10_n03_004) :=
  normalized_of_rows (by decide) rows_k10_n03_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n03_004 : a_k10_n03_004 = fun i => ExtD.bitHeight 10 23 1 1 200000 (z_k10_n03_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n03_004 : wideNumer (10^18) plan_k10_n03_004 200000 z_k10_n03_004 a_k10_n03_004 = some 4071876871249320227142109733393602072790400000000000000 := by
  decide +kernel

theorem chopped_k10_n03_004 : Chopped (scaleRows 200000 z_k10_n03_004) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 23 1 1 200000 (z_k10_n03_004 i))) ((4071876871249320227142109733393602072790400000000000000:ℝ) / treeDenom 3 5 (10^18) 1200000000000000) := by
  rw [←height_k10_n03_004]
  exact run_wide (by decide) (by decide) evaluate_k10_n03_004

theorem price_k10_n03_004 (hdet : (fullMatrix (scaleRows 200000 z_k10_n03_004)).det = (-1249287600000:ℤ) / (200000^3:ℤ)) :
    jac (scaleRows 200000 z_k10_n03_004) * (normVol 2 * ((4071876871249320227142109733393602072790400000000000000:ℝ) / treeDenom 3 5 (10^18) 1200000000000000)) ≤
      (11229835802:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n03_004 hdet (by decide +kernel)

theorem sheet_k10_n03_004 (hf : FiniteKK 10 2) {D_k10_n03_004 : Set (cube 2)} (hmeas : MeasurableSet D_k10_n03_004)
    (hasc : D_k10_n03_004 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k10_n03_004, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 10) (finish x) 1 ∧ readsCut 10 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n03_004)).det = (-1249287600000:ℤ) / (200000^3:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n03_004) ∩ D_k10_n03_004) ≤ (11229835802:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n03_004 200000 z_k10_n03_004 (fun i => ExtD.bitHeight 10 23 1 1 200000 (z_k10_n03_004 i)) = some 4071876871249320227142109733393602072790400000000000000 := by
    rw [←height_k10_n03_004]
    exact evaluate_k10_n03_004
  have htracks : tracks 10 D_k10_n03_004 (scaleRows 200000 z_k10_n03_004) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 23 1 1 200000 (z_k10_n03_004 i))) := by
    exact ExtD.family3_tracks (k := 10) (T := 23) (q := 1) (r := 1)
      (P := ExtD.parents3_0) (d := 200000) (Z := z_k10_n03_004) (D := D_k10_n03_004)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k10_n03_004 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 4071876871249320227142109733393602072790400000000000000) (A := fun i => ExtD.bitHeight 10 23 1 1 200000 (z_k10_n03_004 i)) (Z := z_k10_n03_004) (D := D_k10_n03_004) (t := plan_k10_n03_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n03_004 htracks
  exact hp.trans (price_k10_n03_004 hdet)

#print axioms rows_k10_n03_004

#print axioms normalized_k10_n03_004

#print axioms height_k10_n03_004

#print axioms evaluate_k10_n03_004

#print axioms chopped_k10_n03_004

#print axioms price_k10_n03_004

#print axioms sheet_k10_n03_004

def z_k10_n03_005 : intRows 3 := ![![42546,78727,78727],![41600,79200,79200],![41600,73070,85330]]

def a_k10_n03_005 : digs 3 := ![-257994660000000,-265174800000000,-265174800000000]

def plan_k10_n03_005 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)))) (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))))

theorem rows_k10_n03_005 : ∀ i, ∑ j, z_k10_n03_005 i j = 200000 := by
  decide +kernel

theorem normalized_k10_n03_005 : normalized (scaleRows 200000 z_k10_n03_005) :=
  normalized_of_rows (by decide) rows_k10_n03_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n03_005 : a_k10_n03_005 = fun i => ExtD.bitHeight 10 23 1 1 200000 (z_k10_n03_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n03_005 : wideNumer (10^18) plan_k10_n03_005 200000 z_k10_n03_005 a_k10_n03_005 = some 4152188340658990568654296834747767700867200000000000000 := by
  decide +kernel

theorem chopped_k10_n03_005 : Chopped (scaleRows 200000 z_k10_n03_005) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 23 1 1 200000 (z_k10_n03_005 i))) ((4152188340658990568654296834747767700867200000000000000:ℝ) / treeDenom 3 5 (10^18) 1200000000000000) := by
  rw [←height_k10_n03_005]
  exact run_wide (by decide) (by decide) evaluate_k10_n03_005

theorem price_k10_n03_005 (hdet : (fullMatrix (scaleRows 200000 z_k10_n03_005)).det = (1159796000000:ℤ) / (200000^3:ℤ)) :
    jac (scaleRows 200000 z_k10_n03_005) * (normVol 2 * ((4152188340658990568654296834747767700867200000000000000:ℝ) / treeDenom 3 5 (10^18) 1200000000000000)) ≤
      (10631021369:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n03_005 hdet (by decide +kernel)

theorem sheet_k10_n03_005 (hf : FiniteKK 10 2) {D_k10_n03_005 : Set (cube 2)} (hmeas : MeasurableSet D_k10_n03_005)
    (hasc : D_k10_n03_005 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k10_n03_005, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 10) (finish x) 1 ∧ readsCut 10 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 200000 z_k10_n03_005)).det = (1159796000000:ℤ) / (200000^3:ℤ)) :
    sheet 10 (shell (scaleRows 200000 z_k10_n03_005) ∩ D_k10_n03_005) ≤ (10631021369:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n03_005 200000 z_k10_n03_005 (fun i => ExtD.bitHeight 10 23 1 1 200000 (z_k10_n03_005 i)) = some 4152188340658990568654296834747767700867200000000000000 := by
    rw [←height_k10_n03_005]
    exact evaluate_k10_n03_005
  have htracks : tracks 10 D_k10_n03_005 (scaleRows 200000 z_k10_n03_005) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 10 23 1 1 200000 (z_k10_n03_005 i))) := by
    exact ExtD.family3_tracks (k := 10) (T := 23) (q := 1) (r := 1)
      (P := ExtD.parents3_0) (d := 200000) (Z := z_k10_n03_005) (D := D_k10_n03_005)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k10_n03_005 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 4152188340658990568654296834747767700867200000000000000) (A := fun i => ExtD.bitHeight 10 23 1 1 200000 (z_k10_n03_005 i)) (Z := z_k10_n03_005) (D := D_k10_n03_005) (t := plan_k10_n03_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n03_005 htracks
  exact hp.trans (price_k10_n03_005 hdet)

#print axioms rows_k10_n03_005

#print axioms normalized_k10_n03_005

#print axioms height_k10_n03_005

#print axioms evaluate_k10_n03_005

#print axioms chopped_k10_n03_005

#print axioms price_k10_n03_005

#print axioms sheet_k10_n03_005

def z_k10_n03_006 : intRows 3 := ![![2934,8533,8533],![4160,7920,7920],![4160,7307,8533]]

def a_k10_n03_006 : digs 3 := ![-35822820000000,-26517480000000,-26517480000000]

def plan_k10_n03_006 : MidPlan 3 5 := (.node 0 2 (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k10_n03_006 : ∀ i, ∑ j, z_k10_n03_006 i j = 20000 := by
  decide +kernel

theorem normalized_k10_n03_006 : normalized (scaleRows 20000 z_k10_n03_006) :=
  normalized_of_rows (by decide) rows_k10_n03_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k10_n03_006 : a_k10_n03_006 = fun i => ExtD.bitHeight 10 23 1 1 20000 (z_k10_n03_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k10_n03_006 : wideNumer (10^18) plan_k10_n03_006 20000 z_k10_n03_006 a_k10_n03_006 = some 73495006717026044209287941451017640345600000000000000 := by
  decide +kernel

theorem chopped_k10_n03_006 : Chopped (scaleRows 20000 z_k10_n03_006) (scaleVec 120000000000000 (fun i => ExtD.bitHeight 10 23 1 1 20000 (z_k10_n03_006 i))) ((73495006717026044209287941451017640345600000000000000:ℝ) / treeDenom 3 5 (10^18) 120000000000000) := by
  rw [←height_k10_n03_006]
  exact run_wide (by decide) (by decide) evaluate_k10_n03_006

theorem price_k10_n03_006 (hdet : (fullMatrix (scaleRows 20000 z_k10_n03_006)).det = (-15030760000:ℤ) / (20000^3:ℤ)) :
    jac (scaleRows 20000 z_k10_n03_006) * (normVol 2 * ((73495006717026044209287941451017640345600000000000000:ℝ) / treeDenom 3 5 (10^18) 120000000000000)) ≤
      (243868167128:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k10_n03_006 hdet (by decide +kernel)

theorem sheet_k10_n03_006 (hf : FiniteKK 10 2) {D_k10_n03_006 : Set (cube 2)} (hmeas : MeasurableSet D_k10_n03_006)
    (hasc : D_k10_n03_006 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k10_n03_006, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 10) (finish x) 1 ∧ readsCut 10 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 20000 z_k10_n03_006)).det = (-15030760000:ℤ) / (20000^3:ℤ)) :
    sheet 10 (shell (scaleRows 20000 z_k10_n03_006) ∩ D_k10_n03_006) ≤ (243868167128:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k10_n03_006 20000 z_k10_n03_006 (fun i => ExtD.bitHeight 10 23 1 1 20000 (z_k10_n03_006 i)) = some 73495006717026044209287941451017640345600000000000000 := by
    rw [←height_k10_n03_006]
    exact evaluate_k10_n03_006
  have htracks : tracks 10 D_k10_n03_006 (scaleRows 20000 z_k10_n03_006) (scaleVec 120000000000000 (fun i => ExtD.bitHeight 10 23 1 1 20000 (z_k10_n03_006 i))) := by
    exact ExtD.family3_tracks (k := 10) (T := 23) (q := 1) (r := 1)
      (P := ExtD.parents3_0) (d := 20000) (Z := z_k10_n03_006) (D := D_k10_n03_006)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k10_n03_006 hasc hgeom
  have hp := price_wide (k := 10) (P := (10^18 : ℤ)) (d := 20000) (e := 120000000000000)
    (c := 73495006717026044209287941451017640345600000000000000) (A := fun i => ExtD.bitHeight 10 23 1 1 20000 (z_k10_n03_006 i)) (Z := z_k10_n03_006) (D := D_k10_n03_006) (t := plan_k10_n03_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k10_n03_006 htracks
  exact hp.trans (price_k10_n03_006 hdet)

#print axioms rows_k10_n03_006

#print axioms normalized_k10_n03_006

#print axioms height_k10_n03_006

#print axioms evaluate_k10_n03_006

#print axioms chopped_k10_n03_006

#print axioms price_k10_n03_006

#print axioms sheet_k10_n03_006

set_option maxRecDepth 16384 in
theorem units_k10_n03 : (1782794319931+4868688680441+15139971972+12574070191+11229835802+10631021369+243868167128) = rate 10 1 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k10_n03
    (hdet_k10_n03_000 : (fullMatrix (scaleRows 120000 z_k10_n03_000)).det = (-2414736720000:ℤ) / (120000^3:ℤ))
    (hdet_k10_n03_001 : (fullMatrix (scaleRows 60000 z_k10_n03_001)).det = (832050000000:ℤ) / (60000^3:ℤ))
    (hdet_k10_n03_002 : (fullMatrix (scaleRows 200000 z_k10_n03_002)).det = (15575156400000:ℤ) / (200000^3:ℤ))
    (hdet_k10_n03_003 : (fullMatrix (scaleRows 200000 z_k10_n03_003)).det = (-29485000000000:ℤ) / (200000^3:ℤ))
    (hdet_k10_n03_004 : (fullMatrix (scaleRows 200000 z_k10_n03_004)).det = (-1249287600000:ℤ) / (200000^3:ℤ))
    (hdet_k10_n03_005 : (fullMatrix (scaleRows 200000 z_k10_n03_005)).det = (1159796000000:ℤ) / (200000^3:ℤ))
    (hdet_k10_n03_006 : (fullMatrix (scaleRows 20000 z_k10_n03_006)).det = (-15030760000:ℤ) / (20000^3:ℤ)) :
    (jac (scaleRows 120000 z_k10_n03_000) * (normVol 2 * ((26005868814060190405167667666257254842368000000000000000:ℝ) / treeDenom 3 5 (10^18) 720000000000000))+jac (scaleRows 60000 z_k10_n03_001) * (normVol 2 * ((6440988355563288344530751582609607745536000000000000000:ℝ) / treeDenom 3 5 (10^18) 360000000000000))+jac (scaleRows 200000 z_k10_n03_002) * (normVol 2 * ((440328012380170735066376033225558242368000000000000000:ℝ) / treeDenom 3 5 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n03_003) * (normVol 2 * ((193178330433642948350236394881703111654400000000000000:ℝ) / treeDenom 3 5 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n03_004) * (normVol 2 * ((4071876871249320227142109733393602072790400000000000000:ℝ) / treeDenom 3 5 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k10_n03_005) * (normVol 2 * ((4152188340658990568654296834747767700867200000000000000:ℝ) / treeDenom 3 5 (10^18) 1200000000000000))+jac (scaleRows 20000 z_k10_n03_006) * (normVol 2 * ((73495006717026044209287941451017640345600000000000000:ℝ) / treeDenom 3 5 (10^18) 120000000000000))) ≤ (rate 10 1:ℝ) / 10^14 := by
  calc
    _ ≤ ((1782794319931:ℝ) / 10^14+(4868688680441:ℝ) / 10^14+(15139971972:ℝ) / 10^14+(12574070191:ℝ) / 10^14+(11229835802:ℝ) / 10^14+(10631021369:ℝ) / 10^14+(243868167128:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k10_n03_000 hdet_k10_n03_000) (price_k10_n03_001 hdet_k10_n03_001)) (price_k10_n03_002 hdet_k10_n03_002)) (price_k10_n03_003 hdet_k10_n03_003)) (price_k10_n03_004 hdet_k10_n03_004)) (price_k10_n03_005 hdet_k10_n03_005)) (price_k10_n03_006 hdet_k10_n03_006)
    _ = _ := by rw [←units_k10_n03]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k10_n03

#print axioms price_group_k10_n03

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k10_n03
    (hf : FiniteKK 10 2)
    {D_k10_n03_000 : Set (cube 2)}
    (hmeas_k10_n03_000 : MeasurableSet D_k10_n03_000)
    (hasc_k10_n03_000 : D_k10_n03_000 ⊆ ascending 2)
    (hgeom_k10_n03_000 : ∀ x ∈ D_k10_n03_000, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 10) (finish x) 0 ∧ readsCut 10 (finish x) (ExtD.rankFlag 3 0))
    (hdet_k10_n03_000 : (fullMatrix (scaleRows 120000 z_k10_n03_000)).det = (-2414736720000:ℤ) / (120000^3:ℤ))
    {D_k10_n03_001 : Set (cube 2)}
    (hmeas_k10_n03_001 : MeasurableSet D_k10_n03_001)
    (hasc_k10_n03_001 : D_k10_n03_001 ⊆ ascending 2)
    (hgeom_k10_n03_001 : ∀ x ∈ D_k10_n03_001, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 10) (finish x) 0 ∧ readsCut 10 (finish x) (ExtD.rankFlag 3 0))
    (hdet_k10_n03_001 : (fullMatrix (scaleRows 60000 z_k10_n03_001)).det = (832050000000:ℤ) / (60000^3:ℤ))
    {D_k10_n03_002 : Set (cube 2)}
    (hmeas_k10_n03_002 : MeasurableSet D_k10_n03_002)
    (hasc_k10_n03_002 : D_k10_n03_002 ⊆ ascending 2)
    (hgeom_k10_n03_002 : ∀ x ∈ D_k10_n03_002, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 10) (finish x) 0 ∧ readsCut 10 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k10_n03_002 : (fullMatrix (scaleRows 200000 z_k10_n03_002)).det = (15575156400000:ℤ) / (200000^3:ℤ))
    {D_k10_n03_003 : Set (cube 2)}
    (hmeas_k10_n03_003 : MeasurableSet D_k10_n03_003)
    (hasc_k10_n03_003 : D_k10_n03_003 ⊆ ascending 2)
    (hgeom_k10_n03_003 : ∀ x ∈ D_k10_n03_003, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 10) (finish x) 0 ∧ readsCut 10 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k10_n03_003 : (fullMatrix (scaleRows 200000 z_k10_n03_003)).det = (-29485000000000:ℤ) / (200000^3:ℤ))
    {D_k10_n03_004 : Set (cube 2)}
    (hmeas_k10_n03_004 : MeasurableSet D_k10_n03_004)
    (hasc_k10_n03_004 : D_k10_n03_004 ⊆ ascending 2)
    (hgeom_k10_n03_004 : ∀ x ∈ D_k10_n03_004, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 10) (finish x) 1 ∧ readsCut 10 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k10_n03_004 : (fullMatrix (scaleRows 200000 z_k10_n03_004)).det = (-1249287600000:ℤ) / (200000^3:ℤ))
    {D_k10_n03_005 : Set (cube 2)}
    (hmeas_k10_n03_005 : MeasurableSet D_k10_n03_005)
    (hasc_k10_n03_005 : D_k10_n03_005 ⊆ ascending 2)
    (hgeom_k10_n03_005 : ∀ x ∈ D_k10_n03_005, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 10) (finish x) 1 ∧ readsCut 10 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k10_n03_005 : (fullMatrix (scaleRows 200000 z_k10_n03_005)).det = (1159796000000:ℤ) / (200000^3:ℤ))
    {D_k10_n03_006 : Set (cube 2)}
    (hmeas_k10_n03_006 : MeasurableSet D_k10_n03_006)
    (hasc_k10_n03_006 : D_k10_n03_006 ⊆ ascending 2)
    (hgeom_k10_n03_006 : ∀ x ∈ D_k10_n03_006, densityKK 10 x ≠ 0 → ExtD.holds 10 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 10) (finish x) 1 ∧ readsCut 10 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k10_n03_006 : (fullMatrix (scaleRows 20000 z_k10_n03_006)).det = (-15030760000:ℤ) / (20000^3:ℤ)) :
    (sheet 10 (shell (scaleRows 120000 z_k10_n03_000) ∩ D_k10_n03_000)+sheet 10 (shell (scaleRows 60000 z_k10_n03_001) ∩ D_k10_n03_001)+sheet 10 (shell (scaleRows 200000 z_k10_n03_002) ∩ D_k10_n03_002)+sheet 10 (shell (scaleRows 200000 z_k10_n03_003) ∩ D_k10_n03_003)+sheet 10 (shell (scaleRows 200000 z_k10_n03_004) ∩ D_k10_n03_004)+sheet 10 (shell (scaleRows 200000 z_k10_n03_005) ∩ D_k10_n03_005)+sheet 10 (shell (scaleRows 20000 z_k10_n03_006) ∩ D_k10_n03_006)) ≤ (rate 10 1:ℝ) / 10^14 := by
  calc
    _ ≤ ((1782794319931:ℝ) / 10^14+(4868688680441:ℝ) / 10^14+(15139971972:ℝ) / 10^14+(12574070191:ℝ) / 10^14+(11229835802:ℝ) / 10^14+(10631021369:ℝ) / 10^14+(243868167128:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k10_n03_000 hf hmeas_k10_n03_000 hasc_k10_n03_000 hgeom_k10_n03_000 hdet_k10_n03_000) (sheet_k10_n03_001 hf hmeas_k10_n03_001 hasc_k10_n03_001 hgeom_k10_n03_001 hdet_k10_n03_001)) (sheet_k10_n03_002 hf hmeas_k10_n03_002 hasc_k10_n03_002 hgeom_k10_n03_002 hdet_k10_n03_002)) (sheet_k10_n03_003 hf hmeas_k10_n03_003 hasc_k10_n03_003 hgeom_k10_n03_003 hdet_k10_n03_003)) (sheet_k10_n03_004 hf hmeas_k10_n03_004 hasc_k10_n03_004 hgeom_k10_n03_004 hdet_k10_n03_004)) (sheet_k10_n03_005 hf hmeas_k10_n03_005 hasc_k10_n03_005 hgeom_k10_n03_005 hdet_k10_n03_005)) (sheet_k10_n03_006 hf hmeas_k10_n03_006 hasc_k10_n03_006 hgeom_k10_n03_006 hdet_k10_n03_006)
    _ = _ := by rw [←units_k10_n03]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k10_n03

end
end PrimeGap37.ExtM

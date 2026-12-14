import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k16_n04_000 : intRows 4 := ![![2223,2223,2223,3331],![2080,2080,2080,3760],![2080,2223,2223,3474],![2080,2080,2366,3474]]

def a_k16_n04_000 : digs 4 := ![-12299220000000,-1411200000000,-8669880000000,-8669880000000]

def plan_k16_n04_000 : MidPlan 4 4 := (.node 0 1 (.node 1 3 (.node 0 3 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k16_n04_000 : ∀ i, ∑ j, z_k16_n04_000 i j = 10000 := by
  decide +kernel

theorem normalized_k16_n04_000 : normalized (scaleRows 10000 z_k16_n04_000) :=
  normalized_of_rows (by decide) rows_k16_n04_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n04_000 : a_k16_n04_000 = fun i => ExtD.bitHeight 16 383 0 0 10000 (z_k16_n04_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n04_000 : wideNumer (10^18) plan_k16_n04_000 10000 z_k16_n04_000 a_k16_n04_000 = some 8736955909417876372930122293151128793600000000000000 := by
  decide +kernel

theorem chopped_k16_n04_000 : Chopped (scaleRows 10000 z_k16_n04_000) (scaleVec 60000000000000 (fun i => ExtD.bitHeight 16 383 0 0 10000 (z_k16_n04_000 i))) ((8736955909417876372930122293151128793600000000000000:ℝ) / treeDenom 4 4 (10^18) 60000000000000) := by
  rw [←height_k16_n04_000]
  exact run_wide (by decide) (by decide) evaluate_k16_n04_000

theorem price_k16_n04_000 (hdet : (fullMatrix (scaleRows 10000 z_k16_n04_000)).det = (58484140000:ℤ) / (10000^4:ℤ)) :
    jac (scaleRows 10000 z_k16_n04_000) * (normVol 3 * ((8736955909417876372930122293151128793600000000000000:ℝ) / treeDenom 4 4 (10^18) 60000000000000)) ≤
      (481286087:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n04_000 hdet (by decide +kernel)

theorem sheet_k16_n04_000 (hf : FiniteKK 16 3) {D_k16_n04_000 : Set (cube 3)} (hmeas : MeasurableSet D_k16_n04_000)
    (hasc : D_k16_n04_000 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k16_n04_000, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 10000 z_k16_n04_000)).det = (58484140000:ℤ) / (10000^4:ℤ)) :
    sheet 16 (shell (scaleRows 10000 z_k16_n04_000) ∩ D_k16_n04_000) ≤ (481286087:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n04_000 10000 z_k16_n04_000 (fun i => ExtD.bitHeight 16 383 0 0 10000 (z_k16_n04_000 i)) = some 8736955909417876372930122293151128793600000000000000 := by
    rw [←height_k16_n04_000]
    exact evaluate_k16_n04_000
  have htracks : tracks 16 D_k16_n04_000 (scaleRows 10000 z_k16_n04_000) (scaleVec 60000000000000 (fun i => ExtD.bitHeight 16 383 0 0 10000 (z_k16_n04_000 i))) := by
    exact ExtD.family4_tracks (k := 16) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 10000) (Z := z_k16_n04_000) (D := D_k16_n04_000)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k16_n04_000 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 10000) (e := 60000000000000)
    (c := 8736955909417876372930122293151128793600000000000000) (A := fun i => ExtD.bitHeight 16 383 0 0 10000 (z_k16_n04_000 i)) (Z := z_k16_n04_000) (D := D_k16_n04_000) (t := plan_k16_n04_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n04_000 htracks
  exact hp.trans (price_k16_n04_000 hdet)

#print axioms rows_k16_n04_000

#print axioms normalized_k16_n04_000

#print axioms height_k16_n04_000

#print axioms evaluate_k16_n04_000

#print axioms chopped_k16_n04_000

#print axioms price_k16_n04_000

#print axioms sheet_k16_n04_000

def z_k16_n04_001 : intRows 4 := ![![8929,11115,11115,18841],![10400,10400,10400,18800],![10400,11115,11115,17370],![10400,10400,11830,17370]]

def a_k16_n04_001 : digs 4 := ![-6015420000000,-7056000000000,-43349400000000,-43349400000000]

def plan_k16_n04_001 : MidPlan 4 4 := (.node 0 3 (.node 1 3 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k16_n04_001 : ∀ i, ∑ j, z_k16_n04_001 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n04_001 : normalized (scaleRows 50000 z_k16_n04_001) :=
  normalized_of_rows (by decide) rows_k16_n04_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n04_001 : a_k16_n04_001 = fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n04_001 : wideNumer (10^18) plan_k16_n04_001 50000 z_k16_n04_001 a_k16_n04_001 = some 102563942655349812432780081127559550182400000000000000 := by
  decide +kernel

theorem chopped_k16_n04_001 : Chopped (scaleRows 50000 z_k16_n04_001) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_001 i))) ((102563942655349812432780081127559550182400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k16_n04_001]
  exact run_wide (by decide) (by decide) evaluate_k16_n04_001

theorem price_k16_n04_001 (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_001)).det = (-75201197500000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k16_n04_001) * (normVol 3 * ((102563942655349812432780081127559550182400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (464948117:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n04_001 hdet (by decide +kernel)

theorem sheet_k16_n04_001 (hf : FiniteKK 16 3) {D_k16_n04_001 : Set (cube 3)} (hmeas : MeasurableSet D_k16_n04_001)
    (hasc : D_k16_n04_001 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k16_n04_001, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_001)).det = (-75201197500000:ℤ) / (50000^4:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n04_001) ∩ D_k16_n04_001) ≤ (464948117:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n04_001 50000 z_k16_n04_001 (fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_001 i)) = some 102563942655349812432780081127559550182400000000000000 := by
    rw [←height_k16_n04_001]
    exact evaluate_k16_n04_001
  have htracks : tracks 16 D_k16_n04_001 (scaleRows 50000 z_k16_n04_001) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_001 i))) := by
    exact ExtD.family4_tracks (k := 16) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k16_n04_001) (D := D_k16_n04_001)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k16_n04_001 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 102563942655349812432780081127559550182400000000000000) (A := fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_001 i)) (Z := z_k16_n04_001) (D := D_k16_n04_001) (t := plan_k16_n04_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n04_001 htracks
  exact hp.trans (price_k16_n04_001 hdet)

#print axioms rows_k16_n04_001

#print axioms normalized_k16_n04_001

#print axioms height_k16_n04_001

#print axioms evaluate_k16_n04_001

#print axioms chopped_k16_n04_001

#print axioms price_k16_n04_001

#print axioms sheet_k16_n04_001

def z_k16_n04_002 : intRows 4 := ![![8929,11115,11115,18841],![10400,10400,10400,18800],![10400,10400,11830,17370],![8929,10400,11830,18841]]

def a_k16_n04_002 : digs 4 := ![-6015420000000,-7056000000000,-43349400000000,-6015420000000]

def plan_k16_n04_002 : MidPlan 4 4 := (.node 0 2 (.node 2 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k16_n04_002 : ∀ i, ∑ j, z_k16_n04_002 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n04_002 : normalized (scaleRows 50000 z_k16_n04_002) :=
  normalized_of_rows (by decide) rows_k16_n04_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n04_002 : a_k16_n04_002 = fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n04_002 : wideNumer (10^18) plan_k16_n04_002 50000 z_k16_n04_002 a_k16_n04_002 = some 47264781218526683078554320074198425843200000000000000 := by
  decide +kernel

theorem chopped_k16_n04_002 : Chopped (scaleRows 50000 z_k16_n04_002) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_002 i))) ((47264781218526683078554320074198425843200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k16_n04_002]
  exact run_wide (by decide) (by decide) evaluate_k16_n04_002

theorem price_k16_n04_002 (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_002)).det = (-75201197500000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k16_n04_002) * (normVol 3 * ((47264781218526683078554320074198425843200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (214263127:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n04_002 hdet (by decide +kernel)

theorem sheet_k16_n04_002 (hf : FiniteKK 16 3) {D_k16_n04_002 : Set (cube 3)} (hmeas : MeasurableSet D_k16_n04_002)
    (hasc : D_k16_n04_002 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k16_n04_002, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_002)).det = (-75201197500000:ℤ) / (50000^4:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n04_002) ∩ D_k16_n04_002) ≤ (214263127:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n04_002 50000 z_k16_n04_002 (fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_002 i)) = some 47264781218526683078554320074198425843200000000000000 := by
    rw [←height_k16_n04_002]
    exact evaluate_k16_n04_002
  have htracks : tracks 16 D_k16_n04_002 (scaleRows 50000 z_k16_n04_002) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_002 i))) := by
    exact ExtD.family4_tracks (k := 16) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k16_n04_002) (D := D_k16_n04_002)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k16_n04_002 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 47264781218526683078554320074198425843200000000000000) (A := fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_002 i)) (Z := z_k16_n04_002) (D := D_k16_n04_002) (t := plan_k16_n04_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n04_002 htracks
  exact hp.trans (price_k16_n04_002 hdet)

#print axioms rows_k16_n04_002

#print axioms normalized_k16_n04_002

#print axioms height_k16_n04_002

#print axioms evaluate_k16_n04_002

#print axioms chopped_k16_n04_002

#print axioms price_k16_n04_002

#print axioms sheet_k16_n04_002

def z_k16_n04_003 : intRows 4 := ![![8929,11115,11115,18841],![10400,10400,10400,18800],![8929,10400,10400,20271],![8929,10400,11830,18841]]

def a_k16_n04_003 : digs 4 := ![-6015420000000,-7056000000000,30277980000000,-6015420000000]

def plan_k16_n04_003 : MidPlan 4 4 := (.node 1 2 (.node 2 3 (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 1 3 (.node 2 3 (.node 0 1 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k16_n04_003 : ∀ i, ∑ j, z_k16_n04_003 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n04_003 : normalized (scaleRows 50000 z_k16_n04_003) :=
  normalized_of_rows (by decide) rows_k16_n04_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n04_003 : a_k16_n04_003 = fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n04_003 : wideNumer (10^18) plan_k16_n04_003 50000 z_k16_n04_003 a_k16_n04_003 = some 11419628697824180333502513198368773785600000000000000 := by
  decide +kernel

theorem chopped_k16_n04_003 : Chopped (scaleRows 50000 z_k16_n04_003) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_003 i))) ((11419628697824180333502513198368773785600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k16_n04_003]
  exact run_wide (by decide) (by decide) evaluate_k16_n04_003

theorem price_k16_n04_003 (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_003)).det = (75201197500000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k16_n04_003) * (normVol 3 * ((11419628697824180333502513198368773785600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (51768046:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n04_003 hdet (by decide +kernel)

theorem sheet_k16_n04_003 (hf : FiniteKK 16 3) {D_k16_n04_003 : Set (cube 3)} (hmeas : MeasurableSet D_k16_n04_003)
    (hasc : D_k16_n04_003 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k16_n04_003, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_003)).det = (75201197500000:ℤ) / (50000^4:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n04_003) ∩ D_k16_n04_003) ≤ (51768046:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n04_003 50000 z_k16_n04_003 (fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_003 i)) = some 11419628697824180333502513198368773785600000000000000 := by
    rw [←height_k16_n04_003]
    exact evaluate_k16_n04_003
  have htracks : tracks 16 D_k16_n04_003 (scaleRows 50000 z_k16_n04_003) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_003 i))) := by
    exact ExtD.family4_tracks (k := 16) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k16_n04_003) (D := D_k16_n04_003)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k16_n04_003 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 11419628697824180333502513198368773785600000000000000) (A := fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_003 i)) (Z := z_k16_n04_003) (D := D_k16_n04_003) (t := plan_k16_n04_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n04_003 htracks
  exact hp.trans (price_k16_n04_003 hdet)

#print axioms rows_k16_n04_003

#print axioms normalized_k16_n04_003

#print axioms height_k16_n04_003

#print axioms evaluate_k16_n04_003

#print axioms chopped_k16_n04_003

#print axioms price_k16_n04_003

#print axioms sheet_k16_n04_003

def z_k16_n04_004 : intRows 4 := ![![8929,8929,13301,18841],![10400,10400,10400,18800],![10400,10400,11830,17370],![8929,10400,11830,18841]]

def a_k16_n04_004 : digs 4 := ![-6015420000000,-7056000000000,-43349400000000,-6015420000000]

def plan_k16_n04_004 : MidPlan 4 4 := (.node 0 1 (.node 2 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k16_n04_004 : ∀ i, ∑ j, z_k16_n04_004 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n04_004 : normalized (scaleRows 50000 z_k16_n04_004) :=
  normalized_of_rows (by decide) rows_k16_n04_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n04_004 : a_k16_n04_004 = fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n04_004 : wideNumer (10^18) plan_k16_n04_004 50000 z_k16_n04_004 a_k16_n04_004 = some 50815346241047134697201910337241448960000000000000000 := by
  decide +kernel

theorem chopped_k16_n04_004 : Chopped (scaleRows 50000 z_k16_n04_004) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_004 i))) ((50815346241047134697201910337241448960000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k16_n04_004]
  exact run_wide (by decide) (by decide) evaluate_k16_n04_004

theorem price_k16_n04_004 (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_004)).det = (154714631500000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k16_n04_004) * (normVol 3 * ((50815346241047134697201910337241448960000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (473926841:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n04_004 hdet (by decide +kernel)

theorem sheet_k16_n04_004 (hf : FiniteKK 16 3) {D_k16_n04_004 : Set (cube 3)} (hmeas : MeasurableSet D_k16_n04_004)
    (hasc : D_k16_n04_004 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k16_n04_004, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_004)).det = (154714631500000:ℤ) / (50000^4:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n04_004) ∩ D_k16_n04_004) ≤ (473926841:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n04_004 50000 z_k16_n04_004 (fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_004 i)) = some 50815346241047134697201910337241448960000000000000000 := by
    rw [←height_k16_n04_004]
    exact evaluate_k16_n04_004
  have htracks : tracks 16 D_k16_n04_004 (scaleRows 50000 z_k16_n04_004) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_004 i))) := by
    exact ExtD.family4_tracks (k := 16) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k16_n04_004) (D := D_k16_n04_004)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k16_n04_004 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 50815346241047134697201910337241448960000000000000000) (A := fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_004 i)) (Z := z_k16_n04_004) (D := D_k16_n04_004) (t := plan_k16_n04_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n04_004 htracks
  exact hp.trans (price_k16_n04_004 hdet)

#print axioms rows_k16_n04_004

#print axioms normalized_k16_n04_004

#print axioms height_k16_n04_004

#print axioms evaluate_k16_n04_004

#print axioms chopped_k16_n04_004

#print axioms price_k16_n04_004

#print axioms sheet_k16_n04_004

def z_k16_n04_005 : intRows 4 := ![![8929,8929,13301,18841],![10400,10400,10400,18800],![8929,10400,10400,20271],![8929,10400,11830,18841]]

def a_k16_n04_005 : digs 4 := ![-6015420000000,-7056000000000,30277980000000,-6015420000000]

def plan_k16_n04_005 : MidPlan 4 4 := (.node 0 1 (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k16_n04_005 : ∀ i, ∑ j, z_k16_n04_005 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n04_005 : normalized (scaleRows 50000 z_k16_n04_005) :=
  normalized_of_rows (by decide) rows_k16_n04_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n04_005 : a_k16_n04_005 = fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n04_005 : wideNumer (10^18) plan_k16_n04_005 50000 z_k16_n04_005 a_k16_n04_005 = some 12100765490048500746259937692409089228800000000000000 := by
  decide +kernel

theorem chopped_k16_n04_005 : Chopped (scaleRows 50000 z_k16_n04_005) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_005 i))) ((12100765490048500746259937692409089228800000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k16_n04_005]
  exact run_wide (by decide) (by decide) evaluate_k16_n04_005

theorem price_k16_n04_005 (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_005)).det = (-154714631500000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k16_n04_005) * (normVol 3 * ((12100765490048500746259937692409089228800000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (112857198:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n04_005 hdet (by decide +kernel)

theorem sheet_k16_n04_005 (hf : FiniteKK 16 3) {D_k16_n04_005 : Set (cube 3)} (hmeas : MeasurableSet D_k16_n04_005)
    (hasc : D_k16_n04_005 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k16_n04_005, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_005)).det = (-154714631500000:ℤ) / (50000^4:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n04_005) ∩ D_k16_n04_005) ≤ (112857198:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n04_005 50000 z_k16_n04_005 (fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_005 i)) = some 12100765490048500746259937692409089228800000000000000 := by
    rw [←height_k16_n04_005]
    exact evaluate_k16_n04_005
  have htracks : tracks 16 D_k16_n04_005 (scaleRows 50000 z_k16_n04_005) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_005 i))) := by
    exact ExtD.family4_tracks (k := 16) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k16_n04_005) (D := D_k16_n04_005)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k16_n04_005 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 12100765490048500746259937692409089228800000000000000) (A := fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_005 i)) (Z := z_k16_n04_005) (D := D_k16_n04_005) (t := plan_k16_n04_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n04_005 htracks
  exact hp.trans (price_k16_n04_005 hdet)

#print axioms rows_k16_n04_005

#print axioms normalized_k16_n04_005

#print axioms height_k16_n04_005

#print axioms evaluate_k16_n04_005

#print axioms chopped_k16_n04_005

#print axioms price_k16_n04_005

#print axioms sheet_k16_n04_005

def z_k16_n04_006 : intRows 4 := ![![8929,8929,13301,18841],![10400,10400,10400,18800],![8929,10400,10400,20271],![8929,8929,10400,21742]]

def a_k16_n04_006 : digs 4 := ![-6015420000000,-7056000000000,30277980000000,67611960000000]

def plan_k16_n04_006 : MidPlan 4 4 := (.node 0 3 (.node 1 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k16_n04_006 : ∀ i, ∑ j, z_k16_n04_006 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n04_006 : normalized (scaleRows 50000 z_k16_n04_006) :=
  normalized_of_rows (by decide) rows_k16_n04_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n04_006 : a_k16_n04_006 = fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n04_006 : wideNumer (10^18) plan_k16_n04_006 50000 z_k16_n04_006 a_k16_n04_006 = some 163390250345739746582478202927682038387200000000000000 := by
  decide +kernel

theorem chopped_k16_n04_006 : Chopped (scaleRows 50000 z_k16_n04_006) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_006 i))) ((163390250345739746582478202927682038387200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k16_n04_006]
  exact run_wide (by decide) (by decide) evaluate_k16_n04_006

theorem price_k16_n04_006 (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_006)).det = (313865137050000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k16_n04_006) * (normVol 3 * ((163390250345739746582478202927682038387200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (3091393189:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n04_006 hdet (by decide +kernel)

theorem sheet_k16_n04_006 (hf : FiniteKK 16 3) {D_k16_n04_006 : Set (cube 3)} (hmeas : MeasurableSet D_k16_n04_006)
    (hasc : D_k16_n04_006 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k16_n04_006, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_006)).det = (313865137050000:ℤ) / (50000^4:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n04_006) ∩ D_k16_n04_006) ≤ (3091393189:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n04_006 50000 z_k16_n04_006 (fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_006 i)) = some 163390250345739746582478202927682038387200000000000000 := by
    rw [←height_k16_n04_006]
    exact evaluate_k16_n04_006
  have htracks : tracks 16 D_k16_n04_006 (scaleRows 50000 z_k16_n04_006) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_006 i))) := by
    exact ExtD.family4_tracks (k := 16) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k16_n04_006) (D := D_k16_n04_006)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k16_n04_006 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 163390250345739746582478202927682038387200000000000000) (A := fun i => ExtD.bitHeight 16 383 0 0 50000 (z_k16_n04_006 i)) (Z := z_k16_n04_006) (D := D_k16_n04_006) (t := plan_k16_n04_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n04_006 htracks
  exact hp.trans (price_k16_n04_006 hdet)

#print axioms rows_k16_n04_006

#print axioms normalized_k16_n04_006

#print axioms height_k16_n04_006

#print axioms evaluate_k16_n04_006

#print axioms chopped_k16_n04_006

#print axioms price_k16_n04_006

#print axioms sheet_k16_n04_006

def z_k16_n04_007 : intRows 4 := ![![55540,55540,55540,133380],![53574,56523,56523,133380],![53574,53574,59472,133380],![53574,53574,62400,130452]]

def a_k16_n04_007 : digs 4 := ![479984400000000,479984400000000,479984400000000,405671760000000]

def plan_k16_n04_007 : MidPlan 4 4 := (.node 0 3 (.node 1 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k16_n04_007 : ∀ i, ∑ j, z_k16_n04_007 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n04_007 : normalized (scaleRows 300000 z_k16_n04_007) :=
  normalized_of_rows (by decide) rows_k16_n04_007

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n04_007 : a_k16_n04_007 = fun i => ExtD.bitHeight 16 383 0 0 300000 (z_k16_n04_007 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n04_007 : wideNumer (10^18) plan_k16_n04_007 300000 z_k16_n04_007 a_k16_n04_007 = some 79287034592709592486658992194432365061734400000000000000 := by
  decide +kernel

theorem chopped_k16_n04_007 : Chopped (scaleRows 300000 z_k16_n04_007) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 383 0 0 300000 (z_k16_n04_007 i))) ((79287034592709592486658992194432365061734400000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000) := by
  rw [←height_k16_n04_007]
  exact run_wide (by decide) (by decide) evaluate_k16_n04_007

theorem price_k16_n04_007 (hdet : (fullMatrix (scaleRows 300000 z_k16_n04_007)).det = (-5092729545600000:ℤ) / (300000^4:ℤ)) :
    jac (scaleRows 300000 z_k16_n04_007) * (normVol 3 * ((79287034592709592486658992194432365061734400000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000)) ≤
      (521711386:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n04_007 hdet (by decide +kernel)

theorem sheet_k16_n04_007 (hf : FiniteKK 16 3) {D_k16_n04_007 : Set (cube 3)} (hmeas : MeasurableSet D_k16_n04_007)
    (hasc : D_k16_n04_007 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k16_n04_007, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n04_007)).det = (-5092729545600000:ℤ) / (300000^4:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n04_007) ∩ D_k16_n04_007) ≤ (521711386:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n04_007 300000 z_k16_n04_007 (fun i => ExtD.bitHeight 16 383 0 0 300000 (z_k16_n04_007 i)) = some 79287034592709592486658992194432365061734400000000000000 := by
    rw [←height_k16_n04_007]
    exact evaluate_k16_n04_007
  have htracks : tracks 16 D_k16_n04_007 (scaleRows 300000 z_k16_n04_007) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 383 0 0 300000 (z_k16_n04_007 i))) := by
    exact ExtD.family4_tracks (k := 16) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 300000) (Z := z_k16_n04_007) (D := D_k16_n04_007)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k16_n04_007 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 79287034592709592486658992194432365061734400000000000000) (A := fun i => ExtD.bitHeight 16 383 0 0 300000 (z_k16_n04_007 i)) (Z := z_k16_n04_007) (D := D_k16_n04_007) (t := plan_k16_n04_007)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n04_007 htracks
  exact hp.trans (price_k16_n04_007 hdet)

#print axioms rows_k16_n04_007

#print axioms normalized_k16_n04_007

#print axioms height_k16_n04_007

#print axioms evaluate_k16_n04_007

#print axioms chopped_k16_n04_007

#print axioms price_k16_n04_007

#print axioms sheet_k16_n04_007

def z_k16_n04_008 : intRows 4 := ![![55540,55540,55540,133380],![53574,56523,56523,133380],![53574,62400,62400,121626],![53574,53574,62400,130452]]

def a_k16_n04_008 : digs 4 := ![479984400000000,479984400000000,181667880000000,405671760000000]

def plan_k16_n04_008 : MidPlan 4 4 := (.node 0 2 (.node 1 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 2 3 (.node 1 3 .leaf .leaf) (.node 1 2 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k16_n04_008 : ∀ i, ∑ j, z_k16_n04_008 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n04_008 : normalized (scaleRows 300000 z_k16_n04_008) :=
  normalized_of_rows (by decide) rows_k16_n04_008

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n04_008 : a_k16_n04_008 = fun i => ExtD.bitHeight 16 383 0 0 300000 (z_k16_n04_008 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n04_008 : wideNumer (10^18) plan_k16_n04_008 300000 z_k16_n04_008 a_k16_n04_008 = some 50172228995444652144109382301118860096768000000000000000 := by
  decide +kernel

theorem chopped_k16_n04_008 : Chopped (scaleRows 300000 z_k16_n04_008) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 383 0 0 300000 (z_k16_n04_008 i))) ((50172228995444652144109382301118860096768000000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000) := by
  rw [←height_k16_n04_008]
  exact run_wide (by decide) (by decide) evaluate_k16_n04_008

theorem price_k16_n04_008 (hdet : (fullMatrix (scaleRows 300000 z_k16_n04_008)).det = (30593163099600000:ℤ) / (300000^4:ℤ)) :
    jac (scaleRows 300000 z_k16_n04_008) * (normVol 3 * ((50172228995444652144109382301118860096768000000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000)) ≤
      (1983194478:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n04_008 hdet (by decide +kernel)

theorem sheet_k16_n04_008 (hf : FiniteKK 16 3) {D_k16_n04_008 : Set (cube 3)} (hmeas : MeasurableSet D_k16_n04_008)
    (hasc : D_k16_n04_008 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k16_n04_008, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n04_008)).det = (30593163099600000:ℤ) / (300000^4:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n04_008) ∩ D_k16_n04_008) ≤ (1983194478:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n04_008 300000 z_k16_n04_008 (fun i => ExtD.bitHeight 16 383 0 0 300000 (z_k16_n04_008 i)) = some 50172228995444652144109382301118860096768000000000000000 := by
    rw [←height_k16_n04_008]
    exact evaluate_k16_n04_008
  have htracks : tracks 16 D_k16_n04_008 (scaleRows 300000 z_k16_n04_008) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 383 0 0 300000 (z_k16_n04_008 i))) := by
    exact ExtD.family4_tracks (k := 16) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 300000) (Z := z_k16_n04_008) (D := D_k16_n04_008)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k16_n04_008 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 50172228995444652144109382301118860096768000000000000000) (A := fun i => ExtD.bitHeight 16 383 0 0 300000 (z_k16_n04_008 i)) (Z := z_k16_n04_008) (D := D_k16_n04_008) (t := plan_k16_n04_008)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n04_008 htracks
  exact hp.trans (price_k16_n04_008 hdet)

#print axioms rows_k16_n04_008

#print axioms normalized_k16_n04_008

#print axioms height_k16_n04_008

#print axioms evaluate_k16_n04_008

#print axioms chopped_k16_n04_008

#print axioms price_k16_n04_008

#print axioms sheet_k16_n04_008

def z_k16_n04_009 : intRows 4 := ![![27770,27770,27770,66690],![31200,31200,31200,56400],![26787,31200,31200,60813],![26787,26787,31200,65226]]

def a_k16_n04_009 : digs 4 := ![239992200000000,-21168000000000,90833940000000,202835880000000]

def plan_k16_n04_009 : MidPlan 4 4 := (.node 0 1 (.node 1 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 2 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k16_n04_009 : ∀ i, ∑ j, z_k16_n04_009 i j = 150000 := by
  decide +kernel

theorem normalized_k16_n04_009 : normalized (scaleRows 150000 z_k16_n04_009) :=
  normalized_of_rows (by decide) rows_k16_n04_009

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n04_009 : a_k16_n04_009 = fun i => ExtD.bitHeight 16 383 0 0 150000 (z_k16_n04_009 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n04_009 : wideNumer (10^18) plan_k16_n04_009 150000 z_k16_n04_009 a_k16_n04_009 = some 5104379010746851426342781173632711660940800000000000000 := by
  decide +kernel

theorem chopped_k16_n04_009 : Chopped (scaleRows 150000 z_k16_n04_009) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 16 383 0 0 150000 (z_k16_n04_009 i))) ((5104379010746851426342781173632711660940800000000000000:ℝ) / treeDenom 4 4 (10^18) 900000000000000) := by
  rw [←height_k16_n04_009]
  exact run_wide (by decide) (by decide) evaluate_k16_n04_009

theorem price_k16_n04_009 (hdet : (fullMatrix (scaleRows 150000 z_k16_n04_009)).det = (-10019665750500000:ℤ) / (150000^4:ℤ)) :
    jac (scaleRows 150000 z_k16_n04_009) * (normVol 3 * ((5104379010746851426342781173632711660940800000000000000:ℝ) / treeDenom 4 4 (10^18) 900000000000000)) ≤
      (4229155450:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n04_009 hdet (by decide +kernel)

theorem sheet_k16_n04_009 (hf : FiniteKK 16 3) {D_k16_n04_009 : Set (cube 3)} (hmeas : MeasurableSet D_k16_n04_009)
    (hasc : D_k16_n04_009 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k16_n04_009, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 150000 z_k16_n04_009)).det = (-10019665750500000:ℤ) / (150000^4:ℤ)) :
    sheet 16 (shell (scaleRows 150000 z_k16_n04_009) ∩ D_k16_n04_009) ≤ (4229155450:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n04_009 150000 z_k16_n04_009 (fun i => ExtD.bitHeight 16 383 0 0 150000 (z_k16_n04_009 i)) = some 5104379010746851426342781173632711660940800000000000000 := by
    rw [←height_k16_n04_009]
    exact evaluate_k16_n04_009
  have htracks : tracks 16 D_k16_n04_009 (scaleRows 150000 z_k16_n04_009) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 16 383 0 0 150000 (z_k16_n04_009 i))) := by
    exact ExtD.family4_tracks (k := 16) (T := 383) (q := 0) (r := 0)
      (P := ExtD.parents4_0) (d := 150000) (Z := z_k16_n04_009) (D := D_k16_n04_009)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k16_n04_009 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 5104379010746851426342781173632711660940800000000000000) (A := fun i => ExtD.bitHeight 16 383 0 0 150000 (z_k16_n04_009 i)) (Z := z_k16_n04_009) (D := D_k16_n04_009) (t := plan_k16_n04_009)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n04_009 htracks
  exact hp.trans (price_k16_n04_009 hdet)

#print axioms rows_k16_n04_009

#print axioms normalized_k16_n04_009

#print axioms height_k16_n04_009

#print axioms evaluate_k16_n04_009

#print axioms chopped_k16_n04_009

#print axioms price_k16_n04_009

#print axioms sheet_k16_n04_009

def z_k16_n04_010 : intRows 4 := ![![5540,11115,11115,22230],![8929,11115,11115,18841],![8929,10400,10400,20271],![8929,10400,11830,18841]]

def a_k16_n04_010 : digs 4 := ![12197400000000,-73815420000000,-37522020000000,-73815420000000]

def plan_k16_n04_010 : MidPlan 4 4 := (.node 0 3 (.node 0 1 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k16_n04_010 : ∀ i, ∑ j, z_k16_n04_010 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n04_010 : normalized (scaleRows 50000 z_k16_n04_010) :=
  normalized_of_rows (by decide) rows_k16_n04_010

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n04_010 : a_k16_n04_010 = fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_010 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n04_010 : wideNumer (10^18) plan_k16_n04_010 50000 z_k16_n04_010 a_k16_n04_010 = some 511355418319611840610785761302713769296000000000000000 := by
  decide +kernel

theorem chopped_k16_n04_010 : Chopped (scaleRows 50000 z_k16_n04_010) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_010 i))) ((511355418319611840610785761302713769296000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k16_n04_010]
  exact run_wide (by decide) (by decide) evaluate_k16_n04_010

theorem price_k16_n04_010 (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_010)).det = (173254152500000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k16_n04_010) * (normVol 3 * ((511355418319611840610785761302713769296000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (5340618347:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n04_010 hdet (by decide +kernel)

theorem sheet_k16_n04_010 (hf : FiniteKK 16 3) {D_k16_n04_010 : Set (cube 3)} (hmeas : MeasurableSet D_k16_n04_010)
    (hasc : D_k16_n04_010 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k16_n04_010, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_010)).det = (173254152500000:ℤ) / (50000^4:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n04_010) ∩ D_k16_n04_010) ≤ (5340618347:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n04_010 50000 z_k16_n04_010 (fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_010 i)) = some 511355418319611840610785761302713769296000000000000000 := by
    rw [←height_k16_n04_010]
    exact evaluate_k16_n04_010
  have htracks : tracks 16 D_k16_n04_010 (scaleRows 50000 z_k16_n04_010) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_010 i))) := by
    exact ExtD.family4_tracks (k := 16) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k16_n04_010) (D := D_k16_n04_010)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k16_n04_010 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 511355418319611840610785761302713769296000000000000000) (A := fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_010 i)) (Z := z_k16_n04_010) (D := D_k16_n04_010) (t := plan_k16_n04_010)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n04_010 htracks
  exact hp.trans (price_k16_n04_010 hdet)

#print axioms rows_k16_n04_010

#print axioms normalized_k16_n04_010

#print axioms height_k16_n04_010

#print axioms evaluate_k16_n04_010

#print axioms chopped_k16_n04_010

#print axioms price_k16_n04_010

#print axioms sheet_k16_n04_010

def z_k16_n04_011 : intRows 4 := ![![5540,11115,11115,22230],![6970,10400,10400,22230],![8929,10400,10400,20271],![8929,10400,11830,18841]]

def a_k16_n04_011 : digs 4 := ![12197400000000,12197400000000,-37522020000000,-73815420000000]

def plan_k16_n04_011 : MidPlan 4 4 := (.node 0 3 (.node 1 3 (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k16_n04_011 : ∀ i, ∑ j, z_k16_n04_011 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n04_011 : normalized (scaleRows 50000 z_k16_n04_011) :=
  normalized_of_rows (by decide) rows_k16_n04_011

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n04_011 : a_k16_n04_011 = fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_011 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n04_011 : wideNumer (10^18) plan_k16_n04_011 50000 z_k16_n04_011 a_k16_n04_011 = some 195475635819584207730595006264397689689600000000000000 := by
  decide +kernel

theorem chopped_k16_n04_011 : Chopped (scaleRows 50000 z_k16_n04_011) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_011 i))) ((195475635819584207730595006264397689689600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k16_n04_011]
  exact run_wide (by decide) (by decide) evaluate_k16_n04_011

theorem price_k16_n04_011 (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_011)).det = (-100148977500000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k16_n04_011) * (normVol 3 * ((195475635819584207730595006264397689689600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (1180114599:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n04_011 hdet (by decide +kernel)

theorem sheet_k16_n04_011 (hf : FiniteKK 16 3) {D_k16_n04_011 : Set (cube 3)} (hmeas : MeasurableSet D_k16_n04_011)
    (hasc : D_k16_n04_011 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k16_n04_011, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_011)).det = (-100148977500000:ℤ) / (50000^4:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n04_011) ∩ D_k16_n04_011) ≤ (1180114599:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n04_011 50000 z_k16_n04_011 (fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_011 i)) = some 195475635819584207730595006264397689689600000000000000 := by
    rw [←height_k16_n04_011]
    exact evaluate_k16_n04_011
  have htracks : tracks 16 D_k16_n04_011 (scaleRows 50000 z_k16_n04_011) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_011 i))) := by
    exact ExtD.family4_tracks (k := 16) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k16_n04_011) (D := D_k16_n04_011)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k16_n04_011 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 195475635819584207730595006264397689689600000000000000) (A := fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_011 i)) (Z := z_k16_n04_011) (D := D_k16_n04_011) (t := plan_k16_n04_011)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n04_011 htracks
  exact hp.trans (price_k16_n04_011 hdet)

#print axioms rows_k16_n04_011

#print axioms normalized_k16_n04_011

#print axioms height_k16_n04_011

#print axioms evaluate_k16_n04_011

#print axioms chopped_k16_n04_011

#print axioms price_k16_n04_011

#print axioms sheet_k16_n04_011

def z_k16_n04_012 : intRows 4 := ![![5540,11115,11115,22230],![6970,10400,10400,22230],![8929,10400,11830,18841],![5540,10400,11830,22230]]

def a_k16_n04_012 : digs 4 := ![12197400000000,12197400000000,-73815420000000,12197400000000]

def plan_k16_n04_012 : MidPlan 4 4 := (.node 0 2 (.node 2 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 0 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k16_n04_012 : ∀ i, ∑ j, z_k16_n04_012 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n04_012 : normalized (scaleRows 50000 z_k16_n04_012) :=
  normalized_of_rows (by decide) rows_k16_n04_012

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n04_012 : a_k16_n04_012 = fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_012 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n04_012 : wideNumer (10^18) plan_k16_n04_012 50000 z_k16_n04_012 a_k16_n04_012 = some 117453608272055822032584268858396914825600000000000000 := by
  decide +kernel

theorem chopped_k16_n04_012 : Chopped (scaleRows 50000 z_k16_n04_012) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_012 i))) ((117453608272055822032584268858396914825600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k16_n04_012]
  exact run_wide (by decide) (by decide) evaluate_k16_n04_012

theorem price_k16_n04_012 (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_012)).det = (-173254152500000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k16_n04_012) * (normVol 3 * ((117453608272055822032584268858396914825600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (1226690621:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n04_012 hdet (by decide +kernel)

theorem sheet_k16_n04_012 (hf : FiniteKK 16 3) {D_k16_n04_012 : Set (cube 3)} (hmeas : MeasurableSet D_k16_n04_012)
    (hasc : D_k16_n04_012 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k16_n04_012, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_012)).det = (-173254152500000:ℤ) / (50000^4:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n04_012) ∩ D_k16_n04_012) ≤ (1226690621:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n04_012 50000 z_k16_n04_012 (fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_012 i)) = some 117453608272055822032584268858396914825600000000000000 := by
    rw [←height_k16_n04_012]
    exact evaluate_k16_n04_012
  have htracks : tracks 16 D_k16_n04_012 (scaleRows 50000 z_k16_n04_012) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_012 i))) := by
    exact ExtD.family4_tracks (k := 16) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k16_n04_012) (D := D_k16_n04_012)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k16_n04_012 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 117453608272055822032584268858396914825600000000000000) (A := fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_012 i)) (Z := z_k16_n04_012) (D := D_k16_n04_012) (t := plan_k16_n04_012)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n04_012 htracks
  exact hp.trans (price_k16_n04_012 hdet)

#print axioms rows_k16_n04_012

#print axioms normalized_k16_n04_012

#print axioms height_k16_n04_012

#print axioms evaluate_k16_n04_012

#print axioms chopped_k16_n04_012

#print axioms price_k16_n04_012

#print axioms sheet_k16_n04_012

def z_k16_n04_013 : intRows 4 := ![![8929,8929,13301,18841],![6970,10400,10400,22230],![8929,10400,10400,20271],![8929,10400,11830,18841]]

def a_k16_n04_013 : digs 4 := ![-73815420000000,12197400000000,-37522020000000,-73815420000000]

def plan_k16_n04_013 : MidPlan 4 4 := (.node 0 1 (.node 1 3 (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k16_n04_013 : ∀ i, ∑ j, z_k16_n04_013 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n04_013 : normalized (scaleRows 50000 z_k16_n04_013) :=
  normalized_of_rows (by decide) rows_k16_n04_013

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n04_013 : a_k16_n04_013 = fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_013 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n04_013 : wideNumer (10^18) plan_k16_n04_013 50000 z_k16_n04_013 a_k16_n04_013 = some 539497126410377652016972374635174132582400000000000000 := by
  decide +kernel

theorem chopped_k16_n04_013 : Chopped (scaleRows 50000 z_k16_n04_013) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_013 i))) ((539497126410377652016972374635174132582400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k16_n04_013]
  exact run_wide (by decide) (by decide) evaluate_k16_n04_013

theorem price_k16_n04_013 (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_013)).det = (206040763500000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k16_n04_013) * (normVol 3 * ((539497126410377652016972374635174132582400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (6700810176:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n04_013 hdet (by decide +kernel)

theorem sheet_k16_n04_013 (hf : FiniteKK 16 3) {D_k16_n04_013 : Set (cube 3)} (hmeas : MeasurableSet D_k16_n04_013)
    (hasc : D_k16_n04_013 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k16_n04_013, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_013)).det = (206040763500000:ℤ) / (50000^4:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n04_013) ∩ D_k16_n04_013) ≤ (6700810176:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n04_013 50000 z_k16_n04_013 (fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_013 i)) = some 539497126410377652016972374635174132582400000000000000 := by
    rw [←height_k16_n04_013]
    exact evaluate_k16_n04_013
  have htracks : tracks 16 D_k16_n04_013 (scaleRows 50000 z_k16_n04_013) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_013 i))) := by
    exact ExtD.family4_tracks (k := 16) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k16_n04_013) (D := D_k16_n04_013)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k16_n04_013 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 539497126410377652016972374635174132582400000000000000) (A := fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_013 i)) (Z := z_k16_n04_013) (D := D_k16_n04_013) (t := plan_k16_n04_013)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n04_013 htracks
  exact hp.trans (price_k16_n04_013 hdet)

#print axioms rows_k16_n04_013

#print axioms normalized_k16_n04_013

#print axioms height_k16_n04_013

#print axioms evaluate_k16_n04_013

#print axioms chopped_k16_n04_013

#print axioms price_k16_n04_013

#print axioms sheet_k16_n04_013

def z_k16_n04_014 : intRows 4 := ![![8929,8929,13301,18841],![6970,10400,10400,22230],![8929,10400,11830,18841],![5540,10400,11830,22230]]

def a_k16_n04_014 : digs 4 := ![-73815420000000,12197400000000,-73815420000000,12197400000000]

def plan_k16_n04_014 : MidPlan 4 4 := (.node 0 3 (.node 2 3 (.node 0 1 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k16_n04_014 : ∀ i, ∑ j, z_k16_n04_014 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n04_014 : normalized (scaleRows 50000 z_k16_n04_014) :=
  normalized_of_rows (by decide) rows_k16_n04_014

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n04_014 : a_k16_n04_014 = fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_014 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n04_014 : wideNumer (10^18) plan_k16_n04_014 50000 z_k16_n04_014 a_k16_n04_014 = some 405896181108985042331572705157701125926400000000000000 := by
  decide +kernel

theorem chopped_k16_n04_014 : Chopped (scaleRows 50000 z_k16_n04_014) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_014 i))) ((405896181108985042331572705157701125926400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k16_n04_014]
  exact run_wide (by decide) (by decide) evaluate_k16_n04_014

theorem price_k16_n04_014 (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_014)).det = (356443158500000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k16_n04_014) * (normVol 3 * ((405896181108985042331572705157701125926400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (8721481772:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n04_014 hdet (by decide +kernel)

theorem sheet_k16_n04_014 (hf : FiniteKK 16 3) {D_k16_n04_014 : Set (cube 3)} (hmeas : MeasurableSet D_k16_n04_014)
    (hasc : D_k16_n04_014 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k16_n04_014, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_014)).det = (356443158500000:ℤ) / (50000^4:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n04_014) ∩ D_k16_n04_014) ≤ (8721481772:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n04_014 50000 z_k16_n04_014 (fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_014 i)) = some 405896181108985042331572705157701125926400000000000000 := by
    rw [←height_k16_n04_014]
    exact evaluate_k16_n04_014
  have htracks : tracks 16 D_k16_n04_014 (scaleRows 50000 z_k16_n04_014) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_014 i))) := by
    exact ExtD.family4_tracks (k := 16) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k16_n04_014) (D := D_k16_n04_014)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k16_n04_014 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 405896181108985042331572705157701125926400000000000000) (A := fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_014 i)) (Z := z_k16_n04_014) (D := D_k16_n04_014) (t := plan_k16_n04_014)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n04_014 htracks
  exact hp.trans (price_k16_n04_014 hdet)

#print axioms rows_k16_n04_014

#print axioms normalized_k16_n04_014

#print axioms height_k16_n04_014

#print axioms evaluate_k16_n04_014

#print axioms chopped_k16_n04_014

#print axioms price_k16_n04_014

#print axioms sheet_k16_n04_014

def z_k16_n04_015 : intRows 4 := ![![8929,8929,13301,18841],![5540,8929,13301,22230],![6970,10400,10400,22230],![5540,10400,11830,22230]]

def a_k16_n04_015 : digs 4 := ![-73815420000000,12197400000000,12197400000000,12197400000000]

def plan_k16_n04_015 : MidPlan 4 4 := (.node 0 3 (.node 1 2 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k16_n04_015 : ∀ i, ∑ j, z_k16_n04_015 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n04_015 : normalized (scaleRows 50000 z_k16_n04_015) :=
  normalized_of_rows (by decide) rows_k16_n04_015

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n04_015 : a_k16_n04_015 = fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_015 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n04_015 : wideNumer (10^18) plan_k16_n04_015 50000 z_k16_n04_015 a_k16_n04_015 = some 162323539672655439094579707767595414912000000000000000 := by
  decide +kernel

theorem chopped_k16_n04_015 : Chopped (scaleRows 50000 z_k16_n04_015) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_015 i))) ((162323539672655439094579707767595414912000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k16_n04_015]
  exact run_wide (by decide) (by decide) evaluate_k16_n04_015

theorem price_k16_n04_015 (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_015)).det = (356443158500000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k16_n04_015) * (normVol 3 * ((162323539672655439094579707767595414912000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (3487842110:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n04_015 hdet (by decide +kernel)

theorem sheet_k16_n04_015 (hf : FiniteKK 16 3) {D_k16_n04_015 : Set (cube 3)} (hmeas : MeasurableSet D_k16_n04_015)
    (hasc : D_k16_n04_015 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k16_n04_015, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_015)).det = (356443158500000:ℤ) / (50000^4:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n04_015) ∩ D_k16_n04_015) ≤ (3487842110:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n04_015 50000 z_k16_n04_015 (fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_015 i)) = some 162323539672655439094579707767595414912000000000000000 := by
    rw [←height_k16_n04_015]
    exact evaluate_k16_n04_015
  have htracks : tracks 16 D_k16_n04_015 (scaleRows 50000 z_k16_n04_015) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_015 i))) := by
    exact ExtD.family4_tracks (k := 16) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k16_n04_015) (D := D_k16_n04_015)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k16_n04_015 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 162323539672655439094579707767595414912000000000000000) (A := fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_015 i)) (Z := z_k16_n04_015) (D := D_k16_n04_015) (t := plan_k16_n04_015)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n04_015 htracks
  exact hp.trans (price_k16_n04_015 hdet)

#print axioms rows_k16_n04_015

#print axioms normalized_k16_n04_015

#print axioms height_k16_n04_015

#print axioms evaluate_k16_n04_015

#print axioms chopped_k16_n04_015

#print axioms price_k16_n04_015

#print axioms sheet_k16_n04_015

def z_k16_n04_016 : intRows 4 := ![![8929,8929,13301,18841],![5540,8929,13301,22230],![6970,10400,10400,22230],![8441,8929,10400,22230]]

def a_k16_n04_016 : digs 4 := ![-73815420000000,12197400000000,12197400000000,12197400000000]

def plan_k16_n04_016 : MidPlan 4 4 := (.node 0 2 (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 1 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k16_n04_016 : ∀ i, ∑ j, z_k16_n04_016 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n04_016 : normalized (scaleRows 50000 z_k16_n04_016) :=
  normalized_of_rows (by decide) rows_k16_n04_016

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n04_016 : a_k16_n04_016 = fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_016 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n04_016 : wideNumer (10^18) plan_k16_n04_016 50000 z_k16_n04_016 a_k16_n04_016 = some 148968221060444508417090479242474216512000000000000000 := by
  decide +kernel

theorem chopped_k16_n04_016 : Chopped (scaleRows 50000 z_k16_n04_016) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_016 i))) ((148968221060444508417090479242474216512000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k16_n04_016]
  exact run_wide (by decide) (by decide) evaluate_k16_n04_016

theorem price_k16_n04_016 (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_016)).det = (-723106015950000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k16_n04_016) * (normVol 3 * ((148968221060444508417090479242474216512000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (6493526768:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n04_016 hdet (by decide +kernel)

theorem sheet_k16_n04_016 (hf : FiniteKK 16 3) {D_k16_n04_016 : Set (cube 3)} (hmeas : MeasurableSet D_k16_n04_016)
    (hasc : D_k16_n04_016 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k16_n04_016, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_016)).det = (-723106015950000:ℤ) / (50000^4:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n04_016) ∩ D_k16_n04_016) ≤ (6493526768:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n04_016 50000 z_k16_n04_016 (fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_016 i)) = some 148968221060444508417090479242474216512000000000000000 := by
    rw [←height_k16_n04_016]
    exact evaluate_k16_n04_016
  have htracks : tracks 16 D_k16_n04_016 (scaleRows 50000 z_k16_n04_016) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_016 i))) := by
    exact ExtD.family4_tracks (k := 16) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k16_n04_016) (D := D_k16_n04_016)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k16_n04_016 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 148968221060444508417090479242474216512000000000000000) (A := fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_016 i)) (Z := z_k16_n04_016) (D := D_k16_n04_016) (t := plan_k16_n04_016)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n04_016 htracks
  exact hp.trans (price_k16_n04_016 hdet)

#print axioms rows_k16_n04_016

#print axioms normalized_k16_n04_016

#print axioms height_k16_n04_016

#print axioms evaluate_k16_n04_016

#print axioms chopped_k16_n04_016

#print axioms price_k16_n04_016

#print axioms sheet_k16_n04_016

def z_k16_n04_017 : intRows 4 := ![![8929,8929,13301,18841],![6970,10400,10400,22230],![8929,10400,10400,20271],![8929,8929,10400,21742]]

def a_k16_n04_017 : digs 4 := ![-73815420000000,12197400000000,-37522020000000,-188040000000]

def plan_k16_n04_017 : MidPlan 4 4 := (.node 0 1 (.node 1 2 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k16_n04_017 : ∀ i, ∑ j, z_k16_n04_017 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n04_017 : normalized (scaleRows 50000 z_k16_n04_017) :=
  normalized_of_rows (by decide) rows_k16_n04_017

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n04_017 : a_k16_n04_017 = fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_017 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n04_017 : wideNumer (10^18) plan_k16_n04_017 50000 z_k16_n04_017 a_k16_n04_017 = some 243384269007539730995887608397556099712000000000000000 := by
  decide +kernel

theorem chopped_k16_n04_017 : Chopped (scaleRows 50000 z_k16_n04_017) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_017 i))) ((243384269007539730995887608397556099712000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k16_n04_017]
  exact run_wide (by decide) (by decide) evaluate_k16_n04_017

theorem price_k16_n04_017 (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_017)).det = (-417988989450000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k16_n04_017) * (normVol 3 * ((243384269007539730995887608397556099712000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (6132568037:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n04_017 hdet (by decide +kernel)

theorem sheet_k16_n04_017 (hf : FiniteKK 16 3) {D_k16_n04_017 : Set (cube 3)} (hmeas : MeasurableSet D_k16_n04_017)
    (hasc : D_k16_n04_017 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k16_n04_017, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_017)).det = (-417988989450000:ℤ) / (50000^4:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n04_017) ∩ D_k16_n04_017) ≤ (6132568037:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n04_017 50000 z_k16_n04_017 (fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_017 i)) = some 243384269007539730995887608397556099712000000000000000 := by
    rw [←height_k16_n04_017]
    exact evaluate_k16_n04_017
  have htracks : tracks 16 D_k16_n04_017 (scaleRows 50000 z_k16_n04_017) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_017 i))) := by
    exact ExtD.family4_tracks (k := 16) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k16_n04_017) (D := D_k16_n04_017)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k16_n04_017 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 243384269007539730995887608397556099712000000000000000) (A := fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_017 i)) (Z := z_k16_n04_017) (D := D_k16_n04_017) (t := plan_k16_n04_017)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n04_017 htracks
  exact hp.trans (price_k16_n04_017 hdet)

#print axioms rows_k16_n04_017

#print axioms normalized_k16_n04_017

#print axioms height_k16_n04_017

#print axioms evaluate_k16_n04_017

#print axioms chopped_k16_n04_017

#print axioms price_k16_n04_017

#print axioms sheet_k16_n04_017

def z_k16_n04_018 : intRows 4 := ![![8929,8929,13301,18841],![6970,10400,10400,22230],![8929,8929,10400,21742],![8441,8929,10400,22230]]

def a_k16_n04_018 : digs 4 := ![-73815420000000,12197400000000,-188040000000,12197400000000]

def plan_k16_n04_018 : MidPlan 4 4 := (.node 0 1 (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k16_n04_018 : ∀ i, ∑ j, z_k16_n04_018 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n04_018 : normalized (scaleRows 50000 z_k16_n04_018) :=
  normalized_of_rows (by decide) rows_k16_n04_018

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n04_018 : a_k16_n04_018 = fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_018 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n04_018 : wideNumer (10^18) plan_k16_n04_018 50000 z_k16_n04_018 a_k16_n04_018 = some 134057885926038944343662888498713762137600000000000000 := by
  decide +kernel

theorem chopped_k16_n04_018 : Chopped (scaleRows 50000 z_k16_n04_018) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_018 i))) ((134057885926038944343662888498713762137600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k16_n04_018]
  exact run_wide (by decide) (by decide) evaluate_k16_n04_018

theorem price_k16_n04_018 (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_018)).det = (-104123852400000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k16_n04_018) * (normVol 3 * ((134057885926038944343662888498713762137600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (841448660:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n04_018 hdet (by decide +kernel)

theorem sheet_k16_n04_018 (hf : FiniteKK 16 3) {D_k16_n04_018 : Set (cube 3)} (hmeas : MeasurableSet D_k16_n04_018)
    (hasc : D_k16_n04_018 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k16_n04_018, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_018)).det = (-104123852400000:ℤ) / (50000^4:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n04_018) ∩ D_k16_n04_018) ≤ (841448660:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n04_018 50000 z_k16_n04_018 (fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_018 i)) = some 134057885926038944343662888498713762137600000000000000 := by
    rw [←height_k16_n04_018]
    exact evaluate_k16_n04_018
  have htracks : tracks 16 D_k16_n04_018 (scaleRows 50000 z_k16_n04_018) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_018 i))) := by
    exact ExtD.family4_tracks (k := 16) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k16_n04_018) (D := D_k16_n04_018)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k16_n04_018 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 134057885926038944343662888498713762137600000000000000) (A := fun i => ExtD.bitHeight 16 383 1 0 50000 (z_k16_n04_018 i)) (Z := z_k16_n04_018) (D := D_k16_n04_018) (t := plan_k16_n04_018)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n04_018 htracks
  exact hp.trans (price_k16_n04_018 hdet)

#print axioms rows_k16_n04_018

#print axioms normalized_k16_n04_018

#print axioms height_k16_n04_018

#print axioms evaluate_k16_n04_018

#print axioms chopped_k16_n04_018

#print axioms price_k16_n04_018

#print axioms sheet_k16_n04_018

def z_k16_n04_019 : intRows 4 := ![![17858,18841,18841,44460],![17858,17858,19824,44460],![17858,17858,20800,43484],![16882,17858,20800,44460]]

def a_k16_n04_019 : digs 4 := ![24394800000000,24394800000000,-376080000000,24394800000000]

def plan_k16_n04_019 : MidPlan 4 4 := (.node 0 2 (.node 0 3 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 0 3 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 0 1 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k16_n04_019 : ∀ i, ∑ j, z_k16_n04_019 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n04_019 : normalized (scaleRows 100000 z_k16_n04_019) :=
  normalized_of_rows (by decide) rows_k16_n04_019

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n04_019 : a_k16_n04_019 = fun i => ExtD.bitHeight 16 383 1 0 100000 (z_k16_n04_019 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n04_019 : wideNumer (10^18) plan_k16_n04_019 100000 z_k16_n04_019 a_k16_n04_019 = some 133784371497970846106675334513929930342400000000000000 := by
  decide +kernel

theorem chopped_k16_n04_019 : Chopped (scaleRows 100000 z_k16_n04_019) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 383 1 0 100000 (z_k16_n04_019 i))) ((133784371497970846106675334513929930342400000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k16_n04_019]
  exact run_wide (by decide) (by decide) evaluate_k16_n04_019

theorem price_k16_n04_019 (hdet : (fullMatrix (scaleRows 100000 z_k16_n04_019)).det = (-93638220800000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k16_n04_019) * (normVol 3 * ((133784371497970846106675334513929930342400000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (11799500:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n04_019 hdet (by decide +kernel)

theorem sheet_k16_n04_019 (hf : FiniteKK 16 3) {D_k16_n04_019 : Set (cube 3)} (hmeas : MeasurableSet D_k16_n04_019)
    (hasc : D_k16_n04_019 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k16_n04_019, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n04_019)).det = (-93638220800000:ℤ) / (100000^4:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n04_019) ∩ D_k16_n04_019) ≤ (11799500:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n04_019 100000 z_k16_n04_019 (fun i => ExtD.bitHeight 16 383 1 0 100000 (z_k16_n04_019 i)) = some 133784371497970846106675334513929930342400000000000000 := by
    rw [←height_k16_n04_019]
    exact evaluate_k16_n04_019
  have htracks : tracks 16 D_k16_n04_019 (scaleRows 100000 z_k16_n04_019) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 383 1 0 100000 (z_k16_n04_019 i))) := by
    exact ExtD.family4_tracks (k := 16) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k16_n04_019) (D := D_k16_n04_019)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k16_n04_019 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 133784371497970846106675334513929930342400000000000000) (A := fun i => ExtD.bitHeight 16 383 1 0 100000 (z_k16_n04_019 i)) (Z := z_k16_n04_019) (D := D_k16_n04_019) (t := plan_k16_n04_019)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n04_019 htracks
  exact hp.trans (price_k16_n04_019 hdet)

#print axioms rows_k16_n04_019

#print axioms normalized_k16_n04_019

#print axioms height_k16_n04_019

#print axioms evaluate_k16_n04_019

#print axioms chopped_k16_n04_019

#print axioms price_k16_n04_019

#print axioms sheet_k16_n04_019

def z_k16_n04_020 : intRows 4 := ![![17858,18841,18841,44460],![13940,20800,20800,44460],![17858,20800,20800,40542],![17858,17858,20800,43484]]

def a_k16_n04_020 : digs 4 := ![24394800000000,24394800000000,-75044040000000,-376080000000]

def plan_k16_n04_020 : MidPlan 4 4 := (.node 1 2 (.node 0 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 2 3 .leaf .leaf))) (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k16_n04_020 : ∀ i, ∑ j, z_k16_n04_020 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n04_020 : normalized (scaleRows 100000 z_k16_n04_020) :=
  normalized_of_rows (by decide) rows_k16_n04_020

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n04_020 : a_k16_n04_020 = fun i => ExtD.bitHeight 16 383 1 0 100000 (z_k16_n04_020 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n04_020 : wideNumer (10^18) plan_k16_n04_020 100000 z_k16_n04_020 a_k16_n04_020 = some 105685146649327270705596921491429078937600000000000000 := by
  decide +kernel

theorem chopped_k16_n04_020 : Chopped (scaleRows 100000 z_k16_n04_020) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 383 1 0 100000 (z_k16_n04_020 i))) ((105685146649327270705596921491429078937600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k16_n04_020]
  exact run_wide (by decide) (by decide) evaluate_k16_n04_020

theorem price_k16_n04_020 (hdet : (fullMatrix (scaleRows 100000 z_k16_n04_020)).det = (2258091500400000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k16_n04_020) * (normVol 3 * ((105685146649327270705596921491429078937600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (224781490:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n04_020 hdet (by decide +kernel)

theorem sheet_k16_n04_020 (hf : FiniteKK 16 3) {D_k16_n04_020 : Set (cube 3)} (hmeas : MeasurableSet D_k16_n04_020)
    (hasc : D_k16_n04_020 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k16_n04_020, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n04_020)).det = (2258091500400000:ℤ) / (100000^4:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n04_020) ∩ D_k16_n04_020) ≤ (224781490:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n04_020 100000 z_k16_n04_020 (fun i => ExtD.bitHeight 16 383 1 0 100000 (z_k16_n04_020 i)) = some 105685146649327270705596921491429078937600000000000000 := by
    rw [←height_k16_n04_020]
    exact evaluate_k16_n04_020
  have htracks : tracks 16 D_k16_n04_020 (scaleRows 100000 z_k16_n04_020) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 383 1 0 100000 (z_k16_n04_020 i))) := by
    exact ExtD.family4_tracks (k := 16) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k16_n04_020) (D := D_k16_n04_020)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k16_n04_020 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 105685146649327270705596921491429078937600000000000000) (A := fun i => ExtD.bitHeight 16 383 1 0 100000 (z_k16_n04_020 i)) (Z := z_k16_n04_020) (D := D_k16_n04_020) (t := plan_k16_n04_020)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n04_020 htracks
  exact hp.trans (price_k16_n04_020 hdet)

#print axioms rows_k16_n04_020

#print axioms normalized_k16_n04_020

#print axioms height_k16_n04_020

#print axioms evaluate_k16_n04_020

#print axioms chopped_k16_n04_020

#print axioms price_k16_n04_020

#print axioms sheet_k16_n04_020

def z_k16_n04_021 : intRows 4 := ![![17858,18841,18841,44460],![13940,20800,20800,44460],![17858,17858,20800,43484],![16882,17858,20800,44460]]

def a_k16_n04_021 : digs 4 := ![24394800000000,24394800000000,-376080000000,24394800000000]

def plan_k16_n04_021 : MidPlan 4 4 := (.node 1 2 (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))) (.node 0 1 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 3 .leaf .leaf) (.node 1 3 .leaf .leaf))))

theorem rows_k16_n04_021 : ∀ i, ∑ j, z_k16_n04_021 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n04_021 : normalized (scaleRows 100000 z_k16_n04_021) :=
  normalized_of_rows (by decide) rows_k16_n04_021

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n04_021 : a_k16_n04_021 = fun i => ExtD.bitHeight 16 383 1 0 100000 (z_k16_n04_021 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n04_021 : wideNumer (10^18) plan_k16_n04_021 100000 z_k16_n04_021 a_k16_n04_021 = some 134928992219907797841683473333553922048000000000000000 := by
  decide +kernel

theorem chopped_k16_n04_021 : Chopped (scaleRows 100000 z_k16_n04_021) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 383 1 0 100000 (z_k16_n04_021 i))) ((134928992219907797841683473333553922048000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k16_n04_021]
  exact run_wide (by decide) (by decide) evaluate_k16_n04_021

theorem price_k16_n04_021 (hdet : (fullMatrix (scaleRows 100000 z_k16_n04_021)).det = (562505692800000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k16_n04_021) * (normVol 3 * ((134928992219907797841683473333553922048000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (71488676:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n04_021 hdet (by decide +kernel)

theorem sheet_k16_n04_021 (hf : FiniteKK 16 3) {D_k16_n04_021 : Set (cube 3)} (hmeas : MeasurableSet D_k16_n04_021)
    (hasc : D_k16_n04_021 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k16_n04_021, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n04_021)).det = (562505692800000:ℤ) / (100000^4:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n04_021) ∩ D_k16_n04_021) ≤ (71488676:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n04_021 100000 z_k16_n04_021 (fun i => ExtD.bitHeight 16 383 1 0 100000 (z_k16_n04_021 i)) = some 134928992219907797841683473333553922048000000000000000 := by
    rw [←height_k16_n04_021]
    exact evaluate_k16_n04_021
  have htracks : tracks 16 D_k16_n04_021 (scaleRows 100000 z_k16_n04_021) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 383 1 0 100000 (z_k16_n04_021 i))) := by
    exact ExtD.family4_tracks (k := 16) (T := 383) (q := 1) (r := 0)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k16_n04_021) (D := D_k16_n04_021)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k16_n04_021 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 134928992219907797841683473333553922048000000000000000) (A := fun i => ExtD.bitHeight 16 383 1 0 100000 (z_k16_n04_021 i)) (Z := z_k16_n04_021) (D := D_k16_n04_021) (t := plan_k16_n04_021)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n04_021 htracks
  exact hp.trans (price_k16_n04_021 hdet)

#print axioms rows_k16_n04_021

#print axioms normalized_k16_n04_021

#print axioms height_k16_n04_021

#print axioms evaluate_k16_n04_021

#print axioms chopped_k16_n04_021

#print axioms price_k16_n04_021

#print axioms sheet_k16_n04_021

def z_k16_n04_022 : intRows 4 := ![![5540,5540,16690,22230],![8929,8929,13301,18841],![5540,8929,13301,22230],![8441,8929,10400,22230]]

def a_k16_n04_022 : digs 4 := ![65897400000000,-20115420000000,65897400000000,65897400000000]

def plan_k16_n04_022 : MidPlan 4 4 := (.node 0 3 (.node 1 2 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k16_n04_022 : ∀ i, ∑ j, z_k16_n04_022 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n04_022 : normalized (scaleRows 50000 z_k16_n04_022) :=
  normalized_of_rows (by decide) rows_k16_n04_022

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n04_022 : a_k16_n04_022 = fun i => ExtD.bitHeight 16 383 2 0 50000 (z_k16_n04_022 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n04_022 : wideNumer (10^18) plan_k16_n04_022 50000 z_k16_n04_022 a_k16_n04_022 = some 4875530907192896845399197366150670566720000000000000000 := by
  decide +kernel

theorem chopped_k16_n04_022 : Chopped (scaleRows 50000 z_k16_n04_022) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 2 0 50000 (z_k16_n04_022 i))) ((4875530907192896845399197366150670566720000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k16_n04_022]
  exact run_wide (by decide) (by decide) evaluate_k16_n04_022

theorem price_k16_n04_022 (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_022)).det = (1665945811050000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k16_n04_022) * (normVol 3 * ((4875530907192896845399197366150670566720000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (489629767764:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n04_022 hdet (by decide +kernel)

theorem sheet_k16_n04_022 (hf : FiniteKK 16 3) {D_k16_n04_022 : Set (cube 3)} (hmeas : MeasurableSet D_k16_n04_022)
    (hasc : D_k16_n04_022 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k16_n04_022, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_022)).det = (1665945811050000:ℤ) / (50000^4:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n04_022) ∩ D_k16_n04_022) ≤ (489629767764:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n04_022 50000 z_k16_n04_022 (fun i => ExtD.bitHeight 16 383 2 0 50000 (z_k16_n04_022 i)) = some 4875530907192896845399197366150670566720000000000000000 := by
    rw [←height_k16_n04_022]
    exact evaluate_k16_n04_022
  have htracks : tracks 16 D_k16_n04_022 (scaleRows 50000 z_k16_n04_022) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 2 0 50000 (z_k16_n04_022 i))) := by
    exact ExtD.family4_tracks (k := 16) (T := 383) (q := 2) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k16_n04_022) (D := D_k16_n04_022)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k16_n04_022 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 4875530907192896845399197366150670566720000000000000000) (A := fun i => ExtD.bitHeight 16 383 2 0 50000 (z_k16_n04_022 i)) (Z := z_k16_n04_022) (D := D_k16_n04_022) (t := plan_k16_n04_022)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n04_022 htracks
  exact hp.trans (price_k16_n04_022 hdet)

#print axioms rows_k16_n04_022

#print axioms normalized_k16_n04_022

#print axioms height_k16_n04_022

#print axioms evaluate_k16_n04_022

#print axioms chopped_k16_n04_022

#print axioms price_k16_n04_022

#print axioms sheet_k16_n04_022

def z_k16_n04_023 : intRows 4 := ![![5540,5540,16690,22230],![8929,8929,13301,18841],![8929,8929,10400,21742],![8441,8929,10400,22230]]

def a_k16_n04_023 : digs 4 := ![65897400000000,-20115420000000,53511960000000,65897400000000]

def plan_k16_n04_023 : MidPlan 4 4 := (.node 0 2 (.node 1 3 (.node 0 2 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k16_n04_023 : ∀ i, ∑ j, z_k16_n04_023 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n04_023 : normalized (scaleRows 50000 z_k16_n04_023) :=
  normalized_of_rows (by decide) rows_k16_n04_023

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n04_023 : a_k16_n04_023 = fun i => ExtD.bitHeight 16 383 2 0 50000 (z_k16_n04_023 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n04_023 : wideNumer (10^18) plan_k16_n04_023 50000 z_k16_n04_023 a_k16_n04_023 = some 3463319709270436689558415584837730621094400000000000000 := by
  decide +kernel

theorem chopped_k16_n04_023 : Chopped (scaleRows 50000 z_k16_n04_023) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 2 0 50000 (z_k16_n04_023 i))) ((3463319709270436689558415584837730621094400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k16_n04_023]
  exact run_wide (by decide) (by decide) evaluate_k16_n04_023

theorem price_k16_n04_023 (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_023)).det = (-239888331600000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k16_n04_023) * (normVol 3 * ((3463319709270436689558415584837730621094400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (50082585049:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n04_023 hdet (by decide +kernel)

theorem sheet_k16_n04_023 (hf : FiniteKK 16 3) {D_k16_n04_023 : Set (cube 3)} (hmeas : MeasurableSet D_k16_n04_023)
    (hasc : D_k16_n04_023 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k16_n04_023, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_023)).det = (-239888331600000:ℤ) / (50000^4:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n04_023) ∩ D_k16_n04_023) ≤ (50082585049:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n04_023 50000 z_k16_n04_023 (fun i => ExtD.bitHeight 16 383 2 0 50000 (z_k16_n04_023 i)) = some 3463319709270436689558415584837730621094400000000000000 := by
    rw [←height_k16_n04_023]
    exact evaluate_k16_n04_023
  have htracks : tracks 16 D_k16_n04_023 (scaleRows 50000 z_k16_n04_023) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 2 0 50000 (z_k16_n04_023 i))) := by
    exact ExtD.family4_tracks (k := 16) (T := 383) (q := 2) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k16_n04_023) (D := D_k16_n04_023)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k16_n04_023 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 3463319709270436689558415584837730621094400000000000000) (A := fun i => ExtD.bitHeight 16 383 2 0 50000 (z_k16_n04_023 i)) (Z := z_k16_n04_023) (D := D_k16_n04_023) (t := plan_k16_n04_023)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n04_023 htracks
  exact hp.trans (price_k16_n04_023 hdet)

#print axioms rows_k16_n04_023

#print axioms normalized_k16_n04_023

#print axioms height_k16_n04_023

#print axioms evaluate_k16_n04_023

#print axioms chopped_k16_n04_023

#print axioms price_k16_n04_023

#print axioms sheet_k16_n04_023

def z_k16_n04_024 : intRows 4 := ![![5540,5540,16690,22230],![8685,8685,10400,22230],![8929,8929,10400,21742],![8441,8929,10400,22230]]

def a_k16_n04_024 : digs 4 := ![65897400000000,65897400000000,53511960000000,65897400000000]

def plan_k16_n04_024 : MidPlan 4 4 := (.node 0 2 (.node 0 2 (.node 0 2 (.node 0 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 3 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 3 (.node 0 1 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k16_n04_024 : ∀ i, ∑ j, z_k16_n04_024 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n04_024 : normalized (scaleRows 50000 z_k16_n04_024) :=
  normalized_of_rows (by decide) rows_k16_n04_024

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n04_024 : a_k16_n04_024 = fun i => ExtD.bitHeight 16 383 2 0 50000 (z_k16_n04_024 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n04_024 : wideNumer (10^18) plan_k16_n04_024 50000 z_k16_n04_024 a_k16_n04_024 = some 5426128151448863540931376351887873512448000000000000000 := by
  decide +kernel

theorem chopped_k16_n04_024 : Chopped (scaleRows 50000 z_k16_n04_024) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 2 0 50000 (z_k16_n04_024 i))) ((5426128151448863540931376351887873512448000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k16_n04_024]
  exact run_wide (by decide) (by decide) evaluate_k16_n04_024

theorem price_k16_n04_024 (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_024)).det = (37448144000000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k16_n04_024) * (normVol 3 * ((5426128151448863540931376351887873512448000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (12249133656:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n04_024 hdet (by decide +kernel)

theorem sheet_k16_n04_024 (hf : FiniteKK 16 3) {D_k16_n04_024 : Set (cube 3)} (hmeas : MeasurableSet D_k16_n04_024)
    (hasc : D_k16_n04_024 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k16_n04_024, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_024)).det = (37448144000000:ℤ) / (50000^4:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n04_024) ∩ D_k16_n04_024) ≤ (12249133656:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n04_024 50000 z_k16_n04_024 (fun i => ExtD.bitHeight 16 383 2 0 50000 (z_k16_n04_024 i)) = some 5426128151448863540931376351887873512448000000000000000 := by
    rw [←height_k16_n04_024]
    exact evaluate_k16_n04_024
  have htracks : tracks 16 D_k16_n04_024 (scaleRows 50000 z_k16_n04_024) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 2 0 50000 (z_k16_n04_024 i))) := by
    exact ExtD.family4_tracks (k := 16) (T := 383) (q := 2) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k16_n04_024) (D := D_k16_n04_024)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k16_n04_024 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 5426128151448863540931376351887873512448000000000000000) (A := fun i => ExtD.bitHeight 16 383 2 0 50000 (z_k16_n04_024 i)) (Z := z_k16_n04_024) (D := D_k16_n04_024) (t := plan_k16_n04_024)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n04_024 htracks
  exact hp.trans (price_k16_n04_024 hdet)

#print axioms rows_k16_n04_024

#print axioms normalized_k16_n04_024

#print axioms height_k16_n04_024

#print axioms evaluate_k16_n04_024

#print axioms chopped_k16_n04_024

#print axioms price_k16_n04_024

#print axioms sheet_k16_n04_024

def z_k16_n04_025 : intRows 4 := ![![8929,8929,9912,22230],![8685,8685,10400,22230],![8929,8929,10400,21742],![8441,8929,10400,22230]]

def a_k16_n04_025 : digs 4 := ![65897400000000,65897400000000,53511960000000,65897400000000]

def plan_k16_n04_025 : MidPlan 4 4 := (.node 0 2 (.node 2 3 (.node 0 3 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 3 (.node 2 3 (.node 0 1 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k16_n04_025 : ∀ i, ∑ j, z_k16_n04_025 i j = 50000 := by
  decide +kernel

theorem normalized_k16_n04_025 : normalized (scaleRows 50000 z_k16_n04_025) :=
  normalized_of_rows (by decide) rows_k16_n04_025

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n04_025 : a_k16_n04_025 = fun i => ExtD.bitHeight 16 383 2 0 50000 (z_k16_n04_025 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n04_025 : wideNumer (10^18) plan_k16_n04_025 50000 z_k16_n04_025 a_k16_n04_025 = some 1479160186392251566658975946028970980147200000000000000 := by
  decide +kernel

theorem chopped_k16_n04_025 : Chopped (scaleRows 50000 z_k16_n04_025) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 2 0 50000 (z_k16_n04_025 i))) ((1479160186392251566658975946028970980147200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k16_n04_025]
  exact run_wide (by decide) (by decide) evaluate_k16_n04_025

theorem price_k16_n04_025 (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_025)).det = (-2905356800000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k16_n04_025) * (normVol 3 * ((1479160186392251566658975946028970980147200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (259059613:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n04_025 hdet (by decide +kernel)

theorem sheet_k16_n04_025 (hf : FiniteKK 16 3) {D_k16_n04_025 : Set (cube 3)} (hmeas : MeasurableSet D_k16_n04_025)
    (hasc : D_k16_n04_025 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k16_n04_025, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 50000 z_k16_n04_025)).det = (-2905356800000:ℤ) / (50000^4:ℤ)) :
    sheet 16 (shell (scaleRows 50000 z_k16_n04_025) ∩ D_k16_n04_025) ≤ (259059613:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n04_025 50000 z_k16_n04_025 (fun i => ExtD.bitHeight 16 383 2 0 50000 (z_k16_n04_025 i)) = some 1479160186392251566658975946028970980147200000000000000 := by
    rw [←height_k16_n04_025]
    exact evaluate_k16_n04_025
  have htracks : tracks 16 D_k16_n04_025 (scaleRows 50000 z_k16_n04_025) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 16 383 2 0 50000 (z_k16_n04_025 i))) := by
    exact ExtD.family4_tracks (k := 16) (T := 383) (q := 2) (r := 0)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k16_n04_025) (D := D_k16_n04_025)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k16_n04_025 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 1479160186392251566658975946028970980147200000000000000) (A := fun i => ExtD.bitHeight 16 383 2 0 50000 (z_k16_n04_025 i)) (Z := z_k16_n04_025) (D := D_k16_n04_025) (t := plan_k16_n04_025)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n04_025 htracks
  exact hp.trans (price_k16_n04_025 hdet)

#print axioms rows_k16_n04_025

#print axioms normalized_k16_n04_025

#print axioms height_k16_n04_025

#print axioms evaluate_k16_n04_025

#print axioms chopped_k16_n04_025

#print axioms price_k16_n04_025

#print axioms sheet_k16_n04_025

def z_k16_n04_026 : intRows 4 := ![![1108,2964,2964,2964],![1669,2777,2777,2777],![1108,2216,3338,3338],![1108,2777,2777,3338]]

def a_k16_n04_026 : digs 4 := ![1938960000000,-12299220000000,1938960000000,1938960000000]

def plan_k16_n04_026 : MidPlan 4 4 := (.node 1 2 (.node 0 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k16_n04_026 : ∀ i, ∑ j, z_k16_n04_026 i j = 10000 := by
  decide +kernel

theorem normalized_k16_n04_026 : normalized (scaleRows 10000 z_k16_n04_026) :=
  normalized_of_rows (by decide) rows_k16_n04_026

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n04_026 : a_k16_n04_026 = fun i => ExtD.bitHeight 16 831 1 0 10000 (z_k16_n04_026 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n04_026 : wideNumer (10^18) plan_k16_n04_026 10000 z_k16_n04_026 a_k16_n04_026 = some 3449906002305914594308190282875249728000000000000000 := by
  decide +kernel

theorem chopped_k16_n04_026 : Chopped (scaleRows 10000 z_k16_n04_026) (scaleVec 60000000000000 (fun i => ExtD.bitHeight 16 831 1 0 10000 (z_k16_n04_026 i))) ((3449906002305914594308190282875249728000000000000000:ℝ) / treeDenom 4 4 (10^18) 60000000000000) := by
  rw [←height_k16_n04_026]
  exact run_wide (by decide) (by decide) evaluate_k16_n04_026

theorem price_k16_n04_026 (hdet : (fullMatrix (scaleRows 10000 z_k16_n04_026)).det = (-1177056540000:ℤ) / (10000^4:ℤ)) :
    jac (scaleRows 10000 z_k16_n04_026) * (normVol 3 * ((3449906002305914594308190282875249728000000000000000:ℝ) / treeDenom 4 4 (10^18) 60000000000000)) ≤
      (3824808025:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n04_026 hdet (by decide +kernel)

theorem sheet_k16_n04_026 (hf : FiniteKK 16 3) {D_k16_n04_026 : Set (cube 3)} (hmeas : MeasurableSet D_k16_n04_026)
    (hasc : D_k16_n04_026 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k16_n04_026, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_1 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet : (fullMatrix (scaleRows 10000 z_k16_n04_026)).det = (-1177056540000:ℤ) / (10000^4:ℤ)) :
    sheet 16 (shell (scaleRows 10000 z_k16_n04_026) ∩ D_k16_n04_026) ≤ (3824808025:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n04_026 10000 z_k16_n04_026 (fun i => ExtD.bitHeight 16 831 1 0 10000 (z_k16_n04_026 i)) = some 3449906002305914594308190282875249728000000000000000 := by
    rw [←height_k16_n04_026]
    exact evaluate_k16_n04_026
  have htracks : tracks 16 D_k16_n04_026 (scaleRows 10000 z_k16_n04_026) (scaleVec 60000000000000 (fun i => ExtD.bitHeight 16 831 1 0 10000 (z_k16_n04_026 i))) := by
    exact ExtD.family4_tracks (k := 16) (T := 831) (q := 1) (r := 0)
      (P := ExtD.parents4_1) (d := 10000) (Z := z_k16_n04_026) (D := D_k16_n04_026)
      (by decide) (by decide) (by decide) ExtD.parents4_1_link
      (by decide) normalized_k16_n04_026 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 10000) (e := 60000000000000)
    (c := 3449906002305914594308190282875249728000000000000000) (A := fun i => ExtD.bitHeight 16 831 1 0 10000 (z_k16_n04_026 i)) (Z := z_k16_n04_026) (D := D_k16_n04_026) (t := plan_k16_n04_026)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n04_026 htracks
  exact hp.trans (price_k16_n04_026 hdet)

#print axioms rows_k16_n04_026

#print axioms normalized_k16_n04_026

#print axioms height_k16_n04_026

#print axioms evaluate_k16_n04_026

#print axioms chopped_k16_n04_026

#print axioms price_k16_n04_026

#print axioms sheet_k16_n04_026

set_option maxRecDepth 16384 in
theorem units_k16_n04 : (481286087+464948117+214263127+51768046+473926841+112857198+3091393189+521711386+1983194478+4229155450+5340618347+1180114599+1226690621+6700810176+8721481772+3487842110+6493526768+6132568037+841448660+11799500+224781490+71488676+489629767764+50082585049+12249133656+259059613+3824808025) = rate 16 2 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k16_n04
    (hdet_k16_n04_000 : (fullMatrix (scaleRows 10000 z_k16_n04_000)).det = (58484140000:ℤ) / (10000^4:ℤ))
    (hdet_k16_n04_001 : (fullMatrix (scaleRows 50000 z_k16_n04_001)).det = (-75201197500000:ℤ) / (50000^4:ℤ))
    (hdet_k16_n04_002 : (fullMatrix (scaleRows 50000 z_k16_n04_002)).det = (-75201197500000:ℤ) / (50000^4:ℤ))
    (hdet_k16_n04_003 : (fullMatrix (scaleRows 50000 z_k16_n04_003)).det = (75201197500000:ℤ) / (50000^4:ℤ))
    (hdet_k16_n04_004 : (fullMatrix (scaleRows 50000 z_k16_n04_004)).det = (154714631500000:ℤ) / (50000^4:ℤ))
    (hdet_k16_n04_005 : (fullMatrix (scaleRows 50000 z_k16_n04_005)).det = (-154714631500000:ℤ) / (50000^4:ℤ))
    (hdet_k16_n04_006 : (fullMatrix (scaleRows 50000 z_k16_n04_006)).det = (313865137050000:ℤ) / (50000^4:ℤ))
    (hdet_k16_n04_007 : (fullMatrix (scaleRows 300000 z_k16_n04_007)).det = (-5092729545600000:ℤ) / (300000^4:ℤ))
    (hdet_k16_n04_008 : (fullMatrix (scaleRows 300000 z_k16_n04_008)).det = (30593163099600000:ℤ) / (300000^4:ℤ))
    (hdet_k16_n04_009 : (fullMatrix (scaleRows 150000 z_k16_n04_009)).det = (-10019665750500000:ℤ) / (150000^4:ℤ))
    (hdet_k16_n04_010 : (fullMatrix (scaleRows 50000 z_k16_n04_010)).det = (173254152500000:ℤ) / (50000^4:ℤ))
    (hdet_k16_n04_011 : (fullMatrix (scaleRows 50000 z_k16_n04_011)).det = (-100148977500000:ℤ) / (50000^4:ℤ))
    (hdet_k16_n04_012 : (fullMatrix (scaleRows 50000 z_k16_n04_012)).det = (-173254152500000:ℤ) / (50000^4:ℤ))
    (hdet_k16_n04_013 : (fullMatrix (scaleRows 50000 z_k16_n04_013)).det = (206040763500000:ℤ) / (50000^4:ℤ))
    (hdet_k16_n04_014 : (fullMatrix (scaleRows 50000 z_k16_n04_014)).det = (356443158500000:ℤ) / (50000^4:ℤ))
    (hdet_k16_n04_015 : (fullMatrix (scaleRows 50000 z_k16_n04_015)).det = (356443158500000:ℤ) / (50000^4:ℤ))
    (hdet_k16_n04_016 : (fullMatrix (scaleRows 50000 z_k16_n04_016)).det = (-723106015950000:ℤ) / (50000^4:ℤ))
    (hdet_k16_n04_017 : (fullMatrix (scaleRows 50000 z_k16_n04_017)).det = (-417988989450000:ℤ) / (50000^4:ℤ))
    (hdet_k16_n04_018 : (fullMatrix (scaleRows 50000 z_k16_n04_018)).det = (-104123852400000:ℤ) / (50000^4:ℤ))
    (hdet_k16_n04_019 : (fullMatrix (scaleRows 100000 z_k16_n04_019)).det = (-93638220800000:ℤ) / (100000^4:ℤ))
    (hdet_k16_n04_020 : (fullMatrix (scaleRows 100000 z_k16_n04_020)).det = (2258091500400000:ℤ) / (100000^4:ℤ))
    (hdet_k16_n04_021 : (fullMatrix (scaleRows 100000 z_k16_n04_021)).det = (562505692800000:ℤ) / (100000^4:ℤ))
    (hdet_k16_n04_022 : (fullMatrix (scaleRows 50000 z_k16_n04_022)).det = (1665945811050000:ℤ) / (50000^4:ℤ))
    (hdet_k16_n04_023 : (fullMatrix (scaleRows 50000 z_k16_n04_023)).det = (-239888331600000:ℤ) / (50000^4:ℤ))
    (hdet_k16_n04_024 : (fullMatrix (scaleRows 50000 z_k16_n04_024)).det = (37448144000000:ℤ) / (50000^4:ℤ))
    (hdet_k16_n04_025 : (fullMatrix (scaleRows 50000 z_k16_n04_025)).det = (-2905356800000:ℤ) / (50000^4:ℤ))
    (hdet_k16_n04_026 : (fullMatrix (scaleRows 10000 z_k16_n04_026)).det = (-1177056540000:ℤ) / (10000^4:ℤ)) :
    (jac (scaleRows 10000 z_k16_n04_000) * (normVol 3 * ((8736955909417876372930122293151128793600000000000000:ℝ) / treeDenom 4 4 (10^18) 60000000000000))+jac (scaleRows 50000 z_k16_n04_001) * (normVol 3 * ((102563942655349812432780081127559550182400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n04_002) * (normVol 3 * ((47264781218526683078554320074198425843200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n04_003) * (normVol 3 * ((11419628697824180333502513198368773785600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n04_004) * (normVol 3 * ((50815346241047134697201910337241448960000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n04_005) * (normVol 3 * ((12100765490048500746259937692409089228800000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n04_006) * (normVol 3 * ((163390250345739746582478202927682038387200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 300000 z_k16_n04_007) * (normVol 3 * ((79287034592709592486658992194432365061734400000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k16_n04_008) * (normVol 3 * ((50172228995444652144109382301118860096768000000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000))+jac (scaleRows 150000 z_k16_n04_009) * (normVol 3 * ((5104379010746851426342781173632711660940800000000000000:ℝ) / treeDenom 4 4 (10^18) 900000000000000))+jac (scaleRows 50000 z_k16_n04_010) * (normVol 3 * ((511355418319611840610785761302713769296000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n04_011) * (normVol 3 * ((195475635819584207730595006264397689689600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n04_012) * (normVol 3 * ((117453608272055822032584268858396914825600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n04_013) * (normVol 3 * ((539497126410377652016972374635174132582400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n04_014) * (normVol 3 * ((405896181108985042331572705157701125926400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n04_015) * (normVol 3 * ((162323539672655439094579707767595414912000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n04_016) * (normVol 3 * ((148968221060444508417090479242474216512000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n04_017) * (normVol 3 * ((243384269007539730995887608397556099712000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n04_018) * (normVol 3 * ((134057885926038944343662888498713762137600000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 100000 z_k16_n04_019) * (normVol 3 * ((133784371497970846106675334513929930342400000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n04_020) * (normVol 3 * ((105685146649327270705596921491429078937600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k16_n04_021) * (normVol 3 * ((134928992219907797841683473333553922048000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 50000 z_k16_n04_022) * (normVol 3 * ((4875530907192896845399197366150670566720000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n04_023) * (normVol 3 * ((3463319709270436689558415584837730621094400000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n04_024) * (normVol 3 * ((5426128151448863540931376351887873512448000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k16_n04_025) * (normVol 3 * ((1479160186392251566658975946028970980147200000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 10000 z_k16_n04_026) * (normVol 3 * ((3449906002305914594308190282875249728000000000000000:ℝ) / treeDenom 4 4 (10^18) 60000000000000))) ≤ (rate 16 2:ℝ) / 10^14 := by
  calc
    _ ≤ ((481286087:ℝ) / 10^14+(464948117:ℝ) / 10^14+(214263127:ℝ) / 10^14+(51768046:ℝ) / 10^14+(473926841:ℝ) / 10^14+(112857198:ℝ) / 10^14+(3091393189:ℝ) / 10^14+(521711386:ℝ) / 10^14+(1983194478:ℝ) / 10^14+(4229155450:ℝ) / 10^14+(5340618347:ℝ) / 10^14+(1180114599:ℝ) / 10^14+(1226690621:ℝ) / 10^14+(6700810176:ℝ) / 10^14+(8721481772:ℝ) / 10^14+(3487842110:ℝ) / 10^14+(6493526768:ℝ) / 10^14+(6132568037:ℝ) / 10^14+(841448660:ℝ) / 10^14+(11799500:ℝ) / 10^14+(224781490:ℝ) / 10^14+(71488676:ℝ) / 10^14+(489629767764:ℝ) / 10^14+(50082585049:ℝ) / 10^14+(12249133656:ℝ) / 10^14+(259059613:ℝ) / 10^14+(3824808025:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k16_n04_000 hdet_k16_n04_000) (price_k16_n04_001 hdet_k16_n04_001)) (price_k16_n04_002 hdet_k16_n04_002)) (price_k16_n04_003 hdet_k16_n04_003)) (price_k16_n04_004 hdet_k16_n04_004)) (price_k16_n04_005 hdet_k16_n04_005)) (price_k16_n04_006 hdet_k16_n04_006)) (price_k16_n04_007 hdet_k16_n04_007)) (price_k16_n04_008 hdet_k16_n04_008)) (price_k16_n04_009 hdet_k16_n04_009)) (price_k16_n04_010 hdet_k16_n04_010)) (price_k16_n04_011 hdet_k16_n04_011)) (price_k16_n04_012 hdet_k16_n04_012)) (price_k16_n04_013 hdet_k16_n04_013)) (price_k16_n04_014 hdet_k16_n04_014)) (price_k16_n04_015 hdet_k16_n04_015)) (price_k16_n04_016 hdet_k16_n04_016)) (price_k16_n04_017 hdet_k16_n04_017)) (price_k16_n04_018 hdet_k16_n04_018)) (price_k16_n04_019 hdet_k16_n04_019)) (price_k16_n04_020 hdet_k16_n04_020)) (price_k16_n04_021 hdet_k16_n04_021)) (price_k16_n04_022 hdet_k16_n04_022)) (price_k16_n04_023 hdet_k16_n04_023)) (price_k16_n04_024 hdet_k16_n04_024)) (price_k16_n04_025 hdet_k16_n04_025)) (price_k16_n04_026 hdet_k16_n04_026)
    _ = _ := by rw [←units_k16_n04]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k16_n04

#print axioms price_group_k16_n04

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k16_n04
    (hf : FiniteKK 16 3)
    {D_k16_n04_000 : Set (cube 3)}
    (hmeas_k16_n04_000 : MeasurableSet D_k16_n04_000)
    (hasc_k16_n04_000 : D_k16_n04_000 ⊆ ascending 3)
    (hgeom_k16_n04_000 : ∀ x ∈ D_k16_n04_000, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k16_n04_000 : (fullMatrix (scaleRows 10000 z_k16_n04_000)).det = (58484140000:ℤ) / (10000^4:ℤ))
    {D_k16_n04_001 : Set (cube 3)}
    (hmeas_k16_n04_001 : MeasurableSet D_k16_n04_001)
    (hasc_k16_n04_001 : D_k16_n04_001 ⊆ ascending 3)
    (hgeom_k16_n04_001 : ∀ x ∈ D_k16_n04_001, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k16_n04_001 : (fullMatrix (scaleRows 50000 z_k16_n04_001)).det = (-75201197500000:ℤ) / (50000^4:ℤ))
    {D_k16_n04_002 : Set (cube 3)}
    (hmeas_k16_n04_002 : MeasurableSet D_k16_n04_002)
    (hasc_k16_n04_002 : D_k16_n04_002 ⊆ ascending 3)
    (hgeom_k16_n04_002 : ∀ x ∈ D_k16_n04_002, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k16_n04_002 : (fullMatrix (scaleRows 50000 z_k16_n04_002)).det = (-75201197500000:ℤ) / (50000^4:ℤ))
    {D_k16_n04_003 : Set (cube 3)}
    (hmeas_k16_n04_003 : MeasurableSet D_k16_n04_003)
    (hasc_k16_n04_003 : D_k16_n04_003 ⊆ ascending 3)
    (hgeom_k16_n04_003 : ∀ x ∈ D_k16_n04_003, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k16_n04_003 : (fullMatrix (scaleRows 50000 z_k16_n04_003)).det = (75201197500000:ℤ) / (50000^4:ℤ))
    {D_k16_n04_004 : Set (cube 3)}
    (hmeas_k16_n04_004 : MeasurableSet D_k16_n04_004)
    (hasc_k16_n04_004 : D_k16_n04_004 ⊆ ascending 3)
    (hgeom_k16_n04_004 : ∀ x ∈ D_k16_n04_004, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k16_n04_004 : (fullMatrix (scaleRows 50000 z_k16_n04_004)).det = (154714631500000:ℤ) / (50000^4:ℤ))
    {D_k16_n04_005 : Set (cube 3)}
    (hmeas_k16_n04_005 : MeasurableSet D_k16_n04_005)
    (hasc_k16_n04_005 : D_k16_n04_005 ⊆ ascending 3)
    (hgeom_k16_n04_005 : ∀ x ∈ D_k16_n04_005, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k16_n04_005 : (fullMatrix (scaleRows 50000 z_k16_n04_005)).det = (-154714631500000:ℤ) / (50000^4:ℤ))
    {D_k16_n04_006 : Set (cube 3)}
    (hmeas_k16_n04_006 : MeasurableSet D_k16_n04_006)
    (hasc_k16_n04_006 : D_k16_n04_006 ⊆ ascending 3)
    (hgeom_k16_n04_006 : ∀ x ∈ D_k16_n04_006, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k16_n04_006 : (fullMatrix (scaleRows 50000 z_k16_n04_006)).det = (313865137050000:ℤ) / (50000^4:ℤ))
    {D_k16_n04_007 : Set (cube 3)}
    (hmeas_k16_n04_007 : MeasurableSet D_k16_n04_007)
    (hasc_k16_n04_007 : D_k16_n04_007 ⊆ ascending 3)
    (hgeom_k16_n04_007 : ∀ x ∈ D_k16_n04_007, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k16_n04_007 : (fullMatrix (scaleRows 300000 z_k16_n04_007)).det = (-5092729545600000:ℤ) / (300000^4:ℤ))
    {D_k16_n04_008 : Set (cube 3)}
    (hmeas_k16_n04_008 : MeasurableSet D_k16_n04_008)
    (hasc_k16_n04_008 : D_k16_n04_008 ⊆ ascending 3)
    (hgeom_k16_n04_008 : ∀ x ∈ D_k16_n04_008, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k16_n04_008 : (fullMatrix (scaleRows 300000 z_k16_n04_008)).det = (30593163099600000:ℤ) / (300000^4:ℤ))
    {D_k16_n04_009 : Set (cube 3)}
    (hmeas_k16_n04_009 : MeasurableSet D_k16_n04_009)
    (hasc_k16_n04_009 : D_k16_n04_009 ⊆ ascending 3)
    (hgeom_k16_n04_009 : ∀ x ∈ D_k16_n04_009, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 0 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k16_n04_009 : (fullMatrix (scaleRows 150000 z_k16_n04_009)).det = (-10019665750500000:ℤ) / (150000^4:ℤ))
    {D_k16_n04_010 : Set (cube 3)}
    (hmeas_k16_n04_010 : MeasurableSet D_k16_n04_010)
    (hasc_k16_n04_010 : D_k16_n04_010 ⊆ ascending 3)
    (hgeom_k16_n04_010 : ∀ x ∈ D_k16_n04_010, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k16_n04_010 : (fullMatrix (scaleRows 50000 z_k16_n04_010)).det = (173254152500000:ℤ) / (50000^4:ℤ))
    {D_k16_n04_011 : Set (cube 3)}
    (hmeas_k16_n04_011 : MeasurableSet D_k16_n04_011)
    (hasc_k16_n04_011 : D_k16_n04_011 ⊆ ascending 3)
    (hgeom_k16_n04_011 : ∀ x ∈ D_k16_n04_011, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k16_n04_011 : (fullMatrix (scaleRows 50000 z_k16_n04_011)).det = (-100148977500000:ℤ) / (50000^4:ℤ))
    {D_k16_n04_012 : Set (cube 3)}
    (hmeas_k16_n04_012 : MeasurableSet D_k16_n04_012)
    (hasc_k16_n04_012 : D_k16_n04_012 ⊆ ascending 3)
    (hgeom_k16_n04_012 : ∀ x ∈ D_k16_n04_012, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k16_n04_012 : (fullMatrix (scaleRows 50000 z_k16_n04_012)).det = (-173254152500000:ℤ) / (50000^4:ℤ))
    {D_k16_n04_013 : Set (cube 3)}
    (hmeas_k16_n04_013 : MeasurableSet D_k16_n04_013)
    (hasc_k16_n04_013 : D_k16_n04_013 ⊆ ascending 3)
    (hgeom_k16_n04_013 : ∀ x ∈ D_k16_n04_013, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k16_n04_013 : (fullMatrix (scaleRows 50000 z_k16_n04_013)).det = (206040763500000:ℤ) / (50000^4:ℤ))
    {D_k16_n04_014 : Set (cube 3)}
    (hmeas_k16_n04_014 : MeasurableSet D_k16_n04_014)
    (hasc_k16_n04_014 : D_k16_n04_014 ⊆ ascending 3)
    (hgeom_k16_n04_014 : ∀ x ∈ D_k16_n04_014, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k16_n04_014 : (fullMatrix (scaleRows 50000 z_k16_n04_014)).det = (356443158500000:ℤ) / (50000^4:ℤ))
    {D_k16_n04_015 : Set (cube 3)}
    (hmeas_k16_n04_015 : MeasurableSet D_k16_n04_015)
    (hasc_k16_n04_015 : D_k16_n04_015 ⊆ ascending 3)
    (hgeom_k16_n04_015 : ∀ x ∈ D_k16_n04_015, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k16_n04_015 : (fullMatrix (scaleRows 50000 z_k16_n04_015)).det = (356443158500000:ℤ) / (50000^4:ℤ))
    {D_k16_n04_016 : Set (cube 3)}
    (hmeas_k16_n04_016 : MeasurableSet D_k16_n04_016)
    (hasc_k16_n04_016 : D_k16_n04_016 ⊆ ascending 3)
    (hgeom_k16_n04_016 : ∀ x ∈ D_k16_n04_016, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k16_n04_016 : (fullMatrix (scaleRows 50000 z_k16_n04_016)).det = (-723106015950000:ℤ) / (50000^4:ℤ))
    {D_k16_n04_017 : Set (cube 3)}
    (hmeas_k16_n04_017 : MeasurableSet D_k16_n04_017)
    (hasc_k16_n04_017 : D_k16_n04_017 ⊆ ascending 3)
    (hgeom_k16_n04_017 : ∀ x ∈ D_k16_n04_017, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k16_n04_017 : (fullMatrix (scaleRows 50000 z_k16_n04_017)).det = (-417988989450000:ℤ) / (50000^4:ℤ))
    {D_k16_n04_018 : Set (cube 3)}
    (hmeas_k16_n04_018 : MeasurableSet D_k16_n04_018)
    (hasc_k16_n04_018 : D_k16_n04_018 ⊆ ascending 3)
    (hgeom_k16_n04_018 : ∀ x ∈ D_k16_n04_018, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k16_n04_018 : (fullMatrix (scaleRows 50000 z_k16_n04_018)).det = (-104123852400000:ℤ) / (50000^4:ℤ))
    {D_k16_n04_019 : Set (cube 3)}
    (hmeas_k16_n04_019 : MeasurableSet D_k16_n04_019)
    (hasc_k16_n04_019 : D_k16_n04_019 ⊆ ascending 3)
    (hgeom_k16_n04_019 : ∀ x ∈ D_k16_n04_019, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k16_n04_019 : (fullMatrix (scaleRows 100000 z_k16_n04_019)).det = (-93638220800000:ℤ) / (100000^4:ℤ))
    {D_k16_n04_020 : Set (cube 3)}
    (hmeas_k16_n04_020 : MeasurableSet D_k16_n04_020)
    (hasc_k16_n04_020 : D_k16_n04_020 ⊆ ascending 3)
    (hgeom_k16_n04_020 : ∀ x ∈ D_k16_n04_020, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k16_n04_020 : (fullMatrix (scaleRows 100000 z_k16_n04_020)).det = (2258091500400000:ℤ) / (100000^4:ℤ))
    {D_k16_n04_021 : Set (cube 3)}
    (hmeas_k16_n04_021 : MeasurableSet D_k16_n04_021)
    (hasc_k16_n04_021 : D_k16_n04_021 ⊆ ascending 3)
    (hgeom_k16_n04_021 : ∀ x ∈ D_k16_n04_021, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k16_n04_021 : (fullMatrix (scaleRows 100000 z_k16_n04_021)).det = (562505692800000:ℤ) / (100000^4:ℤ))
    {D_k16_n04_022 : Set (cube 3)}
    (hmeas_k16_n04_022 : MeasurableSet D_k16_n04_022)
    (hasc_k16_n04_022 : D_k16_n04_022 ⊆ ascending 3)
    (hgeom_k16_n04_022 : ∀ x ∈ D_k16_n04_022, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k16_n04_022 : (fullMatrix (scaleRows 50000 z_k16_n04_022)).det = (1665945811050000:ℤ) / (50000^4:ℤ))
    {D_k16_n04_023 : Set (cube 3)}
    (hmeas_k16_n04_023 : MeasurableSet D_k16_n04_023)
    (hasc_k16_n04_023 : D_k16_n04_023 ⊆ ascending 3)
    (hgeom_k16_n04_023 : ∀ x ∈ D_k16_n04_023, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k16_n04_023 : (fullMatrix (scaleRows 50000 z_k16_n04_023)).det = (-239888331600000:ℤ) / (50000^4:ℤ))
    {D_k16_n04_024 : Set (cube 3)}
    (hmeas_k16_n04_024 : MeasurableSet D_k16_n04_024)
    (hasc_k16_n04_024 : D_k16_n04_024 ⊆ ascending 3)
    (hgeom_k16_n04_024 : ∀ x ∈ D_k16_n04_024, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k16_n04_024 : (fullMatrix (scaleRows 50000 z_k16_n04_024)).det = (37448144000000:ℤ) / (50000^4:ℤ))
    {D_k16_n04_025 : Set (cube 3)}
    (hmeas_k16_n04_025 : MeasurableSet D_k16_n04_025)
    (hasc_k16_n04_025 : D_k16_n04_025 ⊆ ascending 3)
    (hgeom_k16_n04_025 : ∀ x ∈ D_k16_n04_025, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 16) (finish x) 2 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k16_n04_025 : (fullMatrix (scaleRows 50000 z_k16_n04_025)).det = (-2905356800000:ℤ) / (50000^4:ℤ))
    {D_k16_n04_026 : Set (cube 3)}
    (hmeas_k16_n04_026 : MeasurableSet D_k16_n04_026)
    (hasc_k16_n04_026 : D_k16_n04_026 ⊆ ascending 3)
    (hgeom_k16_n04_026 : ∀ x ∈ D_k16_n04_026, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents4_1 ∧ ExtD.rankAt (zeta 16) (finish x) 1 ∧ readsCut 16 (finish x) (ExtD.rankFlag 4 0))
    (hdet_k16_n04_026 : (fullMatrix (scaleRows 10000 z_k16_n04_026)).det = (-1177056540000:ℤ) / (10000^4:ℤ)) :
    (sheet 16 (shell (scaleRows 10000 z_k16_n04_000) ∩ D_k16_n04_000)+sheet 16 (shell (scaleRows 50000 z_k16_n04_001) ∩ D_k16_n04_001)+sheet 16 (shell (scaleRows 50000 z_k16_n04_002) ∩ D_k16_n04_002)+sheet 16 (shell (scaleRows 50000 z_k16_n04_003) ∩ D_k16_n04_003)+sheet 16 (shell (scaleRows 50000 z_k16_n04_004) ∩ D_k16_n04_004)+sheet 16 (shell (scaleRows 50000 z_k16_n04_005) ∩ D_k16_n04_005)+sheet 16 (shell (scaleRows 50000 z_k16_n04_006) ∩ D_k16_n04_006)+sheet 16 (shell (scaleRows 300000 z_k16_n04_007) ∩ D_k16_n04_007)+sheet 16 (shell (scaleRows 300000 z_k16_n04_008) ∩ D_k16_n04_008)+sheet 16 (shell (scaleRows 150000 z_k16_n04_009) ∩ D_k16_n04_009)+sheet 16 (shell (scaleRows 50000 z_k16_n04_010) ∩ D_k16_n04_010)+sheet 16 (shell (scaleRows 50000 z_k16_n04_011) ∩ D_k16_n04_011)+sheet 16 (shell (scaleRows 50000 z_k16_n04_012) ∩ D_k16_n04_012)+sheet 16 (shell (scaleRows 50000 z_k16_n04_013) ∩ D_k16_n04_013)+sheet 16 (shell (scaleRows 50000 z_k16_n04_014) ∩ D_k16_n04_014)+sheet 16 (shell (scaleRows 50000 z_k16_n04_015) ∩ D_k16_n04_015)+sheet 16 (shell (scaleRows 50000 z_k16_n04_016) ∩ D_k16_n04_016)+sheet 16 (shell (scaleRows 50000 z_k16_n04_017) ∩ D_k16_n04_017)+sheet 16 (shell (scaleRows 50000 z_k16_n04_018) ∩ D_k16_n04_018)+sheet 16 (shell (scaleRows 100000 z_k16_n04_019) ∩ D_k16_n04_019)+sheet 16 (shell (scaleRows 100000 z_k16_n04_020) ∩ D_k16_n04_020)+sheet 16 (shell (scaleRows 100000 z_k16_n04_021) ∩ D_k16_n04_021)+sheet 16 (shell (scaleRows 50000 z_k16_n04_022) ∩ D_k16_n04_022)+sheet 16 (shell (scaleRows 50000 z_k16_n04_023) ∩ D_k16_n04_023)+sheet 16 (shell (scaleRows 50000 z_k16_n04_024) ∩ D_k16_n04_024)+sheet 16 (shell (scaleRows 50000 z_k16_n04_025) ∩ D_k16_n04_025)+sheet 16 (shell (scaleRows 10000 z_k16_n04_026) ∩ D_k16_n04_026)) ≤ (rate 16 2:ℝ) / 10^14 := by
  calc
    _ ≤ ((481286087:ℝ) / 10^14+(464948117:ℝ) / 10^14+(214263127:ℝ) / 10^14+(51768046:ℝ) / 10^14+(473926841:ℝ) / 10^14+(112857198:ℝ) / 10^14+(3091393189:ℝ) / 10^14+(521711386:ℝ) / 10^14+(1983194478:ℝ) / 10^14+(4229155450:ℝ) / 10^14+(5340618347:ℝ) / 10^14+(1180114599:ℝ) / 10^14+(1226690621:ℝ) / 10^14+(6700810176:ℝ) / 10^14+(8721481772:ℝ) / 10^14+(3487842110:ℝ) / 10^14+(6493526768:ℝ) / 10^14+(6132568037:ℝ) / 10^14+(841448660:ℝ) / 10^14+(11799500:ℝ) / 10^14+(224781490:ℝ) / 10^14+(71488676:ℝ) / 10^14+(489629767764:ℝ) / 10^14+(50082585049:ℝ) / 10^14+(12249133656:ℝ) / 10^14+(259059613:ℝ) / 10^14+(3824808025:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k16_n04_000 hf hmeas_k16_n04_000 hasc_k16_n04_000 hgeom_k16_n04_000 hdet_k16_n04_000) (sheet_k16_n04_001 hf hmeas_k16_n04_001 hasc_k16_n04_001 hgeom_k16_n04_001 hdet_k16_n04_001)) (sheet_k16_n04_002 hf hmeas_k16_n04_002 hasc_k16_n04_002 hgeom_k16_n04_002 hdet_k16_n04_002)) (sheet_k16_n04_003 hf hmeas_k16_n04_003 hasc_k16_n04_003 hgeom_k16_n04_003 hdet_k16_n04_003)) (sheet_k16_n04_004 hf hmeas_k16_n04_004 hasc_k16_n04_004 hgeom_k16_n04_004 hdet_k16_n04_004)) (sheet_k16_n04_005 hf hmeas_k16_n04_005 hasc_k16_n04_005 hgeom_k16_n04_005 hdet_k16_n04_005)) (sheet_k16_n04_006 hf hmeas_k16_n04_006 hasc_k16_n04_006 hgeom_k16_n04_006 hdet_k16_n04_006)) (sheet_k16_n04_007 hf hmeas_k16_n04_007 hasc_k16_n04_007 hgeom_k16_n04_007 hdet_k16_n04_007)) (sheet_k16_n04_008 hf hmeas_k16_n04_008 hasc_k16_n04_008 hgeom_k16_n04_008 hdet_k16_n04_008)) (sheet_k16_n04_009 hf hmeas_k16_n04_009 hasc_k16_n04_009 hgeom_k16_n04_009 hdet_k16_n04_009)) (sheet_k16_n04_010 hf hmeas_k16_n04_010 hasc_k16_n04_010 hgeom_k16_n04_010 hdet_k16_n04_010)) (sheet_k16_n04_011 hf hmeas_k16_n04_011 hasc_k16_n04_011 hgeom_k16_n04_011 hdet_k16_n04_011)) (sheet_k16_n04_012 hf hmeas_k16_n04_012 hasc_k16_n04_012 hgeom_k16_n04_012 hdet_k16_n04_012)) (sheet_k16_n04_013 hf hmeas_k16_n04_013 hasc_k16_n04_013 hgeom_k16_n04_013 hdet_k16_n04_013)) (sheet_k16_n04_014 hf hmeas_k16_n04_014 hasc_k16_n04_014 hgeom_k16_n04_014 hdet_k16_n04_014)) (sheet_k16_n04_015 hf hmeas_k16_n04_015 hasc_k16_n04_015 hgeom_k16_n04_015 hdet_k16_n04_015)) (sheet_k16_n04_016 hf hmeas_k16_n04_016 hasc_k16_n04_016 hgeom_k16_n04_016 hdet_k16_n04_016)) (sheet_k16_n04_017 hf hmeas_k16_n04_017 hasc_k16_n04_017 hgeom_k16_n04_017 hdet_k16_n04_017)) (sheet_k16_n04_018 hf hmeas_k16_n04_018 hasc_k16_n04_018 hgeom_k16_n04_018 hdet_k16_n04_018)) (sheet_k16_n04_019 hf hmeas_k16_n04_019 hasc_k16_n04_019 hgeom_k16_n04_019 hdet_k16_n04_019)) (sheet_k16_n04_020 hf hmeas_k16_n04_020 hasc_k16_n04_020 hgeom_k16_n04_020 hdet_k16_n04_020)) (sheet_k16_n04_021 hf hmeas_k16_n04_021 hasc_k16_n04_021 hgeom_k16_n04_021 hdet_k16_n04_021)) (sheet_k16_n04_022 hf hmeas_k16_n04_022 hasc_k16_n04_022 hgeom_k16_n04_022 hdet_k16_n04_022)) (sheet_k16_n04_023 hf hmeas_k16_n04_023 hasc_k16_n04_023 hgeom_k16_n04_023 hdet_k16_n04_023)) (sheet_k16_n04_024 hf hmeas_k16_n04_024 hasc_k16_n04_024 hgeom_k16_n04_024 hdet_k16_n04_024)) (sheet_k16_n04_025 hf hmeas_k16_n04_025 hasc_k16_n04_025 hgeom_k16_n04_025 hdet_k16_n04_025)) (sheet_k16_n04_026 hf hmeas_k16_n04_026 hasc_k16_n04_026 hgeom_k16_n04_026 hdet_k16_n04_026)
    _ = _ := by rw [←units_k16_n04]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k16_n04

end
end PrimeGap37.ExtM

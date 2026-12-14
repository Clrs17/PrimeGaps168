import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k08_n04_000 : intRows 4 := ![![7674,7674,13489,21163],![10214,10214,10949,18623],![7674,10214,10949,21163],![8944,8944,10949,21163]]

def a_k08_n04_000 : digs 4 := ![149888340000000,183873540000000,149888340000000,149888340000000]

def plan_k08_n04_000 : MidPlan 4 4 := (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k08_n04_000 : ∀ i, ∑ j, z_k08_n04_000 i j = 50000 := by
  decide +kernel

theorem normalized_k08_n04_000 : normalized (scaleRows 50000 z_k08_n04_000) :=
  normalized_of_rows (by decide) rows_k08_n04_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k08_n04_000 : a_k08_n04_000 = fun i => ExtD.bitHeight 8 383 2 3 50000 (z_k08_n04_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k08_n04_000 : wideNumer (10^18) plan_k08_n04_000 50000 z_k08_n04_000 a_k08_n04_000 = some 8187243556318316458961518537113513047040000000000000000 := by
  decide +kernel

theorem chopped_k08_n04_000 : Chopped (scaleRows 50000 z_k08_n04_000) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 8 383 2 3 50000 (z_k08_n04_000 i))) ((8187243556318316458961518537113513047040000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k08_n04_000]
  exact run_wide (by decide) (by decide) evaluate_k08_n04_000

theorem price_k08_n04_000 (hdet : (fullMatrix (scaleRows 50000 z_k08_n04_000)).det = (409676600000000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k08_n04_000) * (normVol 3 * ((8187243556318316458961518537113513047040000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (202191967082:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k08_n04_000 hdet (by decide +kernel)

theorem sheet_k08_n04_000 (hf : FiniteKK 8 3) {D_k08_n04_000 : Set (cube 3)} (hmeas : MeasurableSet D_k08_n04_000)
    (hasc : D_k08_n04_000 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k08_n04_000, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 8) (finish x) 2 ∧ readsCut 8 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 50000 z_k08_n04_000)).det = (409676600000000:ℤ) / (50000^4:ℤ)) :
    sheet 8 (shell (scaleRows 50000 z_k08_n04_000) ∩ D_k08_n04_000) ≤ (202191967082:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k08_n04_000 50000 z_k08_n04_000 (fun i => ExtD.bitHeight 8 383 2 3 50000 (z_k08_n04_000 i)) = some 8187243556318316458961518537113513047040000000000000000 := by
    rw [←height_k08_n04_000]
    exact evaluate_k08_n04_000
  have htracks : tracks 8 D_k08_n04_000 (scaleRows 50000 z_k08_n04_000) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 8 383 2 3 50000 (z_k08_n04_000 i))) := by
    exact ExtD.family4_tracks (k := 8) (T := 383) (q := 2) (r := 3)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k08_n04_000) (D := D_k08_n04_000)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k08_n04_000 hasc hgeom
  have hp := price_wide (k := 8) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 8187243556318316458961518537113513047040000000000000000) (A := fun i => ExtD.bitHeight 8 383 2 3 50000 (z_k08_n04_000 i)) (Z := z_k08_n04_000) (D := D_k08_n04_000) (t := plan_k08_n04_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k08_n04_000 htracks
  exact hp.trans (price_k08_n04_000 hdet)

#print axioms rows_k08_n04_000

#print axioms normalized_k08_n04_000

#print axioms height_k08_n04_000

#print axioms evaluate_k08_n04_000

#print axioms chopped_k08_n04_000

#print axioms price_k08_n04_000

#print axioms sheet_k08_n04_000

def z_k08_n04_001 : intRows 4 := ![![21163,21163,21163,36511],![20800,21163,21163,36874],![20800,20800,20800,37600],![20800,20800,21526,36874]]

def a_k08_n04_001 : digs 4 := ![357181380000000,352324440000000,342610560000000,352324440000000]

def plan_k08_n04_001 : MidPlan 4 4 := (.node 0 2 (.node 2 3 (.node 0 3 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 0 3 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k08_n04_001 : ∀ i, ∑ j, z_k08_n04_001 i j = 100000 := by
  decide +kernel

theorem normalized_k08_n04_001 : normalized (scaleRows 100000 z_k08_n04_001) :=
  normalized_of_rows (by decide) rows_k08_n04_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k08_n04_001 : a_k08_n04_001 = fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k08_n04_001 : wideNumer (10^18) plan_k08_n04_001 100000 z_k08_n04_001 a_k08_n04_001 = some 17672679111049227764198449823698989623424000000000000000 := by
  decide +kernel

theorem chopped_k08_n04_001 : Chopped (scaleRows 100000 z_k08_n04_001) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_001 i))) ((17672679111049227764198449823698989623424000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k08_n04_001]
  exact run_wide (by decide) (by decide) evaluate_k08_n04_001

theorem price_k08_n04_001 (hdet : (fullMatrix (scaleRows 100000 z_k08_n04_001)).det = (-9566429400000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k08_n04_001) * (normVol 3 * ((17672679111049227764198449823698989623424000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (159241888:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k08_n04_001 hdet (by decide +kernel)

theorem sheet_k08_n04_001 (hf : FiniteKK 8 3) {D_k08_n04_001 : Set (cube 3)} (hmeas : MeasurableSet D_k08_n04_001)
    (hasc : D_k08_n04_001 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k08_n04_001, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 8) (finish x) 3 ∧ readsCut 8 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k08_n04_001)).det = (-9566429400000:ℤ) / (100000^4:ℤ)) :
    sheet 8 (shell (scaleRows 100000 z_k08_n04_001) ∩ D_k08_n04_001) ≤ (159241888:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k08_n04_001 100000 z_k08_n04_001 (fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_001 i)) = some 17672679111049227764198449823698989623424000000000000000 := by
    rw [←height_k08_n04_001]
    exact evaluate_k08_n04_001
  have htracks : tracks 8 D_k08_n04_001 (scaleRows 100000 z_k08_n04_001) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_001 i))) := by
    exact ExtD.family4_tracks (k := 8) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k08_n04_001) (D := D_k08_n04_001)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k08_n04_001 hasc hgeom
  have hp := price_wide (k := 8) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 17672679111049227764198449823698989623424000000000000000) (A := fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_001 i)) (Z := z_k08_n04_001) (D := D_k08_n04_001) (t := plan_k08_n04_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k08_n04_001 htracks
  exact hp.trans (price_k08_n04_001 hdet)

#print axioms rows_k08_n04_001

#print axioms normalized_k08_n04_001

#print axioms height_k08_n04_001

#print axioms evaluate_k08_n04_001

#print axioms chopped_k08_n04_001

#print axioms price_k08_n04_001

#print axioms sheet_k08_n04_001

def z_k08_n04_002 : intRows 4 := ![![15348,21163,21163,42326],![20800,21163,21163,36874],![20800,20800,20800,37600],![20800,20800,21526,36874]]

def a_k08_n04_002 : digs 4 := ![279376680000000,352324440000000,342610560000000,352324440000000]

def plan_k08_n04_002 : MidPlan 4 4 := (.node 0 3 (.node 0 1 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 0 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k08_n04_002 : ∀ i, ∑ j, z_k08_n04_002 i j = 100000 := by
  decide +kernel

theorem normalized_k08_n04_002 : normalized (scaleRows 100000 z_k08_n04_002) :=
  normalized_of_rows (by decide) rows_k08_n04_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k08_n04_002 : a_k08_n04_002 = fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k08_n04_002 : wideNumer (10^18) plan_k08_n04_002 100000 z_k08_n04_002 a_k08_n04_002 = some 18849667077835807784517489484588200180480000000000000000 := by
  decide +kernel

theorem chopped_k08_n04_002 : Chopped (scaleRows 100000 z_k08_n04_002) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_002 i))) ((18849667077835807784517489484588200180480000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k08_n04_002]
  exact run_wide (by decide) (by decide) evaluate_k08_n04_002

theorem price_k08_n04_002 (hdet : (fullMatrix (scaleRows 100000 z_k08_n04_002)).det = (143680917600000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k08_n04_002) * (normVol 3 * ((18849667077835807784517489484588200180480000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (2550984571:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k08_n04_002 hdet (by decide +kernel)

theorem sheet_k08_n04_002 (hf : FiniteKK 8 3) {D_k08_n04_002 : Set (cube 3)} (hmeas : MeasurableSet D_k08_n04_002)
    (hasc : D_k08_n04_002 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k08_n04_002, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 8) (finish x) 3 ∧ readsCut 8 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k08_n04_002)).det = (143680917600000:ℤ) / (100000^4:ℤ)) :
    sheet 8 (shell (scaleRows 100000 z_k08_n04_002) ∩ D_k08_n04_002) ≤ (2550984571:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k08_n04_002 100000 z_k08_n04_002 (fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_002 i)) = some 18849667077835807784517489484588200180480000000000000000 := by
    rw [←height_k08_n04_002]
    exact evaluate_k08_n04_002
  have htracks : tracks 8 D_k08_n04_002 (scaleRows 100000 z_k08_n04_002) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_002 i))) := by
    exact ExtD.family4_tracks (k := 8) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k08_n04_002) (D := D_k08_n04_002)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k08_n04_002 hasc hgeom
  have hp := price_wide (k := 8) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 18849667077835807784517489484588200180480000000000000000) (A := fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_002 i)) (Z := z_k08_n04_002) (D := D_k08_n04_002) (t := plan_k08_n04_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k08_n04_002 htracks
  exact hp.trans (price_k08_n04_002 hdet)

#print axioms rows_k08_n04_002

#print axioms normalized_k08_n04_002

#print axioms height_k08_n04_002

#print axioms evaluate_k08_n04_002

#print axioms chopped_k08_n04_002

#print axioms price_k08_n04_002

#print axioms sheet_k08_n04_002

def z_k08_n04_003 : intRows 4 := ![![15348,21163,21163,42326],![20800,20800,20800,37600],![20800,20800,21526,36874],![15348,20800,21526,42326]]

def a_k08_n04_003 : digs 4 := ![279376680000000,342610560000000,352324440000000,279376680000000]

def plan_k08_n04_003 : MidPlan 4 4 := (.node 0 2 (.node 2 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k08_n04_003 : ∀ i, ∑ j, z_k08_n04_003 i j = 100000 := by
  decide +kernel

theorem normalized_k08_n04_003 : normalized (scaleRows 100000 z_k08_n04_003) :=
  normalized_of_rows (by decide) rows_k08_n04_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k08_n04_003 : a_k08_n04_003 = fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k08_n04_003 : wideNumer (10^18) plan_k08_n04_003 100000 z_k08_n04_003 a_k08_n04_003 = some 20335317844521790214016733435964425667481600000000000000 := by
  decide +kernel

theorem chopped_k08_n04_003 : Chopped (scaleRows 100000 z_k08_n04_003) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_003 i))) ((20335317844521790214016733435964425667481600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k08_n04_003]
  exact run_wide (by decide) (by decide) evaluate_k08_n04_003

theorem price_k08_n04_003 (hdet : (fullMatrix (scaleRows 100000 z_k08_n04_003)).det = (-143680917600000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k08_n04_003) * (normVol 3 * ((20335317844521790214016733435964425667481600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (2752042349:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k08_n04_003 hdet (by decide +kernel)

theorem sheet_k08_n04_003 (hf : FiniteKK 8 3) {D_k08_n04_003 : Set (cube 3)} (hmeas : MeasurableSet D_k08_n04_003)
    (hasc : D_k08_n04_003 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k08_n04_003, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 8) (finish x) 3 ∧ readsCut 8 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k08_n04_003)).det = (-143680917600000:ℤ) / (100000^4:ℤ)) :
    sheet 8 (shell (scaleRows 100000 z_k08_n04_003) ∩ D_k08_n04_003) ≤ (2752042349:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k08_n04_003 100000 z_k08_n04_003 (fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_003 i)) = some 20335317844521790214016733435964425667481600000000000000 := by
    rw [←height_k08_n04_003]
    exact evaluate_k08_n04_003
  have htracks : tracks 8 D_k08_n04_003 (scaleRows 100000 z_k08_n04_003) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_003 i))) := by
    exact ExtD.family4_tracks (k := 8) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k08_n04_003) (D := D_k08_n04_003)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k08_n04_003 hasc hgeom
  have hp := price_wide (k := 8) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 20335317844521790214016733435964425667481600000000000000) (A := fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_003 i)) (Z := z_k08_n04_003) (D := D_k08_n04_003) (t := plan_k08_n04_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k08_n04_003 htracks
  exact hp.trans (price_k08_n04_003 hdet)

#print axioms rows_k08_n04_003

#print axioms normalized_k08_n04_003

#print axioms height_k08_n04_003

#print axioms evaluate_k08_n04_003

#print axioms chopped_k08_n04_003

#print axioms price_k08_n04_003

#print axioms sheet_k08_n04_003

def z_k08_n04_004 : intRows 4 := ![![15348,21163,21163,42326],![20800,20800,20800,37600],![16074,20800,20800,42326],![15348,20800,21526,42326]]

def a_k08_n04_004 : digs 4 := ![279376680000000,342610560000000,279376680000000,279376680000000]

def plan_k08_n04_004 : MidPlan 4 4 := (.node 1 3 (.node 0 1 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 1 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k08_n04_004 : ∀ i, ∑ j, z_k08_n04_004 i j = 100000 := by
  decide +kernel

theorem normalized_k08_n04_004 : normalized (scaleRows 100000 z_k08_n04_004) :=
  normalized_of_rows (by decide) rows_k08_n04_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k08_n04_004 : a_k08_n04_004 = fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k08_n04_004 : wideNumer (10^18) plan_k08_n04_004 100000 z_k08_n04_004 a_k08_n04_004 = some 21395769422155751210910775139183935230835200000000000000 := by
  decide +kernel

theorem chopped_k08_n04_004 : Chopped (scaleRows 100000 z_k08_n04_004) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_004 i))) ((21395769422155751210910775139183935230835200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k08_n04_004]
  exact run_wide (by decide) (by decide) evaluate_k08_n04_004

theorem price_k08_n04_004 (hdet : (fullMatrix (scaleRows 100000 z_k08_n04_004)).det = (124548058800000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k08_n04_004) * (normVol 3 * ((21395769422155751210910775139183935230835200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (2509978069:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k08_n04_004 hdet (by decide +kernel)

theorem sheet_k08_n04_004 (hf : FiniteKK 8 3) {D_k08_n04_004 : Set (cube 3)} (hmeas : MeasurableSet D_k08_n04_004)
    (hasc : D_k08_n04_004 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k08_n04_004, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 8) (finish x) 3 ∧ readsCut 8 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k08_n04_004)).det = (124548058800000:ℤ) / (100000^4:ℤ)) :
    sheet 8 (shell (scaleRows 100000 z_k08_n04_004) ∩ D_k08_n04_004) ≤ (2509978069:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k08_n04_004 100000 z_k08_n04_004 (fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_004 i)) = some 21395769422155751210910775139183935230835200000000000000 := by
    rw [←height_k08_n04_004]
    exact evaluate_k08_n04_004
  have htracks : tracks 8 D_k08_n04_004 (scaleRows 100000 z_k08_n04_004) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_004 i))) := by
    exact ExtD.family4_tracks (k := 8) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k08_n04_004) (D := D_k08_n04_004)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k08_n04_004 hasc hgeom
  have hp := price_wide (k := 8) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 21395769422155751210910775139183935230835200000000000000) (A := fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_004 i)) (Z := z_k08_n04_004) (D := D_k08_n04_004) (t := plan_k08_n04_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k08_n04_004 htracks
  exact hp.trans (price_k08_n04_004 hdet)

#print axioms rows_k08_n04_004

#print axioms normalized_k08_n04_004

#print axioms height_k08_n04_004

#print axioms evaluate_k08_n04_004

#print axioms chopped_k08_n04_004

#print axioms price_k08_n04_004

#print axioms sheet_k08_n04_004

def z_k08_n04_005 : intRows 4 := ![![10214,10214,10949,18623],![10400,10400,10400,18800],![10400,10400,10763,18437],![7674,10400,10763,21163]]

def a_k08_n04_005 : digs 4 := ![173673540000000,171305280000000,176162220000000,139688340000000]

def plan_k08_n04_005 : MidPlan 4 4 := (.node 2 3 (.node 1 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 1 2 .leaf .leaf))) (.node 2 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k08_n04_005 : ∀ i, ∑ j, z_k08_n04_005 i j = 50000 := by
  decide +kernel

theorem normalized_k08_n04_005 : normalized (scaleRows 50000 z_k08_n04_005) :=
  normalized_of_rows (by decide) rows_k08_n04_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k08_n04_005 : a_k08_n04_005 = fun i => ExtD.bitHeight 8 383 3 3 50000 (z_k08_n04_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k08_n04_005 : wideNumer (10^18) plan_k08_n04_005 50000 z_k08_n04_005 a_k08_n04_005 = some 4775300697117515173807142229163747779340800000000000000 := by
  decide +kernel

theorem chopped_k08_n04_005 : Chopped (scaleRows 50000 z_k08_n04_005) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 8 383 3 3 50000 (z_k08_n04_005 i))) ((4775300697117515173807142229163747779340800000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k08_n04_005]
  exact run_wide (by decide) (by decide) evaluate_k08_n04_005

theorem price_k08_n04_005 (hdet : (fullMatrix (scaleRows 50000 z_k08_n04_005)).det = (9202703400000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k08_n04_005) * (normVol 3 * ((4775300697117515173807142229163747779340800000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (2649117234:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k08_n04_005 hdet (by decide +kernel)

theorem sheet_k08_n04_005 (hf : FiniteKK 8 3) {D_k08_n04_005 : Set (cube 3)} (hmeas : MeasurableSet D_k08_n04_005)
    (hasc : D_k08_n04_005 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k08_n04_005, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 8) (finish x) 3 ∧ readsCut 8 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 50000 z_k08_n04_005)).det = (9202703400000:ℤ) / (50000^4:ℤ)) :
    sheet 8 (shell (scaleRows 50000 z_k08_n04_005) ∩ D_k08_n04_005) ≤ (2649117234:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k08_n04_005 50000 z_k08_n04_005 (fun i => ExtD.bitHeight 8 383 3 3 50000 (z_k08_n04_005 i)) = some 4775300697117515173807142229163747779340800000000000000 := by
    rw [←height_k08_n04_005]
    exact evaluate_k08_n04_005
  have htracks : tracks 8 D_k08_n04_005 (scaleRows 50000 z_k08_n04_005) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 8 383 3 3 50000 (z_k08_n04_005 i))) := by
    exact ExtD.family4_tracks (k := 8) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k08_n04_005) (D := D_k08_n04_005)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k08_n04_005 hasc hgeom
  have hp := price_wide (k := 8) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 4775300697117515173807142229163747779340800000000000000) (A := fun i => ExtD.bitHeight 8 383 3 3 50000 (z_k08_n04_005 i)) (Z := z_k08_n04_005) (D := D_k08_n04_005) (t := plan_k08_n04_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k08_n04_005 htracks
  exact hp.trans (price_k08_n04_005 hdet)

#print axioms rows_k08_n04_005

#print axioms normalized_k08_n04_005

#print axioms height_k08_n04_005

#print axioms evaluate_k08_n04_005

#print axioms chopped_k08_n04_005

#print axioms price_k08_n04_005

#print axioms sheet_k08_n04_005

def z_k08_n04_006 : intRows 4 := ![![10214,10214,10949,18623],![10400,10400,10400,18800],![8037,10400,10400,21163],![7674,10400,10763,21163]]

def a_k08_n04_006 : digs 4 := ![173673540000000,171305280000000,139688340000000,139688340000000]

def plan_k08_n04_006 : MidPlan 4 4 := (.node 1 3 (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 1 2 .leaf .leaf))))

theorem rows_k08_n04_006 : ∀ i, ∑ j, z_k08_n04_006 i j = 50000 := by
  decide +kernel

theorem normalized_k08_n04_006 : normalized (scaleRows 50000 z_k08_n04_006) :=
  normalized_of_rows (by decide) rows_k08_n04_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k08_n04_006 : a_k08_n04_006 = fun i => ExtD.bitHeight 8 383 3 3 50000 (z_k08_n04_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k08_n04_006 : wideNumer (10^18) plan_k08_n04_006 50000 z_k08_n04_006 a_k08_n04_006 = some 5027773774019768786320644582829231945920000000000000000 := by
  decide +kernel

theorem chopped_k08_n04_006 : Chopped (scaleRows 50000 z_k08_n04_006) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 8 383 3 3 50000 (z_k08_n04_006 i))) ((5027773774019768786320644582829231945920000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k08_n04_006]
  exact run_wide (by decide) (by decide) evaluate_k08_n04_006

theorem price_k08_n04_006 (hdet : (fullMatrix (scaleRows 50000 z_k08_n04_006)).det = (-7977251700000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k08_n04_006) * (normVol 3 * ((5027773774019768786320644582829231945920000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (2417764811:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k08_n04_006 hdet (by decide +kernel)

theorem sheet_k08_n04_006 (hf : FiniteKK 8 3) {D_k08_n04_006 : Set (cube 3)} (hmeas : MeasurableSet D_k08_n04_006)
    (hasc : D_k08_n04_006 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k08_n04_006, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 8) (finish x) 3 ∧ readsCut 8 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 50000 z_k08_n04_006)).det = (-7977251700000:ℤ) / (50000^4:ℤ)) :
    sheet 8 (shell (scaleRows 50000 z_k08_n04_006) ∩ D_k08_n04_006) ≤ (2417764811:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k08_n04_006 50000 z_k08_n04_006 (fun i => ExtD.bitHeight 8 383 3 3 50000 (z_k08_n04_006 i)) = some 5027773774019768786320644582829231945920000000000000000 := by
    rw [←height_k08_n04_006]
    exact evaluate_k08_n04_006
  have htracks : tracks 8 D_k08_n04_006 (scaleRows 50000 z_k08_n04_006) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 8 383 3 3 50000 (z_k08_n04_006 i))) := by
    exact ExtD.family4_tracks (k := 8) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k08_n04_006) (D := D_k08_n04_006)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k08_n04_006 hasc hgeom
  have hp := price_wide (k := 8) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 5027773774019768786320644582829231945920000000000000000) (A := fun i => ExtD.bitHeight 8 383 3 3 50000 (z_k08_n04_006 i)) (Z := z_k08_n04_006) (D := D_k08_n04_006) (t := plan_k08_n04_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k08_n04_006 htracks
  exact hp.trans (price_k08_n04_006 hdet)

#print axioms rows_k08_n04_006

#print axioms normalized_k08_n04_006

#print axioms height_k08_n04_006

#print axioms evaluate_k08_n04_006

#print axioms chopped_k08_n04_006

#print axioms price_k08_n04_006

#print axioms sheet_k08_n04_006

def z_k08_n04_007 : intRows 4 := ![![20428,20428,21898,37246],![20800,20800,20800,37600],![16074,20800,20800,42326],![18437,18437,20800,42326]]

def a_k08_n04_007 : digs 4 := ![347347080000000,342610560000000,279376680000000,279376680000000]

def plan_k08_n04_007 : MidPlan 4 4 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf))))

theorem rows_k08_n04_007 : ∀ i, ∑ j, z_k08_n04_007 i j = 100000 := by
  decide +kernel

theorem normalized_k08_n04_007 : normalized (scaleRows 100000 z_k08_n04_007) :=
  normalized_of_rows (by decide) rows_k08_n04_007

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k08_n04_007 : a_k08_n04_007 = fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_007 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k08_n04_007 : wideNumer (10^18) plan_k08_n04_007 100000 z_k08_n04_007 a_k08_n04_007 = some 19603608789777900836206027066026268763289600000000000000 := by
  decide +kernel

theorem chopped_k08_n04_007 : Chopped (scaleRows 100000 z_k08_n04_007) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_007 i))) ((19603608789777900836206027066026268763289600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k08_n04_007]
  exact run_wide (by decide) (by decide) evaluate_k08_n04_007

theorem price_k08_n04_007 (hdet : (fullMatrix (scaleRows 100000 z_k08_n04_007)).det = (1226195672400000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k08_n04_007) * (normVol 3 * ((19603608789777900836206027066026268763289600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (22641274028:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k08_n04_007 hdet (by decide +kernel)

theorem sheet_k08_n04_007 (hf : FiniteKK 8 3) {D_k08_n04_007 : Set (cube 3)} (hmeas : MeasurableSet D_k08_n04_007)
    (hasc : D_k08_n04_007 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k08_n04_007, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 8) (finish x) 3 ∧ readsCut 8 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k08_n04_007)).det = (1226195672400000:ℤ) / (100000^4:ℤ)) :
    sheet 8 (shell (scaleRows 100000 z_k08_n04_007) ∩ D_k08_n04_007) ≤ (22641274028:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k08_n04_007 100000 z_k08_n04_007 (fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_007 i)) = some 19603608789777900836206027066026268763289600000000000000 := by
    rw [←height_k08_n04_007]
    exact evaluate_k08_n04_007
  have htracks : tracks 8 D_k08_n04_007 (scaleRows 100000 z_k08_n04_007) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_007 i))) := by
    exact ExtD.family4_tracks (k := 8) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k08_n04_007) (D := D_k08_n04_007)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k08_n04_007 hasc hgeom
  have hp := price_wide (k := 8) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 19603608789777900836206027066026268763289600000000000000) (A := fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_007 i)) (Z := z_k08_n04_007) (D := D_k08_n04_007) (t := plan_k08_n04_007)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k08_n04_007 htracks
  exact hp.trans (price_k08_n04_007 hdet)

#print axioms rows_k08_n04_007

#print axioms normalized_k08_n04_007

#print axioms height_k08_n04_007

#print axioms evaluate_k08_n04_007

#print axioms chopped_k08_n04_007

#print axioms price_k08_n04_007

#print axioms sheet_k08_n04_007

def z_k08_n04_008 : intRows 4 := ![![10214,10214,10949,18623],![7674,10214,10949,21163],![8037,10400,10400,21163],![7674,10400,10763,21163]]

def a_k08_n04_008 : digs 4 := ![173673540000000,139688340000000,139688340000000,139688340000000]

def plan_k08_n04_008 : MidPlan 4 4 := (.node 0 3 (.node 0 1 (.node 0 3 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 0 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))

theorem rows_k08_n04_008 : ∀ i, ∑ j, z_k08_n04_008 i j = 50000 := by
  decide +kernel

theorem normalized_k08_n04_008 : normalized (scaleRows 50000 z_k08_n04_008) :=
  normalized_of_rows (by decide) rows_k08_n04_008

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k08_n04_008 : a_k08_n04_008 = fun i => ExtD.bitHeight 8 383 3 3 50000 (z_k08_n04_008 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k08_n04_008 : wideNumer (10^18) plan_k08_n04_008 50000 z_k08_n04_008 a_k08_n04_008 = some 5557694471782107427720561483350479837952000000000000000 := by
  decide +kernel

theorem chopped_k08_n04_008 : Chopped (scaleRows 50000 z_k08_n04_008) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 8 383 3 3 50000 (z_k08_n04_008 i))) ((5557694471782107427720561483350479837952000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000) := by
  rw [←height_k08_n04_008]
  exact run_wide (by decide) (by decide) evaluate_k08_n04_008

theorem price_k08_n04_008 (hdet : (fullMatrix (scaleRows 50000 z_k08_n04_008)).det = (8574786000000:ℤ) / (50000^4:ℤ)) :
    jac (scaleRows 50000 z_k08_n04_008) * (normVol 3 * ((5557694471782107427720561483350479837952000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000)) ≤
      (2872784093:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k08_n04_008 hdet (by decide +kernel)

theorem sheet_k08_n04_008 (hf : FiniteKK 8 3) {D_k08_n04_008 : Set (cube 3)} (hmeas : MeasurableSet D_k08_n04_008)
    (hasc : D_k08_n04_008 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k08_n04_008, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 8) (finish x) 3 ∧ readsCut 8 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 50000 z_k08_n04_008)).det = (8574786000000:ℤ) / (50000^4:ℤ)) :
    sheet 8 (shell (scaleRows 50000 z_k08_n04_008) ∩ D_k08_n04_008) ≤ (2872784093:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k08_n04_008 50000 z_k08_n04_008 (fun i => ExtD.bitHeight 8 383 3 3 50000 (z_k08_n04_008 i)) = some 5557694471782107427720561483350479837952000000000000000 := by
    rw [←height_k08_n04_008]
    exact evaluate_k08_n04_008
  have htracks : tracks 8 D_k08_n04_008 (scaleRows 50000 z_k08_n04_008) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 8 383 3 3 50000 (z_k08_n04_008 i))) := by
    exact ExtD.family4_tracks (k := 8) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 50000) (Z := z_k08_n04_008) (D := D_k08_n04_008)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k08_n04_008 hasc hgeom
  have hp := price_wide (k := 8) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 5557694471782107427720561483350479837952000000000000000) (A := fun i => ExtD.bitHeight 8 383 3 3 50000 (z_k08_n04_008 i)) (Z := z_k08_n04_008) (D := D_k08_n04_008) (t := plan_k08_n04_008)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k08_n04_008 htracks
  exact hp.trans (price_k08_n04_008 hdet)

#print axioms rows_k08_n04_008

#print axioms normalized_k08_n04_008

#print axioms height_k08_n04_008

#print axioms evaluate_k08_n04_008

#print axioms chopped_k08_n04_008

#print axioms price_k08_n04_008

#print axioms sheet_k08_n04_008

def z_k08_n04_009 : intRows 4 := ![![20428,20428,21898,37246],![15348,20428,21898,42326],![17888,17888,21898,42326],![18437,18437,20800,42326]]

def a_k08_n04_009 : digs 4 := ![347347080000000,279376680000000,279376680000000,279376680000000]

def plan_k08_n04_009 : MidPlan 4 4 := (.node 0 1 (.node 1 3 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k08_n04_009 : ∀ i, ∑ j, z_k08_n04_009 i j = 100000 := by
  decide +kernel

theorem normalized_k08_n04_009 : normalized (scaleRows 100000 z_k08_n04_009) :=
  normalized_of_rows (by decide) rows_k08_n04_009

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k08_n04_009 : a_k08_n04_009 = fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_009 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k08_n04_009 : wideNumer (10^18) plan_k08_n04_009 100000 z_k08_n04_009 a_k08_n04_009 = some 22323226692866047565849557970725223055360000000000000000 := by
  decide +kernel

theorem chopped_k08_n04_009 : Chopped (scaleRows 100000 z_k08_n04_009) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_009 i))) ((22323226692866047565849557970725223055360000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k08_n04_009]
  exact run_wide (by decide) (by decide) evaluate_k08_n04_009

theorem price_k08_n04_009 (hdet : (fullMatrix (scaleRows 100000 z_k08_n04_009)).det = (1416771360000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k08_n04_009) * (normVol 3 * ((22323226692866047565849557970725223055360000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (29789402565:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k08_n04_009 hdet (by decide +kernel)

theorem sheet_k08_n04_009 (hf : FiniteKK 8 3) {D_k08_n04_009 : Set (cube 3)} (hmeas : MeasurableSet D_k08_n04_009)
    (hasc : D_k08_n04_009 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k08_n04_009, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 8) (finish x) 3 ∧ readsCut 8 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k08_n04_009)).det = (1416771360000000:ℤ) / (100000^4:ℤ)) :
    sheet 8 (shell (scaleRows 100000 z_k08_n04_009) ∩ D_k08_n04_009) ≤ (29789402565:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k08_n04_009 100000 z_k08_n04_009 (fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_009 i)) = some 22323226692866047565849557970725223055360000000000000000 := by
    rw [←height_k08_n04_009]
    exact evaluate_k08_n04_009
  have htracks : tracks 8 D_k08_n04_009 (scaleRows 100000 z_k08_n04_009) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_009 i))) := by
    exact ExtD.family4_tracks (k := 8) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k08_n04_009) (D := D_k08_n04_009)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k08_n04_009 hasc hgeom
  have hp := price_wide (k := 8) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 22323226692866047565849557970725223055360000000000000000) (A := fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_009 i)) (Z := z_k08_n04_009) (D := D_k08_n04_009) (t := plan_k08_n04_009)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k08_n04_009 htracks
  exact hp.trans (price_k08_n04_009 hdet)

#print axioms rows_k08_n04_009

#print axioms normalized_k08_n04_009

#print axioms height_k08_n04_009

#print axioms evaluate_k08_n04_009

#print axioms chopped_k08_n04_009

#print axioms price_k08_n04_009

#print axioms sheet_k08_n04_009

def z_k08_n04_010 : intRows 4 := ![![20428,20428,21898,37246],![15348,20428,21898,42326],![16074,20800,20800,42326],![18437,18437,20800,42326]]

def a_k08_n04_010 : digs 4 := ![347347080000000,279376680000000,279376680000000,279376680000000]

def plan_k08_n04_010 : MidPlan 4 4 := (.node 0 1 (.node 1 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))

theorem rows_k08_n04_010 : ∀ i, ∑ j, z_k08_n04_010 i j = 100000 := by
  decide +kernel

theorem normalized_k08_n04_010 : normalized (scaleRows 100000 z_k08_n04_010) :=
  normalized_of_rows (by decide) rows_k08_n04_010

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k08_n04_010 : a_k08_n04_010 = fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_010 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k08_n04_010 : wideNumer (10^18) plan_k08_n04_010 100000 z_k08_n04_010 a_k08_n04_010 = some 21615428464833708513469197134204902539264000000000000000 := by
  decide +kernel

theorem chopped_k08_n04_010 : Chopped (scaleRows 100000 z_k08_n04_010) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_010 i))) ((21615428464833708513469197134204902539264000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000) := by
  rw [←height_k08_n04_010]
  exact run_wide (by decide) (by decide) evaluate_k08_n04_010

theorem price_k08_n04_010 (hdet : (fullMatrix (scaleRows 100000 z_k08_n04_010)).det = (-1318043592000000:ℤ) / (100000^4:ℤ)) :
    jac (scaleRows 100000 z_k08_n04_010) * (normVol 3 * ((21615428464833708513469197134204902539264000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000)) ≤
      (26834819442:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k08_n04_010 hdet (by decide +kernel)

theorem sheet_k08_n04_010 (hf : FiniteKK 8 3) {D_k08_n04_010 : Set (cube 3)} (hmeas : MeasurableSet D_k08_n04_010)
    (hasc : D_k08_n04_010 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k08_n04_010, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 8) (finish x) 3 ∧ readsCut 8 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 100000 z_k08_n04_010)).det = (-1318043592000000:ℤ) / (100000^4:ℤ)) :
    sheet 8 (shell (scaleRows 100000 z_k08_n04_010) ∩ D_k08_n04_010) ≤ (26834819442:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k08_n04_010 100000 z_k08_n04_010 (fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_010 i)) = some 21615428464833708513469197134204902539264000000000000000 := by
    rw [←height_k08_n04_010]
    exact evaluate_k08_n04_010
  have htracks : tracks 8 D_k08_n04_010 (scaleRows 100000 z_k08_n04_010) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_010 i))) := by
    exact ExtD.family4_tracks (k := 8) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 100000) (Z := z_k08_n04_010) (D := D_k08_n04_010)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k08_n04_010 hasc hgeom
  have hp := price_wide (k := 8) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 21615428464833708513469197134204902539264000000000000000) (A := fun i => ExtD.bitHeight 8 383 3 3 100000 (z_k08_n04_010 i)) (Z := z_k08_n04_010) (D := D_k08_n04_010) (t := plan_k08_n04_010)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k08_n04_010 htracks
  exact hp.trans (price_k08_n04_010 hdet)

#print axioms rows_k08_n04_010

#print axioms normalized_k08_n04_010

#print axioms height_k08_n04_010

#print axioms evaluate_k08_n04_010

#print axioms chopped_k08_n04_010

#print axioms price_k08_n04_010

#print axioms sheet_k08_n04_010

def z_k08_n04_011 : intRows 4 := ![![57674,57674,57674,126978],![62400,62400,62400,112800],![48222,62400,62400,126978],![55311,55311,62400,126978]]

def a_k08_n04_011 : digs 4 := ![838130040000000,1027831680000000,838130040000000,838130040000000]

def plan_k08_n04_011 : MidPlan 4 4 := (.node 1 2 (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 1 3 .leaf .leaf))) (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))

theorem rows_k08_n04_011 : ∀ i, ∑ j, z_k08_n04_011 i j = 300000 := by
  decide +kernel

theorem normalized_k08_n04_011 : normalized (scaleRows 300000 z_k08_n04_011) :=
  normalized_of_rows (by decide) rows_k08_n04_011

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k08_n04_011 : a_k08_n04_011 = fun i => ExtD.bitHeight 8 383 3 3 300000 (z_k08_n04_011 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k08_n04_011 : wideNumer (10^18) plan_k08_n04_011 300000 z_k08_n04_011 a_k08_n04_011 = some 182028337471398662985331341618169321509350400000000000000 := by
  decide +kernel

theorem chopped_k08_n04_011 : Chopped (scaleRows 300000 z_k08_n04_011) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 8 383 3 3 300000 (z_k08_n04_011 i))) ((182028337471398662985331341618169321509350400000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000) := by
  rw [←height_k08_n04_011]
  exact run_wide (by decide) (by decide) evaluate_k08_n04_011

theorem price_k08_n04_011 (hdet : (fullMatrix (scaleRows 300000 z_k08_n04_011)).det = (-142500018387600000:ℤ) / (300000^4:ℤ)) :
    jac (scaleRows 300000 z_k08_n04_011) * (normVol 3 * ((182028337471398662985331341618169321509350400000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000)) ≤
      (33514400055:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k08_n04_011 hdet (by decide +kernel)

theorem sheet_k08_n04_011 (hf : FiniteKK 8 3) {D_k08_n04_011 : Set (cube 3)} (hmeas : MeasurableSet D_k08_n04_011)
    (hasc : D_k08_n04_011 ⊆ ascending 3) (hgeom : ∀ x ∈ D_k08_n04_011, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 8) (finish x) 3 ∧ readsCut 8 (finish x) (ExtD.rankFlag 4 3))
    (hdet : (fullMatrix (scaleRows 300000 z_k08_n04_011)).det = (-142500018387600000:ℤ) / (300000^4:ℤ)) :
    sheet 8 (shell (scaleRows 300000 z_k08_n04_011) ∩ D_k08_n04_011) ≤ (33514400055:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k08_n04_011 300000 z_k08_n04_011 (fun i => ExtD.bitHeight 8 383 3 3 300000 (z_k08_n04_011 i)) = some 182028337471398662985331341618169321509350400000000000000 := by
    rw [←height_k08_n04_011]
    exact evaluate_k08_n04_011
  have htracks : tracks 8 D_k08_n04_011 (scaleRows 300000 z_k08_n04_011) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 8 383 3 3 300000 (z_k08_n04_011 i))) := by
    exact ExtD.family4_tracks (k := 8) (T := 383) (q := 3) (r := 3)
      (P := ExtD.parents4_0) (d := 300000) (Z := z_k08_n04_011) (D := D_k08_n04_011)
      (by decide) (by decide) (by decide) ExtD.parents4_0_link
      (by decide) normalized_k08_n04_011 hasc hgeom
  have hp := price_wide (k := 8) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 182028337471398662985331341618169321509350400000000000000) (A := fun i => ExtD.bitHeight 8 383 3 3 300000 (z_k08_n04_011 i)) (Z := z_k08_n04_011) (D := D_k08_n04_011) (t := plan_k08_n04_011)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k08_n04_011 htracks
  exact hp.trans (price_k08_n04_011 hdet)

#print axioms rows_k08_n04_011

#print axioms normalized_k08_n04_011

#print axioms height_k08_n04_011

#print axioms evaluate_k08_n04_011

#print axioms chopped_k08_n04_011

#print axioms price_k08_n04_011

#print axioms sheet_k08_n04_011

set_option maxRecDepth 16384 in
theorem units_k08_n04 : (202191967082+159241888+2550984571+2752042349+2509978069+2649117234+2417764811+22641274028+2872784093+29789402565+26834819442+33514400055) = rate 8 2 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k08_n04
    (hdet_k08_n04_000 : (fullMatrix (scaleRows 50000 z_k08_n04_000)).det = (409676600000000:ℤ) / (50000^4:ℤ))
    (hdet_k08_n04_001 : (fullMatrix (scaleRows 100000 z_k08_n04_001)).det = (-9566429400000:ℤ) / (100000^4:ℤ))
    (hdet_k08_n04_002 : (fullMatrix (scaleRows 100000 z_k08_n04_002)).det = (143680917600000:ℤ) / (100000^4:ℤ))
    (hdet_k08_n04_003 : (fullMatrix (scaleRows 100000 z_k08_n04_003)).det = (-143680917600000:ℤ) / (100000^4:ℤ))
    (hdet_k08_n04_004 : (fullMatrix (scaleRows 100000 z_k08_n04_004)).det = (124548058800000:ℤ) / (100000^4:ℤ))
    (hdet_k08_n04_005 : (fullMatrix (scaleRows 50000 z_k08_n04_005)).det = (9202703400000:ℤ) / (50000^4:ℤ))
    (hdet_k08_n04_006 : (fullMatrix (scaleRows 50000 z_k08_n04_006)).det = (-7977251700000:ℤ) / (50000^4:ℤ))
    (hdet_k08_n04_007 : (fullMatrix (scaleRows 100000 z_k08_n04_007)).det = (1226195672400000:ℤ) / (100000^4:ℤ))
    (hdet_k08_n04_008 : (fullMatrix (scaleRows 50000 z_k08_n04_008)).det = (8574786000000:ℤ) / (50000^4:ℤ))
    (hdet_k08_n04_009 : (fullMatrix (scaleRows 100000 z_k08_n04_009)).det = (1416771360000000:ℤ) / (100000^4:ℤ))
    (hdet_k08_n04_010 : (fullMatrix (scaleRows 100000 z_k08_n04_010)).det = (-1318043592000000:ℤ) / (100000^4:ℤ))
    (hdet_k08_n04_011 : (fullMatrix (scaleRows 300000 z_k08_n04_011)).det = (-142500018387600000:ℤ) / (300000^4:ℤ)) :
    (jac (scaleRows 50000 z_k08_n04_000) * (normVol 3 * ((8187243556318316458961518537113513047040000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 100000 z_k08_n04_001) * (normVol 3 * ((17672679111049227764198449823698989623424000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k08_n04_002) * (normVol 3 * ((18849667077835807784517489484588200180480000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k08_n04_003) * (normVol 3 * ((20335317844521790214016733435964425667481600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k08_n04_004) * (normVol 3 * ((21395769422155751210910775139183935230835200000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 50000 z_k08_n04_005) * (normVol 3 * ((4775300697117515173807142229163747779340800000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 50000 z_k08_n04_006) * (normVol 3 * ((5027773774019768786320644582829231945920000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 100000 z_k08_n04_007) * (normVol 3 * ((19603608789777900836206027066026268763289600000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 50000 z_k08_n04_008) * (normVol 3 * ((5557694471782107427720561483350479837952000000000000000:ℝ) / treeDenom 4 4 (10^18) 300000000000000))+jac (scaleRows 100000 z_k08_n04_009) * (normVol 3 * ((22323226692866047565849557970725223055360000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 100000 z_k08_n04_010) * (normVol 3 * ((21615428464833708513469197134204902539264000000000000000:ℝ) / treeDenom 4 4 (10^18) 600000000000000))+jac (scaleRows 300000 z_k08_n04_011) * (normVol 3 * ((182028337471398662985331341618169321509350400000000000000:ℝ) / treeDenom 4 4 (10^18) 1800000000000000))) ≤ (rate 8 2:ℝ) / 10^14 := by
  calc
    _ ≤ ((202191967082:ℝ) / 10^14+(159241888:ℝ) / 10^14+(2550984571:ℝ) / 10^14+(2752042349:ℝ) / 10^14+(2509978069:ℝ) / 10^14+(2649117234:ℝ) / 10^14+(2417764811:ℝ) / 10^14+(22641274028:ℝ) / 10^14+(2872784093:ℝ) / 10^14+(29789402565:ℝ) / 10^14+(26834819442:ℝ) / 10^14+(33514400055:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k08_n04_000 hdet_k08_n04_000) (price_k08_n04_001 hdet_k08_n04_001)) (price_k08_n04_002 hdet_k08_n04_002)) (price_k08_n04_003 hdet_k08_n04_003)) (price_k08_n04_004 hdet_k08_n04_004)) (price_k08_n04_005 hdet_k08_n04_005)) (price_k08_n04_006 hdet_k08_n04_006)) (price_k08_n04_007 hdet_k08_n04_007)) (price_k08_n04_008 hdet_k08_n04_008)) (price_k08_n04_009 hdet_k08_n04_009)) (price_k08_n04_010 hdet_k08_n04_010)) (price_k08_n04_011 hdet_k08_n04_011)
    _ = _ := by rw [←units_k08_n04]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k08_n04

#print axioms price_group_k08_n04

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k08_n04
    (hf : FiniteKK 8 3)
    {D_k08_n04_000 : Set (cube 3)}
    (hmeas_k08_n04_000 : MeasurableSet D_k08_n04_000)
    (hasc_k08_n04_000 : D_k08_n04_000 ⊆ ascending 3)
    (hgeom_k08_n04_000 : ∀ x ∈ D_k08_n04_000, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 8) (finish x) 2 ∧ readsCut 8 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k08_n04_000 : (fullMatrix (scaleRows 50000 z_k08_n04_000)).det = (409676600000000:ℤ) / (50000^4:ℤ))
    {D_k08_n04_001 : Set (cube 3)}
    (hmeas_k08_n04_001 : MeasurableSet D_k08_n04_001)
    (hasc_k08_n04_001 : D_k08_n04_001 ⊆ ascending 3)
    (hgeom_k08_n04_001 : ∀ x ∈ D_k08_n04_001, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 8) (finish x) 3 ∧ readsCut 8 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k08_n04_001 : (fullMatrix (scaleRows 100000 z_k08_n04_001)).det = (-9566429400000:ℤ) / (100000^4:ℤ))
    {D_k08_n04_002 : Set (cube 3)}
    (hmeas_k08_n04_002 : MeasurableSet D_k08_n04_002)
    (hasc_k08_n04_002 : D_k08_n04_002 ⊆ ascending 3)
    (hgeom_k08_n04_002 : ∀ x ∈ D_k08_n04_002, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 8) (finish x) 3 ∧ readsCut 8 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k08_n04_002 : (fullMatrix (scaleRows 100000 z_k08_n04_002)).det = (143680917600000:ℤ) / (100000^4:ℤ))
    {D_k08_n04_003 : Set (cube 3)}
    (hmeas_k08_n04_003 : MeasurableSet D_k08_n04_003)
    (hasc_k08_n04_003 : D_k08_n04_003 ⊆ ascending 3)
    (hgeom_k08_n04_003 : ∀ x ∈ D_k08_n04_003, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 8) (finish x) 3 ∧ readsCut 8 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k08_n04_003 : (fullMatrix (scaleRows 100000 z_k08_n04_003)).det = (-143680917600000:ℤ) / (100000^4:ℤ))
    {D_k08_n04_004 : Set (cube 3)}
    (hmeas_k08_n04_004 : MeasurableSet D_k08_n04_004)
    (hasc_k08_n04_004 : D_k08_n04_004 ⊆ ascending 3)
    (hgeom_k08_n04_004 : ∀ x ∈ D_k08_n04_004, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 8) (finish x) 3 ∧ readsCut 8 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k08_n04_004 : (fullMatrix (scaleRows 100000 z_k08_n04_004)).det = (124548058800000:ℤ) / (100000^4:ℤ))
    {D_k08_n04_005 : Set (cube 3)}
    (hmeas_k08_n04_005 : MeasurableSet D_k08_n04_005)
    (hasc_k08_n04_005 : D_k08_n04_005 ⊆ ascending 3)
    (hgeom_k08_n04_005 : ∀ x ∈ D_k08_n04_005, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 8) (finish x) 3 ∧ readsCut 8 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k08_n04_005 : (fullMatrix (scaleRows 50000 z_k08_n04_005)).det = (9202703400000:ℤ) / (50000^4:ℤ))
    {D_k08_n04_006 : Set (cube 3)}
    (hmeas_k08_n04_006 : MeasurableSet D_k08_n04_006)
    (hasc_k08_n04_006 : D_k08_n04_006 ⊆ ascending 3)
    (hgeom_k08_n04_006 : ∀ x ∈ D_k08_n04_006, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 8) (finish x) 3 ∧ readsCut 8 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k08_n04_006 : (fullMatrix (scaleRows 50000 z_k08_n04_006)).det = (-7977251700000:ℤ) / (50000^4:ℤ))
    {D_k08_n04_007 : Set (cube 3)}
    (hmeas_k08_n04_007 : MeasurableSet D_k08_n04_007)
    (hasc_k08_n04_007 : D_k08_n04_007 ⊆ ascending 3)
    (hgeom_k08_n04_007 : ∀ x ∈ D_k08_n04_007, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 8) (finish x) 3 ∧ readsCut 8 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k08_n04_007 : (fullMatrix (scaleRows 100000 z_k08_n04_007)).det = (1226195672400000:ℤ) / (100000^4:ℤ))
    {D_k08_n04_008 : Set (cube 3)}
    (hmeas_k08_n04_008 : MeasurableSet D_k08_n04_008)
    (hasc_k08_n04_008 : D_k08_n04_008 ⊆ ascending 3)
    (hgeom_k08_n04_008 : ∀ x ∈ D_k08_n04_008, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 8) (finish x) 3 ∧ readsCut 8 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k08_n04_008 : (fullMatrix (scaleRows 50000 z_k08_n04_008)).det = (8574786000000:ℤ) / (50000^4:ℤ))
    {D_k08_n04_009 : Set (cube 3)}
    (hmeas_k08_n04_009 : MeasurableSet D_k08_n04_009)
    (hasc_k08_n04_009 : D_k08_n04_009 ⊆ ascending 3)
    (hgeom_k08_n04_009 : ∀ x ∈ D_k08_n04_009, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 8) (finish x) 3 ∧ readsCut 8 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k08_n04_009 : (fullMatrix (scaleRows 100000 z_k08_n04_009)).det = (1416771360000000:ℤ) / (100000^4:ℤ))
    {D_k08_n04_010 : Set (cube 3)}
    (hmeas_k08_n04_010 : MeasurableSet D_k08_n04_010)
    (hasc_k08_n04_010 : D_k08_n04_010 ⊆ ascending 3)
    (hgeom_k08_n04_010 : ∀ x ∈ D_k08_n04_010, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 8) (finish x) 3 ∧ readsCut 8 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k08_n04_010 : (fullMatrix (scaleRows 100000 z_k08_n04_010)).det = (-1318043592000000:ℤ) / (100000^4:ℤ))
    {D_k08_n04_011 : Set (cube 3)}
    (hmeas_k08_n04_011 : MeasurableSet D_k08_n04_011)
    (hasc_k08_n04_011 : D_k08_n04_011 ⊆ ascending 3)
    (hgeom_k08_n04_011 : ∀ x ∈ D_k08_n04_011, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents4_0 ∧ ExtD.rankAt (zeta 8) (finish x) 3 ∧ readsCut 8 (finish x) (ExtD.rankFlag 4 3))
    (hdet_k08_n04_011 : (fullMatrix (scaleRows 300000 z_k08_n04_011)).det = (-142500018387600000:ℤ) / (300000^4:ℤ)) :
    (sheet 8 (shell (scaleRows 50000 z_k08_n04_000) ∩ D_k08_n04_000)+sheet 8 (shell (scaleRows 100000 z_k08_n04_001) ∩ D_k08_n04_001)+sheet 8 (shell (scaleRows 100000 z_k08_n04_002) ∩ D_k08_n04_002)+sheet 8 (shell (scaleRows 100000 z_k08_n04_003) ∩ D_k08_n04_003)+sheet 8 (shell (scaleRows 100000 z_k08_n04_004) ∩ D_k08_n04_004)+sheet 8 (shell (scaleRows 50000 z_k08_n04_005) ∩ D_k08_n04_005)+sheet 8 (shell (scaleRows 50000 z_k08_n04_006) ∩ D_k08_n04_006)+sheet 8 (shell (scaleRows 100000 z_k08_n04_007) ∩ D_k08_n04_007)+sheet 8 (shell (scaleRows 50000 z_k08_n04_008) ∩ D_k08_n04_008)+sheet 8 (shell (scaleRows 100000 z_k08_n04_009) ∩ D_k08_n04_009)+sheet 8 (shell (scaleRows 100000 z_k08_n04_010) ∩ D_k08_n04_010)+sheet 8 (shell (scaleRows 300000 z_k08_n04_011) ∩ D_k08_n04_011)) ≤ (rate 8 2:ℝ) / 10^14 := by
  calc
    _ ≤ ((202191967082:ℝ) / 10^14+(159241888:ℝ) / 10^14+(2550984571:ℝ) / 10^14+(2752042349:ℝ) / 10^14+(2509978069:ℝ) / 10^14+(2649117234:ℝ) / 10^14+(2417764811:ℝ) / 10^14+(22641274028:ℝ) / 10^14+(2872784093:ℝ) / 10^14+(29789402565:ℝ) / 10^14+(26834819442:ℝ) / 10^14+(33514400055:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k08_n04_000 hf hmeas_k08_n04_000 hasc_k08_n04_000 hgeom_k08_n04_000 hdet_k08_n04_000) (sheet_k08_n04_001 hf hmeas_k08_n04_001 hasc_k08_n04_001 hgeom_k08_n04_001 hdet_k08_n04_001)) (sheet_k08_n04_002 hf hmeas_k08_n04_002 hasc_k08_n04_002 hgeom_k08_n04_002 hdet_k08_n04_002)) (sheet_k08_n04_003 hf hmeas_k08_n04_003 hasc_k08_n04_003 hgeom_k08_n04_003 hdet_k08_n04_003)) (sheet_k08_n04_004 hf hmeas_k08_n04_004 hasc_k08_n04_004 hgeom_k08_n04_004 hdet_k08_n04_004)) (sheet_k08_n04_005 hf hmeas_k08_n04_005 hasc_k08_n04_005 hgeom_k08_n04_005 hdet_k08_n04_005)) (sheet_k08_n04_006 hf hmeas_k08_n04_006 hasc_k08_n04_006 hgeom_k08_n04_006 hdet_k08_n04_006)) (sheet_k08_n04_007 hf hmeas_k08_n04_007 hasc_k08_n04_007 hgeom_k08_n04_007 hdet_k08_n04_007)) (sheet_k08_n04_008 hf hmeas_k08_n04_008 hasc_k08_n04_008 hgeom_k08_n04_008 hdet_k08_n04_008)) (sheet_k08_n04_009 hf hmeas_k08_n04_009 hasc_k08_n04_009 hgeom_k08_n04_009 hdet_k08_n04_009)) (sheet_k08_n04_010 hf hmeas_k08_n04_010 hasc_k08_n04_010 hgeom_k08_n04_010 hdet_k08_n04_010)) (sheet_k08_n04_011 hf hmeas_k08_n04_011 hasc_k08_n04_011 hgeom_k08_n04_011 hdet_k08_n04_011)
    _ = _ := by rw [←units_k08_n04]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k08_n04

end
end PrimeGap37.ExtM

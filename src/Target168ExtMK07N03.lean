import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k07_n03_000 : intRows 3 := ![![25000,25000,25000],![21681,21681,31638],![21324,22038,31638]]

def a_k07_n03_000 : digs 3 := ![-475976160000000,-475976160000000,-475976160000000]

def plan_k07_n03_000 : MidPlan 3 5 := (.node 0 2 (.node 0 1 (.node 0 2 (.node 0 1 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 0 1 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k07_n03_000 : ∀ i, ∑ j, z_k07_n03_000 i j = 75000 := by
  decide +kernel

theorem normalized_k07_n03_000 : normalized (scaleRows 75000 z_k07_n03_000) :=
  normalized_of_rows (by decide) rows_k07_n03_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n03_000 : a_k07_n03_000 = fun i => ExtD.bitHeight 7 23 0 0 75000 (z_k07_n03_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n03_000 : wideNumer (10^18) plan_k07_n03_000 75000 z_k07_n03_000 a_k07_n03_000 = some 12333884188995515631669064631916877578240000000000000000 := by
  decide +kernel

theorem chopped_k07_n03_000 : Chopped (scaleRows 75000 z_k07_n03_000) (scaleVec 450000000000000 (fun i => ExtD.bitHeight 7 23 0 0 75000 (z_k07_n03_000 i))) ((12333884188995515631669064631916877578240000000000000000:ℝ) / treeDenom 3 5 (10^18) 450000000000000) := by
  rw [←height_k07_n03_000]
  exact run_wide (by decide) (by decide) evaluate_k07_n03_000

theorem price_k07_n03_000 (hdet : (fullMatrix (scaleRows 75000 z_k07_n03_000)).det = (-177732450000:ℤ) / (75000^3:ℤ)) :
    jac (scaleRows 75000 z_k07_n03_000) * (normVol 2 * ((12333884188995515631669064631916877578240000000000000000:ℝ) / treeDenom 3 5 (10^18) 450000000000000)) ≤
      (652569234554:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n03_000 hdet (by decide +kernel)

theorem sheet_k07_n03_000 (hf : FiniteKK 7 2) {D_k07_n03_000 : Set (cube 2)} (hmeas : MeasurableSet D_k07_n03_000)
    (hasc : D_k07_n03_000 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k07_n03_000, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 7) (finish x) 0 ∧ readsCut 7 (finish x) (ExtD.rankFlag 3 0))
    (hdet : (fullMatrix (scaleRows 75000 z_k07_n03_000)).det = (-177732450000:ℤ) / (75000^3:ℤ)) :
    sheet 7 (shell (scaleRows 75000 z_k07_n03_000) ∩ D_k07_n03_000) ≤ (652569234554:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n03_000 75000 z_k07_n03_000 (fun i => ExtD.bitHeight 7 23 0 0 75000 (z_k07_n03_000 i)) = some 12333884188995515631669064631916877578240000000000000000 := by
    rw [←height_k07_n03_000]
    exact evaluate_k07_n03_000
  have htracks : tracks 7 D_k07_n03_000 (scaleRows 75000 z_k07_n03_000) (scaleVec 450000000000000 (fun i => ExtD.bitHeight 7 23 0 0 75000 (z_k07_n03_000 i))) := by
    exact ExtD.family3_tracks (k := 7) (T := 23) (q := 0) (r := 0)
      (P := ExtD.parents3_0) (d := 75000) (Z := z_k07_n03_000) (D := D_k07_n03_000)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k07_n03_000 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 75000) (e := 450000000000000)
    (c := 12333884188995515631669064631916877578240000000000000000) (A := fun i => ExtD.bitHeight 7 23 0 0 75000 (z_k07_n03_000 i)) (Z := z_k07_n03_000) (D := D_k07_n03_000) (t := plan_k07_n03_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n03_000 htracks
  exact hp.trans (price_k07_n03_000 hdet)

#print axioms rows_k07_n03_000

#print axioms normalized_k07_n03_000

#print axioms height_k07_n03_000

#print axioms evaluate_k07_n03_000

#print axioms chopped_k07_n03_000

#print axioms price_k07_n03_000

#print axioms sheet_k07_n03_000

def z_k07_n03_001 : intRows 3 := ![![12500,12500,12500],![10662,13419,13419],![10662,11019,15819]]

def a_k07_n03_001 : digs 3 := ![-237988080000000,-237988080000000,-237988080000000]

def plan_k07_n03_001 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k07_n03_001 : ∀ i, ∑ j, z_k07_n03_001 i j = 37500 := by
  decide +kernel

theorem normalized_k07_n03_001 : normalized (scaleRows 37500 z_k07_n03_001) :=
  normalized_of_rows (by decide) rows_k07_n03_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n03_001 : a_k07_n03_001 = fun i => ExtD.bitHeight 7 23 0 0 37500 (z_k07_n03_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n03_001 : wideNumer (10^18) plan_k07_n03_001 37500 z_k07_n03_001 a_k07_n03_001 = some 3049952745616210501269236370506237607936000000000000000 := by
  decide +kernel

theorem chopped_k07_n03_001 : Chopped (scaleRows 37500 z_k07_n03_001) (scaleVec 225000000000000 (fun i => ExtD.bitHeight 7 23 0 0 37500 (z_k07_n03_001 i))) ((3049952745616210501269236370506237607936000000000000000:ℝ) / treeDenom 3 5 (10^18) 225000000000000) := by
  rw [←height_k07_n03_001]
  exact run_wide (by decide) (by decide) evaluate_k07_n03_001

theorem price_k07_n03_001 (hdet : (fullMatrix (scaleRows 37500 z_k07_n03_001)).det = (165420000000:ℤ) / (37500^3:ℤ)) :
    jac (scaleRows 37500 z_k07_n03_001) * (normVol 2 * ((3049952745616210501269236370506237607936000000000000000:ℝ) / treeDenom 3 5 (10^18) 225000000000000)) ≤
      (4806081229804:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n03_001 hdet (by decide +kernel)

theorem sheet_k07_n03_001 (hf : FiniteKK 7 2) {D_k07_n03_001 : Set (cube 2)} (hmeas : MeasurableSet D_k07_n03_001)
    (hasc : D_k07_n03_001 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k07_n03_001, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 7) (finish x) 0 ∧ readsCut 7 (finish x) (ExtD.rankFlag 3 0))
    (hdet : (fullMatrix (scaleRows 37500 z_k07_n03_001)).det = (165420000000:ℤ) / (37500^3:ℤ)) :
    sheet 7 (shell (scaleRows 37500 z_k07_n03_001) ∩ D_k07_n03_001) ≤ (4806081229804:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n03_001 37500 z_k07_n03_001 (fun i => ExtD.bitHeight 7 23 0 0 37500 (z_k07_n03_001 i)) = some 3049952745616210501269236370506237607936000000000000000 := by
    rw [←height_k07_n03_001]
    exact evaluate_k07_n03_001
  have htracks : tracks 7 D_k07_n03_001 (scaleRows 37500 z_k07_n03_001) (scaleVec 225000000000000 (fun i => ExtD.bitHeight 7 23 0 0 37500 (z_k07_n03_001 i))) := by
    exact ExtD.family3_tracks (k := 7) (T := 23) (q := 0) (r := 0)
      (P := ExtD.parents3_0) (d := 37500) (Z := z_k07_n03_001) (D := D_k07_n03_001)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k07_n03_001 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 37500) (e := 225000000000000)
    (c := 3049952745616210501269236370506237607936000000000000000) (A := fun i => ExtD.bitHeight 7 23 0 0 37500 (z_k07_n03_001 i)) (Z := z_k07_n03_001) (D := D_k07_n03_001) (t := plan_k07_n03_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n03_001 htracks
  exact hp.trans (price_k07_n03_001 hdet)

#print axioms rows_k07_n03_001

#print axioms normalized_k07_n03_001

#print axioms height_k07_n03_001

#print axioms evaluate_k07_n03_001

#print axioms chopped_k07_n03_001

#print axioms price_k07_n03_001

#print axioms sheet_k07_n03_001

def z_k07_n03_002 : intRows 3 := ![![11082,19459,19459],![11082,17826,21092],![14216,14692,21092]]

def a_k07_n03_002 : digs 3 := ![-25981920000000,-25981920000000,13882560000000]

def plan_k07_n03_002 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))))

theorem rows_k07_n03_002 : ∀ i, ∑ j, z_k07_n03_002 i j = 50000 := by
  decide +kernel

theorem normalized_k07_n03_002 : normalized (scaleRows 50000 z_k07_n03_002) :=
  normalized_of_rows (by decide) rows_k07_n03_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n03_002 : a_k07_n03_002 = fun i => ExtD.bitHeight 7 23 0 1 50000 (z_k07_n03_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n03_002 : wideNumer (10^18) plan_k07_n03_002 50000 z_k07_n03_002 a_k07_n03_002 = some 14434245504871011673470940689144417484800000000000000 := by
  decide +kernel

theorem chopped_k07_n03_002 : Chopped (scaleRows 50000 z_k07_n03_002) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 7 23 0 1 50000 (z_k07_n03_002 i))) ((14434245504871011673470940689144417484800000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000) := by
  rw [←height_k07_n03_002]
  exact run_wide (by decide) (by decide) evaluate_k07_n03_002

theorem price_k07_n03_002 (hdet : (fullMatrix (scaleRows 50000 z_k07_n03_002)).det = (255891100000:ℤ) / (50000^3:ℤ)) :
    jac (scaleRows 50000 z_k07_n03_002) * (normVol 2 * ((14434245504871011673470940689144417484800000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000)) ≤
      (8349597982:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n03_002 hdet (by decide +kernel)

theorem sheet_k07_n03_002 (hf : FiniteKK 7 2) {D_k07_n03_002 : Set (cube 2)} (hmeas : MeasurableSet D_k07_n03_002)
    (hasc : D_k07_n03_002 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k07_n03_002, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 7) (finish x) 0 ∧ readsCut 7 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 50000 z_k07_n03_002)).det = (255891100000:ℤ) / (50000^3:ℤ)) :
    sheet 7 (shell (scaleRows 50000 z_k07_n03_002) ∩ D_k07_n03_002) ≤ (8349597982:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n03_002 50000 z_k07_n03_002 (fun i => ExtD.bitHeight 7 23 0 1 50000 (z_k07_n03_002 i)) = some 14434245504871011673470940689144417484800000000000000 := by
    rw [←height_k07_n03_002]
    exact evaluate_k07_n03_002
  have htracks : tracks 7 D_k07_n03_002 (scaleRows 50000 z_k07_n03_002) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 7 23 0 1 50000 (z_k07_n03_002 i))) := by
    exact ExtD.family3_tracks (k := 7) (T := 23) (q := 0) (r := 1)
      (P := ExtD.parents3_0) (d := 50000) (Z := z_k07_n03_002) (D := D_k07_n03_002)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k07_n03_002 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 14434245504871011673470940689144417484800000000000000) (A := fun i => ExtD.bitHeight 7 23 0 1 50000 (z_k07_n03_002 i)) (Z := z_k07_n03_002) (D := D_k07_n03_002) (t := plan_k07_n03_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n03_002 htracks
  exact hp.trans (price_k07_n03_002 hdet)

#print axioms rows_k07_n03_002

#print axioms normalized_k07_n03_002

#print axioms height_k07_n03_002

#print axioms evaluate_k07_n03_002

#print axioms chopped_k07_n03_002

#print axioms price_k07_n03_002

#print axioms sheet_k07_n03_002

def z_k07_n03_003 : intRows 3 := ![![11082,19459,19459],![14216,17892,17892],![14216,14692,21092]]

def a_k07_n03_003 : digs 3 := ![-25981920000000,13882560000000,13882560000000]

def plan_k07_n03_003 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k07_n03_003 : ∀ i, ∑ j, z_k07_n03_003 i j = 50000 := by
  decide +kernel

theorem normalized_k07_n03_003 : normalized (scaleRows 50000 z_k07_n03_003) :=
  normalized_of_rows (by decide) rows_k07_n03_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n03_003 : a_k07_n03_003 = fun i => ExtD.bitHeight 7 23 0 1 50000 (z_k07_n03_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n03_003 : wideNumer (10^18) plan_k07_n03_003 50000 z_k07_n03_003 a_k07_n03_003 = some 4961069740318099347001490471329547059200000000000000 := by
  decide +kernel

theorem chopped_k07_n03_003 : Chopped (scaleRows 50000 z_k07_n03_003) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 7 23 0 1 50000 (z_k07_n03_003 i))) ((4961069740318099347001490471329547059200000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000) := by
  rw [←height_k07_n03_003]
  exact run_wide (by decide) (by decide) evaluate_k07_n03_003

theorem price_k07_n03_003 (hdet : (fullMatrix (scaleRows 50000 z_k07_n03_003)).det = (-501440000000:ℤ) / (50000^3:ℤ)) :
    jac (scaleRows 50000 z_k07_n03_003) * (normVol 2 * ((4961069740318099347001490471329547059200000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000)) ≤
      (5623550552:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n03_003 hdet (by decide +kernel)

theorem sheet_k07_n03_003 (hf : FiniteKK 7 2) {D_k07_n03_003 : Set (cube 2)} (hmeas : MeasurableSet D_k07_n03_003)
    (hasc : D_k07_n03_003 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k07_n03_003, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 7) (finish x) 0 ∧ readsCut 7 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 50000 z_k07_n03_003)).det = (-501440000000:ℤ) / (50000^3:ℤ)) :
    sheet 7 (shell (scaleRows 50000 z_k07_n03_003) ∩ D_k07_n03_003) ≤ (5623550552:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n03_003 50000 z_k07_n03_003 (fun i => ExtD.bitHeight 7 23 0 1 50000 (z_k07_n03_003 i)) = some 4961069740318099347001490471329547059200000000000000 := by
    rw [←height_k07_n03_003]
    exact evaluate_k07_n03_003
  have htracks : tracks 7 D_k07_n03_003 (scaleRows 50000 z_k07_n03_003) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 7 23 0 1 50000 (z_k07_n03_003 i))) := by
    exact ExtD.family3_tracks (k := 7) (T := 23) (q := 0) (r := 1)
      (P := ExtD.parents3_0) (d := 50000) (Z := z_k07_n03_003) (D := D_k07_n03_003)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k07_n03_003 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 4961069740318099347001490471329547059200000000000000) (A := fun i => ExtD.bitHeight 7 23 0 1 50000 (z_k07_n03_003 i)) (Z := z_k07_n03_003) (D := D_k07_n03_003) (t := plan_k07_n03_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n03_003 htracks
  exact hp.trans (price_k07_n03_003 hdet)

#print axioms rows_k07_n03_003

#print axioms normalized_k07_n03_003

#print axioms height_k07_n03_003

#print axioms evaluate_k07_n03_003

#print axioms chopped_k07_n03_003

#print axioms price_k07_n03_003

#print axioms sheet_k07_n03_003

def z_k07_n03_004 : intRows 3 := ![![11082,19459,19459],![11082,17826,21092],![10400,18508,21092]]

def a_k07_n03_004 : digs 3 := ![-37381920000000,-37381920000000,-46056960000000]

def plan_k07_n03_004 : MidPlan 3 5 := (.node 0 1 (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 1 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))))

theorem rows_k07_n03_004 : ∀ i, ∑ j, z_k07_n03_004 i j = 50000 := by
  decide +kernel

theorem normalized_k07_n03_004 : normalized (scaleRows 50000 z_k07_n03_004) :=
  normalized_of_rows (by decide) rows_k07_n03_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n03_004 : a_k07_n03_004 = fun i => ExtD.bitHeight 7 23 1 1 50000 (z_k07_n03_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n03_004 : wideNumer (10^18) plan_k07_n03_004 50000 z_k07_n03_004 a_k07_n03_004 = some 96467797679491932361964125702906311475200000000000000 := by
  decide +kernel

theorem chopped_k07_n03_004 : Chopped (scaleRows 50000 z_k07_n03_004) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 7 23 1 1 50000 (z_k07_n03_004 i))) ((96467797679491932361964125702906311475200000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000) := by
  rw [←height_k07_n03_004]
  exact run_wide (by decide) (by decide) evaluate_k07_n03_004

theorem price_k07_n03_004 (hdet : (fullMatrix (scaleRows 50000 z_k07_n03_004)).det = (-55685300000:ℤ) / (50000^3:ℤ)) :
    jac (scaleRows 50000 z_k07_n03_004) * (normVol 2 * ((96467797679491932361964125702906311475200000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000)) ≤
      (12143369896:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n03_004 hdet (by decide +kernel)

theorem sheet_k07_n03_004 (hf : FiniteKK 7 2) {D_k07_n03_004 : Set (cube 2)} (hmeas : MeasurableSet D_k07_n03_004)
    (hasc : D_k07_n03_004 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k07_n03_004, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 7) (finish x) 1 ∧ readsCut 7 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 50000 z_k07_n03_004)).det = (-55685300000:ℤ) / (50000^3:ℤ)) :
    sheet 7 (shell (scaleRows 50000 z_k07_n03_004) ∩ D_k07_n03_004) ≤ (12143369896:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n03_004 50000 z_k07_n03_004 (fun i => ExtD.bitHeight 7 23 1 1 50000 (z_k07_n03_004 i)) = some 96467797679491932361964125702906311475200000000000000 := by
    rw [←height_k07_n03_004]
    exact evaluate_k07_n03_004
  have htracks : tracks 7 D_k07_n03_004 (scaleRows 50000 z_k07_n03_004) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 7 23 1 1 50000 (z_k07_n03_004 i))) := by
    exact ExtD.family3_tracks (k := 7) (T := 23) (q := 1) (r := 1)
      (P := ExtD.parents3_0) (d := 50000) (Z := z_k07_n03_004) (D := D_k07_n03_004)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k07_n03_004 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 96467797679491932361964125702906311475200000000000000) (A := fun i => ExtD.bitHeight 7 23 1 1 50000 (z_k07_n03_004 i)) (Z := z_k07_n03_004) (D := D_k07_n03_004) (t := plan_k07_n03_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n03_004 htracks
  exact hp.trans (price_k07_n03_004 hdet)

#print axioms rows_k07_n03_004

#print axioms normalized_k07_n03_004

#print axioms height_k07_n03_004

#print axioms evaluate_k07_n03_004

#print axioms chopped_k07_n03_004

#print axioms price_k07_n03_004

#print axioms sheet_k07_n03_004

def z_k07_n03_005 : intRows 3 := ![![11082,19459,19459],![10400,19800,19800],![10400,18508,21092]]

def a_k07_n03_005 : digs 3 := ![-37381920000000,-46056960000000,-46056960000000]

def plan_k07_n03_005 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))))

theorem rows_k07_n03_005 : ∀ i, ∑ j, z_k07_n03_005 i j = 50000 := by
  decide +kernel

theorem normalized_k07_n03_005 : normalized (scaleRows 50000 z_k07_n03_005) :=
  normalized_of_rows (by decide) rows_k07_n03_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n03_005 : a_k07_n03_005 = fun i => ExtD.bitHeight 7 23 1 1 50000 (z_k07_n03_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n03_005 : wideNumer (10^18) plan_k07_n03_005 50000 z_k07_n03_005 a_k07_n03_005 = some 111607427227731021722971493564052654489600000000000000 := by
  decide +kernel

theorem chopped_k07_n03_005 : Chopped (scaleRows 50000 z_k07_n03_005) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 7 23 1 1 50000 (z_k07_n03_005 i))) ((111607427227731021722971493564052654489600000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000) := by
  rw [←height_k07_n03_005]
  exact run_wide (by decide) (by decide) evaluate_k07_n03_005

theorem price_k07_n03_005 (hdet : (fullMatrix (scaleRows 50000 z_k07_n03_005)).det = (44057200000:ℤ) / (50000^3:ℤ)) :
    jac (scaleRows 50000 z_k07_n03_005) * (normVol 2 * ((111607427227731021722971493564052654489600000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000)) ≤
      (11115430463:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n03_005 hdet (by decide +kernel)

theorem sheet_k07_n03_005 (hf : FiniteKK 7 2) {D_k07_n03_005 : Set (cube 2)} (hmeas : MeasurableSet D_k07_n03_005)
    (hasc : D_k07_n03_005 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k07_n03_005, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 7) (finish x) 1 ∧ readsCut 7 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 50000 z_k07_n03_005)).det = (44057200000:ℤ) / (50000^3:ℤ)) :
    sheet 7 (shell (scaleRows 50000 z_k07_n03_005) ∩ D_k07_n03_005) ≤ (11115430463:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n03_005 50000 z_k07_n03_005 (fun i => ExtD.bitHeight 7 23 1 1 50000 (z_k07_n03_005 i)) = some 111607427227731021722971493564052654489600000000000000 := by
    rw [←height_k07_n03_005]
    exact evaluate_k07_n03_005
  have htracks : tracks 7 D_k07_n03_005 (scaleRows 50000 z_k07_n03_005) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 7 23 1 1 50000 (z_k07_n03_005 i))) := by
    exact ExtD.family3_tracks (k := 7) (T := 23) (q := 1) (r := 1)
      (P := ExtD.parents3_0) (d := 50000) (Z := z_k07_n03_005) (D := D_k07_n03_005)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k07_n03_005 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 111607427227731021722971493564052654489600000000000000) (A := fun i => ExtD.bitHeight 7 23 1 1 50000 (z_k07_n03_005 i)) (Z := z_k07_n03_005) (D := D_k07_n03_005) (t := plan_k07_n03_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n03_005 htracks
  exact hp.trans (price_k07_n03_005 hdet)

#print axioms rows_k07_n03_005

#print axioms normalized_k07_n03_005

#print axioms height_k07_n03_005

#print axioms evaluate_k07_n03_005

#print axioms chopped_k07_n03_005

#print axioms price_k07_n03_005

#print axioms sheet_k07_n03_005

def z_k07_n03_006 : intRows 3 := ![![1954,5273,5273],![2600,4950,4950],![2600,4627,5273]]

def a_k07_n03_006 : digs 3 := ![-19731360000000,-11514240000000,-11514240000000]

def plan_k07_n03_006 : MidPlan 3 5 := (.node 0 2 (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k07_n03_006 : ∀ i, ∑ j, z_k07_n03_006 i j = 12500 := by
  decide +kernel

theorem normalized_k07_n03_006 : normalized (scaleRows 12500 z_k07_n03_006) :=
  normalized_of_rows (by decide) rows_k07_n03_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k07_n03_006 : a_k07_n03_006 = fun i => ExtD.bitHeight 7 23 1 1 12500 (z_k07_n03_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k07_n03_006 : wideNumer (10^18) plan_k07_n03_006 12500 z_k07_n03_006 a_k07_n03_006 = some 16592321901873379666073120581211674214400000000000000 := by
  decide +kernel

theorem chopped_k07_n03_006 : Chopped (scaleRows 12500 z_k07_n03_006) (scaleVec 75000000000000 (fun i => ExtD.bitHeight 7 23 1 1 12500 (z_k07_n03_006 i))) ((16592321901873379666073120581211674214400000000000000:ℝ) / treeDenom 3 5 (10^18) 75000000000000) := by
  rw [←height_k07_n03_006]
  exact run_wide (by decide) (by decide) evaluate_k07_n03_006

theorem price_k07_n03_006 (hdet : (fullMatrix (scaleRows 12500 z_k07_n03_006)).det = (-2608225000:ℤ) / (12500^3:ℤ)) :
    jac (scaleRows 12500 z_k07_n03_006) * (normVol 2 * ((16592321901873379666073120581211674214400000000000000:ℝ) / treeDenom 3 5 (10^18) 75000000000000)) ≤
      (100177103687:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k07_n03_006 hdet (by decide +kernel)

theorem sheet_k07_n03_006 (hf : FiniteKK 7 2) {D_k07_n03_006 : Set (cube 2)} (hmeas : MeasurableSet D_k07_n03_006)
    (hasc : D_k07_n03_006 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k07_n03_006, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 7) (finish x) 1 ∧ readsCut 7 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 12500 z_k07_n03_006)).det = (-2608225000:ℤ) / (12500^3:ℤ)) :
    sheet 7 (shell (scaleRows 12500 z_k07_n03_006) ∩ D_k07_n03_006) ≤ (100177103687:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k07_n03_006 12500 z_k07_n03_006 (fun i => ExtD.bitHeight 7 23 1 1 12500 (z_k07_n03_006 i)) = some 16592321901873379666073120581211674214400000000000000 := by
    rw [←height_k07_n03_006]
    exact evaluate_k07_n03_006
  have htracks : tracks 7 D_k07_n03_006 (scaleRows 12500 z_k07_n03_006) (scaleVec 75000000000000 (fun i => ExtD.bitHeight 7 23 1 1 12500 (z_k07_n03_006 i))) := by
    exact ExtD.family3_tracks (k := 7) (T := 23) (q := 1) (r := 1)
      (P := ExtD.parents3_0) (d := 12500) (Z := z_k07_n03_006) (D := D_k07_n03_006)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k07_n03_006 hasc hgeom
  have hp := price_wide (k := 7) (P := (10^18 : ℤ)) (d := 12500) (e := 75000000000000)
    (c := 16592321901873379666073120581211674214400000000000000) (A := fun i => ExtD.bitHeight 7 23 1 1 12500 (z_k07_n03_006 i)) (Z := z_k07_n03_006) (D := D_k07_n03_006) (t := plan_k07_n03_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k07_n03_006 htracks
  exact hp.trans (price_k07_n03_006 hdet)

#print axioms rows_k07_n03_006

#print axioms normalized_k07_n03_006

#print axioms height_k07_n03_006

#print axioms evaluate_k07_n03_006

#print axioms chopped_k07_n03_006

#print axioms price_k07_n03_006

#print axioms sheet_k07_n03_006

set_option maxRecDepth 16384 in
theorem units_k07_n03 : (652569234554+4806081229804+8349597982+5623550552+12143369896+11115430463+100177103687) = rate 7 1 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k07_n03
    (hdet_k07_n03_000 : (fullMatrix (scaleRows 75000 z_k07_n03_000)).det = (-177732450000:ℤ) / (75000^3:ℤ))
    (hdet_k07_n03_001 : (fullMatrix (scaleRows 37500 z_k07_n03_001)).det = (165420000000:ℤ) / (37500^3:ℤ))
    (hdet_k07_n03_002 : (fullMatrix (scaleRows 50000 z_k07_n03_002)).det = (255891100000:ℤ) / (50000^3:ℤ))
    (hdet_k07_n03_003 : (fullMatrix (scaleRows 50000 z_k07_n03_003)).det = (-501440000000:ℤ) / (50000^3:ℤ))
    (hdet_k07_n03_004 : (fullMatrix (scaleRows 50000 z_k07_n03_004)).det = (-55685300000:ℤ) / (50000^3:ℤ))
    (hdet_k07_n03_005 : (fullMatrix (scaleRows 50000 z_k07_n03_005)).det = (44057200000:ℤ) / (50000^3:ℤ))
    (hdet_k07_n03_006 : (fullMatrix (scaleRows 12500 z_k07_n03_006)).det = (-2608225000:ℤ) / (12500^3:ℤ)) :
    (jac (scaleRows 75000 z_k07_n03_000) * (normVol 2 * ((12333884188995515631669064631916877578240000000000000000:ℝ) / treeDenom 3 5 (10^18) 450000000000000))+jac (scaleRows 37500 z_k07_n03_001) * (normVol 2 * ((3049952745616210501269236370506237607936000000000000000:ℝ) / treeDenom 3 5 (10^18) 225000000000000))+jac (scaleRows 50000 z_k07_n03_002) * (normVol 2 * ((14434245504871011673470940689144417484800000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000))+jac (scaleRows 50000 z_k07_n03_003) * (normVol 2 * ((4961069740318099347001490471329547059200000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000))+jac (scaleRows 50000 z_k07_n03_004) * (normVol 2 * ((96467797679491932361964125702906311475200000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000))+jac (scaleRows 50000 z_k07_n03_005) * (normVol 2 * ((111607427227731021722971493564052654489600000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000))+jac (scaleRows 12500 z_k07_n03_006) * (normVol 2 * ((16592321901873379666073120581211674214400000000000000:ℝ) / treeDenom 3 5 (10^18) 75000000000000))) ≤ (rate 7 1:ℝ) / 10^14 := by
  calc
    _ ≤ ((652569234554:ℝ) / 10^14+(4806081229804:ℝ) / 10^14+(8349597982:ℝ) / 10^14+(5623550552:ℝ) / 10^14+(12143369896:ℝ) / 10^14+(11115430463:ℝ) / 10^14+(100177103687:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k07_n03_000 hdet_k07_n03_000) (price_k07_n03_001 hdet_k07_n03_001)) (price_k07_n03_002 hdet_k07_n03_002)) (price_k07_n03_003 hdet_k07_n03_003)) (price_k07_n03_004 hdet_k07_n03_004)) (price_k07_n03_005 hdet_k07_n03_005)) (price_k07_n03_006 hdet_k07_n03_006)
    _ = _ := by rw [←units_k07_n03]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k07_n03

#print axioms price_group_k07_n03

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k07_n03
    (hf : FiniteKK 7 2)
    {D_k07_n03_000 : Set (cube 2)}
    (hmeas_k07_n03_000 : MeasurableSet D_k07_n03_000)
    (hasc_k07_n03_000 : D_k07_n03_000 ⊆ ascending 2)
    (hgeom_k07_n03_000 : ∀ x ∈ D_k07_n03_000, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 7) (finish x) 0 ∧ readsCut 7 (finish x) (ExtD.rankFlag 3 0))
    (hdet_k07_n03_000 : (fullMatrix (scaleRows 75000 z_k07_n03_000)).det = (-177732450000:ℤ) / (75000^3:ℤ))
    {D_k07_n03_001 : Set (cube 2)}
    (hmeas_k07_n03_001 : MeasurableSet D_k07_n03_001)
    (hasc_k07_n03_001 : D_k07_n03_001 ⊆ ascending 2)
    (hgeom_k07_n03_001 : ∀ x ∈ D_k07_n03_001, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 7) (finish x) 0 ∧ readsCut 7 (finish x) (ExtD.rankFlag 3 0))
    (hdet_k07_n03_001 : (fullMatrix (scaleRows 37500 z_k07_n03_001)).det = (165420000000:ℤ) / (37500^3:ℤ))
    {D_k07_n03_002 : Set (cube 2)}
    (hmeas_k07_n03_002 : MeasurableSet D_k07_n03_002)
    (hasc_k07_n03_002 : D_k07_n03_002 ⊆ ascending 2)
    (hgeom_k07_n03_002 : ∀ x ∈ D_k07_n03_002, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 7) (finish x) 0 ∧ readsCut 7 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k07_n03_002 : (fullMatrix (scaleRows 50000 z_k07_n03_002)).det = (255891100000:ℤ) / (50000^3:ℤ))
    {D_k07_n03_003 : Set (cube 2)}
    (hmeas_k07_n03_003 : MeasurableSet D_k07_n03_003)
    (hasc_k07_n03_003 : D_k07_n03_003 ⊆ ascending 2)
    (hgeom_k07_n03_003 : ∀ x ∈ D_k07_n03_003, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 7) (finish x) 0 ∧ readsCut 7 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k07_n03_003 : (fullMatrix (scaleRows 50000 z_k07_n03_003)).det = (-501440000000:ℤ) / (50000^3:ℤ))
    {D_k07_n03_004 : Set (cube 2)}
    (hmeas_k07_n03_004 : MeasurableSet D_k07_n03_004)
    (hasc_k07_n03_004 : D_k07_n03_004 ⊆ ascending 2)
    (hgeom_k07_n03_004 : ∀ x ∈ D_k07_n03_004, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 7) (finish x) 1 ∧ readsCut 7 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k07_n03_004 : (fullMatrix (scaleRows 50000 z_k07_n03_004)).det = (-55685300000:ℤ) / (50000^3:ℤ))
    {D_k07_n03_005 : Set (cube 2)}
    (hmeas_k07_n03_005 : MeasurableSet D_k07_n03_005)
    (hasc_k07_n03_005 : D_k07_n03_005 ⊆ ascending 2)
    (hgeom_k07_n03_005 : ∀ x ∈ D_k07_n03_005, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 7) (finish x) 1 ∧ readsCut 7 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k07_n03_005 : (fullMatrix (scaleRows 50000 z_k07_n03_005)).det = (44057200000:ℤ) / (50000^3:ℤ))
    {D_k07_n03_006 : Set (cube 2)}
    (hmeas_k07_n03_006 : MeasurableSet D_k07_n03_006)
    (hasc_k07_n03_006 : D_k07_n03_006 ⊆ ascending 2)
    (hgeom_k07_n03_006 : ∀ x ∈ D_k07_n03_006, densityKK 7 x ≠ 0 → ExtD.holds 7 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 7) (finish x) 1 ∧ readsCut 7 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k07_n03_006 : (fullMatrix (scaleRows 12500 z_k07_n03_006)).det = (-2608225000:ℤ) / (12500^3:ℤ)) :
    (sheet 7 (shell (scaleRows 75000 z_k07_n03_000) ∩ D_k07_n03_000)+sheet 7 (shell (scaleRows 37500 z_k07_n03_001) ∩ D_k07_n03_001)+sheet 7 (shell (scaleRows 50000 z_k07_n03_002) ∩ D_k07_n03_002)+sheet 7 (shell (scaleRows 50000 z_k07_n03_003) ∩ D_k07_n03_003)+sheet 7 (shell (scaleRows 50000 z_k07_n03_004) ∩ D_k07_n03_004)+sheet 7 (shell (scaleRows 50000 z_k07_n03_005) ∩ D_k07_n03_005)+sheet 7 (shell (scaleRows 12500 z_k07_n03_006) ∩ D_k07_n03_006)) ≤ (rate 7 1:ℝ) / 10^14 := by
  calc
    _ ≤ ((652569234554:ℝ) / 10^14+(4806081229804:ℝ) / 10^14+(8349597982:ℝ) / 10^14+(5623550552:ℝ) / 10^14+(12143369896:ℝ) / 10^14+(11115430463:ℝ) / 10^14+(100177103687:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k07_n03_000 hf hmeas_k07_n03_000 hasc_k07_n03_000 hgeom_k07_n03_000 hdet_k07_n03_000) (sheet_k07_n03_001 hf hmeas_k07_n03_001 hasc_k07_n03_001 hgeom_k07_n03_001 hdet_k07_n03_001)) (sheet_k07_n03_002 hf hmeas_k07_n03_002 hasc_k07_n03_002 hgeom_k07_n03_002 hdet_k07_n03_002)) (sheet_k07_n03_003 hf hmeas_k07_n03_003 hasc_k07_n03_003 hgeom_k07_n03_003 hdet_k07_n03_003)) (sheet_k07_n03_004 hf hmeas_k07_n03_004 hasc_k07_n03_004 hgeom_k07_n03_004 hdet_k07_n03_004)) (sheet_k07_n03_005 hf hmeas_k07_n03_005 hasc_k07_n03_005 hgeom_k07_n03_005 hdet_k07_n03_005)) (sheet_k07_n03_006 hf hmeas_k07_n03_006 hasc_k07_n03_006 hgeom_k07_n03_006 hdet_k07_n03_006)
    _ = _ := by rw [←units_k07_n03]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k07_n03

end
end PrimeGap37.ExtM

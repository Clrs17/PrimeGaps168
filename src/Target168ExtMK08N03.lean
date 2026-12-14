import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k08_n03_000 : intRows 3 := ![![100000,100000,100000],![86511,86511,126978],![84144,88878,126978]]

def a_k08_n03_000 : digs 3 := ![-1844112960000000,-1844112960000000,-1844112960000000]

def plan_k08_n03_000 : MidPlan 3 5 := (.node 0 2 (.node 0 1 (.node 0 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 0 1 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k08_n03_000 : ∀ i, ∑ j, z_k08_n03_000 i j = 300000 := by
  decide +kernel

theorem normalized_k08_n03_000 : normalized (scaleRows 300000 z_k08_n03_000) :=
  normalized_of_rows (by decide) rows_k08_n03_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k08_n03_000 : a_k08_n03_000 = fun i => ExtD.bitHeight 8 23 0 0 300000 (z_k08_n03_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k08_n03_000 : wideNumer (10^18) plan_k08_n03_000 300000 z_k08_n03_000 a_k08_n03_000 = some 185305659651731177349632700278414386397184000000000000000 := by
  decide +kernel

theorem chopped_k08_n03_000 : Chopped (scaleRows 300000 z_k08_n03_000) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 8 23 0 0 300000 (z_k08_n03_000 i))) ((185305659651731177349632700278414386397184000000000000000:ℝ) / treeDenom 3 5 (10^18) 1800000000000000) := by
  rw [←height_k08_n03_000]
  exact run_wide (by decide) (by decide) evaluate_k08_n03_000

theorem price_k08_n03_000 (hdet : (fullMatrix (scaleRows 300000 z_k08_n03_000)).det = (-19157077800000:ℤ) / (300000^3:ℤ)) :
    jac (scaleRows 300000 z_k08_n03_000) * (normVol 2 * ((185305659651731177349632700278414386397184000000000000000:ℝ) / treeDenom 3 5 (10^18) 1800000000000000)) ≤
      (1031995946500:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k08_n03_000 hdet (by decide +kernel)

theorem sheet_k08_n03_000 (hf : FiniteKK 8 2) {D_k08_n03_000 : Set (cube 2)} (hmeas : MeasurableSet D_k08_n03_000)
    (hasc : D_k08_n03_000 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k08_n03_000, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 8) (finish x) 0 ∧ readsCut 8 (finish x) (ExtD.rankFlag 3 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k08_n03_000)).det = (-19157077800000:ℤ) / (300000^3:ℤ)) :
    sheet 8 (shell (scaleRows 300000 z_k08_n03_000) ∩ D_k08_n03_000) ≤ (1031995946500:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k08_n03_000 300000 z_k08_n03_000 (fun i => ExtD.bitHeight 8 23 0 0 300000 (z_k08_n03_000 i)) = some 185305659651731177349632700278414386397184000000000000000 := by
    rw [←height_k08_n03_000]
    exact evaluate_k08_n03_000
  have htracks : tracks 8 D_k08_n03_000 (scaleRows 300000 z_k08_n03_000) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 8 23 0 0 300000 (z_k08_n03_000 i))) := by
    exact ExtD.family3_tracks (k := 8) (T := 23) (q := 0) (r := 0)
      (P := ExtD.parents3_0) (d := 300000) (Z := z_k08_n03_000) (D := D_k08_n03_000)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k08_n03_000 hasc hgeom
  have hp := price_wide (k := 8) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 185305659651731177349632700278414386397184000000000000000) (A := fun i => ExtD.bitHeight 8 23 0 0 300000 (z_k08_n03_000 i)) (Z := z_k08_n03_000) (D := D_k08_n03_000) (t := plan_k08_n03_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k08_n03_000 htracks
  exact hp.trans (price_k08_n03_000 hdet)

#print axioms rows_k08_n03_000

#print axioms normalized_k08_n03_000

#print axioms height_k08_n03_000

#print axioms evaluate_k08_n03_000

#print axioms chopped_k08_n03_000

#print axioms price_k08_n03_000

#print axioms sheet_k08_n03_000

def z_k08_n03_001 : intRows 3 := ![![50000,50000,50000],![42072,53964,53964],![42072,44439,63489]]

def a_k08_n03_001 : digs 3 := ![-922056480000000,-922056480000000,-922056480000000]

def plan_k08_n03_001 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k08_n03_001 : ∀ i, ∑ j, z_k08_n03_001 i j = 150000 := by
  decide +kernel

theorem normalized_k08_n03_001 : normalized (scaleRows 150000 z_k08_n03_001) :=
  normalized_of_rows (by decide) rows_k08_n03_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k08_n03_001 : a_k08_n03_001 = fun i => ExtD.bitHeight 8 23 0 0 150000 (z_k08_n03_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k08_n03_001 : wideNumer (10^18) plan_k08_n03_001 150000 z_k08_n03_001 a_k08_n03_001 = some 45842034136893739930139649905274027245568000000000000000 := by
  decide +kernel

theorem chopped_k08_n03_001 : Chopped (scaleRows 150000 z_k08_n03_001) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 8 23 0 0 150000 (z_k08_n03_001 i))) ((45842034136893739930139649905274027245568000000000000000:ℝ) / treeDenom 3 5 (10^18) 900000000000000) := by
  rw [←height_k08_n03_001]
  exact run_wide (by decide) (by decide) evaluate_k08_n03_001

theorem price_k08_n03_001 (hdet : (fullMatrix (scaleRows 150000 z_k08_n03_001)).det = (11327130000000:ℤ) / (150000^3:ℤ)) :
    jac (scaleRows 150000 z_k08_n03_001) * (normVol 2 * ((45842034136893739930139649905274027245568000000000000000:ℝ) / treeDenom 3 5 (10^18) 900000000000000)) ≤
      (4830518926397:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k08_n03_001 hdet (by decide +kernel)

theorem sheet_k08_n03_001 (hf : FiniteKK 8 2) {D_k08_n03_001 : Set (cube 2)} (hmeas : MeasurableSet D_k08_n03_001)
    (hasc : D_k08_n03_001 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k08_n03_001, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 8) (finish x) 0 ∧ readsCut 8 (finish x) (ExtD.rankFlag 3 0))
    (hdet : (fullMatrix (scaleRows 150000 z_k08_n03_001)).det = (11327130000000:ℤ) / (150000^3:ℤ)) :
    sheet 8 (shell (scaleRows 150000 z_k08_n03_001) ∩ D_k08_n03_001) ≤ (4830518926397:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k08_n03_001 150000 z_k08_n03_001 (fun i => ExtD.bitHeight 8 23 0 0 150000 (z_k08_n03_001 i)) = some 45842034136893739930139649905274027245568000000000000000 := by
    rw [←height_k08_n03_001]
    exact evaluate_k08_n03_001
  have htracks : tracks 8 D_k08_n03_001 (scaleRows 150000 z_k08_n03_001) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 8 23 0 0 150000 (z_k08_n03_001 i))) := by
    exact ExtD.family3_tracks (k := 8) (T := 23) (q := 0) (r := 0)
      (P := ExtD.parents3_0) (d := 150000) (Z := z_k08_n03_001) (D := D_k08_n03_001)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k08_n03_001 hasc hgeom
  have hp := price_wide (k := 8) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 45842034136893739930139649905274027245568000000000000000) (A := fun i => ExtD.bitHeight 8 23 0 0 150000 (z_k08_n03_001 i)) (Z := z_k08_n03_001) (D := D_k08_n03_001) (t := plan_k08_n03_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k08_n03_001 htracks
  exact hp.trans (price_k08_n03_001 hdet)

#print axioms rows_k08_n03_001

#print axioms normalized_k08_n03_001

#print axioms height_k08_n03_001

#print axioms evaluate_k08_n03_001

#print axioms chopped_k08_n03_001

#print axioms price_k08_n03_001

#print axioms sheet_k08_n03_001

def z_k08_n03_002 : intRows 3 := ![![21898,39051,39051],![21898,35776,42326],![28048,29626,42326]]

def a_k08_n03_002 : digs 3 := ![-51307320000000,-51307320000000,17695680000000]

def plan_k08_n03_002 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))))

theorem rows_k08_n03_002 : ∀ i, ∑ j, z_k08_n03_002 i j = 100000 := by
  decide +kernel

theorem normalized_k08_n03_002 : normalized (scaleRows 100000 z_k08_n03_002) :=
  normalized_of_rows (by decide) rows_k08_n03_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k08_n03_002 : a_k08_n03_002 = fun i => ExtD.bitHeight 8 23 0 1 100000 (z_k08_n03_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k08_n03_002 : wideNumer (10^18) plan_k08_n03_002 100000 z_k08_n03_002 a_k08_n03_002 = some 61926719599006203997948088442468584448000000000000000 := by
  decide +kernel

theorem chopped_k08_n03_002 : Chopped (scaleRows 100000 z_k08_n03_002) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 8 23 0 1 100000 (z_k08_n03_002 i))) ((61926719599006203997948088442468584448000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000) := by
  rw [←height_k08_n03_002]
  exact run_wide (by decide) (by decide) evaluate_k08_n03_002

theorem price_k08_n03_002 (hdet : (fullMatrix (scaleRows 100000 z_k08_n03_002)).det = (2014125000000:ℤ) / (100000^3:ℤ)) :
    jac (scaleRows 100000 z_k08_n03_002) * (normVol 2 * ((61926719599006203997948088442468584448000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000)) ≤
      (8811113860:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k08_n03_002 hdet (by decide +kernel)

theorem sheet_k08_n03_002 (hf : FiniteKK 8 2) {D_k08_n03_002 : Set (cube 2)} (hmeas : MeasurableSet D_k08_n03_002)
    (hasc : D_k08_n03_002 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k08_n03_002, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 8) (finish x) 0 ∧ readsCut 8 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 100000 z_k08_n03_002)).det = (2014125000000:ℤ) / (100000^3:ℤ)) :
    sheet 8 (shell (scaleRows 100000 z_k08_n03_002) ∩ D_k08_n03_002) ≤ (8811113860:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k08_n03_002 100000 z_k08_n03_002 (fun i => ExtD.bitHeight 8 23 0 1 100000 (z_k08_n03_002 i)) = some 61926719599006203997948088442468584448000000000000000 := by
    rw [←height_k08_n03_002]
    exact evaluate_k08_n03_002
  have htracks : tracks 8 D_k08_n03_002 (scaleRows 100000 z_k08_n03_002) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 8 23 0 1 100000 (z_k08_n03_002 i))) := by
    exact ExtD.family3_tracks (k := 8) (T := 23) (q := 0) (r := 1)
      (P := ExtD.parents3_0) (d := 100000) (Z := z_k08_n03_002) (D := D_k08_n03_002)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k08_n03_002 hasc hgeom
  have hp := price_wide (k := 8) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 61926719599006203997948088442468584448000000000000000) (A := fun i => ExtD.bitHeight 8 23 0 1 100000 (z_k08_n03_002 i)) (Z := z_k08_n03_002) (D := D_k08_n03_002) (t := plan_k08_n03_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k08_n03_002 htracks
  exact hp.trans (price_k08_n03_002 hdet)

#print axioms rows_k08_n03_002

#print axioms normalized_k08_n03_002

#print axioms height_k08_n03_002

#print axioms evaluate_k08_n03_002

#print axioms chopped_k08_n03_002

#print axioms price_k08_n03_002

#print axioms sheet_k08_n03_002

def z_k08_n03_003 : intRows 3 := ![![21898,39051,39051],![28048,35976,35976],![28048,29626,42326]]

def a_k08_n03_003 : digs 3 := ![-51307320000000,17695680000000,17695680000000]

def plan_k08_n03_003 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k08_n03_003 : ∀ i, ∑ j, z_k08_n03_003 i j = 100000 := by
  decide +kernel

theorem normalized_k08_n03_003 : normalized (scaleRows 100000 z_k08_n03_003) :=
  normalized_of_rows (by decide) rows_k08_n03_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k08_n03_003 : a_k08_n03_003 = fun i => ExtD.bitHeight 8 23 0 1 100000 (z_k08_n03_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k08_n03_003 : wideNumer (10^18) plan_k08_n03_003 100000 z_k08_n03_003 a_k08_n03_003 = some 16601457129109097775334489676521979136000000000000000 := by
  decide +kernel

theorem chopped_k08_n03_003 : Chopped (scaleRows 100000 z_k08_n03_003) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 8 23 0 1 100000 (z_k08_n03_003 i))) ((16601457129109097775334489676521979136000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000) := by
  rw [←height_k08_n03_003]
  exact run_wide (by decide) (by decide) evaluate_k08_n03_003

theorem price_k08_n03_003 (hdet : (fullMatrix (scaleRows 100000 z_k08_n03_003)).det = (-3905250000000:ℤ) / (100000^3:ℤ)) :
    jac (scaleRows 100000 z_k08_n03_003) * (normVol 2 * ((16601457129109097775334489676521979136000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000)) ≤
      (4579956652:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k08_n03_003 hdet (by decide +kernel)

theorem sheet_k08_n03_003 (hf : FiniteKK 8 2) {D_k08_n03_003 : Set (cube 2)} (hmeas : MeasurableSet D_k08_n03_003)
    (hasc : D_k08_n03_003 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k08_n03_003, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 8) (finish x) 0 ∧ readsCut 8 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 100000 z_k08_n03_003)).det = (-3905250000000:ℤ) / (100000^3:ℤ)) :
    sheet 8 (shell (scaleRows 100000 z_k08_n03_003) ∩ D_k08_n03_003) ≤ (4579956652:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k08_n03_003 100000 z_k08_n03_003 (fun i => ExtD.bitHeight 8 23 0 1 100000 (z_k08_n03_003 i)) = some 16601457129109097775334489676521979136000000000000000 := by
    rw [←height_k08_n03_003]
    exact evaluate_k08_n03_003
  have htracks : tracks 8 D_k08_n03_003 (scaleRows 100000 z_k08_n03_003) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 8 23 0 1 100000 (z_k08_n03_003 i))) := by
    exact ExtD.family3_tracks (k := 8) (T := 23) (q := 0) (r := 1)
      (P := ExtD.parents3_0) (d := 100000) (Z := z_k08_n03_003) (D := D_k08_n03_003)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k08_n03_003 hasc hgeom
  have hp := price_wide (k := 8) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 16601457129109097775334489676521979136000000000000000) (A := fun i => ExtD.bitHeight 8 23 0 1 100000 (z_k08_n03_003 i)) (Z := z_k08_n03_003) (D := D_k08_n03_003) (t := plan_k08_n03_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k08_n03_003 htracks
  exact hp.trans (price_k08_n03_003 hdet)

#print axioms rows_k08_n03_003

#print axioms normalized_k08_n03_003

#print axioms height_k08_n03_003

#print axioms evaluate_k08_n03_003

#print axioms chopped_k08_n03_003

#print axioms price_k08_n03_003

#print axioms sheet_k08_n03_003

def z_k08_n03_004 : intRows 3 := ![![21898,39051,39051],![21898,35776,42326],![20800,36874,42326]]

def a_k08_n03_004 : digs 3 := ![-92107320000000,-92107320000000,-104426880000000]

def plan_k08_n03_004 : MidPlan 3 5 := (.node 0 1 (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 0 1 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))))

theorem rows_k08_n03_004 : ∀ i, ∑ j, z_k08_n03_004 i j = 100000 := by
  decide +kernel

theorem normalized_k08_n03_004 : normalized (scaleRows 100000 z_k08_n03_004) :=
  normalized_of_rows (by decide) rows_k08_n03_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k08_n03_004 : a_k08_n03_004 = fun i => ExtD.bitHeight 8 23 1 1 100000 (z_k08_n03_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k08_n03_004 : wideNumer (10^18) plan_k08_n03_004 100000 z_k08_n03_004 a_k08_n03_004 = some 551518085261969890783093478064844818432000000000000000 := by
  decide +kernel

theorem chopped_k08_n03_004 : Chopped (scaleRows 100000 z_k08_n03_004) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 8 23 1 1 100000 (z_k08_n03_004 i))) ((551518085261969890783093478064844818432000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000) := by
  rw [←height_k08_n03_004]
  exact run_wide (by decide) (by decide) evaluate_k08_n03_004

theorem price_k08_n03_004 (hdet : (fullMatrix (scaleRows 100000 z_k08_n03_004)).det = (-359595000000:ℤ) / (100000^3:ℤ)) :
    jac (scaleRows 100000 z_k08_n03_004) * (normVol 2 * ((551518085261969890783093478064844818432000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000)) ≤
      (14010051153:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k08_n03_004 hdet (by decide +kernel)

theorem sheet_k08_n03_004 (hf : FiniteKK 8 2) {D_k08_n03_004 : Set (cube 2)} (hmeas : MeasurableSet D_k08_n03_004)
    (hasc : D_k08_n03_004 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k08_n03_004, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 8) (finish x) 1 ∧ readsCut 8 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 100000 z_k08_n03_004)).det = (-359595000000:ℤ) / (100000^3:ℤ)) :
    sheet 8 (shell (scaleRows 100000 z_k08_n03_004) ∩ D_k08_n03_004) ≤ (14010051153:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k08_n03_004 100000 z_k08_n03_004 (fun i => ExtD.bitHeight 8 23 1 1 100000 (z_k08_n03_004 i)) = some 551518085261969890783093478064844818432000000000000000 := by
    rw [←height_k08_n03_004]
    exact evaluate_k08_n03_004
  have htracks : tracks 8 D_k08_n03_004 (scaleRows 100000 z_k08_n03_004) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 8 23 1 1 100000 (z_k08_n03_004 i))) := by
    exact ExtD.family3_tracks (k := 8) (T := 23) (q := 1) (r := 1)
      (P := ExtD.parents3_0) (d := 100000) (Z := z_k08_n03_004) (D := D_k08_n03_004)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k08_n03_004 hasc hgeom
  have hp := price_wide (k := 8) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 551518085261969890783093478064844818432000000000000000) (A := fun i => ExtD.bitHeight 8 23 1 1 100000 (z_k08_n03_004 i)) (Z := z_k08_n03_004) (D := D_k08_n03_004) (t := plan_k08_n03_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k08_n03_004 htracks
  exact hp.trans (price_k08_n03_004 hdet)

#print axioms rows_k08_n03_004

#print axioms normalized_k08_n03_004

#print axioms height_k08_n03_004

#print axioms evaluate_k08_n03_004

#print axioms chopped_k08_n03_004

#print axioms price_k08_n03_004

#print axioms sheet_k08_n03_004

def z_k08_n03_005 : intRows 3 := ![![21898,39051,39051],![20800,39600,39600],![20800,36874,42326]]

def a_k08_n03_005 : digs 3 := ![-92107320000000,-104426880000000,-104426880000000]

def plan_k08_n03_005 : MidPlan 3 5 := (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf))) (.node 0 1 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)))) (.node 0 2 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf))) (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k08_n03_005 : ∀ i, ∑ j, z_k08_n03_005 i j = 100000 := by
  decide +kernel

theorem normalized_k08_n03_005 : normalized (scaleRows 100000 z_k08_n03_005) :=
  normalized_of_rows (by decide) rows_k08_n03_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k08_n03_005 : a_k08_n03_005 = fun i => ExtD.bitHeight 8 23 1 1 100000 (z_k08_n03_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k08_n03_005 : wideNumer (10^18) plan_k08_n03_005 100000 z_k08_n03_005 a_k08_n03_005 = some 602970439854815330289920835391234701504000000000000000 := by
  decide +kernel

theorem chopped_k08_n03_005 : Chopped (scaleRows 100000 z_k08_n03_005) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 8 23 1 1 100000 (z_k08_n03_005 i))) ((602970439854815330289920835391234701504000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000) := by
  rw [←height_k08_n03_005]
  exact run_wide (by decide) (by decide) evaluate_k08_n03_005

theorem price_k08_n03_005 (hdet : (fullMatrix (scaleRows 100000 z_k08_n03_005)).det = (299314800000:ℤ) / (100000^3:ℤ)) :
    jac (scaleRows 100000 z_k08_n03_005) * (normVol 2 * ((602970439854815330289920835391234701504000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000)) ≤
      (12749423035:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k08_n03_005 hdet (by decide +kernel)

theorem sheet_k08_n03_005 (hf : FiniteKK 8 2) {D_k08_n03_005 : Set (cube 2)} (hmeas : MeasurableSet D_k08_n03_005)
    (hasc : D_k08_n03_005 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k08_n03_005, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 8) (finish x) 1 ∧ readsCut 8 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 100000 z_k08_n03_005)).det = (299314800000:ℤ) / (100000^3:ℤ)) :
    sheet 8 (shell (scaleRows 100000 z_k08_n03_005) ∩ D_k08_n03_005) ≤ (12749423035:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k08_n03_005 100000 z_k08_n03_005 (fun i => ExtD.bitHeight 8 23 1 1 100000 (z_k08_n03_005 i)) = some 602970439854815330289920835391234701504000000000000000 := by
    rw [←height_k08_n03_005]
    exact evaluate_k08_n03_005
  have htracks : tracks 8 D_k08_n03_005 (scaleRows 100000 z_k08_n03_005) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 8 23 1 1 100000 (z_k08_n03_005 i))) := by
    exact ExtD.family3_tracks (k := 8) (T := 23) (q := 1) (r := 1)
      (P := ExtD.parents3_0) (d := 100000) (Z := z_k08_n03_005) (D := D_k08_n03_005)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k08_n03_005 hasc hgeom
  have hp := price_wide (k := 8) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 602970439854815330289920835391234701504000000000000000) (A := fun i => ExtD.bitHeight 8 23 1 1 100000 (z_k08_n03_005 i)) (Z := z_k08_n03_005) (D := D_k08_n03_005) (t := plan_k08_n03_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k08_n03_005 htracks
  exact hp.trans (price_k08_n03_005 hdet)

#print axioms rows_k08_n03_005

#print axioms normalized_k08_n03_005

#print axioms height_k08_n03_005

#print axioms evaluate_k08_n03_005

#print axioms chopped_k08_n03_005

#print axioms price_k08_n03_005

#print axioms sheet_k08_n03_005

def z_k08_n03_006 : intRows 3 := ![![7674,21163,21163],![10400,19800,19800],![10400,18437,21163]]

def a_k08_n03_006 : digs 3 := ![-82799160000000,-52213440000000,-52213440000000]

def plan_k08_n03_006 : MidPlan 3 5 := (.node 0 2 (.node 0 1 (.node 1 2 (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))) (.node 0 1 (.node 1 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))) (.node 0 2 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))

theorem rows_k08_n03_006 : ∀ i, ∑ j, z_k08_n03_006 i j = 50000 := by
  decide +kernel

theorem normalized_k08_n03_006 : normalized (scaleRows 50000 z_k08_n03_006) :=
  normalized_of_rows (by decide) rows_k08_n03_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k08_n03_006 : a_k08_n03_006 = fun i => ExtD.bitHeight 8 23 1 1 50000 (z_k08_n03_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k08_n03_006 : wideNumer (10^18) plan_k08_n03_006 50000 z_k08_n03_006 a_k08_n03_006 = some 320042119554190678149806084976116444774400000000000000 := by
  decide +kernel

theorem chopped_k08_n03_006 : Chopped (scaleRows 50000 z_k08_n03_006) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 8 23 1 1 50000 (z_k08_n03_006 i))) ((320042119554190678149806084976116444774400000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000) := by
  rw [←height_k08_n03_006]
  exact run_wide (by decide) (by decide) evaluate_k08_n03_006

theorem price_k08_n03_006 (hdet : (fullMatrix (scaleRows 50000 z_k08_n03_006)).det = (-185776900000:ℤ) / (50000^3:ℤ)) :
    jac (scaleRows 50000 z_k08_n03_006) * (normVol 2 * ((320042119554190678149806084976116444774400000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000)) ≤
      (134404913648:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k08_n03_006 hdet (by decide +kernel)

theorem sheet_k08_n03_006 (hf : FiniteKK 8 2) {D_k08_n03_006 : Set (cube 2)} (hmeas : MeasurableSet D_k08_n03_006)
    (hasc : D_k08_n03_006 ⊆ ascending 2) (hgeom : ∀ x ∈ D_k08_n03_006, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 8) (finish x) 1 ∧ readsCut 8 (finish x) (ExtD.rankFlag 3 1))
    (hdet : (fullMatrix (scaleRows 50000 z_k08_n03_006)).det = (-185776900000:ℤ) / (50000^3:ℤ)) :
    sheet 8 (shell (scaleRows 50000 z_k08_n03_006) ∩ D_k08_n03_006) ≤ (134404913648:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k08_n03_006 50000 z_k08_n03_006 (fun i => ExtD.bitHeight 8 23 1 1 50000 (z_k08_n03_006 i)) = some 320042119554190678149806084976116444774400000000000000 := by
    rw [←height_k08_n03_006]
    exact evaluate_k08_n03_006
  have htracks : tracks 8 D_k08_n03_006 (scaleRows 50000 z_k08_n03_006) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 8 23 1 1 50000 (z_k08_n03_006 i))) := by
    exact ExtD.family3_tracks (k := 8) (T := 23) (q := 1) (r := 1)
      (P := ExtD.parents3_0) (d := 50000) (Z := z_k08_n03_006) (D := D_k08_n03_006)
      (by decide) (by decide) (by decide) ExtD.parents3_0_link
      (by decide) normalized_k08_n03_006 hasc hgeom
  have hp := price_wide (k := 8) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 320042119554190678149806084976116444774400000000000000) (A := fun i => ExtD.bitHeight 8 23 1 1 50000 (z_k08_n03_006 i)) (Z := z_k08_n03_006) (D := D_k08_n03_006) (t := plan_k08_n03_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k08_n03_006 htracks
  exact hp.trans (price_k08_n03_006 hdet)

#print axioms rows_k08_n03_006

#print axioms normalized_k08_n03_006

#print axioms height_k08_n03_006

#print axioms evaluate_k08_n03_006

#print axioms chopped_k08_n03_006

#print axioms price_k08_n03_006

#print axioms sheet_k08_n03_006

set_option maxRecDepth 16384 in
theorem units_k08_n03 : (1031995946500+4830518926397+8811113860+4579956652+14010051153+12749423035+134404913648) = rate 8 1 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k08_n03
    (hdet_k08_n03_000 : (fullMatrix (scaleRows 300000 z_k08_n03_000)).det = (-19157077800000:ℤ) / (300000^3:ℤ))
    (hdet_k08_n03_001 : (fullMatrix (scaleRows 150000 z_k08_n03_001)).det = (11327130000000:ℤ) / (150000^3:ℤ))
    (hdet_k08_n03_002 : (fullMatrix (scaleRows 100000 z_k08_n03_002)).det = (2014125000000:ℤ) / (100000^3:ℤ))
    (hdet_k08_n03_003 : (fullMatrix (scaleRows 100000 z_k08_n03_003)).det = (-3905250000000:ℤ) / (100000^3:ℤ))
    (hdet_k08_n03_004 : (fullMatrix (scaleRows 100000 z_k08_n03_004)).det = (-359595000000:ℤ) / (100000^3:ℤ))
    (hdet_k08_n03_005 : (fullMatrix (scaleRows 100000 z_k08_n03_005)).det = (299314800000:ℤ) / (100000^3:ℤ))
    (hdet_k08_n03_006 : (fullMatrix (scaleRows 50000 z_k08_n03_006)).det = (-185776900000:ℤ) / (50000^3:ℤ)) :
    (jac (scaleRows 300000 z_k08_n03_000) * (normVol 2 * ((185305659651731177349632700278414386397184000000000000000:ℝ) / treeDenom 3 5 (10^18) 1800000000000000))+jac (scaleRows 150000 z_k08_n03_001) * (normVol 2 * ((45842034136893739930139649905274027245568000000000000000:ℝ) / treeDenom 3 5 (10^18) 900000000000000))+jac (scaleRows 100000 z_k08_n03_002) * (normVol 2 * ((61926719599006203997948088442468584448000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000))+jac (scaleRows 100000 z_k08_n03_003) * (normVol 2 * ((16601457129109097775334489676521979136000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000))+jac (scaleRows 100000 z_k08_n03_004) * (normVol 2 * ((551518085261969890783093478064844818432000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000))+jac (scaleRows 100000 z_k08_n03_005) * (normVol 2 * ((602970439854815330289920835391234701504000000000000000:ℝ) / treeDenom 3 5 (10^18) 600000000000000))+jac (scaleRows 50000 z_k08_n03_006) * (normVol 2 * ((320042119554190678149806084976116444774400000000000000:ℝ) / treeDenom 3 5 (10^18) 300000000000000))) ≤ (rate 8 1:ℝ) / 10^14 := by
  calc
    _ ≤ ((1031995946500:ℝ) / 10^14+(4830518926397:ℝ) / 10^14+(8811113860:ℝ) / 10^14+(4579956652:ℝ) / 10^14+(14010051153:ℝ) / 10^14+(12749423035:ℝ) / 10^14+(134404913648:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k08_n03_000 hdet_k08_n03_000) (price_k08_n03_001 hdet_k08_n03_001)) (price_k08_n03_002 hdet_k08_n03_002)) (price_k08_n03_003 hdet_k08_n03_003)) (price_k08_n03_004 hdet_k08_n03_004)) (price_k08_n03_005 hdet_k08_n03_005)) (price_k08_n03_006 hdet_k08_n03_006)
    _ = _ := by rw [←units_k08_n03]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k08_n03

#print axioms price_group_k08_n03

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k08_n03
    (hf : FiniteKK 8 2)
    {D_k08_n03_000 : Set (cube 2)}
    (hmeas_k08_n03_000 : MeasurableSet D_k08_n03_000)
    (hasc_k08_n03_000 : D_k08_n03_000 ⊆ ascending 2)
    (hgeom_k08_n03_000 : ∀ x ∈ D_k08_n03_000, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 8) (finish x) 0 ∧ readsCut 8 (finish x) (ExtD.rankFlag 3 0))
    (hdet_k08_n03_000 : (fullMatrix (scaleRows 300000 z_k08_n03_000)).det = (-19157077800000:ℤ) / (300000^3:ℤ))
    {D_k08_n03_001 : Set (cube 2)}
    (hmeas_k08_n03_001 : MeasurableSet D_k08_n03_001)
    (hasc_k08_n03_001 : D_k08_n03_001 ⊆ ascending 2)
    (hgeom_k08_n03_001 : ∀ x ∈ D_k08_n03_001, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 8) (finish x) 0 ∧ readsCut 8 (finish x) (ExtD.rankFlag 3 0))
    (hdet_k08_n03_001 : (fullMatrix (scaleRows 150000 z_k08_n03_001)).det = (11327130000000:ℤ) / (150000^3:ℤ))
    {D_k08_n03_002 : Set (cube 2)}
    (hmeas_k08_n03_002 : MeasurableSet D_k08_n03_002)
    (hasc_k08_n03_002 : D_k08_n03_002 ⊆ ascending 2)
    (hgeom_k08_n03_002 : ∀ x ∈ D_k08_n03_002, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 8) (finish x) 0 ∧ readsCut 8 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k08_n03_002 : (fullMatrix (scaleRows 100000 z_k08_n03_002)).det = (2014125000000:ℤ) / (100000^3:ℤ))
    {D_k08_n03_003 : Set (cube 2)}
    (hmeas_k08_n03_003 : MeasurableSet D_k08_n03_003)
    (hasc_k08_n03_003 : D_k08_n03_003 ⊆ ascending 2)
    (hgeom_k08_n03_003 : ∀ x ∈ D_k08_n03_003, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 8) (finish x) 0 ∧ readsCut 8 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k08_n03_003 : (fullMatrix (scaleRows 100000 z_k08_n03_003)).det = (-3905250000000:ℤ) / (100000^3:ℤ))
    {D_k08_n03_004 : Set (cube 2)}
    (hmeas_k08_n03_004 : MeasurableSet D_k08_n03_004)
    (hasc_k08_n03_004 : D_k08_n03_004 ⊆ ascending 2)
    (hgeom_k08_n03_004 : ∀ x ∈ D_k08_n03_004, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 8) (finish x) 1 ∧ readsCut 8 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k08_n03_004 : (fullMatrix (scaleRows 100000 z_k08_n03_004)).det = (-359595000000:ℤ) / (100000^3:ℤ))
    {D_k08_n03_005 : Set (cube 2)}
    (hmeas_k08_n03_005 : MeasurableSet D_k08_n03_005)
    (hasc_k08_n03_005 : D_k08_n03_005 ⊆ ascending 2)
    (hgeom_k08_n03_005 : ∀ x ∈ D_k08_n03_005, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 8) (finish x) 1 ∧ readsCut 8 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k08_n03_005 : (fullMatrix (scaleRows 100000 z_k08_n03_005)).det = (299314800000:ℤ) / (100000^3:ℤ))
    {D_k08_n03_006 : Set (cube 2)}
    (hmeas_k08_n03_006 : MeasurableSet D_k08_n03_006)
    (hasc_k08_n03_006 : D_k08_n03_006 ⊆ ascending 2)
    (hgeom_k08_n03_006 : ∀ x ∈ D_k08_n03_006, densityKK 8 x ≠ 0 → ExtD.holds 8 (finish x) ExtD.parents3_0 ∧ ExtD.rankAt (zeta 8) (finish x) 1 ∧ readsCut 8 (finish x) (ExtD.rankFlag 3 1))
    (hdet_k08_n03_006 : (fullMatrix (scaleRows 50000 z_k08_n03_006)).det = (-185776900000:ℤ) / (50000^3:ℤ)) :
    (sheet 8 (shell (scaleRows 300000 z_k08_n03_000) ∩ D_k08_n03_000)+sheet 8 (shell (scaleRows 150000 z_k08_n03_001) ∩ D_k08_n03_001)+sheet 8 (shell (scaleRows 100000 z_k08_n03_002) ∩ D_k08_n03_002)+sheet 8 (shell (scaleRows 100000 z_k08_n03_003) ∩ D_k08_n03_003)+sheet 8 (shell (scaleRows 100000 z_k08_n03_004) ∩ D_k08_n03_004)+sheet 8 (shell (scaleRows 100000 z_k08_n03_005) ∩ D_k08_n03_005)+sheet 8 (shell (scaleRows 50000 z_k08_n03_006) ∩ D_k08_n03_006)) ≤ (rate 8 1:ℝ) / 10^14 := by
  calc
    _ ≤ ((1031995946500:ℝ) / 10^14+(4830518926397:ℝ) / 10^14+(8811113860:ℝ) / 10^14+(4579956652:ℝ) / 10^14+(14010051153:ℝ) / 10^14+(12749423035:ℝ) / 10^14+(134404913648:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k08_n03_000 hf hmeas_k08_n03_000 hasc_k08_n03_000 hgeom_k08_n03_000 hdet_k08_n03_000) (sheet_k08_n03_001 hf hmeas_k08_n03_001 hasc_k08_n03_001 hgeom_k08_n03_001 hdet_k08_n03_001)) (sheet_k08_n03_002 hf hmeas_k08_n03_002 hasc_k08_n03_002 hgeom_k08_n03_002 hdet_k08_n03_002)) (sheet_k08_n03_003 hf hmeas_k08_n03_003 hasc_k08_n03_003 hgeom_k08_n03_003 hdet_k08_n03_003)) (sheet_k08_n03_004 hf hmeas_k08_n03_004 hasc_k08_n03_004 hgeom_k08_n03_004 hdet_k08_n03_004)) (sheet_k08_n03_005 hf hmeas_k08_n03_005 hasc_k08_n03_005 hgeom_k08_n03_005 hdet_k08_n03_005)) (sheet_k08_n03_006 hf hmeas_k08_n03_006 hasc_k08_n03_006 hgeom_k08_n03_006 hdet_k08_n03_006)
    _ = _ := by rw [←units_k08_n03]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k08_n03

end
end PrimeGap37.ExtM

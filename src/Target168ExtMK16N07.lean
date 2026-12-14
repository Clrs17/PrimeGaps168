import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k16_n07_000 : intRows 7 := ![![66690,66690,66690,66690,66690,66690,199860],![66480,66690,66690,66690,66690,66690,200070],![66648,66648,66648,66648,66648,66648,200112],![66585,66585,66690,66690,66690,66690,200070],![66600,66600,66600,66720,66720,66720,200040],![66620,66620,66620,66620,66760,66760,200000],![66648,66648,66648,66648,66648,66816,199944]]

def a_k16_n07_000 : digs 7 := ![7623000000000000,7623000000000000,7623000000000000,7623000000000000,7623000000000000,7623000000000000,7623000000000000]

def plan_k16_n07_000 : MidPlan 7 1 := (.node 0 1 .leaf .leaf)

theorem rows_k16_n07_000 : ∀ i, ∑ j, z_k16_n07_000 i j = 600000 := by
  decide +kernel

theorem normalized_k16_n07_000 : normalized (scaleRows 600000 z_k16_n07_000) :=
  normalized_of_rows (by decide) rows_k16_n07_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n07_000 : a_k16_n07_000 = fun i => ExtD.bitHeight 16 79229376588418761507939024895 6 0 600000 (z_k16_n07_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n07_000 : wideNumer (10^18) plan_k16_n07_000 600000 z_k16_n07_000 a_k16_n07_000 = some 93400502202949288857659666057589668928000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n07_000 : Chopped (scaleRows 600000 z_k16_n07_000) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 16 79229376588418761507939024895 6 0 600000 (z_k16_n07_000 i))) ((93400502202949288857659666057589668928000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 3600000000000000) := by
  rw [←height_k16_n07_000]
  exact run_wide (by decide) (by decide) evaluate_k16_n07_000

theorem price_k16_n07_000 (hdet : (fullMatrix (scaleRows 600000 z_k16_n07_000)).det = (1568294784000000000:ℤ) / (600000^7:ℤ)) :
    jac (scaleRows 600000 z_k16_n07_000) * (normVol 6 * ((93400502202949288857659666057589668928000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 3600000000000000)) ≤
      (1:ℝ) / 10^14 := by
  simpa only [Int.cast_ofNat, Nat.cast_one] using
    (parent_price (n := 6) (depth := 1) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000) (c := 93400502202949288857659666057589668928000000000000000000000000) (detZ := 1568294784000000000) (Z := z_k16_n07_000) (units := 1) (by decide) (by decide) (by decide) normalized_k16_n07_000 hdet (by decide +kernel))

theorem sheet_k16_n07_000 (hf : FiniteKK 16 6) {D_k16_n07_000 : Set (cube 6)} (hmeas : MeasurableSet D_k16_n07_000)
    (hasc : D_k16_n07_000 ⊆ ascending 6) (hgeom : ∀ x ∈ D_k16_n07_000, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents7_0 ∧ ExtD.rankAt (zeta 16) (finish x) 6 ∧ readsCut 16 (finish x) (ExtD.rankFlag 7 0))
    (hdet : (fullMatrix (scaleRows 600000 z_k16_n07_000)).det = (1568294784000000000:ℤ) / (600000^7:ℤ)) :
    sheet 16 (shell (scaleRows 600000 z_k16_n07_000) ∩ D_k16_n07_000) ≤ (1:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n07_000 600000 z_k16_n07_000 (fun i => ExtD.bitHeight 16 79229376588418761507939024895 6 0 600000 (z_k16_n07_000 i)) = some 93400502202949288857659666057589668928000000000000000000000000 := by
    rw [←height_k16_n07_000]
    exact evaluate_k16_n07_000
  have htracks : tracks 16 D_k16_n07_000 (scaleRows 600000 z_k16_n07_000) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 16 79229376588418761507939024895 6 0 600000 (z_k16_n07_000 i))) := by
    exact ExtD.family7_tracks (k := 16) (T := 79229376588418761507939024895) (q := 6) (r := 0)
      (P := ExtD.parents7_0) (d := 600000) (Z := z_k16_n07_000) (D := D_k16_n07_000)
      (by decide) (by decide) (by decide) ExtD.parents7_0_link
      (by decide) normalized_k16_n07_000 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 93400502202949288857659666057589668928000000000000000000000000) (A := fun i => ExtD.bitHeight 16 79229376588418761507939024895 6 0 600000 (z_k16_n07_000 i)) (Z := z_k16_n07_000) (D := D_k16_n07_000) (t := plan_k16_n07_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n07_000 htracks
  exact hp.trans (price_k16_n07_000 hdet)

#print axioms rows_k16_n07_000

#print axioms normalized_k16_n07_000

#print axioms height_k16_n07_000

#print axioms evaluate_k16_n07_000

#print axioms chopped_k16_n07_000

#print axioms price_k16_n07_000

#print axioms sheet_k16_n07_000

def z_k16_n07_001 : intRows 7 := ![![22160,22230,22230,22230,22230,44460,44460],![22230,22230,22230,22230,22230,44425,44425],![22200,22200,22240,22240,22240,44440,44440],![22216,22216,22216,22244,22244,44432,44432],![22216,22216,22216,22216,22272,44432,44432],![22230,22230,22230,22230,22230,44390,44460],![22216,22216,22216,22216,22216,44432,44488]]

def a_k16_n07_001 : digs 7 := ![-1125000000000000,-1125000000000000,-1125000000000000,-1125000000000000,-1125000000000000,-1125000000000000,-1125000000000000]

def plan_k16_n07_001 : MidPlan 7 1 := (.node 0 5 .leaf .leaf)

theorem rows_k16_n07_001 : ∀ i, ∑ j, z_k16_n07_001 i j = 200000 := by
  decide +kernel

theorem normalized_k16_n07_001 : normalized (scaleRows 200000 z_k16_n07_001) :=
  normalized_of_rows (by decide) rows_k16_n07_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n07_001 : a_k16_n07_001 = fun i => ExtD.bitHeight 16 79565563775180979851117985791 5 0 200000 (z_k16_n07_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n07_001 : wideNumer (10^18) plan_k16_n07_001 200000 z_k16_n07_001 a_k16_n07_001 = some 1525106904440913877840008214437000000000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n07_001 : Chopped (scaleRows 200000 z_k16_n07_001) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 16 79565563775180979851117985791 5 0 200000 (z_k16_n07_001 i))) ((1525106904440913877840008214437000000000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 1200000000000000) := by
  rw [←height_k16_n07_001]
  exact run_wide (by decide) (by decide) evaluate_k16_n07_001

theorem price_k16_n07_001 (hdet : (fullMatrix (scaleRows 200000 z_k16_n07_001)).det = (430259200000000:ℤ) / (200000^7:ℤ)) :
    jac (scaleRows 200000 z_k16_n07_001) * (normVol 6 * ((1525106904440913877840008214437000000000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 1200000000000000)) ≤
      (1:ℝ) / 10^14 := by
  simpa only [Int.cast_ofNat, Nat.cast_one] using
    (parent_price (n := 6) (depth := 1) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000) (c := 1525106904440913877840008214437000000000000000000000000000000) (detZ := 430259200000000) (Z := z_k16_n07_001) (units := 1) (by decide) (by decide) (by decide) normalized_k16_n07_001 hdet (by decide +kernel))

theorem sheet_k16_n07_001 (hf : FiniteKK 16 6) {D_k16_n07_001 : Set (cube 6)} (hmeas : MeasurableSet D_k16_n07_001)
    (hasc : D_k16_n07_001 ⊆ ascending 6) (hgeom : ∀ x ∈ D_k16_n07_001, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents7_1 ∧ ExtD.rankAt (zeta 16) (finish x) 5 ∧ readsCut 16 (finish x) (ExtD.rankFlag 7 0))
    (hdet : (fullMatrix (scaleRows 200000 z_k16_n07_001)).det = (430259200000000:ℤ) / (200000^7:ℤ)) :
    sheet 16 (shell (scaleRows 200000 z_k16_n07_001) ∩ D_k16_n07_001) ≤ (1:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n07_001 200000 z_k16_n07_001 (fun i => ExtD.bitHeight 16 79565563775180979851117985791 5 0 200000 (z_k16_n07_001 i)) = some 1525106904440913877840008214437000000000000000000000000000000 := by
    rw [←height_k16_n07_001]
    exact evaluate_k16_n07_001
  have htracks : tracks 16 D_k16_n07_001 (scaleRows 200000 z_k16_n07_001) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 16 79565563775180979851117985791 5 0 200000 (z_k16_n07_001 i))) := by
    exact ExtD.family7_tracks (k := 16) (T := 79565563775180979851117985791) (q := 5) (r := 0)
      (P := ExtD.parents7_1) (d := 200000) (Z := z_k16_n07_001) (D := D_k16_n07_001)
      (by decide) (by decide) (by decide) ExtD.parents7_1_link
      (by decide) normalized_k16_n07_001 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 1525106904440913877840008214437000000000000000000000000000000) (A := fun i => ExtD.bitHeight 16 79565563775180979851117985791 5 0 200000 (z_k16_n07_001 i)) (Z := z_k16_n07_001) (D := D_k16_n07_001) (t := plan_k16_n07_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n07_001 htracks
  exact hp.trans (price_k16_n07_001 hdet)

#print axioms rows_k16_n07_001

#print axioms normalized_k16_n07_001

#print axioms height_k16_n07_001

#print axioms evaluate_k16_n07_001

#print axioms chopped_k16_n07_001

#print axioms price_k16_n07_001

#print axioms sheet_k16_n07_001

def z_k16_n07_002 : intRows 7 := ![![66480,66690,66690,66690,66690,133380,133380],![66690,66690,66690,66690,66690,133275,133275],![66600,66600,66720,66720,66720,133320,133320],![66648,66648,66648,66732,66732,133296,133296],![66648,66648,66648,66648,66816,133296,133296],![66620,66620,66620,66620,66760,133380,133380],![66648,66648,66648,66648,66648,133296,133464]]

def a_k16_n07_002 : digs 7 := ![-3375000000000000,-3375000000000000,-3375000000000000,-3375000000000000,-3375000000000000,-3375000000000000,-3375000000000000]

def plan_k16_n07_002 : MidPlan 7 1 := (.node 0 1 .leaf .leaf)

theorem rows_k16_n07_002 : ∀ i, ∑ j, z_k16_n07_002 i j = 600000 := by
  decide +kernel

theorem normalized_k16_n07_002 : normalized (scaleRows 600000 z_k16_n07_002) :=
  normalized_of_rows (by decide) rows_k16_n07_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n07_002 : a_k16_n07_002 = fun i => ExtD.bitHeight 16 79565563775180979851117985791 5 0 600000 (z_k16_n07_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n07_002 : wideNumer (10^18) plan_k16_n07_002 600000 z_k16_n07_002 a_k16_n07_002 = some 13729053141994428123262005163275000000000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n07_002 : Chopped (scaleRows 600000 z_k16_n07_002) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 16 79565563775180979851117985791 5 0 600000 (z_k16_n07_002 i))) ((13729053141994428123262005163275000000000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 3600000000000000) := by
  rw [←height_k16_n07_002]
  exact run_wide (by decide) (by decide) evaluate_k16_n07_002

theorem price_k16_n07_002 (hdet : (fullMatrix (scaleRows 600000 z_k16_n07_002)).det = (-627317913600000000:ℤ) / (600000^7:ℤ)) :
    jac (scaleRows 600000 z_k16_n07_002) * (normVol 6 * ((13729053141994428123262005163275000000000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 3600000000000000)) ≤
      (1:ℝ) / 10^14 := by
  simpa only [Int.cast_ofNat, Nat.cast_one] using
    (parent_price (n := 6) (depth := 1) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000) (c := 13729053141994428123262005163275000000000000000000000000000000) (detZ := -627317913600000000) (Z := z_k16_n07_002) (units := 1) (by decide) (by decide) (by decide) normalized_k16_n07_002 hdet (by decide +kernel))

theorem sheet_k16_n07_002 (hf : FiniteKK 16 6) {D_k16_n07_002 : Set (cube 6)} (hmeas : MeasurableSet D_k16_n07_002)
    (hasc : D_k16_n07_002 ⊆ ascending 6) (hgeom : ∀ x ∈ D_k16_n07_002, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents7_1 ∧ ExtD.rankAt (zeta 16) (finish x) 5 ∧ readsCut 16 (finish x) (ExtD.rankFlag 7 0))
    (hdet : (fullMatrix (scaleRows 600000 z_k16_n07_002)).det = (-627317913600000000:ℤ) / (600000^7:ℤ)) :
    sheet 16 (shell (scaleRows 600000 z_k16_n07_002) ∩ D_k16_n07_002) ≤ (1:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n07_002 600000 z_k16_n07_002 (fun i => ExtD.bitHeight 16 79565563775180979851117985791 5 0 600000 (z_k16_n07_002 i)) = some 13729053141994428123262005163275000000000000000000000000000000 := by
    rw [←height_k16_n07_002]
    exact evaluate_k16_n07_002
  have htracks : tracks 16 D_k16_n07_002 (scaleRows 600000 z_k16_n07_002) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 16 79565563775180979851117985791 5 0 600000 (z_k16_n07_002 i))) := by
    exact ExtD.family7_tracks (k := 16) (T := 79565563775180979851117985791) (q := 5) (r := 0)
      (P := ExtD.parents7_1) (d := 600000) (Z := z_k16_n07_002) (D := D_k16_n07_002)
      (by decide) (by decide) (by decide) ExtD.parents7_1_link
      (by decide) normalized_k16_n07_002 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 13729053141994428123262005163275000000000000000000000000000000) (A := fun i => ExtD.bitHeight 16 79565563775180979851117985791 5 0 600000 (z_k16_n07_002 i)) (Z := z_k16_n07_002) (D := D_k16_n07_002) (t := plan_k16_n07_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n07_002 htracks
  exact hp.trans (price_k16_n07_002 hdet)

#print axioms rows_k16_n07_002

#print axioms normalized_k16_n07_002

#print axioms height_k16_n07_002

#print axioms evaluate_k16_n07_002

#print axioms chopped_k16_n07_002

#print axioms price_k16_n07_002

#print axioms sheet_k16_n07_002

def z_k16_n07_003 : intRows 7 := ![![66480,66690,66690,66690,66690,133380,133380],![66690,66690,66690,66690,66690,133275,133275],![66600,66600,66720,66720,66720,133320,133320],![66648,66648,66648,66732,66732,133296,133296],![66620,66620,66620,66690,66690,133380,133380],![66620,66620,66620,66620,66760,133380,133380],![66648,66648,66648,66648,66648,133296,133464]]

def a_k16_n07_003 : digs 7 := ![-3375000000000000,-3375000000000000,-3375000000000000,-3375000000000000,-3375000000000000,-3375000000000000,-3375000000000000]

def plan_k16_n07_003 : MidPlan 7 1 := (.node 0 1 .leaf .leaf)

theorem rows_k16_n07_003 : ∀ i, ∑ j, z_k16_n07_003 i j = 600000 := by
  decide +kernel

theorem normalized_k16_n07_003 : normalized (scaleRows 600000 z_k16_n07_003) :=
  normalized_of_rows (by decide) rows_k16_n07_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n07_003 : a_k16_n07_003 = fun i => ExtD.bitHeight 16 79565563775180979851117985791 5 0 600000 (z_k16_n07_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n07_003 : wideNumer (10^18) plan_k16_n07_003 600000 z_k16_n07_003 a_k16_n07_003 = some 13731521125993854133476594140874000000000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n07_003 : Chopped (scaleRows 600000 z_k16_n07_003) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 16 79565563775180979851117985791 5 0 600000 (z_k16_n07_003 i))) ((13731521125993854133476594140874000000000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 3600000000000000) := by
  rw [←height_k16_n07_003]
  exact run_wide (by decide) (by decide) evaluate_k16_n07_003

theorem price_k16_n07_003 (hdet : (fullMatrix (scaleRows 600000 z_k16_n07_003)).det = (522764928000000000:ℤ) / (600000^7:ℤ)) :
    jac (scaleRows 600000 z_k16_n07_003) * (normVol 6 * ((13731521125993854133476594140874000000000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 3600000000000000)) ≤
      (1:ℝ) / 10^14 := by
  simpa only [Int.cast_ofNat, Nat.cast_one] using
    (parent_price (n := 6) (depth := 1) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000) (c := 13731521125993854133476594140874000000000000000000000000000000) (detZ := 522764928000000000) (Z := z_k16_n07_003) (units := 1) (by decide) (by decide) (by decide) normalized_k16_n07_003 hdet (by decide +kernel))

theorem sheet_k16_n07_003 (hf : FiniteKK 16 6) {D_k16_n07_003 : Set (cube 6)} (hmeas : MeasurableSet D_k16_n07_003)
    (hasc : D_k16_n07_003 ⊆ ascending 6) (hgeom : ∀ x ∈ D_k16_n07_003, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents7_1 ∧ ExtD.rankAt (zeta 16) (finish x) 5 ∧ readsCut 16 (finish x) (ExtD.rankFlag 7 0))
    (hdet : (fullMatrix (scaleRows 600000 z_k16_n07_003)).det = (522764928000000000:ℤ) / (600000^7:ℤ)) :
    sheet 16 (shell (scaleRows 600000 z_k16_n07_003) ∩ D_k16_n07_003) ≤ (1:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n07_003 600000 z_k16_n07_003 (fun i => ExtD.bitHeight 16 79565563775180979851117985791 5 0 600000 (z_k16_n07_003 i)) = some 13731521125993854133476594140874000000000000000000000000000000 := by
    rw [←height_k16_n07_003]
    exact evaluate_k16_n07_003
  have htracks : tracks 16 D_k16_n07_003 (scaleRows 600000 z_k16_n07_003) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 16 79565563775180979851117985791 5 0 600000 (z_k16_n07_003 i))) := by
    exact ExtD.family7_tracks (k := 16) (T := 79565563775180979851117985791) (q := 5) (r := 0)
      (P := ExtD.parents7_1) (d := 600000) (Z := z_k16_n07_003) (D := D_k16_n07_003)
      (by decide) (by decide) (by decide) ExtD.parents7_1_link
      (by decide) normalized_k16_n07_003 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 13731521125993854133476594140874000000000000000000000000000000) (A := fun i => ExtD.bitHeight 16 79565563775180979851117985791 5 0 600000 (z_k16_n07_003 i)) (Z := z_k16_n07_003) (D := D_k16_n07_003) (t := plan_k16_n07_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n07_003 htracks
  exact hp.trans (price_k16_n07_003 hdet)

#print axioms rows_k16_n07_003

#print axioms normalized_k16_n07_003

#print axioms height_k16_n07_003

#print axioms evaluate_k16_n07_003

#print axioms chopped_k16_n07_003

#print axioms price_k16_n07_003

#print axioms sheet_k16_n07_003

def z_k16_n07_004 : intRows 7 := ![![66480,66690,66690,66690,66690,133380,133380],![66690,66690,66690,66690,66690,133275,133275],![66600,66600,66720,66720,66720,133320,133320],![66585,66585,66690,66690,66690,133380,133380],![66620,66620,66620,66690,66690,133380,133380],![66620,66620,66620,66620,66760,133380,133380],![66648,66648,66648,66648,66648,133296,133464]]

def a_k16_n07_004 : digs 7 := ![-3375000000000000,-3375000000000000,-3375000000000000,-3375000000000000,-3375000000000000,-3375000000000000,-3375000000000000]

def plan_k16_n07_004 : MidPlan 7 1 := (.node 0 1 .leaf .leaf)

theorem rows_k16_n07_004 : ∀ i, ∑ j, z_k16_n07_004 i j = 600000 := by
  decide +kernel

theorem normalized_k16_n07_004 : normalized (scaleRows 600000 z_k16_n07_004) :=
  normalized_of_rows (by decide) rows_k16_n07_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n07_004 : a_k16_n07_004 = fun i => ExtD.bitHeight 16 79565563775180979851117985791 5 0 600000 (z_k16_n07_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n07_004 : wideNumer (10^18) plan_k16_n07_004 600000 z_k16_n07_004 a_k16_n07_004 = some 13733993840560711340282416466208000000000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n07_004 : Chopped (scaleRows 600000 z_k16_n07_004) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 16 79565563775180979851117985791 5 0 600000 (z_k16_n07_004 i))) ((13733993840560711340282416466208000000000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 3600000000000000) := by
  rw [←height_k16_n07_004]
  exact run_wide (by decide) (by decide) evaluate_k16_n07_004

theorem price_k16_n07_004 (hdet : (fullMatrix (scaleRows 600000 z_k16_n07_004)).det = (-326728080000000000:ℤ) / (600000^7:ℤ)) :
    jac (scaleRows 600000 z_k16_n07_004) * (normVol 6 * ((13733993840560711340282416466208000000000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 3600000000000000)) ≤
      (1:ℝ) / 10^14 := by
  simpa only [Int.cast_ofNat, Nat.cast_one] using
    (parent_price (n := 6) (depth := 1) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000) (c := 13733993840560711340282416466208000000000000000000000000000000) (detZ := -326728080000000000) (Z := z_k16_n07_004) (units := 1) (by decide) (by decide) (by decide) normalized_k16_n07_004 hdet (by decide +kernel))

theorem sheet_k16_n07_004 (hf : FiniteKK 16 6) {D_k16_n07_004 : Set (cube 6)} (hmeas : MeasurableSet D_k16_n07_004)
    (hasc : D_k16_n07_004 ⊆ ascending 6) (hgeom : ∀ x ∈ D_k16_n07_004, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents7_1 ∧ ExtD.rankAt (zeta 16) (finish x) 5 ∧ readsCut 16 (finish x) (ExtD.rankFlag 7 0))
    (hdet : (fullMatrix (scaleRows 600000 z_k16_n07_004)).det = (-326728080000000000:ℤ) / (600000^7:ℤ)) :
    sheet 16 (shell (scaleRows 600000 z_k16_n07_004) ∩ D_k16_n07_004) ≤ (1:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n07_004 600000 z_k16_n07_004 (fun i => ExtD.bitHeight 16 79565563775180979851117985791 5 0 600000 (z_k16_n07_004 i)) = some 13733993840560711340282416466208000000000000000000000000000000 := by
    rw [←height_k16_n07_004]
    exact evaluate_k16_n07_004
  have htracks : tracks 16 D_k16_n07_004 (scaleRows 600000 z_k16_n07_004) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 16 79565563775180979851117985791 5 0 600000 (z_k16_n07_004 i))) := by
    exact ExtD.family7_tracks (k := 16) (T := 79565563775180979851117985791) (q := 5) (r := 0)
      (P := ExtD.parents7_1) (d := 600000) (Z := z_k16_n07_004) (D := D_k16_n07_004)
      (by decide) (by decide) (by decide) ExtD.parents7_1_link
      (by decide) normalized_k16_n07_004 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 13733993840560711340282416466208000000000000000000000000000000) (A := fun i => ExtD.bitHeight 16 79565563775180979851117985791 5 0 600000 (z_k16_n07_004 i)) (Z := z_k16_n07_004) (D := D_k16_n07_004) (t := plan_k16_n07_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n07_004 htracks
  exact hp.trans (price_k16_n07_004 hdet)

#print axioms rows_k16_n07_004

#print axioms normalized_k16_n07_004

#print axioms height_k16_n07_004

#print axioms evaluate_k16_n07_004

#print axioms chopped_k16_n07_004

#print axioms price_k16_n07_004

#print axioms sheet_k16_n07_004

def z_k16_n07_005 : intRows 7 := ![![66480,66690,66690,66690,66690,133380,133380],![66690,66690,66690,66690,66690,133275,133275],![66648,66648,66648,66648,66648,133380,133380],![66585,66585,66690,66690,66690,133380,133380],![66620,66620,66620,66690,66690,133380,133380],![66620,66620,66620,66620,66760,133380,133380],![66648,66648,66648,66648,66648,133296,133464]]

def a_k16_n07_005 : digs 7 := ![-3375000000000000,-3375000000000000,-3375000000000000,-3375000000000000,-3375000000000000,-3375000000000000,-3375000000000000]

def plan_k16_n07_005 : MidPlan 7 1 := (.node 0 1 .leaf .leaf)

theorem rows_k16_n07_005 : ∀ i, ∑ j, z_k16_n07_005 i j = 600000 := by
  decide +kernel

theorem normalized_k16_n07_005 : normalized (scaleRows 600000 z_k16_n07_005) :=
  normalized_of_rows (by decide) rows_k16_n07_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n07_005 : a_k16_n07_005 = fun i => ExtD.bitHeight 16 79565563775180979851117985791 5 0 600000 (z_k16_n07_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n07_005 : wideNumer (10^18) plan_k16_n07_005 600000 z_k16_n07_005 a_k16_n07_005 = some 13735756228376839696244744782797000000000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n07_005 : Chopped (scaleRows 600000 z_k16_n07_005) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 16 79565563775180979851117985791 5 0 600000 (z_k16_n07_005 i))) ((13735756228376839696244744782797000000000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 3600000000000000) := by
  rw [←height_k16_n07_005]
  exact run_wide (by decide) (by decide) evaluate_k16_n07_005

theorem price_k16_n07_005 (hdet : (fullMatrix (scaleRows 600000 z_k16_n07_005)).det = (457419312000000000:ℤ) / (600000^7:ℤ)) :
    jac (scaleRows 600000 z_k16_n07_005) * (normVol 6 * ((13735756228376839696244744782797000000000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 3600000000000000)) ≤
      (1:ℝ) / 10^14 := by
  simpa only [Int.cast_ofNat, Nat.cast_one] using
    (parent_price (n := 6) (depth := 1) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000) (c := 13735756228376839696244744782797000000000000000000000000000000) (detZ := 457419312000000000) (Z := z_k16_n07_005) (units := 1) (by decide) (by decide) (by decide) normalized_k16_n07_005 hdet (by decide +kernel))

theorem sheet_k16_n07_005 (hf : FiniteKK 16 6) {D_k16_n07_005 : Set (cube 6)} (hmeas : MeasurableSet D_k16_n07_005)
    (hasc : D_k16_n07_005 ⊆ ascending 6) (hgeom : ∀ x ∈ D_k16_n07_005, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents7_1 ∧ ExtD.rankAt (zeta 16) (finish x) 5 ∧ readsCut 16 (finish x) (ExtD.rankFlag 7 0))
    (hdet : (fullMatrix (scaleRows 600000 z_k16_n07_005)).det = (457419312000000000:ℤ) / (600000^7:ℤ)) :
    sheet 16 (shell (scaleRows 600000 z_k16_n07_005) ∩ D_k16_n07_005) ≤ (1:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n07_005 600000 z_k16_n07_005 (fun i => ExtD.bitHeight 16 79565563775180979851117985791 5 0 600000 (z_k16_n07_005 i)) = some 13735756228376839696244744782797000000000000000000000000000000 := by
    rw [←height_k16_n07_005]
    exact evaluate_k16_n07_005
  have htracks : tracks 16 D_k16_n07_005 (scaleRows 600000 z_k16_n07_005) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 16 79565563775180979851117985791 5 0 600000 (z_k16_n07_005 i))) := by
    exact ExtD.family7_tracks (k := 16) (T := 79565563775180979851117985791) (q := 5) (r := 0)
      (P := ExtD.parents7_1) (d := 600000) (Z := z_k16_n07_005) (D := D_k16_n07_005)
      (by decide) (by decide) (by decide) ExtD.parents7_1_link
      (by decide) normalized_k16_n07_005 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 13735756228376839696244744782797000000000000000000000000000000) (A := fun i => ExtD.bitHeight 16 79565563775180979851117985791 5 0 600000 (z_k16_n07_005 i)) (Z := z_k16_n07_005) (D := D_k16_n07_005) (t := plan_k16_n07_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n07_005 htracks
  exact hp.trans (price_k16_n07_005 hdet)

#print axioms rows_k16_n07_005

#print axioms normalized_k16_n07_005

#print axioms height_k16_n07_005

#print axioms evaluate_k16_n07_005

#print axioms chopped_k16_n07_005

#print axioms price_k16_n07_005

#print axioms sheet_k16_n07_005

def z_k16_n07_006 : intRows 7 := ![![120000,120000,120000,120000,120000,120000,120000],![93072,124488,124488,124488,124488,124488,124488],![108780,108780,124488,124488,124488,124488,124488],![114016,114016,114016,124488,124488,124488,124488],![116634,116634,116634,116634,124488,124488,124488],![116634,116634,116634,116634,116634,128415,128415],![116634,116634,116634,116634,116634,116634,140196]]

def a_k16_n07_006 : digs 7 := ![-730800000000000,-730800000000000,-730800000000000,-730800000000000,-730800000000000,-730800000000000,-730800000000000]

def plan_k16_n07_006 : MidPlan 7 1 := (.node 1 6 .leaf .leaf)

theorem rows_k16_n07_006 : ∀ i, ∑ j, z_k16_n07_006 i j = 840000 := by
  decide +kernel

theorem normalized_k16_n07_006 : normalized (scaleRows 840000 z_k16_n07_006) :=
  normalized_of_rows (by decide) rows_k16_n07_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n07_006 : a_k16_n07_006 = fun i => ExtD.bitHeight 16 5214401853277568295361350912147455 7 0 840000 (z_k16_n07_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n07_006 : wideNumer (10^18) plan_k16_n07_006 840000 z_k16_n07_006 a_k16_n07_006 = some 447682788296820299379645183468355061760000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n07_006 : Chopped (scaleRows 840000 z_k16_n07_006) (scaleVec 5040000000000000 (fun i => ExtD.bitHeight 16 5214401853277568295361350912147455 7 0 840000 (z_k16_n07_006 i))) ((447682788296820299379645183468355061760000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 5040000000000000) := by
  rw [←height_k16_n07_006]
  exact run_wide (by decide) (by decide) evaluate_k16_n07_006

theorem price_k16_n07_006 (hdet : (fullMatrix (scaleRows 840000 z_k16_n07_006)).det = (1351972522309185697734696960000:ℤ) / (840000^7:ℤ)) :
    jac (scaleRows 840000 z_k16_n07_006) * (normVol 6 * ((447682788296820299379645183468355061760000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 5040000000000000)) ≤
      (2781437:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n07_006 hdet (by decide +kernel)

theorem sheet_k16_n07_006 (hf : FiniteKK 16 6) {D_k16_n07_006 : Set (cube 6)} (hmeas : MeasurableSet D_k16_n07_006)
    (hasc : D_k16_n07_006 ⊆ ascending 6) (hgeom : ∀ x ∈ D_k16_n07_006, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents7_2 ∧ ExtD.rankAt (zeta 16) (finish x) 7 ∧ readsCut 16 (finish x) (ExtD.rankFlag 7 0))
    (hdet : (fullMatrix (scaleRows 840000 z_k16_n07_006)).det = (1351972522309185697734696960000:ℤ) / (840000^7:ℤ)) :
    sheet 16 (shell (scaleRows 840000 z_k16_n07_006) ∩ D_k16_n07_006) ≤ (2781437:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n07_006 840000 z_k16_n07_006 (fun i => ExtD.bitHeight 16 5214401853277568295361350912147455 7 0 840000 (z_k16_n07_006 i)) = some 447682788296820299379645183468355061760000000000000000000000 := by
    rw [←height_k16_n07_006]
    exact evaluate_k16_n07_006
  have htracks : tracks 16 D_k16_n07_006 (scaleRows 840000 z_k16_n07_006) (scaleVec 5040000000000000 (fun i => ExtD.bitHeight 16 5214401853277568295361350912147455 7 0 840000 (z_k16_n07_006 i))) := by
    exact ExtD.family7_tracks (k := 16) (T := 5214401853277568295361350912147455) (q := 7) (r := 0)
      (P := ExtD.parents7_2) (d := 840000) (Z := z_k16_n07_006) (D := D_k16_n07_006)
      (by decide) (by decide) (by decide) ExtD.parents7_2_link
      (by decide) normalized_k16_n07_006 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 840000) (e := 5040000000000000)
    (c := 447682788296820299379645183468355061760000000000000000000000) (A := fun i => ExtD.bitHeight 16 5214401853277568295361350912147455 7 0 840000 (z_k16_n07_006 i)) (Z := z_k16_n07_006) (D := D_k16_n07_006) (t := plan_k16_n07_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n07_006 htracks
  exact hp.trans (price_k16_n07_006 hdet)

#print axioms rows_k16_n07_006

#print axioms normalized_k16_n07_006

#print axioms height_k16_n07_006

#print axioms evaluate_k16_n07_006

#print axioms chopped_k16_n07_006

#print axioms price_k16_n07_006

#print axioms sheet_k16_n07_006

set_option maxRecDepth 16384 in
theorem units_k16_n07 : (1+1+1+1+1+1+2781437) = rate 16 5 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k16_n07
    (hdet_k16_n07_000 : (fullMatrix (scaleRows 600000 z_k16_n07_000)).det = (1568294784000000000:ℤ) / (600000^7:ℤ))
    (hdet_k16_n07_001 : (fullMatrix (scaleRows 200000 z_k16_n07_001)).det = (430259200000000:ℤ) / (200000^7:ℤ))
    (hdet_k16_n07_002 : (fullMatrix (scaleRows 600000 z_k16_n07_002)).det = (-627317913600000000:ℤ) / (600000^7:ℤ))
    (hdet_k16_n07_003 : (fullMatrix (scaleRows 600000 z_k16_n07_003)).det = (522764928000000000:ℤ) / (600000^7:ℤ))
    (hdet_k16_n07_004 : (fullMatrix (scaleRows 600000 z_k16_n07_004)).det = (-326728080000000000:ℤ) / (600000^7:ℤ))
    (hdet_k16_n07_005 : (fullMatrix (scaleRows 600000 z_k16_n07_005)).det = (457419312000000000:ℤ) / (600000^7:ℤ))
    (hdet_k16_n07_006 : (fullMatrix (scaleRows 840000 z_k16_n07_006)).det = (1351972522309185697734696960000:ℤ) / (840000^7:ℤ)) :
    (jac (scaleRows 600000 z_k16_n07_000) * (normVol 6 * ((93400502202949288857659666057589668928000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 3600000000000000))+jac (scaleRows 200000 z_k16_n07_001) * (normVol 6 * ((1525106904440913877840008214437000000000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 1200000000000000))+jac (scaleRows 600000 z_k16_n07_002) * (normVol 6 * ((13729053141994428123262005163275000000000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k16_n07_003) * (normVol 6 * ((13731521125993854133476594140874000000000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k16_n07_004) * (normVol 6 * ((13733993840560711340282416466208000000000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k16_n07_005) * (normVol 6 * ((13735756228376839696244744782797000000000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 3600000000000000))+jac (scaleRows 840000 z_k16_n07_006) * (normVol 6 * ((447682788296820299379645183468355061760000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 5040000000000000))) ≤ (rate 16 5:ℝ) / 10^14 := by
  calc
    _ ≤ ((1:ℝ) / 10^14+(1:ℝ) / 10^14+(1:ℝ) / 10^14+(1:ℝ) / 10^14+(1:ℝ) / 10^14+(1:ℝ) / 10^14+(2781437:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k16_n07_000 hdet_k16_n07_000) (price_k16_n07_001 hdet_k16_n07_001)) (price_k16_n07_002 hdet_k16_n07_002)) (price_k16_n07_003 hdet_k16_n07_003)) (price_k16_n07_004 hdet_k16_n07_004)) (price_k16_n07_005 hdet_k16_n07_005)) (price_k16_n07_006 hdet_k16_n07_006)
    _ = _ := by rw [←units_k16_n07]; simp only [Nat.cast_one, Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k16_n07

#print axioms price_group_k16_n07

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k16_n07
    (hf : FiniteKK 16 6)
    {D_k16_n07_000 : Set (cube 6)}
    (hmeas_k16_n07_000 : MeasurableSet D_k16_n07_000)
    (hasc_k16_n07_000 : D_k16_n07_000 ⊆ ascending 6)
    (hgeom_k16_n07_000 : ∀ x ∈ D_k16_n07_000, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents7_0 ∧ ExtD.rankAt (zeta 16) (finish x) 6 ∧ readsCut 16 (finish x) (ExtD.rankFlag 7 0))
    (hdet_k16_n07_000 : (fullMatrix (scaleRows 600000 z_k16_n07_000)).det = (1568294784000000000:ℤ) / (600000^7:ℤ))
    {D_k16_n07_001 : Set (cube 6)}
    (hmeas_k16_n07_001 : MeasurableSet D_k16_n07_001)
    (hasc_k16_n07_001 : D_k16_n07_001 ⊆ ascending 6)
    (hgeom_k16_n07_001 : ∀ x ∈ D_k16_n07_001, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents7_1 ∧ ExtD.rankAt (zeta 16) (finish x) 5 ∧ readsCut 16 (finish x) (ExtD.rankFlag 7 0))
    (hdet_k16_n07_001 : (fullMatrix (scaleRows 200000 z_k16_n07_001)).det = (430259200000000:ℤ) / (200000^7:ℤ))
    {D_k16_n07_002 : Set (cube 6)}
    (hmeas_k16_n07_002 : MeasurableSet D_k16_n07_002)
    (hasc_k16_n07_002 : D_k16_n07_002 ⊆ ascending 6)
    (hgeom_k16_n07_002 : ∀ x ∈ D_k16_n07_002, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents7_1 ∧ ExtD.rankAt (zeta 16) (finish x) 5 ∧ readsCut 16 (finish x) (ExtD.rankFlag 7 0))
    (hdet_k16_n07_002 : (fullMatrix (scaleRows 600000 z_k16_n07_002)).det = (-627317913600000000:ℤ) / (600000^7:ℤ))
    {D_k16_n07_003 : Set (cube 6)}
    (hmeas_k16_n07_003 : MeasurableSet D_k16_n07_003)
    (hasc_k16_n07_003 : D_k16_n07_003 ⊆ ascending 6)
    (hgeom_k16_n07_003 : ∀ x ∈ D_k16_n07_003, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents7_1 ∧ ExtD.rankAt (zeta 16) (finish x) 5 ∧ readsCut 16 (finish x) (ExtD.rankFlag 7 0))
    (hdet_k16_n07_003 : (fullMatrix (scaleRows 600000 z_k16_n07_003)).det = (522764928000000000:ℤ) / (600000^7:ℤ))
    {D_k16_n07_004 : Set (cube 6)}
    (hmeas_k16_n07_004 : MeasurableSet D_k16_n07_004)
    (hasc_k16_n07_004 : D_k16_n07_004 ⊆ ascending 6)
    (hgeom_k16_n07_004 : ∀ x ∈ D_k16_n07_004, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents7_1 ∧ ExtD.rankAt (zeta 16) (finish x) 5 ∧ readsCut 16 (finish x) (ExtD.rankFlag 7 0))
    (hdet_k16_n07_004 : (fullMatrix (scaleRows 600000 z_k16_n07_004)).det = (-326728080000000000:ℤ) / (600000^7:ℤ))
    {D_k16_n07_005 : Set (cube 6)}
    (hmeas_k16_n07_005 : MeasurableSet D_k16_n07_005)
    (hasc_k16_n07_005 : D_k16_n07_005 ⊆ ascending 6)
    (hgeom_k16_n07_005 : ∀ x ∈ D_k16_n07_005, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents7_1 ∧ ExtD.rankAt (zeta 16) (finish x) 5 ∧ readsCut 16 (finish x) (ExtD.rankFlag 7 0))
    (hdet_k16_n07_005 : (fullMatrix (scaleRows 600000 z_k16_n07_005)).det = (457419312000000000:ℤ) / (600000^7:ℤ))
    {D_k16_n07_006 : Set (cube 6)}
    (hmeas_k16_n07_006 : MeasurableSet D_k16_n07_006)
    (hasc_k16_n07_006 : D_k16_n07_006 ⊆ ascending 6)
    (hgeom_k16_n07_006 : ∀ x ∈ D_k16_n07_006, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents7_2 ∧ ExtD.rankAt (zeta 16) (finish x) 7 ∧ readsCut 16 (finish x) (ExtD.rankFlag 7 0))
    (hdet_k16_n07_006 : (fullMatrix (scaleRows 840000 z_k16_n07_006)).det = (1351972522309185697734696960000:ℤ) / (840000^7:ℤ)) :
    (sheet 16 (shell (scaleRows 600000 z_k16_n07_000) ∩ D_k16_n07_000)+sheet 16 (shell (scaleRows 200000 z_k16_n07_001) ∩ D_k16_n07_001)+sheet 16 (shell (scaleRows 600000 z_k16_n07_002) ∩ D_k16_n07_002)+sheet 16 (shell (scaleRows 600000 z_k16_n07_003) ∩ D_k16_n07_003)+sheet 16 (shell (scaleRows 600000 z_k16_n07_004) ∩ D_k16_n07_004)+sheet 16 (shell (scaleRows 600000 z_k16_n07_005) ∩ D_k16_n07_005)+sheet 16 (shell (scaleRows 840000 z_k16_n07_006) ∩ D_k16_n07_006)) ≤ (rate 16 5:ℝ) / 10^14 := by
  calc
    _ ≤ ((1:ℝ) / 10^14+(1:ℝ) / 10^14+(1:ℝ) / 10^14+(1:ℝ) / 10^14+(1:ℝ) / 10^14+(1:ℝ) / 10^14+(2781437:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k16_n07_000 hf hmeas_k16_n07_000 hasc_k16_n07_000 hgeom_k16_n07_000 hdet_k16_n07_000) (sheet_k16_n07_001 hf hmeas_k16_n07_001 hasc_k16_n07_001 hgeom_k16_n07_001 hdet_k16_n07_001)) (sheet_k16_n07_002 hf hmeas_k16_n07_002 hasc_k16_n07_002 hgeom_k16_n07_002 hdet_k16_n07_002)) (sheet_k16_n07_003 hf hmeas_k16_n07_003 hasc_k16_n07_003 hgeom_k16_n07_003 hdet_k16_n07_003)) (sheet_k16_n07_004 hf hmeas_k16_n07_004 hasc_k16_n07_004 hgeom_k16_n07_004 hdet_k16_n07_004)) (sheet_k16_n07_005 hf hmeas_k16_n07_005 hasc_k16_n07_005 hgeom_k16_n07_005 hdet_k16_n07_005)) (sheet_k16_n07_006 hf hmeas_k16_n07_006 hasc_k16_n07_006 hgeom_k16_n07_006 hdet_k16_n07_006)
    _ = _ := by rw [←units_k16_n07]; simp only [Nat.cast_one, Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k16_n07

end
end PrimeGap37.ExtM

import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k17_n06_000 : intRows 6 := ![![336435,336435,336435,336435,336435,1317825],![308520,336435,336435,336435,336435,1345740],![308520,308520,345740,345740,345740,1345740],![308520,308520,308520,364350,364350,1345740],![308520,308520,308520,308520,420180,1345740],![330852,330852,330852,330852,330852,1345740]]

def a_k17_n06_000 : digs 6 := ![-403879500000000,297903600000000,297903600000000,297903600000000,297903600000000,297903600000000]

def plan_k17_n06_000 : MidPlan 6 2 := (.node 0 4 (.node 4 5 .leaf .leaf) (.node 0 3 .leaf .leaf))

theorem rows_k17_n06_000 : ∀ i, ∑ j, z_k17_n06_000 i j = 3000000 := by
  decide +kernel

theorem normalized_k17_n06_000 : normalized (scaleRows 3000000 z_k17_n06_000) :=
  normalized_of_rows (by decide) rows_k17_n06_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n06_000 : a_k17_n06_000 = fun i => ExtD.bitHeight 17 6442450943 5 0 3000000 (z_k17_n06_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n06_000 : wideNumer (10^18) plan_k17_n06_000 3000000 z_k17_n06_000 a_k17_n06_000 = some 31373710880122019192889588738905750480873280000000000000000 := by
  decide +kernel

theorem chopped_k17_n06_000 : Chopped (scaleRows 3000000 z_k17_n06_000) (scaleVec 18000000000000000 (fun i => ExtD.bitHeight 17 6442450943 5 0 3000000 (z_k17_n06_000 i))) ((31373710880122019192889588738905750480873280000000000000000:ℝ) / treeDenom 6 2 (10^18) 18000000000000000) := by
  rw [←height_k17_n06_000]
  exact run_wide (by decide) (by decide) evaluate_k17_n06_000

theorem price_k17_n06_000 (hdet : (fullMatrix (scaleRows 3000000 z_k17_n06_000)).det = (108484610717207362860000000000:ℤ) / (3000000^6:ℤ)) :
    jac (scaleRows 3000000 z_k17_n06_000) * (normVol 5 * ((31373710880122019192889588738905750480873280000000000000000:ℝ) / treeDenom 6 2 (10^18) 18000000000000000)) ≤
      (558421:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n06_000 hdet (by decide +kernel)

theorem sheet_k17_n06_000 (hf : FiniteKK 17 5) {D_k17_n06_000 : Set (cube 5)} (hmeas : MeasurableSet D_k17_n06_000)
    (hasc : D_k17_n06_000 ⊆ ascending 5) (hgeom : ∀ x ∈ D_k17_n06_000, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents6_0 ∧ ExtD.rankAt (zeta 17) (finish x) 5 ∧ readsCut 17 (finish x) (ExtD.rankFlag 6 0))
    (hdet : (fullMatrix (scaleRows 3000000 z_k17_n06_000)).det = (108484610717207362860000000000:ℤ) / (3000000^6:ℤ)) :
    sheet 17 (shell (scaleRows 3000000 z_k17_n06_000) ∩ D_k17_n06_000) ≤ (558421:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n06_000 3000000 z_k17_n06_000 (fun i => ExtD.bitHeight 17 6442450943 5 0 3000000 (z_k17_n06_000 i)) = some 31373710880122019192889588738905750480873280000000000000000 := by
    rw [←height_k17_n06_000]
    exact evaluate_k17_n06_000
  have htracks : tracks 17 D_k17_n06_000 (scaleRows 3000000 z_k17_n06_000) (scaleVec 18000000000000000 (fun i => ExtD.bitHeight 17 6442450943 5 0 3000000 (z_k17_n06_000 i))) := by
    exact ExtD.family6_tracks (k := 17) (T := 6442450943) (q := 5) (r := 0)
      (P := ExtD.parents6_0) (d := 3000000) (Z := z_k17_n06_000) (D := D_k17_n06_000)
      (by decide) (by decide) (by decide) ExtD.parents6_0_link
      (by decide) normalized_k17_n06_000 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 3000000) (e := 18000000000000000)
    (c := 31373710880122019192889588738905750480873280000000000000000) (A := fun i => ExtD.bitHeight 17 6442450943 5 0 3000000 (z_k17_n06_000 i)) (Z := z_k17_n06_000) (D := D_k17_n06_000) (t := plan_k17_n06_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n06_000 htracks
  exact hp.trans (price_k17_n06_000 hdet)

#print axioms rows_k17_n06_000

#print axioms normalized_k17_n06_000

#print axioms height_k17_n06_000

#print axioms evaluate_k17_n06_000

#print axioms chopped_k17_n06_000

#print axioms price_k17_n06_000

#print axioms sheet_k17_n06_000

def z_k17_n06_001 : intRows 6 := ![![308520,308520,308520,308520,728700,1037220],![336435,336435,336435,336435,672870,981390],![308520,345740,345740,345740,654260,1000000],![336435,336435,336435,336435,644955,1009305],![327130,327130,345740,345740,654260,1000000],![330852,330852,330852,353184,661704,992556]]

def a_k17_n06_001 : digs 6 := ![-12897903600000000,-11494337400000000,-12897903600000000,-13599686700000000,-12897903600000000,-12336477120000000]

def plan_k17_n06_001 : MidPlan 6 2 := (.node 0 2 (.node 0 3 .leaf .leaf) (.node 0 3 .leaf .leaf))

theorem rows_k17_n06_001 : ∀ i, ∑ j, z_k17_n06_001 i j = 3000000 := by
  decide +kernel

theorem normalized_k17_n06_001 : normalized (scaleRows 3000000 z_k17_n06_001) :=
  normalized_of_rows (by decide) rows_k17_n06_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n06_001 : a_k17_n06_001 = fun i => ExtD.bitHeight 17 1198690140159 4 0 3000000 (z_k17_n06_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n06_001 : wideNumer (10^18) plan_k17_n06_001 3000000 z_k17_n06_001 a_k17_n06_001 = some 77866579092629880319877433543476602440874872777600000000000000 := by
  decide +kernel

theorem chopped_k17_n06_001 : Chopped (scaleRows 3000000 z_k17_n06_001) (scaleVec 18000000000000000 (fun i => ExtD.bitHeight 17 1198690140159 4 0 3000000 (z_k17_n06_001 i))) ((77866579092629880319877433543476602440874872777600000000000000:ℝ) / treeDenom 6 2 (10^18) 18000000000000000) := by
  rw [←height_k17_n06_001]
  exact run_wide (by decide) (by decide) evaluate_k17_n06_001

theorem price_k17_n06_001 (hdet : (fullMatrix (scaleRows 3000000 z_k17_n06_001)).det = (36161536905735787620000000000:ℤ) / (3000000^6:ℤ)) :
    jac (scaleRows 3000000 z_k17_n06_001) * (normVol 5 * ((77866579092629880319877433543476602440874872777600000000000000:ℝ) / treeDenom 6 2 (10^18) 18000000000000000)) ≤
      (461981878:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n06_001 hdet (by decide +kernel)

theorem sheet_k17_n06_001 (hf : FiniteKK 17 5) {D_k17_n06_001 : Set (cube 5)} (hmeas : MeasurableSet D_k17_n06_001)
    (hasc : D_k17_n06_001 ⊆ ascending 5) (hgeom : ∀ x ∈ D_k17_n06_001, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents6_1 ∧ ExtD.rankAt (zeta 17) (finish x) 4 ∧ readsCut 17 (finish x) (ExtD.rankFlag 6 0))
    (hdet : (fullMatrix (scaleRows 3000000 z_k17_n06_001)).det = (36161536905735787620000000000:ℤ) / (3000000^6:ℤ)) :
    sheet 17 (shell (scaleRows 3000000 z_k17_n06_001) ∩ D_k17_n06_001) ≤ (461981878:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n06_001 3000000 z_k17_n06_001 (fun i => ExtD.bitHeight 17 1198690140159 4 0 3000000 (z_k17_n06_001 i)) = some 77866579092629880319877433543476602440874872777600000000000000 := by
    rw [←height_k17_n06_001]
    exact evaluate_k17_n06_001
  have htracks : tracks 17 D_k17_n06_001 (scaleRows 3000000 z_k17_n06_001) (scaleVec 18000000000000000 (fun i => ExtD.bitHeight 17 1198690140159 4 0 3000000 (z_k17_n06_001 i))) := by
    exact ExtD.family6_tracks (k := 17) (T := 1198690140159) (q := 4) (r := 0)
      (P := ExtD.parents6_1) (d := 3000000) (Z := z_k17_n06_001) (D := D_k17_n06_001)
      (by decide) (by decide) (by decide) ExtD.parents6_1_link
      (by decide) normalized_k17_n06_001 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 3000000) (e := 18000000000000000)
    (c := 77866579092629880319877433543476602440874872777600000000000000) (A := fun i => ExtD.bitHeight 17 1198690140159 4 0 3000000 (z_k17_n06_001 i)) (Z := z_k17_n06_001) (D := D_k17_n06_001) (t := plan_k17_n06_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n06_001 htracks
  exact hp.trans (price_k17_n06_001 hdet)

#print axioms rows_k17_n06_001

#print axioms normalized_k17_n06_001

#print axioms height_k17_n06_001

#print axioms evaluate_k17_n06_001

#print axioms chopped_k17_n06_001

#print axioms price_k17_n06_001

#print axioms sheet_k17_n06_001

def z_k17_n06_002 : intRows 6 := ![![27571,27571,27571,27571,34574,55142],![27718,27718,27718,27718,34280,54848],![27130,27718,27718,27718,34280,55436],![27571,27571,27571,27571,34280,55436],![27424,27424,27718,27718,34280,55436],![27424,27424,27424,28012,34280,55436]]

def a_k17_n06_002 : digs 6 := ![-1906409640000000,-1884236160000000,-1928583120000000,-1928583120000000,-1928583120000000,-1928583120000000]

def plan_k17_n06_002 : MidPlan 6 2 := (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 5 .leaf .leaf))

theorem rows_k17_n06_002 : ∀ i, ∑ j, z_k17_n06_002 i j = 200000 := by
  decide +kernel

theorem normalized_k17_n06_002 : normalized (scaleRows 200000 z_k17_n06_002) :=
  normalized_of_rows (by decide) rows_k17_n06_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n06_002 : a_k17_n06_002 = fun i => ExtD.bitHeight 17 282673666818047 4 0 200000 (z_k17_n06_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n06_002 : wideNumer (10^18) plan_k17_n06_002 200000 z_k17_n06_002 a_k17_n06_002 = some 1149461598935550258870346841951543873370530918400000000000000 := by
  decide +kernel

theorem chopped_k17_n06_002 : Chopped (scaleRows 200000 z_k17_n06_002) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 17 282673666818047 4 0 200000 (z_k17_n06_002 i))) ((1149461598935550258870346841951543873370530918400000000000000:ℝ) / treeDenom 6 2 (10^18) 1200000000000000) := by
  rw [←height_k17_n06_002]
  exact run_wide (by decide) (by decide) evaluate_k17_n06_002

theorem price_k17_n06_002 (hdet : (fullMatrix (scaleRows 200000 z_k17_n06_002)).det = (878611014489600000:ℤ) / (200000^6:ℤ)) :
    jac (scaleRows 200000 z_k17_n06_002) * (normVol 5 * ((1149461598935550258870346841951543873370530918400000000000000:ℝ) / treeDenom 6 2 (10^18) 1200000000000000)) ≤
      (424667:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n06_002 hdet (by decide +kernel)

theorem sheet_k17_n06_002 (hf : FiniteKK 17 5) {D_k17_n06_002 : Set (cube 5)} (hmeas : MeasurableSet D_k17_n06_002)
    (hasc : D_k17_n06_002 ⊆ ascending 5) (hgeom : ∀ x ∈ D_k17_n06_002, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents6_2 ∧ ExtD.rankAt (zeta 17) (finish x) 4 ∧ readsCut 17 (finish x) (ExtD.rankFlag 6 0))
    (hdet : (fullMatrix (scaleRows 200000 z_k17_n06_002)).det = (878611014489600000:ℤ) / (200000^6:ℤ)) :
    sheet 17 (shell (scaleRows 200000 z_k17_n06_002) ∩ D_k17_n06_002) ≤ (424667:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n06_002 200000 z_k17_n06_002 (fun i => ExtD.bitHeight 17 282673666818047 4 0 200000 (z_k17_n06_002 i)) = some 1149461598935550258870346841951543873370530918400000000000000 := by
    rw [←height_k17_n06_002]
    exact evaluate_k17_n06_002
  have htracks : tracks 17 D_k17_n06_002 (scaleRows 200000 z_k17_n06_002) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 17 282673666818047 4 0 200000 (z_k17_n06_002 i))) := by
    exact ExtD.family6_tracks (k := 17) (T := 282673666818047) (q := 4) (r := 0)
      (P := ExtD.parents6_2) (d := 200000) (Z := z_k17_n06_002) (D := D_k17_n06_002)
      (by decide) (by decide) (by decide) ExtD.parents6_2_link
      (by decide) normalized_k17_n06_002 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 1149461598935550258870346841951543873370530918400000000000000) (A := fun i => ExtD.bitHeight 17 282673666818047 4 0 200000 (z_k17_n06_002 i)) (Z := z_k17_n06_002) (D := D_k17_n06_002) (t := plan_k17_n06_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n06_002 htracks
  exact hp.trans (price_k17_n06_002 hdet)

#print axioms rows_k17_n06_002

#print axioms normalized_k17_n06_002

#print axioms height_k17_n06_002

#print axioms evaluate_k17_n06_002

#print axioms chopped_k17_n06_002

#print axioms price_k17_n06_002

#print axioms sheet_k17_n06_002

def z_k17_n06_003 : intRows 6 := ![![448580,448580,448580,448580,448580,757100],![308520,448580,448580,448580,448580,897160],![413565,413565,413565,413565,413565,932175],![378550,378550,448580,448580,448580,897160],![392556,392556,392556,476592,476592,869148],![411360,411360,411360,420180,514200,831540]]

def a_k17_n06_003 : digs 6 := ![-23314482000000000,-33877807200000000,-36518638500000000,-33877807200000000,-31765142160000000,-28928746800000000]

def plan_k17_n06_003 : MidPlan 6 2 := (.node 0 1 (.node 1 5 .leaf .leaf) (.node 0 2 .leaf .leaf))

theorem rows_k17_n06_003 : ∀ i, ∑ j, z_k17_n06_003 i j = 3000000 := by
  decide +kernel

theorem normalized_k17_n06_003 : normalized (scaleRows 3000000 z_k17_n06_003) :=
  normalized_of_rows (by decide) rows_k17_n06_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n06_003 : a_k17_n06_003 = fun i => ExtD.bitHeight 17 282673666818047 5 0 3000000 (z_k17_n06_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n06_003 : wideNumer (10^18) plan_k17_n06_003 3000000 z_k17_n06_003 a_k17_n06_003 = some 321444203149408580026018279556971558151596863168000000000000000 := by
  decide +kernel

theorem chopped_k17_n06_003 : Chopped (scaleRows 3000000 z_k17_n06_003) (scaleVec 18000000000000000 (fun i => ExtD.bitHeight 17 282673666818047 5 0 3000000 (z_k17_n06_003 i))) ((321444203149408580026018279556971558151596863168000000000000000:ℝ) / treeDenom 6 2 (10^18) 18000000000000000) := by
  rw [←height_k17_n06_003]
  exact run_wide (by decide) (by decide) evaluate_k17_n06_003

theorem price_k17_n06_003 (hdet : (fullMatrix (scaleRows 3000000 z_k17_n06_003)).det = (-8140653186048242482320000000000:ℤ) / (3000000^6:ℤ)) :
    jac (scaleRows 3000000 z_k17_n06_003) * (normVol 5 * ((321444203149408580026018279556971558151596863168000000000000000:ℝ) / treeDenom 6 2 (10^18) 18000000000000000)) ≤
      (429330572212:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n06_003 hdet (by decide +kernel)

theorem sheet_k17_n06_003 (hf : FiniteKK 17 5) {D_k17_n06_003 : Set (cube 5)} (hmeas : MeasurableSet D_k17_n06_003)
    (hasc : D_k17_n06_003 ⊆ ascending 5) (hgeom : ∀ x ∈ D_k17_n06_003, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents6_2 ∧ ExtD.rankAt (zeta 17) (finish x) 5 ∧ readsCut 17 (finish x) (ExtD.rankFlag 6 0))
    (hdet : (fullMatrix (scaleRows 3000000 z_k17_n06_003)).det = (-8140653186048242482320000000000:ℤ) / (3000000^6:ℤ)) :
    sheet 17 (shell (scaleRows 3000000 z_k17_n06_003) ∩ D_k17_n06_003) ≤ (429330572212:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n06_003 3000000 z_k17_n06_003 (fun i => ExtD.bitHeight 17 282673666818047 5 0 3000000 (z_k17_n06_003 i)) = some 321444203149408580026018279556971558151596863168000000000000000 := by
    rw [←height_k17_n06_003]
    exact evaluate_k17_n06_003
  have htracks : tracks 17 D_k17_n06_003 (scaleRows 3000000 z_k17_n06_003) (scaleVec 18000000000000000 (fun i => ExtD.bitHeight 17 282673666818047 5 0 3000000 (z_k17_n06_003 i))) := by
    exact ExtD.family6_tracks (k := 17) (T := 282673666818047) (q := 5) (r := 0)
      (P := ExtD.parents6_2) (d := 3000000) (Z := z_k17_n06_003) (D := D_k17_n06_003)
      (by decide) (by decide) (by decide) ExtD.parents6_2_link
      (by decide) normalized_k17_n06_003 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 3000000) (e := 18000000000000000)
    (c := 321444203149408580026018279556971558151596863168000000000000000) (A := fun i => ExtD.bitHeight 17 282673666818047 5 0 3000000 (z_k17_n06_003 i)) (Z := z_k17_n06_003) (D := D_k17_n06_003) (t := plan_k17_n06_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n06_003 htracks
  exact hp.trans (price_k17_n06_003 hdet)

#print axioms rows_k17_n06_003

#print axioms normalized_k17_n06_003

#print axioms height_k17_n06_003

#print axioms evaluate_k17_n06_003

#print axioms chopped_k17_n06_003

#print axioms price_k17_n06_003

#print axioms sheet_k17_n06_003

def z_k17_n06_004 : intRows 6 := ![![89716,89716,89716,89716,89716,151420],![61704,89716,89716,89716,89716,179432],![82713,82713,82713,82713,82713,186435],![75710,75710,89716,89716,89716,179432],![82272,82272,83154,83154,102840,166308],![82272,82272,82272,84036,102840,166308]]

def a_k17_n06_004 : digs 6 := ![-4662896400000000,-6775561440000000,-7303727700000000,-6775561440000000,-5785749360000000,-5785749360000000]

def plan_k17_n06_004 : MidPlan 6 2 := (.node 0 1 (.node 1 5 .leaf .leaf) (.node 0 2 .leaf .leaf))

theorem rows_k17_n06_004 : ∀ i, ∑ j, z_k17_n06_004 i j = 600000 := by
  decide +kernel

theorem normalized_k17_n06_004 : normalized (scaleRows 600000 z_k17_n06_004) :=
  normalized_of_rows (by decide) rows_k17_n06_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n06_004 : a_k17_n06_004 = fun i => ExtD.bitHeight 17 282673666818047 5 0 600000 (z_k17_n06_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n06_004 : wideNumer (10^18) plan_k17_n06_004 600000 z_k17_n06_004 a_k17_n06_004 = some 12382876867001660185856359840658171685613719129600000000000000 := by
  decide +kernel

theorem chopped_k17_n06_004 : Chopped (scaleRows 600000 z_k17_n06_004) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 17 282673666818047 5 0 600000 (z_k17_n06_004 i))) ((12382876867001660185856359840658171685613719129600000000000000:ℝ) / treeDenom 6 2 (10^18) 3600000000000000) := by
  rw [←height_k17_n06_004]
  exact run_wide (by decide) (by decide) evaluate_k17_n06_004

theorem price_k17_n06_004 (hdet : (fullMatrix (scaleRows 600000 z_k17_n06_004)).det = (57246597350569251878400000:ℤ) / (600000^6:ℤ)) :
    jac (scaleRows 600000 z_k17_n06_004) * (normVol 5 * ((12382876867001660185856359840658171685613719129600000000000000:ℝ) / treeDenom 6 2 (10^18) 3600000000000000)) ≤
      (45431620835:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n06_004 hdet (by decide +kernel)

theorem sheet_k17_n06_004 (hf : FiniteKK 17 5) {D_k17_n06_004 : Set (cube 5)} (hmeas : MeasurableSet D_k17_n06_004)
    (hasc : D_k17_n06_004 ⊆ ascending 5) (hgeom : ∀ x ∈ D_k17_n06_004, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents6_2 ∧ ExtD.rankAt (zeta 17) (finish x) 5 ∧ readsCut 17 (finish x) (ExtD.rankFlag 6 0))
    (hdet : (fullMatrix (scaleRows 600000 z_k17_n06_004)).det = (57246597350569251878400000:ℤ) / (600000^6:ℤ)) :
    sheet 17 (shell (scaleRows 600000 z_k17_n06_004) ∩ D_k17_n06_004) ≤ (45431620835:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n06_004 600000 z_k17_n06_004 (fun i => ExtD.bitHeight 17 282673666818047 5 0 600000 (z_k17_n06_004 i)) = some 12382876867001660185856359840658171685613719129600000000000000 := by
    rw [←height_k17_n06_004]
    exact evaluate_k17_n06_004
  have htracks : tracks 17 D_k17_n06_004 (scaleRows 600000 z_k17_n06_004) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 17 282673666818047 5 0 600000 (z_k17_n06_004 i))) := by
    exact ExtD.family6_tracks (k := 17) (T := 282673666818047) (q := 5) (r := 0)
      (P := ExtD.parents6_2) (d := 600000) (Z := z_k17_n06_004) (D := D_k17_n06_004)
      (by decide) (by decide) (by decide) ExtD.parents6_2_link
      (by decide) normalized_k17_n06_004 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 12382876867001660185856359840658171685613719129600000000000000) (A := fun i => ExtD.bitHeight 17 282673666818047 5 0 600000 (z_k17_n06_004 i)) (Z := z_k17_n06_004) (D := D_k17_n06_004) (t := plan_k17_n06_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n06_004 htracks
  exact hp.trans (price_k17_n06_004 hdet)

#print axioms rows_k17_n06_004

#print axioms normalized_k17_n06_004

#print axioms height_k17_n06_004

#print axioms evaluate_k17_n06_004

#print axioms chopped_k17_n06_004

#print axioms price_k17_n06_004

#print axioms sheet_k17_n06_004

def z_k17_n06_005 : intRows 6 := ![![89716,89716,89716,89716,89716,151420],![61704,89716,89716,89716,89716,179432],![82713,82713,82713,82713,82713,186435],![82713,82713,82713,82713,102840,166308],![82272,82272,83154,83154,102840,166308],![82272,82272,82272,84036,102840,166308]]

def a_k17_n06_005 : digs 6 := ![-4662896400000000,-6775561440000000,-7303727700000000,-5785749360000000,-5785749360000000,-5785749360000000]

def plan_k17_n06_005 : MidPlan 6 2 := (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))

theorem rows_k17_n06_005 : ∀ i, ∑ j, z_k17_n06_005 i j = 600000 := by
  decide +kernel

theorem normalized_k17_n06_005 : normalized (scaleRows 600000 z_k17_n06_005) :=
  normalized_of_rows (by decide) rows_k17_n06_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n06_005 : a_k17_n06_005 = fun i => ExtD.bitHeight 17 282673666818047 5 0 600000 (z_k17_n06_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n06_005 : wideNumer (10^18) plan_k17_n06_005 600000 z_k17_n06_005 a_k17_n06_005 = some 11580240565035106131619787754641084580171092198400000000000000 := by
  decide +kernel

theorem chopped_k17_n06_005 : Chopped (scaleRows 600000 z_k17_n06_005) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 17 282673666818047 5 0 600000 (z_k17_n06_005 i))) ((11580240565035106131619787754641084580171092198400000000000000:ℝ) / treeDenom 6 2 (10^18) 3600000000000000) := by
  rw [←height_k17_n06_005]
  exact run_wide (by decide) (by decide) evaluate_k17_n06_005

theorem price_k17_n06_005 (hdet : (fullMatrix (scaleRows 600000 z_k17_n06_005)).det = (-3685748580355695033600000:ℤ) / (600000^6:ℤ)) :
    jac (scaleRows 600000 z_k17_n06_005) * (normVol 5 * ((11580240565035106131619787754641084580171092198400000000000000:ℝ) / treeDenom 6 2 (10^18) 3600000000000000)) ≤
      (2735459487:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n06_005 hdet (by decide +kernel)

theorem sheet_k17_n06_005 (hf : FiniteKK 17 5) {D_k17_n06_005 : Set (cube 5)} (hmeas : MeasurableSet D_k17_n06_005)
    (hasc : D_k17_n06_005 ⊆ ascending 5) (hgeom : ∀ x ∈ D_k17_n06_005, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents6_2 ∧ ExtD.rankAt (zeta 17) (finish x) 5 ∧ readsCut 17 (finish x) (ExtD.rankFlag 6 0))
    (hdet : (fullMatrix (scaleRows 600000 z_k17_n06_005)).det = (-3685748580355695033600000:ℤ) / (600000^6:ℤ)) :
    sheet 17 (shell (scaleRows 600000 z_k17_n06_005) ∩ D_k17_n06_005) ≤ (2735459487:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n06_005 600000 z_k17_n06_005 (fun i => ExtD.bitHeight 17 282673666818047 5 0 600000 (z_k17_n06_005 i)) = some 11580240565035106131619787754641084580171092198400000000000000 := by
    rw [←height_k17_n06_005]
    exact evaluate_k17_n06_005
  have htracks : tracks 17 D_k17_n06_005 (scaleRows 600000 z_k17_n06_005) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 17 282673666818047 5 0 600000 (z_k17_n06_005 i))) := by
    exact ExtD.family6_tracks (k := 17) (T := 282673666818047) (q := 5) (r := 0)
      (P := ExtD.parents6_2) (d := 600000) (Z := z_k17_n06_005) (D := D_k17_n06_005)
      (by decide) (by decide) (by decide) ExtD.parents6_2_link
      (by decide) normalized_k17_n06_005 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 11580240565035106131619787754641084580171092198400000000000000) (A := fun i => ExtD.bitHeight 17 282673666818047 5 0 600000 (z_k17_n06_005 i)) (Z := z_k17_n06_005) (D := D_k17_n06_005) (t := plan_k17_n06_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n06_005 htracks
  exact hp.trans (price_k17_n06_005 hdet)

#print axioms rows_k17_n06_005

#print axioms normalized_k17_n06_005

#print axioms height_k17_n06_005

#print axioms evaluate_k17_n06_005

#print axioms chopped_k17_n06_005

#print axioms price_k17_n06_005

#print axioms sheet_k17_n06_005

def z_k17_n06_006 : intRows 6 := ![![89716,89716,89716,89716,89716,151420],![61704,89716,89716,89716,89716,179432],![81390,83154,83154,83154,102840,166308],![82713,82713,82713,82713,102840,166308],![82272,82272,83154,83154,102840,166308],![82272,82272,82272,84036,102840,166308]]

def a_k17_n06_006 : digs 6 := ![-4662896400000000,-6775561440000000,-5785749360000000,-5785749360000000,-5785749360000000,-5785749360000000]

def plan_k17_n06_006 : MidPlan 6 2 := (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))

theorem rows_k17_n06_006 : ∀ i, ∑ j, z_k17_n06_006 i j = 600000 := by
  decide +kernel

theorem normalized_k17_n06_006 : normalized (scaleRows 600000 z_k17_n06_006) :=
  normalized_of_rows (by decide) rows_k17_n06_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n06_006 : a_k17_n06_006 = fun i => ExtD.bitHeight 17 282673666818047 5 0 600000 (z_k17_n06_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n06_006 : wideNumer (10^18) plan_k17_n06_006 600000 z_k17_n06_006 a_k17_n06_006 = some 10419979086125636586096300276569543402446950451200000000000000 := by
  decide +kernel

theorem chopped_k17_n06_006 : Chopped (scaleRows 600000 z_k17_n06_006) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 17 282673666818047 5 0 600000 (z_k17_n06_006 i))) ((10419979086125636586096300276569543402446950451200000000000000:ℝ) / treeDenom 6 2 (10^18) 3600000000000000) := by
  rw [←height_k17_n06_006]
  exact run_wide (by decide) (by decide) evaluate_k17_n06_006

theorem price_k17_n06_006 (hdet : (fullMatrix (scaleRows 600000 z_k17_n06_006)).det = (151344744724685030400000:ℤ) / (600000^6:ℤ)) :
    jac (scaleRows 600000 z_k17_n06_006) * (normVol 5 * ((10419979086125636586096300276569543402446950451200000000000000:ℝ) / treeDenom 6 2 (10^18) 3600000000000000)) ≤
      (101069750:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n06_006 hdet (by decide +kernel)

theorem sheet_k17_n06_006 (hf : FiniteKK 17 5) {D_k17_n06_006 : Set (cube 5)} (hmeas : MeasurableSet D_k17_n06_006)
    (hasc : D_k17_n06_006 ⊆ ascending 5) (hgeom : ∀ x ∈ D_k17_n06_006, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents6_2 ∧ ExtD.rankAt (zeta 17) (finish x) 5 ∧ readsCut 17 (finish x) (ExtD.rankFlag 6 0))
    (hdet : (fullMatrix (scaleRows 600000 z_k17_n06_006)).det = (151344744724685030400000:ℤ) / (600000^6:ℤ)) :
    sheet 17 (shell (scaleRows 600000 z_k17_n06_006) ∩ D_k17_n06_006) ≤ (101069750:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n06_006 600000 z_k17_n06_006 (fun i => ExtD.bitHeight 17 282673666818047 5 0 600000 (z_k17_n06_006 i)) = some 10419979086125636586096300276569543402446950451200000000000000 := by
    rw [←height_k17_n06_006]
    exact evaluate_k17_n06_006
  have htracks : tracks 17 D_k17_n06_006 (scaleRows 600000 z_k17_n06_006) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 17 282673666818047 5 0 600000 (z_k17_n06_006 i))) := by
    exact ExtD.family6_tracks (k := 17) (T := 282673666818047) (q := 5) (r := 0)
      (P := ExtD.parents6_2) (d := 600000) (Z := z_k17_n06_006) (D := D_k17_n06_006)
      (by decide) (by decide) (by decide) ExtD.parents6_2_link
      (by decide) normalized_k17_n06_006 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 10419979086125636586096300276569543402446950451200000000000000) (A := fun i => ExtD.bitHeight 17 282673666818047 5 0 600000 (z_k17_n06_006 i)) (Z := z_k17_n06_006) (D := D_k17_n06_006) (t := plan_k17_n06_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n06_006 htracks
  exact hp.trans (price_k17_n06_006 hdet)

#print axioms rows_k17_n06_006

#print axioms normalized_k17_n06_006

#print axioms height_k17_n06_006

#print axioms evaluate_k17_n06_006

#print axioms chopped_k17_n06_006

#print axioms price_k17_n06_006

#print axioms sheet_k17_n06_006

def z_k17_n06_007 : intRows 6 := ![![89716,89716,89716,89716,89716,151420],![83154,83154,83154,83154,102840,164544],![81390,83154,83154,83154,102840,166308],![82713,82713,82713,82713,102840,166308],![82272,82272,83154,83154,102840,166308],![82272,82272,82272,84036,102840,166308]]

def a_k17_n06_007 : digs 6 := ![-4662896400000000,-5652708480000000,-5785749360000000,-5785749360000000,-5785749360000000,-5785749360000000]

def plan_k17_n06_007 : MidPlan 6 2 := (.node 0 2 (.node 0 5 .leaf .leaf) (.node 0 5 .leaf .leaf))

theorem rows_k17_n06_007 : ∀ i, ∑ j, z_k17_n06_007 i j = 600000 := by
  decide +kernel

theorem normalized_k17_n06_007 : normalized (scaleRows 600000 z_k17_n06_007) :=
  normalized_of_rows (by decide) rows_k17_n06_007

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n06_007 : a_k17_n06_007 = fun i => ExtD.bitHeight 17 282673666818047 5 0 600000 (z_k17_n06_007 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n06_007 : wideNumer (10^18) plan_k17_n06_007 600000 z_k17_n06_007 a_k17_n06_007 = some 9574706210517194570896530775442405010657475276800000000000000 := by
  decide +kernel

theorem chopped_k17_n06_007 : Chopped (scaleRows 600000 z_k17_n06_007) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 17 282673666818047 5 0 600000 (z_k17_n06_007 i))) ((9574706210517194570896530775442405010657475276800000000000000:ℝ) / treeDenom 6 2 (10^18) 3600000000000000) := by
  rw [←height_k17_n06_007]
  exact run_wide (by decide) (by decide) evaluate_k17_n06_007

theorem price_k17_n06_007 (hdet : (fullMatrix (scaleRows 600000 z_k17_n06_007)).det = (-9530634360072268800000:ℤ) / (600000^6:ℤ)) :
    jac (scaleRows 600000 z_k17_n06_007) * (normVol 5 * ((9574706210517194570896530775442405010657475276800000000000000:ℝ) / treeDenom 6 2 (10^18) 3600000000000000)) ≤
      (5848363:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n06_007 hdet (by decide +kernel)

theorem sheet_k17_n06_007 (hf : FiniteKK 17 5) {D_k17_n06_007 : Set (cube 5)} (hmeas : MeasurableSet D_k17_n06_007)
    (hasc : D_k17_n06_007 ⊆ ascending 5) (hgeom : ∀ x ∈ D_k17_n06_007, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents6_2 ∧ ExtD.rankAt (zeta 17) (finish x) 5 ∧ readsCut 17 (finish x) (ExtD.rankFlag 6 0))
    (hdet : (fullMatrix (scaleRows 600000 z_k17_n06_007)).det = (-9530634360072268800000:ℤ) / (600000^6:ℤ)) :
    sheet 17 (shell (scaleRows 600000 z_k17_n06_007) ∩ D_k17_n06_007) ≤ (5848363:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n06_007 600000 z_k17_n06_007 (fun i => ExtD.bitHeight 17 282673666818047 5 0 600000 (z_k17_n06_007 i)) = some 9574706210517194570896530775442405010657475276800000000000000 := by
    rw [←height_k17_n06_007]
    exact evaluate_k17_n06_007
  have htracks : tracks 17 D_k17_n06_007 (scaleRows 600000 z_k17_n06_007) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 17 282673666818047 5 0 600000 (z_k17_n06_007 i))) := by
    exact ExtD.family6_tracks (k := 17) (T := 282673666818047) (q := 5) (r := 0)
      (P := ExtD.parents6_2) (d := 600000) (Z := z_k17_n06_007) (D := D_k17_n06_007)
      (by decide) (by decide) (by decide) ExtD.parents6_2_link
      (by decide) normalized_k17_n06_007 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 9574706210517194570896530775442405010657475276800000000000000) (A := fun i => ExtD.bitHeight 17 282673666818047 5 0 600000 (z_k17_n06_007 i)) (Z := z_k17_n06_007) (D := D_k17_n06_007) (t := plan_k17_n06_007)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n06_007 htracks
  exact hp.trans (price_k17_n06_007 hdet)

#print axioms rows_k17_n06_007

#print axioms normalized_k17_n06_007

#print axioms height_k17_n06_007

#print axioms evaluate_k17_n06_007

#print axioms chopped_k17_n06_007

#print axioms price_k17_n06_007

#print axioms sheet_k17_n06_007

def z_k17_n06_008 : intRows 6 := ![![345740,345740,345740,654260,654260,654260],![308520,336435,336435,672870,672870,672870],![308520,308520,364350,672870,672870,672870],![327130,327130,327130,672870,672870,672870],![336435,336435,336435,644955,672870,672870],![330852,330852,330852,661704,661704,684036]]

def a_k17_n06_008 : digs 6 := ![-40314578400000000,-43121710800000000,-43121710800000000,-43121710800000000,-41718144600000000,-42560284320000000]

def plan_k17_n06_008 : MidPlan 6 2 := (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf))

theorem rows_k17_n06_008 : ∀ i, ∑ j, z_k17_n06_008 i j = 3000000 := by
  decide +kernel

theorem normalized_k17_n06_008 : normalized (scaleRows 3000000 z_k17_n06_008) :=
  normalized_of_rows (by decide) rows_k17_n06_008

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n06_008 : a_k17_n06_008 = fun i => ExtD.bitHeight 17 283119974318079 3 0 3000000 (z_k17_n06_008 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n06_008 : wideNumer (10^18) plan_k17_n06_008 3000000 z_k17_n06_008 a_k17_n06_008 = some 644043574039743920959890225523044935205211616793600000000000000 := by
  decide +kernel

theorem chopped_k17_n06_008 : Chopped (scaleRows 3000000 z_k17_n06_008) (scaleVec 18000000000000000 (fun i => ExtD.bitHeight 17 283119974318079 3 0 3000000 (z_k17_n06_008 i))) ((644043574039743920959890225523044935205211616793600000000000000:ℝ) / treeDenom 6 2 (10^18) 18000000000000000) := by
  rw [←height_k17_n06_008]
  exact run_wide (by decide) (by decide) evaluate_k17_n06_008

theorem price_k17_n06_008 (hdet : (fullMatrix (scaleRows 3000000 z_k17_n06_008)).det = (18080768452867893810000000000:ℤ) / (3000000^6:ℤ)) :
    jac (scaleRows 3000000 z_k17_n06_008) * (normVol 5 * ((644043574039743920959890225523044935205211616793600000000000000:ℝ) / treeDenom 6 2 (10^18) 18000000000000000)) ≤
      (1910553045:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n06_008 hdet (by decide +kernel)

theorem sheet_k17_n06_008 (hf : FiniteKK 17 5) {D_k17_n06_008 : Set (cube 5)} (hmeas : MeasurableSet D_k17_n06_008)
    (hasc : D_k17_n06_008 ⊆ ascending 5) (hgeom : ∀ x ∈ D_k17_n06_008, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents6_3 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 6 0))
    (hdet : (fullMatrix (scaleRows 3000000 z_k17_n06_008)).det = (18080768452867893810000000000:ℤ) / (3000000^6:ℤ)) :
    sheet 17 (shell (scaleRows 3000000 z_k17_n06_008) ∩ D_k17_n06_008) ≤ (1910553045:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n06_008 3000000 z_k17_n06_008 (fun i => ExtD.bitHeight 17 283119974318079 3 0 3000000 (z_k17_n06_008 i)) = some 644043574039743920959890225523044935205211616793600000000000000 := by
    rw [←height_k17_n06_008]
    exact evaluate_k17_n06_008
  have htracks : tracks 17 D_k17_n06_008 (scaleRows 3000000 z_k17_n06_008) (scaleVec 18000000000000000 (fun i => ExtD.bitHeight 17 283119974318079 3 0 3000000 (z_k17_n06_008 i))) := by
    exact ExtD.family6_tracks (k := 17) (T := 283119974318079) (q := 3) (r := 0)
      (P := ExtD.parents6_3) (d := 3000000) (Z := z_k17_n06_008) (D := D_k17_n06_008)
      (by decide) (by decide) (by decide) ExtD.parents6_3_link
      (by decide) normalized_k17_n06_008 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 3000000) (e := 18000000000000000)
    (c := 644043574039743920959890225523044935205211616793600000000000000) (A := fun i => ExtD.bitHeight 17 283119974318079 3 0 3000000 (z_k17_n06_008 i)) (Z := z_k17_n06_008) (D := D_k17_n06_008) (t := plan_k17_n06_008)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n06_008 htracks
  exact hp.trans (price_k17_n06_008 hdet)

#print axioms rows_k17_n06_008

#print axioms normalized_k17_n06_008

#print axioms height_k17_n06_008

#print axioms evaluate_k17_n06_008

#print axioms chopped_k17_n06_008

#print axioms price_k17_n06_008

#print axioms sheet_k17_n06_008

set_option maxRecDepth 16384 in
theorem units_k17_n06 : (558421+461981878+424667+429330572212+45431620835+2735459487+101069750+5848363+1910553045) = rate 17 4 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k17_n06
    (hdet_k17_n06_000 : (fullMatrix (scaleRows 3000000 z_k17_n06_000)).det = (108484610717207362860000000000:ℤ) / (3000000^6:ℤ))
    (hdet_k17_n06_001 : (fullMatrix (scaleRows 3000000 z_k17_n06_001)).det = (36161536905735787620000000000:ℤ) / (3000000^6:ℤ))
    (hdet_k17_n06_002 : (fullMatrix (scaleRows 200000 z_k17_n06_002)).det = (878611014489600000:ℤ) / (200000^6:ℤ))
    (hdet_k17_n06_003 : (fullMatrix (scaleRows 3000000 z_k17_n06_003)).det = (-8140653186048242482320000000000:ℤ) / (3000000^6:ℤ))
    (hdet_k17_n06_004 : (fullMatrix (scaleRows 600000 z_k17_n06_004)).det = (57246597350569251878400000:ℤ) / (600000^6:ℤ))
    (hdet_k17_n06_005 : (fullMatrix (scaleRows 600000 z_k17_n06_005)).det = (-3685748580355695033600000:ℤ) / (600000^6:ℤ))
    (hdet_k17_n06_006 : (fullMatrix (scaleRows 600000 z_k17_n06_006)).det = (151344744724685030400000:ℤ) / (600000^6:ℤ))
    (hdet_k17_n06_007 : (fullMatrix (scaleRows 600000 z_k17_n06_007)).det = (-9530634360072268800000:ℤ) / (600000^6:ℤ))
    (hdet_k17_n06_008 : (fullMatrix (scaleRows 3000000 z_k17_n06_008)).det = (18080768452867893810000000000:ℤ) / (3000000^6:ℤ)) :
    (jac (scaleRows 3000000 z_k17_n06_000) * (normVol 5 * ((31373710880122019192889588738905750480873280000000000000000:ℝ) / treeDenom 6 2 (10^18) 18000000000000000))+jac (scaleRows 3000000 z_k17_n06_001) * (normVol 5 * ((77866579092629880319877433543476602440874872777600000000000000:ℝ) / treeDenom 6 2 (10^18) 18000000000000000))+jac (scaleRows 200000 z_k17_n06_002) * (normVol 5 * ((1149461598935550258870346841951543873370530918400000000000000:ℝ) / treeDenom 6 2 (10^18) 1200000000000000))+jac (scaleRows 3000000 z_k17_n06_003) * (normVol 5 * ((321444203149408580026018279556971558151596863168000000000000000:ℝ) / treeDenom 6 2 (10^18) 18000000000000000))+jac (scaleRows 600000 z_k17_n06_004) * (normVol 5 * ((12382876867001660185856359840658171685613719129600000000000000:ℝ) / treeDenom 6 2 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k17_n06_005) * (normVol 5 * ((11580240565035106131619787754641084580171092198400000000000000:ℝ) / treeDenom 6 2 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k17_n06_006) * (normVol 5 * ((10419979086125636586096300276569543402446950451200000000000000:ℝ) / treeDenom 6 2 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k17_n06_007) * (normVol 5 * ((9574706210517194570896530775442405010657475276800000000000000:ℝ) / treeDenom 6 2 (10^18) 3600000000000000))+jac (scaleRows 3000000 z_k17_n06_008) * (normVol 5 * ((644043574039743920959890225523044935205211616793600000000000000:ℝ) / treeDenom 6 2 (10^18) 18000000000000000))) ≤ (rate 17 4:ℝ) / 10^14 := by
  calc
    _ ≤ ((558421:ℝ) / 10^14+(461981878:ℝ) / 10^14+(424667:ℝ) / 10^14+(429330572212:ℝ) / 10^14+(45431620835:ℝ) / 10^14+(2735459487:ℝ) / 10^14+(101069750:ℝ) / 10^14+(5848363:ℝ) / 10^14+(1910553045:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k17_n06_000 hdet_k17_n06_000) (price_k17_n06_001 hdet_k17_n06_001)) (price_k17_n06_002 hdet_k17_n06_002)) (price_k17_n06_003 hdet_k17_n06_003)) (price_k17_n06_004 hdet_k17_n06_004)) (price_k17_n06_005 hdet_k17_n06_005)) (price_k17_n06_006 hdet_k17_n06_006)) (price_k17_n06_007 hdet_k17_n06_007)) (price_k17_n06_008 hdet_k17_n06_008)
    _ = _ := by rw [←units_k17_n06]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k17_n06

#print axioms price_group_k17_n06

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k17_n06
    (hf : FiniteKK 17 5)
    {D_k17_n06_000 : Set (cube 5)}
    (hmeas_k17_n06_000 : MeasurableSet D_k17_n06_000)
    (hasc_k17_n06_000 : D_k17_n06_000 ⊆ ascending 5)
    (hgeom_k17_n06_000 : ∀ x ∈ D_k17_n06_000, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents6_0 ∧ ExtD.rankAt (zeta 17) (finish x) 5 ∧ readsCut 17 (finish x) (ExtD.rankFlag 6 0))
    (hdet_k17_n06_000 : (fullMatrix (scaleRows 3000000 z_k17_n06_000)).det = (108484610717207362860000000000:ℤ) / (3000000^6:ℤ))
    {D_k17_n06_001 : Set (cube 5)}
    (hmeas_k17_n06_001 : MeasurableSet D_k17_n06_001)
    (hasc_k17_n06_001 : D_k17_n06_001 ⊆ ascending 5)
    (hgeom_k17_n06_001 : ∀ x ∈ D_k17_n06_001, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents6_1 ∧ ExtD.rankAt (zeta 17) (finish x) 4 ∧ readsCut 17 (finish x) (ExtD.rankFlag 6 0))
    (hdet_k17_n06_001 : (fullMatrix (scaleRows 3000000 z_k17_n06_001)).det = (36161536905735787620000000000:ℤ) / (3000000^6:ℤ))
    {D_k17_n06_002 : Set (cube 5)}
    (hmeas_k17_n06_002 : MeasurableSet D_k17_n06_002)
    (hasc_k17_n06_002 : D_k17_n06_002 ⊆ ascending 5)
    (hgeom_k17_n06_002 : ∀ x ∈ D_k17_n06_002, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents6_2 ∧ ExtD.rankAt (zeta 17) (finish x) 4 ∧ readsCut 17 (finish x) (ExtD.rankFlag 6 0))
    (hdet_k17_n06_002 : (fullMatrix (scaleRows 200000 z_k17_n06_002)).det = (878611014489600000:ℤ) / (200000^6:ℤ))
    {D_k17_n06_003 : Set (cube 5)}
    (hmeas_k17_n06_003 : MeasurableSet D_k17_n06_003)
    (hasc_k17_n06_003 : D_k17_n06_003 ⊆ ascending 5)
    (hgeom_k17_n06_003 : ∀ x ∈ D_k17_n06_003, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents6_2 ∧ ExtD.rankAt (zeta 17) (finish x) 5 ∧ readsCut 17 (finish x) (ExtD.rankFlag 6 0))
    (hdet_k17_n06_003 : (fullMatrix (scaleRows 3000000 z_k17_n06_003)).det = (-8140653186048242482320000000000:ℤ) / (3000000^6:ℤ))
    {D_k17_n06_004 : Set (cube 5)}
    (hmeas_k17_n06_004 : MeasurableSet D_k17_n06_004)
    (hasc_k17_n06_004 : D_k17_n06_004 ⊆ ascending 5)
    (hgeom_k17_n06_004 : ∀ x ∈ D_k17_n06_004, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents6_2 ∧ ExtD.rankAt (zeta 17) (finish x) 5 ∧ readsCut 17 (finish x) (ExtD.rankFlag 6 0))
    (hdet_k17_n06_004 : (fullMatrix (scaleRows 600000 z_k17_n06_004)).det = (57246597350569251878400000:ℤ) / (600000^6:ℤ))
    {D_k17_n06_005 : Set (cube 5)}
    (hmeas_k17_n06_005 : MeasurableSet D_k17_n06_005)
    (hasc_k17_n06_005 : D_k17_n06_005 ⊆ ascending 5)
    (hgeom_k17_n06_005 : ∀ x ∈ D_k17_n06_005, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents6_2 ∧ ExtD.rankAt (zeta 17) (finish x) 5 ∧ readsCut 17 (finish x) (ExtD.rankFlag 6 0))
    (hdet_k17_n06_005 : (fullMatrix (scaleRows 600000 z_k17_n06_005)).det = (-3685748580355695033600000:ℤ) / (600000^6:ℤ))
    {D_k17_n06_006 : Set (cube 5)}
    (hmeas_k17_n06_006 : MeasurableSet D_k17_n06_006)
    (hasc_k17_n06_006 : D_k17_n06_006 ⊆ ascending 5)
    (hgeom_k17_n06_006 : ∀ x ∈ D_k17_n06_006, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents6_2 ∧ ExtD.rankAt (zeta 17) (finish x) 5 ∧ readsCut 17 (finish x) (ExtD.rankFlag 6 0))
    (hdet_k17_n06_006 : (fullMatrix (scaleRows 600000 z_k17_n06_006)).det = (151344744724685030400000:ℤ) / (600000^6:ℤ))
    {D_k17_n06_007 : Set (cube 5)}
    (hmeas_k17_n06_007 : MeasurableSet D_k17_n06_007)
    (hasc_k17_n06_007 : D_k17_n06_007 ⊆ ascending 5)
    (hgeom_k17_n06_007 : ∀ x ∈ D_k17_n06_007, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents6_2 ∧ ExtD.rankAt (zeta 17) (finish x) 5 ∧ readsCut 17 (finish x) (ExtD.rankFlag 6 0))
    (hdet_k17_n06_007 : (fullMatrix (scaleRows 600000 z_k17_n06_007)).det = (-9530634360072268800000:ℤ) / (600000^6:ℤ))
    {D_k17_n06_008 : Set (cube 5)}
    (hmeas_k17_n06_008 : MeasurableSet D_k17_n06_008)
    (hasc_k17_n06_008 : D_k17_n06_008 ⊆ ascending 5)
    (hgeom_k17_n06_008 : ∀ x ∈ D_k17_n06_008, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents6_3 ∧ ExtD.rankAt (zeta 17) (finish x) 3 ∧ readsCut 17 (finish x) (ExtD.rankFlag 6 0))
    (hdet_k17_n06_008 : (fullMatrix (scaleRows 3000000 z_k17_n06_008)).det = (18080768452867893810000000000:ℤ) / (3000000^6:ℤ)) :
    (sheet 17 (shell (scaleRows 3000000 z_k17_n06_000) ∩ D_k17_n06_000)+sheet 17 (shell (scaleRows 3000000 z_k17_n06_001) ∩ D_k17_n06_001)+sheet 17 (shell (scaleRows 200000 z_k17_n06_002) ∩ D_k17_n06_002)+sheet 17 (shell (scaleRows 3000000 z_k17_n06_003) ∩ D_k17_n06_003)+sheet 17 (shell (scaleRows 600000 z_k17_n06_004) ∩ D_k17_n06_004)+sheet 17 (shell (scaleRows 600000 z_k17_n06_005) ∩ D_k17_n06_005)+sheet 17 (shell (scaleRows 600000 z_k17_n06_006) ∩ D_k17_n06_006)+sheet 17 (shell (scaleRows 600000 z_k17_n06_007) ∩ D_k17_n06_007)+sheet 17 (shell (scaleRows 3000000 z_k17_n06_008) ∩ D_k17_n06_008)) ≤ (rate 17 4:ℝ) / 10^14 := by
  calc
    _ ≤ ((558421:ℝ) / 10^14+(461981878:ℝ) / 10^14+(424667:ℝ) / 10^14+(429330572212:ℝ) / 10^14+(45431620835:ℝ) / 10^14+(2735459487:ℝ) / 10^14+(101069750:ℝ) / 10^14+(5848363:ℝ) / 10^14+(1910553045:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k17_n06_000 hf hmeas_k17_n06_000 hasc_k17_n06_000 hgeom_k17_n06_000 hdet_k17_n06_000) (sheet_k17_n06_001 hf hmeas_k17_n06_001 hasc_k17_n06_001 hgeom_k17_n06_001 hdet_k17_n06_001)) (sheet_k17_n06_002 hf hmeas_k17_n06_002 hasc_k17_n06_002 hgeom_k17_n06_002 hdet_k17_n06_002)) (sheet_k17_n06_003 hf hmeas_k17_n06_003 hasc_k17_n06_003 hgeom_k17_n06_003 hdet_k17_n06_003)) (sheet_k17_n06_004 hf hmeas_k17_n06_004 hasc_k17_n06_004 hgeom_k17_n06_004 hdet_k17_n06_004)) (sheet_k17_n06_005 hf hmeas_k17_n06_005 hasc_k17_n06_005 hgeom_k17_n06_005 hdet_k17_n06_005)) (sheet_k17_n06_006 hf hmeas_k17_n06_006 hasc_k17_n06_006 hgeom_k17_n06_006 hdet_k17_n06_006)) (sheet_k17_n06_007 hf hmeas_k17_n06_007 hasc_k17_n06_007 hgeom_k17_n06_007 hdet_k17_n06_007)) (sheet_k17_n06_008 hf hmeas_k17_n06_008 hasc_k17_n06_008 hgeom_k17_n06_008 hdet_k17_n06_008)
    _ = _ := by rw [←units_k17_n06]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k17_n06

end
end PrimeGap37.ExtM

import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k11_n05_000 : intRows 5 := ![![85732,85732,85732,85732,257072],![85608,85732,85732,85732,257196],![85608,85608,85794,85794,257196],![85608,85608,85608,85980,257196],![85701,85701,85701,85701,257196]]

def a_k11_n05_000 : digs 5 := ![10901271900000000,10900509300000000,10900509300000000,10900509300000000,10900509300000000]

def plan_k11_n05_000 : MidPlan 5 3 := (.node 0 3 (.node 3 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k11_n05_000 : ∀ i, ∑ j, z_k11_n05_000 i j = 600000 := by
  decide +kernel

theorem normalized_k11_n05_000 : normalized (scaleRows 600000 z_k11_n05_000) :=
  normalized_of_rows (by decide) rows_k11_n05_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_000 : a_k11_n05_000 = fun i => ExtD.bitHeight 11 98303 4 4 600000 (z_k11_n05_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_000 : wideNumer (10^18) plan_k11_n05_000 600000 z_k11_n05_000 a_k11_n05_000 = some 17897825950277682730383503757559374262818105600000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_000 : Chopped (scaleRows 600000 z_k11_n05_000) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 11 98303 4 4 600000 (z_k11_n05_000 i))) ((17897825950277682730383503757559374262818105600000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k11_n05_000]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_000

theorem price_k11_n05_000 (hdet : (fullMatrix (scaleRows 600000 z_k11_n05_000)).det = (159584428800000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k11_n05_000) * (normVol 4 * ((17897825950277682730383503757559374262818105600000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (109833:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_000 hdet (by decide +kernel)

theorem sheet_k11_n05_000 (hf : FiniteKK 11 4) {D_k11_n05_000 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_000)
    (hasc : D_k11_n05_000 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_000, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 4))
    (hdet : (fullMatrix (scaleRows 600000 z_k11_n05_000)).det = (159584428800000:ℤ) / (600000^5:ℤ)) :
    sheet 11 (shell (scaleRows 600000 z_k11_n05_000) ∩ D_k11_n05_000) ≤ (109833:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_000 600000 z_k11_n05_000 (fun i => ExtD.bitHeight 11 98303 4 4 600000 (z_k11_n05_000 i)) = some 17897825950277682730383503757559374262818105600000000000000000 := by
    rw [←height_k11_n05_000]
    exact evaluate_k11_n05_000
  have htracks : tracks 11 D_k11_n05_000 (scaleRows 600000 z_k11_n05_000) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 11 98303 4 4 600000 (z_k11_n05_000 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 98303) (q := 4) (r := 4)
      (P := ExtD.parents5_0) (d := 600000) (Z := z_k11_n05_000) (D := D_k11_n05_000)
      (by decide) (by decide) (by decide) ExtD.parents5_0_link
      (by decide) normalized_k11_n05_000 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 17897825950277682730383503757559374262818105600000000000000000) (A := fun i => ExtD.bitHeight 11 98303 4 4 600000 (z_k11_n05_000 i)) (Z := z_k11_n05_000) (D := D_k11_n05_000) (t := plan_k11_n05_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_000 htracks
  exact hp.trans (price_k11_n05_000 hdet)

#print axioms rows_k11_n05_000

#print axioms normalized_k11_n05_000

#print axioms height_k11_n05_000

#print axioms evaluate_k11_n05_000

#print axioms chopped_k11_n05_000

#print axioms price_k11_n05_000

#print axioms sheet_k11_n05_000

def z_k11_n05_001 : intRows 5 := ![![85608,85608,85608,171588,171588],![85732,85732,85732,171402,171402],![85608,85794,85794,171402,171402],![85701,85701,85794,171402,171402],![85732,85732,85732,171340,171464]]

def a_k11_n05_001 : digs 5 := ![-34900794000000000,-34905369600000000,-34905369600000000,-34905369600000000,-34905369600000000]

def plan_k11_n05_001 : MidPlan 5 3 := (.node 0 2 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k11_n05_001 : ∀ i, ∑ j, z_k11_n05_001 i j = 600000 := by
  decide +kernel

theorem normalized_k11_n05_001 : normalized (scaleRows 600000 z_k11_n05_001) :=
  normalized_of_rows (by decide) rows_k11_n05_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_001 : a_k11_n05_001 = fun i => ExtD.bitHeight 11 1513471 3 3 600000 (z_k11_n05_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_001 : wideNumer (10^18) plan_k11_n05_001 600000 z_k11_n05_001 a_k11_n05_001 = some 137618028919971455543662488939584870046969669120000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_001 : Chopped (scaleRows 600000 z_k11_n05_001) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 11 1513471 3 3 600000 (z_k11_n05_001 i))) ((137618028919971455543662488939584870046969669120000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000) := by
  rw [←height_k11_n05_001]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_001

theorem price_k11_n05_001 (hdet : (fullMatrix (scaleRows 600000 z_k11_n05_001)).det = (-79792214400000:ℤ) / (600000^5:ℤ)) :
    jac (scaleRows 600000 z_k11_n05_001) * (normVol 4 * ((137618028919971455543662488939584870046969669120000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000)) ≤
      (422255:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_001 hdet (by decide +kernel)

theorem sheet_k11_n05_001 (hf : FiniteKK 11 4) {D_k11_n05_001 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_001)
    (hasc : D_k11_n05_001 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_001, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 3))
    (hdet : (fullMatrix (scaleRows 600000 z_k11_n05_001)).det = (-79792214400000:ℤ) / (600000^5:ℤ)) :
    sheet 11 (shell (scaleRows 600000 z_k11_n05_001) ∩ D_k11_n05_001) ≤ (422255:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_001 600000 z_k11_n05_001 (fun i => ExtD.bitHeight 11 1513471 3 3 600000 (z_k11_n05_001 i)) = some 137618028919971455543662488939584870046969669120000000000000000 := by
    rw [←height_k11_n05_001]
    exact evaluate_k11_n05_001
  have htracks : tracks 11 D_k11_n05_001 (scaleRows 600000 z_k11_n05_001) (scaleVec 3600000000000000 (fun i => ExtD.bitHeight 11 1513471 3 3 600000 (z_k11_n05_001 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 1513471) (q := 3) (r := 3)
      (P := ExtD.parents5_2) (d := 600000) (Z := z_k11_n05_001) (D := D_k11_n05_001)
      (by decide) (by decide) (by decide) ExtD.parents5_2_link
      (by decide) normalized_k11_n05_001 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 600000) (e := 3600000000000000)
    (c := 137618028919971455543662488939584870046969669120000000000000000) (A := fun i => ExtD.bitHeight 11 1513471 3 3 600000 (z_k11_n05_001 i)) (Z := z_k11_n05_001) (D := D_k11_n05_001) (t := plan_k11_n05_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_001 htracks
  exact hp.trans (price_k11_n05_001 hdet)

#print axioms rows_k11_n05_001

#print axioms normalized_k11_n05_001

#print axioms height_k11_n05_001

#print axioms evaluate_k11_n05_001

#print axioms chopped_k11_n05_001

#print axioms price_k11_n05_001

#print axioms sheet_k11_n05_001

def z_k11_n05_002 : intRows 5 := ![![14268,21433,21433,21433,21433],![16432,20892,20892,20892,20892],![14809,20892,21433,21433,21433],![15350,20892,20892,21433,21433],![15350,20892,20892,20892,21974]]

def a_k11_n05_002 : digs 5 := ![2604600000000000,2604600000000000,2604600000000000,2604600000000000,2604600000000000]

def plan_k11_n05_002 : MidPlan 5 3 := (.node 0 1 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k11_n05_002 : ∀ i, ∑ j, z_k11_n05_002 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_002 : normalized (scaleRows 100000 z_k11_n05_002) :=
  normalized_of_rows (by decide) rows_k11_n05_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_002 : a_k11_n05_002 = fun i => ExtD.bitHeight 11 18290559 1 5 100000 (z_k11_n05_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_002 : wideNumer (10^18) plan_k11_n05_002 100000 z_k11_n05_002 a_k11_n05_002 = some 4418231075060903960529292470353479680000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_002 : Chopped (scaleRows 100000 z_k11_n05_002) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 1 5 100000 (z_k11_n05_002 i))) ((4418231075060903960529292470353479680000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_002]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_002

theorem price_k11_n05_002 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_002)).det = (-17132433552200000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_002) * (normVol 4 * ((4418231075060903960529292470353479680000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (814825260:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_002 hdet (by decide +kernel)

theorem sheet_k11_n05_002 (hf : FiniteKK 11 4) {D_k11_n05_002 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_002)
    (hasc : D_k11_n05_002 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_002, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 1 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_002)).det = (-17132433552200000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_002) ∩ D_k11_n05_002) ≤ (814825260:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_002 100000 z_k11_n05_002 (fun i => ExtD.bitHeight 11 18290559 1 5 100000 (z_k11_n05_002 i)) = some 4418231075060903960529292470353479680000000000000000000000 := by
    rw [←height_k11_n05_002]
    exact evaluate_k11_n05_002
  have htracks : tracks 11 D_k11_n05_002 (scaleRows 100000 z_k11_n05_002) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 1 5 100000 (z_k11_n05_002 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 1) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_002) (D := D_k11_n05_002)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_002 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 4418231075060903960529292470353479680000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 1 5 100000 (z_k11_n05_002 i)) (Z := z_k11_n05_002) (D := D_k11_n05_002) (t := plan_k11_n05_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_002 htracks
  exact hp.trans (price_k11_n05_002 hdet)

#print axioms rows_k11_n05_002

#print axioms normalized_k11_n05_002

#print axioms height_k11_n05_002

#print axioms evaluate_k11_n05_002

#print axioms chopped_k11_n05_002

#print axioms price_k11_n05_002

#print axioms sheet_k11_n05_002

def z_k11_n05_003 : intRows 5 := ![![16432,20892,20892,20892,20892],![14809,20892,21433,21433,21433],![15350,20892,20892,21433,21433],![15350,20892,20892,20892,21974],![15442,20800,20892,20892,21974]]

def a_k11_n05_003 : digs 5 := ![-3162600000000000,-3162600000000000,-3162600000000000,-3162600000000000,-3162600000000000]

def plan_k11_n05_003 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k11_n05_003 : ∀ i, ∑ j, z_k11_n05_003 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_003 : normalized (scaleRows 100000 z_k11_n05_003) :=
  normalized_of_rows (by decide) rows_k11_n05_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_003 : a_k11_n05_003 = fun i => ExtD.bitHeight 11 18290559 2 5 100000 (z_k11_n05_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_003 : wideNumer (10^18) plan_k11_n05_003 100000 z_k11_n05_003 a_k11_n05_003 = some 6286993498964493373082867886262625280000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_003 : Chopped (scaleRows 100000 z_k11_n05_003) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 2 5 100000 (z_k11_n05_003 i))) ((6286993498964493373082867886262625280000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_003]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_003

theorem price_k11_n05_003 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_003)).det = (2913463746400000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_003) * (normVol 4 * ((6286993498964493373082867886262625280000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (197173993:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_003 hdet (by decide +kernel)

theorem sheet_k11_n05_003 (hf : FiniteKK 11 4) {D_k11_n05_003 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_003)
    (hasc : D_k11_n05_003 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_003, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 2 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_003)).det = (2913463746400000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_003) ∩ D_k11_n05_003) ≤ (197173993:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_003 100000 z_k11_n05_003 (fun i => ExtD.bitHeight 11 18290559 2 5 100000 (z_k11_n05_003 i)) = some 6286993498964493373082867886262625280000000000000000000000 := by
    rw [←height_k11_n05_003]
    exact evaluate_k11_n05_003
  have htracks : tracks 11 D_k11_n05_003 (scaleRows 100000 z_k11_n05_003) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 2 5 100000 (z_k11_n05_003 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_003) (D := D_k11_n05_003)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_003 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 6286993498964493373082867886262625280000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 2 5 100000 (z_k11_n05_003 i)) (Z := z_k11_n05_003) (D := D_k11_n05_003) (t := plan_k11_n05_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_003 htracks
  exact hp.trans (price_k11_n05_003 hdet)

#print axioms rows_k11_n05_003

#print axioms normalized_k11_n05_003

#print axioms height_k11_n05_003

#print axioms evaluate_k11_n05_003

#print axioms chopped_k11_n05_003

#print axioms price_k11_n05_003

#print axioms sheet_k11_n05_003

def z_k11_n05_004 : intRows 5 := ![![16432,20892,20892,20892,20892],![14809,20892,21433,21433,21433],![15350,20892,20892,21433,21433],![15442,20800,20892,21433,21433],![15442,20800,20892,20892,21974]]

def a_k11_n05_004 : digs 5 := ![-3162600000000000,-3162600000000000,-3162600000000000,-3162600000000000,-3162600000000000]

def plan_k11_n05_004 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k11_n05_004 : ∀ i, ∑ j, z_k11_n05_004 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_004 : normalized (scaleRows 100000 z_k11_n05_004) :=
  normalized_of_rows (by decide) rows_k11_n05_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_004 : a_k11_n05_004 = fun i => ExtD.bitHeight 11 18290559 2 5 100000 (z_k11_n05_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_004 : wideNumer (10^18) plan_k11_n05_004 100000 z_k11_n05_004 a_k11_n05_004 = some 6269073609142074569658646720529341440000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_004 : Chopped (scaleRows 100000 z_k11_n05_004) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 2 5 100000 (z_k11_n05_004 i))) ((6269073609142074569658646720529341440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_004]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_004

theorem price_k11_n05_004 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_004)).det = (-2913463746400000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_004) * (normVol 4 * ((6269073609142074569658646720529341440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (196611986:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_004 hdet (by decide +kernel)

theorem sheet_k11_n05_004 (hf : FiniteKK 11 4) {D_k11_n05_004 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_004)
    (hasc : D_k11_n05_004 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_004, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 2 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_004)).det = (-2913463746400000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_004) ∩ D_k11_n05_004) ≤ (196611986:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_004 100000 z_k11_n05_004 (fun i => ExtD.bitHeight 11 18290559 2 5 100000 (z_k11_n05_004 i)) = some 6269073609142074569658646720529341440000000000000000000000 := by
    rw [←height_k11_n05_004]
    exact evaluate_k11_n05_004
  have htracks : tracks 11 D_k11_n05_004 (scaleRows 100000 z_k11_n05_004) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 2 5 100000 (z_k11_n05_004 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_004) (D := D_k11_n05_004)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_004 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 6269073609142074569658646720529341440000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 2 5 100000 (z_k11_n05_004 i)) (Z := z_k11_n05_004) (D := D_k11_n05_004) (t := plan_k11_n05_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_004 htracks
  exact hp.trans (price_k11_n05_004 hdet)

#print axioms rows_k11_n05_004

#print axioms normalized_k11_n05_004

#print axioms height_k11_n05_004

#print axioms evaluate_k11_n05_004

#print axioms chopped_k11_n05_004

#print axioms price_k11_n05_004

#print axioms sheet_k11_n05_004

def z_k11_n05_005 : intRows 5 := ![![16432,20892,20892,20892,20892],![14809,20892,21433,21433,21433],![14901,20800,21433,21433,21433],![15442,20800,20892,21433,21433],![15442,20800,20892,20892,21974]]

def a_k11_n05_005 : digs 5 := ![-3162600000000000,-3162600000000000,-3162600000000000,-3162600000000000,-3162600000000000]

def plan_k11_n05_005 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k11_n05_005 : ∀ i, ∑ j, z_k11_n05_005 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_005 : normalized (scaleRows 100000 z_k11_n05_005) :=
  normalized_of_rows (by decide) rows_k11_n05_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_005 : a_k11_n05_005 = fun i => ExtD.bitHeight 11 18290559 2 5 100000 (z_k11_n05_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_005 : wideNumer (10^18) plan_k11_n05_005 100000 z_k11_n05_005 a_k11_n05_005 = some 6354183407293024059399659031443742720000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_005 : Chopped (scaleRows 100000 z_k11_n05_005) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 2 5 100000 (z_k11_n05_005 i))) ((6354183407293024059399659031443742720000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_005]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_005

theorem price_k11_n05_005 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_005)).det = (2913463746400000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_005) * (normVol 4 * ((6354183407293024059399659031443742720000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (199281217:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_005 hdet (by decide +kernel)

theorem sheet_k11_n05_005 (hf : FiniteKK 11 4) {D_k11_n05_005 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_005)
    (hasc : D_k11_n05_005 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_005, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 2 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_005)).det = (2913463746400000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_005) ∩ D_k11_n05_005) ≤ (199281217:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_005 100000 z_k11_n05_005 (fun i => ExtD.bitHeight 11 18290559 2 5 100000 (z_k11_n05_005 i)) = some 6354183407293024059399659031443742720000000000000000000000 := by
    rw [←height_k11_n05_005]
    exact evaluate_k11_n05_005
  have htracks : tracks 11 D_k11_n05_005 (scaleRows 100000 z_k11_n05_005) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 2 5 100000 (z_k11_n05_005 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_005) (D := D_k11_n05_005)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_005 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 6354183407293024059399659031443742720000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 2 5 100000 (z_k11_n05_005 i)) (Z := z_k11_n05_005) (D := D_k11_n05_005) (t := plan_k11_n05_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_005 htracks
  exact hp.trans (price_k11_n05_005 hdet)

#print axioms rows_k11_n05_005

#print axioms normalized_k11_n05_005

#print axioms height_k11_n05_005

#print axioms evaluate_k11_n05_005

#print axioms chopped_k11_n05_005

#print axioms price_k11_n05_005

#print axioms sheet_k11_n05_005

def z_k11_n05_006 : intRows 5 := ![![16432,20892,20892,20892,20892],![14901,20800,21433,21433,21433],![16524,20800,20892,20892,20892],![15442,20800,20892,21433,21433],![15442,20800,20892,20892,21974]]

def a_k11_n05_006 : digs 5 := ![-3162600000000000,-3162600000000000,-3162600000000000,-3162600000000000,-3162600000000000]

def plan_k11_n05_006 : MidPlan 5 3 := (.node 1 2 (.node 2 4 (.node 0 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k11_n05_006 : ∀ i, ∑ j, z_k11_n05_006 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_006 : normalized (scaleRows 100000 z_k11_n05_006) :=
  normalized_of_rows (by decide) rows_k11_n05_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_006 : a_k11_n05_006 = fun i => ExtD.bitHeight 11 18290559 2 5 100000 (z_k11_n05_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_006 : wideNumer (10^18) plan_k11_n05_006 100000 z_k11_n05_006 a_k11_n05_006 = some 6049184407032924605276035119304842240000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_006 : Chopped (scaleRows 100000 z_k11_n05_006) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 2 5 100000 (z_k11_n05_006 i))) ((6049184407032924605276035119304842240000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_006]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_006

theorem price_k11_n05_006 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_006)).det = (2913463746400000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_006) * (normVol 4 * ((6049184407032924605276035119304842240000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (189715775:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_006 hdet (by decide +kernel)

theorem sheet_k11_n05_006 (hf : FiniteKK 11 4) {D_k11_n05_006 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_006)
    (hasc : D_k11_n05_006 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_006, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 2 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_006)).det = (2913463746400000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_006) ∩ D_k11_n05_006) ≤ (189715775:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_006 100000 z_k11_n05_006 (fun i => ExtD.bitHeight 11 18290559 2 5 100000 (z_k11_n05_006 i)) = some 6049184407032924605276035119304842240000000000000000000000 := by
    rw [←height_k11_n05_006]
    exact evaluate_k11_n05_006
  have htracks : tracks 11 D_k11_n05_006 (scaleRows 100000 z_k11_n05_006) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 2 5 100000 (z_k11_n05_006 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_006) (D := D_k11_n05_006)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_006 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 6049184407032924605276035119304842240000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 2 5 100000 (z_k11_n05_006 i)) (Z := z_k11_n05_006) (D := D_k11_n05_006) (t := plan_k11_n05_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_006 htracks
  exact hp.trans (price_k11_n05_006 hdet)

#print axioms rows_k11_n05_006

#print axioms normalized_k11_n05_006

#print axioms height_k11_n05_006

#print axioms evaluate_k11_n05_006

#print axioms chopped_k11_n05_006

#print axioms price_k11_n05_006

#print axioms sheet_k11_n05_006

def z_k11_n05_007 : intRows 5 := ![![35701,35701,42866,42866,42866],![37324,37324,41784,41784,41784],![36242,36242,41784,42866,42866],![36242,36242,41784,41784,43948],![30884,41600,41784,41784,43948]]

def a_k11_n05_007 : digs 5 := ![-6325200000000000,-6325200000000000,-6325200000000000,-6325200000000000,-6325200000000000]

def plan_k11_n05_007 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k11_n05_007 : ∀ i, ∑ j, z_k11_n05_007 i j = 200000 := by
  decide +kernel

theorem normalized_k11_n05_007 : normalized (scaleRows 200000 z_k11_n05_007) :=
  normalized_of_rows (by decide) rows_k11_n05_007

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_007 : a_k11_n05_007 = fun i => ExtD.bitHeight 11 18290559 2 5 200000 (z_k11_n05_007 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_007 : wideNumer (10^18) plan_k11_n05_007 200000 z_k11_n05_007 a_k11_n05_007 = some 24425497459491333114983507290223861760000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_007 : Chopped (scaleRows 200000 z_k11_n05_007) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 11 18290559 2 5 200000 (z_k11_n05_007 i))) ((24425497459491333114983507290223861760000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k11_n05_007]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_007

theorem price_k11_n05_007 (hdet : (fullMatrix (scaleRows 200000 z_k11_n05_007)).det = (2714841522297600000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k11_n05_007) * (normVol 4 * ((24425497459491333114983507290223861760000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (5576669830:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_007 hdet (by decide +kernel)

theorem sheet_k11_n05_007 (hf : FiniteKK 11 4) {D_k11_n05_007 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_007)
    (hasc : D_k11_n05_007 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_007, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 2 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k11_n05_007)).det = (2714841522297600000:ℤ) / (200000^5:ℤ)) :
    sheet 11 (shell (scaleRows 200000 z_k11_n05_007) ∩ D_k11_n05_007) ≤ (5576669830:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_007 200000 z_k11_n05_007 (fun i => ExtD.bitHeight 11 18290559 2 5 200000 (z_k11_n05_007 i)) = some 24425497459491333114983507290223861760000000000000000000000 := by
    rw [←height_k11_n05_007]
    exact evaluate_k11_n05_007
  have htracks : tracks 11 D_k11_n05_007 (scaleRows 200000 z_k11_n05_007) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 11 18290559 2 5 200000 (z_k11_n05_007 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k11_n05_007) (D := D_k11_n05_007)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_007 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 24425497459491333114983507290223861760000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 2 5 200000 (z_k11_n05_007 i)) (Z := z_k11_n05_007) (D := D_k11_n05_007) (t := plan_k11_n05_007)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_007 htracks
  exact hp.trans (price_k11_n05_007 hdet)

#print axioms rows_k11_n05_007

#print axioms normalized_k11_n05_007

#print axioms height_k11_n05_007

#print axioms evaluate_k11_n05_007

#print axioms chopped_k11_n05_007

#print axioms price_k11_n05_007

#print axioms sheet_k11_n05_007

def z_k11_n05_008 : intRows 5 := ![![35701,35701,42866,42866,42866],![37324,37324,41784,41784,41784],![36242,36242,41784,42866,42866],![30884,41600,41784,42866,42866],![30884,41600,41784,41784,43948]]

def a_k11_n05_008 : digs 5 := ![-6325200000000000,-6325200000000000,-6325200000000000,-6325200000000000,-6325200000000000]

def plan_k11_n05_008 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k11_n05_008 : ∀ i, ∑ j, z_k11_n05_008 i j = 200000 := by
  decide +kernel

theorem normalized_k11_n05_008 : normalized (scaleRows 200000 z_k11_n05_008) :=
  normalized_of_rows (by decide) rows_k11_n05_008

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_008 : a_k11_n05_008 = fun i => ExtD.bitHeight 11 18290559 2 5 200000 (z_k11_n05_008 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_008 : wideNumer (10^18) plan_k11_n05_008 200000 z_k11_n05_008 a_k11_n05_008 = some 24519022604572344530709502891004682240000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_008 : Chopped (scaleRows 200000 z_k11_n05_008) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 11 18290559 2 5 200000 (z_k11_n05_008 i))) ((24519022604572344530709502891004682240000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k11_n05_008]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_008

theorem price_k11_n05_008 (hdet : (fullMatrix (scaleRows 200000 z_k11_n05_008)).det = (-2714841522297600000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k11_n05_008) * (normVol 4 * ((24519022604572344530709502891004682240000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (5598022880:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_008 hdet (by decide +kernel)

theorem sheet_k11_n05_008 (hf : FiniteKK 11 4) {D_k11_n05_008 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_008)
    (hasc : D_k11_n05_008 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_008, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 2 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k11_n05_008)).det = (-2714841522297600000:ℤ) / (200000^5:ℤ)) :
    sheet 11 (shell (scaleRows 200000 z_k11_n05_008) ∩ D_k11_n05_008) ≤ (5598022880:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_008 200000 z_k11_n05_008 (fun i => ExtD.bitHeight 11 18290559 2 5 200000 (z_k11_n05_008 i)) = some 24519022604572344530709502891004682240000000000000000000000 := by
    rw [←height_k11_n05_008]
    exact evaluate_k11_n05_008
  have htracks : tracks 11 D_k11_n05_008 (scaleRows 200000 z_k11_n05_008) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 11 18290559 2 5 200000 (z_k11_n05_008 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k11_n05_008) (D := D_k11_n05_008)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_008 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 24519022604572344530709502891004682240000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 2 5 200000 (z_k11_n05_008 i)) (Z := z_k11_n05_008) (D := D_k11_n05_008) (t := plan_k11_n05_008)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_008 htracks
  exact hp.trans (price_k11_n05_008 hdet)

#print axioms rows_k11_n05_008

#print axioms normalized_k11_n05_008

#print axioms height_k11_n05_008

#print axioms evaluate_k11_n05_008

#print axioms chopped_k11_n05_008

#print axioms price_k11_n05_008

#print axioms sheet_k11_n05_008

def z_k11_n05_009 : intRows 5 := ![![35701,35701,42866,42866,42866],![37324,37324,41784,41784,41784],![33048,41600,41784,41784,41784],![30884,41600,41784,42866,42866],![30884,41600,41784,41784,43948]]

def a_k11_n05_009 : digs 5 := ![-6325200000000000,-6325200000000000,-6325200000000000,-6325200000000000,-6325200000000000]

def plan_k11_n05_009 : MidPlan 5 3 := (.node 1 4 (.node 0 4 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k11_n05_009 : ∀ i, ∑ j, z_k11_n05_009 i j = 200000 := by
  decide +kernel

theorem normalized_k11_n05_009 : normalized (scaleRows 200000 z_k11_n05_009) :=
  normalized_of_rows (by decide) rows_k11_n05_009

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_009 : a_k11_n05_009 = fun i => ExtD.bitHeight 11 18290559 2 5 200000 (z_k11_n05_009 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_009 : wideNumer (10^18) plan_k11_n05_009 200000 z_k11_n05_009 a_k11_n05_009 = some 23917700132471400859382958400205537280000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_009 : Chopped (scaleRows 200000 z_k11_n05_009) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 11 18290559 2 5 200000 (z_k11_n05_009 i))) ((23917700132471400859382958400205537280000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k11_n05_009]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_009

theorem price_k11_n05_009 (hdet : (fullMatrix (scaleRows 200000 z_k11_n05_009)).det = (2166603648627200000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k11_n05_009) * (normVol 4 * ((23917700132471400859382958400205537280000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (4357986886:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_009 hdet (by decide +kernel)

theorem sheet_k11_n05_009 (hf : FiniteKK 11 4) {D_k11_n05_009 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_009)
    (hasc : D_k11_n05_009 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_009, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 2 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k11_n05_009)).det = (2166603648627200000:ℤ) / (200000^5:ℤ)) :
    sheet 11 (shell (scaleRows 200000 z_k11_n05_009) ∩ D_k11_n05_009) ≤ (4357986886:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_009 200000 z_k11_n05_009 (fun i => ExtD.bitHeight 11 18290559 2 5 200000 (z_k11_n05_009 i)) = some 23917700132471400859382958400205537280000000000000000000000 := by
    rw [←height_k11_n05_009]
    exact evaluate_k11_n05_009
  have htracks : tracks 11 D_k11_n05_009 (scaleRows 200000 z_k11_n05_009) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 11 18290559 2 5 200000 (z_k11_n05_009 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k11_n05_009) (D := D_k11_n05_009)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_009 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 23917700132471400859382958400205537280000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 2 5 200000 (z_k11_n05_009 i)) (Z := z_k11_n05_009) (D := D_k11_n05_009) (t := plan_k11_n05_009)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_009 htracks
  exact hp.trans (price_k11_n05_009 hdet)

#print axioms rows_k11_n05_009

#print axioms normalized_k11_n05_009

#print axioms height_k11_n05_009

#print axioms evaluate_k11_n05_009

#print axioms chopped_k11_n05_009

#print axioms price_k11_n05_009

#print axioms sheet_k11_n05_009

def z_k11_n05_010 : intRows 5 := ![![35701,35701,42866,42866,42866],![29802,41600,42866,42866,42866],![33048,41600,41784,41784,41784],![30884,41600,41784,42866,42866],![30884,41600,41784,41784,43948]]

def a_k11_n05_010 : digs 5 := ![-6325200000000000,-6325200000000000,-6325200000000000,-6325200000000000,-6325200000000000]

def plan_k11_n05_010 : MidPlan 5 3 := (.node 0 1 (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k11_n05_010 : ∀ i, ∑ j, z_k11_n05_010 i j = 200000 := by
  decide +kernel

theorem normalized_k11_n05_010 : normalized (scaleRows 200000 z_k11_n05_010) :=
  normalized_of_rows (by decide) rows_k11_n05_010

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_010 : a_k11_n05_010 = fun i => ExtD.bitHeight 11 18290559 2 5 200000 (z_k11_n05_010 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_010 : wideNumer (10^18) plan_k11_n05_010 200000 z_k11_n05_010 a_k11_n05_010 = some 25146378124623536773823033173987000320000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_010 : Chopped (scaleRows 200000 z_k11_n05_010) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 11 18290559 2 5 200000 (z_k11_n05_010 i))) ((25146378124623536773823033173987000320000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000) := by
  rw [←height_k11_n05_010]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_010

theorem price_k11_n05_010 (hdet : (fullMatrix (scaleRows 200000 z_k11_n05_010)).det = (-2988960459132800000:ℤ) / (200000^5:ℤ)) :
    jac (scaleRows 200000 z_k11_n05_010) * (normVol 4 * ((25146378124623536773823033173987000320000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000)) ≤
      (6320954203:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_010 hdet (by decide +kernel)

theorem sheet_k11_n05_010 (hf : FiniteKK 11 4) {D_k11_n05_010 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_010)
    (hasc : D_k11_n05_010 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_010, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 2 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 200000 z_k11_n05_010)).det = (-2988960459132800000:ℤ) / (200000^5:ℤ)) :
    sheet 11 (shell (scaleRows 200000 z_k11_n05_010) ∩ D_k11_n05_010) ≤ (6320954203:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_010 200000 z_k11_n05_010 (fun i => ExtD.bitHeight 11 18290559 2 5 200000 (z_k11_n05_010 i)) = some 25146378124623536773823033173987000320000000000000000000000 := by
    rw [←height_k11_n05_010]
    exact evaluate_k11_n05_010
  have htracks : tracks 11 D_k11_n05_010 (scaleRows 200000 z_k11_n05_010) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 11 18290559 2 5 200000 (z_k11_n05_010 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 2) (r := 5)
      (P := ExtD.parents5_3) (d := 200000) (Z := z_k11_n05_010) (D := D_k11_n05_010)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_010 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 25146378124623536773823033173987000320000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 2 5 200000 (z_k11_n05_010 i)) (Z := z_k11_n05_010) (D := D_k11_n05_010) (t := plan_k11_n05_010)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_010 htracks
  exact hp.trans (price_k11_n05_010 hdet)

#print axioms rows_k11_n05_010

#print axioms normalized_k11_n05_010

#print axioms height_k11_n05_010

#print axioms evaluate_k11_n05_010

#print axioms chopped_k11_n05_010

#print axioms price_k11_n05_010

#print axioms sheet_k11_n05_010

def z_k11_n05_011 : intRows 5 := ![![16432,20892,20892,20892,20892],![15350,20892,20892,21433,21433],![15350,20892,20892,20892,21974],![15442,20800,20892,20892,21974],![15534,20800,20800,20892,21974]]

def a_k11_n05_011 : digs 5 := ![-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000]

def plan_k11_n05_011 : MidPlan 5 3 := (.node 0 2 (.node 1 4 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 0 1 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k11_n05_011 : ∀ i, ∑ j, z_k11_n05_011 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_011 : normalized (scaleRows 100000 z_k11_n05_011) :=
  normalized_of_rows (by decide) rows_k11_n05_011

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_011 : a_k11_n05_011 = fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_011 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_011 : wideNumer (10^18) plan_k11_n05_011 100000 z_k11_n05_011 a_k11_n05_011 = some 15911728697104834986734698228118400000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_011 : Chopped (scaleRows 100000 z_k11_n05_011) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_011 i))) ((15911728697104834986734698228118400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_011]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_011

theorem price_k11_n05_011 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_011)).det = (495450396800000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_011) * (normVol 4 * ((15911728697104834986734698228118400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (84862252:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_011 hdet (by decide +kernel)

theorem sheet_k11_n05_011 (hf : FiniteKK 11 4) {D_k11_n05_011 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_011)
    (hasc : D_k11_n05_011 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_011, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_011)).det = (495450396800000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_011) ∩ D_k11_n05_011) ≤ (84862252:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_011 100000 z_k11_n05_011 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_011 i)) = some 15911728697104834986734698228118400000000000000000000000000 := by
    rw [←height_k11_n05_011]
    exact evaluate_k11_n05_011
  have htracks : tracks 11 D_k11_n05_011 (scaleRows 100000 z_k11_n05_011) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_011 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_011) (D := D_k11_n05_011)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_011 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 15911728697104834986734698228118400000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_011 i)) (Z := z_k11_n05_011) (D := D_k11_n05_011) (t := plan_k11_n05_011)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_011 htracks
  exact hp.trans (price_k11_n05_011 hdet)

#print axioms rows_k11_n05_011

#print axioms normalized_k11_n05_011

#print axioms height_k11_n05_011

#print axioms evaluate_k11_n05_011

#print axioms chopped_k11_n05_011

#print axioms price_k11_n05_011

#print axioms sheet_k11_n05_011

def z_k11_n05_012 : intRows 5 := ![![16432,20892,20892,20892,20892],![15350,20892,20892,21433,21433],![15534,20800,20800,21433,21433],![15442,20800,20892,21433,21433],![15442,20800,20892,20892,21974]]

def a_k11_n05_012 : digs 5 := ![-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000]

def plan_k11_n05_012 : MidPlan 5 3 := (.node 0 4 (.node 0 1 (.node 1 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k11_n05_012 : ∀ i, ∑ j, z_k11_n05_012 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_012 : normalized (scaleRows 100000 z_k11_n05_012) :=
  normalized_of_rows (by decide) rows_k11_n05_012

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_012 : a_k11_n05_012 = fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_012 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_012 : wideNumer (10^18) plan_k11_n05_012 100000 z_k11_n05_012 a_k11_n05_012 = some 15863564834834499349944314805907200000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_012 : Chopped (scaleRows 100000 z_k11_n05_012) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_012 i))) ((15863564834834499349944314805907200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_012]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_012

theorem price_k11_n05_012 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_012)).det = (-495450396800000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_012) * (normVol 4 * ((15863564834834499349944314805907200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (84605379:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_012 hdet (by decide +kernel)

theorem sheet_k11_n05_012 (hf : FiniteKK 11 4) {D_k11_n05_012 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_012)
    (hasc : D_k11_n05_012 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_012, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_012)).det = (-495450396800000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_012) ∩ D_k11_n05_012) ≤ (84605379:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_012 100000 z_k11_n05_012 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_012 i)) = some 15863564834834499349944314805907200000000000000000000000000 := by
    rw [←height_k11_n05_012]
    exact evaluate_k11_n05_012
  have htracks : tracks 11 D_k11_n05_012 (scaleRows 100000 z_k11_n05_012) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_012 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_012) (D := D_k11_n05_012)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_012 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 15863564834834499349944314805907200000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_012 i)) (Z := z_k11_n05_012) (D := D_k11_n05_012) (t := plan_k11_n05_012)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_012 htracks
  exact hp.trans (price_k11_n05_012 hdet)

#print axioms rows_k11_n05_012

#print axioms normalized_k11_n05_012

#print axioms height_k11_n05_012

#print axioms evaluate_k11_n05_012

#print axioms chopped_k11_n05_012

#print axioms price_k11_n05_012

#print axioms sheet_k11_n05_012

def z_k11_n05_013 : intRows 5 := ![![16432,20892,20892,20892,20892],![15350,20892,20892,21433,21433],![15534,20800,20800,21433,21433],![15442,20800,20892,20892,21974],![15534,20800,20800,20892,21974]]

def a_k11_n05_013 : digs 5 := ![-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000]

def plan_k11_n05_013 : MidPlan 5 3 := (.node 0 3 (.node 0 1 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 4 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k11_n05_013 : ∀ i, ∑ j, z_k11_n05_013 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_013 : normalized (scaleRows 100000 z_k11_n05_013) :=
  normalized_of_rows (by decide) rows_k11_n05_013

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_013 : a_k11_n05_013 = fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_013 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_013 : wideNumer (10^18) plan_k11_n05_013 100000 z_k11_n05_013 a_k11_n05_013 = some 15823632193605253851155497712880000000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_013 : Chopped (scaleRows 100000 z_k11_n05_013) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_013 i))) ((15823632193605253851155497712880000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_013]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_013

theorem price_k11_n05_013 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_013)).det = (-495450396800000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_013) * (normVol 4 * ((15823632193605253851155497712880000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (84392405:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_013 hdet (by decide +kernel)

theorem sheet_k11_n05_013 (hf : FiniteKK 11 4) {D_k11_n05_013 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_013)
    (hasc : D_k11_n05_013 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_013, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_013)).det = (-495450396800000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_013) ∩ D_k11_n05_013) ≤ (84392405:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_013 100000 z_k11_n05_013 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_013 i)) = some 15823632193605253851155497712880000000000000000000000000000 := by
    rw [←height_k11_n05_013]
    exact evaluate_k11_n05_013
  have htracks : tracks 11 D_k11_n05_013 (scaleRows 100000 z_k11_n05_013) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_013 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_013) (D := D_k11_n05_013)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_013 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 15823632193605253851155497712880000000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_013 i)) (Z := z_k11_n05_013) (D := D_k11_n05_013) (t := plan_k11_n05_013)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_013 htracks
  exact hp.trans (price_k11_n05_013 hdet)

#print axioms rows_k11_n05_013

#print axioms normalized_k11_n05_013

#print axioms height_k11_n05_013

#print axioms evaluate_k11_n05_013

#print axioms chopped_k11_n05_013

#print axioms price_k11_n05_013

#print axioms sheet_k11_n05_013

def z_k11_n05_014 : intRows 5 := ![![16432,20892,20892,20892,20892],![15534,20800,20800,21433,21433],![16524,20800,20892,20892,20892],![15442,20800,20892,21433,21433],![15442,20800,20892,20892,21974]]

def a_k11_n05_014 : digs 5 := ![-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000]

def plan_k11_n05_014 : MidPlan 5 3 := (.node 2 4 (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 2 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)))

theorem rows_k11_n05_014 : ∀ i, ∑ j, z_k11_n05_014 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_014 : normalized (scaleRows 100000 z_k11_n05_014) :=
  normalized_of_rows (by decide) rows_k11_n05_014

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_014 : a_k11_n05_014 = fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_014 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_014 : wideNumer (10^18) plan_k11_n05_014 100000 z_k11_n05_014 a_k11_n05_014 = some 15351382651768771751460529882185600000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_014 : Chopped (scaleRows 100000 z_k11_n05_014) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_014 i))) ((15351382651768771751460529882185600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_014]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_014

theorem price_k11_n05_014 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_014)).det = (-495450396800000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_014) * (normVol 4 * ((15351382651768771751460529882185600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (81873750:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_014 hdet (by decide +kernel)

theorem sheet_k11_n05_014 (hf : FiniteKK 11 4) {D_k11_n05_014 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_014)
    (hasc : D_k11_n05_014 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_014, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_014)).det = (-495450396800000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_014) ∩ D_k11_n05_014) ≤ (81873750:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_014 100000 z_k11_n05_014 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_014 i)) = some 15351382651768771751460529882185600000000000000000000000000 := by
    rw [←height_k11_n05_014]
    exact evaluate_k11_n05_014
  have htracks : tracks 11 D_k11_n05_014 (scaleRows 100000 z_k11_n05_014) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_014 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_014) (D := D_k11_n05_014)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_014 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 15351382651768771751460529882185600000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_014 i)) (Z := z_k11_n05_014) (D := D_k11_n05_014) (t := plan_k11_n05_014)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_014 htracks
  exact hp.trans (price_k11_n05_014 hdet)

#print axioms rows_k11_n05_014

#print axioms normalized_k11_n05_014

#print axioms height_k11_n05_014

#print axioms evaluate_k11_n05_014

#print axioms chopped_k11_n05_014

#print axioms price_k11_n05_014

#print axioms sheet_k11_n05_014

def z_k11_n05_015 : intRows 5 := ![![16432,20892,20892,20892,20892],![15534,20800,20800,21433,21433],![16524,20800,20892,20892,20892],![15442,20800,20892,20892,21974],![15534,20800,20800,20892,21974]]

def a_k11_n05_015 : digs 5 := ![-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000]

def plan_k11_n05_015 : MidPlan 5 3 := (.node 2 3 (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 2 4 (.node 0 4 .leaf .leaf) (.node 1 2 .leaf .leaf)))

theorem rows_k11_n05_015 : ∀ i, ∑ j, z_k11_n05_015 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_015 : normalized (scaleRows 100000 z_k11_n05_015) :=
  normalized_of_rows (by decide) rows_k11_n05_015

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_015 : a_k11_n05_015 = fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_015 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_015 : wideNumer (10^18) plan_k11_n05_015 100000 z_k11_n05_015 a_k11_n05_015 = some 15312021164283268046363466421065600000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_015 : Chopped (scaleRows 100000 z_k11_n05_015) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_015 i))) ((15312021164283268046363466421065600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_015]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_015

theorem price_k11_n05_015 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_015)).det = (-495450396800000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_015) * (normVol 4 * ((15312021164283268046363466421065600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (81663823:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_015 hdet (by decide +kernel)

theorem sheet_k11_n05_015 (hf : FiniteKK 11 4) {D_k11_n05_015 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_015)
    (hasc : D_k11_n05_015 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_015, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_015)).det = (-495450396800000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_015) ∩ D_k11_n05_015) ≤ (81663823:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_015 100000 z_k11_n05_015 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_015 i)) = some 15312021164283268046363466421065600000000000000000000000000 := by
    rw [←height_k11_n05_015]
    exact evaluate_k11_n05_015
  have htracks : tracks 11 D_k11_n05_015 (scaleRows 100000 z_k11_n05_015) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_015 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_015) (D := D_k11_n05_015)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_015 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 15312021164283268046363466421065600000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_015 i)) (Z := z_k11_n05_015) (D := D_k11_n05_015) (t := plan_k11_n05_015)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_015 htracks
  exact hp.trans (price_k11_n05_015 hdet)

#print axioms rows_k11_n05_015

#print axioms normalized_k11_n05_015

#print axioms height_k11_n05_015

#print axioms evaluate_k11_n05_015

#print axioms chopped_k11_n05_015

#print axioms price_k11_n05_015

#print axioms sheet_k11_n05_015

def z_k11_n05_016 : intRows 5 := ![![16432,20892,20892,20892,20892],![15534,20800,20800,21433,21433],![16524,20800,20892,20892,20892],![16616,20800,20800,20892,20892],![15534,20800,20800,20892,21974]]

def a_k11_n05_016 : digs 5 := ![-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000]

def plan_k11_n05_016 : MidPlan 5 3 := (.node 3 4 (.node 2 4 (.node 0 4 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 3 (.node 3 4 .leaf .leaf) (.node 1 2 .leaf .leaf)))

theorem rows_k11_n05_016 : ∀ i, ∑ j, z_k11_n05_016 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_016 : normalized (scaleRows 100000 z_k11_n05_016) :=
  normalized_of_rows (by decide) rows_k11_n05_016

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_016 : a_k11_n05_016 = fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_016 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_016 : wideNumer (10^18) plan_k11_n05_016 100000 z_k11_n05_016 a_k11_n05_016 = some 14817264588154717799718118609526400000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_016 : Chopped (scaleRows 100000 z_k11_n05_016) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_016 i))) ((14817264588154717799718118609526400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_016]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_016

theorem price_k11_n05_016 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_016)).det = (495450396800000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_016) * (normVol 4 * ((14817264588154717799718118609526400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (79025130:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_016 hdet (by decide +kernel)

theorem sheet_k11_n05_016 (hf : FiniteKK 11 4) {D_k11_n05_016 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_016)
    (hasc : D_k11_n05_016 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_016, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_016)).det = (495450396800000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_016) ∩ D_k11_n05_016) ≤ (79025130:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_016 100000 z_k11_n05_016 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_016 i)) = some 14817264588154717799718118609526400000000000000000000000000 := by
    rw [←height_k11_n05_016]
    exact evaluate_k11_n05_016
  have htracks : tracks 11 D_k11_n05_016 (scaleRows 100000 z_k11_n05_016) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_016 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_016) (D := D_k11_n05_016)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_016 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 14817264588154717799718118609526400000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_016 i)) (Z := z_k11_n05_016) (D := D_k11_n05_016) (t := plan_k11_n05_016)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_016 htracks
  exact hp.trans (price_k11_n05_016 hdet)

#print axioms rows_k11_n05_016

#print axioms normalized_k11_n05_016

#print axioms height_k11_n05_016

#print axioms evaluate_k11_n05_016

#print axioms chopped_k11_n05_016

#print axioms price_k11_n05_016

#print axioms sheet_k11_n05_016

def z_k11_n05_017 : intRows 5 := ![![18662,18662,20892,20892,20892],![15534,20800,20800,21433,21433],![16524,20800,20892,20892,20892],![15442,20800,20892,21433,21433],![15442,20800,20892,20892,21974]]

def a_k11_n05_017 : digs 5 := ![-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000]

def plan_k11_n05_017 : MidPlan 5 3 := (.node 0 4 (.node 0 3 (.node 2 4 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k11_n05_017 : ∀ i, ∑ j, z_k11_n05_017 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_017 : normalized (scaleRows 100000 z_k11_n05_017) :=
  normalized_of_rows (by decide) rows_k11_n05_017

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_017 : a_k11_n05_017 = fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_017 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_017 : wideNumer (10^18) plan_k11_n05_017 100000 z_k11_n05_017 a_k11_n05_017 = some 15249166910816127515263685664374400000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_017 : Chopped (scaleRows 100000 z_k11_n05_017) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_017 i))) ((15249166910816127515263685664374400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_017]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_017

theorem price_k11_n05_017 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_017)).det = (11513836395200000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_017) * (normVol 4 * ((15249166910816127515263685664374400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (1890005962:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_017 hdet (by decide +kernel)

theorem sheet_k11_n05_017 (hf : FiniteKK 11 4) {D_k11_n05_017 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_017)
    (hasc : D_k11_n05_017 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_017, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_017)).det = (11513836395200000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_017) ∩ D_k11_n05_017) ≤ (1890005962:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_017 100000 z_k11_n05_017 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_017 i)) = some 15249166910816127515263685664374400000000000000000000000000 := by
    rw [←height_k11_n05_017]
    exact evaluate_k11_n05_017
  have htracks : tracks 11 D_k11_n05_017 (scaleRows 100000 z_k11_n05_017) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_017 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_017) (D := D_k11_n05_017)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_017 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 15249166910816127515263685664374400000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_017 i)) (Z := z_k11_n05_017) (D := D_k11_n05_017) (t := plan_k11_n05_017)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_017 htracks
  exact hp.trans (price_k11_n05_017 hdet)

#print axioms rows_k11_n05_017

#print axioms normalized_k11_n05_017

#print axioms height_k11_n05_017

#print axioms evaluate_k11_n05_017

#print axioms chopped_k11_n05_017

#print axioms price_k11_n05_017

#print axioms sheet_k11_n05_017

def z_k11_n05_018 : intRows 5 := ![![18662,18662,20892,20892,20892],![15534,20800,20800,21433,21433],![16524,20800,20892,20892,20892],![15442,20800,20892,20892,21974],![15534,20800,20800,20892,21974]]

def a_k11_n05_018 : digs 5 := ![-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000]

def plan_k11_n05_018 : MidPlan 5 3 := (.node 0 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 4 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k11_n05_018 : ∀ i, ∑ j, z_k11_n05_018 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_018 : normalized (scaleRows 100000 z_k11_n05_018) :=
  normalized_of_rows (by decide) rows_k11_n05_018

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_018 : a_k11_n05_018 = fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_018 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_018 : wideNumer (10^18) plan_k11_n05_018 100000 z_k11_n05_018 a_k11_n05_018 = some 15209992549045241177300482050374400000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_018 : Chopped (scaleRows 100000 z_k11_n05_018) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_018 i))) ((15209992549045241177300482050374400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_018]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_018

theorem price_k11_n05_018 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_018)).det = (11513836395200000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_018) * (normVol 4 * ((15209992549045241177300482050374400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (1885150629:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_018 hdet (by decide +kernel)

theorem sheet_k11_n05_018 (hf : FiniteKK 11 4) {D_k11_n05_018 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_018)
    (hasc : D_k11_n05_018 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_018, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_018)).det = (11513836395200000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_018) ∩ D_k11_n05_018) ≤ (1885150629:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_018 100000 z_k11_n05_018 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_018 i)) = some 15209992549045241177300482050374400000000000000000000000000 := by
    rw [←height_k11_n05_018]
    exact evaluate_k11_n05_018
  have htracks : tracks 11 D_k11_n05_018 (scaleRows 100000 z_k11_n05_018) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_018 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_018) (D := D_k11_n05_018)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_018 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 15209992549045241177300482050374400000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_018 i)) (Z := z_k11_n05_018) (D := D_k11_n05_018) (t := plan_k11_n05_018)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_018 htracks
  exact hp.trans (price_k11_n05_018 hdet)

#print axioms rows_k11_n05_018

#print axioms normalized_k11_n05_018

#print axioms height_k11_n05_018

#print axioms evaluate_k11_n05_018

#print axioms chopped_k11_n05_018

#print axioms price_k11_n05_018

#print axioms sheet_k11_n05_018

def z_k11_n05_019 : intRows 5 := ![![18662,18662,20892,20892,20892],![15534,20800,20800,21433,21433],![16524,20800,20892,20892,20892],![16616,20800,20800,20892,20892],![15534,20800,20800,20892,21974]]

def a_k11_n05_019 : digs 5 := ![-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000]

def plan_k11_n05_019 : MidPlan 5 3 := (.node 0 4 (.node 0 1 (.node 3 4 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k11_n05_019 : ∀ i, ∑ j, z_k11_n05_019 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_019 : normalized (scaleRows 100000 z_k11_n05_019) :=
  normalized_of_rows (by decide) rows_k11_n05_019

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_019 : a_k11_n05_019 = fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_019 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_019 : wideNumer (10^18) plan_k11_n05_019 100000 z_k11_n05_019 a_k11_n05_019 = some 14725134399417250786997357570400000000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_019 : Chopped (scaleRows 100000 z_k11_n05_019) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_019 i))) ((14725134399417250786997357570400000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_019]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_019

theorem price_k11_n05_019 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_019)).det = (-11513836395200000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_019) * (normVol 4 * ((14725134399417250786997357570400000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (1825056540:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_019 hdet (by decide +kernel)

theorem sheet_k11_n05_019 (hf : FiniteKK 11 4) {D_k11_n05_019 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_019)
    (hasc : D_k11_n05_019 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_019, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_019)).det = (-11513836395200000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_019) ∩ D_k11_n05_019) ≤ (1825056540:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_019 100000 z_k11_n05_019 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_019 i)) = some 14725134399417250786997357570400000000000000000000000000000 := by
    rw [←height_k11_n05_019]
    exact evaluate_k11_n05_019
  have htracks : tracks 11 D_k11_n05_019 (scaleRows 100000 z_k11_n05_019) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_019 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_019) (D := D_k11_n05_019)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_019 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 14725134399417250786997357570400000000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_019 i)) (Z := z_k11_n05_019) (D := D_k11_n05_019) (t := plan_k11_n05_019)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_019 htracks
  exact hp.trans (price_k11_n05_019 hdet)

#print axioms rows_k11_n05_019

#print axioms normalized_k11_n05_019

#print axioms height_k11_n05_019

#print axioms evaluate_k11_n05_019

#print axioms chopped_k11_n05_019

#print axioms price_k11_n05_019

#print axioms sheet_k11_n05_019

def z_k11_n05_020 : intRows 5 := ![![18662,18662,20892,20892,20892],![18121,18121,20892,21433,21433],![15534,20800,20800,21433,21433],![15442,20800,20892,21433,21433],![15442,20800,20892,20892,21974]]

def a_k11_n05_020 : digs 5 := ![-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000]

def plan_k11_n05_020 : MidPlan 5 3 := (.node 0 4 (.node 1 4 (.node 0 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k11_n05_020 : ∀ i, ∑ j, z_k11_n05_020 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_020 : normalized (scaleRows 100000 z_k11_n05_020) :=
  normalized_of_rows (by decide) rows_k11_n05_020

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_020 : a_k11_n05_020 = fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_020 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_020 : wideNumer (10^18) plan_k11_n05_020 100000 z_k11_n05_020 a_k11_n05_020 = some 15627608865814724192876159856009600000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_020 : Chopped (scaleRows 100000 z_k11_n05_020) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_020 i))) ((15627608865814724192876159856009600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_020]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_020

theorem price_k11_n05_020 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_020)).det = (14427300141600000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_020) * (normVol 4 * ((15627608865814724192876159856009600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (2427026966:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_020 hdet (by decide +kernel)

theorem sheet_k11_n05_020 (hf : FiniteKK 11 4) {D_k11_n05_020 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_020)
    (hasc : D_k11_n05_020 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_020, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_020)).det = (14427300141600000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_020) ∩ D_k11_n05_020) ≤ (2427026966:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_020 100000 z_k11_n05_020 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_020 i)) = some 15627608865814724192876159856009600000000000000000000000000 := by
    rw [←height_k11_n05_020]
    exact evaluate_k11_n05_020
  have htracks : tracks 11 D_k11_n05_020 (scaleRows 100000 z_k11_n05_020) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_020 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_020) (D := D_k11_n05_020)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_020 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 15627608865814724192876159856009600000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_020 i)) (Z := z_k11_n05_020) (D := D_k11_n05_020) (t := plan_k11_n05_020)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_020 htracks
  exact hp.trans (price_k11_n05_020 hdet)

#print axioms rows_k11_n05_020

#print axioms normalized_k11_n05_020

#print axioms height_k11_n05_020

#print axioms evaluate_k11_n05_020

#print axioms chopped_k11_n05_020

#print axioms price_k11_n05_020

#print axioms sheet_k11_n05_020

def z_k11_n05_021 : intRows 5 := ![![18662,18662,20892,20892,20892],![18121,18121,20892,21433,21433],![15534,20800,20800,21433,21433],![15442,20800,20892,20892,21974],![15534,20800,20800,20892,21974]]

def a_k11_n05_021 : digs 5 := ![-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000]

def plan_k11_n05_021 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k11_n05_021 : ∀ i, ∑ j, z_k11_n05_021 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_021 : normalized (scaleRows 100000 z_k11_n05_021) :=
  normalized_of_rows (by decide) rows_k11_n05_021

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_021 : a_k11_n05_021 = fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_021 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_021 : wideNumer (10^18) plan_k11_n05_021 100000 z_k11_n05_021 a_k11_n05_021 = some 15588024777206911737877369308998400000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_021 : Chopped (scaleRows 100000 z_k11_n05_021) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_021 i))) ((15588024777206911737877369308998400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_021]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_021

theorem price_k11_n05_021 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_021)).det = (14427300141600000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_021) * (normVol 4 * ((15588024777206911737877369308998400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (2420879407:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_021 hdet (by decide +kernel)

theorem sheet_k11_n05_021 (hf : FiniteKK 11 4) {D_k11_n05_021 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_021)
    (hasc : D_k11_n05_021 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_021, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_021)).det = (14427300141600000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_021) ∩ D_k11_n05_021) ≤ (2420879407:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_021 100000 z_k11_n05_021 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_021 i)) = some 15588024777206911737877369308998400000000000000000000000000 := by
    rw [←height_k11_n05_021]
    exact evaluate_k11_n05_021
  have htracks : tracks 11 D_k11_n05_021 (scaleRows 100000 z_k11_n05_021) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_021 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_021) (D := D_k11_n05_021)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_021 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 15588024777206911737877369308998400000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_021 i)) (Z := z_k11_n05_021) (D := D_k11_n05_021) (t := plan_k11_n05_021)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_021 htracks
  exact hp.trans (price_k11_n05_021 hdet)

#print axioms rows_k11_n05_021

#print axioms normalized_k11_n05_021

#print axioms height_k11_n05_021

#print axioms evaluate_k11_n05_021

#print axioms chopped_k11_n05_021

#print axioms price_k11_n05_021

#print axioms sheet_k11_n05_021

def z_k11_n05_022 : intRows 5 := ![![18662,18662,20892,20892,20892],![18121,18121,20892,21433,21433],![18121,18121,20892,20892,21974],![15442,20800,20892,20892,21974],![15534,20800,20800,20892,21974]]

def a_k11_n05_022 : digs 5 := ![-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000]

def plan_k11_n05_022 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k11_n05_022 : ∀ i, ∑ j, z_k11_n05_022 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_022 : normalized (scaleRows 100000 z_k11_n05_022) :=
  normalized_of_rows (by decide) rows_k11_n05_022

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_022 : a_k11_n05_022 = fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_022 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_022 : wideNumer (10^18) plan_k11_n05_022 100000 z_k11_n05_022 a_k11_n05_022 = some 15565095952761229069683708129772800000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_022 : Chopped (scaleRows 100000 z_k11_n05_022) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_022 i))) ((15565095952761229069683708129772800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_022]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_022

theorem price_k11_n05_022 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_022)).det = (-14427300141600000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_022) * (normVol 4 * ((15565095952761229069683708129772800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (2417318474:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_022 hdet (by decide +kernel)

theorem sheet_k11_n05_022 (hf : FiniteKK 11 4) {D_k11_n05_022 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_022)
    (hasc : D_k11_n05_022 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_022, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_022)).det = (-14427300141600000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_022) ∩ D_k11_n05_022) ≤ (2417318474:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_022 100000 z_k11_n05_022 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_022 i)) = some 15565095952761229069683708129772800000000000000000000000000 := by
    rw [←height_k11_n05_022]
    exact evaluate_k11_n05_022
  have htracks : tracks 11 D_k11_n05_022 (scaleRows 100000 z_k11_n05_022) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_022 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_022) (D := D_k11_n05_022)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_022 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 15565095952761229069683708129772800000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_022 i)) (Z := z_k11_n05_022) (D := D_k11_n05_022) (t := plan_k11_n05_022)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_022 htracks
  exact hp.trans (price_k11_n05_022 hdet)

#print axioms rows_k11_n05_022

#print axioms normalized_k11_n05_022

#print axioms height_k11_n05_022

#print axioms evaluate_k11_n05_022

#print axioms chopped_k11_n05_022

#print axioms price_k11_n05_022

#print axioms sheet_k11_n05_022

def z_k11_n05_023 : intRows 5 := ![![18662,18662,20892,20892,20892],![18121,18121,20892,21433,21433],![18121,18121,20892,20892,21974],![15534,20800,20800,20892,21974],![18167,18167,20800,20892,21974]]

def a_k11_n05_023 : digs 5 := ![-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000]

def plan_k11_n05_023 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k11_n05_023 : ∀ i, ∑ j, z_k11_n05_023 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_023 : normalized (scaleRows 100000 z_k11_n05_023) :=
  normalized_of_rows (by decide) rows_k11_n05_023

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_023 : a_k11_n05_023 = fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_023 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_023 : wideNumer (10^18) plan_k11_n05_023 100000 z_k11_n05_023 a_k11_n05_023 = some 15472758728381524488052685291865600000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_023 : Chopped (scaleRows 100000 z_k11_n05_023) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_023 i))) ((15472758728381524488052685291865600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_023]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_023

theorem price_k11_n05_023 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_023)).det = (-14179574943200000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_023) * (normVol 4 * ((15472758728381524488052685291865600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (2361717609:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_023 hdet (by decide +kernel)

theorem sheet_k11_n05_023 (hf : FiniteKK 11 4) {D_k11_n05_023 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_023)
    (hasc : D_k11_n05_023 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_023, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_023)).det = (-14179574943200000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_023) ∩ D_k11_n05_023) ≤ (2361717609:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_023 100000 z_k11_n05_023 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_023 i)) = some 15472758728381524488052685291865600000000000000000000000000 := by
    rw [←height_k11_n05_023]
    exact evaluate_k11_n05_023
  have htracks : tracks 11 D_k11_n05_023 (scaleRows 100000 z_k11_n05_023) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_023 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_023) (D := D_k11_n05_023)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_023 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 15472758728381524488052685291865600000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_023 i)) (Z := z_k11_n05_023) (D := D_k11_n05_023) (t := plan_k11_n05_023)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_023 htracks
  exact hp.trans (price_k11_n05_023 hdet)

#print axioms rows_k11_n05_023

#print axioms normalized_k11_n05_023

#print axioms height_k11_n05_023

#print axioms evaluate_k11_n05_023

#print axioms chopped_k11_n05_023

#print axioms price_k11_n05_023

#print axioms sheet_k11_n05_023

def z_k11_n05_024 : intRows 5 := ![![18662,18662,20892,20892,20892],![18121,18121,20892,21433,21433],![15534,20800,20800,21433,21433],![15534,20800,20800,20892,21974],![18167,18167,20800,20892,21974]]

def a_k11_n05_024 : digs 5 := ![-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000]

def plan_k11_n05_024 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 2 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 2 4 .leaf .leaf)))

theorem rows_k11_n05_024 : ∀ i, ∑ j, z_k11_n05_024 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_024 : normalized (scaleRows 100000 z_k11_n05_024) :=
  normalized_of_rows (by decide) rows_k11_n05_024

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_024 : a_k11_n05_024 = fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_024 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_024 : wideNumer (10^18) plan_k11_n05_024 100000 z_k11_n05_024 a_k11_n05_024 = some 15484438526126719401493844627203200000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_024 : Chopped (scaleRows 100000 z_k11_n05_024) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_024 i))) ((15484438526126719401493844627203200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_024]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_024

theorem price_k11_n05_024 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_024)).det = (14179574943200000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_024) * (normVol 4 * ((15484438526126719401493844627203200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (2363500380:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_024 hdet (by decide +kernel)

theorem sheet_k11_n05_024 (hf : FiniteKK 11 4) {D_k11_n05_024 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_024)
    (hasc : D_k11_n05_024 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_024, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_024)).det = (14179574943200000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_024) ∩ D_k11_n05_024) ≤ (2363500380:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_024 100000 z_k11_n05_024 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_024 i)) = some 15484438526126719401493844627203200000000000000000000000000 := by
    rw [←height_k11_n05_024]
    exact evaluate_k11_n05_024
  have htracks : tracks 11 D_k11_n05_024 (scaleRows 100000 z_k11_n05_024) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_024 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_024) (D := D_k11_n05_024)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_024 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 15484438526126719401493844627203200000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_024 i)) (Z := z_k11_n05_024) (D := D_k11_n05_024) (t := plan_k11_n05_024)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_024 htracks
  exact hp.trans (price_k11_n05_024 hdet)

#print axioms rows_k11_n05_024

#print axioms normalized_k11_n05_024

#print axioms height_k11_n05_024

#print axioms evaluate_k11_n05_024

#print axioms chopped_k11_n05_024

#print axioms price_k11_n05_024

#print axioms sheet_k11_n05_024

def z_k11_n05_025 : intRows 5 := ![![18662,18662,20892,20892,20892],![18121,18121,20892,21433,21433],![15534,20800,20800,21433,21433],![18167,18167,20800,21433,21433],![18167,18167,20800,20892,21974]]

def a_k11_n05_025 : digs 5 := ![-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000]

def plan_k11_n05_025 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 0 4 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 2 4 (.node 0 4 .leaf .leaf) (.node 1 2 .leaf .leaf)))

theorem rows_k11_n05_025 : ∀ i, ∑ j, z_k11_n05_025 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_025 : normalized (scaleRows 100000 z_k11_n05_025) :=
  normalized_of_rows (by decide) rows_k11_n05_025

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_025 : a_k11_n05_025 = fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_025 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_025 : wideNumer (10^18) plan_k11_n05_025 100000 z_k11_n05_025 a_k11_n05_025 = some 15430734342679199204912603977699200000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_025 : Chopped (scaleRows 100000 z_k11_n05_025) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_025 i))) ((15430734342679199204912603977699200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_025]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_025

theorem price_k11_n05_025 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_025)).det = (-14179574943200000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_025) * (normVol 4 * ((15430734342679199204912603977699200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (2355303127:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_025 hdet (by decide +kernel)

theorem sheet_k11_n05_025 (hf : FiniteKK 11 4) {D_k11_n05_025 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_025)
    (hasc : D_k11_n05_025 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_025, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_025)).det = (-14179574943200000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_025) ∩ D_k11_n05_025) ≤ (2355303127:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_025 100000 z_k11_n05_025 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_025 i)) = some 15430734342679199204912603977699200000000000000000000000000 := by
    rw [←height_k11_n05_025]
    exact evaluate_k11_n05_025
  have htracks : tracks 11 D_k11_n05_025 (scaleRows 100000 z_k11_n05_025) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_025 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_025) (D := D_k11_n05_025)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_025 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 15430734342679199204912603977699200000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_025 i)) (Z := z_k11_n05_025) (D := D_k11_n05_025) (t := plan_k11_n05_025)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_025 htracks
  exact hp.trans (price_k11_n05_025 hdet)

#print axioms rows_k11_n05_025

#print axioms normalized_k11_n05_025

#print axioms height_k11_n05_025

#print axioms evaluate_k11_n05_025

#print axioms chopped_k11_n05_025

#print axioms price_k11_n05_025

#print axioms sheet_k11_n05_025

def z_k11_n05_026 : intRows 5 := ![![18662,18662,20892,20892,20892],![15534,20800,20800,21433,21433],![16616,20800,20800,20892,20892],![15534,20800,20800,20892,21974],![18167,18167,20800,20892,21974]]

def a_k11_n05_026 : digs 5 := ![-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000]

def plan_k11_n05_026 : MidPlan 5 3 := (.node 0 3 (.node 1 4 (.node 3 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 2 4 .leaf .leaf)))

theorem rows_k11_n05_026 : ∀ i, ∑ j, z_k11_n05_026 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_026 : normalized (scaleRows 100000 z_k11_n05_026) :=
  normalized_of_rows (by decide) rows_k11_n05_026

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_026 : a_k11_n05_026 = fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_026 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_026 : wideNumer (10^18) plan_k11_n05_026 100000 z_k11_n05_026 a_k11_n05_026 = some 15063425319459195702084949926998400000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_026 : Chopped (scaleRows 100000 z_k11_n05_026) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_026 i))) ((15063425319459195702084949926998400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_026]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_026

theorem price_k11_n05_026 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_026)).det = (14179574943200000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_026) * (normVol 4 * ((15063425319459195702084949926998400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (2299238129:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_026 hdet (by decide +kernel)

theorem sheet_k11_n05_026 (hf : FiniteKK 11 4) {D_k11_n05_026 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_026)
    (hasc : D_k11_n05_026 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_026, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_026)).det = (14179574943200000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_026) ∩ D_k11_n05_026) ≤ (2299238129:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_026 100000 z_k11_n05_026 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_026 i)) = some 15063425319459195702084949926998400000000000000000000000000 := by
    rw [←height_k11_n05_026]
    exact evaluate_k11_n05_026
  have htracks : tracks 11 D_k11_n05_026 (scaleRows 100000 z_k11_n05_026) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_026 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_026) (D := D_k11_n05_026)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_026 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 15063425319459195702084949926998400000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_026 i)) (Z := z_k11_n05_026) (D := D_k11_n05_026) (t := plan_k11_n05_026)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_026 htracks
  exact hp.trans (price_k11_n05_026 hdet)

#print axioms rows_k11_n05_026

#print axioms normalized_k11_n05_026

#print axioms height_k11_n05_026

#print axioms evaluate_k11_n05_026

#print axioms chopped_k11_n05_026

#print axioms price_k11_n05_026

#print axioms sheet_k11_n05_026

def z_k11_n05_027 : intRows 5 := ![![18662,18662,20892,20892,20892],![15534,20800,20800,21433,21433],![16616,20800,20800,20892,20892],![18708,18708,20800,20892,20892],![18167,18167,20800,20892,21974]]

def a_k11_n05_027 : digs 5 := ![-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000]

def plan_k11_n05_027 : MidPlan 5 3 := (.node 1 3 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 2 4 .leaf .leaf)))

theorem rows_k11_n05_027 : ∀ i, ∑ j, z_k11_n05_027 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_027 : normalized (scaleRows 100000 z_k11_n05_027) :=
  normalized_of_rows (by decide) rows_k11_n05_027

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_027 : a_k11_n05_027 = fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_027 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_027 : wideNumer (10^18) plan_k11_n05_027 100000 z_k11_n05_027 a_k11_n05_027 = some 14578296788374784696817485489116800000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_027 : Chopped (scaleRows 100000 z_k11_n05_027) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_027 i))) ((14578296788374784696817485489116800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_027]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_027

theorem price_k11_n05_027 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_027)).det = (-11266111196800000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_027) * (normVol 4 * ((14578296788374784696817485489116800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (1767981934:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_027 hdet (by decide +kernel)

theorem sheet_k11_n05_027 (hf : FiniteKK 11 4) {D_k11_n05_027 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_027)
    (hasc : D_k11_n05_027 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_027, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_027)).det = (-11266111196800000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_027) ∩ D_k11_n05_027) ≤ (1767981934:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_027 100000 z_k11_n05_027 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_027 i)) = some 14578296788374784696817485489116800000000000000000000000000 := by
    rw [←height_k11_n05_027]
    exact evaluate_k11_n05_027
  have htracks : tracks 11 D_k11_n05_027 (scaleRows 100000 z_k11_n05_027) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_027 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_027) (D := D_k11_n05_027)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_027 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 14578296788374784696817485489116800000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_027 i)) (Z := z_k11_n05_027) (D := D_k11_n05_027) (t := plan_k11_n05_027)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_027 htracks
  exact hp.trans (price_k11_n05_027 hdet)

#print axioms rows_k11_n05_027

#print axioms normalized_k11_n05_027

#print axioms height_k11_n05_027

#print axioms evaluate_k11_n05_027

#print axioms chopped_k11_n05_027

#print axioms price_k11_n05_027

#print axioms sheet_k11_n05_027

def z_k11_n05_028 : intRows 5 := ![![18662,18662,20892,20892,20892],![15534,20800,20800,21433,21433],![18167,18167,20800,21433,21433],![18708,18708,20800,20892,20892],![18167,18167,20800,20892,21974]]

def a_k11_n05_028 : digs 5 := ![-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000]

def plan_k11_n05_028 : MidPlan 5 3 := (.node 1 3 (.node 1 4 (.node 3 4 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 3 4 .leaf .leaf)))

theorem rows_k11_n05_028 : ∀ i, ∑ j, z_k11_n05_028 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_028 : normalized (scaleRows 100000 z_k11_n05_028) :=
  normalized_of_rows (by decide) rows_k11_n05_028

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_028 : a_k11_n05_028 = fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_028 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_028 : wideNumer (10^18) plan_k11_n05_028 100000 z_k11_n05_028 a_k11_n05_028 = some 14967874292508450393000257947881600000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_028 : Chopped (scaleRows 100000 z_k11_n05_028) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_028 i))) ((14967874292508450393000257947881600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_028]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_028

theorem price_k11_n05_028 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_028)).det = (14179574943200000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_028) * (normVol 4 * ((14967874292508450393000257947881600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (2284653494:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_028 hdet (by decide +kernel)

theorem sheet_k11_n05_028 (hf : FiniteKK 11 4) {D_k11_n05_028 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_028)
    (hasc : D_k11_n05_028 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_028, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_028)).det = (14179574943200000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_028) ∩ D_k11_n05_028) ≤ (2284653494:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_028 100000 z_k11_n05_028 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_028 i)) = some 14967874292508450393000257947881600000000000000000000000000 := by
    rw [←height_k11_n05_028]
    exact evaluate_k11_n05_028
  have htracks : tracks 11 D_k11_n05_028 (scaleRows 100000 z_k11_n05_028) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_028 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_028) (D := D_k11_n05_028)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_028 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 14967874292508450393000257947881600000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 3 5 100000 (z_k11_n05_028 i)) (Z := z_k11_n05_028) (D := D_k11_n05_028) (t := plan_k11_n05_028)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_028 htracks
  exact hp.trans (price_k11_n05_028 hdet)

#print axioms rows_k11_n05_028

#print axioms normalized_k11_n05_028

#print axioms height_k11_n05_028

#print axioms evaluate_k11_n05_028

#print axioms chopped_k11_n05_028

#print axioms price_k11_n05_028

#print axioms sheet_k11_n05_028

def z_k11_n05_029 : intRows 5 := ![![57134,57134,57134,64299,64299],![58216,58216,58216,62676,62676],![57134,57134,57134,62676,65922],![46602,62400,62400,62676,65922],![54501,54501,62400,62676,65922]]

def a_k11_n05_029 : digs 5 := ![-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000]

def plan_k11_n05_029 : MidPlan 5 3 := (.node 1 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 1 4 (.node 0 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k11_n05_029 : ∀ i, ∑ j, z_k11_n05_029 i j = 300000 := by
  decide +kernel

theorem normalized_k11_n05_029 : normalized (scaleRows 300000 z_k11_n05_029) :=
  normalized_of_rows (by decide) rows_k11_n05_029

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_029 : a_k11_n05_029 = fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_029 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_029 : wideNumer (10^18) plan_k11_n05_029 300000 z_k11_n05_029 a_k11_n05_029 = some 137689579652301343918113590413929600000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_029 : Chopped (scaleRows 300000 z_k11_n05_029) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_029 i))) ((137689579652301343918113590413929600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k11_n05_029]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_029

theorem price_k11_n05_029 (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_029)).det = (-65741749714371600000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k11_n05_029) * (normVol 4 * ((137689579652301343918113590413929600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (44554395072:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_029 hdet (by decide +kernel)

theorem sheet_k11_n05_029 (hf : FiniteKK 11 4) {D_k11_n05_029 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_029)
    (hasc : D_k11_n05_029 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_029, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_029)).det = (-65741749714371600000:ℤ) / (300000^5:ℤ)) :
    sheet 11 (shell (scaleRows 300000 z_k11_n05_029) ∩ D_k11_n05_029) ≤ (44554395072:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_029 300000 z_k11_n05_029 (fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_029 i)) = some 137689579652301343918113590413929600000000000000000000000000 := by
    rw [←height_k11_n05_029]
    exact evaluate_k11_n05_029
  have htracks : tracks 11 D_k11_n05_029 (scaleRows 300000 z_k11_n05_029) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_029 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k11_n05_029) (D := D_k11_n05_029)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_029 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 137689579652301343918113590413929600000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_029 i)) (Z := z_k11_n05_029) (D := D_k11_n05_029) (t := plan_k11_n05_029)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_029 htracks
  exact hp.trans (price_k11_n05_029 hdet)

#print axioms rows_k11_n05_029

#print axioms normalized_k11_n05_029

#print axioms height_k11_n05_029

#print axioms evaluate_k11_n05_029

#print axioms chopped_k11_n05_029

#print axioms price_k11_n05_029

#print axioms sheet_k11_n05_029

def z_k11_n05_030 : intRows 5 := ![![57134,57134,57134,64299,64299],![58216,58216,58216,62676,62676],![49848,62400,62400,62676,62676],![46602,62400,62400,62676,65922],![54501,54501,62400,62676,65922]]

def a_k11_n05_030 : digs 5 := ![-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000]

def plan_k11_n05_030 : MidPlan 5 3 := (.node 1 3 (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k11_n05_030 : ∀ i, ∑ j, z_k11_n05_030 i j = 300000 := by
  decide +kernel

theorem normalized_k11_n05_030 : normalized (scaleRows 300000 z_k11_n05_030) :=
  normalized_of_rows (by decide) rows_k11_n05_030

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_030 : a_k11_n05_030 = fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_030 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_030 : wideNumer (10^18) plan_k11_n05_030 300000 z_k11_n05_030 a_k11_n05_030 = some 134339344977270880598977342838764800000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_030 : Chopped (scaleRows 300000 z_k11_n05_030) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_030 i))) ((134339344977270880598977342838764800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k11_n05_030]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_030

theorem price_k11_n05_030 (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_030)).det = (52233855071198400000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k11_n05_030) * (normVol 4 * ((134339344977270880598977342838764800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (34538504182:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_030 hdet (by decide +kernel)

theorem sheet_k11_n05_030 (hf : FiniteKK 11 4) {D_k11_n05_030 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_030)
    (hasc : D_k11_n05_030 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_030, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_030)).det = (52233855071198400000:ℤ) / (300000^5:ℤ)) :
    sheet 11 (shell (scaleRows 300000 z_k11_n05_030) ∩ D_k11_n05_030) ≤ (34538504182:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_030 300000 z_k11_n05_030 (fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_030 i)) = some 134339344977270880598977342838764800000000000000000000000000 := by
    rw [←height_k11_n05_030]
    exact evaluate_k11_n05_030
  have htracks : tracks 11 D_k11_n05_030 (scaleRows 300000 z_k11_n05_030) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_030 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k11_n05_030) (D := D_k11_n05_030)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_030 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 134339344977270880598977342838764800000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_030 i)) (Z := z_k11_n05_030) (D := D_k11_n05_030) (t := plan_k11_n05_030)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_030 htracks
  exact hp.trans (price_k11_n05_030 hdet)

#print axioms rows_k11_n05_030

#print axioms normalized_k11_n05_030

#print axioms height_k11_n05_030

#print axioms evaluate_k11_n05_030

#print axioms chopped_k11_n05_030

#print axioms price_k11_n05_030

#print axioms sheet_k11_n05_030

def z_k11_n05_031 : intRows 5 := ![![57134,57134,57134,64299,64299],![58216,58216,58216,62676,62676],![49848,62400,62400,62676,62676],![56124,56124,62400,62676,62676],![54501,54501,62400,62676,65922]]

def a_k11_n05_031 : digs 5 := ![-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000]

def plan_k11_n05_031 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 1 4 (.node 0 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k11_n05_031 : ∀ i, ∑ j, z_k11_n05_031 i j = 300000 := by
  decide +kernel

theorem normalized_k11_n05_031 : normalized (scaleRows 300000 z_k11_n05_031) :=
  normalized_of_rows (by decide) rows_k11_n05_031

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_031 : a_k11_n05_031 = fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_031 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_031 : wideNumer (10^18) plan_k11_n05_031 300000 z_k11_n05_031 a_k11_n05_031 = some 130206226391171515841139390106454400000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_031 : Chopped (scaleRows 300000 z_k11_n05_031) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_031 i))) ((130206226391171515841139390106454400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k11_n05_031]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_031

theorem price_k11_n05_031 (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_031)).det = (-41501414663481600000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k11_n05_031) * (normVol 4 * ((130206226391171515841139390106454400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (26597625823:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_031 hdet (by decide +kernel)

theorem sheet_k11_n05_031 (hf : FiniteKK 11 4) {D_k11_n05_031 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_031)
    (hasc : D_k11_n05_031 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_031, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_031)).det = (-41501414663481600000:ℤ) / (300000^5:ℤ)) :
    sheet 11 (shell (scaleRows 300000 z_k11_n05_031) ∩ D_k11_n05_031) ≤ (26597625823:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_031 300000 z_k11_n05_031 (fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_031 i)) = some 130206226391171515841139390106454400000000000000000000000000 := by
    rw [←height_k11_n05_031]
    exact evaluate_k11_n05_031
  have htracks : tracks 11 D_k11_n05_031 (scaleRows 300000 z_k11_n05_031) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_031 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k11_n05_031) (D := D_k11_n05_031)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_031 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 130206226391171515841139390106454400000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_031 i)) (Z := z_k11_n05_031) (D := D_k11_n05_031) (t := plan_k11_n05_031)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_031 htracks
  exact hp.trans (price_k11_n05_031 hdet)

#print axioms rows_k11_n05_031

#print axioms normalized_k11_n05_031

#print axioms height_k11_n05_031

#print axioms evaluate_k11_n05_031

#print axioms chopped_k11_n05_031

#print axioms price_k11_n05_031

#print axioms sheet_k11_n05_031

def z_k11_n05_032 : intRows 5 := ![![57134,57134,57134,64299,64299],![46602,62400,62400,64299,64299],![49848,62400,62400,62676,62676],![46602,62400,62400,62676,65922],![54501,54501,62400,62676,65922]]

def a_k11_n05_032 : digs 5 := ![-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000]

def plan_k11_n05_032 : MidPlan 5 3 := (.node 0 3 (.node 1 4 (.node 3 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k11_n05_032 : ∀ i, ∑ j, z_k11_n05_032 i j = 300000 := by
  decide +kernel

theorem normalized_k11_n05_032 : normalized (scaleRows 300000 z_k11_n05_032) :=
  normalized_of_rows (by decide) rows_k11_n05_032

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_032 : a_k11_n05_032 = fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_032 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_032 : wideNumer (10^18) plan_k11_n05_032 300000 z_k11_n05_032 a_k11_n05_032 = some 138926789077147909361204673321504000000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_032 : Chopped (scaleRows 300000 z_k11_n05_032) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_032 i))) ((138926789077147909361204673321504000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k11_n05_032]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_032

theorem price_k11_n05_032 (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_032)).det = (-65741749714371600000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k11_n05_032) * (normVol 4 * ((138926789077147909361204673321504000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (44954738494:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_032 hdet (by decide +kernel)

theorem sheet_k11_n05_032 (hf : FiniteKK 11 4) {D_k11_n05_032 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_032)
    (hasc : D_k11_n05_032 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_032, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_032)).det = (-65741749714371600000:ℤ) / (300000^5:ℤ)) :
    sheet 11 (shell (scaleRows 300000 z_k11_n05_032) ∩ D_k11_n05_032) ≤ (44954738494:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_032 300000 z_k11_n05_032 (fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_032 i)) = some 138926789077147909361204673321504000000000000000000000000000 := by
    rw [←height_k11_n05_032]
    exact evaluate_k11_n05_032
  have htracks : tracks 11 D_k11_n05_032 (scaleRows 300000 z_k11_n05_032) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_032 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k11_n05_032) (D := D_k11_n05_032)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_032 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 138926789077147909361204673321504000000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_032 i)) (Z := z_k11_n05_032) (D := D_k11_n05_032) (t := plan_k11_n05_032)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_032 htracks
  exact hp.trans (price_k11_n05_032 hdet)

#print axioms rows_k11_n05_032

#print axioms normalized_k11_n05_032

#print axioms height_k11_n05_032

#print axioms evaluate_k11_n05_032

#print axioms chopped_k11_n05_032

#print axioms price_k11_n05_032

#print axioms sheet_k11_n05_032

def z_k11_n05_033 : intRows 5 := ![![57134,57134,57134,64299,64299],![46602,62400,62400,64299,64299],![49848,62400,62400,62676,62676],![56124,56124,62400,62676,62676],![54501,54501,62400,62676,65922]]

def a_k11_n05_033 : digs 5 := ![-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000]

def plan_k11_n05_033 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k11_n05_033 : ∀ i, ∑ j, z_k11_n05_033 i j = 300000 := by
  decide +kernel

theorem normalized_k11_n05_033 : normalized (scaleRows 300000 z_k11_n05_033) :=
  normalized_of_rows (by decide) rows_k11_n05_033

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_033 : a_k11_n05_033 = fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_033 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_033 : wideNumer (10^18) plan_k11_n05_033 300000 z_k11_n05_033 a_k11_n05_033 = some 134513173143357357918147857683977600000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_033 : Chopped (scaleRows 300000 z_k11_n05_033) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_033 i))) ((134513173143357357918147857683977600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k11_n05_033]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_033

theorem price_k11_n05_033 (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_033)).det = (52233855071198400000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k11_n05_033) * (normVol 4 * ((134513173143357357918147857683977600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (34583195220:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_033 hdet (by decide +kernel)

theorem sheet_k11_n05_033 (hf : FiniteKK 11 4) {D_k11_n05_033 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_033)
    (hasc : D_k11_n05_033 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_033, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_033)).det = (52233855071198400000:ℤ) / (300000^5:ℤ)) :
    sheet 11 (shell (scaleRows 300000 z_k11_n05_033) ∩ D_k11_n05_033) ≤ (34583195220:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_033 300000 z_k11_n05_033 (fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_033 i)) = some 134513173143357357918147857683977600000000000000000000000000 := by
    rw [←height_k11_n05_033]
    exact evaluate_k11_n05_033
  have htracks : tracks 11 D_k11_n05_033 (scaleRows 300000 z_k11_n05_033) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_033 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k11_n05_033) (D := D_k11_n05_033)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_033 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 134513173143357357918147857683977600000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_033 i)) (Z := z_k11_n05_033) (D := D_k11_n05_033) (t := plan_k11_n05_033)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_033 htracks
  exact hp.trans (price_k11_n05_033 hdet)

#print axioms rows_k11_n05_033

#print axioms normalized_k11_n05_033

#print axioms height_k11_n05_033

#print axioms evaluate_k11_n05_033

#print axioms chopped_k11_n05_033

#print axioms price_k11_n05_033

#print axioms sheet_k11_n05_033

def z_k11_n05_034 : intRows 5 := ![![57134,57134,57134,64299,64299],![46602,62400,62400,64299,64299],![54501,54501,62400,64299,64299],![56124,56124,62400,62676,62676],![54501,54501,62400,62676,65922]]

def a_k11_n05_034 : digs 5 := ![-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000]

def plan_k11_n05_034 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 0 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 1 3 .leaf .leaf)))

theorem rows_k11_n05_034 : ∀ i, ∑ j, z_k11_n05_034 i j = 300000 := by
  decide +kernel

theorem normalized_k11_n05_034 : normalized (scaleRows 300000 z_k11_n05_034) :=
  normalized_of_rows (by decide) rows_k11_n05_034

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_034 : a_k11_n05_034 = fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_034 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_034 : wideNumer (10^18) plan_k11_n05_034 300000 z_k11_n05_034 a_k11_n05_034 = some 138055943954248980693223912152480000000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_034 : Chopped (scaleRows 300000 z_k11_n05_034) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_034 i))) ((138055943954248980693223912152480000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k11_n05_034]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_034

theorem price_k11_n05_034 (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_034)).det = (-65741749714371600000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k11_n05_034) * (normVol 4 * ((138055943954248980693223912152480000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (44672945364:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_034 hdet (by decide +kernel)

theorem sheet_k11_n05_034 (hf : FiniteKK 11 4) {D_k11_n05_034 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_034)
    (hasc : D_k11_n05_034 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_034, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_034)).det = (-65741749714371600000:ℤ) / (300000^5:ℤ)) :
    sheet 11 (shell (scaleRows 300000 z_k11_n05_034) ∩ D_k11_n05_034) ≤ (44672945364:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_034 300000 z_k11_n05_034 (fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_034 i)) = some 138055943954248980693223912152480000000000000000000000000000 := by
    rw [←height_k11_n05_034]
    exact evaluate_k11_n05_034
  have htracks : tracks 11 D_k11_n05_034 (scaleRows 300000 z_k11_n05_034) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_034 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 3) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k11_n05_034) (D := D_k11_n05_034)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_034 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 138055943954248980693223912152480000000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 3 5 300000 (z_k11_n05_034 i)) (Z := z_k11_n05_034) (D := D_k11_n05_034) (t := plan_k11_n05_034)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_034 htracks
  exact hp.trans (price_k11_n05_034 hdet)

#print axioms rows_k11_n05_034

#print axioms normalized_k11_n05_034

#print axioms height_k11_n05_034

#print axioms evaluate_k11_n05_034

#print axioms chopped_k11_n05_034

#print axioms price_k11_n05_034

#print axioms sheet_k11_n05_034

def z_k11_n05_035 : intRows 5 := ![![8216,10446,10446,10446,10446],![7675,10446,10446,10446,10987],![7767,10400,10400,10400,11033],![7721,10400,10446,10446,10987],![7767,10400,10400,10446,10987]]

def a_k11_n05_035 : digs 5 := ![-2542500000000000,-2542500000000000,-2542500000000000,-2542500000000000,-2542500000000000]

def plan_k11_n05_035 : MidPlan 5 3 := (.node 0 1 (.node 0 1 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k11_n05_035 : ∀ i, ∑ j, z_k11_n05_035 i j = 50000 := by
  decide +kernel

theorem normalized_k11_n05_035 : normalized (scaleRows 50000 z_k11_n05_035) :=
  normalized_of_rows (by decide) rows_k11_n05_035

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_035 : a_k11_n05_035 = fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_035 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_035 : wideNumer (10^18) plan_k11_n05_035 50000 z_k11_n05_035 a_k11_n05_035 = some 3956867304066614042923743608911200000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_035 : Chopped (scaleRows 50000 z_k11_n05_035) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_035 i))) ((3956867304066614042923743608911200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k11_n05_035]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_035

theorem price_k11_n05_035 (hdet : (fullMatrix (scaleRows 50000 z_k11_n05_035)).det = (2632938800000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k11_n05_035) * (normVol 4 * ((3956867304066614042923743608911200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (14354869:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_035 hdet (by decide +kernel)

theorem sheet_k11_n05_035 (hf : FiniteKK 11 4) {D_k11_n05_035 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_035)
    (hasc : D_k11_n05_035 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_035, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k11_n05_035)).det = (2632938800000:ℤ) / (50000^5:ℤ)) :
    sheet 11 (shell (scaleRows 50000 z_k11_n05_035) ∩ D_k11_n05_035) ≤ (14354869:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_035 50000 z_k11_n05_035 (fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_035 i)) = some 3956867304066614042923743608911200000000000000000000000000 := by
    rw [←height_k11_n05_035]
    exact evaluate_k11_n05_035
  have htracks : tracks 11 D_k11_n05_035 (scaleRows 50000 z_k11_n05_035) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_035 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k11_n05_035) (D := D_k11_n05_035)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_035 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 3956867304066614042923743608911200000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_035 i)) (Z := z_k11_n05_035) (D := D_k11_n05_035) (t := plan_k11_n05_035)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_035 htracks
  exact hp.trans (price_k11_n05_035 hdet)

#print axioms rows_k11_n05_035

#print axioms normalized_k11_n05_035

#print axioms height_k11_n05_035

#print axioms evaluate_k11_n05_035

#print axioms chopped_k11_n05_035

#print axioms price_k11_n05_035

#print axioms sheet_k11_n05_035

def z_k11_n05_036 : intRows 5 := ![![8216,10446,10446,10446,10446],![7767,10400,10400,10400,11033],![8262,10400,10446,10446,10446],![7721,10400,10446,10446,10987],![7767,10400,10400,10446,10987]]

def a_k11_n05_036 : digs 5 := ![-2542500000000000,-2542500000000000,-2542500000000000,-2542500000000000,-2542500000000000]

def plan_k11_n05_036 : MidPlan 5 3 := (.node 1 2 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k11_n05_036 : ∀ i, ∑ j, z_k11_n05_036 i j = 50000 := by
  decide +kernel

theorem normalized_k11_n05_036 : normalized (scaleRows 50000 z_k11_n05_036) :=
  normalized_of_rows (by decide) rows_k11_n05_036

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_036 : a_k11_n05_036 = fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_036 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_036 : wideNumer (10^18) plan_k11_n05_036 50000 z_k11_n05_036 a_k11_n05_036 = some 3828728804350137421606125958202400000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_036 : Chopped (scaleRows 50000 z_k11_n05_036) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_036 i))) ((3828728804350137421606125958202400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k11_n05_036]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_036

theorem price_k11_n05_036 (hdet : (fullMatrix (scaleRows 50000 z_k11_n05_036)).det = (2632938800000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k11_n05_036) * (normVol 4 * ((3828728804350137421606125958202400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (13890004:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_036 hdet (by decide +kernel)

theorem sheet_k11_n05_036 (hf : FiniteKK 11 4) {D_k11_n05_036 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_036)
    (hasc : D_k11_n05_036 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_036, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k11_n05_036)).det = (2632938800000:ℤ) / (50000^5:ℤ)) :
    sheet 11 (shell (scaleRows 50000 z_k11_n05_036) ∩ D_k11_n05_036) ≤ (13890004:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_036 50000 z_k11_n05_036 (fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_036 i)) = some 3828728804350137421606125958202400000000000000000000000000 := by
    rw [←height_k11_n05_036]
    exact evaluate_k11_n05_036
  have htracks : tracks 11 D_k11_n05_036 (scaleRows 50000 z_k11_n05_036) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_036 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k11_n05_036) (D := D_k11_n05_036)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_036 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 3828728804350137421606125958202400000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_036 i)) (Z := z_k11_n05_036) (D := D_k11_n05_036) (t := plan_k11_n05_036)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_036 htracks
  exact hp.trans (price_k11_n05_036 hdet)

#print axioms rows_k11_n05_036

#print axioms normalized_k11_n05_036

#print axioms height_k11_n05_036

#print axioms evaluate_k11_n05_036

#print axioms chopped_k11_n05_036

#print axioms price_k11_n05_036

#print axioms sheet_k11_n05_036

def z_k11_n05_037 : intRows 5 := ![![8216,10446,10446,10446,10446],![7767,10400,10400,10400,11033],![8262,10400,10446,10446,10446],![8308,10400,10400,10446,10446],![7767,10400,10400,10446,10987]]

def a_k11_n05_037 : digs 5 := ![-2542500000000000,-2542500000000000,-2542500000000000,-2542500000000000,-2542500000000000]

def plan_k11_n05_037 : MidPlan 5 3 := (.node 1 3 (.node 3 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k11_n05_037 : ∀ i, ∑ j, z_k11_n05_037 i j = 50000 := by
  decide +kernel

theorem normalized_k11_n05_037 : normalized (scaleRows 50000 z_k11_n05_037) :=
  normalized_of_rows (by decide) rows_k11_n05_037

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_037 : a_k11_n05_037 = fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_037 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_037 : wideNumer (10^18) plan_k11_n05_037 50000 z_k11_n05_037 a_k11_n05_037 = some 3704794588178079961665155879124000000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_037 : Chopped (scaleRows 50000 z_k11_n05_037) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_037 i))) ((3704794588178079961665155879124000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k11_n05_037]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_037

theorem price_k11_n05_037 (hdet : (fullMatrix (scaleRows 50000 z_k11_n05_037)).det = (-2632938800000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k11_n05_037) * (normVol 4 * ((3704794588178079961665155879124000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (13440390:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_037 hdet (by decide +kernel)

theorem sheet_k11_n05_037 (hf : FiniteKK 11 4) {D_k11_n05_037 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_037)
    (hasc : D_k11_n05_037 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_037, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k11_n05_037)).det = (-2632938800000:ℤ) / (50000^5:ℤ)) :
    sheet 11 (shell (scaleRows 50000 z_k11_n05_037) ∩ D_k11_n05_037) ≤ (13440390:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_037 50000 z_k11_n05_037 (fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_037 i)) = some 3704794588178079961665155879124000000000000000000000000000 := by
    rw [←height_k11_n05_037]
    exact evaluate_k11_n05_037
  have htracks : tracks 11 D_k11_n05_037 (scaleRows 50000 z_k11_n05_037) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_037 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k11_n05_037) (D := D_k11_n05_037)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_037 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 3704794588178079961665155879124000000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_037 i)) (Z := z_k11_n05_037) (D := D_k11_n05_037) (t := plan_k11_n05_037)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_037 htracks
  exact hp.trans (price_k11_n05_037 hdet)

#print axioms rows_k11_n05_037

#print axioms normalized_k11_n05_037

#print axioms height_k11_n05_037

#print axioms evaluate_k11_n05_037

#print axioms chopped_k11_n05_037

#print axioms price_k11_n05_037

#print axioms sheet_k11_n05_037

def z_k11_n05_038 : intRows 5 := ![![8216,10446,10446,10446,10446],![7767,10400,10400,10400,11033],![8262,10400,10446,10446,10446],![8308,10400,10400,10446,10446],![8354,10400,10400,10400,10446]]

def a_k11_n05_038 : digs 5 := ![-2542500000000000,-2542500000000000,-2542500000000000,-2542500000000000,-2542500000000000]

def plan_k11_n05_038 : MidPlan 5 3 := (.node 1 4 (.node 1 4 (.node 1 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 3 (.node 1 3 .leaf .leaf) (.node 1 2 .leaf .leaf)))

theorem rows_k11_n05_038 : ∀ i, ∑ j, z_k11_n05_038 i j = 50000 := by
  decide +kernel

theorem normalized_k11_n05_038 : normalized (scaleRows 50000 z_k11_n05_038) :=
  normalized_of_rows (by decide) rows_k11_n05_038

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_038 : a_k11_n05_038 = fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_038 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_038 : wideNumer (10^18) plan_k11_n05_038 50000 z_k11_n05_038 a_k11_n05_038 = some 3585615017884457927783394157027200000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_038 : Chopped (scaleRows 50000 z_k11_n05_038) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_038 i))) ((3585615017884457927783394157027200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k11_n05_038]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_038

theorem price_k11_n05_038 (hdet : (fullMatrix (scaleRows 50000 z_k11_n05_038)).det = (2856811600000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k11_n05_038) * (normVol 4 * ((3585615017884457927783394157027200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (14114069:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_038 hdet (by decide +kernel)

theorem sheet_k11_n05_038 (hf : FiniteKK 11 4) {D_k11_n05_038 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_038)
    (hasc : D_k11_n05_038 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_038, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k11_n05_038)).det = (2856811600000:ℤ) / (50000^5:ℤ)) :
    sheet 11 (shell (scaleRows 50000 z_k11_n05_038) ∩ D_k11_n05_038) ≤ (14114069:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_038 50000 z_k11_n05_038 (fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_038 i)) = some 3585615017884457927783394157027200000000000000000000000000 := by
    rw [←height_k11_n05_038]
    exact evaluate_k11_n05_038
  have htracks : tracks 11 D_k11_n05_038 (scaleRows 50000 z_k11_n05_038) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_038 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k11_n05_038) (D := D_k11_n05_038)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_038 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 3585615017884457927783394157027200000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_038 i)) (Z := z_k11_n05_038) (D := D_k11_n05_038) (t := plan_k11_n05_038)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_038 htracks
  exact hp.trans (price_k11_n05_038 hdet)

#print axioms rows_k11_n05_038

#print axioms normalized_k11_n05_038

#print axioms height_k11_n05_038

#print axioms evaluate_k11_n05_038

#print axioms chopped_k11_n05_038

#print axioms price_k11_n05_038

#print axioms sheet_k11_n05_038

def z_k11_n05_039 : intRows 5 := ![![9331,9331,10446,10446,10446],![7767,10400,10400,10400,11033],![8262,10400,10446,10446,10446],![7721,10400,10446,10446,10987],![7767,10400,10400,10446,10987]]

def a_k11_n05_039 : digs 5 := ![-2542500000000000,-2542500000000000,-2542500000000000,-2542500000000000,-2542500000000000]

def plan_k11_n05_039 : MidPlan 5 3 := (.node 0 3 (.node 0 3 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 0 1 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k11_n05_039 : ∀ i, ∑ j, z_k11_n05_039 i j = 50000 := by
  decide +kernel

theorem normalized_k11_n05_039 : normalized (scaleRows 50000 z_k11_n05_039) :=
  normalized_of_rows (by decide) rows_k11_n05_039

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_039 : a_k11_n05_039 = fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_039 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_039 : wideNumer (10^18) plan_k11_n05_039 50000 z_k11_n05_039 a_k11_n05_039 = some 3803265334575045190686371792320800000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_039 : Chopped (scaleRows 50000 z_k11_n05_039) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_039 i))) ((3803265334575045190686371792320800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k11_n05_039]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_039

theorem price_k11_n05_039 (hdet : (fullMatrix (scaleRows 50000 z_k11_n05_039)).det = (-61187208200000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k11_n05_039) * (normVol 4 * ((3803265334575045190686371792320800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (320644825:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_039 hdet (by decide +kernel)

theorem sheet_k11_n05_039 (hf : FiniteKK 11 4) {D_k11_n05_039 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_039)
    (hasc : D_k11_n05_039 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_039, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k11_n05_039)).det = (-61187208200000:ℤ) / (50000^5:ℤ)) :
    sheet 11 (shell (scaleRows 50000 z_k11_n05_039) ∩ D_k11_n05_039) ≤ (320644825:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_039 50000 z_k11_n05_039 (fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_039 i)) = some 3803265334575045190686371792320800000000000000000000000000 := by
    rw [←height_k11_n05_039]
    exact evaluate_k11_n05_039
  have htracks : tracks 11 D_k11_n05_039 (scaleRows 50000 z_k11_n05_039) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_039 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k11_n05_039) (D := D_k11_n05_039)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_039 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 3803265334575045190686371792320800000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_039 i)) (Z := z_k11_n05_039) (D := D_k11_n05_039) (t := plan_k11_n05_039)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_039 htracks
  exact hp.trans (price_k11_n05_039 hdet)

#print axioms rows_k11_n05_039

#print axioms normalized_k11_n05_039

#print axioms height_k11_n05_039

#print axioms evaluate_k11_n05_039

#print axioms chopped_k11_n05_039

#print axioms price_k11_n05_039

#print axioms sheet_k11_n05_039

def z_k11_n05_040 : intRows 5 := ![![9331,9331,10446,10446,10446],![7767,10400,10400,10400,11033],![8262,10400,10446,10446,10446],![8308,10400,10400,10446,10446],![7767,10400,10400,10446,10987]]

def a_k11_n05_040 : digs 5 := ![-2542500000000000,-2542500000000000,-2542500000000000,-2542500000000000,-2542500000000000]

def plan_k11_n05_040 : MidPlan 5 3 := (.node 0 1 (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 0 4 (.node 0 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k11_n05_040 : ∀ i, ∑ j, z_k11_n05_040 i j = 50000 := by
  decide +kernel

theorem normalized_k11_n05_040 : normalized (scaleRows 50000 z_k11_n05_040) :=
  normalized_of_rows (by decide) rows_k11_n05_040

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_040 : a_k11_n05_040 = fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_040 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_040 : wideNumer (10^18) plan_k11_n05_040 50000 z_k11_n05_040 a_k11_n05_040 = some 3681845860769025947358089693832000000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_040 : Chopped (scaleRows 50000 z_k11_n05_040) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_040 i))) ((3681845860769025947358089693832000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k11_n05_040]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_040

theorem price_k11_n05_040 (hdet : (fullMatrix (scaleRows 50000 z_k11_n05_040)).det = (61187208200000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k11_n05_040) * (normVol 4 * ((3681845860769025947358089693832000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (310408220:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_040 hdet (by decide +kernel)

theorem sheet_k11_n05_040 (hf : FiniteKK 11 4) {D_k11_n05_040 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_040)
    (hasc : D_k11_n05_040 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_040, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k11_n05_040)).det = (61187208200000:ℤ) / (50000^5:ℤ)) :
    sheet 11 (shell (scaleRows 50000 z_k11_n05_040) ∩ D_k11_n05_040) ≤ (310408220:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_040 50000 z_k11_n05_040 (fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_040 i)) = some 3681845860769025947358089693832000000000000000000000000000 := by
    rw [←height_k11_n05_040]
    exact evaluate_k11_n05_040
  have htracks : tracks 11 D_k11_n05_040 (scaleRows 50000 z_k11_n05_040) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_040 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k11_n05_040) (D := D_k11_n05_040)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_040 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 3681845860769025947358089693832000000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_040 i)) (Z := z_k11_n05_040) (D := D_k11_n05_040) (t := plan_k11_n05_040)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_040 htracks
  exact hp.trans (price_k11_n05_040 hdet)

#print axioms rows_k11_n05_040

#print axioms normalized_k11_n05_040

#print axioms height_k11_n05_040

#print axioms evaluate_k11_n05_040

#print axioms chopped_k11_n05_040

#print axioms price_k11_n05_040

#print axioms sheet_k11_n05_040

def z_k11_n05_041 : intRows 5 := ![![9331,9331,10446,10446,10446],![7767,10400,10400,10400,11033],![8262,10400,10446,10446,10446],![8308,10400,10400,10446,10446],![8354,10400,10400,10400,10446]]

def a_k11_n05_041 : digs 5 := ![-2542500000000000,-2542500000000000,-2542500000000000,-2542500000000000,-2542500000000000]

def plan_k11_n05_041 : MidPlan 5 3 := (.node 0 1 (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 0 2 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k11_n05_041 : ∀ i, ∑ j, z_k11_n05_041 i j = 50000 := by
  decide +kernel

theorem normalized_k11_n05_041 : normalized (scaleRows 50000 z_k11_n05_041) :=
  normalized_of_rows (by decide) rows_k11_n05_041

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_041 : a_k11_n05_041 = fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_041 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_041 : wideNumer (10^18) plan_k11_n05_041 50000 z_k11_n05_041 a_k11_n05_041 = some 3563991192675789691451991772653600000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_041 : Chopped (scaleRows 50000 z_k11_n05_041) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_041 i))) ((3563991192675789691451991772653600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k11_n05_041]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_041

theorem price_k11_n05_041 (hdet : (fullMatrix (scaleRows 50000 z_k11_n05_041)).det = (-66389817400000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k11_n05_041) * (normVol 4 * ((3563991192675789691451991772653600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (326020620:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_041 hdet (by decide +kernel)

theorem sheet_k11_n05_041 (hf : FiniteKK 11 4) {D_k11_n05_041 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_041)
    (hasc : D_k11_n05_041 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_041, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k11_n05_041)).det = (-66389817400000:ℤ) / (50000^5:ℤ)) :
    sheet 11 (shell (scaleRows 50000 z_k11_n05_041) ∩ D_k11_n05_041) ≤ (326020620:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_041 50000 z_k11_n05_041 (fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_041 i)) = some 3563991192675789691451991772653600000000000000000000000000 := by
    rw [←height_k11_n05_041]
    exact evaluate_k11_n05_041
  have htracks : tracks 11 D_k11_n05_041 (scaleRows 50000 z_k11_n05_041) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_041 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k11_n05_041) (D := D_k11_n05_041)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_041 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 3563991192675789691451991772653600000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_041 i)) (Z := z_k11_n05_041) (D := D_k11_n05_041) (t := plan_k11_n05_041)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_041 htracks
  exact hp.trans (price_k11_n05_041 hdet)

#print axioms rows_k11_n05_041

#print axioms normalized_k11_n05_041

#print axioms height_k11_n05_041

#print axioms evaluate_k11_n05_041

#print axioms chopped_k11_n05_041

#print axioms price_k11_n05_041

#print axioms sheet_k11_n05_041

def z_k11_n05_042 : intRows 5 := ![![18662,18662,20892,20892,20892],![18121,18121,20892,20892,21974],![15534,20800,20800,20800,22066],![15442,20800,20892,20892,21974],![15534,20800,20800,20892,21974]]

def a_k11_n05_042 : digs 5 := ![-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000]

def plan_k11_n05_042 : MidPlan 5 3 := (.node 0 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k11_n05_042 : ∀ i, ∑ j, z_k11_n05_042 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_042 : normalized (scaleRows 100000 z_k11_n05_042) :=
  normalized_of_rows (by decide) rows_k11_n05_042

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_042 : a_k11_n05_042 = fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_042 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_042 : wideNumer (10^18) plan_k11_n05_042 100000 z_k11_n05_042 a_k11_n05_042 = some 15593136737406218913950388509097600000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_042 : Chopped (scaleRows 100000 z_k11_n05_042) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_042 i))) ((15593136737406218913950388509097600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_042]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_042

theorem price_k11_n05_042 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_042)).det = (-2453441059200000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_042) * (normVol 4 * ((15593136737406218913950388509097600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (411818752:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_042 hdet (by decide +kernel)

theorem sheet_k11_n05_042 (hf : FiniteKK 11 4) {D_k11_n05_042 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_042)
    (hasc : D_k11_n05_042 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_042, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_042)).det = (-2453441059200000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_042) ∩ D_k11_n05_042) ≤ (411818752:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_042 100000 z_k11_n05_042 (fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_042 i)) = some 15593136737406218913950388509097600000000000000000000000000 := by
    rw [←height_k11_n05_042]
    exact evaluate_k11_n05_042
  have htracks : tracks 11 D_k11_n05_042 (scaleRows 100000 z_k11_n05_042) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_042 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_042) (D := D_k11_n05_042)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_042 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 15593136737406218913950388509097600000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_042 i)) (Z := z_k11_n05_042) (D := D_k11_n05_042) (t := plan_k11_n05_042)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_042 htracks
  exact hp.trans (price_k11_n05_042 hdet)

#print axioms rows_k11_n05_042

#print axioms normalized_k11_n05_042

#print axioms height_k11_n05_042

#print axioms evaluate_k11_n05_042

#print axioms chopped_k11_n05_042

#print axioms price_k11_n05_042

#print axioms sheet_k11_n05_042

def z_k11_n05_043 : intRows 5 := ![![18662,18662,20892,20892,20892],![18121,18121,20892,20892,21974],![15534,20800,20800,20800,22066],![15534,20800,20800,20892,21974],![18167,18167,20800,20892,21974]]

def a_k11_n05_043 : digs 5 := ![-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000]

def plan_k11_n05_043 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k11_n05_043 : ∀ i, ∑ j, z_k11_n05_043 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_043 : normalized (scaleRows 100000 z_k11_n05_043) :=
  normalized_of_rows (by decide) rows_k11_n05_043

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_043 : a_k11_n05_043 = fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_043 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_043 : wideNumer (10^18) plan_k11_n05_043 100000 z_k11_n05_043 a_k11_n05_043 = some 15489521097970026830122078676323200000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_043 : Chopped (scaleRows 100000 z_k11_n05_043) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_043 i))) ((15489521097970026830122078676323200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_043]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_043

theorem price_k11_n05_043 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_043)).det = (-2411314038400000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_043) * (normVol 4 * ((15489521097970026830122078676323200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (402058055:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_043 hdet (by decide +kernel)

theorem sheet_k11_n05_043 (hf : FiniteKK 11 4) {D_k11_n05_043 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_043)
    (hasc : D_k11_n05_043 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_043, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_043)).det = (-2411314038400000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_043) ∩ D_k11_n05_043) ≤ (402058055:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_043 100000 z_k11_n05_043 (fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_043 i)) = some 15489521097970026830122078676323200000000000000000000000000 := by
    rw [←height_k11_n05_043]
    exact evaluate_k11_n05_043
  have htracks : tracks 11 D_k11_n05_043 (scaleRows 100000 z_k11_n05_043) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_043 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_043) (D := D_k11_n05_043)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_043 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 15489521097970026830122078676323200000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_043 i)) (Z := z_k11_n05_043) (D := D_k11_n05_043) (t := plan_k11_n05_043)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_043 htracks
  exact hp.trans (price_k11_n05_043 hdet)

#print axioms rows_k11_n05_043

#print axioms normalized_k11_n05_043

#print axioms height_k11_n05_043

#print axioms evaluate_k11_n05_043

#print axioms chopped_k11_n05_043

#print axioms price_k11_n05_043

#print axioms sheet_k11_n05_043

def z_k11_n05_044 : intRows 5 := ![![18662,18662,20892,20892,20892],![18121,18121,20892,20892,21974],![15534,20800,20800,20800,22066],![18167,18167,20800,20800,22066],![18167,18167,20800,20892,21974]]

def a_k11_n05_044 : digs 5 := ![-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000]

def plan_k11_n05_044 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 2 3 .leaf .leaf)))

theorem rows_k11_n05_044 : ∀ i, ∑ j, z_k11_n05_044 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_044 : normalized (scaleRows 100000 z_k11_n05_044) :=
  normalized_of_rows (by decide) rows_k11_n05_044

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_044 : a_k11_n05_044 = fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_044 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_044 : wideNumer (10^18) plan_k11_n05_044 100000 z_k11_n05_044 a_k11_n05_044 = some 15439146093166206118951784820182400000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_044 : Chopped (scaleRows 100000 z_k11_n05_044) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_044 i))) ((15439146093166206118951784820182400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_044]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_044

theorem price_k11_n05_044 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_044)).det = (2411314038400000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_044) * (normVol 4 * ((15439146093166206118951784820182400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (400750482:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_044 hdet (by decide +kernel)

theorem sheet_k11_n05_044 (hf : FiniteKK 11 4) {D_k11_n05_044 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_044)
    (hasc : D_k11_n05_044 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_044, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_044)).det = (2411314038400000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_044) ∩ D_k11_n05_044) ≤ (400750482:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_044 100000 z_k11_n05_044 (fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_044 i)) = some 15439146093166206118951784820182400000000000000000000000000 := by
    rw [←height_k11_n05_044]
    exact evaluate_k11_n05_044
  have htracks : tracks 11 D_k11_n05_044 (scaleRows 100000 z_k11_n05_044) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_044 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_044) (D := D_k11_n05_044)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_044 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 15439146093166206118951784820182400000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_044 i)) (Z := z_k11_n05_044) (D := D_k11_n05_044) (t := plan_k11_n05_044)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_044 htracks
  exact hp.trans (price_k11_n05_044 hdet)

#print axioms rows_k11_n05_044

#print axioms normalized_k11_n05_044

#print axioms height_k11_n05_044

#print axioms evaluate_k11_n05_044

#print axioms chopped_k11_n05_044

#print axioms price_k11_n05_044

#print axioms sheet_k11_n05_044

def z_k11_n05_045 : intRows 5 := ![![18662,18662,20892,20892,20892],![15534,20800,20800,20800,22066],![16616,20800,20800,20892,20892],![15534,20800,20800,20892,21974],![18167,18167,20800,20892,21974]]

def a_k11_n05_045 : digs 5 := ![-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000]

def plan_k11_n05_045 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 3 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 3 4 .leaf .leaf) (.node 2 4 .leaf .leaf)))

theorem rows_k11_n05_045 : ∀ i, ∑ j, z_k11_n05_045 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_045 : normalized (scaleRows 100000 z_k11_n05_045) :=
  normalized_of_rows (by decide) rows_k11_n05_045

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_045 : a_k11_n05_045 = fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_045 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_045 : wideNumer (10^18) plan_k11_n05_045 100000 z_k11_n05_045 a_k11_n05_045 = some 15066099380569699974338376489676800000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_045 : Chopped (scaleRows 100000 z_k11_n05_045) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_045 i))) ((15066099380569699974338376489676800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_045]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_045

theorem price_k11_n05_045 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_045)).det = (-2411314038400000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_045) * (normVol 4 * ((15066099380569699974338376489676800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (391067392:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_045 hdet (by decide +kernel)

theorem sheet_k11_n05_045 (hf : FiniteKK 11 4) {D_k11_n05_045 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_045)
    (hasc : D_k11_n05_045 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_045, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_045)).det = (-2411314038400000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_045) ∩ D_k11_n05_045) ≤ (391067392:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_045 100000 z_k11_n05_045 (fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_045 i)) = some 15066099380569699974338376489676800000000000000000000000000 := by
    rw [←height_k11_n05_045]
    exact evaluate_k11_n05_045
  have htracks : tracks 11 D_k11_n05_045 (scaleRows 100000 z_k11_n05_045) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_045 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_045) (D := D_k11_n05_045)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_045 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 15066099380569699974338376489676800000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_045 i)) (Z := z_k11_n05_045) (D := D_k11_n05_045) (t := plan_k11_n05_045)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_045 htracks
  exact hp.trans (price_k11_n05_045 hdet)

#print axioms rows_k11_n05_045

#print axioms normalized_k11_n05_045

#print axioms height_k11_n05_045

#print axioms evaluate_k11_n05_045

#print axioms chopped_k11_n05_045

#print axioms price_k11_n05_045

#print axioms sheet_k11_n05_045

def z_k11_n05_046 : intRows 5 := ![![18662,18662,20892,20892,20892],![15534,20800,20800,20800,22066],![16616,20800,20800,20892,20892],![18708,18708,20800,20892,20892],![18167,18167,20800,20892,21974]]

def a_k11_n05_046 : digs 5 := ![-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000]

def plan_k11_n05_046 : MidPlan 5 3 := (.node 1 3 (.node 2 4 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 2 4 .leaf .leaf)))

theorem rows_k11_n05_046 : ∀ i, ∑ j, z_k11_n05_046 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_046 : normalized (scaleRows 100000 z_k11_n05_046) :=
  normalized_of_rows (by decide) rows_k11_n05_046

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_046 : a_k11_n05_046 = fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_046 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_046 : wideNumer (10^18) plan_k11_n05_046 100000 z_k11_n05_046 a_k11_n05_046 = some 14580203973708590134566399887875200000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_046 : Chopped (scaleRows 100000 z_k11_n05_046) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_046 i))) ((14580203973708590134566399887875200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_046]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_046

theorem price_k11_n05_046 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_046)).det = (1915863641600000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_046) * (normVol 4 * ((14580203973708590134566399887875200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (300694302:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_046 hdet (by decide +kernel)

theorem sheet_k11_n05_046 (hf : FiniteKK 11 4) {D_k11_n05_046 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_046)
    (hasc : D_k11_n05_046 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_046, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_046)).det = (1915863641600000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_046) ∩ D_k11_n05_046) ≤ (300694302:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_046 100000 z_k11_n05_046 (fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_046 i)) = some 14580203973708590134566399887875200000000000000000000000000 := by
    rw [←height_k11_n05_046]
    exact evaluate_k11_n05_046
  have htracks : tracks 11 D_k11_n05_046 (scaleRows 100000 z_k11_n05_046) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_046 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_046) (D := D_k11_n05_046)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_046 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 14580203973708590134566399887875200000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_046 i)) (Z := z_k11_n05_046) (D := D_k11_n05_046) (t := plan_k11_n05_046)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_046 htracks
  exact hp.trans (price_k11_n05_046 hdet)

#print axioms rows_k11_n05_046

#print axioms normalized_k11_n05_046

#print axioms height_k11_n05_046

#print axioms evaluate_k11_n05_046

#print axioms chopped_k11_n05_046

#print axioms price_k11_n05_046

#print axioms sheet_k11_n05_046

def z_k11_n05_047 : intRows 5 := ![![9331,9331,10446,10446,10446],![7767,10400,10400,10400,11033],![8308,10400,10400,10446,10446],![8354,10400,10400,10400,10446],![9377,9377,10400,10400,10446]]

def a_k11_n05_047 : digs 5 := ![-2542500000000000,-2542500000000000,-2542500000000000,-2542500000000000,-2542500000000000]

def plan_k11_n05_047 : MidPlan 5 3 := (.node 1 4 (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k11_n05_047 : ∀ i, ∑ j, z_k11_n05_047 i j = 50000 := by
  decide +kernel

theorem normalized_k11_n05_047 : normalized (scaleRows 50000 z_k11_n05_047) :=
  normalized_of_rows (by decide) rows_k11_n05_047

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_047 : a_k11_n05_047 = fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_047 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_047 : wideNumer (10^18) plan_k11_n05_047 50000 z_k11_n05_047 a_k11_n05_047 = some 3535273248577266283452155036131200000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_047 : Chopped (scaleRows 50000 z_k11_n05_047) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_047 i))) ((3535273248577266283452155036131200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k11_n05_047]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_047

theorem price_k11_n05_047 (hdet : (fullMatrix (scaleRows 50000 z_k11_n05_047)).det = (63533005800000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k11_n05_047) * (normVol 4 * ((3535273248577266283452155036131200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (309477701:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_047 hdet (by decide +kernel)

theorem sheet_k11_n05_047 (hf : FiniteKK 11 4) {D_k11_n05_047 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_047)
    (hasc : D_k11_n05_047 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_047, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k11_n05_047)).det = (63533005800000:ℤ) / (50000^5:ℤ)) :
    sheet 11 (shell (scaleRows 50000 z_k11_n05_047) ∩ D_k11_n05_047) ≤ (309477701:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_047 50000 z_k11_n05_047 (fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_047 i)) = some 3535273248577266283452155036131200000000000000000000000000 := by
    rw [←height_k11_n05_047]
    exact evaluate_k11_n05_047
  have htracks : tracks 11 D_k11_n05_047 (scaleRows 50000 z_k11_n05_047) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_047 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k11_n05_047) (D := D_k11_n05_047)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_047 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 3535273248577266283452155036131200000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_047 i)) (Z := z_k11_n05_047) (D := D_k11_n05_047) (t := plan_k11_n05_047)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_047 htracks
  exact hp.trans (price_k11_n05_047 hdet)

#print axioms rows_k11_n05_047

#print axioms normalized_k11_n05_047

#print axioms height_k11_n05_047

#print axioms evaluate_k11_n05_047

#print axioms chopped_k11_n05_047

#print axioms price_k11_n05_047

#print axioms sheet_k11_n05_047

def z_k11_n05_048 : intRows 5 := ![![9331,9331,10446,10446,10446],![7767,10400,10400,10400,11033],![8308,10400,10400,10446,10446],![9354,9354,10400,10446,10446],![9377,9377,10400,10400,10446]]

def a_k11_n05_048 : digs 5 := ![-2542500000000000,-2542500000000000,-2542500000000000,-2542500000000000,-2542500000000000]

def plan_k11_n05_048 : MidPlan 5 3 := (.node 1 4 (.node 0 2 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k11_n05_048 : ∀ i, ∑ j, z_k11_n05_048 i j = 50000 := by
  decide +kernel

theorem normalized_k11_n05_048 : normalized (scaleRows 50000 z_k11_n05_048) :=
  normalized_of_rows (by decide) rows_k11_n05_048

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_048 : a_k11_n05_048 = fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_048 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_048 : wideNumer (10^18) plan_k11_n05_048 50000 z_k11_n05_048 a_k11_n05_048 = some 3533528231430923880632390207097600000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_048 : Chopped (scaleRows 50000 z_k11_n05_048) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_048 i))) ((3533528231430923880632390207097600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k11_n05_048]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_048

theorem price_k11_n05_048 (hdet : (fullMatrix (scaleRows 50000 z_k11_n05_048)).det = (-64961411600000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k11_n05_048) * (normVol 4 * ((3533528231430923880632390207097600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (316279462:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_048 hdet (by decide +kernel)

theorem sheet_k11_n05_048 (hf : FiniteKK 11 4) {D_k11_n05_048 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_048)
    (hasc : D_k11_n05_048 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_048, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k11_n05_048)).det = (-64961411600000:ℤ) / (50000^5:ℤ)) :
    sheet 11 (shell (scaleRows 50000 z_k11_n05_048) ∩ D_k11_n05_048) ≤ (316279462:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_048 50000 z_k11_n05_048 (fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_048 i)) = some 3533528231430923880632390207097600000000000000000000000000 := by
    rw [←height_k11_n05_048]
    exact evaluate_k11_n05_048
  have htracks : tracks 11 D_k11_n05_048 (scaleRows 50000 z_k11_n05_048) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_048 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k11_n05_048) (D := D_k11_n05_048)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_048 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 3533528231430923880632390207097600000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 50000 (z_k11_n05_048 i)) (Z := z_k11_n05_048) (D := D_k11_n05_048) (t := plan_k11_n05_048)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_048 htracks
  exact hp.trans (price_k11_n05_048 hdet)

#print axioms rows_k11_n05_048

#print axioms normalized_k11_n05_048

#print axioms height_k11_n05_048

#print axioms evaluate_k11_n05_048

#print axioms chopped_k11_n05_048

#print axioms price_k11_n05_048

#print axioms sheet_k11_n05_048

def z_k11_n05_049 : intRows 5 := ![![18662,18662,20892,20892,20892],![15534,20800,20800,20800,22066],![18167,18167,20800,20800,22066],![18708,18708,20800,20892,20892],![18167,18167,20800,20892,21974]]

def a_k11_n05_049 : digs 5 := ![-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000]

def plan_k11_n05_049 : MidPlan 5 3 := (.node 1 3 (.node 1 2 (.node 1 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)))

theorem rows_k11_n05_049 : ∀ i, ∑ j, z_k11_n05_049 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_049 : normalized (scaleRows 100000 z_k11_n05_049) :=
  normalized_of_rows (by decide) rows_k11_n05_049

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_049 : a_k11_n05_049 = fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_049 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_049 : wideNumer (10^18) plan_k11_n05_049 100000 z_k11_n05_049 a_k11_n05_049 = some 14973753304849782424897693909152000000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_049 : Chopped (scaleRows 100000 z_k11_n05_049) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_049 i))) ((14973753304849782424897693909152000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_049]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_049

theorem price_k11_n05_049 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_049)).det = (-2411314038400000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_049) * (normVol 4 * ((14973753304849782424897693909152000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (388670385:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_049 hdet (by decide +kernel)

theorem sheet_k11_n05_049 (hf : FiniteKK 11 4) {D_k11_n05_049 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_049)
    (hasc : D_k11_n05_049 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_049, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_049)).det = (-2411314038400000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_049) ∩ D_k11_n05_049) ≤ (388670385:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_049 100000 z_k11_n05_049 (fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_049 i)) = some 14973753304849782424897693909152000000000000000000000000000 := by
    rw [←height_k11_n05_049]
    exact evaluate_k11_n05_049
  have htracks : tracks 11 D_k11_n05_049 (scaleRows 100000 z_k11_n05_049) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_049 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_049) (D := D_k11_n05_049)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_049 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 14973753304849782424897693909152000000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_049 i)) (Z := z_k11_n05_049) (D := D_k11_n05_049) (t := plan_k11_n05_049)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_049 htracks
  exact hp.trans (price_k11_n05_049 hdet)

#print axioms rows_k11_n05_049

#print axioms normalized_k11_n05_049

#print axioms height_k11_n05_049

#print axioms evaluate_k11_n05_049

#print axioms chopped_k11_n05_049

#print axioms price_k11_n05_049

#print axioms sheet_k11_n05_049

def z_k11_n05_050 : intRows 5 := ![![18662,18662,20892,20892,20892],![15534,20800,20800,20800,22066],![18167,18167,20800,20800,22066],![18708,18708,20800,20892,20892],![18754,18754,20800,20800,20892]]

def a_k11_n05_050 : digs 5 := ![-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000]

def plan_k11_n05_050 : MidPlan 5 3 := (.node 1 4 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 1 3 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k11_n05_050 : ∀ i, ∑ j, z_k11_n05_050 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_050 : normalized (scaleRows 100000 z_k11_n05_050) :=
  normalized_of_rows (by decide) rows_k11_n05_050

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_050 : a_k11_n05_050 = fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_050 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_050 : wideNumer (10^18) plan_k11_n05_050 100000 z_k11_n05_050 a_k11_n05_050 = some 14517234997272670341764825364844800000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_050 : Chopped (scaleRows 100000 z_k11_n05_050) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_050 i))) ((14517234997272670341764825364844800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_050]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_050

theorem price_k11_n05_050 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_050)).det = (2616342588800000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_050) * (normVol 4 * ((14517234997272670341764825364844800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (408860843:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_050 hdet (by decide +kernel)

theorem sheet_k11_n05_050 (hf : FiniteKK 11 4) {D_k11_n05_050 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_050)
    (hasc : D_k11_n05_050 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_050, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_050)).det = (2616342588800000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_050) ∩ D_k11_n05_050) ≤ (408860843:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_050 100000 z_k11_n05_050 (fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_050 i)) = some 14517234997272670341764825364844800000000000000000000000000 := by
    rw [←height_k11_n05_050]
    exact evaluate_k11_n05_050
  have htracks : tracks 11 D_k11_n05_050 (scaleRows 100000 z_k11_n05_050) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_050 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_050) (D := D_k11_n05_050)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_050 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 14517234997272670341764825364844800000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 100000 (z_k11_n05_050 i)) (Z := z_k11_n05_050) (D := D_k11_n05_050) (t := plan_k11_n05_050)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_050 htracks
  exact hp.trans (price_k11_n05_050 hdet)

#print axioms rows_k11_n05_050

#print axioms normalized_k11_n05_050

#print axioms height_k11_n05_050

#print axioms evaluate_k11_n05_050

#print axioms chopped_k11_n05_050

#print axioms price_k11_n05_050

#print axioms sheet_k11_n05_050

def z_k11_n05_051 : intRows 5 := ![![58216,58216,58216,62676,62676],![46602,62400,62400,62400,66198],![49848,62400,62400,62676,62676],![46602,62400,62400,62676,65922],![54501,54501,62400,62676,65922]]

def a_k11_n05_051 : digs 5 := ![-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000]

def plan_k11_n05_051 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 3 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k11_n05_051 : ∀ i, ∑ j, z_k11_n05_051 i j = 300000 := by
  decide +kernel

theorem normalized_k11_n05_051 : normalized (scaleRows 300000 z_k11_n05_051) :=
  normalized_of_rows (by decide) rows_k11_n05_051

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_051 : a_k11_n05_051 = fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_051 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_051 : wideNumer (10^18) plan_k11_n05_051 300000 z_k11_n05_051 a_k11_n05_051 = some 135133440357610969625714275878739200000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_051 : Chopped (scaleRows 300000 z_k11_n05_051) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_051 i))) ((135133440357610969625714275878739200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k11_n05_051]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_051

theorem price_k11_n05_051 (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_051)).det = (8882651879020800000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k11_n05_051) * (normVol 4 * ((135133440357610969625714275878739200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (5908179676:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_051 hdet (by decide +kernel)

theorem sheet_k11_n05_051 (hf : FiniteKK 11 4) {D_k11_n05_051 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_051)
    (hasc : D_k11_n05_051 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_051, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_051)).det = (8882651879020800000:ℤ) / (300000^5:ℤ)) :
    sheet 11 (shell (scaleRows 300000 z_k11_n05_051) ∩ D_k11_n05_051) ≤ (5908179676:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_051 300000 z_k11_n05_051 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_051 i)) = some 135133440357610969625714275878739200000000000000000000000000 := by
    rw [←height_k11_n05_051]
    exact evaluate_k11_n05_051
  have htracks : tracks 11 D_k11_n05_051 (scaleRows 300000 z_k11_n05_051) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_051 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k11_n05_051) (D := D_k11_n05_051)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_051 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 135133440357610969625714275878739200000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_051 i)) (Z := z_k11_n05_051) (D := D_k11_n05_051) (t := plan_k11_n05_051)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_051 htracks
  exact hp.trans (price_k11_n05_051 hdet)

#print axioms rows_k11_n05_051

#print axioms normalized_k11_n05_051

#print axioms height_k11_n05_051

#print axioms evaluate_k11_n05_051

#print axioms chopped_k11_n05_051

#print axioms price_k11_n05_051

#print axioms sheet_k11_n05_051

def z_k11_n05_052 : intRows 5 := ![![58216,58216,58216,62676,62676],![46602,62400,62400,62400,66198],![49848,62400,62400,62676,62676],![56124,56124,62400,62676,62676],![54501,54501,62400,62676,65922]]

def a_k11_n05_052 : digs 5 := ![-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000]

def plan_k11_n05_052 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k11_n05_052 : ∀ i, ∑ j, z_k11_n05_052 i j = 300000 := by
  decide +kernel

theorem normalized_k11_n05_052 : normalized (scaleRows 300000 z_k11_n05_052) :=
  normalized_of_rows (by decide) rows_k11_n05_052

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_052 : a_k11_n05_052 = fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_052 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_052 : wideNumer (10^18) plan_k11_n05_052 300000 z_k11_n05_052 a_k11_n05_052 = some 130776755672994802829719131635452800000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_052 : Chopped (scaleRows 300000 z_k11_n05_052) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_052 i))) ((130776755672994802829719131635452800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k11_n05_052]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_052

theorem price_k11_n05_052 (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_052)).det = (-7057541865139200000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k11_n05_052) * (normVol 4 * ((130776755672994802829719131635452800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (4542890208:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_052 hdet (by decide +kernel)

theorem sheet_k11_n05_052 (hf : FiniteKK 11 4) {D_k11_n05_052 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_052)
    (hasc : D_k11_n05_052 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_052, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_052)).det = (-7057541865139200000:ℤ) / (300000^5:ℤ)) :
    sheet 11 (shell (scaleRows 300000 z_k11_n05_052) ∩ D_k11_n05_052) ≤ (4542890208:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_052 300000 z_k11_n05_052 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_052 i)) = some 130776755672994802829719131635452800000000000000000000000000 := by
    rw [←height_k11_n05_052]
    exact evaluate_k11_n05_052
  have htracks : tracks 11 D_k11_n05_052 (scaleRows 300000 z_k11_n05_052) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_052 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k11_n05_052) (D := D_k11_n05_052)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_052 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 130776755672994802829719131635452800000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_052 i)) (Z := z_k11_n05_052) (D := D_k11_n05_052) (t := plan_k11_n05_052)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_052 htracks
  exact hp.trans (price_k11_n05_052 hdet)

#print axioms rows_k11_n05_052

#print axioms normalized_k11_n05_052

#print axioms height_k11_n05_052

#print axioms evaluate_k11_n05_052

#print axioms chopped_k11_n05_052

#print axioms price_k11_n05_052

#print axioms sheet_k11_n05_052

def z_k11_n05_053 : intRows 5 := ![![29108,29108,29108,31338,31338],![23301,31200,31200,31200,33099],![24924,31200,31200,31338,31338],![25062,31200,31200,31200,31338],![28131,28131,31200,31200,31338]]

def a_k11_n05_053 : digs 5 := ![-7627500000000000,-7627500000000000,-7627500000000000,-7627500000000000,-7627500000000000]

def plan_k11_n05_053 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k11_n05_053 : ∀ i, ∑ j, z_k11_n05_053 i j = 150000 := by
  decide +kernel

theorem normalized_k11_n05_053 : normalized (scaleRows 150000 z_k11_n05_053) :=
  normalized_of_rows (by decide) rows_k11_n05_053

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_053 : a_k11_n05_053 = fun i => ExtD.bitHeight 11 18290559 4 5 150000 (z_k11_n05_053 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_053 : wideNumer (10^18) plan_k11_n05_053 150000 z_k11_n05_053 a_k11_n05_053 = some 31705502541309105443185219734124800000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_053 : Chopped (scaleRows 150000 z_k11_n05_053) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 150000 (z_k11_n05_053 i))) ((31705502541309105443185219734124800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k11_n05_053]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_053

theorem price_k11_n05_053 (hdet : (fullMatrix (scaleRows 150000 z_k11_n05_053)).det = (-234039019539600000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k11_n05_053) * (normVol 4 * ((31705502541309105443185219734124800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (4674994452:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_053 hdet (by decide +kernel)

theorem sheet_k11_n05_053 (hf : FiniteKK 11 4) {D_k11_n05_053 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_053)
    (hasc : D_k11_n05_053 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_053, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 150000 z_k11_n05_053)).det = (-234039019539600000:ℤ) / (150000^5:ℤ)) :
    sheet 11 (shell (scaleRows 150000 z_k11_n05_053) ∩ D_k11_n05_053) ≤ (4674994452:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_053 150000 z_k11_n05_053 (fun i => ExtD.bitHeight 11 18290559 4 5 150000 (z_k11_n05_053 i)) = some 31705502541309105443185219734124800000000000000000000000000 := by
    rw [←height_k11_n05_053]
    exact evaluate_k11_n05_053
  have htracks : tracks 11 D_k11_n05_053 (scaleRows 150000 z_k11_n05_053) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 150000 (z_k11_n05_053 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 150000) (Z := z_k11_n05_053) (D := D_k11_n05_053)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_053 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 31705502541309105443185219734124800000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 150000 (z_k11_n05_053 i)) (Z := z_k11_n05_053) (D := D_k11_n05_053) (t := plan_k11_n05_053)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_053 htracks
  exact hp.trans (price_k11_n05_053 hdet)

#print axioms rows_k11_n05_053

#print axioms normalized_k11_n05_053

#print axioms height_k11_n05_053

#print axioms evaluate_k11_n05_053

#print axioms chopped_k11_n05_053

#print axioms price_k11_n05_053

#print axioms sheet_k11_n05_053

def z_k11_n05_054 : intRows 5 := ![![29108,29108,29108,31338,31338],![23301,31200,31200,31200,33099],![24924,31200,31200,31338,31338],![28062,28062,31200,31338,31338],![28131,28131,31200,31200,31338]]

def a_k11_n05_054 : digs 5 := ![-7627500000000000,-7627500000000000,-7627500000000000,-7627500000000000,-7627500000000000]

def plan_k11_n05_054 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k11_n05_054 : ∀ i, ∑ j, z_k11_n05_054 i j = 150000 := by
  decide +kernel

theorem normalized_k11_n05_054 : normalized (scaleRows 150000 z_k11_n05_054) :=
  normalized_of_rows (by decide) rows_k11_n05_054

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_054 : a_k11_n05_054 = fun i => ExtD.bitHeight 11 18290559 4 5 150000 (z_k11_n05_054 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_054 : wideNumer (10^18) plan_k11_n05_054 150000 z_k11_n05_054 a_k11_n05_054 = some 31692608159809523350360039258075200000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_054 : Chopped (scaleRows 150000 z_k11_n05_054) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 150000 (z_k11_n05_054 i))) ((31692608159809523350360039258075200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k11_n05_054]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_054

theorem price_k11_n05_054 (hdet : (fullMatrix (scaleRows 150000 z_k11_n05_054)).det = (239300893879200000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k11_n05_054) * (normVol 4 * ((31692608159809523350360039258075200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (4778157824:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_054 hdet (by decide +kernel)

theorem sheet_k11_n05_054 (hf : FiniteKK 11 4) {D_k11_n05_054 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_054)
    (hasc : D_k11_n05_054 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_054, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 150000 z_k11_n05_054)).det = (239300893879200000:ℤ) / (150000^5:ℤ)) :
    sheet 11 (shell (scaleRows 150000 z_k11_n05_054) ∩ D_k11_n05_054) ≤ (4778157824:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_054 150000 z_k11_n05_054 (fun i => ExtD.bitHeight 11 18290559 4 5 150000 (z_k11_n05_054 i)) = some 31692608159809523350360039258075200000000000000000000000000 := by
    rw [←height_k11_n05_054]
    exact evaluate_k11_n05_054
  have htracks : tracks 11 D_k11_n05_054 (scaleRows 150000 z_k11_n05_054) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 150000 (z_k11_n05_054 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 150000) (Z := z_k11_n05_054) (D := D_k11_n05_054)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_054 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 31692608159809523350360039258075200000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 150000 (z_k11_n05_054 i)) (Z := z_k11_n05_054) (D := D_k11_n05_054) (t := plan_k11_n05_054)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_054 htracks
  exact hp.trans (price_k11_n05_054 hdet)

#print axioms rows_k11_n05_054

#print axioms normalized_k11_n05_054

#print axioms height_k11_n05_054

#print axioms evaluate_k11_n05_054

#print axioms chopped_k11_n05_054

#print axioms price_k11_n05_054

#print axioms sheet_k11_n05_054

def z_k11_n05_055 : intRows 5 := ![![58216,58216,58216,62676,62676],![46602,62400,62400,62400,66198],![54501,54501,62400,62400,66198],![56124,56124,62400,62676,62676],![54501,54501,62400,62676,65922]]

def a_k11_n05_055 : digs 5 := ![-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000]

def plan_k11_n05_055 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 0 2 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k11_n05_055 : ∀ i, ∑ j, z_k11_n05_055 i j = 300000 := by
  decide +kernel

theorem normalized_k11_n05_055 : normalized (scaleRows 300000 z_k11_n05_055) :=
  normalized_of_rows (by decide) rows_k11_n05_055

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_055 : a_k11_n05_055 = fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_055 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_055 : wideNumer (10^18) plan_k11_n05_055 300000 z_k11_n05_055 a_k11_n05_055 = some 134257379298154373117178480735561600000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_055 : Chopped (scaleRows 300000 z_k11_n05_055) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_055 i))) ((134257379298154373117178480735561600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k11_n05_055]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_055

theorem price_k11_n05_055 (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_055)).det = (8882651879020800000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k11_n05_055) * (normVol 4 * ((134257379298154373117178480735561600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (5869877342:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_055 hdet (by decide +kernel)

theorem sheet_k11_n05_055 (hf : FiniteKK 11 4) {D_k11_n05_055 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_055)
    (hasc : D_k11_n05_055 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_055, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_055)).det = (8882651879020800000:ℤ) / (300000^5:ℤ)) :
    sheet 11 (shell (scaleRows 300000 z_k11_n05_055) ∩ D_k11_n05_055) ≤ (5869877342:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_055 300000 z_k11_n05_055 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_055 i)) = some 134257379298154373117178480735561600000000000000000000000000 := by
    rw [←height_k11_n05_055]
    exact evaluate_k11_n05_055
  have htracks : tracks 11 D_k11_n05_055 (scaleRows 300000 z_k11_n05_055) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_055 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k11_n05_055) (D := D_k11_n05_055)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_055 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 134257379298154373117178480735561600000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_055 i)) (Z := z_k11_n05_055) (D := D_k11_n05_055) (t := plan_k11_n05_055)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_055 htracks
  exact hp.trans (price_k11_n05_055 hdet)

#print axioms rows_k11_n05_055

#print axioms normalized_k11_n05_055

#print axioms height_k11_n05_055

#print axioms evaluate_k11_n05_055

#print axioms chopped_k11_n05_055

#print axioms price_k11_n05_055

#print axioms sheet_k11_n05_055

def z_k11_n05_056 : intRows 5 := ![![58216,58216,58216,62676,62676],![46602,62400,62400,62400,66198],![54501,54501,62400,62400,66198],![56124,56124,62400,62676,62676],![56262,56262,62400,62400,62676]]

def a_k11_n05_056 : digs 5 := ![-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000]

def plan_k11_n05_056 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k11_n05_056 : ∀ i, ∑ j, z_k11_n05_056 i j = 300000 := by
  decide +kernel

theorem normalized_k11_n05_056 : normalized (scaleRows 300000 z_k11_n05_056) :=
  normalized_of_rows (by decide) rows_k11_n05_056

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_056 : a_k11_n05_056 = fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_056 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_056 : wideNumer (10^18) plan_k11_n05_056 300000 z_k11_n05_056 a_k11_n05_056 = some 130200680860940950405469486434137600000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_056 : Chopped (scaleRows 300000 z_k11_n05_056) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_056 i))) ((130200680860940950405469486434137600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k11_n05_056]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_056

theorem price_k11_n05_056 (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_056)).det = (-9637923572985600000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k11_n05_056) * (normVol 4 * ((130200680860940950405469486434137600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (6176535647:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_056 hdet (by decide +kernel)

theorem sheet_k11_n05_056 (hf : FiniteKK 11 4) {D_k11_n05_056 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_056)
    (hasc : D_k11_n05_056 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_056, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_056)).det = (-9637923572985600000:ℤ) / (300000^5:ℤ)) :
    sheet 11 (shell (scaleRows 300000 z_k11_n05_056) ∩ D_k11_n05_056) ≤ (6176535647:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_056 300000 z_k11_n05_056 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_056 i)) = some 130200680860940950405469486434137600000000000000000000000000 := by
    rw [←height_k11_n05_056]
    exact evaluate_k11_n05_056
  have htracks : tracks 11 D_k11_n05_056 (scaleRows 300000 z_k11_n05_056) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_056 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k11_n05_056) (D := D_k11_n05_056)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_056 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 130200680860940950405469486434137600000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_056 i)) (Z := z_k11_n05_056) (D := D_k11_n05_056) (t := plan_k11_n05_056)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_056 htracks
  exact hp.trans (price_k11_n05_056 hdet)

#print axioms rows_k11_n05_056

#print axioms normalized_k11_n05_056

#print axioms height_k11_n05_056

#print axioms evaluate_k11_n05_056

#print axioms chopped_k11_n05_056

#print axioms price_k11_n05_056

#print axioms sheet_k11_n05_056

def z_k11_n05_057 : intRows 5 := ![![58216,58216,58216,62676,62676],![57134,57134,57134,62676,65922],![46602,62400,62400,62400,66198],![46602,62400,62400,62676,65922],![54501,54501,62400,62676,65922]]

def a_k11_n05_057 : digs 5 := ![-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000]

def plan_k11_n05_057 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k11_n05_057 : ∀ i, ∑ j, z_k11_n05_057 i j = 300000 := by
  decide +kernel

theorem normalized_k11_n05_057 : normalized (scaleRows 300000 z_k11_n05_057) :=
  normalized_of_rows (by decide) rows_k11_n05_057

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_057 : a_k11_n05_057 = fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_057 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_057 : wideNumer (10^18) plan_k11_n05_057 300000 z_k11_n05_057 a_k11_n05_057 = some 138324712481840215387178144328297600000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_057 : Chopped (scaleRows 300000 z_k11_n05_057) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_057 i))) ((138324712481840215387178144328297600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k11_n05_057]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_057

theorem price_k11_n05_057 (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_057)).det = (11179743019819200000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k11_n05_057) * (normVol 4 * ((138324712481840215387178144328297600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (7611667624:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_057 hdet (by decide +kernel)

theorem sheet_k11_n05_057 (hf : FiniteKK 11 4) {D_k11_n05_057 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_057)
    (hasc : D_k11_n05_057 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_057, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_057)).det = (11179743019819200000:ℤ) / (300000^5:ℤ)) :
    sheet 11 (shell (scaleRows 300000 z_k11_n05_057) ∩ D_k11_n05_057) ≤ (7611667624:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_057 300000 z_k11_n05_057 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_057 i)) = some 138324712481840215387178144328297600000000000000000000000000 := by
    rw [←height_k11_n05_057]
    exact evaluate_k11_n05_057
  have htracks : tracks 11 D_k11_n05_057 (scaleRows 300000 z_k11_n05_057) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_057 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k11_n05_057) (D := D_k11_n05_057)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_057 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 138324712481840215387178144328297600000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_057 i)) (Z := z_k11_n05_057) (D := D_k11_n05_057) (t := plan_k11_n05_057)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_057 htracks
  exact hp.trans (price_k11_n05_057 hdet)

#print axioms rows_k11_n05_057

#print axioms normalized_k11_n05_057

#print axioms height_k11_n05_057

#print axioms evaluate_k11_n05_057

#print axioms chopped_k11_n05_057

#print axioms price_k11_n05_057

#print axioms sheet_k11_n05_057

def z_k11_n05_058 : intRows 5 := ![![58216,58216,58216,62676,62676],![57134,57134,57134,62676,65922],![46602,62400,62400,62400,66198],![54501,54501,62400,62400,66198],![54501,54501,62400,62676,65922]]

def a_k11_n05_058 : digs 5 := ![-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000]

def plan_k11_n05_058 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k11_n05_058 : ∀ i, ∑ j, z_k11_n05_058 i j = 300000 := by
  decide +kernel

theorem normalized_k11_n05_058 : normalized (scaleRows 300000 z_k11_n05_058) :=
  normalized_of_rows (by decide) rows_k11_n05_058

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_058 : a_k11_n05_058 = fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_058 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_058 : wideNumer (10^18) plan_k11_n05_058 300000 z_k11_n05_058 a_k11_n05_058 = some 137875735381503020211741737976969600000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_058 : Chopped (scaleRows 300000 z_k11_n05_058) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_058 i))) ((137875735381503020211741737976969600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k11_n05_058]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_058

theorem price_k11_n05_058 (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_058)).det = (-11179743019819200000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k11_n05_058) * (normVol 4 * ((137875735381503020211741737976969600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (7586961522:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_058 hdet (by decide +kernel)

theorem sheet_k11_n05_058 (hf : FiniteKK 11 4) {D_k11_n05_058 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_058)
    (hasc : D_k11_n05_058 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_058, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_058)).det = (-11179743019819200000:ℤ) / (300000^5:ℤ)) :
    sheet 11 (shell (scaleRows 300000 z_k11_n05_058) ∩ D_k11_n05_058) ≤ (7586961522:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_058 300000 z_k11_n05_058 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_058 i)) = some 137875735381503020211741737976969600000000000000000000000000 := by
    rw [←height_k11_n05_058]
    exact evaluate_k11_n05_058
  have htracks : tracks 11 D_k11_n05_058 (scaleRows 300000 z_k11_n05_058) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_058 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k11_n05_058) (D := D_k11_n05_058)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_058 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 137875735381503020211741737976969600000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_058 i)) (Z := z_k11_n05_058) (D := D_k11_n05_058) (t := plan_k11_n05_058)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_058 htracks
  exact hp.trans (price_k11_n05_058 hdet)

#print axioms rows_k11_n05_058

#print axioms normalized_k11_n05_058

#print axioms height_k11_n05_058

#print axioms evaluate_k11_n05_058

#print axioms chopped_k11_n05_058

#print axioms price_k11_n05_058

#print axioms sheet_k11_n05_058

def z_k11_n05_059 : intRows 5 := ![![58216,58216,58216,62676,62676],![57134,57134,57134,62676,65922],![46602,62400,62400,62400,66198],![54501,54501,62400,62400,66198],![57134,57134,57134,62400,66198]]

def a_k11_n05_059 : digs 5 := ![-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000]

def plan_k11_n05_059 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k11_n05_059 : ∀ i, ∑ j, z_k11_n05_059 i j = 300000 := by
  decide +kernel

theorem normalized_k11_n05_059 : normalized (scaleRows 300000 z_k11_n05_059) :=
  normalized_of_rows (by decide) rows_k11_n05_059

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_059 : a_k11_n05_059 = fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_059 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_059 : wideNumer (10^18) plan_k11_n05_059 300000 z_k11_n05_059 a_k11_n05_059 = some 137714928820508872519810470596592000000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_059 : Chopped (scaleRows 300000 z_k11_n05_059) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_059 i))) ((137714928820508872519810470596592000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k11_n05_059]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_059

theorem price_k11_n05_059 (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_059)).det = (11179743019819200000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k11_n05_059) * (normVol 4 * ((137714928820508872519810470596592000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (7578112734:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_059 hdet (by decide +kernel)

theorem sheet_k11_n05_059 (hf : FiniteKK 11 4) {D_k11_n05_059 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_059)
    (hasc : D_k11_n05_059 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_059, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_059)).det = (11179743019819200000:ℤ) / (300000^5:ℤ)) :
    sheet 11 (shell (scaleRows 300000 z_k11_n05_059) ∩ D_k11_n05_059) ≤ (7578112734:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_059 300000 z_k11_n05_059 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_059 i)) = some 137714928820508872519810470596592000000000000000000000000000 := by
    rw [←height_k11_n05_059]
    exact evaluate_k11_n05_059
  have htracks : tracks 11 D_k11_n05_059 (scaleRows 300000 z_k11_n05_059) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_059 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k11_n05_059) (D := D_k11_n05_059)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_059 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 137714928820508872519810470596592000000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_059 i)) (Z := z_k11_n05_059) (D := D_k11_n05_059) (t := plan_k11_n05_059)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_059 htracks
  exact hp.trans (price_k11_n05_059 hdet)

#print axioms rows_k11_n05_059

#print axioms normalized_k11_n05_059

#print axioms height_k11_n05_059

#print axioms evaluate_k11_n05_059

#print axioms chopped_k11_n05_059

#print axioms price_k11_n05_059

#print axioms sheet_k11_n05_059

def z_k11_n05_060 : intRows 5 := ![![29108,29108,29108,31338,31338],![23301,31200,31200,31200,33099],![25062,31200,31200,31200,31338],![28131,28131,31200,31200,31338],![29154,29154,29154,31200,31338]]

def a_k11_n05_060 : digs 5 := ![-7627500000000000,-7627500000000000,-7627500000000000,-7627500000000000,-7627500000000000]

def plan_k11_n05_060 : MidPlan 5 3 := (.node 1 4 (.node 0 2 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k11_n05_060 : ∀ i, ∑ j, z_k11_n05_060 i j = 150000 := by
  decide +kernel

theorem normalized_k11_n05_060 : normalized (scaleRows 150000 z_k11_n05_060) :=
  normalized_of_rows (by decide) rows_k11_n05_060

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_060 : a_k11_n05_060 = fun i => ExtD.bitHeight 11 18290559 4 5 150000 (z_k11_n05_060 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_060 : wideNumer (10^18) plan_k11_n05_060 150000 z_k11_n05_060 a_k11_n05_060 = some 31514751306472653350604894269772000000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_060 : Chopped (scaleRows 150000 z_k11_n05_060) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 150000 (z_k11_n05_060 i))) ((31514751306472653350604894269772000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k11_n05_060]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_060

theorem price_k11_n05_060 (hdet : (fullMatrix (scaleRows 150000 z_k11_n05_060)).det = (228892846069800000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k11_n05_060) * (normVol 4 * ((31514751306472653350604894269772000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (4544690286:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_060 hdet (by decide +kernel)

theorem sheet_k11_n05_060 (hf : FiniteKK 11 4) {D_k11_n05_060 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_060)
    (hasc : D_k11_n05_060 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_060, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 150000 z_k11_n05_060)).det = (228892846069800000:ℤ) / (150000^5:ℤ)) :
    sheet 11 (shell (scaleRows 150000 z_k11_n05_060) ∩ D_k11_n05_060) ≤ (4544690286:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_060 150000 z_k11_n05_060 (fun i => ExtD.bitHeight 11 18290559 4 5 150000 (z_k11_n05_060 i)) = some 31514751306472653350604894269772000000000000000000000000000 := by
    rw [←height_k11_n05_060]
    exact evaluate_k11_n05_060
  have htracks : tracks 11 D_k11_n05_060 (scaleRows 150000 z_k11_n05_060) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 150000 (z_k11_n05_060 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 150000) (Z := z_k11_n05_060) (D := D_k11_n05_060)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_060 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 31514751306472653350604894269772000000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 150000 (z_k11_n05_060 i)) (Z := z_k11_n05_060) (D := D_k11_n05_060) (t := plan_k11_n05_060)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_060 htracks
  exact hp.trans (price_k11_n05_060 hdet)

#print axioms rows_k11_n05_060

#print axioms normalized_k11_n05_060

#print axioms height_k11_n05_060

#print axioms evaluate_k11_n05_060

#print axioms chopped_k11_n05_060

#print axioms price_k11_n05_060

#print axioms sheet_k11_n05_060

def z_k11_n05_061 : intRows 5 := ![![58216,58216,58216,62676,62676],![46602,62400,62400,62400,66198],![54501,54501,62400,62400,66198],![56262,56262,62400,62400,62676],![58308,58308,58308,62400,62676]]

def a_k11_n05_061 : digs 5 := ![-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000]

def plan_k11_n05_061 : MidPlan 5 3 := (.node 1 4 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k11_n05_061 : ∀ i, ∑ j, z_k11_n05_061 i j = 300000 := by
  decide +kernel

theorem normalized_k11_n05_061 : normalized (scaleRows 300000 z_k11_n05_061) :=
  normalized_of_rows (by decide) rows_k11_n05_061

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_061 : a_k11_n05_061 = fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_061 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_061 : wideNumer (10^18) plan_k11_n05_061 300000 z_k11_n05_061 a_k11_n05_061 = some 129745848733679166782229934881667200000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_061 : Chopped (scaleRows 300000 z_k11_n05_061) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_061 i))) ((129745848733679166782229934881667200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k11_n05_061]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_061

theorem price_k11_n05_061 (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_061)).det = (-9425999823292800000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k11_n05_061) * (normVol 4 * ((129745848733679166782229934881667200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (6019620568:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_061 hdet (by decide +kernel)

theorem sheet_k11_n05_061 (hf : FiniteKK 11 4) {D_k11_n05_061 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_061)
    (hasc : D_k11_n05_061 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_061, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_061)).det = (-9425999823292800000:ℤ) / (300000^5:ℤ)) :
    sheet 11 (shell (scaleRows 300000 z_k11_n05_061) ∩ D_k11_n05_061) ≤ (6019620568:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_061 300000 z_k11_n05_061 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_061 i)) = some 129745848733679166782229934881667200000000000000000000000000 := by
    rw [←height_k11_n05_061]
    exact evaluate_k11_n05_061
  have htracks : tracks 11 D_k11_n05_061 (scaleRows 300000 z_k11_n05_061) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_061 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k11_n05_061) (D := D_k11_n05_061)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_061 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 129745848733679166782229934881667200000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_061 i)) (Z := z_k11_n05_061) (D := D_k11_n05_061) (t := plan_k11_n05_061)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_061 htracks
  exact hp.trans (price_k11_n05_061 hdet)

#print axioms rows_k11_n05_061

#print axioms normalized_k11_n05_061

#print axioms height_k11_n05_061

#print axioms evaluate_k11_n05_061

#print axioms chopped_k11_n05_061

#print axioms price_k11_n05_061

#print axioms sheet_k11_n05_061

def z_k11_n05_062 : intRows 5 := ![![58216,58216,58216,62676,62676],![46602,62400,62400,62400,66198],![54501,54501,62400,62400,66198],![57134,57134,57134,62400,66198],![58308,58308,58308,62400,62676]]

def a_k11_n05_062 : digs 5 := ![-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000]

def plan_k11_n05_062 : MidPlan 5 3 := (.node 1 4 (.node 2 4 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k11_n05_062 : ∀ i, ∑ j, z_k11_n05_062 i j = 300000 := by
  decide +kernel

theorem normalized_k11_n05_062 : normalized (scaleRows 300000 z_k11_n05_062) :=
  normalized_of_rows (by decide) rows_k11_n05_062

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_062 : a_k11_n05_062 = fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_062 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_062 : wideNumer (10^18) plan_k11_n05_062 300000 z_k11_n05_062 a_k11_n05_062 = some 133637191859610365012538686751888000000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_062 : Chopped (scaleRows 300000 z_k11_n05_062) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_062 i))) ((133637191859610365012538686751888000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k11_n05_062]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_062

theorem price_k11_n05_062 (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_062)).det = (12130331150894400000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k11_n05_062) * (normVol 4 * ((133637191859610365012538686751888000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (7978995442:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_062 hdet (by decide +kernel)

theorem sheet_k11_n05_062 (hf : FiniteKK 11 4) {D_k11_n05_062 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_062)
    (hasc : D_k11_n05_062 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_062, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_062)).det = (12130331150894400000:ℤ) / (300000^5:ℤ)) :
    sheet 11 (shell (scaleRows 300000 z_k11_n05_062) ∩ D_k11_n05_062) ≤ (7978995442:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_062 300000 z_k11_n05_062 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_062 i)) = some 133637191859610365012538686751888000000000000000000000000000 := by
    rw [←height_k11_n05_062]
    exact evaluate_k11_n05_062
  have htracks : tracks 11 D_k11_n05_062 (scaleRows 300000 z_k11_n05_062) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_062 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k11_n05_062) (D := D_k11_n05_062)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_062 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 133637191859610365012538686751888000000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_062 i)) (Z := z_k11_n05_062) (D := D_k11_n05_062) (t := plan_k11_n05_062)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_062 htracks
  exact hp.trans (price_k11_n05_062 hdet)

#print axioms rows_k11_n05_062

#print axioms normalized_k11_n05_062

#print axioms height_k11_n05_062

#print axioms evaluate_k11_n05_062

#print axioms chopped_k11_n05_062

#print axioms price_k11_n05_062

#print axioms sheet_k11_n05_062

def z_k11_n05_063 : intRows 5 := ![![57134,57134,57134,57134,71464],![59331,59331,59331,59331,62676],![50124,62400,62400,62400,62676],![56262,56262,62400,62400,62676],![58308,58308,58308,62400,62676]]

def a_k11_n05_063 : digs 5 := ![-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000]

def plan_k11_n05_063 : MidPlan 5 3 := (.node 0 2 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 1 2 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k11_n05_063 : ∀ i, ∑ j, z_k11_n05_063 i j = 300000 := by
  decide +kernel

theorem normalized_k11_n05_063 : normalized (scaleRows 300000 z_k11_n05_063) :=
  normalized_of_rows (by decide) rows_k11_n05_063

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_063 : a_k11_n05_063 = fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_063 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_063 : wideNumer (10^18) plan_k11_n05_063 300000 z_k11_n05_063 a_k11_n05_063 = some 131692749521179454853113912227228800000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_063 : Chopped (scaleRows 300000 z_k11_n05_063) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_063 i))) ((131692749521179454853113912227228800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k11_n05_063]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_063

theorem price_k11_n05_063 (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_063)).det = (203221990359273600000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k11_n05_063) * (normVol 4 * ((131692749521179454853113912227228800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (131728814809:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_063 hdet (by decide +kernel)

theorem sheet_k11_n05_063 (hf : FiniteKK 11 4) {D_k11_n05_063 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_063)
    (hasc : D_k11_n05_063 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_063, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_063)).det = (203221990359273600000:ℤ) / (300000^5:ℤ)) :
    sheet 11 (shell (scaleRows 300000 z_k11_n05_063) ∩ D_k11_n05_063) ≤ (131728814809:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_063 300000 z_k11_n05_063 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_063 i)) = some 131692749521179454853113912227228800000000000000000000000000 := by
    rw [←height_k11_n05_063]
    exact evaluate_k11_n05_063
  have htracks : tracks 11 D_k11_n05_063 (scaleRows 300000 z_k11_n05_063) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_063 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k11_n05_063) (D := D_k11_n05_063)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_063 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 131692749521179454853113912227228800000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_063 i)) (Z := z_k11_n05_063) (D := D_k11_n05_063) (t := plan_k11_n05_063)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_063 htracks
  exact hp.trans (price_k11_n05_063 hdet)

#print axioms rows_k11_n05_063

#print axioms normalized_k11_n05_063

#print axioms height_k11_n05_063

#print axioms evaluate_k11_n05_063

#print axioms chopped_k11_n05_063

#print axioms price_k11_n05_063

#print axioms sheet_k11_n05_063

def z_k11_n05_064 : intRows 5 := ![![28567,28567,28567,28567,35732],![23301,31200,31200,31200,33099],![25062,31200,31200,31200,31338],![28131,28131,31200,31200,31338],![29154,29154,29154,31200,31338]]

def a_k11_n05_064 : digs 5 := ![-7627500000000000,-7627500000000000,-7627500000000000,-7627500000000000,-7627500000000000]

def plan_k11_n05_064 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k11_n05_064 : ∀ i, ∑ j, z_k11_n05_064 i j = 150000 := by
  decide +kernel

theorem normalized_k11_n05_064 : normalized (scaleRows 150000 z_k11_n05_064) :=
  normalized_of_rows (by decide) rows_k11_n05_064

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_064 : a_k11_n05_064 = fun i => ExtD.bitHeight 11 18290559 4 5 150000 (z_k11_n05_064 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_064 : wideNumer (10^18) plan_k11_n05_064 150000 z_k11_n05_064 a_k11_n05_064 = some 34194798035966748096329730078484800000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_064 : Chopped (scaleRows 150000 z_k11_n05_064) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 150000 (z_k11_n05_064 i))) ((34194798035966748096329730078484800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k11_n05_064]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_064

theorem price_k11_n05_064 (hdet : (fullMatrix (scaleRows 150000 z_k11_n05_064)).det = (-4367209157259300000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k11_n05_064) * (normVol 4 * ((34194798035966748096329730078484800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (94085397344:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_064 hdet (by decide +kernel)

theorem sheet_k11_n05_064 (hf : FiniteKK 11 4) {D_k11_n05_064 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_064)
    (hasc : D_k11_n05_064 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_064, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 150000 z_k11_n05_064)).det = (-4367209157259300000:ℤ) / (150000^5:ℤ)) :
    sheet 11 (shell (scaleRows 150000 z_k11_n05_064) ∩ D_k11_n05_064) ≤ (94085397344:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_064 150000 z_k11_n05_064 (fun i => ExtD.bitHeight 11 18290559 4 5 150000 (z_k11_n05_064 i)) = some 34194798035966748096329730078484800000000000000000000000000 := by
    rw [←height_k11_n05_064]
    exact evaluate_k11_n05_064
  have htracks : tracks 11 D_k11_n05_064 (scaleRows 150000 z_k11_n05_064) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 150000 (z_k11_n05_064 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 150000) (Z := z_k11_n05_064) (D := D_k11_n05_064)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_064 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 34194798035966748096329730078484800000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 150000 (z_k11_n05_064 i)) (Z := z_k11_n05_064) (D := D_k11_n05_064) (t := plan_k11_n05_064)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_064 htracks
  exact hp.trans (price_k11_n05_064 hdet)

#print axioms rows_k11_n05_064

#print axioms normalized_k11_n05_064

#print axioms height_k11_n05_064

#print axioms evaluate_k11_n05_064

#print axioms chopped_k11_n05_064

#print axioms price_k11_n05_064

#print axioms sheet_k11_n05_064

def z_k11_n05_065 : intRows 5 := ![![57134,57134,57134,57134,71464],![46602,62400,62400,62400,66198],![54501,54501,62400,62400,66198],![56262,56262,62400,62400,62676],![58308,58308,58308,62400,62676]]

def a_k11_n05_065 : digs 5 := ![-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000]

def plan_k11_n05_065 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k11_n05_065 : ∀ i, ∑ j, z_k11_n05_065 i j = 300000 := by
  decide +kernel

theorem normalized_k11_n05_065 : normalized (scaleRows 300000 z_k11_n05_065) :=
  normalized_of_rows (by decide) rows_k11_n05_065

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_065 : a_k11_n05_065 = fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_065 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_065 : wideNumer (10^18) plan_k11_n05_065 300000 z_k11_n05_065 a_k11_n05_065 = some 140376573905461120085120548898169600000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_065 : Chopped (scaleRows 300000 z_k11_n05_065) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_065 i))) ((140376573905461120085120548898169600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k11_n05_065]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_065

theorem price_k11_n05_065 (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_065)).det = (179845344454564800000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k11_n05_065) * (normVol 4 * ((140376573905461120085120548898169600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (124263063832:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_065 hdet (by decide +kernel)

theorem sheet_k11_n05_065 (hf : FiniteKK 11 4) {D_k11_n05_065 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_065)
    (hasc : D_k11_n05_065 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_065, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_065)).det = (179845344454564800000:ℤ) / (300000^5:ℤ)) :
    sheet 11 (shell (scaleRows 300000 z_k11_n05_065) ∩ D_k11_n05_065) ≤ (124263063832:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_065 300000 z_k11_n05_065 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_065 i)) = some 140376573905461120085120548898169600000000000000000000000000 := by
    rw [←height_k11_n05_065]
    exact evaluate_k11_n05_065
  have htracks : tracks 11 D_k11_n05_065 (scaleRows 300000 z_k11_n05_065) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_065 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k11_n05_065) (D := D_k11_n05_065)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_065 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 140376573905461120085120548898169600000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_065 i)) (Z := z_k11_n05_065) (D := D_k11_n05_065) (t := plan_k11_n05_065)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_065 htracks
  exact hp.trans (price_k11_n05_065 hdet)

#print axioms rows_k11_n05_065

#print axioms normalized_k11_n05_065

#print axioms height_k11_n05_065

#print axioms evaluate_k11_n05_065

#print axioms chopped_k11_n05_065

#print axioms price_k11_n05_065

#print axioms sheet_k11_n05_065

def z_k11_n05_066 : intRows 5 := ![![57134,57134,57134,57134,71464],![46602,62400,62400,62400,66198],![54501,54501,62400,62400,66198],![57134,57134,57134,62400,66198],![58308,58308,58308,62400,62676]]

def a_k11_n05_066 : digs 5 := ![-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000]

def plan_k11_n05_066 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k11_n05_066 : ∀ i, ∑ j, z_k11_n05_066 i j = 300000 := by
  decide +kernel

theorem normalized_k11_n05_066 : normalized (scaleRows 300000 z_k11_n05_066) :=
  normalized_of_rows (by decide) rows_k11_n05_066

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_066 : a_k11_n05_066 = fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_066 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_066 : wideNumer (10^18) plan_k11_n05_066 300000 z_k11_n05_066 a_k11_n05_066 = some 144403194113128156296565156603622400000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_066 : Chopped (scaleRows 300000 z_k11_n05_066) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_066 i))) ((144403194113128156296565156603622400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k11_n05_066]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_066

theorem price_k11_n05_066 (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_066)).det = (-231443202321050400000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k11_n05_066) * (normVol 4 * ((144403194113128156296565156603622400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (164501343098:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_066 hdet (by decide +kernel)

theorem sheet_k11_n05_066 (hf : FiniteKK 11 4) {D_k11_n05_066 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_066)
    (hasc : D_k11_n05_066 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_066, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_066)).det = (-231443202321050400000:ℤ) / (300000^5:ℤ)) :
    sheet 11 (shell (scaleRows 300000 z_k11_n05_066) ∩ D_k11_n05_066) ≤ (164501343098:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_066 300000 z_k11_n05_066 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_066 i)) = some 144403194113128156296565156603622400000000000000000000000000 := by
    rw [←height_k11_n05_066]
    exact evaluate_k11_n05_066
  have htracks : tracks 11 D_k11_n05_066 (scaleRows 300000 z_k11_n05_066) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_066 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 4) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k11_n05_066) (D := D_k11_n05_066)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_066 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 144403194113128156296565156603622400000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 4 5 300000 (z_k11_n05_066 i)) (Z := z_k11_n05_066) (D := D_k11_n05_066) (t := plan_k11_n05_066)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_066 htracks
  exact hp.trans (price_k11_n05_066 hdet)

#print axioms rows_k11_n05_066

#print axioms normalized_k11_n05_066

#print axioms height_k11_n05_066

#print axioms evaluate_k11_n05_066

#print axioms chopped_k11_n05_066

#print axioms price_k11_n05_066

#print axioms sheet_k11_n05_066

def z_k11_n05_067 : intRows 5 := ![![4108,5223,5223,5223,5223],![4200,5200,5200,5200,5200],![4131,5200,5223,5223,5223],![4154,5200,5200,5223,5223],![4177,5200,5200,5200,5223]]

def a_k11_n05_067 : digs 5 := ![-1271250000000000,-1271250000000000,-1271250000000000,-1271250000000000,-1271250000000000]

def plan_k11_n05_067 : MidPlan 5 3 := (.node 0 1 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k11_n05_067 : ∀ i, ∑ j, z_k11_n05_067 i j = 25000 := by
  decide +kernel

theorem normalized_k11_n05_067 : normalized (scaleRows 25000 z_k11_n05_067) :=
  normalized_of_rows (by decide) rows_k11_n05_067

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_067 : a_k11_n05_067 = fun i => ExtD.bitHeight 11 18290559 5 5 25000 (z_k11_n05_067 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_067 : wideNumer (10^18) plan_k11_n05_067 25000 z_k11_n05_067 a_k11_n05_067 = some 865873248670862736256667072799000000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_067 : Chopped (scaleRows 25000 z_k11_n05_067) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 25000 (z_k11_n05_067 i))) ((865873248670862736256667072799000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000) := by
  rw [←height_k11_n05_067]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_067

theorem price_k11_n05_067 (hdet : (fullMatrix (scaleRows 25000 z_k11_n05_067)).det = (-6996025000:ℤ) / (25000^5:ℤ)) :
    jac (scaleRows 25000 z_k11_n05_067) * (normVol 4 * ((865873248670862736256667072799000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000)) ≤
      (1068373:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_067 hdet (by decide +kernel)

theorem sheet_k11_n05_067 (hf : FiniteKK 11 4) {D_k11_n05_067 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_067)
    (hasc : D_k11_n05_067 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_067, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 25000 z_k11_n05_067)).det = (-6996025000:ℤ) / (25000^5:ℤ)) :
    sheet 11 (shell (scaleRows 25000 z_k11_n05_067) ∩ D_k11_n05_067) ≤ (1068373:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_067 25000 z_k11_n05_067 (fun i => ExtD.bitHeight 11 18290559 5 5 25000 (z_k11_n05_067 i)) = some 865873248670862736256667072799000000000000000000000000000 := by
    rw [←height_k11_n05_067]
    exact evaluate_k11_n05_067
  have htracks : tracks 11 D_k11_n05_067 (scaleRows 25000 z_k11_n05_067) (scaleVec 150000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 25000 (z_k11_n05_067 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 25000) (Z := z_k11_n05_067) (D := D_k11_n05_067)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_067 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 25000) (e := 150000000000000)
    (c := 865873248670862736256667072799000000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 5 5 25000 (z_k11_n05_067 i)) (Z := z_k11_n05_067) (D := D_k11_n05_067) (t := plan_k11_n05_067)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_067 htracks
  exact hp.trans (price_k11_n05_067 hdet)

#print axioms rows_k11_n05_067

#print axioms normalized_k11_n05_067

#print axioms height_k11_n05_067

#print axioms evaluate_k11_n05_067

#print axioms chopped_k11_n05_067

#print axioms price_k11_n05_067

#print axioms sheet_k11_n05_067

def z_k11_n05_068 : intRows 5 := ![![9331,9331,10446,10446,10446],![8400,10400,10400,10400,10400],![8262,10400,10446,10446,10446],![8308,10400,10400,10446,10446],![8354,10400,10400,10400,10446]]

def a_k11_n05_068 : digs 5 := ![-2542500000000000,-2542500000000000,-2542500000000000,-2542500000000000,-2542500000000000]

def plan_k11_n05_068 : MidPlan 5 3 := (.node 0 2 (.node 0 2 (.node 0 2 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 3 (.node 0 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k11_n05_068 : ∀ i, ∑ j, z_k11_n05_068 i j = 50000 := by
  decide +kernel

theorem normalized_k11_n05_068 : normalized (scaleRows 50000 z_k11_n05_068) :=
  normalized_of_rows (by decide) rows_k11_n05_068

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_068 : a_k11_n05_068 = fun i => ExtD.bitHeight 11 18290559 5 5 50000 (z_k11_n05_068 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_068 : wideNumer (10^18) plan_k11_n05_068 50000 z_k11_n05_068 a_k11_n05_068 = some 3441704627129928221001239395956000000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_068 : Chopped (scaleRows 50000 z_k11_n05_068) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 50000 (z_k11_n05_068 i))) ((3441704627129928221001239395956000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k11_n05_068]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_068

theorem price_k11_n05_068 (hdet : (fullMatrix (scaleRows 50000 z_k11_n05_068)).det = (5202609200000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k11_n05_068) * (normVol 4 * ((3441704627129928221001239395956000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (24671854:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_068 hdet (by decide +kernel)

theorem sheet_k11_n05_068 (hf : FiniteKK 11 4) {D_k11_n05_068 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_068)
    (hasc : D_k11_n05_068 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_068, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k11_n05_068)).det = (5202609200000:ℤ) / (50000^5:ℤ)) :
    sheet 11 (shell (scaleRows 50000 z_k11_n05_068) ∩ D_k11_n05_068) ≤ (24671854:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_068 50000 z_k11_n05_068 (fun i => ExtD.bitHeight 11 18290559 5 5 50000 (z_k11_n05_068 i)) = some 3441704627129928221001239395956000000000000000000000000000 := by
    rw [←height_k11_n05_068]
    exact evaluate_k11_n05_068
  have htracks : tracks 11 D_k11_n05_068 (scaleRows 50000 z_k11_n05_068) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 50000 (z_k11_n05_068 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k11_n05_068) (D := D_k11_n05_068)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_068 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 3441704627129928221001239395956000000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 5 5 50000 (z_k11_n05_068 i)) (Z := z_k11_n05_068) (D := D_k11_n05_068) (t := plan_k11_n05_068)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_068 htracks
  exact hp.trans (price_k11_n05_068 hdet)

#print axioms rows_k11_n05_068

#print axioms normalized_k11_n05_068

#print axioms height_k11_n05_068

#print axioms evaluate_k11_n05_068

#print axioms chopped_k11_n05_068

#print axioms price_k11_n05_068

#print axioms sheet_k11_n05_068

def z_k11_n05_069 : intRows 5 := ![![9331,9331,10446,10446,10446],![8400,10400,10400,10400,10400],![8308,10400,10400,10446,10446],![8354,10400,10400,10400,10446],![9377,9377,10400,10400,10446]]

def a_k11_n05_069 : digs 5 := ![-2542500000000000,-2542500000000000,-2542500000000000,-2542500000000000,-2542500000000000]

def plan_k11_n05_069 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k11_n05_069 : ∀ i, ∑ j, z_k11_n05_069 i j = 50000 := by
  decide +kernel

theorem normalized_k11_n05_069 : normalized (scaleRows 50000 z_k11_n05_069) :=
  normalized_of_rows (by decide) rows_k11_n05_069

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_069 : a_k11_n05_069 = fun i => ExtD.bitHeight 11 18290559 5 5 50000 (z_k11_n05_069 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_069 : wideNumer (10^18) plan_k11_n05_069 50000 z_k11_n05_069 a_k11_n05_069 = some 3415281502628538429095834464492800000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_069 : Chopped (scaleRows 50000 z_k11_n05_069) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 50000 (z_k11_n05_069 i))) ((3415281502628538429095834464492800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k11_n05_069]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_069

theorem price_k11_n05_069 (hdet : (fullMatrix (scaleRows 50000 z_k11_n05_069)).det = (-4978736400000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k11_n05_069) * (normVol 4 * ((3415281502628538429095834464492800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (23428939:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_069 hdet (by decide +kernel)

theorem sheet_k11_n05_069 (hf : FiniteKK 11 4) {D_k11_n05_069 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_069)
    (hasc : D_k11_n05_069 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_069, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k11_n05_069)).det = (-4978736400000:ℤ) / (50000^5:ℤ)) :
    sheet 11 (shell (scaleRows 50000 z_k11_n05_069) ∩ D_k11_n05_069) ≤ (23428939:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_069 50000 z_k11_n05_069 (fun i => ExtD.bitHeight 11 18290559 5 5 50000 (z_k11_n05_069 i)) = some 3415281502628538429095834464492800000000000000000000000000 := by
    rw [←height_k11_n05_069]
    exact evaluate_k11_n05_069
  have htracks : tracks 11 D_k11_n05_069 (scaleRows 50000 z_k11_n05_069) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 50000 (z_k11_n05_069 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k11_n05_069) (D := D_k11_n05_069)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_069 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 3415281502628538429095834464492800000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 5 5 50000 (z_k11_n05_069 i)) (Z := z_k11_n05_069) (D := D_k11_n05_069) (t := plan_k11_n05_069)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_069 htracks
  exact hp.trans (price_k11_n05_069 hdet)

#print axioms rows_k11_n05_069

#print axioms normalized_k11_n05_069

#print axioms height_k11_n05_069

#print axioms evaluate_k11_n05_069

#print axioms chopped_k11_n05_069

#print axioms price_k11_n05_069

#print axioms sheet_k11_n05_069

def z_k11_n05_070 : intRows 5 := ![![9331,9331,10446,10446,10446],![8400,10400,10400,10400,10400],![8308,10400,10400,10446,10446],![9354,9354,10400,10446,10446],![9377,9377,10400,10400,10446]]

def a_k11_n05_070 : digs 5 := ![-2542500000000000,-2542500000000000,-2542500000000000,-2542500000000000,-2542500000000000]

def plan_k11_n05_070 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 3 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 2 4 .leaf .leaf)))

theorem rows_k11_n05_070 : ∀ i, ∑ j, z_k11_n05_070 i j = 50000 := by
  decide +kernel

theorem normalized_k11_n05_070 : normalized (scaleRows 50000 z_k11_n05_070) :=
  normalized_of_rows (by decide) rows_k11_n05_070

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_070 : a_k11_n05_070 = fun i => ExtD.bitHeight 11 18290559 5 5 50000 (z_k11_n05_070 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_070 : wideNumer (10^18) plan_k11_n05_070 50000 z_k11_n05_070 a_k11_n05_070 = some 3414961710014265803622972090988800000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_070 : Chopped (scaleRows 50000 z_k11_n05_070) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 50000 (z_k11_n05_070 i))) ((3414961710014265803622972090988800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k11_n05_070]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_070

theorem price_k11_n05_070 (hdet : (fullMatrix (scaleRows 50000 z_k11_n05_070)).det = (5090672800000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k11_n05_070) * (normVol 4 * ((3414961710014265803622972090988800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (23953446:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_070 hdet (by decide +kernel)

theorem sheet_k11_n05_070 (hf : FiniteKK 11 4) {D_k11_n05_070 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_070)
    (hasc : D_k11_n05_070 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_070, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k11_n05_070)).det = (5090672800000:ℤ) / (50000^5:ℤ)) :
    sheet 11 (shell (scaleRows 50000 z_k11_n05_070) ∩ D_k11_n05_070) ≤ (23953446:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_070 50000 z_k11_n05_070 (fun i => ExtD.bitHeight 11 18290559 5 5 50000 (z_k11_n05_070 i)) = some 3414961710014265803622972090988800000000000000000000000000 := by
    rw [←height_k11_n05_070]
    exact evaluate_k11_n05_070
  have htracks : tracks 11 D_k11_n05_070 (scaleRows 50000 z_k11_n05_070) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 50000 (z_k11_n05_070 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k11_n05_070) (D := D_k11_n05_070)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_070 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 3414961710014265803622972090988800000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 5 5 50000 (z_k11_n05_070 i)) (Z := z_k11_n05_070) (D := D_k11_n05_070) (t := plan_k11_n05_070)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_070 htracks
  exact hp.trans (price_k11_n05_070 hdet)

#print axioms rows_k11_n05_070

#print axioms normalized_k11_n05_070

#print axioms height_k11_n05_070

#print axioms evaluate_k11_n05_070

#print axioms chopped_k11_n05_070

#print axioms price_k11_n05_070

#print axioms sheet_k11_n05_070

def z_k11_n05_071 : intRows 5 := ![![9331,9331,10446,10446,10446],![8400,10400,10400,10400,10400],![9400,9400,10400,10400,10400],![9354,9354,10400,10446,10446],![9377,9377,10400,10400,10446]]

def a_k11_n05_071 : digs 5 := ![-2542500000000000,-2542500000000000,-2542500000000000,-2542500000000000,-2542500000000000]

def plan_k11_n05_071 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 0 2 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 1 2 .leaf .leaf)))

theorem rows_k11_n05_071 : ∀ i, ∑ j, z_k11_n05_071 i j = 50000 := by
  decide +kernel

theorem normalized_k11_n05_071 : normalized (scaleRows 50000 z_k11_n05_071) :=
  normalized_of_rows (by decide) rows_k11_n05_071

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_071 : a_k11_n05_071 = fun i => ExtD.bitHeight 11 18290559 5 5 50000 (z_k11_n05_071 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_071 : wideNumer (10^18) plan_k11_n05_071 50000 z_k11_n05_071 a_k11_n05_071 = some 3392739140387749534865602151676000000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_071 : Chopped (scaleRows 50000 z_k11_n05_071) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 50000 (z_k11_n05_071 i))) ((3392739140387749534865602151676000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000) := by
  rw [←height_k11_n05_071]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_071

theorem price_k11_n05_071 (hdet : (fullMatrix (scaleRows 50000 z_k11_n05_071)).det = (-4866800000000:ℤ) / (50000^5:ℤ)) :
    jac (scaleRows 50000 z_k11_n05_071) * (normVol 4 * ((3392739140387749534865602151676000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000)) ≤
      (22751024:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_071 hdet (by decide +kernel)

theorem sheet_k11_n05_071 (hf : FiniteKK 11 4) {D_k11_n05_071 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_071)
    (hasc : D_k11_n05_071 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_071, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 50000 z_k11_n05_071)).det = (-4866800000000:ℤ) / (50000^5:ℤ)) :
    sheet 11 (shell (scaleRows 50000 z_k11_n05_071) ∩ D_k11_n05_071) ≤ (22751024:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_071 50000 z_k11_n05_071 (fun i => ExtD.bitHeight 11 18290559 5 5 50000 (z_k11_n05_071 i)) = some 3392739140387749534865602151676000000000000000000000000000 := by
    rw [←height_k11_n05_071]
    exact evaluate_k11_n05_071
  have htracks : tracks 11 D_k11_n05_071 (scaleRows 50000 z_k11_n05_071) (scaleVec 300000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 50000 (z_k11_n05_071 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 50000) (Z := z_k11_n05_071) (D := D_k11_n05_071)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_071 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 50000) (e := 300000000000000)
    (c := 3392739140387749534865602151676000000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 5 5 50000 (z_k11_n05_071 i)) (Z := z_k11_n05_071) (D := D_k11_n05_071) (t := plan_k11_n05_071)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_071 htracks
  exact hp.trans (price_k11_n05_071 hdet)

#print axioms rows_k11_n05_071

#print axioms normalized_k11_n05_071

#print axioms height_k11_n05_071

#print axioms evaluate_k11_n05_071

#print axioms chopped_k11_n05_071

#print axioms price_k11_n05_071

#print axioms sheet_k11_n05_071

def z_k11_n05_072 : intRows 5 := ![![29108,29108,29108,31338,31338],![25200,31200,31200,31200,31200],![24924,31200,31200,31338,31338],![25062,31200,31200,31200,31338],![28131,28131,31200,31200,31338]]

def a_k11_n05_072 : digs 5 := ![-7627500000000000,-7627500000000000,-7627500000000000,-7627500000000000,-7627500000000000]

def plan_k11_n05_072 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k11_n05_072 : ∀ i, ∑ j, z_k11_n05_072 i j = 150000 := by
  decide +kernel

theorem normalized_k11_n05_072 : normalized (scaleRows 150000 z_k11_n05_072) :=
  normalized_of_rows (by decide) rows_k11_n05_072

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_072 : a_k11_n05_072 = fun i => ExtD.bitHeight 11 18290559 5 5 150000 (z_k11_n05_072 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_072 : wideNumer (10^18) plan_k11_n05_072 150000 z_k11_n05_072 a_k11_n05_072 = some 30631632414285018076681747911796800000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_072 : Chopped (scaleRows 150000 z_k11_n05_072) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 150000 (z_k11_n05_072 i))) ((30631632414285018076681747911796800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k11_n05_072]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_072

theorem price_k11_n05_072 (hdet : (fullMatrix (scaleRows 150000 z_k11_n05_072)).det = (18340366096800000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k11_n05_072) * (normVol 4 * ((30631632414285018076681747911796800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (353945448:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_072 hdet (by decide +kernel)

theorem sheet_k11_n05_072 (hf : FiniteKK 11 4) {D_k11_n05_072 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_072)
    (hasc : D_k11_n05_072 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_072, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 150000 z_k11_n05_072)).det = (18340366096800000:ℤ) / (150000^5:ℤ)) :
    sheet 11 (shell (scaleRows 150000 z_k11_n05_072) ∩ D_k11_n05_072) ≤ (353945448:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_072 150000 z_k11_n05_072 (fun i => ExtD.bitHeight 11 18290559 5 5 150000 (z_k11_n05_072 i)) = some 30631632414285018076681747911796800000000000000000000000000 := by
    rw [←height_k11_n05_072]
    exact evaluate_k11_n05_072
  have htracks : tracks 11 D_k11_n05_072 (scaleRows 150000 z_k11_n05_072) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 150000 (z_k11_n05_072 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 150000) (Z := z_k11_n05_072) (D := D_k11_n05_072)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_072 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 30631632414285018076681747911796800000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 5 5 150000 (z_k11_n05_072 i)) (Z := z_k11_n05_072) (D := D_k11_n05_072) (t := plan_k11_n05_072)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_072 htracks
  exact hp.trans (price_k11_n05_072 hdet)

#print axioms rows_k11_n05_072

#print axioms normalized_k11_n05_072

#print axioms height_k11_n05_072

#print axioms evaluate_k11_n05_072

#print axioms chopped_k11_n05_072

#print axioms price_k11_n05_072

#print axioms sheet_k11_n05_072

def z_k11_n05_073 : intRows 5 := ![![29108,29108,29108,31338,31338],![25200,31200,31200,31200,31200],![24924,31200,31200,31338,31338],![28062,28062,31200,31338,31338],![28131,28131,31200,31200,31338]]

def a_k11_n05_073 : digs 5 := ![-7627500000000000,-7627500000000000,-7627500000000000,-7627500000000000,-7627500000000000]

def plan_k11_n05_073 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 3 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k11_n05_073 : ∀ i, ∑ j, z_k11_n05_073 i j = 150000 := by
  decide +kernel

theorem normalized_k11_n05_073 : normalized (scaleRows 150000 z_k11_n05_073) :=
  normalized_of_rows (by decide) rows_k11_n05_073

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_073 : a_k11_n05_073 = fun i => ExtD.bitHeight 11 18290559 5 5 150000 (z_k11_n05_073 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_073 : wideNumer (10^18) plan_k11_n05_073 150000 z_k11_n05_073 a_k11_n05_073 = some 30630651032410113080382572869567200000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_073 : Chopped (scaleRows 150000 z_k11_n05_073) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 150000 (z_k11_n05_073 i))) ((30630651032410113080382572869567200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k11_n05_073]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_073

theorem price_k11_n05_073 (hdet : (fullMatrix (scaleRows 150000 z_k11_n05_073)).det = (-18752710593600000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k11_n05_073) * (normVol 4 * ((30630651032410113080382572869567200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (361891571:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_073 hdet (by decide +kernel)

theorem sheet_k11_n05_073 (hf : FiniteKK 11 4) {D_k11_n05_073 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_073)
    (hasc : D_k11_n05_073 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_073, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 150000 z_k11_n05_073)).det = (-18752710593600000:ℤ) / (150000^5:ℤ)) :
    sheet 11 (shell (scaleRows 150000 z_k11_n05_073) ∩ D_k11_n05_073) ≤ (361891571:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_073 150000 z_k11_n05_073 (fun i => ExtD.bitHeight 11 18290559 5 5 150000 (z_k11_n05_073 i)) = some 30630651032410113080382572869567200000000000000000000000000 := by
    rw [←height_k11_n05_073]
    exact evaluate_k11_n05_073
  have htracks : tracks 11 D_k11_n05_073 (scaleRows 150000 z_k11_n05_073) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 150000 (z_k11_n05_073 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 150000) (Z := z_k11_n05_073) (D := D_k11_n05_073)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_073 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 30630651032410113080382572869567200000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 5 5 150000 (z_k11_n05_073 i)) (Z := z_k11_n05_073) (D := D_k11_n05_073) (t := plan_k11_n05_073)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_073 htracks
  exact hp.trans (price_k11_n05_073 hdet)

#print axioms rows_k11_n05_073

#print axioms normalized_k11_n05_073

#print axioms height_k11_n05_073

#print axioms evaluate_k11_n05_073

#print axioms chopped_k11_n05_073

#print axioms price_k11_n05_073

#print axioms sheet_k11_n05_073

def z_k11_n05_074 : intRows 5 := ![![29108,29108,29108,31338,31338],![25200,31200,31200,31200,31200],![28200,28200,31200,31200,31200],![28062,28062,31200,31338,31338],![28131,28131,31200,31200,31338]]

def a_k11_n05_074 : digs 5 := ![-7627500000000000,-7627500000000000,-7627500000000000,-7627500000000000,-7627500000000000]

def plan_k11_n05_074 : MidPlan 5 3 := (.node 0 1 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 4 .leaf .leaf)))

theorem rows_k11_n05_074 : ∀ i, ∑ j, z_k11_n05_074 i j = 150000 := by
  decide +kernel

theorem normalized_k11_n05_074 : normalized (scaleRows 150000 z_k11_n05_074) :=
  normalized_of_rows (by decide) rows_k11_n05_074

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_074 : a_k11_n05_074 = fun i => ExtD.bitHeight 11 18290559 5 5 150000 (z_k11_n05_074 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_074 : wideNumer (10^18) plan_k11_n05_074 150000 z_k11_n05_074 a_k11_n05_074 = some 30432898129993834371229005191316000000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_074 : Chopped (scaleRows 150000 z_k11_n05_074) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 150000 (z_k11_n05_074 i))) ((30432898129993834371229005191316000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k11_n05_074]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_074

theorem price_k11_n05_074 (hdet : (fullMatrix (scaleRows 150000 z_k11_n05_074)).det = (17928021600000000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k11_n05_074) * (normVol 4 * ((30432898129993834371229005191316000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (343743004:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_074 hdet (by decide +kernel)

theorem sheet_k11_n05_074 (hf : FiniteKK 11 4) {D_k11_n05_074 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_074)
    (hasc : D_k11_n05_074 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_074, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 150000 z_k11_n05_074)).det = (17928021600000000:ℤ) / (150000^5:ℤ)) :
    sheet 11 (shell (scaleRows 150000 z_k11_n05_074) ∩ D_k11_n05_074) ≤ (343743004:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_074 150000 z_k11_n05_074 (fun i => ExtD.bitHeight 11 18290559 5 5 150000 (z_k11_n05_074 i)) = some 30432898129993834371229005191316000000000000000000000000000 := by
    rw [←height_k11_n05_074]
    exact evaluate_k11_n05_074
  have htracks : tracks 11 D_k11_n05_074 (scaleRows 150000 z_k11_n05_074) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 150000 (z_k11_n05_074 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 150000) (Z := z_k11_n05_074) (D := D_k11_n05_074)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_074 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 30432898129993834371229005191316000000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 5 5 150000 (z_k11_n05_074 i)) (Z := z_k11_n05_074) (D := D_k11_n05_074) (t := plan_k11_n05_074)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_074 htracks
  exact hp.trans (price_k11_n05_074 hdet)

#print axioms rows_k11_n05_074

#print axioms normalized_k11_n05_074

#print axioms height_k11_n05_074

#print axioms evaluate_k11_n05_074

#print axioms chopped_k11_n05_074

#print axioms price_k11_n05_074

#print axioms sheet_k11_n05_074

def z_k11_n05_075 : intRows 5 := ![![29108,29108,29108,31338,31338],![25200,31200,31200,31200,31200],![25062,31200,31200,31200,31338],![28131,28131,31200,31200,31338],![29154,29154,29154,31200,31338]]

def a_k11_n05_075 : digs 5 := ![-7627500000000000,-7627500000000000,-7627500000000000,-7627500000000000,-7627500000000000]

def plan_k11_n05_075 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k11_n05_075 : ∀ i, ∑ j, z_k11_n05_075 i j = 150000 := by
  decide +kernel

theorem normalized_k11_n05_075 : normalized (scaleRows 150000 z_k11_n05_075) :=
  normalized_of_rows (by decide) rows_k11_n05_075

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_075 : a_k11_n05_075 = fun i => ExtD.bitHeight 11 18290559 5 5 150000 (z_k11_n05_075 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_075 : wideNumer (10^18) plan_k11_n05_075 150000 z_k11_n05_075 a_k11_n05_075 = some 30460625437942223462005778349273600000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_075 : Chopped (scaleRows 150000 z_k11_n05_075) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 150000 (z_k11_n05_075 i))) ((30460625437942223462005778349273600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k11_n05_075]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_075

theorem price_k11_n05_075 (hdet : (fullMatrix (scaleRows 150000 z_k11_n05_075)).det = (-17937088448400000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k11_n05_075) * (normVol 4 * ((30460625437942223462005778349273600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (344230189:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_075 hdet (by decide +kernel)

theorem sheet_k11_n05_075 (hf : FiniteKK 11 4) {D_k11_n05_075 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_075)
    (hasc : D_k11_n05_075 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_075, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 150000 z_k11_n05_075)).det = (-17937088448400000:ℤ) / (150000^5:ℤ)) :
    sheet 11 (shell (scaleRows 150000 z_k11_n05_075) ∩ D_k11_n05_075) ≤ (344230189:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_075 150000 z_k11_n05_075 (fun i => ExtD.bitHeight 11 18290559 5 5 150000 (z_k11_n05_075 i)) = some 30460625437942223462005778349273600000000000000000000000000 := by
    rw [←height_k11_n05_075]
    exact evaluate_k11_n05_075
  have htracks : tracks 11 D_k11_n05_075 (scaleRows 150000 z_k11_n05_075) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 150000 (z_k11_n05_075 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 150000) (Z := z_k11_n05_075) (D := D_k11_n05_075)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_075 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 30460625437942223462005778349273600000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 5 5 150000 (z_k11_n05_075 i)) (Z := z_k11_n05_075) (D := D_k11_n05_075) (t := plan_k11_n05_075)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_075 htracks
  exact hp.trans (price_k11_n05_075 hdet)

#print axioms rows_k11_n05_075

#print axioms normalized_k11_n05_075

#print axioms height_k11_n05_075

#print axioms evaluate_k11_n05_075

#print axioms chopped_k11_n05_075

#print axioms price_k11_n05_075

#print axioms sheet_k11_n05_075

def z_k11_n05_076 : intRows 5 := ![![29108,29108,29108,31338,31338],![25200,31200,31200,31200,31200],![28200,28200,31200,31200,31200],![28131,28131,31200,31200,31338],![29154,29154,29154,31200,31338]]

def a_k11_n05_076 : digs 5 := ![-7627500000000000,-7627500000000000,-7627500000000000,-7627500000000000,-7627500000000000]

def plan_k11_n05_076 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 3 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k11_n05_076 : ∀ i, ∑ j, z_k11_n05_076 i j = 150000 := by
  decide +kernel

theorem normalized_k11_n05_076 : normalized (scaleRows 150000 z_k11_n05_076) :=
  normalized_of_rows (by decide) rows_k11_n05_076

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_076 : a_k11_n05_076 = fun i => ExtD.bitHeight 11 18290559 5 5 150000 (z_k11_n05_076 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_076 : wideNumer (10^18) plan_k11_n05_076 150000 z_k11_n05_076 a_k11_n05_076 = some 30338291722231924623291908679746400000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_076 : Chopped (scaleRows 150000 z_k11_n05_076) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 150000 (z_k11_n05_076 i))) ((30338291722231924623291908679746400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000) := by
  rw [←height_k11_n05_076]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_076

theorem price_k11_n05_076 (hdet : (fullMatrix (scaleRows 150000 z_k11_n05_076)).det = (17533810800000000:ℤ) / (150000^5:ℤ)) :
    jac (scaleRows 150000 z_k11_n05_076) * (normVol 4 * ((30338291722231924623291908679746400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000)) ≤
      (335139508:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_076 hdet (by decide +kernel)

theorem sheet_k11_n05_076 (hf : FiniteKK 11 4) {D_k11_n05_076 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_076)
    (hasc : D_k11_n05_076 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_076, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 150000 z_k11_n05_076)).det = (17533810800000000:ℤ) / (150000^5:ℤ)) :
    sheet 11 (shell (scaleRows 150000 z_k11_n05_076) ∩ D_k11_n05_076) ≤ (335139508:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_076 150000 z_k11_n05_076 (fun i => ExtD.bitHeight 11 18290559 5 5 150000 (z_k11_n05_076 i)) = some 30338291722231924623291908679746400000000000000000000000000 := by
    rw [←height_k11_n05_076]
    exact evaluate_k11_n05_076
  have htracks : tracks 11 D_k11_n05_076 (scaleRows 150000 z_k11_n05_076) (scaleVec 900000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 150000 (z_k11_n05_076 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 150000) (Z := z_k11_n05_076) (D := D_k11_n05_076)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_076 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 150000) (e := 900000000000000)
    (c := 30338291722231924623291908679746400000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 5 5 150000 (z_k11_n05_076 i)) (Z := z_k11_n05_076) (D := D_k11_n05_076) (t := plan_k11_n05_076)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_076 htracks
  exact hp.trans (price_k11_n05_076 hdet)

#print axioms rows_k11_n05_076

#print axioms normalized_k11_n05_076

#print axioms height_k11_n05_076

#print axioms evaluate_k11_n05_076

#print axioms chopped_k11_n05_076

#print axioms price_k11_n05_076

#print axioms sheet_k11_n05_076

def z_k11_n05_077 : intRows 5 := ![![14554,14554,14554,15669,15669],![12600,15600,15600,15600,15600],![14100,14100,15600,15600,15600],![14600,14600,14600,15600,15600],![14577,14577,14577,15600,15669]]

def a_k11_n05_077 : digs 5 := ![-3813750000000000,-3813750000000000,-3813750000000000,-3813750000000000,-3813750000000000]

def plan_k11_n05_077 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k11_n05_077 : ∀ i, ∑ j, z_k11_n05_077 i j = 75000 := by
  decide +kernel

theorem normalized_k11_n05_077 : normalized (scaleRows 75000 z_k11_n05_077) :=
  normalized_of_rows (by decide) rows_k11_n05_077

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_077 : a_k11_n05_077 = fun i => ExtD.bitHeight 11 18290559 5 5 75000 (z_k11_n05_077 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_077 : wideNumer (10^18) plan_k11_n05_077 75000 z_k11_n05_077 a_k11_n05_077 = some 7561804901250316372965060013848600000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_077 : Chopped (scaleRows 75000 z_k11_n05_077) (scaleVec 450000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 75000 (z_k11_n05_077 i))) ((7561804901250316372965060013848600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 450000000000000) := by
  rw [←height_k11_n05_077]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_077

theorem price_k11_n05_077 (hdet : (fullMatrix (scaleRows 75000 z_k11_n05_077)).det = (-535612500000000:ℤ) / (75000^5:ℤ)) :
    jac (scaleRows 75000 z_k11_n05_077) * (normVol 4 * ((7561804901250316372965060013848600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 450000000000000)) ≤
      (326621170:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_077 hdet (by decide +kernel)

theorem sheet_k11_n05_077 (hf : FiniteKK 11 4) {D_k11_n05_077 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_077)
    (hasc : D_k11_n05_077 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_077, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 75000 z_k11_n05_077)).det = (-535612500000000:ℤ) / (75000^5:ℤ)) :
    sheet 11 (shell (scaleRows 75000 z_k11_n05_077) ∩ D_k11_n05_077) ≤ (326621170:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_077 75000 z_k11_n05_077 (fun i => ExtD.bitHeight 11 18290559 5 5 75000 (z_k11_n05_077 i)) = some 7561804901250316372965060013848600000000000000000000000000 := by
    rw [←height_k11_n05_077]
    exact evaluate_k11_n05_077
  have htracks : tracks 11 D_k11_n05_077 (scaleRows 75000 z_k11_n05_077) (scaleVec 450000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 75000 (z_k11_n05_077 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 75000) (Z := z_k11_n05_077) (D := D_k11_n05_077)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_077 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 75000) (e := 450000000000000)
    (c := 7561804901250316372965060013848600000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 5 5 75000 (z_k11_n05_077 i)) (Z := z_k11_n05_077) (D := D_k11_n05_077) (t := plan_k11_n05_077)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_077 htracks
  exact hp.trans (price_k11_n05_077 hdet)

#print axioms rows_k11_n05_077

#print axioms normalized_k11_n05_077

#print axioms height_k11_n05_077

#print axioms evaluate_k11_n05_077

#print axioms chopped_k11_n05_077

#print axioms price_k11_n05_077

#print axioms sheet_k11_n05_077

def z_k11_n05_078 : intRows 5 := ![![19777,19777,19777,19777,20892],![16800,20800,20800,20800,20800],![16708,20800,20800,20800,20892],![18754,18754,20800,20800,20892],![19436,19436,19436,20800,20892]]

def a_k11_n05_078 : digs 5 := ![-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000]

def plan_k11_n05_078 : MidPlan 5 3 := (.node 0 2 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))

theorem rows_k11_n05_078 : ∀ i, ∑ j, z_k11_n05_078 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_078 : normalized (scaleRows 100000 z_k11_n05_078) :=
  normalized_of_rows (by decide) rows_k11_n05_078

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_078 : a_k11_n05_078 = fun i => ExtD.bitHeight 11 18290559 5 5 100000 (z_k11_n05_078 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_078 : wideNumer (10^18) plan_k11_n05_078 100000 z_k11_n05_078 a_k11_n05_078 = some 13500523017960952307801253908889600000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_078 : Chopped (scaleRows 100000 z_k11_n05_078) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 100000 (z_k11_n05_078 i))) ((13500523017960952307801253908889600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_078]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_078

theorem price_k11_n05_078 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_078)).det = (26265366230400000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_078) * (normVol 4 * ((13500523017960952307801253908889600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (3817078190:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_078 hdet (by decide +kernel)

theorem sheet_k11_n05_078 (hf : FiniteKK 11 4) {D_k11_n05_078 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_078)
    (hasc : D_k11_n05_078 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_078, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_078)).det = (26265366230400000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_078) ∩ D_k11_n05_078) ≤ (3817078190:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_078 100000 z_k11_n05_078 (fun i => ExtD.bitHeight 11 18290559 5 5 100000 (z_k11_n05_078 i)) = some 13500523017960952307801253908889600000000000000000000000000 := by
    rw [←height_k11_n05_078]
    exact evaluate_k11_n05_078
  have htracks : tracks 11 D_k11_n05_078 (scaleRows 100000 z_k11_n05_078) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 100000 (z_k11_n05_078 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_078) (D := D_k11_n05_078)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_078 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 13500523017960952307801253908889600000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 5 5 100000 (z_k11_n05_078 i)) (Z := z_k11_n05_078) (D := D_k11_n05_078) (t := plan_k11_n05_078)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_078 htracks
  exact hp.trans (price_k11_n05_078 hdet)

#print axioms rows_k11_n05_078

#print axioms normalized_k11_n05_078

#print axioms height_k11_n05_078

#print axioms evaluate_k11_n05_078

#print axioms chopped_k11_n05_078

#print axioms price_k11_n05_078

#print axioms sheet_k11_n05_078

def z_k11_n05_079 : intRows 5 := ![![19777,19777,19777,19777,20892],![16800,20800,20800,20800,20800],![18800,18800,20800,20800,20800],![18754,18754,20800,20800,20892],![19436,19436,19436,20800,20892]]

def a_k11_n05_079 : digs 5 := ![-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000,-5085000000000000]

def plan_k11_n05_079 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))

theorem rows_k11_n05_079 : ∀ i, ∑ j, z_k11_n05_079 i j = 100000 := by
  decide +kernel

theorem normalized_k11_n05_079 : normalized (scaleRows 100000 z_k11_n05_079) :=
  normalized_of_rows (by decide) rows_k11_n05_079

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_079 : a_k11_n05_079 = fun i => ExtD.bitHeight 11 18290559 5 5 100000 (z_k11_n05_079 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_079 : wideNumer (10^18) plan_k11_n05_079 100000 z_k11_n05_079 a_k11_n05_079 = some 13446257007786292393442532983952000000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_079 : Chopped (scaleRows 100000 z_k11_n05_079) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 100000 (z_k11_n05_079 i))) ((13446257007786292393442532983952000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000) := by
  rw [←height_k11_n05_079]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_079

theorem price_k11_n05_079 (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_079)).det = (-25674844800000000:ℤ) / (100000^5:ℤ)) :
    jac (scaleRows 100000 z_k11_n05_079) * (normVol 4 * ((13446257007786292393442532983952000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000)) ≤
      (3716261250:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_079 hdet (by decide +kernel)

theorem sheet_k11_n05_079 (hf : FiniteKK 11 4) {D_k11_n05_079 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_079)
    (hasc : D_k11_n05_079 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_079, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 100000 z_k11_n05_079)).det = (-25674844800000000:ℤ) / (100000^5:ℤ)) :
    sheet 11 (shell (scaleRows 100000 z_k11_n05_079) ∩ D_k11_n05_079) ≤ (3716261250:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_079 100000 z_k11_n05_079 (fun i => ExtD.bitHeight 11 18290559 5 5 100000 (z_k11_n05_079 i)) = some 13446257007786292393442532983952000000000000000000000000000 := by
    rw [←height_k11_n05_079]
    exact evaluate_k11_n05_079
  have htracks : tracks 11 D_k11_n05_079 (scaleRows 100000 z_k11_n05_079) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 100000 (z_k11_n05_079 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 100000) (Z := z_k11_n05_079) (D := D_k11_n05_079)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_079 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 13446257007786292393442532983952000000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 5 5 100000 (z_k11_n05_079 i)) (Z := z_k11_n05_079) (D := D_k11_n05_079) (t := plan_k11_n05_079)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_079 htracks
  exact hp.trans (price_k11_n05_079 hdet)

#print axioms rows_k11_n05_079

#print axioms normalized_k11_n05_079

#print axioms height_k11_n05_079

#print axioms evaluate_k11_n05_079

#print axioms chopped_k11_n05_079

#print axioms price_k11_n05_079

#print axioms sheet_k11_n05_079

def z_k11_n05_080 : intRows 5 := ![![59331,59331,59331,59331,62676],![50400,62400,62400,62400,62400],![56400,56400,62400,62400,62400],![58400,58400,58400,62400,62400],![58308,58308,58308,62400,62676]]

def a_k11_n05_080 : digs 5 := ![-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000]

def plan_k11_n05_080 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 1 4 .leaf .leaf) (.node 1 4 .leaf .leaf)))

theorem rows_k11_n05_080 : ∀ i, ∑ j, z_k11_n05_080 i j = 300000 := by
  decide +kernel

theorem normalized_k11_n05_080 : normalized (scaleRows 300000 z_k11_n05_080) :=
  normalized_of_rows (by decide) rows_k11_n05_080

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_080 : a_k11_n05_080 = fun i => ExtD.bitHeight 11 18290559 5 5 300000 (z_k11_n05_080 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_080 : wideNumer (10^18) plan_k11_n05_080 300000 z_k11_n05_080 a_k11_n05_080 = some 120654463696702166555846038779494400000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_080 : Chopped (scaleRows 300000 z_k11_n05_080) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 300000 (z_k11_n05_080 i))) ((120654463696702166555846038779494400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k11_n05_080]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_080

theorem price_k11_n05_080 (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_080)).det = (6098716800000000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k11_n05_080) * (normVol 4 * ((120654463696702166555846038779494400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (3621846826:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_080 hdet (by decide +kernel)

theorem sheet_k11_n05_080 (hf : FiniteKK 11 4) {D_k11_n05_080 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_080)
    (hasc : D_k11_n05_080 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_080, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_080)).det = (6098716800000000000:ℤ) / (300000^5:ℤ)) :
    sheet 11 (shell (scaleRows 300000 z_k11_n05_080) ∩ D_k11_n05_080) ≤ (3621846826:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_080 300000 z_k11_n05_080 (fun i => ExtD.bitHeight 11 18290559 5 5 300000 (z_k11_n05_080 i)) = some 120654463696702166555846038779494400000000000000000000000000 := by
    rw [←height_k11_n05_080]
    exact evaluate_k11_n05_080
  have htracks : tracks 11 D_k11_n05_080 (scaleRows 300000 z_k11_n05_080) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 300000 (z_k11_n05_080 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k11_n05_080) (D := D_k11_n05_080)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_080 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 120654463696702166555846038779494400000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 5 5 300000 (z_k11_n05_080 i)) (Z := z_k11_n05_080) (D := D_k11_n05_080) (t := plan_k11_n05_080)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_080 htracks
  exact hp.trans (price_k11_n05_080 hdet)

#print axioms rows_k11_n05_080

#print axioms normalized_k11_n05_080

#print axioms height_k11_n05_080

#print axioms evaluate_k11_n05_080

#print axioms chopped_k11_n05_080

#print axioms price_k11_n05_080

#print axioms sheet_k11_n05_080

def z_k11_n05_081 : intRows 5 := ![![59331,59331,59331,59331,62676],![50400,62400,62400,62400,62400],![56400,56400,62400,62400,62400],![58400,58400,58400,62400,62400],![59400,59400,59400,59400,62400]]

def a_k11_n05_081 : digs 5 := ![-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000,-15255000000000000]

def plan_k11_n05_081 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k11_n05_081 : ∀ i, ∑ j, z_k11_n05_081 i j = 300000 := by
  decide +kernel

theorem normalized_k11_n05_081 : normalized (scaleRows 300000 z_k11_n05_081) :=
  normalized_of_rows (by decide) rows_k11_n05_081

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_081 : a_k11_n05_081 = fun i => ExtD.bitHeight 11 18290559 5 5 300000 (z_k11_n05_081 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_081 : wideNumer (10^18) plan_k11_n05_081 300000 z_k11_n05_081 a_k11_n05_081 = some 120334719347216817547519668490272000000000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_081 : Chopped (scaleRows 300000 z_k11_n05_081) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 300000 (z_k11_n05_081 i))) ((120334719347216817547519668490272000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000) := by
  rw [←height_k11_n05_081]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_081

theorem price_k11_n05_081 (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_081)).det = (-5961600000000000000:ℤ) / (300000^5:ℤ)) :
    jac (scaleRows 300000 z_k11_n05_081) * (normVol 4 * ((120334719347216817547519668490272000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000)) ≤
      (3531034830:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_081 hdet (by decide +kernel)

theorem sheet_k11_n05_081 (hf : FiniteKK 11 4) {D_k11_n05_081 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_081)
    (hasc : D_k11_n05_081 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_081, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 300000 z_k11_n05_081)).det = (-5961600000000000000:ℤ) / (300000^5:ℤ)) :
    sheet 11 (shell (scaleRows 300000 z_k11_n05_081) ∩ D_k11_n05_081) ≤ (3531034830:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_081 300000 z_k11_n05_081 (fun i => ExtD.bitHeight 11 18290559 5 5 300000 (z_k11_n05_081 i)) = some 120334719347216817547519668490272000000000000000000000000000 := by
    rw [←height_k11_n05_081]
    exact evaluate_k11_n05_081
  have htracks : tracks 11 D_k11_n05_081 (scaleRows 300000 z_k11_n05_081) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 300000 (z_k11_n05_081 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 300000) (Z := z_k11_n05_081) (D := D_k11_n05_081)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_081 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 120334719347216817547519668490272000000000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 5 5 300000 (z_k11_n05_081 i)) (Z := z_k11_n05_081) (D := D_k11_n05_081) (t := plan_k11_n05_081)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_081 htracks
  exact hp.trans (price_k11_n05_081 hdet)

#print axioms rows_k11_n05_081

#print axioms normalized_k11_n05_081

#print axioms height_k11_n05_081

#print axioms evaluate_k11_n05_081

#print axioms chopped_k11_n05_081

#print axioms price_k11_n05_081

#print axioms sheet_k11_n05_081

def z_k11_n05_082 : intRows 5 := ![![300,300,300,300,300],![252,312,312,312,312],![282,282,312,312,312],![292,292,292,312,312],![297,297,297,297,312]]

def a_k11_n05_082 : digs 5 := ![-76275000000000,-76275000000000,-76275000000000,-76275000000000,-76275000000000]

def plan_k11_n05_082 : MidPlan 5 3 := (.node 0 1 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))

theorem rows_k11_n05_082 : ∀ i, ∑ j, z_k11_n05_082 i j = 1500 := by
  decide +kernel

theorem normalized_k11_n05_082 : normalized (scaleRows 1500 z_k11_n05_082) :=
  normalized_of_rows (by decide) rows_k11_n05_082

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k11_n05_082 : a_k11_n05_082 = fun i => ExtD.bitHeight 11 18290559 5 5 1500 (z_k11_n05_082 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k11_n05_082 : wideNumer (10^18) plan_k11_n05_082 1500 z_k11_n05_082 a_k11_n05_082 = some 3000818908958060051570970229600800000000000000000000000 := by
  decide +kernel

theorem chopped_k11_n05_082 : Chopped (scaleRows 1500 z_k11_n05_082) (scaleVec 9000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 1500 (z_k11_n05_082 i))) ((3000818908958060051570970229600800000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 9000000000000) := by
  rw [←height_k11_n05_082]
  exact run_wide (by decide) (by decide) evaluate_k11_n05_082

theorem price_k11_n05_082 (hdet : (fullMatrix (scaleRows 1500 z_k11_n05_082)).det = (162000000:ℤ) / (1500^5:ℤ)) :
    jac (scaleRows 1500 z_k11_n05_082) * (normVol 4 * ((3000818908958060051570970229600800000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 9000000000000)) ≤
      (30627601707:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k11_n05_082 hdet (by decide +kernel)

theorem sheet_k11_n05_082 (hf : FiniteKK 11 4) {D_k11_n05_082 : Set (cube 4)} (hmeas : MeasurableSet D_k11_n05_082)
    (hasc : D_k11_n05_082 ⊆ ascending 4) (hgeom : ∀ x ∈ D_k11_n05_082, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet : (fullMatrix (scaleRows 1500 z_k11_n05_082)).det = (162000000:ℤ) / (1500^5:ℤ)) :
    sheet 11 (shell (scaleRows 1500 z_k11_n05_082) ∩ D_k11_n05_082) ≤ (30627601707:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k11_n05_082 1500 z_k11_n05_082 (fun i => ExtD.bitHeight 11 18290559 5 5 1500 (z_k11_n05_082 i)) = some 3000818908958060051570970229600800000000000000000000000 := by
    rw [←height_k11_n05_082]
    exact evaluate_k11_n05_082
  have htracks : tracks 11 D_k11_n05_082 (scaleRows 1500 z_k11_n05_082) (scaleVec 9000000000000 (fun i => ExtD.bitHeight 11 18290559 5 5 1500 (z_k11_n05_082 i))) := by
    exact ExtD.family5_tracks (k := 11) (T := 18290559) (q := 5) (r := 5)
      (P := ExtD.parents5_3) (d := 1500) (Z := z_k11_n05_082) (D := D_k11_n05_082)
      (by decide) (by decide) (by decide) ExtD.parents5_3_link
      (by decide) normalized_k11_n05_082 hasc hgeom
  have hp := price_wide (k := 11) (P := (10^18 : ℤ)) (d := 1500) (e := 9000000000000)
    (c := 3000818908958060051570970229600800000000000000000000000) (A := fun i => ExtD.bitHeight 11 18290559 5 5 1500 (z_k11_n05_082 i)) (Z := z_k11_n05_082) (D := D_k11_n05_082) (t := plan_k11_n05_082)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k11_n05_082 htracks
  exact hp.trans (price_k11_n05_082 hdet)

#print axioms rows_k11_n05_082

#print axioms normalized_k11_n05_082

#print axioms height_k11_n05_082

#print axioms evaluate_k11_n05_082

#print axioms chopped_k11_n05_082

#print axioms price_k11_n05_082

#print axioms sheet_k11_n05_082

set_option maxRecDepth 16384 in
theorem units_k11_n05 : (109833+422255+814825260+197173993+196611986+199281217+189715775+5576669830+5598022880+4357986886+6320954203+84862252+84605379+84392405+81873750+81663823+79025130+1890005962+1885150629+1825056540+2427026966+2420879407+2417318474+2361717609+2363500380+2355303127+2299238129+1767981934+2284653494+44554395072+34538504182+26597625823+44954738494+34583195220+44672945364+14354869+13890004+13440390+14114069+320644825+310408220+326020620+411818752+402058055+400750482+391067392+300694302+309477701+316279462+388670385+408860843+5908179676+4542890208+4674994452+4778157824+5869877342+6176535647+7611667624+7586961522+7578112734+4544690286+6019620568+7978995442+131728814809+94085397344+124263063832+164501343098+1068373+24671854+23428939+23953446+22751024+353945448+361891571+343743004+344230189+335139508+326621170+3817078190+3716261250+3621846826+3531034830+30627601707) = rate 11 3 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k11_n05
    (hdet_k11_n05_000 : (fullMatrix (scaleRows 600000 z_k11_n05_000)).det = (159584428800000:ℤ) / (600000^5:ℤ))
    (hdet_k11_n05_001 : (fullMatrix (scaleRows 600000 z_k11_n05_001)).det = (-79792214400000:ℤ) / (600000^5:ℤ))
    (hdet_k11_n05_002 : (fullMatrix (scaleRows 100000 z_k11_n05_002)).det = (-17132433552200000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_003 : (fullMatrix (scaleRows 100000 z_k11_n05_003)).det = (2913463746400000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_004 : (fullMatrix (scaleRows 100000 z_k11_n05_004)).det = (-2913463746400000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_005 : (fullMatrix (scaleRows 100000 z_k11_n05_005)).det = (2913463746400000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_006 : (fullMatrix (scaleRows 100000 z_k11_n05_006)).det = (2913463746400000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_007 : (fullMatrix (scaleRows 200000 z_k11_n05_007)).det = (2714841522297600000:ℤ) / (200000^5:ℤ))
    (hdet_k11_n05_008 : (fullMatrix (scaleRows 200000 z_k11_n05_008)).det = (-2714841522297600000:ℤ) / (200000^5:ℤ))
    (hdet_k11_n05_009 : (fullMatrix (scaleRows 200000 z_k11_n05_009)).det = (2166603648627200000:ℤ) / (200000^5:ℤ))
    (hdet_k11_n05_010 : (fullMatrix (scaleRows 200000 z_k11_n05_010)).det = (-2988960459132800000:ℤ) / (200000^5:ℤ))
    (hdet_k11_n05_011 : (fullMatrix (scaleRows 100000 z_k11_n05_011)).det = (495450396800000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_012 : (fullMatrix (scaleRows 100000 z_k11_n05_012)).det = (-495450396800000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_013 : (fullMatrix (scaleRows 100000 z_k11_n05_013)).det = (-495450396800000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_014 : (fullMatrix (scaleRows 100000 z_k11_n05_014)).det = (-495450396800000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_015 : (fullMatrix (scaleRows 100000 z_k11_n05_015)).det = (-495450396800000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_016 : (fullMatrix (scaleRows 100000 z_k11_n05_016)).det = (495450396800000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_017 : (fullMatrix (scaleRows 100000 z_k11_n05_017)).det = (11513836395200000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_018 : (fullMatrix (scaleRows 100000 z_k11_n05_018)).det = (11513836395200000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_019 : (fullMatrix (scaleRows 100000 z_k11_n05_019)).det = (-11513836395200000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_020 : (fullMatrix (scaleRows 100000 z_k11_n05_020)).det = (14427300141600000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_021 : (fullMatrix (scaleRows 100000 z_k11_n05_021)).det = (14427300141600000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_022 : (fullMatrix (scaleRows 100000 z_k11_n05_022)).det = (-14427300141600000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_023 : (fullMatrix (scaleRows 100000 z_k11_n05_023)).det = (-14179574943200000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_024 : (fullMatrix (scaleRows 100000 z_k11_n05_024)).det = (14179574943200000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_025 : (fullMatrix (scaleRows 100000 z_k11_n05_025)).det = (-14179574943200000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_026 : (fullMatrix (scaleRows 100000 z_k11_n05_026)).det = (14179574943200000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_027 : (fullMatrix (scaleRows 100000 z_k11_n05_027)).det = (-11266111196800000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_028 : (fullMatrix (scaleRows 100000 z_k11_n05_028)).det = (14179574943200000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_029 : (fullMatrix (scaleRows 300000 z_k11_n05_029)).det = (-65741749714371600000:ℤ) / (300000^5:ℤ))
    (hdet_k11_n05_030 : (fullMatrix (scaleRows 300000 z_k11_n05_030)).det = (52233855071198400000:ℤ) / (300000^5:ℤ))
    (hdet_k11_n05_031 : (fullMatrix (scaleRows 300000 z_k11_n05_031)).det = (-41501414663481600000:ℤ) / (300000^5:ℤ))
    (hdet_k11_n05_032 : (fullMatrix (scaleRows 300000 z_k11_n05_032)).det = (-65741749714371600000:ℤ) / (300000^5:ℤ))
    (hdet_k11_n05_033 : (fullMatrix (scaleRows 300000 z_k11_n05_033)).det = (52233855071198400000:ℤ) / (300000^5:ℤ))
    (hdet_k11_n05_034 : (fullMatrix (scaleRows 300000 z_k11_n05_034)).det = (-65741749714371600000:ℤ) / (300000^5:ℤ))
    (hdet_k11_n05_035 : (fullMatrix (scaleRows 50000 z_k11_n05_035)).det = (2632938800000:ℤ) / (50000^5:ℤ))
    (hdet_k11_n05_036 : (fullMatrix (scaleRows 50000 z_k11_n05_036)).det = (2632938800000:ℤ) / (50000^5:ℤ))
    (hdet_k11_n05_037 : (fullMatrix (scaleRows 50000 z_k11_n05_037)).det = (-2632938800000:ℤ) / (50000^5:ℤ))
    (hdet_k11_n05_038 : (fullMatrix (scaleRows 50000 z_k11_n05_038)).det = (2856811600000:ℤ) / (50000^5:ℤ))
    (hdet_k11_n05_039 : (fullMatrix (scaleRows 50000 z_k11_n05_039)).det = (-61187208200000:ℤ) / (50000^5:ℤ))
    (hdet_k11_n05_040 : (fullMatrix (scaleRows 50000 z_k11_n05_040)).det = (61187208200000:ℤ) / (50000^5:ℤ))
    (hdet_k11_n05_041 : (fullMatrix (scaleRows 50000 z_k11_n05_041)).det = (-66389817400000:ℤ) / (50000^5:ℤ))
    (hdet_k11_n05_042 : (fullMatrix (scaleRows 100000 z_k11_n05_042)).det = (-2453441059200000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_043 : (fullMatrix (scaleRows 100000 z_k11_n05_043)).det = (-2411314038400000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_044 : (fullMatrix (scaleRows 100000 z_k11_n05_044)).det = (2411314038400000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_045 : (fullMatrix (scaleRows 100000 z_k11_n05_045)).det = (-2411314038400000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_046 : (fullMatrix (scaleRows 100000 z_k11_n05_046)).det = (1915863641600000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_047 : (fullMatrix (scaleRows 50000 z_k11_n05_047)).det = (63533005800000:ℤ) / (50000^5:ℤ))
    (hdet_k11_n05_048 : (fullMatrix (scaleRows 50000 z_k11_n05_048)).det = (-64961411600000:ℤ) / (50000^5:ℤ))
    (hdet_k11_n05_049 : (fullMatrix (scaleRows 100000 z_k11_n05_049)).det = (-2411314038400000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_050 : (fullMatrix (scaleRows 100000 z_k11_n05_050)).det = (2616342588800000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_051 : (fullMatrix (scaleRows 300000 z_k11_n05_051)).det = (8882651879020800000:ℤ) / (300000^5:ℤ))
    (hdet_k11_n05_052 : (fullMatrix (scaleRows 300000 z_k11_n05_052)).det = (-7057541865139200000:ℤ) / (300000^5:ℤ))
    (hdet_k11_n05_053 : (fullMatrix (scaleRows 150000 z_k11_n05_053)).det = (-234039019539600000:ℤ) / (150000^5:ℤ))
    (hdet_k11_n05_054 : (fullMatrix (scaleRows 150000 z_k11_n05_054)).det = (239300893879200000:ℤ) / (150000^5:ℤ))
    (hdet_k11_n05_055 : (fullMatrix (scaleRows 300000 z_k11_n05_055)).det = (8882651879020800000:ℤ) / (300000^5:ℤ))
    (hdet_k11_n05_056 : (fullMatrix (scaleRows 300000 z_k11_n05_056)).det = (-9637923572985600000:ℤ) / (300000^5:ℤ))
    (hdet_k11_n05_057 : (fullMatrix (scaleRows 300000 z_k11_n05_057)).det = (11179743019819200000:ℤ) / (300000^5:ℤ))
    (hdet_k11_n05_058 : (fullMatrix (scaleRows 300000 z_k11_n05_058)).det = (-11179743019819200000:ℤ) / (300000^5:ℤ))
    (hdet_k11_n05_059 : (fullMatrix (scaleRows 300000 z_k11_n05_059)).det = (11179743019819200000:ℤ) / (300000^5:ℤ))
    (hdet_k11_n05_060 : (fullMatrix (scaleRows 150000 z_k11_n05_060)).det = (228892846069800000:ℤ) / (150000^5:ℤ))
    (hdet_k11_n05_061 : (fullMatrix (scaleRows 300000 z_k11_n05_061)).det = (-9425999823292800000:ℤ) / (300000^5:ℤ))
    (hdet_k11_n05_062 : (fullMatrix (scaleRows 300000 z_k11_n05_062)).det = (12130331150894400000:ℤ) / (300000^5:ℤ))
    (hdet_k11_n05_063 : (fullMatrix (scaleRows 300000 z_k11_n05_063)).det = (203221990359273600000:ℤ) / (300000^5:ℤ))
    (hdet_k11_n05_064 : (fullMatrix (scaleRows 150000 z_k11_n05_064)).det = (-4367209157259300000:ℤ) / (150000^5:ℤ))
    (hdet_k11_n05_065 : (fullMatrix (scaleRows 300000 z_k11_n05_065)).det = (179845344454564800000:ℤ) / (300000^5:ℤ))
    (hdet_k11_n05_066 : (fullMatrix (scaleRows 300000 z_k11_n05_066)).det = (-231443202321050400000:ℤ) / (300000^5:ℤ))
    (hdet_k11_n05_067 : (fullMatrix (scaleRows 25000 z_k11_n05_067)).det = (-6996025000:ℤ) / (25000^5:ℤ))
    (hdet_k11_n05_068 : (fullMatrix (scaleRows 50000 z_k11_n05_068)).det = (5202609200000:ℤ) / (50000^5:ℤ))
    (hdet_k11_n05_069 : (fullMatrix (scaleRows 50000 z_k11_n05_069)).det = (-4978736400000:ℤ) / (50000^5:ℤ))
    (hdet_k11_n05_070 : (fullMatrix (scaleRows 50000 z_k11_n05_070)).det = (5090672800000:ℤ) / (50000^5:ℤ))
    (hdet_k11_n05_071 : (fullMatrix (scaleRows 50000 z_k11_n05_071)).det = (-4866800000000:ℤ) / (50000^5:ℤ))
    (hdet_k11_n05_072 : (fullMatrix (scaleRows 150000 z_k11_n05_072)).det = (18340366096800000:ℤ) / (150000^5:ℤ))
    (hdet_k11_n05_073 : (fullMatrix (scaleRows 150000 z_k11_n05_073)).det = (-18752710593600000:ℤ) / (150000^5:ℤ))
    (hdet_k11_n05_074 : (fullMatrix (scaleRows 150000 z_k11_n05_074)).det = (17928021600000000:ℤ) / (150000^5:ℤ))
    (hdet_k11_n05_075 : (fullMatrix (scaleRows 150000 z_k11_n05_075)).det = (-17937088448400000:ℤ) / (150000^5:ℤ))
    (hdet_k11_n05_076 : (fullMatrix (scaleRows 150000 z_k11_n05_076)).det = (17533810800000000:ℤ) / (150000^5:ℤ))
    (hdet_k11_n05_077 : (fullMatrix (scaleRows 75000 z_k11_n05_077)).det = (-535612500000000:ℤ) / (75000^5:ℤ))
    (hdet_k11_n05_078 : (fullMatrix (scaleRows 100000 z_k11_n05_078)).det = (26265366230400000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_079 : (fullMatrix (scaleRows 100000 z_k11_n05_079)).det = (-25674844800000000:ℤ) / (100000^5:ℤ))
    (hdet_k11_n05_080 : (fullMatrix (scaleRows 300000 z_k11_n05_080)).det = (6098716800000000000:ℤ) / (300000^5:ℤ))
    (hdet_k11_n05_081 : (fullMatrix (scaleRows 300000 z_k11_n05_081)).det = (-5961600000000000000:ℤ) / (300000^5:ℤ))
    (hdet_k11_n05_082 : (fullMatrix (scaleRows 1500 z_k11_n05_082)).det = (162000000:ℤ) / (1500^5:ℤ)) :
    (jac (scaleRows 600000 z_k11_n05_000) * (normVol 4 * ((17897825950277682730383503757559374262818105600000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 600000 z_k11_n05_001) * (normVol 4 * ((137618028919971455543662488939584870046969669120000000000000000:ℝ) / treeDenom 5 3 (10^18) 3600000000000000))+jac (scaleRows 100000 z_k11_n05_002) * (normVol 4 * ((4418231075060903960529292470353479680000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k11_n05_003) * (normVol 4 * ((6286993498964493373082867886262625280000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k11_n05_004) * (normVol 4 * ((6269073609142074569658646720529341440000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k11_n05_005) * (normVol 4 * ((6354183407293024059399659031443742720000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k11_n05_006) * (normVol 4 * ((6049184407032924605276035119304842240000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 200000 z_k11_n05_007) * (normVol 4 * ((24425497459491333114983507290223861760000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k11_n05_008) * (normVol 4 * ((24519022604572344530709502891004682240000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k11_n05_009) * (normVol 4 * ((23917700132471400859382958400205537280000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 200000 z_k11_n05_010) * (normVol 4 * ((25146378124623536773823033173987000320000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1200000000000000))+jac (scaleRows 100000 z_k11_n05_011) * (normVol 4 * ((15911728697104834986734698228118400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k11_n05_012) * (normVol 4 * ((15863564834834499349944314805907200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k11_n05_013) * (normVol 4 * ((15823632193605253851155497712880000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k11_n05_014) * (normVol 4 * ((15351382651768771751460529882185600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k11_n05_015) * (normVol 4 * ((15312021164283268046363466421065600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k11_n05_016) * (normVol 4 * ((14817264588154717799718118609526400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k11_n05_017) * (normVol 4 * ((15249166910816127515263685664374400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k11_n05_018) * (normVol 4 * ((15209992549045241177300482050374400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k11_n05_019) * (normVol 4 * ((14725134399417250786997357570400000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k11_n05_020) * (normVol 4 * ((15627608865814724192876159856009600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k11_n05_021) * (normVol 4 * ((15588024777206911737877369308998400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k11_n05_022) * (normVol 4 * ((15565095952761229069683708129772800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k11_n05_023) * (normVol 4 * ((15472758728381524488052685291865600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k11_n05_024) * (normVol 4 * ((15484438526126719401493844627203200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k11_n05_025) * (normVol 4 * ((15430734342679199204912603977699200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k11_n05_026) * (normVol 4 * ((15063425319459195702084949926998400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k11_n05_027) * (normVol 4 * ((14578296788374784696817485489116800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k11_n05_028) * (normVol 4 * ((14967874292508450393000257947881600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 300000 z_k11_n05_029) * (normVol 4 * ((137689579652301343918113590413929600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k11_n05_030) * (normVol 4 * ((134339344977270880598977342838764800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k11_n05_031) * (normVol 4 * ((130206226391171515841139390106454400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k11_n05_032) * (normVol 4 * ((138926789077147909361204673321504000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k11_n05_033) * (normVol 4 * ((134513173143357357918147857683977600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k11_n05_034) * (normVol 4 * ((138055943954248980693223912152480000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 50000 z_k11_n05_035) * (normVol 4 * ((3956867304066614042923743608911200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k11_n05_036) * (normVol 4 * ((3828728804350137421606125958202400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k11_n05_037) * (normVol 4 * ((3704794588178079961665155879124000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k11_n05_038) * (normVol 4 * ((3585615017884457927783394157027200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k11_n05_039) * (normVol 4 * ((3803265334575045190686371792320800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k11_n05_040) * (normVol 4 * ((3681845860769025947358089693832000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k11_n05_041) * (normVol 4 * ((3563991192675789691451991772653600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 100000 z_k11_n05_042) * (normVol 4 * ((15593136737406218913950388509097600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k11_n05_043) * (normVol 4 * ((15489521097970026830122078676323200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k11_n05_044) * (normVol 4 * ((15439146093166206118951784820182400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k11_n05_045) * (normVol 4 * ((15066099380569699974338376489676800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k11_n05_046) * (normVol 4 * ((14580203973708590134566399887875200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 50000 z_k11_n05_047) * (normVol 4 * ((3535273248577266283452155036131200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k11_n05_048) * (normVol 4 * ((3533528231430923880632390207097600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 100000 z_k11_n05_049) * (normVol 4 * ((14973753304849782424897693909152000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k11_n05_050) * (normVol 4 * ((14517234997272670341764825364844800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 300000 z_k11_n05_051) * (normVol 4 * ((135133440357610969625714275878739200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k11_n05_052) * (normVol 4 * ((130776755672994802829719131635452800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 150000 z_k11_n05_053) * (normVol 4 * ((31705502541309105443185219734124800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 150000 z_k11_n05_054) * (normVol 4 * ((31692608159809523350360039258075200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 300000 z_k11_n05_055) * (normVol 4 * ((134257379298154373117178480735561600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k11_n05_056) * (normVol 4 * ((130200680860940950405469486434137600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k11_n05_057) * (normVol 4 * ((138324712481840215387178144328297600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k11_n05_058) * (normVol 4 * ((137875735381503020211741737976969600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k11_n05_059) * (normVol 4 * ((137714928820508872519810470596592000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 150000 z_k11_n05_060) * (normVol 4 * ((31514751306472653350604894269772000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 300000 z_k11_n05_061) * (normVol 4 * ((129745848733679166782229934881667200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k11_n05_062) * (normVol 4 * ((133637191859610365012538686751888000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k11_n05_063) * (normVol 4 * ((131692749521179454853113912227228800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 150000 z_k11_n05_064) * (normVol 4 * ((34194798035966748096329730078484800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 300000 z_k11_n05_065) * (normVol 4 * ((140376573905461120085120548898169600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k11_n05_066) * (normVol 4 * ((144403194113128156296565156603622400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 25000 z_k11_n05_067) * (normVol 4 * ((865873248670862736256667072799000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 150000000000000))+jac (scaleRows 50000 z_k11_n05_068) * (normVol 4 * ((3441704627129928221001239395956000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k11_n05_069) * (normVol 4 * ((3415281502628538429095834464492800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k11_n05_070) * (normVol 4 * ((3414961710014265803622972090988800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 50000 z_k11_n05_071) * (normVol 4 * ((3392739140387749534865602151676000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 300000000000000))+jac (scaleRows 150000 z_k11_n05_072) * (normVol 4 * ((30631632414285018076681747911796800000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 150000 z_k11_n05_073) * (normVol 4 * ((30630651032410113080382572869567200000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 150000 z_k11_n05_074) * (normVol 4 * ((30432898129993834371229005191316000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 150000 z_k11_n05_075) * (normVol 4 * ((30460625437942223462005778349273600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 150000 z_k11_n05_076) * (normVol 4 * ((30338291722231924623291908679746400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 900000000000000))+jac (scaleRows 75000 z_k11_n05_077) * (normVol 4 * ((7561804901250316372965060013848600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 450000000000000))+jac (scaleRows 100000 z_k11_n05_078) * (normVol 4 * ((13500523017960952307801253908889600000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 100000 z_k11_n05_079) * (normVol 4 * ((13446257007786292393442532983952000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 600000000000000))+jac (scaleRows 300000 z_k11_n05_080) * (normVol 4 * ((120654463696702166555846038779494400000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k11_n05_081) * (normVol 4 * ((120334719347216817547519668490272000000000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 1800000000000000))+jac (scaleRows 1500 z_k11_n05_082) * (normVol 4 * ((3000818908958060051570970229600800000000000000000000000:ℝ) / treeDenom 5 3 (10^18) 9000000000000))) ≤ (rate 11 3:ℝ) / 10^14 := by
  calc
    _ ≤ ((109833:ℝ) / 10^14+(422255:ℝ) / 10^14+(814825260:ℝ) / 10^14+(197173993:ℝ) / 10^14+(196611986:ℝ) / 10^14+(199281217:ℝ) / 10^14+(189715775:ℝ) / 10^14+(5576669830:ℝ) / 10^14+(5598022880:ℝ) / 10^14+(4357986886:ℝ) / 10^14+(6320954203:ℝ) / 10^14+(84862252:ℝ) / 10^14+(84605379:ℝ) / 10^14+(84392405:ℝ) / 10^14+(81873750:ℝ) / 10^14+(81663823:ℝ) / 10^14+(79025130:ℝ) / 10^14+(1890005962:ℝ) / 10^14+(1885150629:ℝ) / 10^14+(1825056540:ℝ) / 10^14+(2427026966:ℝ) / 10^14+(2420879407:ℝ) / 10^14+(2417318474:ℝ) / 10^14+(2361717609:ℝ) / 10^14+(2363500380:ℝ) / 10^14+(2355303127:ℝ) / 10^14+(2299238129:ℝ) / 10^14+(1767981934:ℝ) / 10^14+(2284653494:ℝ) / 10^14+(44554395072:ℝ) / 10^14+(34538504182:ℝ) / 10^14+(26597625823:ℝ) / 10^14+(44954738494:ℝ) / 10^14+(34583195220:ℝ) / 10^14+(44672945364:ℝ) / 10^14+(14354869:ℝ) / 10^14+(13890004:ℝ) / 10^14+(13440390:ℝ) / 10^14+(14114069:ℝ) / 10^14+(320644825:ℝ) / 10^14+(310408220:ℝ) / 10^14+(326020620:ℝ) / 10^14+(411818752:ℝ) / 10^14+(402058055:ℝ) / 10^14+(400750482:ℝ) / 10^14+(391067392:ℝ) / 10^14+(300694302:ℝ) / 10^14+(309477701:ℝ) / 10^14+(316279462:ℝ) / 10^14+(388670385:ℝ) / 10^14+(408860843:ℝ) / 10^14+(5908179676:ℝ) / 10^14+(4542890208:ℝ) / 10^14+(4674994452:ℝ) / 10^14+(4778157824:ℝ) / 10^14+(5869877342:ℝ) / 10^14+(6176535647:ℝ) / 10^14+(7611667624:ℝ) / 10^14+(7586961522:ℝ) / 10^14+(7578112734:ℝ) / 10^14+(4544690286:ℝ) / 10^14+(6019620568:ℝ) / 10^14+(7978995442:ℝ) / 10^14+(131728814809:ℝ) / 10^14+(94085397344:ℝ) / 10^14+(124263063832:ℝ) / 10^14+(164501343098:ℝ) / 10^14+(1068373:ℝ) / 10^14+(24671854:ℝ) / 10^14+(23428939:ℝ) / 10^14+(23953446:ℝ) / 10^14+(22751024:ℝ) / 10^14+(353945448:ℝ) / 10^14+(361891571:ℝ) / 10^14+(343743004:ℝ) / 10^14+(344230189:ℝ) / 10^14+(335139508:ℝ) / 10^14+(326621170:ℝ) / 10^14+(3817078190:ℝ) / 10^14+(3716261250:ℝ) / 10^14+(3621846826:ℝ) / 10^14+(3531034830:ℝ) / 10^14+(30627601707:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k11_n05_000 hdet_k11_n05_000) (price_k11_n05_001 hdet_k11_n05_001)) (price_k11_n05_002 hdet_k11_n05_002)) (price_k11_n05_003 hdet_k11_n05_003)) (price_k11_n05_004 hdet_k11_n05_004)) (price_k11_n05_005 hdet_k11_n05_005)) (price_k11_n05_006 hdet_k11_n05_006)) (price_k11_n05_007 hdet_k11_n05_007)) (price_k11_n05_008 hdet_k11_n05_008)) (price_k11_n05_009 hdet_k11_n05_009)) (price_k11_n05_010 hdet_k11_n05_010)) (price_k11_n05_011 hdet_k11_n05_011)) (price_k11_n05_012 hdet_k11_n05_012)) (price_k11_n05_013 hdet_k11_n05_013)) (price_k11_n05_014 hdet_k11_n05_014)) (price_k11_n05_015 hdet_k11_n05_015)) (price_k11_n05_016 hdet_k11_n05_016)) (price_k11_n05_017 hdet_k11_n05_017)) (price_k11_n05_018 hdet_k11_n05_018)) (price_k11_n05_019 hdet_k11_n05_019)) (price_k11_n05_020 hdet_k11_n05_020)) (price_k11_n05_021 hdet_k11_n05_021)) (price_k11_n05_022 hdet_k11_n05_022)) (price_k11_n05_023 hdet_k11_n05_023)) (price_k11_n05_024 hdet_k11_n05_024)) (price_k11_n05_025 hdet_k11_n05_025)) (price_k11_n05_026 hdet_k11_n05_026)) (price_k11_n05_027 hdet_k11_n05_027)) (price_k11_n05_028 hdet_k11_n05_028)) (price_k11_n05_029 hdet_k11_n05_029)) (price_k11_n05_030 hdet_k11_n05_030)) (price_k11_n05_031 hdet_k11_n05_031)) (price_k11_n05_032 hdet_k11_n05_032)) (price_k11_n05_033 hdet_k11_n05_033)) (price_k11_n05_034 hdet_k11_n05_034)) (price_k11_n05_035 hdet_k11_n05_035)) (price_k11_n05_036 hdet_k11_n05_036)) (price_k11_n05_037 hdet_k11_n05_037)) (price_k11_n05_038 hdet_k11_n05_038)) (price_k11_n05_039 hdet_k11_n05_039)) (price_k11_n05_040 hdet_k11_n05_040)) (price_k11_n05_041 hdet_k11_n05_041)) (price_k11_n05_042 hdet_k11_n05_042)) (price_k11_n05_043 hdet_k11_n05_043)) (price_k11_n05_044 hdet_k11_n05_044)) (price_k11_n05_045 hdet_k11_n05_045)) (price_k11_n05_046 hdet_k11_n05_046)) (price_k11_n05_047 hdet_k11_n05_047)) (price_k11_n05_048 hdet_k11_n05_048)) (price_k11_n05_049 hdet_k11_n05_049)) (price_k11_n05_050 hdet_k11_n05_050)) (price_k11_n05_051 hdet_k11_n05_051)) (price_k11_n05_052 hdet_k11_n05_052)) (price_k11_n05_053 hdet_k11_n05_053)) (price_k11_n05_054 hdet_k11_n05_054)) (price_k11_n05_055 hdet_k11_n05_055)) (price_k11_n05_056 hdet_k11_n05_056)) (price_k11_n05_057 hdet_k11_n05_057)) (price_k11_n05_058 hdet_k11_n05_058)) (price_k11_n05_059 hdet_k11_n05_059)) (price_k11_n05_060 hdet_k11_n05_060)) (price_k11_n05_061 hdet_k11_n05_061)) (price_k11_n05_062 hdet_k11_n05_062)) (price_k11_n05_063 hdet_k11_n05_063)) (price_k11_n05_064 hdet_k11_n05_064)) (price_k11_n05_065 hdet_k11_n05_065)) (price_k11_n05_066 hdet_k11_n05_066)) (price_k11_n05_067 hdet_k11_n05_067)) (price_k11_n05_068 hdet_k11_n05_068)) (price_k11_n05_069 hdet_k11_n05_069)) (price_k11_n05_070 hdet_k11_n05_070)) (price_k11_n05_071 hdet_k11_n05_071)) (price_k11_n05_072 hdet_k11_n05_072)) (price_k11_n05_073 hdet_k11_n05_073)) (price_k11_n05_074 hdet_k11_n05_074)) (price_k11_n05_075 hdet_k11_n05_075)) (price_k11_n05_076 hdet_k11_n05_076)) (price_k11_n05_077 hdet_k11_n05_077)) (price_k11_n05_078 hdet_k11_n05_078)) (price_k11_n05_079 hdet_k11_n05_079)) (price_k11_n05_080 hdet_k11_n05_080)) (price_k11_n05_081 hdet_k11_n05_081)) (price_k11_n05_082 hdet_k11_n05_082)
    _ = _ := by rw [←units_k11_n05]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k11_n05

#print axioms price_group_k11_n05

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k11_n05
    (hf : FiniteKK 11 4)
    {D_k11_n05_000 : Set (cube 4)}
    (hmeas_k11_n05_000 : MeasurableSet D_k11_n05_000)
    (hasc_k11_n05_000 : D_k11_n05_000 ⊆ ascending 4)
    (hgeom_k11_n05_000 : ∀ x ∈ D_k11_n05_000, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_0 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 4))
    (hdet_k11_n05_000 : (fullMatrix (scaleRows 600000 z_k11_n05_000)).det = (159584428800000:ℤ) / (600000^5:ℤ))
    {D_k11_n05_001 : Set (cube 4)}
    (hmeas_k11_n05_001 : MeasurableSet D_k11_n05_001)
    (hasc_k11_n05_001 : D_k11_n05_001 ⊆ ascending 4)
    (hgeom_k11_n05_001 : ∀ x ∈ D_k11_n05_001, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_2 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 3))
    (hdet_k11_n05_001 : (fullMatrix (scaleRows 600000 z_k11_n05_001)).det = (-79792214400000:ℤ) / (600000^5:ℤ))
    {D_k11_n05_002 : Set (cube 4)}
    (hmeas_k11_n05_002 : MeasurableSet D_k11_n05_002)
    (hasc_k11_n05_002 : D_k11_n05_002 ⊆ ascending 4)
    (hgeom_k11_n05_002 : ∀ x ∈ D_k11_n05_002, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 1 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_002 : (fullMatrix (scaleRows 100000 z_k11_n05_002)).det = (-17132433552200000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_003 : Set (cube 4)}
    (hmeas_k11_n05_003 : MeasurableSet D_k11_n05_003)
    (hasc_k11_n05_003 : D_k11_n05_003 ⊆ ascending 4)
    (hgeom_k11_n05_003 : ∀ x ∈ D_k11_n05_003, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 2 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_003 : (fullMatrix (scaleRows 100000 z_k11_n05_003)).det = (2913463746400000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_004 : Set (cube 4)}
    (hmeas_k11_n05_004 : MeasurableSet D_k11_n05_004)
    (hasc_k11_n05_004 : D_k11_n05_004 ⊆ ascending 4)
    (hgeom_k11_n05_004 : ∀ x ∈ D_k11_n05_004, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 2 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_004 : (fullMatrix (scaleRows 100000 z_k11_n05_004)).det = (-2913463746400000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_005 : Set (cube 4)}
    (hmeas_k11_n05_005 : MeasurableSet D_k11_n05_005)
    (hasc_k11_n05_005 : D_k11_n05_005 ⊆ ascending 4)
    (hgeom_k11_n05_005 : ∀ x ∈ D_k11_n05_005, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 2 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_005 : (fullMatrix (scaleRows 100000 z_k11_n05_005)).det = (2913463746400000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_006 : Set (cube 4)}
    (hmeas_k11_n05_006 : MeasurableSet D_k11_n05_006)
    (hasc_k11_n05_006 : D_k11_n05_006 ⊆ ascending 4)
    (hgeom_k11_n05_006 : ∀ x ∈ D_k11_n05_006, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 2 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_006 : (fullMatrix (scaleRows 100000 z_k11_n05_006)).det = (2913463746400000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_007 : Set (cube 4)}
    (hmeas_k11_n05_007 : MeasurableSet D_k11_n05_007)
    (hasc_k11_n05_007 : D_k11_n05_007 ⊆ ascending 4)
    (hgeom_k11_n05_007 : ∀ x ∈ D_k11_n05_007, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 2 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_007 : (fullMatrix (scaleRows 200000 z_k11_n05_007)).det = (2714841522297600000:ℤ) / (200000^5:ℤ))
    {D_k11_n05_008 : Set (cube 4)}
    (hmeas_k11_n05_008 : MeasurableSet D_k11_n05_008)
    (hasc_k11_n05_008 : D_k11_n05_008 ⊆ ascending 4)
    (hgeom_k11_n05_008 : ∀ x ∈ D_k11_n05_008, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 2 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_008 : (fullMatrix (scaleRows 200000 z_k11_n05_008)).det = (-2714841522297600000:ℤ) / (200000^5:ℤ))
    {D_k11_n05_009 : Set (cube 4)}
    (hmeas_k11_n05_009 : MeasurableSet D_k11_n05_009)
    (hasc_k11_n05_009 : D_k11_n05_009 ⊆ ascending 4)
    (hgeom_k11_n05_009 : ∀ x ∈ D_k11_n05_009, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 2 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_009 : (fullMatrix (scaleRows 200000 z_k11_n05_009)).det = (2166603648627200000:ℤ) / (200000^5:ℤ))
    {D_k11_n05_010 : Set (cube 4)}
    (hmeas_k11_n05_010 : MeasurableSet D_k11_n05_010)
    (hasc_k11_n05_010 : D_k11_n05_010 ⊆ ascending 4)
    (hgeom_k11_n05_010 : ∀ x ∈ D_k11_n05_010, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 2 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_010 : (fullMatrix (scaleRows 200000 z_k11_n05_010)).det = (-2988960459132800000:ℤ) / (200000^5:ℤ))
    {D_k11_n05_011 : Set (cube 4)}
    (hmeas_k11_n05_011 : MeasurableSet D_k11_n05_011)
    (hasc_k11_n05_011 : D_k11_n05_011 ⊆ ascending 4)
    (hgeom_k11_n05_011 : ∀ x ∈ D_k11_n05_011, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_011 : (fullMatrix (scaleRows 100000 z_k11_n05_011)).det = (495450396800000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_012 : Set (cube 4)}
    (hmeas_k11_n05_012 : MeasurableSet D_k11_n05_012)
    (hasc_k11_n05_012 : D_k11_n05_012 ⊆ ascending 4)
    (hgeom_k11_n05_012 : ∀ x ∈ D_k11_n05_012, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_012 : (fullMatrix (scaleRows 100000 z_k11_n05_012)).det = (-495450396800000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_013 : Set (cube 4)}
    (hmeas_k11_n05_013 : MeasurableSet D_k11_n05_013)
    (hasc_k11_n05_013 : D_k11_n05_013 ⊆ ascending 4)
    (hgeom_k11_n05_013 : ∀ x ∈ D_k11_n05_013, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_013 : (fullMatrix (scaleRows 100000 z_k11_n05_013)).det = (-495450396800000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_014 : Set (cube 4)}
    (hmeas_k11_n05_014 : MeasurableSet D_k11_n05_014)
    (hasc_k11_n05_014 : D_k11_n05_014 ⊆ ascending 4)
    (hgeom_k11_n05_014 : ∀ x ∈ D_k11_n05_014, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_014 : (fullMatrix (scaleRows 100000 z_k11_n05_014)).det = (-495450396800000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_015 : Set (cube 4)}
    (hmeas_k11_n05_015 : MeasurableSet D_k11_n05_015)
    (hasc_k11_n05_015 : D_k11_n05_015 ⊆ ascending 4)
    (hgeom_k11_n05_015 : ∀ x ∈ D_k11_n05_015, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_015 : (fullMatrix (scaleRows 100000 z_k11_n05_015)).det = (-495450396800000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_016 : Set (cube 4)}
    (hmeas_k11_n05_016 : MeasurableSet D_k11_n05_016)
    (hasc_k11_n05_016 : D_k11_n05_016 ⊆ ascending 4)
    (hgeom_k11_n05_016 : ∀ x ∈ D_k11_n05_016, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_016 : (fullMatrix (scaleRows 100000 z_k11_n05_016)).det = (495450396800000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_017 : Set (cube 4)}
    (hmeas_k11_n05_017 : MeasurableSet D_k11_n05_017)
    (hasc_k11_n05_017 : D_k11_n05_017 ⊆ ascending 4)
    (hgeom_k11_n05_017 : ∀ x ∈ D_k11_n05_017, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_017 : (fullMatrix (scaleRows 100000 z_k11_n05_017)).det = (11513836395200000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_018 : Set (cube 4)}
    (hmeas_k11_n05_018 : MeasurableSet D_k11_n05_018)
    (hasc_k11_n05_018 : D_k11_n05_018 ⊆ ascending 4)
    (hgeom_k11_n05_018 : ∀ x ∈ D_k11_n05_018, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_018 : (fullMatrix (scaleRows 100000 z_k11_n05_018)).det = (11513836395200000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_019 : Set (cube 4)}
    (hmeas_k11_n05_019 : MeasurableSet D_k11_n05_019)
    (hasc_k11_n05_019 : D_k11_n05_019 ⊆ ascending 4)
    (hgeom_k11_n05_019 : ∀ x ∈ D_k11_n05_019, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_019 : (fullMatrix (scaleRows 100000 z_k11_n05_019)).det = (-11513836395200000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_020 : Set (cube 4)}
    (hmeas_k11_n05_020 : MeasurableSet D_k11_n05_020)
    (hasc_k11_n05_020 : D_k11_n05_020 ⊆ ascending 4)
    (hgeom_k11_n05_020 : ∀ x ∈ D_k11_n05_020, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_020 : (fullMatrix (scaleRows 100000 z_k11_n05_020)).det = (14427300141600000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_021 : Set (cube 4)}
    (hmeas_k11_n05_021 : MeasurableSet D_k11_n05_021)
    (hasc_k11_n05_021 : D_k11_n05_021 ⊆ ascending 4)
    (hgeom_k11_n05_021 : ∀ x ∈ D_k11_n05_021, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_021 : (fullMatrix (scaleRows 100000 z_k11_n05_021)).det = (14427300141600000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_022 : Set (cube 4)}
    (hmeas_k11_n05_022 : MeasurableSet D_k11_n05_022)
    (hasc_k11_n05_022 : D_k11_n05_022 ⊆ ascending 4)
    (hgeom_k11_n05_022 : ∀ x ∈ D_k11_n05_022, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_022 : (fullMatrix (scaleRows 100000 z_k11_n05_022)).det = (-14427300141600000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_023 : Set (cube 4)}
    (hmeas_k11_n05_023 : MeasurableSet D_k11_n05_023)
    (hasc_k11_n05_023 : D_k11_n05_023 ⊆ ascending 4)
    (hgeom_k11_n05_023 : ∀ x ∈ D_k11_n05_023, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_023 : (fullMatrix (scaleRows 100000 z_k11_n05_023)).det = (-14179574943200000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_024 : Set (cube 4)}
    (hmeas_k11_n05_024 : MeasurableSet D_k11_n05_024)
    (hasc_k11_n05_024 : D_k11_n05_024 ⊆ ascending 4)
    (hgeom_k11_n05_024 : ∀ x ∈ D_k11_n05_024, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_024 : (fullMatrix (scaleRows 100000 z_k11_n05_024)).det = (14179574943200000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_025 : Set (cube 4)}
    (hmeas_k11_n05_025 : MeasurableSet D_k11_n05_025)
    (hasc_k11_n05_025 : D_k11_n05_025 ⊆ ascending 4)
    (hgeom_k11_n05_025 : ∀ x ∈ D_k11_n05_025, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_025 : (fullMatrix (scaleRows 100000 z_k11_n05_025)).det = (-14179574943200000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_026 : Set (cube 4)}
    (hmeas_k11_n05_026 : MeasurableSet D_k11_n05_026)
    (hasc_k11_n05_026 : D_k11_n05_026 ⊆ ascending 4)
    (hgeom_k11_n05_026 : ∀ x ∈ D_k11_n05_026, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_026 : (fullMatrix (scaleRows 100000 z_k11_n05_026)).det = (14179574943200000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_027 : Set (cube 4)}
    (hmeas_k11_n05_027 : MeasurableSet D_k11_n05_027)
    (hasc_k11_n05_027 : D_k11_n05_027 ⊆ ascending 4)
    (hgeom_k11_n05_027 : ∀ x ∈ D_k11_n05_027, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_027 : (fullMatrix (scaleRows 100000 z_k11_n05_027)).det = (-11266111196800000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_028 : Set (cube 4)}
    (hmeas_k11_n05_028 : MeasurableSet D_k11_n05_028)
    (hasc_k11_n05_028 : D_k11_n05_028 ⊆ ascending 4)
    (hgeom_k11_n05_028 : ∀ x ∈ D_k11_n05_028, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_028 : (fullMatrix (scaleRows 100000 z_k11_n05_028)).det = (14179574943200000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_029 : Set (cube 4)}
    (hmeas_k11_n05_029 : MeasurableSet D_k11_n05_029)
    (hasc_k11_n05_029 : D_k11_n05_029 ⊆ ascending 4)
    (hgeom_k11_n05_029 : ∀ x ∈ D_k11_n05_029, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_029 : (fullMatrix (scaleRows 300000 z_k11_n05_029)).det = (-65741749714371600000:ℤ) / (300000^5:ℤ))
    {D_k11_n05_030 : Set (cube 4)}
    (hmeas_k11_n05_030 : MeasurableSet D_k11_n05_030)
    (hasc_k11_n05_030 : D_k11_n05_030 ⊆ ascending 4)
    (hgeom_k11_n05_030 : ∀ x ∈ D_k11_n05_030, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_030 : (fullMatrix (scaleRows 300000 z_k11_n05_030)).det = (52233855071198400000:ℤ) / (300000^5:ℤ))
    {D_k11_n05_031 : Set (cube 4)}
    (hmeas_k11_n05_031 : MeasurableSet D_k11_n05_031)
    (hasc_k11_n05_031 : D_k11_n05_031 ⊆ ascending 4)
    (hgeom_k11_n05_031 : ∀ x ∈ D_k11_n05_031, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_031 : (fullMatrix (scaleRows 300000 z_k11_n05_031)).det = (-41501414663481600000:ℤ) / (300000^5:ℤ))
    {D_k11_n05_032 : Set (cube 4)}
    (hmeas_k11_n05_032 : MeasurableSet D_k11_n05_032)
    (hasc_k11_n05_032 : D_k11_n05_032 ⊆ ascending 4)
    (hgeom_k11_n05_032 : ∀ x ∈ D_k11_n05_032, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_032 : (fullMatrix (scaleRows 300000 z_k11_n05_032)).det = (-65741749714371600000:ℤ) / (300000^5:ℤ))
    {D_k11_n05_033 : Set (cube 4)}
    (hmeas_k11_n05_033 : MeasurableSet D_k11_n05_033)
    (hasc_k11_n05_033 : D_k11_n05_033 ⊆ ascending 4)
    (hgeom_k11_n05_033 : ∀ x ∈ D_k11_n05_033, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_033 : (fullMatrix (scaleRows 300000 z_k11_n05_033)).det = (52233855071198400000:ℤ) / (300000^5:ℤ))
    {D_k11_n05_034 : Set (cube 4)}
    (hmeas_k11_n05_034 : MeasurableSet D_k11_n05_034)
    (hasc_k11_n05_034 : D_k11_n05_034 ⊆ ascending 4)
    (hgeom_k11_n05_034 : ∀ x ∈ D_k11_n05_034, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 3 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_034 : (fullMatrix (scaleRows 300000 z_k11_n05_034)).det = (-65741749714371600000:ℤ) / (300000^5:ℤ))
    {D_k11_n05_035 : Set (cube 4)}
    (hmeas_k11_n05_035 : MeasurableSet D_k11_n05_035)
    (hasc_k11_n05_035 : D_k11_n05_035 ⊆ ascending 4)
    (hgeom_k11_n05_035 : ∀ x ∈ D_k11_n05_035, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_035 : (fullMatrix (scaleRows 50000 z_k11_n05_035)).det = (2632938800000:ℤ) / (50000^5:ℤ))
    {D_k11_n05_036 : Set (cube 4)}
    (hmeas_k11_n05_036 : MeasurableSet D_k11_n05_036)
    (hasc_k11_n05_036 : D_k11_n05_036 ⊆ ascending 4)
    (hgeom_k11_n05_036 : ∀ x ∈ D_k11_n05_036, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_036 : (fullMatrix (scaleRows 50000 z_k11_n05_036)).det = (2632938800000:ℤ) / (50000^5:ℤ))
    {D_k11_n05_037 : Set (cube 4)}
    (hmeas_k11_n05_037 : MeasurableSet D_k11_n05_037)
    (hasc_k11_n05_037 : D_k11_n05_037 ⊆ ascending 4)
    (hgeom_k11_n05_037 : ∀ x ∈ D_k11_n05_037, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_037 : (fullMatrix (scaleRows 50000 z_k11_n05_037)).det = (-2632938800000:ℤ) / (50000^5:ℤ))
    {D_k11_n05_038 : Set (cube 4)}
    (hmeas_k11_n05_038 : MeasurableSet D_k11_n05_038)
    (hasc_k11_n05_038 : D_k11_n05_038 ⊆ ascending 4)
    (hgeom_k11_n05_038 : ∀ x ∈ D_k11_n05_038, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_038 : (fullMatrix (scaleRows 50000 z_k11_n05_038)).det = (2856811600000:ℤ) / (50000^5:ℤ))
    {D_k11_n05_039 : Set (cube 4)}
    (hmeas_k11_n05_039 : MeasurableSet D_k11_n05_039)
    (hasc_k11_n05_039 : D_k11_n05_039 ⊆ ascending 4)
    (hgeom_k11_n05_039 : ∀ x ∈ D_k11_n05_039, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_039 : (fullMatrix (scaleRows 50000 z_k11_n05_039)).det = (-61187208200000:ℤ) / (50000^5:ℤ))
    {D_k11_n05_040 : Set (cube 4)}
    (hmeas_k11_n05_040 : MeasurableSet D_k11_n05_040)
    (hasc_k11_n05_040 : D_k11_n05_040 ⊆ ascending 4)
    (hgeom_k11_n05_040 : ∀ x ∈ D_k11_n05_040, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_040 : (fullMatrix (scaleRows 50000 z_k11_n05_040)).det = (61187208200000:ℤ) / (50000^5:ℤ))
    {D_k11_n05_041 : Set (cube 4)}
    (hmeas_k11_n05_041 : MeasurableSet D_k11_n05_041)
    (hasc_k11_n05_041 : D_k11_n05_041 ⊆ ascending 4)
    (hgeom_k11_n05_041 : ∀ x ∈ D_k11_n05_041, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_041 : (fullMatrix (scaleRows 50000 z_k11_n05_041)).det = (-66389817400000:ℤ) / (50000^5:ℤ))
    {D_k11_n05_042 : Set (cube 4)}
    (hmeas_k11_n05_042 : MeasurableSet D_k11_n05_042)
    (hasc_k11_n05_042 : D_k11_n05_042 ⊆ ascending 4)
    (hgeom_k11_n05_042 : ∀ x ∈ D_k11_n05_042, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_042 : (fullMatrix (scaleRows 100000 z_k11_n05_042)).det = (-2453441059200000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_043 : Set (cube 4)}
    (hmeas_k11_n05_043 : MeasurableSet D_k11_n05_043)
    (hasc_k11_n05_043 : D_k11_n05_043 ⊆ ascending 4)
    (hgeom_k11_n05_043 : ∀ x ∈ D_k11_n05_043, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_043 : (fullMatrix (scaleRows 100000 z_k11_n05_043)).det = (-2411314038400000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_044 : Set (cube 4)}
    (hmeas_k11_n05_044 : MeasurableSet D_k11_n05_044)
    (hasc_k11_n05_044 : D_k11_n05_044 ⊆ ascending 4)
    (hgeom_k11_n05_044 : ∀ x ∈ D_k11_n05_044, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_044 : (fullMatrix (scaleRows 100000 z_k11_n05_044)).det = (2411314038400000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_045 : Set (cube 4)}
    (hmeas_k11_n05_045 : MeasurableSet D_k11_n05_045)
    (hasc_k11_n05_045 : D_k11_n05_045 ⊆ ascending 4)
    (hgeom_k11_n05_045 : ∀ x ∈ D_k11_n05_045, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_045 : (fullMatrix (scaleRows 100000 z_k11_n05_045)).det = (-2411314038400000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_046 : Set (cube 4)}
    (hmeas_k11_n05_046 : MeasurableSet D_k11_n05_046)
    (hasc_k11_n05_046 : D_k11_n05_046 ⊆ ascending 4)
    (hgeom_k11_n05_046 : ∀ x ∈ D_k11_n05_046, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_046 : (fullMatrix (scaleRows 100000 z_k11_n05_046)).det = (1915863641600000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_047 : Set (cube 4)}
    (hmeas_k11_n05_047 : MeasurableSet D_k11_n05_047)
    (hasc_k11_n05_047 : D_k11_n05_047 ⊆ ascending 4)
    (hgeom_k11_n05_047 : ∀ x ∈ D_k11_n05_047, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_047 : (fullMatrix (scaleRows 50000 z_k11_n05_047)).det = (63533005800000:ℤ) / (50000^5:ℤ))
    {D_k11_n05_048 : Set (cube 4)}
    (hmeas_k11_n05_048 : MeasurableSet D_k11_n05_048)
    (hasc_k11_n05_048 : D_k11_n05_048 ⊆ ascending 4)
    (hgeom_k11_n05_048 : ∀ x ∈ D_k11_n05_048, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_048 : (fullMatrix (scaleRows 50000 z_k11_n05_048)).det = (-64961411600000:ℤ) / (50000^5:ℤ))
    {D_k11_n05_049 : Set (cube 4)}
    (hmeas_k11_n05_049 : MeasurableSet D_k11_n05_049)
    (hasc_k11_n05_049 : D_k11_n05_049 ⊆ ascending 4)
    (hgeom_k11_n05_049 : ∀ x ∈ D_k11_n05_049, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_049 : (fullMatrix (scaleRows 100000 z_k11_n05_049)).det = (-2411314038400000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_050 : Set (cube 4)}
    (hmeas_k11_n05_050 : MeasurableSet D_k11_n05_050)
    (hasc_k11_n05_050 : D_k11_n05_050 ⊆ ascending 4)
    (hgeom_k11_n05_050 : ∀ x ∈ D_k11_n05_050, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_050 : (fullMatrix (scaleRows 100000 z_k11_n05_050)).det = (2616342588800000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_051 : Set (cube 4)}
    (hmeas_k11_n05_051 : MeasurableSet D_k11_n05_051)
    (hasc_k11_n05_051 : D_k11_n05_051 ⊆ ascending 4)
    (hgeom_k11_n05_051 : ∀ x ∈ D_k11_n05_051, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_051 : (fullMatrix (scaleRows 300000 z_k11_n05_051)).det = (8882651879020800000:ℤ) / (300000^5:ℤ))
    {D_k11_n05_052 : Set (cube 4)}
    (hmeas_k11_n05_052 : MeasurableSet D_k11_n05_052)
    (hasc_k11_n05_052 : D_k11_n05_052 ⊆ ascending 4)
    (hgeom_k11_n05_052 : ∀ x ∈ D_k11_n05_052, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_052 : (fullMatrix (scaleRows 300000 z_k11_n05_052)).det = (-7057541865139200000:ℤ) / (300000^5:ℤ))
    {D_k11_n05_053 : Set (cube 4)}
    (hmeas_k11_n05_053 : MeasurableSet D_k11_n05_053)
    (hasc_k11_n05_053 : D_k11_n05_053 ⊆ ascending 4)
    (hgeom_k11_n05_053 : ∀ x ∈ D_k11_n05_053, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_053 : (fullMatrix (scaleRows 150000 z_k11_n05_053)).det = (-234039019539600000:ℤ) / (150000^5:ℤ))
    {D_k11_n05_054 : Set (cube 4)}
    (hmeas_k11_n05_054 : MeasurableSet D_k11_n05_054)
    (hasc_k11_n05_054 : D_k11_n05_054 ⊆ ascending 4)
    (hgeom_k11_n05_054 : ∀ x ∈ D_k11_n05_054, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_054 : (fullMatrix (scaleRows 150000 z_k11_n05_054)).det = (239300893879200000:ℤ) / (150000^5:ℤ))
    {D_k11_n05_055 : Set (cube 4)}
    (hmeas_k11_n05_055 : MeasurableSet D_k11_n05_055)
    (hasc_k11_n05_055 : D_k11_n05_055 ⊆ ascending 4)
    (hgeom_k11_n05_055 : ∀ x ∈ D_k11_n05_055, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_055 : (fullMatrix (scaleRows 300000 z_k11_n05_055)).det = (8882651879020800000:ℤ) / (300000^5:ℤ))
    {D_k11_n05_056 : Set (cube 4)}
    (hmeas_k11_n05_056 : MeasurableSet D_k11_n05_056)
    (hasc_k11_n05_056 : D_k11_n05_056 ⊆ ascending 4)
    (hgeom_k11_n05_056 : ∀ x ∈ D_k11_n05_056, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_056 : (fullMatrix (scaleRows 300000 z_k11_n05_056)).det = (-9637923572985600000:ℤ) / (300000^5:ℤ))
    {D_k11_n05_057 : Set (cube 4)}
    (hmeas_k11_n05_057 : MeasurableSet D_k11_n05_057)
    (hasc_k11_n05_057 : D_k11_n05_057 ⊆ ascending 4)
    (hgeom_k11_n05_057 : ∀ x ∈ D_k11_n05_057, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_057 : (fullMatrix (scaleRows 300000 z_k11_n05_057)).det = (11179743019819200000:ℤ) / (300000^5:ℤ))
    {D_k11_n05_058 : Set (cube 4)}
    (hmeas_k11_n05_058 : MeasurableSet D_k11_n05_058)
    (hasc_k11_n05_058 : D_k11_n05_058 ⊆ ascending 4)
    (hgeom_k11_n05_058 : ∀ x ∈ D_k11_n05_058, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_058 : (fullMatrix (scaleRows 300000 z_k11_n05_058)).det = (-11179743019819200000:ℤ) / (300000^5:ℤ))
    {D_k11_n05_059 : Set (cube 4)}
    (hmeas_k11_n05_059 : MeasurableSet D_k11_n05_059)
    (hasc_k11_n05_059 : D_k11_n05_059 ⊆ ascending 4)
    (hgeom_k11_n05_059 : ∀ x ∈ D_k11_n05_059, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_059 : (fullMatrix (scaleRows 300000 z_k11_n05_059)).det = (11179743019819200000:ℤ) / (300000^5:ℤ))
    {D_k11_n05_060 : Set (cube 4)}
    (hmeas_k11_n05_060 : MeasurableSet D_k11_n05_060)
    (hasc_k11_n05_060 : D_k11_n05_060 ⊆ ascending 4)
    (hgeom_k11_n05_060 : ∀ x ∈ D_k11_n05_060, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_060 : (fullMatrix (scaleRows 150000 z_k11_n05_060)).det = (228892846069800000:ℤ) / (150000^5:ℤ))
    {D_k11_n05_061 : Set (cube 4)}
    (hmeas_k11_n05_061 : MeasurableSet D_k11_n05_061)
    (hasc_k11_n05_061 : D_k11_n05_061 ⊆ ascending 4)
    (hgeom_k11_n05_061 : ∀ x ∈ D_k11_n05_061, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_061 : (fullMatrix (scaleRows 300000 z_k11_n05_061)).det = (-9425999823292800000:ℤ) / (300000^5:ℤ))
    {D_k11_n05_062 : Set (cube 4)}
    (hmeas_k11_n05_062 : MeasurableSet D_k11_n05_062)
    (hasc_k11_n05_062 : D_k11_n05_062 ⊆ ascending 4)
    (hgeom_k11_n05_062 : ∀ x ∈ D_k11_n05_062, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_062 : (fullMatrix (scaleRows 300000 z_k11_n05_062)).det = (12130331150894400000:ℤ) / (300000^5:ℤ))
    {D_k11_n05_063 : Set (cube 4)}
    (hmeas_k11_n05_063 : MeasurableSet D_k11_n05_063)
    (hasc_k11_n05_063 : D_k11_n05_063 ⊆ ascending 4)
    (hgeom_k11_n05_063 : ∀ x ∈ D_k11_n05_063, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_063 : (fullMatrix (scaleRows 300000 z_k11_n05_063)).det = (203221990359273600000:ℤ) / (300000^5:ℤ))
    {D_k11_n05_064 : Set (cube 4)}
    (hmeas_k11_n05_064 : MeasurableSet D_k11_n05_064)
    (hasc_k11_n05_064 : D_k11_n05_064 ⊆ ascending 4)
    (hgeom_k11_n05_064 : ∀ x ∈ D_k11_n05_064, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_064 : (fullMatrix (scaleRows 150000 z_k11_n05_064)).det = (-4367209157259300000:ℤ) / (150000^5:ℤ))
    {D_k11_n05_065 : Set (cube 4)}
    (hmeas_k11_n05_065 : MeasurableSet D_k11_n05_065)
    (hasc_k11_n05_065 : D_k11_n05_065 ⊆ ascending 4)
    (hgeom_k11_n05_065 : ∀ x ∈ D_k11_n05_065, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_065 : (fullMatrix (scaleRows 300000 z_k11_n05_065)).det = (179845344454564800000:ℤ) / (300000^5:ℤ))
    {D_k11_n05_066 : Set (cube 4)}
    (hmeas_k11_n05_066 : MeasurableSet D_k11_n05_066)
    (hasc_k11_n05_066 : D_k11_n05_066 ⊆ ascending 4)
    (hgeom_k11_n05_066 : ∀ x ∈ D_k11_n05_066, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 4 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_066 : (fullMatrix (scaleRows 300000 z_k11_n05_066)).det = (-231443202321050400000:ℤ) / (300000^5:ℤ))
    {D_k11_n05_067 : Set (cube 4)}
    (hmeas_k11_n05_067 : MeasurableSet D_k11_n05_067)
    (hasc_k11_n05_067 : D_k11_n05_067 ⊆ ascending 4)
    (hgeom_k11_n05_067 : ∀ x ∈ D_k11_n05_067, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_067 : (fullMatrix (scaleRows 25000 z_k11_n05_067)).det = (-6996025000:ℤ) / (25000^5:ℤ))
    {D_k11_n05_068 : Set (cube 4)}
    (hmeas_k11_n05_068 : MeasurableSet D_k11_n05_068)
    (hasc_k11_n05_068 : D_k11_n05_068 ⊆ ascending 4)
    (hgeom_k11_n05_068 : ∀ x ∈ D_k11_n05_068, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_068 : (fullMatrix (scaleRows 50000 z_k11_n05_068)).det = (5202609200000:ℤ) / (50000^5:ℤ))
    {D_k11_n05_069 : Set (cube 4)}
    (hmeas_k11_n05_069 : MeasurableSet D_k11_n05_069)
    (hasc_k11_n05_069 : D_k11_n05_069 ⊆ ascending 4)
    (hgeom_k11_n05_069 : ∀ x ∈ D_k11_n05_069, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_069 : (fullMatrix (scaleRows 50000 z_k11_n05_069)).det = (-4978736400000:ℤ) / (50000^5:ℤ))
    {D_k11_n05_070 : Set (cube 4)}
    (hmeas_k11_n05_070 : MeasurableSet D_k11_n05_070)
    (hasc_k11_n05_070 : D_k11_n05_070 ⊆ ascending 4)
    (hgeom_k11_n05_070 : ∀ x ∈ D_k11_n05_070, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_070 : (fullMatrix (scaleRows 50000 z_k11_n05_070)).det = (5090672800000:ℤ) / (50000^5:ℤ))
    {D_k11_n05_071 : Set (cube 4)}
    (hmeas_k11_n05_071 : MeasurableSet D_k11_n05_071)
    (hasc_k11_n05_071 : D_k11_n05_071 ⊆ ascending 4)
    (hgeom_k11_n05_071 : ∀ x ∈ D_k11_n05_071, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_071 : (fullMatrix (scaleRows 50000 z_k11_n05_071)).det = (-4866800000000:ℤ) / (50000^5:ℤ))
    {D_k11_n05_072 : Set (cube 4)}
    (hmeas_k11_n05_072 : MeasurableSet D_k11_n05_072)
    (hasc_k11_n05_072 : D_k11_n05_072 ⊆ ascending 4)
    (hgeom_k11_n05_072 : ∀ x ∈ D_k11_n05_072, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_072 : (fullMatrix (scaleRows 150000 z_k11_n05_072)).det = (18340366096800000:ℤ) / (150000^5:ℤ))
    {D_k11_n05_073 : Set (cube 4)}
    (hmeas_k11_n05_073 : MeasurableSet D_k11_n05_073)
    (hasc_k11_n05_073 : D_k11_n05_073 ⊆ ascending 4)
    (hgeom_k11_n05_073 : ∀ x ∈ D_k11_n05_073, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_073 : (fullMatrix (scaleRows 150000 z_k11_n05_073)).det = (-18752710593600000:ℤ) / (150000^5:ℤ))
    {D_k11_n05_074 : Set (cube 4)}
    (hmeas_k11_n05_074 : MeasurableSet D_k11_n05_074)
    (hasc_k11_n05_074 : D_k11_n05_074 ⊆ ascending 4)
    (hgeom_k11_n05_074 : ∀ x ∈ D_k11_n05_074, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_074 : (fullMatrix (scaleRows 150000 z_k11_n05_074)).det = (17928021600000000:ℤ) / (150000^5:ℤ))
    {D_k11_n05_075 : Set (cube 4)}
    (hmeas_k11_n05_075 : MeasurableSet D_k11_n05_075)
    (hasc_k11_n05_075 : D_k11_n05_075 ⊆ ascending 4)
    (hgeom_k11_n05_075 : ∀ x ∈ D_k11_n05_075, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_075 : (fullMatrix (scaleRows 150000 z_k11_n05_075)).det = (-17937088448400000:ℤ) / (150000^5:ℤ))
    {D_k11_n05_076 : Set (cube 4)}
    (hmeas_k11_n05_076 : MeasurableSet D_k11_n05_076)
    (hasc_k11_n05_076 : D_k11_n05_076 ⊆ ascending 4)
    (hgeom_k11_n05_076 : ∀ x ∈ D_k11_n05_076, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_076 : (fullMatrix (scaleRows 150000 z_k11_n05_076)).det = (17533810800000000:ℤ) / (150000^5:ℤ))
    {D_k11_n05_077 : Set (cube 4)}
    (hmeas_k11_n05_077 : MeasurableSet D_k11_n05_077)
    (hasc_k11_n05_077 : D_k11_n05_077 ⊆ ascending 4)
    (hgeom_k11_n05_077 : ∀ x ∈ D_k11_n05_077, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_077 : (fullMatrix (scaleRows 75000 z_k11_n05_077)).det = (-535612500000000:ℤ) / (75000^5:ℤ))
    {D_k11_n05_078 : Set (cube 4)}
    (hmeas_k11_n05_078 : MeasurableSet D_k11_n05_078)
    (hasc_k11_n05_078 : D_k11_n05_078 ⊆ ascending 4)
    (hgeom_k11_n05_078 : ∀ x ∈ D_k11_n05_078, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_078 : (fullMatrix (scaleRows 100000 z_k11_n05_078)).det = (26265366230400000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_079 : Set (cube 4)}
    (hmeas_k11_n05_079 : MeasurableSet D_k11_n05_079)
    (hasc_k11_n05_079 : D_k11_n05_079 ⊆ ascending 4)
    (hgeom_k11_n05_079 : ∀ x ∈ D_k11_n05_079, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_079 : (fullMatrix (scaleRows 100000 z_k11_n05_079)).det = (-25674844800000000:ℤ) / (100000^5:ℤ))
    {D_k11_n05_080 : Set (cube 4)}
    (hmeas_k11_n05_080 : MeasurableSet D_k11_n05_080)
    (hasc_k11_n05_080 : D_k11_n05_080 ⊆ ascending 4)
    (hgeom_k11_n05_080 : ∀ x ∈ D_k11_n05_080, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_080 : (fullMatrix (scaleRows 300000 z_k11_n05_080)).det = (6098716800000000000:ℤ) / (300000^5:ℤ))
    {D_k11_n05_081 : Set (cube 4)}
    (hmeas_k11_n05_081 : MeasurableSet D_k11_n05_081)
    (hasc_k11_n05_081 : D_k11_n05_081 ⊆ ascending 4)
    (hgeom_k11_n05_081 : ∀ x ∈ D_k11_n05_081, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_081 : (fullMatrix (scaleRows 300000 z_k11_n05_081)).det = (-5961600000000000000:ℤ) / (300000^5:ℤ))
    {D_k11_n05_082 : Set (cube 4)}
    (hmeas_k11_n05_082 : MeasurableSet D_k11_n05_082)
    (hasc_k11_n05_082 : D_k11_n05_082 ⊆ ascending 4)
    (hgeom_k11_n05_082 : ∀ x ∈ D_k11_n05_082, densityKK 11 x ≠ 0 → ExtD.holds 11 (finish x) ExtD.parents5_3 ∧ ExtD.rankAt (zeta 11) (finish x) 5 ∧ readsCut 11 (finish x) (ExtD.rankFlag 5 5))
    (hdet_k11_n05_082 : (fullMatrix (scaleRows 1500 z_k11_n05_082)).det = (162000000:ℤ) / (1500^5:ℤ)) :
    (sheet 11 (shell (scaleRows 600000 z_k11_n05_000) ∩ D_k11_n05_000)+sheet 11 (shell (scaleRows 600000 z_k11_n05_001) ∩ D_k11_n05_001)+sheet 11 (shell (scaleRows 100000 z_k11_n05_002) ∩ D_k11_n05_002)+sheet 11 (shell (scaleRows 100000 z_k11_n05_003) ∩ D_k11_n05_003)+sheet 11 (shell (scaleRows 100000 z_k11_n05_004) ∩ D_k11_n05_004)+sheet 11 (shell (scaleRows 100000 z_k11_n05_005) ∩ D_k11_n05_005)+sheet 11 (shell (scaleRows 100000 z_k11_n05_006) ∩ D_k11_n05_006)+sheet 11 (shell (scaleRows 200000 z_k11_n05_007) ∩ D_k11_n05_007)+sheet 11 (shell (scaleRows 200000 z_k11_n05_008) ∩ D_k11_n05_008)+sheet 11 (shell (scaleRows 200000 z_k11_n05_009) ∩ D_k11_n05_009)+sheet 11 (shell (scaleRows 200000 z_k11_n05_010) ∩ D_k11_n05_010)+sheet 11 (shell (scaleRows 100000 z_k11_n05_011) ∩ D_k11_n05_011)+sheet 11 (shell (scaleRows 100000 z_k11_n05_012) ∩ D_k11_n05_012)+sheet 11 (shell (scaleRows 100000 z_k11_n05_013) ∩ D_k11_n05_013)+sheet 11 (shell (scaleRows 100000 z_k11_n05_014) ∩ D_k11_n05_014)+sheet 11 (shell (scaleRows 100000 z_k11_n05_015) ∩ D_k11_n05_015)+sheet 11 (shell (scaleRows 100000 z_k11_n05_016) ∩ D_k11_n05_016)+sheet 11 (shell (scaleRows 100000 z_k11_n05_017) ∩ D_k11_n05_017)+sheet 11 (shell (scaleRows 100000 z_k11_n05_018) ∩ D_k11_n05_018)+sheet 11 (shell (scaleRows 100000 z_k11_n05_019) ∩ D_k11_n05_019)+sheet 11 (shell (scaleRows 100000 z_k11_n05_020) ∩ D_k11_n05_020)+sheet 11 (shell (scaleRows 100000 z_k11_n05_021) ∩ D_k11_n05_021)+sheet 11 (shell (scaleRows 100000 z_k11_n05_022) ∩ D_k11_n05_022)+sheet 11 (shell (scaleRows 100000 z_k11_n05_023) ∩ D_k11_n05_023)+sheet 11 (shell (scaleRows 100000 z_k11_n05_024) ∩ D_k11_n05_024)+sheet 11 (shell (scaleRows 100000 z_k11_n05_025) ∩ D_k11_n05_025)+sheet 11 (shell (scaleRows 100000 z_k11_n05_026) ∩ D_k11_n05_026)+sheet 11 (shell (scaleRows 100000 z_k11_n05_027) ∩ D_k11_n05_027)+sheet 11 (shell (scaleRows 100000 z_k11_n05_028) ∩ D_k11_n05_028)+sheet 11 (shell (scaleRows 300000 z_k11_n05_029) ∩ D_k11_n05_029)+sheet 11 (shell (scaleRows 300000 z_k11_n05_030) ∩ D_k11_n05_030)+sheet 11 (shell (scaleRows 300000 z_k11_n05_031) ∩ D_k11_n05_031)+sheet 11 (shell (scaleRows 300000 z_k11_n05_032) ∩ D_k11_n05_032)+sheet 11 (shell (scaleRows 300000 z_k11_n05_033) ∩ D_k11_n05_033)+sheet 11 (shell (scaleRows 300000 z_k11_n05_034) ∩ D_k11_n05_034)+sheet 11 (shell (scaleRows 50000 z_k11_n05_035) ∩ D_k11_n05_035)+sheet 11 (shell (scaleRows 50000 z_k11_n05_036) ∩ D_k11_n05_036)+sheet 11 (shell (scaleRows 50000 z_k11_n05_037) ∩ D_k11_n05_037)+sheet 11 (shell (scaleRows 50000 z_k11_n05_038) ∩ D_k11_n05_038)+sheet 11 (shell (scaleRows 50000 z_k11_n05_039) ∩ D_k11_n05_039)+sheet 11 (shell (scaleRows 50000 z_k11_n05_040) ∩ D_k11_n05_040)+sheet 11 (shell (scaleRows 50000 z_k11_n05_041) ∩ D_k11_n05_041)+sheet 11 (shell (scaleRows 100000 z_k11_n05_042) ∩ D_k11_n05_042)+sheet 11 (shell (scaleRows 100000 z_k11_n05_043) ∩ D_k11_n05_043)+sheet 11 (shell (scaleRows 100000 z_k11_n05_044) ∩ D_k11_n05_044)+sheet 11 (shell (scaleRows 100000 z_k11_n05_045) ∩ D_k11_n05_045)+sheet 11 (shell (scaleRows 100000 z_k11_n05_046) ∩ D_k11_n05_046)+sheet 11 (shell (scaleRows 50000 z_k11_n05_047) ∩ D_k11_n05_047)+sheet 11 (shell (scaleRows 50000 z_k11_n05_048) ∩ D_k11_n05_048)+sheet 11 (shell (scaleRows 100000 z_k11_n05_049) ∩ D_k11_n05_049)+sheet 11 (shell (scaleRows 100000 z_k11_n05_050) ∩ D_k11_n05_050)+sheet 11 (shell (scaleRows 300000 z_k11_n05_051) ∩ D_k11_n05_051)+sheet 11 (shell (scaleRows 300000 z_k11_n05_052) ∩ D_k11_n05_052)+sheet 11 (shell (scaleRows 150000 z_k11_n05_053) ∩ D_k11_n05_053)+sheet 11 (shell (scaleRows 150000 z_k11_n05_054) ∩ D_k11_n05_054)+sheet 11 (shell (scaleRows 300000 z_k11_n05_055) ∩ D_k11_n05_055)+sheet 11 (shell (scaleRows 300000 z_k11_n05_056) ∩ D_k11_n05_056)+sheet 11 (shell (scaleRows 300000 z_k11_n05_057) ∩ D_k11_n05_057)+sheet 11 (shell (scaleRows 300000 z_k11_n05_058) ∩ D_k11_n05_058)+sheet 11 (shell (scaleRows 300000 z_k11_n05_059) ∩ D_k11_n05_059)+sheet 11 (shell (scaleRows 150000 z_k11_n05_060) ∩ D_k11_n05_060)+sheet 11 (shell (scaleRows 300000 z_k11_n05_061) ∩ D_k11_n05_061)+sheet 11 (shell (scaleRows 300000 z_k11_n05_062) ∩ D_k11_n05_062)+sheet 11 (shell (scaleRows 300000 z_k11_n05_063) ∩ D_k11_n05_063)+sheet 11 (shell (scaleRows 150000 z_k11_n05_064) ∩ D_k11_n05_064)+sheet 11 (shell (scaleRows 300000 z_k11_n05_065) ∩ D_k11_n05_065)+sheet 11 (shell (scaleRows 300000 z_k11_n05_066) ∩ D_k11_n05_066)+sheet 11 (shell (scaleRows 25000 z_k11_n05_067) ∩ D_k11_n05_067)+sheet 11 (shell (scaleRows 50000 z_k11_n05_068) ∩ D_k11_n05_068)+sheet 11 (shell (scaleRows 50000 z_k11_n05_069) ∩ D_k11_n05_069)+sheet 11 (shell (scaleRows 50000 z_k11_n05_070) ∩ D_k11_n05_070)+sheet 11 (shell (scaleRows 50000 z_k11_n05_071) ∩ D_k11_n05_071)+sheet 11 (shell (scaleRows 150000 z_k11_n05_072) ∩ D_k11_n05_072)+sheet 11 (shell (scaleRows 150000 z_k11_n05_073) ∩ D_k11_n05_073)+sheet 11 (shell (scaleRows 150000 z_k11_n05_074) ∩ D_k11_n05_074)+sheet 11 (shell (scaleRows 150000 z_k11_n05_075) ∩ D_k11_n05_075)+sheet 11 (shell (scaleRows 150000 z_k11_n05_076) ∩ D_k11_n05_076)+sheet 11 (shell (scaleRows 75000 z_k11_n05_077) ∩ D_k11_n05_077)+sheet 11 (shell (scaleRows 100000 z_k11_n05_078) ∩ D_k11_n05_078)+sheet 11 (shell (scaleRows 100000 z_k11_n05_079) ∩ D_k11_n05_079)+sheet 11 (shell (scaleRows 300000 z_k11_n05_080) ∩ D_k11_n05_080)+sheet 11 (shell (scaleRows 300000 z_k11_n05_081) ∩ D_k11_n05_081)+sheet 11 (shell (scaleRows 1500 z_k11_n05_082) ∩ D_k11_n05_082)) ≤ (rate 11 3:ℝ) / 10^14 := by
  calc
    _ ≤ ((109833:ℝ) / 10^14+(422255:ℝ) / 10^14+(814825260:ℝ) / 10^14+(197173993:ℝ) / 10^14+(196611986:ℝ) / 10^14+(199281217:ℝ) / 10^14+(189715775:ℝ) / 10^14+(5576669830:ℝ) / 10^14+(5598022880:ℝ) / 10^14+(4357986886:ℝ) / 10^14+(6320954203:ℝ) / 10^14+(84862252:ℝ) / 10^14+(84605379:ℝ) / 10^14+(84392405:ℝ) / 10^14+(81873750:ℝ) / 10^14+(81663823:ℝ) / 10^14+(79025130:ℝ) / 10^14+(1890005962:ℝ) / 10^14+(1885150629:ℝ) / 10^14+(1825056540:ℝ) / 10^14+(2427026966:ℝ) / 10^14+(2420879407:ℝ) / 10^14+(2417318474:ℝ) / 10^14+(2361717609:ℝ) / 10^14+(2363500380:ℝ) / 10^14+(2355303127:ℝ) / 10^14+(2299238129:ℝ) / 10^14+(1767981934:ℝ) / 10^14+(2284653494:ℝ) / 10^14+(44554395072:ℝ) / 10^14+(34538504182:ℝ) / 10^14+(26597625823:ℝ) / 10^14+(44954738494:ℝ) / 10^14+(34583195220:ℝ) / 10^14+(44672945364:ℝ) / 10^14+(14354869:ℝ) / 10^14+(13890004:ℝ) / 10^14+(13440390:ℝ) / 10^14+(14114069:ℝ) / 10^14+(320644825:ℝ) / 10^14+(310408220:ℝ) / 10^14+(326020620:ℝ) / 10^14+(411818752:ℝ) / 10^14+(402058055:ℝ) / 10^14+(400750482:ℝ) / 10^14+(391067392:ℝ) / 10^14+(300694302:ℝ) / 10^14+(309477701:ℝ) / 10^14+(316279462:ℝ) / 10^14+(388670385:ℝ) / 10^14+(408860843:ℝ) / 10^14+(5908179676:ℝ) / 10^14+(4542890208:ℝ) / 10^14+(4674994452:ℝ) / 10^14+(4778157824:ℝ) / 10^14+(5869877342:ℝ) / 10^14+(6176535647:ℝ) / 10^14+(7611667624:ℝ) / 10^14+(7586961522:ℝ) / 10^14+(7578112734:ℝ) / 10^14+(4544690286:ℝ) / 10^14+(6019620568:ℝ) / 10^14+(7978995442:ℝ) / 10^14+(131728814809:ℝ) / 10^14+(94085397344:ℝ) / 10^14+(124263063832:ℝ) / 10^14+(164501343098:ℝ) / 10^14+(1068373:ℝ) / 10^14+(24671854:ℝ) / 10^14+(23428939:ℝ) / 10^14+(23953446:ℝ) / 10^14+(22751024:ℝ) / 10^14+(353945448:ℝ) / 10^14+(361891571:ℝ) / 10^14+(343743004:ℝ) / 10^14+(344230189:ℝ) / 10^14+(335139508:ℝ) / 10^14+(326621170:ℝ) / 10^14+(3817078190:ℝ) / 10^14+(3716261250:ℝ) / 10^14+(3621846826:ℝ) / 10^14+(3531034830:ℝ) / 10^14+(30627601707:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k11_n05_000 hf hmeas_k11_n05_000 hasc_k11_n05_000 hgeom_k11_n05_000 hdet_k11_n05_000) (sheet_k11_n05_001 hf hmeas_k11_n05_001 hasc_k11_n05_001 hgeom_k11_n05_001 hdet_k11_n05_001)) (sheet_k11_n05_002 hf hmeas_k11_n05_002 hasc_k11_n05_002 hgeom_k11_n05_002 hdet_k11_n05_002)) (sheet_k11_n05_003 hf hmeas_k11_n05_003 hasc_k11_n05_003 hgeom_k11_n05_003 hdet_k11_n05_003)) (sheet_k11_n05_004 hf hmeas_k11_n05_004 hasc_k11_n05_004 hgeom_k11_n05_004 hdet_k11_n05_004)) (sheet_k11_n05_005 hf hmeas_k11_n05_005 hasc_k11_n05_005 hgeom_k11_n05_005 hdet_k11_n05_005)) (sheet_k11_n05_006 hf hmeas_k11_n05_006 hasc_k11_n05_006 hgeom_k11_n05_006 hdet_k11_n05_006)) (sheet_k11_n05_007 hf hmeas_k11_n05_007 hasc_k11_n05_007 hgeom_k11_n05_007 hdet_k11_n05_007)) (sheet_k11_n05_008 hf hmeas_k11_n05_008 hasc_k11_n05_008 hgeom_k11_n05_008 hdet_k11_n05_008)) (sheet_k11_n05_009 hf hmeas_k11_n05_009 hasc_k11_n05_009 hgeom_k11_n05_009 hdet_k11_n05_009)) (sheet_k11_n05_010 hf hmeas_k11_n05_010 hasc_k11_n05_010 hgeom_k11_n05_010 hdet_k11_n05_010)) (sheet_k11_n05_011 hf hmeas_k11_n05_011 hasc_k11_n05_011 hgeom_k11_n05_011 hdet_k11_n05_011)) (sheet_k11_n05_012 hf hmeas_k11_n05_012 hasc_k11_n05_012 hgeom_k11_n05_012 hdet_k11_n05_012)) (sheet_k11_n05_013 hf hmeas_k11_n05_013 hasc_k11_n05_013 hgeom_k11_n05_013 hdet_k11_n05_013)) (sheet_k11_n05_014 hf hmeas_k11_n05_014 hasc_k11_n05_014 hgeom_k11_n05_014 hdet_k11_n05_014)) (sheet_k11_n05_015 hf hmeas_k11_n05_015 hasc_k11_n05_015 hgeom_k11_n05_015 hdet_k11_n05_015)) (sheet_k11_n05_016 hf hmeas_k11_n05_016 hasc_k11_n05_016 hgeom_k11_n05_016 hdet_k11_n05_016)) (sheet_k11_n05_017 hf hmeas_k11_n05_017 hasc_k11_n05_017 hgeom_k11_n05_017 hdet_k11_n05_017)) (sheet_k11_n05_018 hf hmeas_k11_n05_018 hasc_k11_n05_018 hgeom_k11_n05_018 hdet_k11_n05_018)) (sheet_k11_n05_019 hf hmeas_k11_n05_019 hasc_k11_n05_019 hgeom_k11_n05_019 hdet_k11_n05_019)) (sheet_k11_n05_020 hf hmeas_k11_n05_020 hasc_k11_n05_020 hgeom_k11_n05_020 hdet_k11_n05_020)) (sheet_k11_n05_021 hf hmeas_k11_n05_021 hasc_k11_n05_021 hgeom_k11_n05_021 hdet_k11_n05_021)) (sheet_k11_n05_022 hf hmeas_k11_n05_022 hasc_k11_n05_022 hgeom_k11_n05_022 hdet_k11_n05_022)) (sheet_k11_n05_023 hf hmeas_k11_n05_023 hasc_k11_n05_023 hgeom_k11_n05_023 hdet_k11_n05_023)) (sheet_k11_n05_024 hf hmeas_k11_n05_024 hasc_k11_n05_024 hgeom_k11_n05_024 hdet_k11_n05_024)) (sheet_k11_n05_025 hf hmeas_k11_n05_025 hasc_k11_n05_025 hgeom_k11_n05_025 hdet_k11_n05_025)) (sheet_k11_n05_026 hf hmeas_k11_n05_026 hasc_k11_n05_026 hgeom_k11_n05_026 hdet_k11_n05_026)) (sheet_k11_n05_027 hf hmeas_k11_n05_027 hasc_k11_n05_027 hgeom_k11_n05_027 hdet_k11_n05_027)) (sheet_k11_n05_028 hf hmeas_k11_n05_028 hasc_k11_n05_028 hgeom_k11_n05_028 hdet_k11_n05_028)) (sheet_k11_n05_029 hf hmeas_k11_n05_029 hasc_k11_n05_029 hgeom_k11_n05_029 hdet_k11_n05_029)) (sheet_k11_n05_030 hf hmeas_k11_n05_030 hasc_k11_n05_030 hgeom_k11_n05_030 hdet_k11_n05_030)) (sheet_k11_n05_031 hf hmeas_k11_n05_031 hasc_k11_n05_031 hgeom_k11_n05_031 hdet_k11_n05_031)) (sheet_k11_n05_032 hf hmeas_k11_n05_032 hasc_k11_n05_032 hgeom_k11_n05_032 hdet_k11_n05_032)) (sheet_k11_n05_033 hf hmeas_k11_n05_033 hasc_k11_n05_033 hgeom_k11_n05_033 hdet_k11_n05_033)) (sheet_k11_n05_034 hf hmeas_k11_n05_034 hasc_k11_n05_034 hgeom_k11_n05_034 hdet_k11_n05_034)) (sheet_k11_n05_035 hf hmeas_k11_n05_035 hasc_k11_n05_035 hgeom_k11_n05_035 hdet_k11_n05_035)) (sheet_k11_n05_036 hf hmeas_k11_n05_036 hasc_k11_n05_036 hgeom_k11_n05_036 hdet_k11_n05_036)) (sheet_k11_n05_037 hf hmeas_k11_n05_037 hasc_k11_n05_037 hgeom_k11_n05_037 hdet_k11_n05_037)) (sheet_k11_n05_038 hf hmeas_k11_n05_038 hasc_k11_n05_038 hgeom_k11_n05_038 hdet_k11_n05_038)) (sheet_k11_n05_039 hf hmeas_k11_n05_039 hasc_k11_n05_039 hgeom_k11_n05_039 hdet_k11_n05_039)) (sheet_k11_n05_040 hf hmeas_k11_n05_040 hasc_k11_n05_040 hgeom_k11_n05_040 hdet_k11_n05_040)) (sheet_k11_n05_041 hf hmeas_k11_n05_041 hasc_k11_n05_041 hgeom_k11_n05_041 hdet_k11_n05_041)) (sheet_k11_n05_042 hf hmeas_k11_n05_042 hasc_k11_n05_042 hgeom_k11_n05_042 hdet_k11_n05_042)) (sheet_k11_n05_043 hf hmeas_k11_n05_043 hasc_k11_n05_043 hgeom_k11_n05_043 hdet_k11_n05_043)) (sheet_k11_n05_044 hf hmeas_k11_n05_044 hasc_k11_n05_044 hgeom_k11_n05_044 hdet_k11_n05_044)) (sheet_k11_n05_045 hf hmeas_k11_n05_045 hasc_k11_n05_045 hgeom_k11_n05_045 hdet_k11_n05_045)) (sheet_k11_n05_046 hf hmeas_k11_n05_046 hasc_k11_n05_046 hgeom_k11_n05_046 hdet_k11_n05_046)) (sheet_k11_n05_047 hf hmeas_k11_n05_047 hasc_k11_n05_047 hgeom_k11_n05_047 hdet_k11_n05_047)) (sheet_k11_n05_048 hf hmeas_k11_n05_048 hasc_k11_n05_048 hgeom_k11_n05_048 hdet_k11_n05_048)) (sheet_k11_n05_049 hf hmeas_k11_n05_049 hasc_k11_n05_049 hgeom_k11_n05_049 hdet_k11_n05_049)) (sheet_k11_n05_050 hf hmeas_k11_n05_050 hasc_k11_n05_050 hgeom_k11_n05_050 hdet_k11_n05_050)) (sheet_k11_n05_051 hf hmeas_k11_n05_051 hasc_k11_n05_051 hgeom_k11_n05_051 hdet_k11_n05_051)) (sheet_k11_n05_052 hf hmeas_k11_n05_052 hasc_k11_n05_052 hgeom_k11_n05_052 hdet_k11_n05_052)) (sheet_k11_n05_053 hf hmeas_k11_n05_053 hasc_k11_n05_053 hgeom_k11_n05_053 hdet_k11_n05_053)) (sheet_k11_n05_054 hf hmeas_k11_n05_054 hasc_k11_n05_054 hgeom_k11_n05_054 hdet_k11_n05_054)) (sheet_k11_n05_055 hf hmeas_k11_n05_055 hasc_k11_n05_055 hgeom_k11_n05_055 hdet_k11_n05_055)) (sheet_k11_n05_056 hf hmeas_k11_n05_056 hasc_k11_n05_056 hgeom_k11_n05_056 hdet_k11_n05_056)) (sheet_k11_n05_057 hf hmeas_k11_n05_057 hasc_k11_n05_057 hgeom_k11_n05_057 hdet_k11_n05_057)) (sheet_k11_n05_058 hf hmeas_k11_n05_058 hasc_k11_n05_058 hgeom_k11_n05_058 hdet_k11_n05_058)) (sheet_k11_n05_059 hf hmeas_k11_n05_059 hasc_k11_n05_059 hgeom_k11_n05_059 hdet_k11_n05_059)) (sheet_k11_n05_060 hf hmeas_k11_n05_060 hasc_k11_n05_060 hgeom_k11_n05_060 hdet_k11_n05_060)) (sheet_k11_n05_061 hf hmeas_k11_n05_061 hasc_k11_n05_061 hgeom_k11_n05_061 hdet_k11_n05_061)) (sheet_k11_n05_062 hf hmeas_k11_n05_062 hasc_k11_n05_062 hgeom_k11_n05_062 hdet_k11_n05_062)) (sheet_k11_n05_063 hf hmeas_k11_n05_063 hasc_k11_n05_063 hgeom_k11_n05_063 hdet_k11_n05_063)) (sheet_k11_n05_064 hf hmeas_k11_n05_064 hasc_k11_n05_064 hgeom_k11_n05_064 hdet_k11_n05_064)) (sheet_k11_n05_065 hf hmeas_k11_n05_065 hasc_k11_n05_065 hgeom_k11_n05_065 hdet_k11_n05_065)) (sheet_k11_n05_066 hf hmeas_k11_n05_066 hasc_k11_n05_066 hgeom_k11_n05_066 hdet_k11_n05_066)) (sheet_k11_n05_067 hf hmeas_k11_n05_067 hasc_k11_n05_067 hgeom_k11_n05_067 hdet_k11_n05_067)) (sheet_k11_n05_068 hf hmeas_k11_n05_068 hasc_k11_n05_068 hgeom_k11_n05_068 hdet_k11_n05_068)) (sheet_k11_n05_069 hf hmeas_k11_n05_069 hasc_k11_n05_069 hgeom_k11_n05_069 hdet_k11_n05_069)) (sheet_k11_n05_070 hf hmeas_k11_n05_070 hasc_k11_n05_070 hgeom_k11_n05_070 hdet_k11_n05_070)) (sheet_k11_n05_071 hf hmeas_k11_n05_071 hasc_k11_n05_071 hgeom_k11_n05_071 hdet_k11_n05_071)) (sheet_k11_n05_072 hf hmeas_k11_n05_072 hasc_k11_n05_072 hgeom_k11_n05_072 hdet_k11_n05_072)) (sheet_k11_n05_073 hf hmeas_k11_n05_073 hasc_k11_n05_073 hgeom_k11_n05_073 hdet_k11_n05_073)) (sheet_k11_n05_074 hf hmeas_k11_n05_074 hasc_k11_n05_074 hgeom_k11_n05_074 hdet_k11_n05_074)) (sheet_k11_n05_075 hf hmeas_k11_n05_075 hasc_k11_n05_075 hgeom_k11_n05_075 hdet_k11_n05_075)) (sheet_k11_n05_076 hf hmeas_k11_n05_076 hasc_k11_n05_076 hgeom_k11_n05_076 hdet_k11_n05_076)) (sheet_k11_n05_077 hf hmeas_k11_n05_077 hasc_k11_n05_077 hgeom_k11_n05_077 hdet_k11_n05_077)) (sheet_k11_n05_078 hf hmeas_k11_n05_078 hasc_k11_n05_078 hgeom_k11_n05_078 hdet_k11_n05_078)) (sheet_k11_n05_079 hf hmeas_k11_n05_079 hasc_k11_n05_079 hgeom_k11_n05_079 hdet_k11_n05_079)) (sheet_k11_n05_080 hf hmeas_k11_n05_080 hasc_k11_n05_080 hgeom_k11_n05_080 hdet_k11_n05_080)) (sheet_k11_n05_081 hf hmeas_k11_n05_081 hasc_k11_n05_081 hgeom_k11_n05_081 hdet_k11_n05_081)) (sheet_k11_n05_082 hf hmeas_k11_n05_082 hasc_k11_n05_082 hgeom_k11_n05_082 hdet_k11_n05_082)
    _ = _ := by rw [←units_k11_n05]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k11_n05

end
end PrimeGap37.ExtM

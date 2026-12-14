import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k17_n07_000 : intRows 7 := ![![4710090,4710090,4710090,4710090,4710090,4710090,13739460],![4319280,4710090,4710090,4710090,4710090,4710090,14130270],![4631928,4631928,4631928,4631928,4631928,4631928,14208432],![4514685,4514685,4710090,4710090,4710090,4710090,14130270],![4542600,4542600,4542600,4765920,4765920,4765920,14074440],![4579820,4579820,4579820,4579820,4840360,4840360,14000000],![4631928,4631928,4631928,4631928,4631928,4944576,13895784]]

def a_k17_n07_000 : digs 7 := ![-1613430000000000000,-1613430000000000000,-1613430000000000000,-1613430000000000000,-1613430000000000000,-1613430000000000000,-1613430000000000000]

def plan_k17_n07_000 : MidPlan 7 1 := (.node 0 1 .leaf .leaf)

theorem rows_k17_n07_000 : ∀ i, ∑ j, z_k17_n07_000 i j = 42000000 := by
  decide +kernel

theorem normalized_k17_n07_000 : normalized (scaleRows 42000000 z_k17_n07_000) :=
  normalized_of_rows (by decide) rows_k17_n07_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n07_000 : a_k17_n07_000 = fun i => ExtD.bitHeight 17 79229376588418761507939024895 6 0 42000000 (z_k17_n07_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n07_000 : wideNumer (10^18) plan_k17_n07_000 42000000 z_k17_n07_000 a_k17_n07_000 = some 4205388789163248810115941319081689473040000000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n07_000 : Chopped (scaleRows 42000000 z_k17_n07_000) (scaleVec 252000000000000000 (fun i => ExtD.bitHeight 17 79229376588418761507939024895 6 0 42000000 (z_k17_n07_000 i))) ((4205388789163248810115941319081689473040000000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 252000000000000000) := by
  rw [←height_k17_n07_000]
  exact run_wide (by decide) (by decide) evaluate_k17_n07_000

theorem price_k17_n07_000 (hdet : (fullMatrix (scaleRows 42000000 z_k17_n07_000)).det = (4560410919019412108280794215680000000000:ℤ) / (42000000^7:ℤ)) :
    jac (scaleRows 42000000 z_k17_n07_000) * (normVol 6 * ((4205388789163248810115941319081689473040000000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 252000000000000000)) ≤
      (45124354:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n07_000 hdet (by decide +kernel)

theorem sheet_k17_n07_000 (hf : FiniteKK 17 6) {D_k17_n07_000 : Set (cube 6)} (hmeas : MeasurableSet D_k17_n07_000)
    (hasc : D_k17_n07_000 ⊆ ascending 6) (hgeom : ∀ x ∈ D_k17_n07_000, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents7_0 ∧ ExtD.rankAt (zeta 17) (finish x) 6 ∧ readsCut 17 (finish x) (ExtD.rankFlag 7 0))
    (hdet : (fullMatrix (scaleRows 42000000 z_k17_n07_000)).det = (4560410919019412108280794215680000000000:ℤ) / (42000000^7:ℤ)) :
    sheet 17 (shell (scaleRows 42000000 z_k17_n07_000) ∩ D_k17_n07_000) ≤ (45124354:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n07_000 42000000 z_k17_n07_000 (fun i => ExtD.bitHeight 17 79229376588418761507939024895 6 0 42000000 (z_k17_n07_000 i)) = some 4205388789163248810115941319081689473040000000000000000000000000000 := by
    rw [←height_k17_n07_000]
    exact evaluate_k17_n07_000
  have htracks : tracks 17 D_k17_n07_000 (scaleRows 42000000 z_k17_n07_000) (scaleVec 252000000000000000 (fun i => ExtD.bitHeight 17 79229376588418761507939024895 6 0 42000000 (z_k17_n07_000 i))) := by
    exact ExtD.family7_tracks (k := 17) (T := 79229376588418761507939024895) (q := 6) (r := 0)
      (P := ExtD.parents7_0) (d := 42000000) (Z := z_k17_n07_000) (D := D_k17_n07_000)
      (by decide) (by decide) (by decide) ExtD.parents7_0_link
      (by decide) normalized_k17_n07_000 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 42000000) (e := 252000000000000000)
    (c := 4205388789163248810115941319081689473040000000000000000000000000000) (A := fun i => ExtD.bitHeight 17 79229376588418761507939024895 6 0 42000000 (z_k17_n07_000 i)) (Z := z_k17_n07_000) (D := D_k17_n07_000) (t := plan_k17_n07_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n07_000 htracks
  exact hp.trans (price_k17_n07_000 hdet)

#print axioms rows_k17_n07_000

#print axioms normalized_k17_n07_000

#print axioms height_k17_n07_000

#print axioms evaluate_k17_n07_000

#print axioms chopped_k17_n07_000

#print axioms price_k17_n07_000

#print axioms sheet_k17_n07_000

def z_k17_n07_001 : intRows 7 := ![![1439760,1570030,1570030,1570030,1570030,3140060,3140060],![1570030,1570030,1570030,1570030,1570030,3074925,3074925],![1514200,1514200,1588640,1588640,1588640,3102840,3102840],![1543976,1543976,1543976,1596084,1596084,3087952,3087952],![1543976,1543976,1543976,1543976,1648192,3087952,3087952],![1570030,1570030,1570030,1570030,1570030,3009790,3140060],![1543976,1543976,1543976,1543976,1543976,3087952,3192168]]

def a_k17_n07_001 : digs 7 := ![9870000000000000,9870000000000000,9870000000000000,9870000000000000,9870000000000000,9870000000000000,9870000000000000]

def plan_k17_n07_001 : MidPlan 7 1 := (.node 0 5 .leaf .leaf)

theorem rows_k17_n07_001 : ∀ i, ∑ j, z_k17_n07_001 i j = 14000000 := by
  decide +kernel

theorem normalized_k17_n07_001 : normalized (scaleRows 14000000 z_k17_n07_001) :=
  normalized_of_rows (by decide) rows_k17_n07_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n07_001 : a_k17_n07_001 = fun i => ExtD.bitHeight 17 79565563775180979851117985791 5 0 14000000 (z_k17_n07_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n07_001 : wideNumer (10^18) plan_k17_n07_001 14000000 z_k17_n07_001 a_k17_n07_001 = some 116817261183144900095635880855076643200000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n07_001 : Chopped (scaleRows 14000000 z_k17_n07_001) (scaleVec 84000000000000000 (fun i => ExtD.bitHeight 17 79565563775180979851117985791 5 0 14000000 (z_k17_n07_001 i))) ((116817261183144900095635880855076643200000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 84000000000000000) := by
  rw [←height_k17_n07_001]
  exact run_wide (by decide) (by decide) evaluate_k17_n07_001

theorem price_k17_n07_001 (hdet : (fullMatrix (scaleRows 14000000 z_k17_n07_001)).det = (1251141541569111689514621184000000000:ℤ) / (14000000^7:ℤ)) :
    jac (scaleRows 14000000 z_k17_n07_001) * (normVol 6 * ((116817261183144900095635880855076643200000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 84000000000000000)) ≤
      (6769:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n07_001 hdet (by decide +kernel)

theorem sheet_k17_n07_001 (hf : FiniteKK 17 6) {D_k17_n07_001 : Set (cube 6)} (hmeas : MeasurableSet D_k17_n07_001)
    (hasc : D_k17_n07_001 ⊆ ascending 6) (hgeom : ∀ x ∈ D_k17_n07_001, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents7_1 ∧ ExtD.rankAt (zeta 17) (finish x) 5 ∧ readsCut 17 (finish x) (ExtD.rankFlag 7 0))
    (hdet : (fullMatrix (scaleRows 14000000 z_k17_n07_001)).det = (1251141541569111689514621184000000000:ℤ) / (14000000^7:ℤ)) :
    sheet 17 (shell (scaleRows 14000000 z_k17_n07_001) ∩ D_k17_n07_001) ≤ (6769:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n07_001 14000000 z_k17_n07_001 (fun i => ExtD.bitHeight 17 79565563775180979851117985791 5 0 14000000 (z_k17_n07_001 i)) = some 116817261183144900095635880855076643200000000000000000000000000 := by
    rw [←height_k17_n07_001]
    exact evaluate_k17_n07_001
  have htracks : tracks 17 D_k17_n07_001 (scaleRows 14000000 z_k17_n07_001) (scaleVec 84000000000000000 (fun i => ExtD.bitHeight 17 79565563775180979851117985791 5 0 14000000 (z_k17_n07_001 i))) := by
    exact ExtD.family7_tracks (k := 17) (T := 79565563775180979851117985791) (q := 5) (r := 0)
      (P := ExtD.parents7_1) (d := 14000000) (Z := z_k17_n07_001) (D := D_k17_n07_001)
      (by decide) (by decide) (by decide) ExtD.parents7_1_link
      (by decide) normalized_k17_n07_001 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 14000000) (e := 84000000000000000)
    (c := 116817261183144900095635880855076643200000000000000000000000000) (A := fun i => ExtD.bitHeight 17 79565563775180979851117985791 5 0 14000000 (z_k17_n07_001 i)) (Z := z_k17_n07_001) (D := D_k17_n07_001) (t := plan_k17_n07_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n07_001 htracks
  exact hp.trans (price_k17_n07_001 hdet)

#print axioms rows_k17_n07_001

#print axioms normalized_k17_n07_001

#print axioms height_k17_n07_001

#print axioms evaluate_k17_n07_001

#print axioms chopped_k17_n07_001

#print axioms price_k17_n07_001

#print axioms sheet_k17_n07_001

def z_k17_n07_002 : intRows 7 := ![![4319280,4710090,4710090,4710090,4710090,9420180,9420180],![4710090,4710090,4710090,4710090,4710090,9224775,9224775],![4542600,4542600,4765920,4765920,4765920,9308520,9308520],![4631928,4631928,4631928,4788252,4788252,9263856,9263856],![4631928,4631928,4631928,4631928,4944576,9263856,9263856],![4579820,4579820,4579820,4579820,4840360,9420180,9420180],![4631928,4631928,4631928,4631928,4631928,9263856,9576504]]

def a_k17_n07_002 : digs 7 := ![29610000000000000,29610000000000000,29610000000000000,29610000000000000,29610000000000000,29610000000000000,29610000000000000]

def plan_k17_n07_002 : MidPlan 7 1 := (.node 0 1 .leaf .leaf)

theorem rows_k17_n07_002 : ∀ i, ∑ j, z_k17_n07_002 i j = 42000000 := by
  decide +kernel

theorem normalized_k17_n07_002 : normalized (scaleRows 42000000 z_k17_n07_002) :=
  normalized_of_rows (by decide) rows_k17_n07_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n07_002 : a_k17_n07_002 = fun i => ExtD.bitHeight 17 79565563775180979851117985791 5 0 42000000 (z_k17_n07_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n07_002 : wideNumer (10^18) plan_k17_n07_002 42000000 z_k17_n07_002 a_k17_n07_002 = some 1057786124947215238156392678825132336000000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n07_002 : Chopped (scaleRows 42000000 z_k17_n07_002) (scaleVec 252000000000000000 (fun i => ExtD.bitHeight 17 79565563775180979851117985791 5 0 42000000 (z_k17_n07_002 i))) ((1057786124947215238156392678825132336000000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 252000000000000000) := by
  rw [←height_k17_n07_002]
  exact run_wide (by decide) (by decide) evaluate_k17_n07_002

theorem price_k17_n07_002 (hdet : (fullMatrix (scaleRows 42000000 z_k17_n07_002)).det = (-1824164367607764843312317686272000000000:ℤ) / (42000000^7:ℤ)) :
    jac (scaleRows 42000000 z_k17_n07_002) * (normVol 6 * ((1057786124947215238156392678825132336000000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 252000000000000000)) ≤
      (4541:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n07_002 hdet (by decide +kernel)

theorem sheet_k17_n07_002 (hf : FiniteKK 17 6) {D_k17_n07_002 : Set (cube 6)} (hmeas : MeasurableSet D_k17_n07_002)
    (hasc : D_k17_n07_002 ⊆ ascending 6) (hgeom : ∀ x ∈ D_k17_n07_002, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents7_1 ∧ ExtD.rankAt (zeta 17) (finish x) 5 ∧ readsCut 17 (finish x) (ExtD.rankFlag 7 0))
    (hdet : (fullMatrix (scaleRows 42000000 z_k17_n07_002)).det = (-1824164367607764843312317686272000000000:ℤ) / (42000000^7:ℤ)) :
    sheet 17 (shell (scaleRows 42000000 z_k17_n07_002) ∩ D_k17_n07_002) ≤ (4541:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n07_002 42000000 z_k17_n07_002 (fun i => ExtD.bitHeight 17 79565563775180979851117985791 5 0 42000000 (z_k17_n07_002 i)) = some 1057786124947215238156392678825132336000000000000000000000000000 := by
    rw [←height_k17_n07_002]
    exact evaluate_k17_n07_002
  have htracks : tracks 17 D_k17_n07_002 (scaleRows 42000000 z_k17_n07_002) (scaleVec 252000000000000000 (fun i => ExtD.bitHeight 17 79565563775180979851117985791 5 0 42000000 (z_k17_n07_002 i))) := by
    exact ExtD.family7_tracks (k := 17) (T := 79565563775180979851117985791) (q := 5) (r := 0)
      (P := ExtD.parents7_1) (d := 42000000) (Z := z_k17_n07_002) (D := D_k17_n07_002)
      (by decide) (by decide) (by decide) ExtD.parents7_1_link
      (by decide) normalized_k17_n07_002 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 42000000) (e := 252000000000000000)
    (c := 1057786124947215238156392678825132336000000000000000000000000000) (A := fun i => ExtD.bitHeight 17 79565563775180979851117985791 5 0 42000000 (z_k17_n07_002 i)) (Z := z_k17_n07_002) (D := D_k17_n07_002) (t := plan_k17_n07_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n07_002 htracks
  exact hp.trans (price_k17_n07_002 hdet)

#print axioms rows_k17_n07_002

#print axioms normalized_k17_n07_002

#print axioms height_k17_n07_002

#print axioms evaluate_k17_n07_002

#print axioms chopped_k17_n07_002

#print axioms price_k17_n07_002

#print axioms sheet_k17_n07_002

def z_k17_n07_003 : intRows 7 := ![![4319280,4710090,4710090,4710090,4710090,9420180,9420180],![4710090,4710090,4710090,4710090,4710090,9224775,9224775],![4542600,4542600,4765920,4765920,4765920,9308520,9308520],![4631928,4631928,4631928,4788252,4788252,9263856,9263856],![4579820,4579820,4579820,4710090,4710090,9420180,9420180],![4579820,4579820,4579820,4579820,4840360,9420180,9420180],![4631928,4631928,4631928,4631928,4631928,9263856,9576504]]

def a_k17_n07_003 : digs 7 := ![29610000000000000,29610000000000000,29610000000000000,29610000000000000,29610000000000000,29610000000000000,29610000000000000]

def plan_k17_n07_003 : MidPlan 7 1 := (.node 0 1 .leaf .leaf)

theorem rows_k17_n07_003 : ∀ i, ∑ j, z_k17_n07_003 i j = 42000000 := by
  decide +kernel

theorem normalized_k17_n07_003 : normalized (scaleRows 42000000 z_k17_n07_003) :=
  normalized_of_rows (by decide) rows_k17_n07_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n07_003 : a_k17_n07_003 = fun i => ExtD.bitHeight 17 79565563775180979851117985791 5 0 42000000 (z_k17_n07_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n07_003 : wideNumer (10^18) plan_k17_n07_003 42000000 z_k17_n07_003 a_k17_n07_003 = some 1062681401341604206825027208540329046400000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n07_003 : Chopped (scaleRows 42000000 z_k17_n07_003) (scaleVec 252000000000000000 (fun i => ExtD.bitHeight 17 79565563775180979851117985791 5 0 42000000 (z_k17_n07_003 i))) ((1062681401341604206825027208540329046400000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 252000000000000000) := by
  rw [←height_k17_n07_003]
  exact run_wide (by decide) (by decide) evaluate_k17_n07_003

theorem price_k17_n07_003 (hdet : (fullMatrix (scaleRows 42000000 z_k17_n07_003)).det = (1520136973006470702760264738560000000000:ℤ) / (42000000^7:ℤ)) :
    jac (scaleRows 42000000 z_k17_n07_003) * (normVol 6 * ((1062681401341604206825027208540329046400000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 252000000000000000)) ≤
      (3801:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n07_003 hdet (by decide +kernel)

theorem sheet_k17_n07_003 (hf : FiniteKK 17 6) {D_k17_n07_003 : Set (cube 6)} (hmeas : MeasurableSet D_k17_n07_003)
    (hasc : D_k17_n07_003 ⊆ ascending 6) (hgeom : ∀ x ∈ D_k17_n07_003, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents7_1 ∧ ExtD.rankAt (zeta 17) (finish x) 5 ∧ readsCut 17 (finish x) (ExtD.rankFlag 7 0))
    (hdet : (fullMatrix (scaleRows 42000000 z_k17_n07_003)).det = (1520136973006470702760264738560000000000:ℤ) / (42000000^7:ℤ)) :
    sheet 17 (shell (scaleRows 42000000 z_k17_n07_003) ∩ D_k17_n07_003) ≤ (3801:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n07_003 42000000 z_k17_n07_003 (fun i => ExtD.bitHeight 17 79565563775180979851117985791 5 0 42000000 (z_k17_n07_003 i)) = some 1062681401341604206825027208540329046400000000000000000000000000 := by
    rw [←height_k17_n07_003]
    exact evaluate_k17_n07_003
  have htracks : tracks 17 D_k17_n07_003 (scaleRows 42000000 z_k17_n07_003) (scaleVec 252000000000000000 (fun i => ExtD.bitHeight 17 79565563775180979851117985791 5 0 42000000 (z_k17_n07_003 i))) := by
    exact ExtD.family7_tracks (k := 17) (T := 79565563775180979851117985791) (q := 5) (r := 0)
      (P := ExtD.parents7_1) (d := 42000000) (Z := z_k17_n07_003) (D := D_k17_n07_003)
      (by decide) (by decide) (by decide) ExtD.parents7_1_link
      (by decide) normalized_k17_n07_003 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 42000000) (e := 252000000000000000)
    (c := 1062681401341604206825027208540329046400000000000000000000000000) (A := fun i => ExtD.bitHeight 17 79565563775180979851117985791 5 0 42000000 (z_k17_n07_003 i)) (Z := z_k17_n07_003) (D := D_k17_n07_003) (t := plan_k17_n07_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n07_003 htracks
  exact hp.trans (price_k17_n07_003 hdet)

#print axioms rows_k17_n07_003

#print axioms normalized_k17_n07_003

#print axioms height_k17_n07_003

#print axioms evaluate_k17_n07_003

#print axioms chopped_k17_n07_003

#print axioms price_k17_n07_003

#print axioms sheet_k17_n07_003

def z_k17_n07_004 : intRows 7 := ![![4319280,4710090,4710090,4710090,4710090,9420180,9420180],![4710090,4710090,4710090,4710090,4710090,9224775,9224775],![4542600,4542600,4765920,4765920,4765920,9308520,9308520],![4514685,4514685,4710090,4710090,4710090,9420180,9420180],![4579820,4579820,4579820,4710090,4710090,9420180,9420180],![4579820,4579820,4579820,4579820,4840360,9420180,9420180],![4631928,4631928,4631928,4631928,4631928,9263856,9576504]]

def a_k17_n07_004 : digs 7 := ![29610000000000000,29610000000000000,29610000000000000,29610000000000000,29610000000000000,29610000000000000,29610000000000000]

def plan_k17_n07_004 : MidPlan 7 1 := (.node 0 1 .leaf .leaf)

theorem rows_k17_n07_004 : ∀ i, ∑ j, z_k17_n07_004 i j = 42000000 := by
  decide +kernel

theorem normalized_k17_n07_004 : normalized (scaleRows 42000000 z_k17_n07_004) :=
  normalized_of_rows (by decide) rows_k17_n07_004

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n07_004 : a_k17_n07_004 = fun i => ExtD.bitHeight 17 79565563775180979851117985791 5 0 42000000 (z_k17_n07_004 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n07_004 : wideNumer (10^18) plan_k17_n07_004 42000000 z_k17_n07_004 a_k17_n07_004 = some 1067828067213944065084829114493554908800000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n07_004 : Chopped (scaleRows 42000000 z_k17_n07_004) (scaleVec 252000000000000000 (fun i => ExtD.bitHeight 17 79565563775180979851117985791 5 0 42000000 (z_k17_n07_004 i))) ((1067828067213944065084829114493554908800000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 252000000000000000) := by
  rw [←height_k17_n07_004]
  exact run_wide (by decide) (by decide) evaluate_k17_n07_004

theorem price_k17_n07_004 (hdet : (fullMatrix (scaleRows 42000000 z_k17_n07_004)).det = (-950085608129044189225165461600000000000:ℤ) / (42000000^7:ℤ)) :
    jac (scaleRows 42000000 z_k17_n07_004) * (normVol 6 * ((1067828067213944065084829114493554908800000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 252000000000000000)) ≤
      (2388:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n07_004 hdet (by decide +kernel)

theorem sheet_k17_n07_004 (hf : FiniteKK 17 6) {D_k17_n07_004 : Set (cube 6)} (hmeas : MeasurableSet D_k17_n07_004)
    (hasc : D_k17_n07_004 ⊆ ascending 6) (hgeom : ∀ x ∈ D_k17_n07_004, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents7_1 ∧ ExtD.rankAt (zeta 17) (finish x) 5 ∧ readsCut 17 (finish x) (ExtD.rankFlag 7 0))
    (hdet : (fullMatrix (scaleRows 42000000 z_k17_n07_004)).det = (-950085608129044189225165461600000000000:ℤ) / (42000000^7:ℤ)) :
    sheet 17 (shell (scaleRows 42000000 z_k17_n07_004) ∩ D_k17_n07_004) ≤ (2388:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n07_004 42000000 z_k17_n07_004 (fun i => ExtD.bitHeight 17 79565563775180979851117985791 5 0 42000000 (z_k17_n07_004 i)) = some 1067828067213944065084829114493554908800000000000000000000000000 := by
    rw [←height_k17_n07_004]
    exact evaluate_k17_n07_004
  have htracks : tracks 17 D_k17_n07_004 (scaleRows 42000000 z_k17_n07_004) (scaleVec 252000000000000000 (fun i => ExtD.bitHeight 17 79565563775180979851117985791 5 0 42000000 (z_k17_n07_004 i))) := by
    exact ExtD.family7_tracks (k := 17) (T := 79565563775180979851117985791) (q := 5) (r := 0)
      (P := ExtD.parents7_1) (d := 42000000) (Z := z_k17_n07_004) (D := D_k17_n07_004)
      (by decide) (by decide) (by decide) ExtD.parents7_1_link
      (by decide) normalized_k17_n07_004 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 42000000) (e := 252000000000000000)
    (c := 1067828067213944065084829114493554908800000000000000000000000000) (A := fun i => ExtD.bitHeight 17 79565563775180979851117985791 5 0 42000000 (z_k17_n07_004 i)) (Z := z_k17_n07_004) (D := D_k17_n07_004) (t := plan_k17_n07_004)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n07_004 htracks
  exact hp.trans (price_k17_n07_004 hdet)

#print axioms rows_k17_n07_004

#print axioms normalized_k17_n07_004

#print axioms height_k17_n07_004

#print axioms evaluate_k17_n07_004

#print axioms chopped_k17_n07_004

#print axioms price_k17_n07_004

#print axioms sheet_k17_n07_004

def z_k17_n07_005 : intRows 7 := ![![617040,672870,672870,672870,672870,1345740,1345740],![672870,672870,672870,672870,672870,1317825,1317825],![661704,661704,661704,661704,661704,1345740,1345740],![644955,644955,672870,672870,672870,1345740,1345740],![654260,654260,654260,672870,672870,1345740,1345740],![654260,654260,654260,654260,691480,1345740,1345740],![661704,661704,661704,661704,661704,1323408,1368072]]

def a_k17_n07_005 : digs 7 := ![4230000000000000,4230000000000000,4230000000000000,4230000000000000,4230000000000000,4230000000000000,4230000000000000]

def plan_k17_n07_005 : MidPlan 7 1 := (.node 0 1 .leaf .leaf)

theorem rows_k17_n07_005 : ∀ i, ∑ j, z_k17_n07_005 i j = 6000000 := by
  decide +kernel

theorem normalized_k17_n07_005 : normalized (scaleRows 6000000 z_k17_n07_005) :=
  normalized_of_rows (by decide) rows_k17_n07_005

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n07_005 : a_k17_n07_005 = fun i => ExtD.bitHeight 17 79565563775180979851117985791 5 0 6000000 (z_k17_n07_005 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n07_005 : wideNumer (10^18) plan_k17_n07_005 6000000 z_k17_n07_005 a_k17_n07_005 = some 21863047449584547238663530951963062400000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n07_005 : Chopped (scaleRows 6000000 z_k17_n07_005) (scaleVec 36000000000000000 (fun i => ExtD.bitHeight 17 79565563775180979851117985791 5 0 6000000 (z_k17_n07_005 i))) ((21863047449584547238663530951963062400000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 36000000000000000) := by
  rw [←height_k17_n07_005]
  exact run_wide (by decide) (by decide) evaluate_k17_n07_005

theorem price_k17_n07_005 (hdet : (fullMatrix (scaleRows 6000000 z_k17_n07_005)).det = (1615118884357783218259680000000000:ℤ) / (6000000^7:ℤ)) :
    jac (scaleRows 6000000 z_k17_n07_005) * (normVol 6 * ((21863047449584547238663530951963062400000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 36000000000000000)) ≤
      (3353:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n07_005 hdet (by decide +kernel)

theorem sheet_k17_n07_005 (hf : FiniteKK 17 6) {D_k17_n07_005 : Set (cube 6)} (hmeas : MeasurableSet D_k17_n07_005)
    (hasc : D_k17_n07_005 ⊆ ascending 6) (hgeom : ∀ x ∈ D_k17_n07_005, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents7_1 ∧ ExtD.rankAt (zeta 17) (finish x) 5 ∧ readsCut 17 (finish x) (ExtD.rankFlag 7 0))
    (hdet : (fullMatrix (scaleRows 6000000 z_k17_n07_005)).det = (1615118884357783218259680000000000:ℤ) / (6000000^7:ℤ)) :
    sheet 17 (shell (scaleRows 6000000 z_k17_n07_005) ∩ D_k17_n07_005) ≤ (3353:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n07_005 6000000 z_k17_n07_005 (fun i => ExtD.bitHeight 17 79565563775180979851117985791 5 0 6000000 (z_k17_n07_005 i)) = some 21863047449584547238663530951963062400000000000000000000000000 := by
    rw [←height_k17_n07_005]
    exact evaluate_k17_n07_005
  have htracks : tracks 17 D_k17_n07_005 (scaleRows 6000000 z_k17_n07_005) (scaleVec 36000000000000000 (fun i => ExtD.bitHeight 17 79565563775180979851117985791 5 0 6000000 (z_k17_n07_005 i))) := by
    exact ExtD.family7_tracks (k := 17) (T := 79565563775180979851117985791) (q := 5) (r := 0)
      (P := ExtD.parents7_1) (d := 6000000) (Z := z_k17_n07_005) (D := D_k17_n07_005)
      (by decide) (by decide) (by decide) ExtD.parents7_1_link
      (by decide) normalized_k17_n07_005 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 6000000) (e := 36000000000000000)
    (c := 21863047449584547238663530951963062400000000000000000000000000) (A := fun i => ExtD.bitHeight 17 79565563775180979851117985791 5 0 6000000 (z_k17_n07_005 i)) (Z := z_k17_n07_005) (D := D_k17_n07_005) (t := plan_k17_n07_005)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n07_005 htracks
  exact hp.trans (price_k17_n07_005 hdet)

#print axioms rows_k17_n07_005

#print axioms normalized_k17_n07_005

#print axioms height_k17_n07_005

#print axioms evaluate_k17_n07_005

#print axioms chopped_k17_n07_005

#print axioms price_k17_n07_005

#print axioms sheet_k17_n07_005

def z_k17_n07_006 : intRows 7 := ![![27571,27571,27571,27571,27571,27571,34574],![27620,27620,27620,27620,27620,27620,34280],![27130,27718,27718,27718,27718,27718,34280],![27424,27424,27718,27718,27718,27718,34280],![27522,27522,27522,27718,27718,27718,34280],![27571,27571,27571,27571,27718,27718,34280],![27571,27571,27571,27571,27571,27865,34280]]

def a_k17_n07_006 : digs 7 := ![4794000000000000,4794000000000000,4794000000000000,4794000000000000,4794000000000000,4794000000000000,4794000000000000]

def plan_k17_n07_006 : MidPlan 7 1 := (.node 0 2 .leaf .leaf)

theorem rows_k17_n07_006 : ∀ i, ∑ j, z_k17_n07_006 i j = 200000 := by
  decide +kernel

theorem normalized_k17_n07_006 : normalized (scaleRows 200000 z_k17_n07_006) :=
  normalized_of_rows (by decide) rows_k17_n07_006

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n07_006 : a_k17_n07_006 = fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 6 0 200000 (z_k17_n07_006 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n07_006 : wideNumer (10^18) plan_k17_n07_006 200000 z_k17_n07_006 a_k17_n07_006 = some 19491004438811059549850782958403709056000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n07_006 : Chopped (scaleRows 200000 z_k17_n07_006) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 6 0 200000 (z_k17_n07_006 i))) ((19491004438811059549850782958403709056000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 1200000000000000) := by
  rw [←height_k17_n07_006]
  exact run_wide (by decide) (by decide) evaluate_k17_n07_006

theorem price_k17_n07_006 (hdet : (fullMatrix (scaleRows 200000 z_k17_n07_006)).det = (14350646569996800000:ℤ) / (200000^7:ℤ)) :
    jac (scaleRows 200000 z_k17_n07_006) * (normVol 6 * ((19491004438811059549850782958403709056000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 1200000000000000)) ≤
      (523:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n07_006 hdet (by decide +kernel)

theorem sheet_k17_n07_006 (hf : FiniteKK 17 6) {D_k17_n07_006 : Set (cube 6)} (hmeas : MeasurableSet D_k17_n07_006)
    (hasc : D_k17_n07_006 ⊆ ascending 6) (hgeom : ∀ x ∈ D_k17_n07_006, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents7_2 ∧ ExtD.rankAt (zeta 17) (finish x) 6 ∧ readsCut 17 (finish x) (ExtD.rankFlag 7 0))
    (hdet : (fullMatrix (scaleRows 200000 z_k17_n07_006)).det = (14350646569996800000:ℤ) / (200000^7:ℤ)) :
    sheet 17 (shell (scaleRows 200000 z_k17_n07_006) ∩ D_k17_n07_006) ≤ (523:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n07_006 200000 z_k17_n07_006 (fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 6 0 200000 (z_k17_n07_006 i)) = some 19491004438811059549850782958403709056000000000000000000000000 := by
    rw [←height_k17_n07_006]
    exact evaluate_k17_n07_006
  have htracks : tracks 17 D_k17_n07_006 (scaleRows 200000 z_k17_n07_006) (scaleVec 1200000000000000 (fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 6 0 200000 (z_k17_n07_006 i))) := by
    exact ExtD.family7_tracks (k := 17) (T := 5214401853277568295361350912147455) (q := 6) (r := 0)
      (P := ExtD.parents7_2) (d := 200000) (Z := z_k17_n07_006) (D := D_k17_n07_006)
      (by decide) (by decide) (by decide) ExtD.parents7_2_link
      (by decide) normalized_k17_n07_006 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 200000) (e := 1200000000000000)
    (c := 19491004438811059549850782958403709056000000000000000000000000) (A := fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 6 0 200000 (z_k17_n07_006 i)) (Z := z_k17_n07_006) (D := D_k17_n07_006) (t := plan_k17_n07_006)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n07_006 htracks
  exact hp.trans (price_k17_n07_006 hdet)

#print axioms rows_k17_n07_006

#print axioms normalized_k17_n07_006

#print axioms height_k17_n07_006

#print axioms evaluate_k17_n07_006

#print axioms chopped_k17_n07_006

#print axioms price_k17_n07_006

#print axioms sheet_k17_n07_006

def z_k17_n07_007 : intRows 7 := ![![3600000,3600000,3600000,3600000,3600000,3600000,3600000],![2591568,3768072,3768072,3768072,3768072,3768072,3768072],![3179820,3179820,3768072,3768072,3768072,3768072,3768072],![3375904,3375904,3375904,3768072,3768072,3768072,3768072],![3473946,3473946,3473946,3473946,3768072,3768072,3768072],![3473946,3473946,3473946,3473946,3473946,3915135,3915135],![3473946,3473946,3473946,3473946,3473946,3510990,4319280]]

def a_k17_n07_007 : digs 7 := ![604044000000000000,604044000000000000,604044000000000000,604044000000000000,604044000000000000,604044000000000000,604044000000000000]

def plan_k17_n07_007 : MidPlan 7 1 := (.node 1 6 .leaf .leaf)

theorem rows_k17_n07_007 : ∀ i, ∑ j, z_k17_n07_007 i j = 25200000 := by
  decide +kernel

theorem normalized_k17_n07_007 : normalized (scaleRows 25200000 z_k17_n07_007) :=
  normalized_of_rows (by decide) rows_k17_n07_007

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n07_007 : a_k17_n07_007 = fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 25200000 (z_k17_n07_007 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n07_007 : wideNumer (10^18) plan_k17_n07_007 25200000 z_k17_n07_007 a_k17_n07_007 = some 307514656386070499860950491941128947232768000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n07_007 : Chopped (scaleRows 25200000 z_k17_n07_007) (scaleVec 151200000000000000 (fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 25200000 (z_k17_n07_007 i))) ((307514656386070499860950491941128947232768000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 151200000000000000) := by
  rw [←height_k17_n07_007]
  exact run_wide (by decide) (by decide) evaluate_k17_n07_007

theorem price_k17_n07_007 (hdet : (fullMatrix (scaleRows 25200000 z_k17_n07_007)).det = (102484166409656194728675318665877504000000:ℤ) / (25200000^7:ℤ)) :
    jac (scaleRows 25200000 z_k17_n07_007) * (normVol 6 * ((307514656386070499860950491941128947232768000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 151200000000000000)) ≤
      (7358041022:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n07_007 hdet (by decide +kernel)

theorem sheet_k17_n07_007 (hf : FiniteKK 17 6) {D_k17_n07_007 : Set (cube 6)} (hmeas : MeasurableSet D_k17_n07_007)
    (hasc : D_k17_n07_007 ⊆ ascending 6) (hgeom : ∀ x ∈ D_k17_n07_007, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents7_2 ∧ ExtD.rankAt (zeta 17) (finish x) 7 ∧ readsCut 17 (finish x) (ExtD.rankFlag 7 0))
    (hdet : (fullMatrix (scaleRows 25200000 z_k17_n07_007)).det = (102484166409656194728675318665877504000000:ℤ) / (25200000^7:ℤ)) :
    sheet 17 (shell (scaleRows 25200000 z_k17_n07_007) ∩ D_k17_n07_007) ≤ (7358041022:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n07_007 25200000 z_k17_n07_007 (fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 25200000 (z_k17_n07_007 i)) = some 307514656386070499860950491941128947232768000000000000000000000000 := by
    rw [←height_k17_n07_007]
    exact evaluate_k17_n07_007
  have htracks : tracks 17 D_k17_n07_007 (scaleRows 25200000 z_k17_n07_007) (scaleVec 151200000000000000 (fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 25200000 (z_k17_n07_007 i))) := by
    exact ExtD.family7_tracks (k := 17) (T := 5214401853277568295361350912147455) (q := 7) (r := 0)
      (P := ExtD.parents7_2) (d := 25200000) (Z := z_k17_n07_007) (D := D_k17_n07_007)
      (by decide) (by decide) (by decide) ExtD.parents7_2_link
      (by decide) normalized_k17_n07_007 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 25200000) (e := 151200000000000000)
    (c := 307514656386070499860950491941128947232768000000000000000000000000) (A := fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 25200000 (z_k17_n07_007 i)) (Z := z_k17_n07_007) (D := D_k17_n07_007) (t := plan_k17_n07_007)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n07_007 htracks
  exact hp.trans (price_k17_n07_007 hdet)

#print axioms rows_k17_n07_007

#print axioms normalized_k17_n07_007

#print axioms height_k17_n07_007

#print axioms evaluate_k17_n07_007

#print axioms chopped_k17_n07_007

#print axioms price_k17_n07_007

#print axioms sheet_k17_n07_007

def z_k17_n07_008 : intRows 7 := ![![1800000,1800000,1800000,1800000,1800000,1800000,1800000],![1295784,1884036,1884036,1884036,1884036,1884036,1884036],![1589910,1589910,1884036,1884036,1884036,1884036,1884036],![1687952,1687952,1687952,1884036,1884036,1884036,1884036],![1736973,1736973,1736973,1736973,1884036,1884036,1884036],![1736973,1736973,1736973,1736973,1746234,1746234,2159640],![1736973,1736973,1736973,1736973,1736973,1755495,2159640]]

def a_k17_n07_008 : digs 7 := ![302022000000000000,302022000000000000,302022000000000000,302022000000000000,302022000000000000,302022000000000000,302022000000000000]

def plan_k17_n07_008 : MidPlan 7 1 := (.node 1 6 .leaf .leaf)

theorem rows_k17_n07_008 : ∀ i, ∑ j, z_k17_n07_008 i j = 12600000 := by
  decide +kernel

theorem normalized_k17_n07_008 : normalized (scaleRows 12600000 z_k17_n07_008) :=
  normalized_of_rows (by decide) rows_k17_n07_008

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n07_008 : a_k17_n07_008 = fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 12600000 (z_k17_n07_008 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n07_008 : wideNumer (10^18) plan_k17_n07_008 12600000 z_k17_n07_008 a_k17_n07_008 = some 76996078194793526568429971561287298009856000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n07_008 : Chopped (scaleRows 12600000 z_k17_n07_008) (scaleVec 75600000000000000 (fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 12600000 (z_k17_n07_008 i))) ((76996078194793526568429971561287298009856000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 75600000000000000) := by
  rw [←height_k17_n07_008]
  exact run_wide (by decide) (by decide) evaluate_k17_n07_008

theorem price_k17_n07_008 (hdet : (fullMatrix (scaleRows 12600000 z_k17_n07_008)).det = (-68766919244472069468005537599718400000:ℤ) / (12600000^7:ℤ)) :
    jac (scaleRows 12600000 z_k17_n07_008) * (normVol 6 * ((76996078194793526568429971561287298009856000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 75600000000000000)) ≤
      (632933011:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n07_008 hdet (by decide +kernel)

theorem sheet_k17_n07_008 (hf : FiniteKK 17 6) {D_k17_n07_008 : Set (cube 6)} (hmeas : MeasurableSet D_k17_n07_008)
    (hasc : D_k17_n07_008 ⊆ ascending 6) (hgeom : ∀ x ∈ D_k17_n07_008, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents7_2 ∧ ExtD.rankAt (zeta 17) (finish x) 7 ∧ readsCut 17 (finish x) (ExtD.rankFlag 7 0))
    (hdet : (fullMatrix (scaleRows 12600000 z_k17_n07_008)).det = (-68766919244472069468005537599718400000:ℤ) / (12600000^7:ℤ)) :
    sheet 17 (shell (scaleRows 12600000 z_k17_n07_008) ∩ D_k17_n07_008) ≤ (632933011:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n07_008 12600000 z_k17_n07_008 (fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 12600000 (z_k17_n07_008 i)) = some 76996078194793526568429971561287298009856000000000000000000000000 := by
    rw [←height_k17_n07_008]
    exact evaluate_k17_n07_008
  have htracks : tracks 17 D_k17_n07_008 (scaleRows 12600000 z_k17_n07_008) (scaleVec 75600000000000000 (fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 12600000 (z_k17_n07_008 i))) := by
    exact ExtD.family7_tracks (k := 17) (T := 5214401853277568295361350912147455) (q := 7) (r := 0)
      (P := ExtD.parents7_2) (d := 12600000) (Z := z_k17_n07_008) (D := D_k17_n07_008)
      (by decide) (by decide) (by decide) ExtD.parents7_2_link
      (by decide) normalized_k17_n07_008 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 12600000) (e := 75600000000000000)
    (c := 76996078194793526568429971561287298009856000000000000000000000000) (A := fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 12600000 (z_k17_n07_008 i)) (Z := z_k17_n07_008) (D := D_k17_n07_008) (t := plan_k17_n07_008)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n07_008 htracks
  exact hp.trans (price_k17_n07_008 hdet)

#print axioms rows_k17_n07_008

#print axioms normalized_k17_n07_008

#print axioms height_k17_n07_008

#print axioms evaluate_k17_n07_008

#print axioms chopped_k17_n07_008

#print axioms price_k17_n07_008

#print axioms sheet_k17_n07_008

def z_k17_n07_009 : intRows 7 := ![![1800000,1800000,1800000,1800000,1800000,1800000,1800000],![1295784,1884036,1884036,1884036,1884036,1884036,1884036],![1589910,1589910,1884036,1884036,1884036,1884036,1884036],![1687952,1687952,1687952,1884036,1884036,1884036,1884036],![1733886,1733886,1733886,1746234,1746234,1746234,2159640],![1736973,1736973,1736973,1736973,1746234,1746234,2159640],![1736973,1736973,1736973,1736973,1736973,1755495,2159640]]

def a_k17_n07_009 : digs 7 := ![302022000000000000,302022000000000000,302022000000000000,302022000000000000,302022000000000000,302022000000000000,302022000000000000]

def plan_k17_n07_009 : MidPlan 7 1 := (.node 1 6 .leaf .leaf)

theorem rows_k17_n07_009 : ∀ i, ∑ j, z_k17_n07_009 i j = 12600000 := by
  decide +kernel

theorem normalized_k17_n07_009 : normalized (scaleRows 12600000 z_k17_n07_009) :=
  normalized_of_rows (by decide) rows_k17_n07_009

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n07_009 : a_k17_n07_009 = fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 12600000 (z_k17_n07_009 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n07_009 : wideNumer (10^18) plan_k17_n07_009 12600000 z_k17_n07_009 a_k17_n07_009 = some 77164949511576447564579213003115876918272000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n07_009 : Chopped (scaleRows 12600000 z_k17_n07_009) (scaleVec 75600000000000000 (fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 12600000 (z_k17_n07_009 i))) ((77164949511576447564579213003115876918272000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 75600000000000000) := by
  rw [←height_k17_n07_009]
  exact run_wide (by decide) (by decide) evaluate_k17_n07_009

theorem price_k17_n07_009 (hdet : (fullMatrix (scaleRows 12600000 z_k17_n07_009)).det = (4330460000972752054175416547404800000:ℤ) / (12600000^7:ℤ)) :
    jac (scaleRows 12600000 z_k17_n07_009) * (normVol 6 * ((77164949511576447564579213003115876918272000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 75600000000000000)) ≤
      (39945116:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n07_009 hdet (by decide +kernel)

theorem sheet_k17_n07_009 (hf : FiniteKK 17 6) {D_k17_n07_009 : Set (cube 6)} (hmeas : MeasurableSet D_k17_n07_009)
    (hasc : D_k17_n07_009 ⊆ ascending 6) (hgeom : ∀ x ∈ D_k17_n07_009, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents7_2 ∧ ExtD.rankAt (zeta 17) (finish x) 7 ∧ readsCut 17 (finish x) (ExtD.rankFlag 7 0))
    (hdet : (fullMatrix (scaleRows 12600000 z_k17_n07_009)).det = (4330460000972752054175416547404800000:ℤ) / (12600000^7:ℤ)) :
    sheet 17 (shell (scaleRows 12600000 z_k17_n07_009) ∩ D_k17_n07_009) ≤ (39945116:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n07_009 12600000 z_k17_n07_009 (fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 12600000 (z_k17_n07_009 i)) = some 77164949511576447564579213003115876918272000000000000000000000000 := by
    rw [←height_k17_n07_009]
    exact evaluate_k17_n07_009
  have htracks : tracks 17 D_k17_n07_009 (scaleRows 12600000 z_k17_n07_009) (scaleVec 75600000000000000 (fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 12600000 (z_k17_n07_009 i))) := by
    exact ExtD.family7_tracks (k := 17) (T := 5214401853277568295361350912147455) (q := 7) (r := 0)
      (P := ExtD.parents7_2) (d := 12600000) (Z := z_k17_n07_009) (D := D_k17_n07_009)
      (by decide) (by decide) (by decide) ExtD.parents7_2_link
      (by decide) normalized_k17_n07_009 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 12600000) (e := 75600000000000000)
    (c := 77164949511576447564579213003115876918272000000000000000000000000) (A := fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 12600000 (z_k17_n07_009 i)) (Z := z_k17_n07_009) (D := D_k17_n07_009) (t := plan_k17_n07_009)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n07_009 htracks
  exact hp.trans (price_k17_n07_009 hdet)

#print axioms rows_k17_n07_009

#print axioms normalized_k17_n07_009

#print axioms height_k17_n07_009

#print axioms evaluate_k17_n07_009

#print axioms chopped_k17_n07_009

#print axioms price_k17_n07_009

#print axioms sheet_k17_n07_009

def z_k17_n07_010 : intRows 7 := ![![600000,600000,600000,600000,600000,600000,600000],![431928,628012,628012,628012,628012,628012,628012],![529970,529970,628012,628012,628012,628012,628012],![575904,575904,582078,582078,582078,582078,719880],![577962,577962,577962,582078,582078,582078,719880],![578991,578991,578991,578991,582078,582078,719880],![578991,578991,578991,578991,578991,585165,719880]]

def a_k17_n07_010 : digs 7 := ![100674000000000000,100674000000000000,100674000000000000,100674000000000000,100674000000000000,100674000000000000,100674000000000000]

def plan_k17_n07_010 : MidPlan 7 1 := (.node 1 6 .leaf .leaf)

theorem rows_k17_n07_010 : ∀ i, ∑ j, z_k17_n07_010 i j = 4200000 := by
  decide +kernel

theorem normalized_k17_n07_010 : normalized (scaleRows 4200000 z_k17_n07_010) :=
  normalized_of_rows (by decide) rows_k17_n07_010

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n07_010 : a_k17_n07_010 = fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 4200000 (z_k17_n07_010 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n07_010 : wideNumer (10^18) plan_k17_n07_010 4200000 z_k17_n07_010 a_k17_n07_010 = some 8587105999723091330260462201887723822336000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n07_010 : Chopped (scaleRows 4200000 z_k17_n07_010) (scaleVec 25200000000000000 (fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 4200000 (z_k17_n07_010 i))) ((8587105999723091330260462201887723822336000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 25200000000000000) := by
  rw [←height_k17_n07_010]
  exact run_wide (by decide) (by decide) evaluate_k17_n07_010

theorem price_k17_n07_010 (hdet : (fullMatrix (scaleRows 4200000 z_k17_n07_010)).det = (-124692321778417627398131788800000:ℤ) / (4200000^7:ℤ)) :
    jac (scaleRows 4200000 z_k17_n07_010) * (normVol 6 * ((8587105999723091330260462201887723822336000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 25200000000000000)) ≤
      (2519344:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n07_010 hdet (by decide +kernel)

theorem sheet_k17_n07_010 (hf : FiniteKK 17 6) {D_k17_n07_010 : Set (cube 6)} (hmeas : MeasurableSet D_k17_n07_010)
    (hasc : D_k17_n07_010 ⊆ ascending 6) (hgeom : ∀ x ∈ D_k17_n07_010, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents7_2 ∧ ExtD.rankAt (zeta 17) (finish x) 7 ∧ readsCut 17 (finish x) (ExtD.rankFlag 7 0))
    (hdet : (fullMatrix (scaleRows 4200000 z_k17_n07_010)).det = (-124692321778417627398131788800000:ℤ) / (4200000^7:ℤ)) :
    sheet 17 (shell (scaleRows 4200000 z_k17_n07_010) ∩ D_k17_n07_010) ≤ (2519344:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n07_010 4200000 z_k17_n07_010 (fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 4200000 (z_k17_n07_010 i)) = some 8587105999723091330260462201887723822336000000000000000000000000 := by
    rw [←height_k17_n07_010]
    exact evaluate_k17_n07_010
  have htracks : tracks 17 D_k17_n07_010 (scaleRows 4200000 z_k17_n07_010) (scaleVec 25200000000000000 (fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 4200000 (z_k17_n07_010 i))) := by
    exact ExtD.family7_tracks (k := 17) (T := 5214401853277568295361350912147455) (q := 7) (r := 0)
      (P := ExtD.parents7_2) (d := 4200000) (Z := z_k17_n07_010) (D := D_k17_n07_010)
      (by decide) (by decide) (by decide) ExtD.parents7_2_link
      (by decide) normalized_k17_n07_010 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 4200000) (e := 25200000000000000)
    (c := 8587105999723091330260462201887723822336000000000000000000000000) (A := fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 4200000 (z_k17_n07_010 i)) (Z := z_k17_n07_010) (D := D_k17_n07_010) (t := plan_k17_n07_010)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n07_010 htracks
  exact hp.trans (price_k17_n07_010 hdet)

#print axioms rows_k17_n07_010

#print axioms normalized_k17_n07_010

#print axioms height_k17_n07_010

#print axioms evaluate_k17_n07_010

#print axioms chopped_k17_n07_010

#print axioms price_k17_n07_010

#print axioms sheet_k17_n07_010

def z_k17_n07_011 : intRows 7 := ![![600000,600000,600000,600000,600000,600000,600000],![431928,628012,628012,628012,628012,628012,628012],![569730,582078,582078,582078,582078,582078,719880],![575904,575904,582078,582078,582078,582078,719880],![577962,577962,577962,582078,582078,582078,719880],![578991,578991,578991,578991,582078,582078,719880],![578991,578991,578991,578991,578991,585165,719880]]

def a_k17_n07_011 : digs 7 := ![100674000000000000,100674000000000000,100674000000000000,100674000000000000,100674000000000000,100674000000000000,100674000000000000]

def plan_k17_n07_011 : MidPlan 7 1 := (.node 1 6 .leaf .leaf)

theorem rows_k17_n07_011 : ∀ i, ∑ j, z_k17_n07_011 i j = 4200000 := by
  decide +kernel

theorem normalized_k17_n07_011 : normalized (scaleRows 4200000 z_k17_n07_011) :=
  normalized_of_rows (by decide) rows_k17_n07_011

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n07_011 : a_k17_n07_011 = fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 4200000 (z_k17_n07_011 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n07_011 : wideNumer (10^18) plan_k17_n07_011 4200000 z_k17_n07_011 a_k17_n07_011 = some 8588538898289376939298577166348964405248000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n07_011 : Chopped (scaleRows 4200000 z_k17_n07_011) (scaleVec 25200000000000000 (fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 4200000 (z_k17_n07_011 i))) ((8588538898289376939298577166348964405248000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 25200000000000000) := by
  rw [←height_k17_n07_011]
  exact run_wide (by decide) (by decide) evaluate_k17_n07_011

theorem price_k17_n07_011 (hdet : (fullMatrix (scaleRows 4200000 z_k17_n07_011)).det = (7852251021602480891414553600000:ℤ) / (4200000^7:ℤ)) :
    jac (scaleRows 4200000 z_k17_n07_011) * (normVol 6 * ((8588538898289376939298577166348964405248000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 25200000000000000)) ≤
      (158678:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n07_011 hdet (by decide +kernel)

theorem sheet_k17_n07_011 (hf : FiniteKK 17 6) {D_k17_n07_011 : Set (cube 6)} (hmeas : MeasurableSet D_k17_n07_011)
    (hasc : D_k17_n07_011 ⊆ ascending 6) (hgeom : ∀ x ∈ D_k17_n07_011, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents7_2 ∧ ExtD.rankAt (zeta 17) (finish x) 7 ∧ readsCut 17 (finish x) (ExtD.rankFlag 7 0))
    (hdet : (fullMatrix (scaleRows 4200000 z_k17_n07_011)).det = (7852251021602480891414553600000:ℤ) / (4200000^7:ℤ)) :
    sheet 17 (shell (scaleRows 4200000 z_k17_n07_011) ∩ D_k17_n07_011) ≤ (158678:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n07_011 4200000 z_k17_n07_011 (fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 4200000 (z_k17_n07_011 i)) = some 8588538898289376939298577166348964405248000000000000000000000000 := by
    rw [←height_k17_n07_011]
    exact evaluate_k17_n07_011
  have htracks : tracks 17 D_k17_n07_011 (scaleRows 4200000 z_k17_n07_011) (scaleVec 25200000000000000 (fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 4200000 (z_k17_n07_011 i))) := by
    exact ExtD.family7_tracks (k := 17) (T := 5214401853277568295361350912147455) (q := 7) (r := 0)
      (P := ExtD.parents7_2) (d := 4200000) (Z := z_k17_n07_011) (D := D_k17_n07_011)
      (by decide) (by decide) (by decide) ExtD.parents7_2_link
      (by decide) normalized_k17_n07_011 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 4200000) (e := 25200000000000000)
    (c := 8588538898289376939298577166348964405248000000000000000000000000) (A := fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 4200000 (z_k17_n07_011 i)) (Z := z_k17_n07_011) (D := D_k17_n07_011) (t := plan_k17_n07_011)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n07_011 htracks
  exact hp.trans (price_k17_n07_011 hdet)

#print axioms rows_k17_n07_011

#print axioms normalized_k17_n07_011

#print axioms height_k17_n07_011

#print axioms evaluate_k17_n07_011

#print axioms chopped_k17_n07_011

#print axioms price_k17_n07_011

#print axioms sheet_k17_n07_011

def z_k17_n07_012 : intRows 7 := ![![200000,200000,200000,200000,200000,200000,200000],![193340,193340,193340,193340,193340,193340,239960],![189910,194026,194026,194026,194026,194026,239960],![191968,191968,194026,194026,194026,194026,239960],![192654,192654,192654,194026,194026,194026,239960],![192997,192997,192997,192997,194026,194026,239960],![192997,192997,192997,192997,192997,195055,239960]]

def a_k17_n07_012 : digs 7 := ![33558000000000000,33558000000000000,33558000000000000,33558000000000000,33558000000000000,33558000000000000,33558000000000000]

def plan_k17_n07_012 : MidPlan 7 1 := (.node 0 2 .leaf .leaf)

theorem rows_k17_n07_012 : ∀ i, ∑ j, z_k17_n07_012 i j = 1400000 := by
  decide +kernel

theorem normalized_k17_n07_012 : normalized (scaleRows 1400000 z_k17_n07_012) :=
  normalized_of_rows (by decide) rows_k17_n07_012

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n07_012 : a_k17_n07_012 = fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 1400000 (z_k17_n07_012 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n07_012 : wideNumer (10^18) plan_k17_n07_012 1400000 z_k17_n07_012 a_k17_n07_012 = some 951250348799018809772135670872440516224000000000000000000000000 := by
  decide +kernel

theorem chopped_k17_n07_012 : Chopped (scaleRows 1400000 z_k17_n07_012) (scaleVec 8400000000000000 (fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 1400000 (z_k17_n07_012 i))) ((951250348799018809772135670872440516224000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 8400000000000000) := by
  rw [←height_k17_n07_012]
  exact run_wide (by decide) (by decide) evaluate_k17_n07_012

theorem price_k17_n07_012 (hdet : (fullMatrix (scaleRows 1400000 z_k17_n07_012)).det = (-229476310080985029888000000:ℤ) / (1400000^7:ℤ)) :
    jac (scaleRows 1400000 z_k17_n07_012) * (normVol 6 * ((951250348799018809772135670872440516224000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 8400000000000000)) ≤
      (10110:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n07_012 hdet (by decide +kernel)

theorem sheet_k17_n07_012 (hf : FiniteKK 17 6) {D_k17_n07_012 : Set (cube 6)} (hmeas : MeasurableSet D_k17_n07_012)
    (hasc : D_k17_n07_012 ⊆ ascending 6) (hgeom : ∀ x ∈ D_k17_n07_012, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents7_2 ∧ ExtD.rankAt (zeta 17) (finish x) 7 ∧ readsCut 17 (finish x) (ExtD.rankFlag 7 0))
    (hdet : (fullMatrix (scaleRows 1400000 z_k17_n07_012)).det = (-229476310080985029888000000:ℤ) / (1400000^7:ℤ)) :
    sheet 17 (shell (scaleRows 1400000 z_k17_n07_012) ∩ D_k17_n07_012) ≤ (10110:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n07_012 1400000 z_k17_n07_012 (fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 1400000 (z_k17_n07_012 i)) = some 951250348799018809772135670872440516224000000000000000000000000 := by
    rw [←height_k17_n07_012]
    exact evaluate_k17_n07_012
  have htracks : tracks 17 D_k17_n07_012 (scaleRows 1400000 z_k17_n07_012) (scaleVec 8400000000000000 (fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 1400000 (z_k17_n07_012 i))) := by
    exact ExtD.family7_tracks (k := 17) (T := 5214401853277568295361350912147455) (q := 7) (r := 0)
      (P := ExtD.parents7_2) (d := 1400000) (Z := z_k17_n07_012) (D := D_k17_n07_012)
      (by decide) (by decide) (by decide) ExtD.parents7_2_link
      (by decide) normalized_k17_n07_012 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 1400000) (e := 8400000000000000)
    (c := 951250348799018809772135670872440516224000000000000000000000000) (A := fun i => ExtD.bitHeight 17 5214401853277568295361350912147455 7 0 1400000 (z_k17_n07_012 i)) (Z := z_k17_n07_012) (D := D_k17_n07_012) (t := plan_k17_n07_012)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n07_012 htracks
  exact hp.trans (price_k17_n07_012 hdet)

#print axioms rows_k17_n07_012

#print axioms normalized_k17_n07_012

#print axioms height_k17_n07_012

#print axioms evaluate_k17_n07_012

#print axioms chopped_k17_n07_012

#print axioms price_k17_n07_012

#print axioms sheet_k17_n07_012

set_option maxRecDepth 16384 in
theorem units_k17_n07 : (45124354+6769+4541+3801+2388+3353+523+7358041022+632933011+39945116+2519344+158678+10110) = rate 17 5 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k17_n07
    (hdet_k17_n07_000 : (fullMatrix (scaleRows 42000000 z_k17_n07_000)).det = (4560410919019412108280794215680000000000:ℤ) / (42000000^7:ℤ))
    (hdet_k17_n07_001 : (fullMatrix (scaleRows 14000000 z_k17_n07_001)).det = (1251141541569111689514621184000000000:ℤ) / (14000000^7:ℤ))
    (hdet_k17_n07_002 : (fullMatrix (scaleRows 42000000 z_k17_n07_002)).det = (-1824164367607764843312317686272000000000:ℤ) / (42000000^7:ℤ))
    (hdet_k17_n07_003 : (fullMatrix (scaleRows 42000000 z_k17_n07_003)).det = (1520136973006470702760264738560000000000:ℤ) / (42000000^7:ℤ))
    (hdet_k17_n07_004 : (fullMatrix (scaleRows 42000000 z_k17_n07_004)).det = (-950085608129044189225165461600000000000:ℤ) / (42000000^7:ℤ))
    (hdet_k17_n07_005 : (fullMatrix (scaleRows 6000000 z_k17_n07_005)).det = (1615118884357783218259680000000000:ℤ) / (6000000^7:ℤ))
    (hdet_k17_n07_006 : (fullMatrix (scaleRows 200000 z_k17_n07_006)).det = (14350646569996800000:ℤ) / (200000^7:ℤ))
    (hdet_k17_n07_007 : (fullMatrix (scaleRows 25200000 z_k17_n07_007)).det = (102484166409656194728675318665877504000000:ℤ) / (25200000^7:ℤ))
    (hdet_k17_n07_008 : (fullMatrix (scaleRows 12600000 z_k17_n07_008)).det = (-68766919244472069468005537599718400000:ℤ) / (12600000^7:ℤ))
    (hdet_k17_n07_009 : (fullMatrix (scaleRows 12600000 z_k17_n07_009)).det = (4330460000972752054175416547404800000:ℤ) / (12600000^7:ℤ))
    (hdet_k17_n07_010 : (fullMatrix (scaleRows 4200000 z_k17_n07_010)).det = (-124692321778417627398131788800000:ℤ) / (4200000^7:ℤ))
    (hdet_k17_n07_011 : (fullMatrix (scaleRows 4200000 z_k17_n07_011)).det = (7852251021602480891414553600000:ℤ) / (4200000^7:ℤ))
    (hdet_k17_n07_012 : (fullMatrix (scaleRows 1400000 z_k17_n07_012)).det = (-229476310080985029888000000:ℤ) / (1400000^7:ℤ)) :
    (jac (scaleRows 42000000 z_k17_n07_000) * (normVol 6 * ((4205388789163248810115941319081689473040000000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 252000000000000000))+jac (scaleRows 14000000 z_k17_n07_001) * (normVol 6 * ((116817261183144900095635880855076643200000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 84000000000000000))+jac (scaleRows 42000000 z_k17_n07_002) * (normVol 6 * ((1057786124947215238156392678825132336000000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 252000000000000000))+jac (scaleRows 42000000 z_k17_n07_003) * (normVol 6 * ((1062681401341604206825027208540329046400000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 252000000000000000))+jac (scaleRows 42000000 z_k17_n07_004) * (normVol 6 * ((1067828067213944065084829114493554908800000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 252000000000000000))+jac (scaleRows 6000000 z_k17_n07_005) * (normVol 6 * ((21863047449584547238663530951963062400000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 36000000000000000))+jac (scaleRows 200000 z_k17_n07_006) * (normVol 6 * ((19491004438811059549850782958403709056000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 1200000000000000))+jac (scaleRows 25200000 z_k17_n07_007) * (normVol 6 * ((307514656386070499860950491941128947232768000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 151200000000000000))+jac (scaleRows 12600000 z_k17_n07_008) * (normVol 6 * ((76996078194793526568429971561287298009856000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 75600000000000000))+jac (scaleRows 12600000 z_k17_n07_009) * (normVol 6 * ((77164949511576447564579213003115876918272000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 75600000000000000))+jac (scaleRows 4200000 z_k17_n07_010) * (normVol 6 * ((8587105999723091330260462201887723822336000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 25200000000000000))+jac (scaleRows 4200000 z_k17_n07_011) * (normVol 6 * ((8588538898289376939298577166348964405248000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 25200000000000000))+jac (scaleRows 1400000 z_k17_n07_012) * (normVol 6 * ((951250348799018809772135670872440516224000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 8400000000000000))) ≤ (rate 17 5:ℝ) / 10^14 := by
  calc
    _ ≤ ((45124354:ℝ) / 10^14+(6769:ℝ) / 10^14+(4541:ℝ) / 10^14+(3801:ℝ) / 10^14+(2388:ℝ) / 10^14+(3353:ℝ) / 10^14+(523:ℝ) / 10^14+(7358041022:ℝ) / 10^14+(632933011:ℝ) / 10^14+(39945116:ℝ) / 10^14+(2519344:ℝ) / 10^14+(158678:ℝ) / 10^14+(10110:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (price_k17_n07_000 hdet_k17_n07_000) (price_k17_n07_001 hdet_k17_n07_001)) (price_k17_n07_002 hdet_k17_n07_002)) (price_k17_n07_003 hdet_k17_n07_003)) (price_k17_n07_004 hdet_k17_n07_004)) (price_k17_n07_005 hdet_k17_n07_005)) (price_k17_n07_006 hdet_k17_n07_006)) (price_k17_n07_007 hdet_k17_n07_007)) (price_k17_n07_008 hdet_k17_n07_008)) (price_k17_n07_009 hdet_k17_n07_009)) (price_k17_n07_010 hdet_k17_n07_010)) (price_k17_n07_011 hdet_k17_n07_011)) (price_k17_n07_012 hdet_k17_n07_012)
    _ = _ := by rw [←units_k17_n07]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k17_n07

#print axioms price_group_k17_n07

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k17_n07
    (hf : FiniteKK 17 6)
    {D_k17_n07_000 : Set (cube 6)}
    (hmeas_k17_n07_000 : MeasurableSet D_k17_n07_000)
    (hasc_k17_n07_000 : D_k17_n07_000 ⊆ ascending 6)
    (hgeom_k17_n07_000 : ∀ x ∈ D_k17_n07_000, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents7_0 ∧ ExtD.rankAt (zeta 17) (finish x) 6 ∧ readsCut 17 (finish x) (ExtD.rankFlag 7 0))
    (hdet_k17_n07_000 : (fullMatrix (scaleRows 42000000 z_k17_n07_000)).det = (4560410919019412108280794215680000000000:ℤ) / (42000000^7:ℤ))
    {D_k17_n07_001 : Set (cube 6)}
    (hmeas_k17_n07_001 : MeasurableSet D_k17_n07_001)
    (hasc_k17_n07_001 : D_k17_n07_001 ⊆ ascending 6)
    (hgeom_k17_n07_001 : ∀ x ∈ D_k17_n07_001, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents7_1 ∧ ExtD.rankAt (zeta 17) (finish x) 5 ∧ readsCut 17 (finish x) (ExtD.rankFlag 7 0))
    (hdet_k17_n07_001 : (fullMatrix (scaleRows 14000000 z_k17_n07_001)).det = (1251141541569111689514621184000000000:ℤ) / (14000000^7:ℤ))
    {D_k17_n07_002 : Set (cube 6)}
    (hmeas_k17_n07_002 : MeasurableSet D_k17_n07_002)
    (hasc_k17_n07_002 : D_k17_n07_002 ⊆ ascending 6)
    (hgeom_k17_n07_002 : ∀ x ∈ D_k17_n07_002, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents7_1 ∧ ExtD.rankAt (zeta 17) (finish x) 5 ∧ readsCut 17 (finish x) (ExtD.rankFlag 7 0))
    (hdet_k17_n07_002 : (fullMatrix (scaleRows 42000000 z_k17_n07_002)).det = (-1824164367607764843312317686272000000000:ℤ) / (42000000^7:ℤ))
    {D_k17_n07_003 : Set (cube 6)}
    (hmeas_k17_n07_003 : MeasurableSet D_k17_n07_003)
    (hasc_k17_n07_003 : D_k17_n07_003 ⊆ ascending 6)
    (hgeom_k17_n07_003 : ∀ x ∈ D_k17_n07_003, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents7_1 ∧ ExtD.rankAt (zeta 17) (finish x) 5 ∧ readsCut 17 (finish x) (ExtD.rankFlag 7 0))
    (hdet_k17_n07_003 : (fullMatrix (scaleRows 42000000 z_k17_n07_003)).det = (1520136973006470702760264738560000000000:ℤ) / (42000000^7:ℤ))
    {D_k17_n07_004 : Set (cube 6)}
    (hmeas_k17_n07_004 : MeasurableSet D_k17_n07_004)
    (hasc_k17_n07_004 : D_k17_n07_004 ⊆ ascending 6)
    (hgeom_k17_n07_004 : ∀ x ∈ D_k17_n07_004, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents7_1 ∧ ExtD.rankAt (zeta 17) (finish x) 5 ∧ readsCut 17 (finish x) (ExtD.rankFlag 7 0))
    (hdet_k17_n07_004 : (fullMatrix (scaleRows 42000000 z_k17_n07_004)).det = (-950085608129044189225165461600000000000:ℤ) / (42000000^7:ℤ))
    {D_k17_n07_005 : Set (cube 6)}
    (hmeas_k17_n07_005 : MeasurableSet D_k17_n07_005)
    (hasc_k17_n07_005 : D_k17_n07_005 ⊆ ascending 6)
    (hgeom_k17_n07_005 : ∀ x ∈ D_k17_n07_005, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents7_1 ∧ ExtD.rankAt (zeta 17) (finish x) 5 ∧ readsCut 17 (finish x) (ExtD.rankFlag 7 0))
    (hdet_k17_n07_005 : (fullMatrix (scaleRows 6000000 z_k17_n07_005)).det = (1615118884357783218259680000000000:ℤ) / (6000000^7:ℤ))
    {D_k17_n07_006 : Set (cube 6)}
    (hmeas_k17_n07_006 : MeasurableSet D_k17_n07_006)
    (hasc_k17_n07_006 : D_k17_n07_006 ⊆ ascending 6)
    (hgeom_k17_n07_006 : ∀ x ∈ D_k17_n07_006, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents7_2 ∧ ExtD.rankAt (zeta 17) (finish x) 6 ∧ readsCut 17 (finish x) (ExtD.rankFlag 7 0))
    (hdet_k17_n07_006 : (fullMatrix (scaleRows 200000 z_k17_n07_006)).det = (14350646569996800000:ℤ) / (200000^7:ℤ))
    {D_k17_n07_007 : Set (cube 6)}
    (hmeas_k17_n07_007 : MeasurableSet D_k17_n07_007)
    (hasc_k17_n07_007 : D_k17_n07_007 ⊆ ascending 6)
    (hgeom_k17_n07_007 : ∀ x ∈ D_k17_n07_007, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents7_2 ∧ ExtD.rankAt (zeta 17) (finish x) 7 ∧ readsCut 17 (finish x) (ExtD.rankFlag 7 0))
    (hdet_k17_n07_007 : (fullMatrix (scaleRows 25200000 z_k17_n07_007)).det = (102484166409656194728675318665877504000000:ℤ) / (25200000^7:ℤ))
    {D_k17_n07_008 : Set (cube 6)}
    (hmeas_k17_n07_008 : MeasurableSet D_k17_n07_008)
    (hasc_k17_n07_008 : D_k17_n07_008 ⊆ ascending 6)
    (hgeom_k17_n07_008 : ∀ x ∈ D_k17_n07_008, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents7_2 ∧ ExtD.rankAt (zeta 17) (finish x) 7 ∧ readsCut 17 (finish x) (ExtD.rankFlag 7 0))
    (hdet_k17_n07_008 : (fullMatrix (scaleRows 12600000 z_k17_n07_008)).det = (-68766919244472069468005537599718400000:ℤ) / (12600000^7:ℤ))
    {D_k17_n07_009 : Set (cube 6)}
    (hmeas_k17_n07_009 : MeasurableSet D_k17_n07_009)
    (hasc_k17_n07_009 : D_k17_n07_009 ⊆ ascending 6)
    (hgeom_k17_n07_009 : ∀ x ∈ D_k17_n07_009, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents7_2 ∧ ExtD.rankAt (zeta 17) (finish x) 7 ∧ readsCut 17 (finish x) (ExtD.rankFlag 7 0))
    (hdet_k17_n07_009 : (fullMatrix (scaleRows 12600000 z_k17_n07_009)).det = (4330460000972752054175416547404800000:ℤ) / (12600000^7:ℤ))
    {D_k17_n07_010 : Set (cube 6)}
    (hmeas_k17_n07_010 : MeasurableSet D_k17_n07_010)
    (hasc_k17_n07_010 : D_k17_n07_010 ⊆ ascending 6)
    (hgeom_k17_n07_010 : ∀ x ∈ D_k17_n07_010, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents7_2 ∧ ExtD.rankAt (zeta 17) (finish x) 7 ∧ readsCut 17 (finish x) (ExtD.rankFlag 7 0))
    (hdet_k17_n07_010 : (fullMatrix (scaleRows 4200000 z_k17_n07_010)).det = (-124692321778417627398131788800000:ℤ) / (4200000^7:ℤ))
    {D_k17_n07_011 : Set (cube 6)}
    (hmeas_k17_n07_011 : MeasurableSet D_k17_n07_011)
    (hasc_k17_n07_011 : D_k17_n07_011 ⊆ ascending 6)
    (hgeom_k17_n07_011 : ∀ x ∈ D_k17_n07_011, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents7_2 ∧ ExtD.rankAt (zeta 17) (finish x) 7 ∧ readsCut 17 (finish x) (ExtD.rankFlag 7 0))
    (hdet_k17_n07_011 : (fullMatrix (scaleRows 4200000 z_k17_n07_011)).det = (7852251021602480891414553600000:ℤ) / (4200000^7:ℤ))
    {D_k17_n07_012 : Set (cube 6)}
    (hmeas_k17_n07_012 : MeasurableSet D_k17_n07_012)
    (hasc_k17_n07_012 : D_k17_n07_012 ⊆ ascending 6)
    (hgeom_k17_n07_012 : ∀ x ∈ D_k17_n07_012, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents7_2 ∧ ExtD.rankAt (zeta 17) (finish x) 7 ∧ readsCut 17 (finish x) (ExtD.rankFlag 7 0))
    (hdet_k17_n07_012 : (fullMatrix (scaleRows 1400000 z_k17_n07_012)).det = (-229476310080985029888000000:ℤ) / (1400000^7:ℤ)) :
    (sheet 17 (shell (scaleRows 42000000 z_k17_n07_000) ∩ D_k17_n07_000)+sheet 17 (shell (scaleRows 14000000 z_k17_n07_001) ∩ D_k17_n07_001)+sheet 17 (shell (scaleRows 42000000 z_k17_n07_002) ∩ D_k17_n07_002)+sheet 17 (shell (scaleRows 42000000 z_k17_n07_003) ∩ D_k17_n07_003)+sheet 17 (shell (scaleRows 42000000 z_k17_n07_004) ∩ D_k17_n07_004)+sheet 17 (shell (scaleRows 6000000 z_k17_n07_005) ∩ D_k17_n07_005)+sheet 17 (shell (scaleRows 200000 z_k17_n07_006) ∩ D_k17_n07_006)+sheet 17 (shell (scaleRows 25200000 z_k17_n07_007) ∩ D_k17_n07_007)+sheet 17 (shell (scaleRows 12600000 z_k17_n07_008) ∩ D_k17_n07_008)+sheet 17 (shell (scaleRows 12600000 z_k17_n07_009) ∩ D_k17_n07_009)+sheet 17 (shell (scaleRows 4200000 z_k17_n07_010) ∩ D_k17_n07_010)+sheet 17 (shell (scaleRows 4200000 z_k17_n07_011) ∩ D_k17_n07_011)+sheet 17 (shell (scaleRows 1400000 z_k17_n07_012) ∩ D_k17_n07_012)) ≤ (rate 17 5:ℝ) / 10^14 := by
  calc
    _ ≤ ((45124354:ℝ) / 10^14+(6769:ℝ) / 10^14+(4541:ℝ) / 10^14+(3801:ℝ) / 10^14+(2388:ℝ) / 10^14+(3353:ℝ) / 10^14+(523:ℝ) / 10^14+(7358041022:ℝ) / 10^14+(632933011:ℝ) / 10^14+(39945116:ℝ) / 10^14+(2519344:ℝ) / 10^14+(158678:ℝ) / 10^14+(10110:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (sheet_k17_n07_000 hf hmeas_k17_n07_000 hasc_k17_n07_000 hgeom_k17_n07_000 hdet_k17_n07_000) (sheet_k17_n07_001 hf hmeas_k17_n07_001 hasc_k17_n07_001 hgeom_k17_n07_001 hdet_k17_n07_001)) (sheet_k17_n07_002 hf hmeas_k17_n07_002 hasc_k17_n07_002 hgeom_k17_n07_002 hdet_k17_n07_002)) (sheet_k17_n07_003 hf hmeas_k17_n07_003 hasc_k17_n07_003 hgeom_k17_n07_003 hdet_k17_n07_003)) (sheet_k17_n07_004 hf hmeas_k17_n07_004 hasc_k17_n07_004 hgeom_k17_n07_004 hdet_k17_n07_004)) (sheet_k17_n07_005 hf hmeas_k17_n07_005 hasc_k17_n07_005 hgeom_k17_n07_005 hdet_k17_n07_005)) (sheet_k17_n07_006 hf hmeas_k17_n07_006 hasc_k17_n07_006 hgeom_k17_n07_006 hdet_k17_n07_006)) (sheet_k17_n07_007 hf hmeas_k17_n07_007 hasc_k17_n07_007 hgeom_k17_n07_007 hdet_k17_n07_007)) (sheet_k17_n07_008 hf hmeas_k17_n07_008 hasc_k17_n07_008 hgeom_k17_n07_008 hdet_k17_n07_008)) (sheet_k17_n07_009 hf hmeas_k17_n07_009 hasc_k17_n07_009 hgeom_k17_n07_009 hdet_k17_n07_009)) (sheet_k17_n07_010 hf hmeas_k17_n07_010 hasc_k17_n07_010 hgeom_k17_n07_010 hdet_k17_n07_010)) (sheet_k17_n07_011 hf hmeas_k17_n07_011 hasc_k17_n07_011 hgeom_k17_n07_011 hdet_k17_n07_011)) (sheet_k17_n07_012 hf hmeas_k17_n07_012 hasc_k17_n07_012 hgeom_k17_n07_012 hdet_k17_n07_012)
    _ = _ := by rw [←units_k17_n07]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k17_n07

end
end PrimeGap37.ExtM

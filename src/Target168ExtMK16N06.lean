import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k16_n06_000 : intRows 6 := ![![33345,33345,33345,33345,33345,133275],![33240,33345,33345,33345,33345,133380],![33240,33240,33380,33380,33380,133380],![33240,33240,33240,33450,33450,133380],![33240,33240,33240,33240,33660,133380],![33324,33324,33324,33324,33324,133380]]

def a_k16_n06_000 : digs 6 := ![2990119500000000,2992784400000000,2992784400000000,2992784400000000,2992784400000000,2992784400000000]

def plan_k16_n06_000 : MidPlan 6 2 := (.node 0 4 (.node 4 5 .leaf .leaf) (.node 0 3 .leaf .leaf))

theorem rows_k16_n06_000 : ∀ i, ∑ j, z_k16_n06_000 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n06_000 : normalized (scaleRows 300000 z_k16_n06_000) :=
  normalized_of_rows (by decide) rows_k16_n06_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n06_000 : a_k16_n06_000 = fun i => ExtD.bitHeight 16 6442450943 5 0 300000 (z_k16_n06_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n06_000 : wideNumer (10^18) plan_k16_n06_000 300000 z_k16_n06_000 a_k16_n06_000 = some 6399807770579724697991197842123632704344208320000000000000000 := by
  decide +kernel

theorem chopped_k16_n06_000 : Chopped (scaleRows 300000 z_k16_n06_000) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 6442450943 5 0 300000 (z_k16_n06_000 i))) ((6399807770579724697991197842123632704344208320000000000000000:ℝ) / treeDenom 6 2 (10^18) 1800000000000000) := by
  rw [←height_k16_n06_000]
  exact run_wide (by decide) (by decide) evaluate_k16_n06_000

theorem price_k16_n06_000 (hdet : (fullMatrix (scaleRows 300000 z_k16_n06_000)).det = (8168202000000000:ℤ) / (300000^6:ℤ)) :
    jac (scaleRows 300000 z_k16_n06_000) * (normVol 5 * ((6399807770579724697991197842123632704344208320000000000000000:ℝ) / treeDenom 6 2 (10^18) 1800000000000000)) ≤
      (858:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n06_000 hdet (by decide +kernel)

theorem sheet_k16_n06_000 (hf : FiniteKK 16 5) {D_k16_n06_000 : Set (cube 5)} (hmeas : MeasurableSet D_k16_n06_000)
    (hasc : D_k16_n06_000 ⊆ ascending 5) (hgeom : ∀ x ∈ D_k16_n06_000, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents6_0 ∧ ExtD.rankAt (zeta 16) (finish x) 5 ∧ readsCut 16 (finish x) (ExtD.rankFlag 6 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n06_000)).det = (8168202000000000:ℤ) / (300000^6:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n06_000) ∩ D_k16_n06_000) ≤ (858:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n06_000 300000 z_k16_n06_000 (fun i => ExtD.bitHeight 16 6442450943 5 0 300000 (z_k16_n06_000 i)) = some 6399807770579724697991197842123632704344208320000000000000000 := by
    rw [←height_k16_n06_000]
    exact evaluate_k16_n06_000
  have htracks : tracks 16 D_k16_n06_000 (scaleRows 300000 z_k16_n06_000) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 6442450943 5 0 300000 (z_k16_n06_000 i))) := by
    exact ExtD.family6_tracks (k := 16) (T := 6442450943) (q := 5) (r := 0)
      (P := ExtD.parents6_0) (d := 300000) (Z := z_k16_n06_000) (D := D_k16_n06_000)
      (by decide) (by decide) (by decide) ExtD.parents6_0_link
      (by decide) normalized_k16_n06_000 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 6399807770579724697991197842123632704344208320000000000000000) (A := fun i => ExtD.bitHeight 16 6442450943 5 0 300000 (z_k16_n06_000 i)) (Z := z_k16_n06_000) (D := D_k16_n06_000) (t := plan_k16_n06_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n06_000 htracks
  exact hp.trans (price_k16_n06_000 hdet)

#print axioms rows_k16_n06_000

#print axioms normalized_k16_n06_000

#print axioms height_k16_n06_000

#print axioms evaluate_k16_n06_000

#print axioms chopped_k16_n06_000

#print axioms price_k16_n06_000

#print axioms sheet_k16_n06_000

def z_k16_n06_001 : intRows 6 := ![![33240,33240,33240,33240,66900,100140],![33345,33345,33345,33345,66690,99930],![33240,33380,33380,33380,66620,100000],![33345,33345,33345,33345,66585,100035],![33310,33310,33380,33380,66620,100000],![33324,33324,33324,33408,66648,99972]]

def a_k16_n06_001 : digs 6 := ![-2414984400000000,-2409654600000000,-2414984400000000,-2417649300000000,-2414984400000000,-2412852480000000]

def plan_k16_n06_001 : MidPlan 6 2 := (.node 0 2 (.node 0 3 .leaf .leaf) (.node 0 3 .leaf .leaf))

theorem rows_k16_n06_001 : ∀ i, ∑ j, z_k16_n06_001 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n06_001 : normalized (scaleRows 300000 z_k16_n06_001) :=
  normalized_of_rows (by decide) rows_k16_n06_001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n06_001 : a_k16_n06_001 = fun i => ExtD.bitHeight 16 1198690140159 4 0 300000 (z_k16_n06_001 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n06_001 : wideNumer (10^18) plan_k16_n06_001 300000 z_k16_n06_001 a_k16_n06_001 = some 2776429088601973176205158985528549600026198672000000000000000 := by
  decide +kernel

theorem chopped_k16_n06_001 : Chopped (scaleRows 300000 z_k16_n06_001) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 1198690140159 4 0 300000 (z_k16_n06_001 i))) ((2776429088601973176205158985528549600026198672000000000000000:ℝ) / treeDenom 6 2 (10^18) 1800000000000000) := by
  rw [←height_k16_n06_001]
  exact run_wide (by decide) (by decide) evaluate_k16_n06_001

theorem price_k16_n06_001 (hdet : (fullMatrix (scaleRows 300000 z_k16_n06_001)).det = (2722734000000000:ℤ) / (300000^6:ℤ)) :
    jac (scaleRows 300000 z_k16_n06_001) * (normVol 5 * ((2776429088601973176205158985528549600026198672000000000000000:ℝ) / treeDenom 6 2 (10^18) 1800000000000000)) ≤
      (125:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n06_001 hdet (by decide +kernel)

theorem sheet_k16_n06_001 (hf : FiniteKK 16 5) {D_k16_n06_001 : Set (cube 5)} (hmeas : MeasurableSet D_k16_n06_001)
    (hasc : D_k16_n06_001 ⊆ ascending 5) (hgeom : ∀ x ∈ D_k16_n06_001, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents6_1 ∧ ExtD.rankAt (zeta 16) (finish x) 4 ∧ readsCut 16 (finish x) (ExtD.rankFlag 6 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n06_001)).det = (2722734000000000:ℤ) / (300000^6:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n06_001) ∩ D_k16_n06_001) ≤ (125:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n06_001 300000 z_k16_n06_001 (fun i => ExtD.bitHeight 16 1198690140159 4 0 300000 (z_k16_n06_001 i)) = some 2776429088601973176205158985528549600026198672000000000000000 := by
    rw [←height_k16_n06_001]
    exact evaluate_k16_n06_001
  have htracks : tracks 16 D_k16_n06_001 (scaleRows 300000 z_k16_n06_001) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 1198690140159 4 0 300000 (z_k16_n06_001 i))) := by
    exact ExtD.family6_tracks (k := 16) (T := 1198690140159) (q := 4) (r := 0)
      (P := ExtD.parents6_1) (d := 300000) (Z := z_k16_n06_001) (D := D_k16_n06_001)
      (by decide) (by decide) (by decide) ExtD.parents6_1_link
      (by decide) normalized_k16_n06_001 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 2776429088601973176205158985528549600026198672000000000000000) (A := fun i => ExtD.bitHeight 16 1198690140159 4 0 300000 (z_k16_n06_001 i)) (Z := z_k16_n06_001) (D := D_k16_n06_001) (t := plan_k16_n06_001)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n06_001 htracks
  exact hp.trans (price_k16_n06_001 hdet)

#print axioms rows_k16_n06_001

#print axioms normalized_k16_n06_001

#print axioms height_k16_n06_001

#print axioms evaluate_k16_n06_001

#print axioms chopped_k16_n06_001

#print axioms price_k16_n06_001

#print axioms sheet_k16_n06_001

def z_k16_n06_002 : intRows 6 := ![![14820,14820,14820,14820,14820,25900],![11080,14820,14820,14820,14820,29640],![13885,13885,13885,13885,13885,30575],![12950,12950,14820,14820,14820,29640],![13324,13324,13324,15568,15568,28892],![13885,13885,13885,13885,16690,27770]]

def a_k16_n06_002 : digs 6 := ![-1373826000000000,-1658589600000000,-1729780500000000,-1658589600000000,-1601636880000000,-1516207800000000]

def plan_k16_n06_002 : MidPlan 6 2 := (.node 0 1 (.node 1 5 .leaf .leaf) (.node 0 2 .leaf .leaf))

theorem rows_k16_n06_002 : ∀ i, ∑ j, z_k16_n06_002 i j = 100000 := by
  decide +kernel

theorem normalized_k16_n06_002 : normalized (scaleRows 100000 z_k16_n06_002) :=
  normalized_of_rows (by decide) rows_k16_n06_002

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n06_002 : a_k16_n06_002 = fun i => ExtD.bitHeight 16 282673666818047 5 0 100000 (z_k16_n06_002 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n06_002 : wideNumer (10^18) plan_k16_n06_002 100000 z_k16_n06_002 a_k16_n06_002 = some 814994947840280136529533760634699728347287616000000000000000 := by
  decide +kernel

theorem chopped_k16_n06_002 : Chopped (scaleRows 100000 z_k16_n06_002) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 282673666818047 5 0 100000 (z_k16_n06_002 i))) ((814994947840280136529533760634699728347287616000000000000000:ℝ) / treeDenom 6 2 (10^18) 600000000000000) := by
  rw [←height_k16_n06_002]
  exact run_wide (by decide) (by decide) evaluate_k16_n06_002

theorem price_k16_n06_002 (hdet : (fullMatrix (scaleRows 100000 z_k16_n06_002)).det = (-4116049014726000000000:ℤ) / (100000^6:ℤ)) :
    jac (scaleRows 100000 z_k16_n06_002) * (normVol 5 * ((814994947840280136529533760634699728347287616000000000000000:ℝ) / treeDenom 6 2 (10^18) 600000000000000)) ≤
      (361104130505:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n06_002 hdet (by decide +kernel)

theorem sheet_k16_n06_002 (hf : FiniteKK 16 5) {D_k16_n06_002 : Set (cube 5)} (hmeas : MeasurableSet D_k16_n06_002)
    (hasc : D_k16_n06_002 ⊆ ascending 5) (hgeom : ∀ x ∈ D_k16_n06_002, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents6_2 ∧ ExtD.rankAt (zeta 16) (finish x) 5 ∧ readsCut 16 (finish x) (ExtD.rankFlag 6 0))
    (hdet : (fullMatrix (scaleRows 100000 z_k16_n06_002)).det = (-4116049014726000000000:ℤ) / (100000^6:ℤ)) :
    sheet 16 (shell (scaleRows 100000 z_k16_n06_002) ∩ D_k16_n06_002) ≤ (361104130505:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n06_002 100000 z_k16_n06_002 (fun i => ExtD.bitHeight 16 282673666818047 5 0 100000 (z_k16_n06_002 i)) = some 814994947840280136529533760634699728347287616000000000000000 := by
    rw [←height_k16_n06_002]
    exact evaluate_k16_n06_002
  have htracks : tracks 16 D_k16_n06_002 (scaleRows 100000 z_k16_n06_002) (scaleVec 600000000000000 (fun i => ExtD.bitHeight 16 282673666818047 5 0 100000 (z_k16_n06_002 i))) := by
    exact ExtD.family6_tracks (k := 16) (T := 282673666818047) (q := 5) (r := 0)
      (P := ExtD.parents6_2) (d := 100000) (Z := z_k16_n06_002) (D := D_k16_n06_002)
      (by decide) (by decide) (by decide) ExtD.parents6_2_link
      (by decide) normalized_k16_n06_002 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 100000) (e := 600000000000000)
    (c := 814994947840280136529533760634699728347287616000000000000000) (A := fun i => ExtD.bitHeight 16 282673666818047 5 0 100000 (z_k16_n06_002 i)) (Z := z_k16_n06_002) (D := D_k16_n06_002) (t := plan_k16_n06_002)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n06_002 htracks
  exact hp.trans (price_k16_n06_002 hdet)

#print axioms rows_k16_n06_002

#print axioms normalized_k16_n06_002

#print axioms height_k16_n06_002

#print axioms evaluate_k16_n06_002

#print axioms chopped_k16_n06_002

#print axioms price_k16_n06_002

#print axioms sheet_k16_n06_002

def z_k16_n06_003 : intRows 6 := ![![33380,33380,33380,66620,66620,66620],![33240,33345,33345,66690,66690,66690],![33240,33240,33450,66690,66690,66690],![33310,33310,33310,66690,66690,66690],![33345,33345,33345,66585,66690,66690],![33324,33324,33324,66648,66648,66732]]

def a_k16_n06_003 : digs 6 := ![-5484693600000000,-5495353200000000,-5495353200000000,-5495353200000000,-5490023400000000,-5493221280000000]

def plan_k16_n06_003 : MidPlan 6 2 := (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf))

theorem rows_k16_n06_003 : ∀ i, ∑ j, z_k16_n06_003 i j = 300000 := by
  decide +kernel

theorem normalized_k16_n06_003 : normalized (scaleRows 300000 z_k16_n06_003) :=
  normalized_of_rows (by decide) rows_k16_n06_003

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n06_003 : a_k16_n06_003 = fun i => ExtD.bitHeight 16 283119974318079 3 0 300000 (z_k16_n06_003 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n06_003 : wideNumer (10^18) plan_k16_n06_003 300000 z_k16_n06_003 a_k16_n06_003 = some 10774766708444071853490967870683060107853070233600000000000000 := by
  decide +kernel

theorem chopped_k16_n06_003 : Chopped (scaleRows 300000 z_k16_n06_003) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 283119974318079 3 0 300000 (z_k16_n06_003 i))) ((10774766708444071853490967870683060107853070233600000000000000:ℝ) / treeDenom 6 2 (10^18) 1800000000000000) := by
  rw [←height_k16_n06_003]
  exact run_wide (by decide) (by decide) evaluate_k16_n06_003

theorem price_k16_n06_003 (hdet : (fullMatrix (scaleRows 300000 z_k16_n06_003)).det = (1361367000000000:ℤ) / (300000^6:ℤ)) :
    jac (scaleRows 300000 z_k16_n06_003) * (normVol 5 * ((10774766708444071853490967870683060107853070233600000000000000:ℝ) / treeDenom 6 2 (10^18) 1800000000000000)) ≤
      (241:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k16_n06_003 hdet (by decide +kernel)

theorem sheet_k16_n06_003 (hf : FiniteKK 16 5) {D_k16_n06_003 : Set (cube 5)} (hmeas : MeasurableSet D_k16_n06_003)
    (hasc : D_k16_n06_003 ⊆ ascending 5) (hgeom : ∀ x ∈ D_k16_n06_003, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents6_3 ∧ ExtD.rankAt (zeta 16) (finish x) 3 ∧ readsCut 16 (finish x) (ExtD.rankFlag 6 0))
    (hdet : (fullMatrix (scaleRows 300000 z_k16_n06_003)).det = (1361367000000000:ℤ) / (300000^6:ℤ)) :
    sheet 16 (shell (scaleRows 300000 z_k16_n06_003) ∩ D_k16_n06_003) ≤ (241:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n06_003 300000 z_k16_n06_003 (fun i => ExtD.bitHeight 16 283119974318079 3 0 300000 (z_k16_n06_003 i)) = some 10774766708444071853490967870683060107853070233600000000000000 := by
    rw [←height_k16_n06_003]
    exact evaluate_k16_n06_003
  have htracks : tracks 16 D_k16_n06_003 (scaleRows 300000 z_k16_n06_003) (scaleVec 1800000000000000 (fun i => ExtD.bitHeight 16 283119974318079 3 0 300000 (z_k16_n06_003 i))) := by
    exact ExtD.family6_tracks (k := 16) (T := 283119974318079) (q := 3) (r := 0)
      (P := ExtD.parents6_3) (d := 300000) (Z := z_k16_n06_003) (D := D_k16_n06_003)
      (by decide) (by decide) (by decide) ExtD.parents6_3_link
      (by decide) normalized_k16_n06_003 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 300000) (e := 1800000000000000)
    (c := 10774766708444071853490967870683060107853070233600000000000000) (A := fun i => ExtD.bitHeight 16 283119974318079 3 0 300000 (z_k16_n06_003 i)) (Z := z_k16_n06_003) (D := D_k16_n06_003) (t := plan_k16_n06_003)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n06_003 htracks
  exact hp.trans (price_k16_n06_003 hdet)

#print axioms rows_k16_n06_003

#print axioms normalized_k16_n06_003

#print axioms height_k16_n06_003

#print axioms evaluate_k16_n06_003

#print axioms chopped_k16_n06_003

#print axioms price_k16_n06_003

#print axioms sheet_k16_n06_003

set_option maxRecDepth 16384 in
theorem units_k16_n06 : (858+125+361104130505+241) = rate 16 4 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k16_n06
    (hdet_k16_n06_000 : (fullMatrix (scaleRows 300000 z_k16_n06_000)).det = (8168202000000000:ℤ) / (300000^6:ℤ))
    (hdet_k16_n06_001 : (fullMatrix (scaleRows 300000 z_k16_n06_001)).det = (2722734000000000:ℤ) / (300000^6:ℤ))
    (hdet_k16_n06_002 : (fullMatrix (scaleRows 100000 z_k16_n06_002)).det = (-4116049014726000000000:ℤ) / (100000^6:ℤ))
    (hdet_k16_n06_003 : (fullMatrix (scaleRows 300000 z_k16_n06_003)).det = (1361367000000000:ℤ) / (300000^6:ℤ)) :
    (jac (scaleRows 300000 z_k16_n06_000) * (normVol 5 * ((6399807770579724697991197842123632704344208320000000000000000:ℝ) / treeDenom 6 2 (10^18) 1800000000000000))+jac (scaleRows 300000 z_k16_n06_001) * (normVol 5 * ((2776429088601973176205158985528549600026198672000000000000000:ℝ) / treeDenom 6 2 (10^18) 1800000000000000))+jac (scaleRows 100000 z_k16_n06_002) * (normVol 5 * ((814994947840280136529533760634699728347287616000000000000000:ℝ) / treeDenom 6 2 (10^18) 600000000000000))+jac (scaleRows 300000 z_k16_n06_003) * (normVol 5 * ((10774766708444071853490967870683060107853070233600000000000000:ℝ) / treeDenom 6 2 (10^18) 1800000000000000))) ≤ (rate 16 4:ℝ) / 10^14 := by
  calc
    _ ≤ ((858:ℝ) / 10^14+(125:ℝ) / 10^14+(361104130505:ℝ) / 10^14+(241:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (price_k16_n06_000 hdet_k16_n06_000) (price_k16_n06_001 hdet_k16_n06_001)) (price_k16_n06_002 hdet_k16_n06_002)) (price_k16_n06_003 hdet_k16_n06_003)
    _ = _ := by rw [←units_k16_n06]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms units_k16_n06

#print axioms price_group_k16_n06

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k16_n06
    (hf : FiniteKK 16 5)
    {D_k16_n06_000 : Set (cube 5)}
    (hmeas_k16_n06_000 : MeasurableSet D_k16_n06_000)
    (hasc_k16_n06_000 : D_k16_n06_000 ⊆ ascending 5)
    (hgeom_k16_n06_000 : ∀ x ∈ D_k16_n06_000, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents6_0 ∧ ExtD.rankAt (zeta 16) (finish x) 5 ∧ readsCut 16 (finish x) (ExtD.rankFlag 6 0))
    (hdet_k16_n06_000 : (fullMatrix (scaleRows 300000 z_k16_n06_000)).det = (8168202000000000:ℤ) / (300000^6:ℤ))
    {D_k16_n06_001 : Set (cube 5)}
    (hmeas_k16_n06_001 : MeasurableSet D_k16_n06_001)
    (hasc_k16_n06_001 : D_k16_n06_001 ⊆ ascending 5)
    (hgeom_k16_n06_001 : ∀ x ∈ D_k16_n06_001, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents6_1 ∧ ExtD.rankAt (zeta 16) (finish x) 4 ∧ readsCut 16 (finish x) (ExtD.rankFlag 6 0))
    (hdet_k16_n06_001 : (fullMatrix (scaleRows 300000 z_k16_n06_001)).det = (2722734000000000:ℤ) / (300000^6:ℤ))
    {D_k16_n06_002 : Set (cube 5)}
    (hmeas_k16_n06_002 : MeasurableSet D_k16_n06_002)
    (hasc_k16_n06_002 : D_k16_n06_002 ⊆ ascending 5)
    (hgeom_k16_n06_002 : ∀ x ∈ D_k16_n06_002, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents6_2 ∧ ExtD.rankAt (zeta 16) (finish x) 5 ∧ readsCut 16 (finish x) (ExtD.rankFlag 6 0))
    (hdet_k16_n06_002 : (fullMatrix (scaleRows 100000 z_k16_n06_002)).det = (-4116049014726000000000:ℤ) / (100000^6:ℤ))
    {D_k16_n06_003 : Set (cube 5)}
    (hmeas_k16_n06_003 : MeasurableSet D_k16_n06_003)
    (hasc_k16_n06_003 : D_k16_n06_003 ⊆ ascending 5)
    (hgeom_k16_n06_003 : ∀ x ∈ D_k16_n06_003, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents6_3 ∧ ExtD.rankAt (zeta 16) (finish x) 3 ∧ readsCut 16 (finish x) (ExtD.rankFlag 6 0))
    (hdet_k16_n06_003 : (fullMatrix (scaleRows 300000 z_k16_n06_003)).det = (1361367000000000:ℤ) / (300000^6:ℤ)) :
    (sheet 16 (shell (scaleRows 300000 z_k16_n06_000) ∩ D_k16_n06_000)+sheet 16 (shell (scaleRows 300000 z_k16_n06_001) ∩ D_k16_n06_001)+sheet 16 (shell (scaleRows 100000 z_k16_n06_002) ∩ D_k16_n06_002)+sheet 16 (shell (scaleRows 300000 z_k16_n06_003) ∩ D_k16_n06_003)) ≤ (rate 16 4:ℝ) / 10^14 := by
  calc
    _ ≤ ((858:ℝ) / 10^14+(125:ℝ) / 10^14+(361104130505:ℝ) / 10^14+(241:ℝ) / 10^14) := add_le_add (add_le_add (add_le_add (sheet_k16_n06_000 hf hmeas_k16_n06_000 hasc_k16_n06_000 hgeom_k16_n06_000 hdet_k16_n06_000) (sheet_k16_n06_001 hf hmeas_k16_n06_001 hasc_k16_n06_001 hgeom_k16_n06_001 hdet_k16_n06_001)) (sheet_k16_n06_002 hf hmeas_k16_n06_002 hasc_k16_n06_002 hgeom_k16_n06_002 hdet_k16_n06_002)) (sheet_k16_n06_003 hf hmeas_k16_n06_003 hasc_k16_n06_003 hgeom_k16_n06_003 hdet_k16_n06_003)
    _ = _ := by rw [←units_k16_n06]; simp only [Nat.cast_add, Nat.cast_ofNat, add_div]

#print axioms sheet_group_k16_n06

end
end PrimeGap37.ExtM

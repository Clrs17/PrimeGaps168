import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k16_n08_000 : intRows 8 := ![![733590,733590,733590,733590,733590,733590,733590,1464870],![731280,733590,733590,733590,733590,733590,733590,1467180],![733128,733128,733128,733128,733128,733128,733128,1468104],![732435,732435,733590,733590,733590,733590,733590,1467180],![732820,732820,732820,733590,733590,733590,733590,1467180],![732960,732960,732960,732960,733800,733800,733800,1466760],![733128,733128,733128,733128,733128,734052,734052,1466256],![733128,733128,733128,733128,733128,733128,734976,1466256]]

def a_k16_n08_000 : digs 8 := ![794514006000000000,795100284000000000,795334795200000000,795100284000000000,795100284000000000,794993688000000000,794865772800000000,794865772800000000]

def plan_k16_n08_000 : MidPlan 8 0 := .leaf

theorem rows_k16_n08_000 : ∀ i, ∑ j, z_k16_n08_000 i j = 6600000 := by
  decide +kernel

theorem normalized_k16_n08_000 : normalized (scaleRows 6600000 z_k16_n08_000) :=
  normalized_of_rows (by decide) rows_k16_n08_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n08_000 : a_k16_n08_000 = fun i => ExtD.bitHeight 16 26960359794601450457797971827586356862409132652286910035771057504255 7 0 6600000 (z_k16_n08_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n08_000 : wideNumer (10^18) plan_k16_n08_000 6600000 z_k16_n08_000 a_k16_n08_000 = some 2448597423828168845985973074103390071504831624132480000000000000000 := by
  decide +kernel

theorem chopped_k16_n08_000 : Chopped (scaleRows 6600000 z_k16_n08_000) (scaleVec 39600000000000000 (fun i => ExtD.bitHeight 16 26960359794601450457797971827586356862409132652286910035771057504255 7 0 6600000 (z_k16_n08_000 i))) ((2448597423828168845985973074103390071504831624132480000000000000000:ℝ) / treeDenom 8 0 (10^18) 39600000000000000) := by
  rw [←height_k16_n08_000]
  exact run_wide (by decide) (by decide) evaluate_k16_n08_000

theorem price_k16_n08_000 (hdet : (fullMatrix (scaleRows 6600000 z_k16_n08_000)).det = (-8985118818459522816000000000:ℤ) / (6600000^8:ℤ)) :
    jac (scaleRows 6600000 z_k16_n08_000) * (normVol 7 * ((2448597423828168845985973074103390071504831624132480000000000000000:ℝ) / treeDenom 8 0 (10^18) 39600000000000000)) ≤
      (1:ℝ) / 10^14 := by
  simpa only [Int.cast_ofNat, Nat.cast_one] using
    (parent_price (n := 7) (depth := 0) (P := (10^18 : ℤ)) (d := 6600000) (e := 39600000000000000) (c := 2448597423828168845985973074103390071504831624132480000000000000000) (detZ := -8985118818459522816000000000) (Z := z_k16_n08_000) (units := 1) (by decide) (by decide) (by decide) normalized_k16_n08_000 hdet (by decide +kernel))

theorem sheet_k16_n08_000 (hf : FiniteKK 16 7) {D_k16_n08_000 : Set (cube 7)} (hmeas : MeasurableSet D_k16_n08_000)
    (hasc : D_k16_n08_000 ⊆ ascending 7) (hgeom : ∀ x ∈ D_k16_n08_000, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents8_0 ∧ ExtD.rankAt (zeta 16) (finish x) 7 ∧ readsCut 16 (finish x) (ExtD.rankFlag 8 0))
    (hdet : (fullMatrix (scaleRows 6600000 z_k16_n08_000)).det = (-8985118818459522816000000000:ℤ) / (6600000^8:ℤ)) :
    sheet 16 (shell (scaleRows 6600000 z_k16_n08_000) ∩ D_k16_n08_000) ≤ (1:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n08_000 6600000 z_k16_n08_000 (fun i => ExtD.bitHeight 16 26960359794601450457797971827586356862409132652286910035771057504255 7 0 6600000 (z_k16_n08_000 i)) = some 2448597423828168845985973074103390071504831624132480000000000000000 := by
    rw [←height_k16_n08_000]
    exact evaluate_k16_n08_000
  have htracks : tracks 16 D_k16_n08_000 (scaleRows 6600000 z_k16_n08_000) (scaleVec 39600000000000000 (fun i => ExtD.bitHeight 16 26960359794601450457797971827586356862409132652286910035771057504255 7 0 6600000 (z_k16_n08_000 i))) := by
    exact ExtD.family8_tracks (k := 16) (T := 26960359794601450457797971827586356862409132652286910035771057504255) (q := 7) (r := 0)
      (P := ExtD.parents8_0) (d := 6600000) (Z := z_k16_n08_000) (D := D_k16_n08_000)
      (by decide) (by decide) (by decide) ExtD.parents8_0_link
      (by decide) normalized_k16_n08_000 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 6600000) (e := 39600000000000000)
    (c := 2448597423828168845985973074103390071504831624132480000000000000000) (A := fun i => ExtD.bitHeight 16 26960359794601450457797971827586356862409132652286910035771057504255 7 0 6600000 (z_k16_n08_000 i)) (Z := z_k16_n08_000) (D := D_k16_n08_000) (t := plan_k16_n08_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n08_000 htracks
  exact hp.trans (price_k16_n08_000 hdet)

#print axioms rows_k16_n08_000

#print axioms normalized_k16_n08_000

#print axioms height_k16_n08_000

#print axioms evaluate_k16_n08_000

#print axioms chopped_k16_n08_000

#print axioms price_k16_n08_000

#print axioms sheet_k16_n08_000

set_option maxRecDepth 16384 in
theorem units_k16_n08 : 1 = rate 16 6 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k16_n08
    (hdet_k16_n08_000 : (fullMatrix (scaleRows 6600000 z_k16_n08_000)).det = (-8985118818459522816000000000:ℤ) / (6600000^8:ℤ)) :
    jac (scaleRows 6600000 z_k16_n08_000) * (normVol 7 * ((2448597423828168845985973074103390071504831624132480000000000000000:ℝ) / treeDenom 8 0 (10^18) 39600000000000000)) ≤ (rate 16 6:ℝ) / 10^14 := by
  calc
    _ ≤ (1:ℝ) / 10^14 := price_k16_n08_000 hdet_k16_n08_000
    _ = _ := by rw [←units_k16_n08]; simp only [Nat.cast_one]

#print axioms units_k16_n08

#print axioms price_group_k16_n08

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k16_n08
    (hf : FiniteKK 16 7)
    {D_k16_n08_000 : Set (cube 7)}
    (hmeas_k16_n08_000 : MeasurableSet D_k16_n08_000)
    (hasc_k16_n08_000 : D_k16_n08_000 ⊆ ascending 7)
    (hgeom_k16_n08_000 : ∀ x ∈ D_k16_n08_000, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents8_0 ∧ ExtD.rankAt (zeta 16) (finish x) 7 ∧ readsCut 16 (finish x) (ExtD.rankFlag 8 0))
    (hdet_k16_n08_000 : (fullMatrix (scaleRows 6600000 z_k16_n08_000)).det = (-8985118818459522816000000000:ℤ) / (6600000^8:ℤ)) :
    sheet 16 (shell (scaleRows 6600000 z_k16_n08_000) ∩ D_k16_n08_000) ≤ (rate 16 6:ℝ) / 10^14 := by
  calc
    _ ≤ (1:ℝ) / 10^14 := sheet_k16_n08_000 hf hmeas_k16_n08_000 hasc_k16_n08_000 hgeom_k16_n08_000 hdet_k16_n08_000
    _ = _ := by rw [←units_k16_n08]; simp only [Nat.cast_one]

#print axioms sheet_group_k16_n08

end
end PrimeGap37.ExtM

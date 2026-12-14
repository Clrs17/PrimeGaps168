import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k17_n08_000 : intRows 8 := ![![7401570,7401570,7401570,7401570,7401570,7401570,7401570,14189010],![6787440,7401570,7401570,7401570,7401570,7401570,7401570,14803140],![7278744,7278744,7278744,7278744,7278744,7278744,7278744,15048792],![7094505,7094505,7401570,7401570,7401570,7401570,7401570,14803140],![7196860,7196860,7196860,7401570,7401570,7401570,7401570,14803140],![7234080,7234080,7234080,7234080,7457400,7457400,7457400,14691480],![7278744,7278744,7278744,7278744,7278744,7524396,7524396,14557488],![7278744,7278744,7278744,7278744,7278744,7278744,7770048,14557488]]

def a_k17_n08_000 : digs 8 := ![-2927282886000000000,-2772890604000000000,-2711133691200000000,-2772890604000000000,-2772890604000000000,-2800961928000000000,-2834647516800000000,-2834647516800000000]

def plan_k17_n08_000 : MidPlan 8 0 := .leaf

theorem rows_k17_n08_000 : ∀ i, ∑ j, z_k17_n08_000 i j = 66000000 := by
  decide +kernel

theorem normalized_k17_n08_000 : normalized (scaleRows 66000000 z_k17_n08_000) :=
  normalized_of_rows (by decide) rows_k17_n08_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k17_n08_000 : a_k17_n08_000 = fun i => ExtD.bitHeight 17 26960359794601450457797971827586356862409132652286910035771057504255 7 0 66000000 (z_k17_n08_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k17_n08_000 : wideNumer (10^18) plan_k17_n08_000 66000000 z_k17_n08_000 a_k17_n08_000 = some 30521348334210043370578286746458345298195954259043840000000000000000 := by
  decide +kernel

theorem chopped_k17_n08_000 : Chopped (scaleRows 66000000 z_k17_n08_000) (scaleVec 396000000000000000 (fun i => ExtD.bitHeight 17 26960359794601450457797971827586356862409132652286910035771057504255 7 0 66000000 (z_k17_n08_000 i))) ((30521348334210043370578286746458345298195954259043840000000000000000:ℝ) / treeDenom 8 0 (10^18) 396000000000000000) := by
  rw [←height_k17_n08_000]
  exact run_wide (by decide) (by decide) evaluate_k17_n08_000

theorem price_k17_n08_000 (hdet : (fullMatrix (scaleRows 66000000 z_k17_n08_000)).det = (-8434554647562747980833914852189995520000000000:ℤ) / (66000000^8:ℤ)) :
    jac (scaleRows 66000000 z_k17_n08_000) * (normVol 7 * ((30521348334210043370578286746458345298195954259043840000000000000000:ℝ) / treeDenom 8 0 (10^18) 396000000000000000)) ≤
      (125650:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k17_n08_000 hdet (by decide +kernel)

theorem sheet_k17_n08_000 (hf : FiniteKK 17 7) {D_k17_n08_000 : Set (cube 7)} (hmeas : MeasurableSet D_k17_n08_000)
    (hasc : D_k17_n08_000 ⊆ ascending 7) (hgeom : ∀ x ∈ D_k17_n08_000, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents8_0 ∧ ExtD.rankAt (zeta 17) (finish x) 7 ∧ readsCut 17 (finish x) (ExtD.rankFlag 8 0))
    (hdet : (fullMatrix (scaleRows 66000000 z_k17_n08_000)).det = (-8434554647562747980833914852189995520000000000:ℤ) / (66000000^8:ℤ)) :
    sheet 17 (shell (scaleRows 66000000 z_k17_n08_000) ∩ D_k17_n08_000) ≤ (125650:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k17_n08_000 66000000 z_k17_n08_000 (fun i => ExtD.bitHeight 17 26960359794601450457797971827586356862409132652286910035771057504255 7 0 66000000 (z_k17_n08_000 i)) = some 30521348334210043370578286746458345298195954259043840000000000000000 := by
    rw [←height_k17_n08_000]
    exact evaluate_k17_n08_000
  have htracks : tracks 17 D_k17_n08_000 (scaleRows 66000000 z_k17_n08_000) (scaleVec 396000000000000000 (fun i => ExtD.bitHeight 17 26960359794601450457797971827586356862409132652286910035771057504255 7 0 66000000 (z_k17_n08_000 i))) := by
    exact ExtD.family8_tracks (k := 17) (T := 26960359794601450457797971827586356862409132652286910035771057504255) (q := 7) (r := 0)
      (P := ExtD.parents8_0) (d := 66000000) (Z := z_k17_n08_000) (D := D_k17_n08_000)
      (by decide) (by decide) (by decide) ExtD.parents8_0_link
      (by decide) normalized_k17_n08_000 hasc hgeom
  have hp := price_wide (k := 17) (P := (10^18 : ℤ)) (d := 66000000) (e := 396000000000000000)
    (c := 30521348334210043370578286746458345298195954259043840000000000000000) (A := fun i => ExtD.bitHeight 17 26960359794601450457797971827586356862409132652286910035771057504255 7 0 66000000 (z_k17_n08_000 i)) (Z := z_k17_n08_000) (D := D_k17_n08_000) (t := plan_k17_n08_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k17_n08_000 htracks
  exact hp.trans (price_k17_n08_000 hdet)

#print axioms rows_k17_n08_000

#print axioms normalized_k17_n08_000

#print axioms height_k17_n08_000

#print axioms evaluate_k17_n08_000

#print axioms chopped_k17_n08_000

#print axioms price_k17_n08_000

#print axioms sheet_k17_n08_000

set_option maxRecDepth 16384 in
theorem units_k17_n08 : 125650 = rate 17 6 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k17_n08
    (hdet_k17_n08_000 : (fullMatrix (scaleRows 66000000 z_k17_n08_000)).det = (-8434554647562747980833914852189995520000000000:ℤ) / (66000000^8:ℤ)) :
    jac (scaleRows 66000000 z_k17_n08_000) * (normVol 7 * ((30521348334210043370578286746458345298195954259043840000000000000000:ℝ) / treeDenom 8 0 (10^18) 396000000000000000)) ≤ (rate 17 6:ℝ) / 10^14 := by
  calc
    _ ≤ (125650:ℝ) / 10^14 := price_k17_n08_000 hdet_k17_n08_000
    _ = _ := by rw [←units_k17_n08]; simp only [Nat.cast_ofNat]

#print axioms units_k17_n08

#print axioms price_group_k17_n08

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k17_n08
    (hf : FiniteKK 17 7)
    {D_k17_n08_000 : Set (cube 7)}
    (hmeas_k17_n08_000 : MeasurableSet D_k17_n08_000)
    (hasc_k17_n08_000 : D_k17_n08_000 ⊆ ascending 7)
    (hgeom_k17_n08_000 : ∀ x ∈ D_k17_n08_000, densityKK 17 x ≠ 0 → ExtD.holds 17 (finish x) ExtD.parents8_0 ∧ ExtD.rankAt (zeta 17) (finish x) 7 ∧ readsCut 17 (finish x) (ExtD.rankFlag 8 0))
    (hdet_k17_n08_000 : (fullMatrix (scaleRows 66000000 z_k17_n08_000)).det = (-8434554647562747980833914852189995520000000000:ℤ) / (66000000^8:ℤ)) :
    sheet 17 (shell (scaleRows 66000000 z_k17_n08_000) ∩ D_k17_n08_000) ≤ (rate 17 6:ℝ) / 10^14 := by
  calc
    _ ≤ (125650:ℝ) / 10^14 := sheet_k17_n08_000 hf hmeas_k17_n08_000 hasc_k17_n08_000 hgeom_k17_n08_000 hdet_k17_n08_000
    _ = _ := by rw [←units_k17_n08]; simp only [Nat.cast_ofNat]

#print axioms sheet_group_k17_n08

end
end PrimeGap37.ExtM

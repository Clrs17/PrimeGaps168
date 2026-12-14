import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k14_n06_000 : intRows 6 := ![![145540,145540,145540,145540,145540,272300],![126760,145540,145540,145540,145540,291080],![140845,140845,140845,140845,140845,295775],![136150,136150,145540,145540,145540,291080],![138028,138028,138028,149296,149296,287324],![140845,140845,140845,140845,154930,281690]]

def a_k14_n06_000 : digs 6 := ![-45919567200000000,-47107214400000000,-47404126200000000,-47107214400000000,-46869684960000000,-46513390800000000]

def plan_k14_n06_000 : MidPlan 6 2 := (.node 0 1 (.node 1 5 .leaf .leaf) (.node 0 2 .leaf .leaf))

theorem rows_k14_n06_000 : ∀ i, ∑ j, z_k14_n06_000 i j = 1000000 := by
  decide +kernel

theorem normalized_k14_n06_000 : normalized (scaleRows 1000000 z_k14_n06_000) :=
  normalized_of_rows (by decide) rows_k14_n06_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k14_n06_000 : a_k14_n06_000 = fun i => ExtD.bitHeight 14 282673666818047 5 5 1000000 (z_k14_n06_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k14_n06_000 : wideNumer (10^18) plan_k14_n06_000 1000000 z_k14_n06_000 a_k14_n06_000 = some 697370553020281410642354907660742414356255551283200000000000000 := by
  decide +kernel

theorem chopped_k14_n06_000 : Chopped (scaleRows 1000000 z_k14_n06_000) (scaleVec 6000000000000000 (fun i => ExtD.bitHeight 14 282673666818047 5 5 1000000 (z_k14_n06_000 i))) ((697370553020281410642354907660742414356255551283200000000000000:ℝ) / treeDenom 6 2 (10^18) 6000000000000000) := by
  rw [←height_k14_n06_000]
  exact run_wide (by decide) (by decide) evaluate_k14_n06_000

theorem price_k14_n06_000 (hdet : (fullMatrix (scaleRows 1000000 z_k14_n06_000)).det = (-131401543429565820000000000:ℤ) / (1000000^6:ℤ)) :
    jac (scaleRows 1000000 z_k14_n06_000) * (normVol 5 * ((697370553020281410642354907660742414356255551283200000000000000:ℝ) / treeDenom 6 2 (10^18) 6000000000000000)) ≤
      (98641819233:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k14_n06_000 hdet (by decide +kernel)

theorem sheet_k14_n06_000 (hf : FiniteKK 14 5) {D_k14_n06_000 : Set (cube 5)} (hmeas : MeasurableSet D_k14_n06_000)
    (hasc : D_k14_n06_000 ⊆ ascending 5) (hgeom : ∀ x ∈ D_k14_n06_000, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents6_2 ∧ ExtD.rankAt (zeta 14) (finish x) 5 ∧ readsCut 14 (finish x) (ExtD.rankFlag 6 5))
    (hdet : (fullMatrix (scaleRows 1000000 z_k14_n06_000)).det = (-131401543429565820000000000:ℤ) / (1000000^6:ℤ)) :
    sheet 14 (shell (scaleRows 1000000 z_k14_n06_000) ∩ D_k14_n06_000) ≤ (98641819233:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k14_n06_000 1000000 z_k14_n06_000 (fun i => ExtD.bitHeight 14 282673666818047 5 5 1000000 (z_k14_n06_000 i)) = some 697370553020281410642354907660742414356255551283200000000000000 := by
    rw [←height_k14_n06_000]
    exact evaluate_k14_n06_000
  have htracks : tracks 14 D_k14_n06_000 (scaleRows 1000000 z_k14_n06_000) (scaleVec 6000000000000000 (fun i => ExtD.bitHeight 14 282673666818047 5 5 1000000 (z_k14_n06_000 i))) := by
    exact ExtD.family6_tracks (k := 14) (T := 282673666818047) (q := 5) (r := 5)
      (P := ExtD.parents6_2) (d := 1000000) (Z := z_k14_n06_000) (D := D_k14_n06_000)
      (by decide) (by decide) (by decide) ExtD.parents6_2_link
      (by decide) normalized_k14_n06_000 hasc hgeom
  have hp := price_wide (k := 14) (P := (10^18 : ℤ)) (d := 1000000) (e := 6000000000000000)
    (c := 697370553020281410642354907660742414356255551283200000000000000) (A := fun i => ExtD.bitHeight 14 282673666818047 5 5 1000000 (z_k14_n06_000 i)) (Z := z_k14_n06_000) (D := D_k14_n06_000) (t := plan_k14_n06_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k14_n06_000 htracks
  exact hp.trans (price_k14_n06_000 hdet)

#print axioms rows_k14_n06_000

#print axioms normalized_k14_n06_000

#print axioms height_k14_n06_000

#print axioms evaluate_k14_n06_000

#print axioms chopped_k14_n06_000

#print axioms price_k14_n06_000

#print axioms sheet_k14_n06_000

set_option maxRecDepth 16384 in
theorem units_k14_n06 : 98641819233 = rate 14 4 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k14_n06
    (hdet_k14_n06_000 : (fullMatrix (scaleRows 1000000 z_k14_n06_000)).det = (-131401543429565820000000000:ℤ) / (1000000^6:ℤ)) :
    jac (scaleRows 1000000 z_k14_n06_000) * (normVol 5 * ((697370553020281410642354907660742414356255551283200000000000000:ℝ) / treeDenom 6 2 (10^18) 6000000000000000)) ≤ (rate 14 4:ℝ) / 10^14 := by
  calc
    _ ≤ (98641819233:ℝ) / 10^14 := price_k14_n06_000 hdet_k14_n06_000
    _ = _ := by rw [←units_k14_n06]; simp only [Nat.cast_ofNat]

#print axioms units_k14_n06

#print axioms price_group_k14_n06

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k14_n06
    (hf : FiniteKK 14 5)
    {D_k14_n06_000 : Set (cube 5)}
    (hmeas_k14_n06_000 : MeasurableSet D_k14_n06_000)
    (hasc_k14_n06_000 : D_k14_n06_000 ⊆ ascending 5)
    (hgeom_k14_n06_000 : ∀ x ∈ D_k14_n06_000, densityKK 14 x ≠ 0 → ExtD.holds 14 (finish x) ExtD.parents6_2 ∧ ExtD.rankAt (zeta 14) (finish x) 5 ∧ readsCut 14 (finish x) (ExtD.rankFlag 6 5))
    (hdet_k14_n06_000 : (fullMatrix (scaleRows 1000000 z_k14_n06_000)).det = (-131401543429565820000000000:ℤ) / (1000000^6:ℤ)) :
    sheet 14 (shell (scaleRows 1000000 z_k14_n06_000) ∩ D_k14_n06_000) ≤ (rate 14 4:ℝ) / 10^14 := by
  calc
    _ ≤ (98641819233:ℝ) / 10^14 := sheet_k14_n06_000 hf hmeas_k14_n06_000 hasc_k14_n06_000 hgeom_k14_n06_000 hdet_k14_n06_000
    _ = _ := by rw [←units_k14_n06]; simp only [Nat.cast_ofNat]

#print axioms sheet_group_k14_n06

end
end PrimeGap37.ExtM

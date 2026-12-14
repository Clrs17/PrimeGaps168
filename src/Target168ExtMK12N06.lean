import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k12_n06_000 : intRows 6 := ![![861140,861140,861140,861140,861140,1694300],![833160,861140,861140,861140,861140,1722280],![854145,854145,854145,854145,854145,1729275],![847150,847150,861140,861140,861140,1722280],![849948,849948,849948,866736,866736,1716684],![854145,854145,854145,854145,875130,1708290]]

def a_k12_n06_000 : digs 6 := ![-764769680400000000,-764851941600000000,-764872506900000000,-764851941600000000,-764835489360000000,-764810811000000000]

def plan_k12_n06_000 : MidPlan 6 2 := (.node 0 1 (.node 1 5 .leaf .leaf) (.node 0 2 .leaf .leaf))

theorem rows_k12_n06_000 : ∀ i, ∑ j, z_k12_n06_000 i j = 6000000 := by
  decide +kernel

theorem normalized_k12_n06_000 : normalized (scaleRows 6000000 z_k12_n06_000) :=
  normalized_of_rows (by decide) rows_k12_n06_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n06_000 : a_k12_n06_000 = fun i => ExtD.bitHeight 12 282673666818047 5 5 6000000 (z_k12_n06_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n06_000 : wideNumer (10^18) plan_k12_n06_000 6000000 z_k12_n06_000 a_k12_n06_000 = some 185157172427461282798340478898972549397614478679600000000000000000 := by
  decide +kernel

theorem chopped_k12_n06_000 : Chopped (scaleRows 6000000 z_k12_n06_000) (scaleVec 36000000000000000 (fun i => ExtD.bitHeight 12 282673666818047 5 5 6000000 (z_k12_n06_000 i))) ((185157172427461282798340478898972549397614478679600000000000000000:ℝ) / treeDenom 6 2 (10^18) 36000000000000000) := by
  rw [←height_k12_n06_000]
  exact run_wide (by decide) (by decide) evaluate_k12_n06_000

theorem price_k12_n06_000 (hdet : (fullMatrix (scaleRows 6000000 z_k12_n06_000)).det = (-5787784174039558920000000000:ℤ) / (6000000^6:ℤ)) :
    jac (scaleRows 6000000 z_k12_n06_000) * (normVol 5 * ((185157172427461282798340478898972549397614478679600000000000000000:ℝ) / treeDenom 6 2 (10^18) 36000000000000000)) ≤
      (686815151:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n06_000 hdet (by decide +kernel)

theorem sheet_k12_n06_000 (hf : FiniteKK 12 5) {D_k12_n06_000 : Set (cube 5)} (hmeas : MeasurableSet D_k12_n06_000)
    (hasc : D_k12_n06_000 ⊆ ascending 5) (hgeom : ∀ x ∈ D_k12_n06_000, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents6_2 ∧ ExtD.rankAt (zeta 12) (finish x) 5 ∧ readsCut 12 (finish x) (ExtD.rankFlag 6 5))
    (hdet : (fullMatrix (scaleRows 6000000 z_k12_n06_000)).det = (-5787784174039558920000000000:ℤ) / (6000000^6:ℤ)) :
    sheet 12 (shell (scaleRows 6000000 z_k12_n06_000) ∩ D_k12_n06_000) ≤ (686815151:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n06_000 6000000 z_k12_n06_000 (fun i => ExtD.bitHeight 12 282673666818047 5 5 6000000 (z_k12_n06_000 i)) = some 185157172427461282798340478898972549397614478679600000000000000000 := by
    rw [←height_k12_n06_000]
    exact evaluate_k12_n06_000
  have htracks : tracks 12 D_k12_n06_000 (scaleRows 6000000 z_k12_n06_000) (scaleVec 36000000000000000 (fun i => ExtD.bitHeight 12 282673666818047 5 5 6000000 (z_k12_n06_000 i))) := by
    exact ExtD.family6_tracks (k := 12) (T := 282673666818047) (q := 5) (r := 5)
      (P := ExtD.parents6_2) (d := 6000000) (Z := z_k12_n06_000) (D := D_k12_n06_000)
      (by decide) (by decide) (by decide) ExtD.parents6_2_link
      (by decide) normalized_k12_n06_000 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 6000000) (e := 36000000000000000)
    (c := 185157172427461282798340478898972549397614478679600000000000000000) (A := fun i => ExtD.bitHeight 12 282673666818047 5 5 6000000 (z_k12_n06_000 i)) (Z := z_k12_n06_000) (D := D_k12_n06_000) (t := plan_k12_n06_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n06_000 htracks
  exact hp.trans (price_k12_n06_000 hdet)

#print axioms rows_k12_n06_000

#print axioms normalized_k12_n06_000

#print axioms height_k12_n06_000

#print axioms evaluate_k12_n06_000

#print axioms chopped_k12_n06_000

#print axioms price_k12_n06_000

#print axioms sheet_k12_n06_000

set_option maxRecDepth 16384 in
theorem units_k12_n06 : 686815151 = rate 12 4 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k12_n06
    (hdet_k12_n06_000 : (fullMatrix (scaleRows 6000000 z_k12_n06_000)).det = (-5787784174039558920000000000:ℤ) / (6000000^6:ℤ)) :
    jac (scaleRows 6000000 z_k12_n06_000) * (normVol 5 * ((185157172427461282798340478898972549397614478679600000000000000000:ℝ) / treeDenom 6 2 (10^18) 36000000000000000)) ≤ (rate 12 4:ℝ) / 10^14 := by
  calc
    _ ≤ (686815151:ℝ) / 10^14 := price_k12_n06_000 hdet_k12_n06_000
    _ = _ := by rw [←units_k12_n06]; simp only [Nat.cast_ofNat]

#print axioms units_k12_n06

#print axioms price_group_k12_n06

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k12_n06
    (hf : FiniteKK 12 5)
    {D_k12_n06_000 : Set (cube 5)}
    (hmeas_k12_n06_000 : MeasurableSet D_k12_n06_000)
    (hasc_k12_n06_000 : D_k12_n06_000 ⊆ ascending 5)
    (hgeom_k12_n06_000 : ∀ x ∈ D_k12_n06_000, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents6_2 ∧ ExtD.rankAt (zeta 12) (finish x) 5 ∧ readsCut 12 (finish x) (ExtD.rankFlag 6 5))
    (hdet_k12_n06_000 : (fullMatrix (scaleRows 6000000 z_k12_n06_000)).det = (-5787784174039558920000000000:ℤ) / (6000000^6:ℤ)) :
    sheet 12 (shell (scaleRows 6000000 z_k12_n06_000) ∩ D_k12_n06_000) ≤ (rate 12 4:ℝ) / 10^14 := by
  calc
    _ ≤ (686815151:ℝ) / 10^14 := sheet_k12_n06_000 hf hmeas_k12_n06_000 hasc_k12_n06_000 hgeom_k12_n06_000 hdet_k12_n06_000
    _ = _ := by rw [←units_k12_n06]; simp only [Nat.cast_ofNat]

#print axioms sheet_group_k12_n06

end
end PrimeGap37.ExtM

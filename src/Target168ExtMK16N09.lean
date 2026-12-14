import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k16_n09_000 : intRows 9 := ![![400000,400000,400000,400000,400000,400000,400000,400000,400000],![398880,400140,400140,400140,400140,400140,400140,400140,400140],![399510,399510,400140,400140,400140,400140,400140,400140,400140],![399720,399720,399720,400140,400140,400140,400140,400140,400140],![399825,399825,399825,399825,400140,400140,400140,400140,400140],![399888,399888,399888,399888,399888,400140,400140,400140,400140],![399888,399888,399888,399888,399888,399888,400224,400224,400224],![399888,399888,399888,399888,399888,399888,399888,400392,400392],![399888,399888,399888,399888,399888,399888,399888,399888,400896]]

def a_k16_n09_000 : digs 9 := ![1617462000000000000,1617462000000000000,1617462000000000000,1617462000000000000,1617462000000000000,1617462000000000000,1617462000000000000,1617462000000000000,1617462000000000000]

def plan_k16_n09_000 : MidPlan 9 0 := .leaf

theorem rows_k16_n09_000 : ∀ i, ∑ j, z_k16_n09_000 i j = 3600000 := by
  decide +kernel

theorem normalized_k16_n09_000 : normalized (scaleRows 3600000 z_k16_n09_000) :=
  normalized_of_rows (by decide) rows_k16_n09_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k16_n09_000 : a_k16_n09_000 = fun i => ExtD.bitHeight 16 3121796387206642884643857416392790822561153338089131313336294901989347463966085527506064362464945761972343539698942077685305702887423562131439615 9 0 3600000 (z_k16_n09_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k16_n09_000 : wideNumer (10^18) plan_k16_n09_000 3600000 z_k16_n09_000 a_k16_n09_000 = some 250857219669993760824642439226765557744122600000000000000000000000000 := by
  decide +kernel

theorem chopped_k16_n09_000 : Chopped (scaleRows 3600000 z_k16_n09_000) (scaleVec 21600000000000000 (fun i => ExtD.bitHeight 16 3121796387206642884643857416392790822561153338089131313336294901989347463966085527506064362464945761972343539698942077685305702887423562131439615 9 0 3600000 (z_k16_n09_000 i))) ((250857219669993760824642439226765557744122600000000000000000000000000:ℝ) / treeDenom 9 0 (10^18) 21600000000000000) := by
  rw [←height_k16_n09_000]
  exact run_wide (by decide) (by decide) evaluate_k16_n09_000

theorem price_k16_n09_000 (hdet : (fullMatrix (scaleRows 3600000 z_k16_n09_000)).det = (1807015246179139584000000000:ℤ) / (3600000^9:ℤ)) :
    jac (scaleRows 3600000 z_k16_n09_000) * (normVol 8 * ((250857219669993760824642439226765557744122600000000000000000000000000:ℝ) / treeDenom 9 0 (10^18) 21600000000000000)) ≤
      (1:ℝ) / 10^14 := by
  simpa only [Int.cast_ofNat, Nat.cast_one] using
    (parent_price (n := 8) (depth := 0) (P := (10^18 : ℤ)) (d := 3600000) (e := 21600000000000000) (c := 250857219669993760824642439226765557744122600000000000000000000000000) (detZ := 1807015246179139584000000000) (Z := z_k16_n09_000) (units := 1) (by decide) (by decide) (by decide) normalized_k16_n09_000 hdet (by decide +kernel))

theorem sheet_k16_n09_000 (hf : FiniteKK 16 8) {D_k16_n09_000 : Set (cube 8)} (hmeas : MeasurableSet D_k16_n09_000)
    (hasc : D_k16_n09_000 ⊆ ascending 8) (hgeom : ∀ x ∈ D_k16_n09_000, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents9_0 ∧ ExtD.rankAt (zeta 16) (finish x) 9 ∧ readsCut 16 (finish x) (ExtD.rankFlag 9 0))
    (hdet : (fullMatrix (scaleRows 3600000 z_k16_n09_000)).det = (1807015246179139584000000000:ℤ) / (3600000^9:ℤ)) :
    sheet 16 (shell (scaleRows 3600000 z_k16_n09_000) ∩ D_k16_n09_000) ≤ (1:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k16_n09_000 3600000 z_k16_n09_000 (fun i => ExtD.bitHeight 16 3121796387206642884643857416392790822561153338089131313336294901989347463966085527506064362464945761972343539698942077685305702887423562131439615 9 0 3600000 (z_k16_n09_000 i)) = some 250857219669993760824642439226765557744122600000000000000000000000000 := by
    rw [←height_k16_n09_000]
    exact evaluate_k16_n09_000
  have htracks : tracks 16 D_k16_n09_000 (scaleRows 3600000 z_k16_n09_000) (scaleVec 21600000000000000 (fun i => ExtD.bitHeight 16 3121796387206642884643857416392790822561153338089131313336294901989347463966085527506064362464945761972343539698942077685305702887423562131439615 9 0 3600000 (z_k16_n09_000 i))) := by
    exact ExtD.family9_tracks (k := 16) (T := 3121796387206642884643857416392790822561153338089131313336294901989347463966085527506064362464945761972343539698942077685305702887423562131439615) (q := 9) (r := 0)
      (P := ExtD.parents9_0) (d := 3600000) (Z := z_k16_n09_000) (D := D_k16_n09_000)
      (by decide) (by decide) (by decide) ExtD.parents9_0_link
      (by decide) normalized_k16_n09_000 hasc hgeom
  have hp := price_wide (k := 16) (P := (10^18 : ℤ)) (d := 3600000) (e := 21600000000000000)
    (c := 250857219669993760824642439226765557744122600000000000000000000000000) (A := fun i => ExtD.bitHeight 16 3121796387206642884643857416392790822561153338089131313336294901989347463966085527506064362464945761972343539698942077685305702887423562131439615 9 0 3600000 (z_k16_n09_000 i)) (Z := z_k16_n09_000) (D := D_k16_n09_000) (t := plan_k16_n09_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k16_n09_000 htracks
  exact hp.trans (price_k16_n09_000 hdet)

#print axioms rows_k16_n09_000

#print axioms normalized_k16_n09_000

#print axioms height_k16_n09_000

#print axioms evaluate_k16_n09_000

#print axioms chopped_k16_n09_000

#print axioms price_k16_n09_000

#print axioms sheet_k16_n09_000

set_option maxRecDepth 16384 in
theorem units_k16_n09 : 1 = rate 16 7 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k16_n09
    (hdet_k16_n09_000 : (fullMatrix (scaleRows 3600000 z_k16_n09_000)).det = (1807015246179139584000000000:ℤ) / (3600000^9:ℤ)) :
    jac (scaleRows 3600000 z_k16_n09_000) * (normVol 8 * ((250857219669993760824642439226765557744122600000000000000000000000000:ℝ) / treeDenom 9 0 (10^18) 21600000000000000)) ≤ (rate 16 7:ℝ) / 10^14 := by
  calc
    _ ≤ (1:ℝ) / 10^14 := price_k16_n09_000 hdet_k16_n09_000
    _ = _ := by rw [←units_k16_n09]; simp only [Nat.cast_one]

#print axioms units_k16_n09

#print axioms price_group_k16_n09

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k16_n09
    (hf : FiniteKK 16 8)
    {D_k16_n09_000 : Set (cube 8)}
    (hmeas_k16_n09_000 : MeasurableSet D_k16_n09_000)
    (hasc_k16_n09_000 : D_k16_n09_000 ⊆ ascending 8)
    (hgeom_k16_n09_000 : ∀ x ∈ D_k16_n09_000, densityKK 16 x ≠ 0 → ExtD.holds 16 (finish x) ExtD.parents9_0 ∧ ExtD.rankAt (zeta 16) (finish x) 9 ∧ readsCut 16 (finish x) (ExtD.rankFlag 9 0))
    (hdet_k16_n09_000 : (fullMatrix (scaleRows 3600000 z_k16_n09_000)).det = (1807015246179139584000000000:ℤ) / (3600000^9:ℤ)) :
    sheet 16 (shell (scaleRows 3600000 z_k16_n09_000) ∩ D_k16_n09_000) ≤ (rate 16 7:ℝ) / 10^14 := by
  calc
    _ ≤ (1:ℝ) / 10^14 := sheet_k16_n09_000 hf hmeas_k16_n09_000 hasc_k16_n09_000 hgeom_k16_n09_000 hdet_k16_n09_000
    _ = _ := by rw [←units_k16_n09]; simp only [Nat.cast_one]

#print axioms sheet_group_k16_n09

end
end PrimeGap37.ExtM

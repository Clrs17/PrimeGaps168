import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k15_n07_000 : intRows 7 := ![![3600000,3600000,3600000,3600000,3600000,3600000,3600000],![2992752,3701208,3701208,3701208,3701208,3701208,3701208],![3346980,3346980,3701208,3701208,3701208,3701208,3701208],![3465056,3465056,3465056,3701208,3701208,3701208,3701208],![3524094,3524094,3524094,3524094,3701208,3701208,3701208],![3524094,3524094,3524094,3524094,3524094,3789765,3789765],![3524094,3524094,3524094,3524094,3524094,3524094,4055436]]

def a_k15_n07_000 : digs 7 := ![-632016000000000000,-632016000000000000,-632016000000000000,-632016000000000000,-632016000000000000,-632016000000000000,-632016000000000000]

def plan_k15_n07_000 : MidPlan 7 1 := (.node 1 6 .leaf .leaf)

theorem rows_k15_n07_000 : ∀ i, ∑ j, z_k15_n07_000 i j = 25200000 := by
  decide +kernel

theorem normalized_k15_n07_000 : normalized (scaleRows 25200000 z_k15_n07_000) :=
  normalized_of_rows (by decide) rows_k15_n07_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n07_000 : a_k15_n07_000 = fun i => ExtD.bitHeight 15 5214401853277568295361350912147455 7 0 25200000 (z_k15_n07_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n07_000 : wideNumer (10^18) plan_k15_n07_000 25200000 z_k15_n07_000 a_k15_n07_000 = some 333397650640383093704090260915080934686720000000000000000000000000 := by
  decide +kernel

theorem chopped_k15_n07_000 : Chopped (scaleRows 25200000 z_k15_n07_000) (scaleVec 151200000000000000 (fun i => ExtD.bitHeight 15 5214401853277568295361350912147455 7 0 25200000 (z_k15_n07_000 i))) ((333397650640383093704090260915080934686720000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 151200000000000000) := by
  rw [←height_k15_n07_000]
  exact run_wide (by decide) (by decide) evaluate_k15_n07_000

theorem price_k15_n07_000 (hdet : (fullMatrix (scaleRows 25200000 z_k15_n07_000)).det = (5334099181244444056507222644622540800000:ℤ) / (25200000^7:ℤ)) :
    jac (scaleRows 25200000 z_k15_n07_000) * (normVol 6 * ((333397650640383093704090260915080934686720000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 151200000000000000)) ≤
      (415205631:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n07_000 hdet (by decide +kernel)

theorem sheet_k15_n07_000 (hf : FiniteKK 15 6) {D_k15_n07_000 : Set (cube 6)} (hmeas : MeasurableSet D_k15_n07_000)
    (hasc : D_k15_n07_000 ⊆ ascending 6) (hgeom : ∀ x ∈ D_k15_n07_000, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents7_2 ∧ ExtD.rankAt (zeta 15) (finish x) 7 ∧ readsCut 15 (finish x) (ExtD.rankFlag 7 0))
    (hdet : (fullMatrix (scaleRows 25200000 z_k15_n07_000)).det = (5334099181244444056507222644622540800000:ℤ) / (25200000^7:ℤ)) :
    sheet 15 (shell (scaleRows 25200000 z_k15_n07_000) ∩ D_k15_n07_000) ≤ (415205631:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n07_000 25200000 z_k15_n07_000 (fun i => ExtD.bitHeight 15 5214401853277568295361350912147455 7 0 25200000 (z_k15_n07_000 i)) = some 333397650640383093704090260915080934686720000000000000000000000000 := by
    rw [←height_k15_n07_000]
    exact evaluate_k15_n07_000
  have htracks : tracks 15 D_k15_n07_000 (scaleRows 25200000 z_k15_n07_000) (scaleVec 151200000000000000 (fun i => ExtD.bitHeight 15 5214401853277568295361350912147455 7 0 25200000 (z_k15_n07_000 i))) := by
    exact ExtD.family7_tracks (k := 15) (T := 5214401853277568295361350912147455) (q := 7) (r := 0)
      (P := ExtD.parents7_2) (d := 25200000) (Z := z_k15_n07_000) (D := D_k15_n07_000)
      (by decide) (by decide) (by decide) ExtD.parents7_2_link
      (by decide) normalized_k15_n07_000 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 25200000) (e := 151200000000000000)
    (c := 333397650640383093704090260915080934686720000000000000000000000000) (A := fun i => ExtD.bitHeight 15 5214401853277568295361350912147455 7 0 25200000 (z_k15_n07_000 i)) (Z := z_k15_n07_000) (D := D_k15_n07_000) (t := plan_k15_n07_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n07_000 htracks
  exact hp.trans (price_k15_n07_000 hdet)

#print axioms rows_k15_n07_000

#print axioms normalized_k15_n07_000

#print axioms height_k15_n07_000

#print axioms evaluate_k15_n07_000

#print axioms chopped_k15_n07_000

#print axioms price_k15_n07_000

#print axioms sheet_k15_n07_000

set_option maxRecDepth 16384 in
theorem units_k15_n07 : 415205631 = rate 15 5 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k15_n07
    (hdet_k15_n07_000 : (fullMatrix (scaleRows 25200000 z_k15_n07_000)).det = (5334099181244444056507222644622540800000:ℤ) / (25200000^7:ℤ)) :
    jac (scaleRows 25200000 z_k15_n07_000) * (normVol 6 * ((333397650640383093704090260915080934686720000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 151200000000000000)) ≤ (rate 15 5:ℝ) / 10^14 := by
  calc
    _ ≤ (415205631:ℝ) / 10^14 := price_k15_n07_000 hdet_k15_n07_000
    _ = _ := by rw [←units_k15_n07]; simp only [Nat.cast_ofNat]

#print axioms units_k15_n07

#print axioms price_group_k15_n07

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k15_n07
    (hf : FiniteKK 15 6)
    {D_k15_n07_000 : Set (cube 6)}
    (hmeas_k15_n07_000 : MeasurableSet D_k15_n07_000)
    (hasc_k15_n07_000 : D_k15_n07_000 ⊆ ascending 6)
    (hgeom_k15_n07_000 : ∀ x ∈ D_k15_n07_000, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents7_2 ∧ ExtD.rankAt (zeta 15) (finish x) 7 ∧ readsCut 15 (finish x) (ExtD.rankFlag 7 0))
    (hdet_k15_n07_000 : (fullMatrix (scaleRows 25200000 z_k15_n07_000)).det = (5334099181244444056507222644622540800000:ℤ) / (25200000^7:ℤ)) :
    sheet 15 (shell (scaleRows 25200000 z_k15_n07_000) ∩ D_k15_n07_000) ≤ (rate 15 5:ℝ) / 10^14 := by
  calc
    _ ≤ (415205631:ℝ) / 10^14 := sheet_k15_n07_000 hf hmeas_k15_n07_000 hasc_k15_n07_000 hgeom_k15_n07_000 hdet_k15_n07_000
    _ = _ := by rw [←units_k15_n07]; simp only [Nat.cast_ofNat]

#print axioms sheet_group_k15_n07

end
end PrimeGap37.ExtM

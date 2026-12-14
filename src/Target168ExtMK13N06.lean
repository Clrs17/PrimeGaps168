import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k13_n06_000 : intRows 6 := ![![432580,432580,432580,432580,432580,837100],![404520,432580,432580,432580,432580,865160],![425565,425565,425565,425565,425565,872175],![418550,418550,432580,432580,432580,865160],![421356,421356,421356,438192,438192,859548],![425565,425565,425565,425565,446610,851130]]

def a_k13_n06_000 : digs 6 := ![-279201324000000000,-280033022400000000,-280240947000000000,-280033022400000000,-279866682720000000,-279617173200000000]

def plan_k13_n06_000 : MidPlan 6 2 := (.node 0 1 (.node 1 5 .leaf .leaf) (.node 0 2 .leaf .leaf))

theorem rows_k13_n06_000 : ∀ i, ∑ j, z_k13_n06_000 i j = 3000000 := by
  decide +kernel

theorem normalized_k13_n06_000 : normalized (scaleRows 3000000 z_k13_n06_000) :=
  normalized_of_rows (by decide) rows_k13_n06_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k13_n06_000 : a_k13_n06_000 = fun i => ExtD.bitHeight 13 282673666818047 5 5 3000000 (z_k13_n06_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k13_n06_000 : wideNumer (10^18) plan_k13_n06_000 3000000 z_k13_n06_000 a_k13_n06_000 = some 24817457377782912378600088626652072142346267299942400000000000000 := by
  decide +kernel

theorem chopped_k13_n06_000 : Chopped (scaleRows 3000000 z_k13_n06_000) (scaleVec 18000000000000000 (fun i => ExtD.bitHeight 13 282673666818047 5 5 3000000 (z_k13_n06_000 i))) ((24817457377782912378600088626652072142346267299942400000000000000:ℝ) / treeDenom 6 2 (10^18) 18000000000000000) := by
  rw [←height_k13_n06_000]
  exact run_wide (by decide) (by decide) evaluate_k13_n06_000

theorem price_k13_n06_000 (hdet : (fullMatrix (scaleRows 3000000 z_k13_n06_000)).det = (-2935500204474311220000000000:ℤ) / (3000000^6:ℤ)) :
    jac (scaleRows 3000000 z_k13_n06_000) * (normVol 5 * ((24817457377782912378600088626652072142346267299942400000000000000:ℝ) / treeDenom 6 2 (10^18) 18000000000000000)) ≤
      (11952709479:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k13_n06_000 hdet (by decide +kernel)

theorem sheet_k13_n06_000 (hf : FiniteKK 13 5) {D_k13_n06_000 : Set (cube 5)} (hmeas : MeasurableSet D_k13_n06_000)
    (hasc : D_k13_n06_000 ⊆ ascending 5) (hgeom : ∀ x ∈ D_k13_n06_000, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents6_2 ∧ ExtD.rankAt (zeta 13) (finish x) 5 ∧ readsCut 13 (finish x) (ExtD.rankFlag 6 5))
    (hdet : (fullMatrix (scaleRows 3000000 z_k13_n06_000)).det = (-2935500204474311220000000000:ℤ) / (3000000^6:ℤ)) :
    sheet 13 (shell (scaleRows 3000000 z_k13_n06_000) ∩ D_k13_n06_000) ≤ (11952709479:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k13_n06_000 3000000 z_k13_n06_000 (fun i => ExtD.bitHeight 13 282673666818047 5 5 3000000 (z_k13_n06_000 i)) = some 24817457377782912378600088626652072142346267299942400000000000000 := by
    rw [←height_k13_n06_000]
    exact evaluate_k13_n06_000
  have htracks : tracks 13 D_k13_n06_000 (scaleRows 3000000 z_k13_n06_000) (scaleVec 18000000000000000 (fun i => ExtD.bitHeight 13 282673666818047 5 5 3000000 (z_k13_n06_000 i))) := by
    exact ExtD.family6_tracks (k := 13) (T := 282673666818047) (q := 5) (r := 5)
      (P := ExtD.parents6_2) (d := 3000000) (Z := z_k13_n06_000) (D := D_k13_n06_000)
      (by decide) (by decide) (by decide) ExtD.parents6_2_link
      (by decide) normalized_k13_n06_000 hasc hgeom
  have hp := price_wide (k := 13) (P := (10^18 : ℤ)) (d := 3000000) (e := 18000000000000000)
    (c := 24817457377782912378600088626652072142346267299942400000000000000) (A := fun i => ExtD.bitHeight 13 282673666818047 5 5 3000000 (z_k13_n06_000 i)) (Z := z_k13_n06_000) (D := D_k13_n06_000) (t := plan_k13_n06_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k13_n06_000 htracks
  exact hp.trans (price_k13_n06_000 hdet)

#print axioms rows_k13_n06_000

#print axioms normalized_k13_n06_000

#print axioms height_k13_n06_000

#print axioms evaluate_k13_n06_000

#print axioms chopped_k13_n06_000

#print axioms price_k13_n06_000

#print axioms sheet_k13_n06_000

set_option maxRecDepth 16384 in
theorem units_k13_n06 : 11952709479 = rate 13 4 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k13_n06
    (hdet_k13_n06_000 : (fullMatrix (scaleRows 3000000 z_k13_n06_000)).det = (-2935500204474311220000000000:ℤ) / (3000000^6:ℤ)) :
    jac (scaleRows 3000000 z_k13_n06_000) * (normVol 5 * ((24817457377782912378600088626652072142346267299942400000000000000:ℝ) / treeDenom 6 2 (10^18) 18000000000000000)) ≤ (rate 13 4:ℝ) / 10^14 := by
  calc
    _ ≤ (11952709479:ℝ) / 10^14 := price_k13_n06_000 hdet_k13_n06_000
    _ = _ := by rw [←units_k13_n06]; simp only [Nat.cast_ofNat]

#print axioms units_k13_n06

#print axioms price_group_k13_n06

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k13_n06
    (hf : FiniteKK 13 5)
    {D_k13_n06_000 : Set (cube 5)}
    (hmeas_k13_n06_000 : MeasurableSet D_k13_n06_000)
    (hasc_k13_n06_000 : D_k13_n06_000 ⊆ ascending 5)
    (hgeom_k13_n06_000 : ∀ x ∈ D_k13_n06_000, densityKK 13 x ≠ 0 → ExtD.holds 13 (finish x) ExtD.parents6_2 ∧ ExtD.rankAt (zeta 13) (finish x) 5 ∧ readsCut 13 (finish x) (ExtD.rankFlag 6 5))
    (hdet_k13_n06_000 : (fullMatrix (scaleRows 3000000 z_k13_n06_000)).det = (-2935500204474311220000000000:ℤ) / (3000000^6:ℤ)) :
    sheet 13 (shell (scaleRows 3000000 z_k13_n06_000) ∩ D_k13_n06_000) ≤ (rate 13 4:ℝ) / 10^14 := by
  calc
    _ ≤ (11952709479:ℝ) / 10^14 := sheet_k13_n06_000 hf hmeas_k13_n06_000 hasc_k13_n06_000 hgeom_k13_n06_000 hdet_k13_n06_000
    _ = _ := by rw [←units_k13_n06]; simp only [Nat.cast_ofNat]

#print axioms sheet_group_k13_n06

end
end PrimeGap37.ExtM

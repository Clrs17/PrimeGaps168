import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k12_n07_000 : intRows 7 := ![![7200000,7200000,7200000,7200000,7200000,7200000,7200000],![6998544,7233576,7233576,7233576,7233576,7233576,7233576],![7116060,7116060,7233576,7233576,7233576,7233576,7233576],![7155232,7155232,7155232,7233576,7233576,7233576,7233576],![7174818,7174818,7174818,7174818,7233576,7233576,7233576],![7174818,7174818,7174818,7174818,7174818,7262955,7262955],![7174818,7174818,7174818,7174818,7174818,7174818,7351092]]

def a_k12_n07_000 : digs 7 := ![-10361736000000000000,-10361736000000000000,-10361736000000000000,-10361736000000000000,-10361736000000000000,-10361736000000000000,-10361736000000000000]

def plan_k12_n07_000 : MidPlan 7 1 := (.node 1 6 .leaf .leaf)

theorem rows_k12_n07_000 : ∀ i, ∑ j, z_k12_n07_000 i j = 50400000 := by
  decide +kernel

theorem normalized_k12_n07_000 : normalized (scaleRows 50400000 z_k12_n07_000) :=
  normalized_of_rows (by decide) rows_k12_n07_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k12_n07_000 : a_k12_n07_000 = fun i => ExtD.bitHeight 12 5214401853277568295361350912147455 7 7 50400000 (z_k12_n07_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k12_n07_000 : wideNumer (10^18) plan_k12_n07_000 50400000 z_k12_n07_000 a_k12_n07_000 = some 89140553808984921094954610962581371658129408000000000000000000000000 := by
  decide +kernel

theorem chopped_k12_n07_000 : Chopped (scaleRows 50400000 z_k12_n07_000) (scaleVec 302400000000000000 (fun i => ExtD.bitHeight 12 5214401853277568295361350912147455 7 7 50400000 (z_k12_n07_000 i))) ((89140553808984921094954610962581371658129408000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 302400000000000000) := by
  rw [←height_k12_n07_000]
  exact run_wide (by decide) (by decide) evaluate_k12_n07_000

theorem price_k12_n07_000 (hdet : (fullMatrix (scaleRows 50400000 z_k12_n07_000)).det = (14222494128369542244310419428966400000:ℤ) / (50400000^7:ℤ)) :
    jac (scaleRows 50400000 z_k12_n07_000) * (normVol 6 * ((89140553808984921094954610962581371658129408000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 302400000000000000)) ≤
      (578124:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k12_n07_000 hdet (by decide +kernel)

theorem sheet_k12_n07_000 (hf : FiniteKK 12 6) {D_k12_n07_000 : Set (cube 6)} (hmeas : MeasurableSet D_k12_n07_000)
    (hasc : D_k12_n07_000 ⊆ ascending 6) (hgeom : ∀ x ∈ D_k12_n07_000, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents7_2 ∧ ExtD.rankAt (zeta 12) (finish x) 7 ∧ readsCut 12 (finish x) (ExtD.rankFlag 7 7))
    (hdet : (fullMatrix (scaleRows 50400000 z_k12_n07_000)).det = (14222494128369542244310419428966400000:ℤ) / (50400000^7:ℤ)) :
    sheet 12 (shell (scaleRows 50400000 z_k12_n07_000) ∩ D_k12_n07_000) ≤ (578124:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k12_n07_000 50400000 z_k12_n07_000 (fun i => ExtD.bitHeight 12 5214401853277568295361350912147455 7 7 50400000 (z_k12_n07_000 i)) = some 89140553808984921094954610962581371658129408000000000000000000000000 := by
    rw [←height_k12_n07_000]
    exact evaluate_k12_n07_000
  have htracks : tracks 12 D_k12_n07_000 (scaleRows 50400000 z_k12_n07_000) (scaleVec 302400000000000000 (fun i => ExtD.bitHeight 12 5214401853277568295361350912147455 7 7 50400000 (z_k12_n07_000 i))) := by
    exact ExtD.family7_tracks (k := 12) (T := 5214401853277568295361350912147455) (q := 7) (r := 7)
      (P := ExtD.parents7_2) (d := 50400000) (Z := z_k12_n07_000) (D := D_k12_n07_000)
      (by decide) (by decide) (by decide) ExtD.parents7_2_link
      (by decide) normalized_k12_n07_000 hasc hgeom
  have hp := price_wide (k := 12) (P := (10^18 : ℤ)) (d := 50400000) (e := 302400000000000000)
    (c := 89140553808984921094954610962581371658129408000000000000000000000000) (A := fun i => ExtD.bitHeight 12 5214401853277568295361350912147455 7 7 50400000 (z_k12_n07_000 i)) (Z := z_k12_n07_000) (D := D_k12_n07_000) (t := plan_k12_n07_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k12_n07_000 htracks
  exact hp.trans (price_k12_n07_000 hdet)

#print axioms rows_k12_n07_000

#print axioms normalized_k12_n07_000

#print axioms height_k12_n07_000

#print axioms evaluate_k12_n07_000

#print axioms chopped_k12_n07_000

#print axioms price_k12_n07_000

#print axioms sheet_k12_n07_000

set_option maxRecDepth 16384 in
theorem units_k12_n07 : 578124 = rate 12 5 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k12_n07
    (hdet_k12_n07_000 : (fullMatrix (scaleRows 50400000 z_k12_n07_000)).det = (14222494128369542244310419428966400000:ℤ) / (50400000^7:ℤ)) :
    jac (scaleRows 50400000 z_k12_n07_000) * (normVol 6 * ((89140553808984921094954610962581371658129408000000000000000000000000:ℝ) / treeDenom 7 1 (10^18) 302400000000000000)) ≤ (rate 12 5:ℝ) / 10^14 := by
  calc
    _ ≤ (578124:ℝ) / 10^14 := price_k12_n07_000 hdet_k12_n07_000
    _ = _ := by rw [←units_k12_n07]; simp only [Nat.cast_ofNat]

#print axioms units_k12_n07

#print axioms price_group_k12_n07

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k12_n07
    (hf : FiniteKK 12 6)
    {D_k12_n07_000 : Set (cube 6)}
    (hmeas_k12_n07_000 : MeasurableSet D_k12_n07_000)
    (hasc_k12_n07_000 : D_k12_n07_000 ⊆ ascending 6)
    (hgeom_k12_n07_000 : ∀ x ∈ D_k12_n07_000, densityKK 12 x ≠ 0 → ExtD.holds 12 (finish x) ExtD.parents7_2 ∧ ExtD.rankAt (zeta 12) (finish x) 7 ∧ readsCut 12 (finish x) (ExtD.rankFlag 7 7))
    (hdet_k12_n07_000 : (fullMatrix (scaleRows 50400000 z_k12_n07_000)).det = (14222494128369542244310419428966400000:ℤ) / (50400000^7:ℤ)) :
    sheet 12 (shell (scaleRows 50400000 z_k12_n07_000) ∩ D_k12_n07_000) ≤ (rate 12 5:ℝ) / 10^14 := by
  calc
    _ ≤ (578124:ℝ) / 10^14 := sheet_k12_n07_000 hf hmeas_k12_n07_000 hasc_k12_n07_000 hgeom_k12_n07_000 hdet_k12_n07_000
    _ = _ := by rw [←units_k12_n07]; simp only [Nat.cast_ofNat]

#print axioms sheet_group_k12_n07

end
end PrimeGap37.ExtM

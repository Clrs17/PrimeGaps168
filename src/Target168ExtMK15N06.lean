import Target168ExtMCore

/-! target168_gateaudit_price.md §§5, 11–12. Original high parent data; generated privately from target168_gateaudit_high_tree.py. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset
open RoughLabel (zeta)

def z_k15_n06_000 : intRows 6 := ![![440620,440620,440620,440620,440620,796900],![356280,440620,440620,440620,440620,881240],![419535,419535,419535,419535,419535,902325],![398450,398450,440620,440620,440620,881240],![406884,406884,406884,457488,457488,864372],![419535,419535,419535,419535,482790,839070]]

def a_k15_n06_000 : digs 6 := ![-62541828000000000,-69130468800000000,-70777629000000000,-69130468800000000,-67812740640000000,-65836148400000000]

def plan_k15_n06_000 : MidPlan 6 2 := (.node 0 1 (.node 1 5 .leaf .leaf) (.node 0 2 .leaf .leaf))

theorem rows_k15_n06_000 : ∀ i, ∑ j, z_k15_n06_000 i j = 3000000 := by
  decide +kernel

theorem normalized_k15_n06_000 : normalized (scaleRows 3000000 z_k15_n06_000) :=
  normalized_of_rows (by decide) rows_k15_n06_000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem height_k15_n06_000 : a_k15_n06_000 = fun i => ExtD.bitHeight 15 282673666818047 5 0 3000000 (z_k15_n06_000 i) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem evaluate_k15_n06_000 : wideNumer (10^18) plan_k15_n06_000 3000000 z_k15_n06_000 a_k15_n06_000 = some 1459430063569035144764029922131796064714383133772800000000000000 := by
  decide +kernel

theorem chopped_k15_n06_000 : Chopped (scaleRows 3000000 z_k15_n06_000) (scaleVec 18000000000000000 (fun i => ExtD.bitHeight 15 282673666818047 5 0 3000000 (z_k15_n06_000 i))) ((1459430063569035144764029922131796064714383133772800000000000000:ℝ) / treeDenom 6 2 (10^18) 18000000000000000) := by
  rw [←height_k15_n06_000]
  exact run_wide (by decide) (by decide) evaluate_k15_n06_000

theorem price_k15_n06_000 (hdet : (fullMatrix (scaleRows 3000000 z_k15_n06_000)).det = (-720131428113422862780000000000:ℤ) / (3000000^6:ℤ)) :
    jac (scaleRows 3000000 z_k15_n06_000) * (normVol 5 * ((1459430063569035144764029922131796064714383133772800000000000000:ℝ) / treeDenom 6 2 (10^18) 18000000000000000)) ≤
      (172433648400:ℝ) / 10^14 := by
  exact parent_price (by decide) (by decide) (by decide) normalized_k15_n06_000 hdet (by decide +kernel)

theorem sheet_k15_n06_000 (hf : FiniteKK 15 5) {D_k15_n06_000 : Set (cube 5)} (hmeas : MeasurableSet D_k15_n06_000)
    (hasc : D_k15_n06_000 ⊆ ascending 5) (hgeom : ∀ x ∈ D_k15_n06_000, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents6_2 ∧ ExtD.rankAt (zeta 15) (finish x) 5 ∧ readsCut 15 (finish x) (ExtD.rankFlag 6 0))
    (hdet : (fullMatrix (scaleRows 3000000 z_k15_n06_000)).det = (-720131428113422862780000000000:ℤ) / (3000000^6:ℤ)) :
    sheet 15 (shell (scaleRows 3000000 z_k15_n06_000) ∩ D_k15_n06_000) ≤ (172433648400:ℝ) / 10^14 := by
  have heval : wideNumer (10^18) plan_k15_n06_000 3000000 z_k15_n06_000 (fun i => ExtD.bitHeight 15 282673666818047 5 0 3000000 (z_k15_n06_000 i)) = some 1459430063569035144764029922131796064714383133772800000000000000 := by
    rw [←height_k15_n06_000]
    exact evaluate_k15_n06_000
  have htracks : tracks 15 D_k15_n06_000 (scaleRows 3000000 z_k15_n06_000) (scaleVec 18000000000000000 (fun i => ExtD.bitHeight 15 282673666818047 5 0 3000000 (z_k15_n06_000 i))) := by
    exact ExtD.family6_tracks (k := 15) (T := 282673666818047) (q := 5) (r := 0)
      (P := ExtD.parents6_2) (d := 3000000) (Z := z_k15_n06_000) (D := D_k15_n06_000)
      (by decide) (by decide) (by decide) ExtD.parents6_2_link
      (by decide) normalized_k15_n06_000 hasc hgeom
  have hp := price_wide (k := 15) (P := (10^18 : ℤ)) (d := 3000000) (e := 18000000000000000)
    (c := 1459430063569035144764029922131796064714383133772800000000000000) (A := fun i => ExtD.bitHeight 15 282673666818047 5 0 3000000 (z_k15_n06_000 i)) (Z := z_k15_n06_000) (D := D_k15_n06_000) (t := plan_k15_n06_000)
    (by decide) hf hmeas (by decide) (by decide) heval normalized_k15_n06_000 htracks
  exact hp.trans (price_k15_n06_000 hdet)

#print axioms rows_k15_n06_000

#print axioms normalized_k15_n06_000

#print axioms height_k15_n06_000

#print axioms evaluate_k15_n06_000

#print axioms chopped_k15_n06_000

#print axioms price_k15_n06_000

#print axioms sheet_k15_n06_000

set_option maxRecDepth 16384 in
theorem units_k15_n06 : 172433648400 = rate 15 4 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem price_group_k15_n06
    (hdet_k15_n06_000 : (fullMatrix (scaleRows 3000000 z_k15_n06_000)).det = (-720131428113422862780000000000:ℤ) / (3000000^6:ℤ)) :
    jac (scaleRows 3000000 z_k15_n06_000) * (normVol 5 * ((1459430063569035144764029922131796064714383133772800000000000000:ℝ) / treeDenom 6 2 (10^18) 18000000000000000)) ≤ (rate 15 4:ℝ) / 10^14 := by
  calc
    _ ≤ (172433648400:ℝ) / 10^14 := price_k15_n06_000 hdet_k15_n06_000
    _ = _ := by rw [←units_k15_n06]; simp only [Nat.cast_ofNat]

#print axioms units_k15_n06

#print axioms price_group_k15_n06

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sheet_group_k15_n06
    (hf : FiniteKK 15 5)
    {D_k15_n06_000 : Set (cube 5)}
    (hmeas_k15_n06_000 : MeasurableSet D_k15_n06_000)
    (hasc_k15_n06_000 : D_k15_n06_000 ⊆ ascending 5)
    (hgeom_k15_n06_000 : ∀ x ∈ D_k15_n06_000, densityKK 15 x ≠ 0 → ExtD.holds 15 (finish x) ExtD.parents6_2 ∧ ExtD.rankAt (zeta 15) (finish x) 5 ∧ readsCut 15 (finish x) (ExtD.rankFlag 6 0))
    (hdet_k15_n06_000 : (fullMatrix (scaleRows 3000000 z_k15_n06_000)).det = (-720131428113422862780000000000:ℤ) / (3000000^6:ℤ)) :
    sheet 15 (shell (scaleRows 3000000 z_k15_n06_000) ∩ D_k15_n06_000) ≤ (rate 15 4:ℝ) / 10^14 := by
  calc
    _ ≤ (172433648400:ℝ) / 10^14 := sheet_k15_n06_000 hf hmeas_k15_n06_000 hasc_k15_n06_000 hgeom_k15_n06_000 hdet_k15_n06_000
    _ = _ := by rw [←units_k15_n06]; simp only [Nat.cast_ofNat]

#print axioms sheet_group_k15_n06

end
end PrimeGap37.ExtM

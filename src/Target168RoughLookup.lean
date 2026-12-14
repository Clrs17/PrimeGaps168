import Target168GateAuditPrice
import Target168RoughSchedule

/-! Source: formal/Target168RoughLookup.lean. Only unused imports are pruned. -/
noncomputable section
namespace PrimeGap37.RoughLookup
open RoughPrice
open Finset
def numer (k : ℕ) := (range k).sup (fun i => rawB (i+1))
def table : List ℕ :=
  [0,3033,36239,156359,442989,878073,9321369,10384616,11492390,
    12455034,13977486,15422617,16876888,18756398,21948124,24442018,
    26015690,27861622,76300000]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem price_table : (List.range 19).map numer = table := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem section_table :
    (List.range 18).map sectionT = RoughSchedule.grid.map Prod.fst := by decide +kernel

attribute [local irreducible] rawB rawT sectionT in
theorem price_at {k : ℕ} (hk : k ≤ 18) : boundB k = table[k]! / (10:ℝ)^8 := by
  have h : k < (List.range 19).length := by simp; omega
  change (numer k : ℝ) / (10:ℝ)^8 = _
  have he : k < ((List.range 19).map numer).length := by simpa only [List.length_map] using h
  rw [←price_table,getElem!_pos ((List.range 19).map numer) k he,List.getElem_map,List.getElem_range]

attribute [local irreducible] sectionT in
theorem section_at {k : ℕ} (hk : k < 18) : sectionT k = (RoughSchedule.grid[k]!).1 := by
  have hg : k < RoughSchedule.grid.length := hk
  have h : k < ((List.range 18).map sectionT).length := by simpa using hk
  have g : k < (RoughSchedule.grid.map Prod.fst).length := by simpa using hg
  have he := congrArg (fun t : List ℕ => t[k]!) section_table
  change ((List.range 18).map sectionT)[k]! = (RoughSchedule.grid.map Prod.fst)[k]! at he
  rw [getElem!_pos ((List.range 18).map sectionT) k h,getElem!_pos (RoughSchedule.grid.map Prod.fst) k g,List.getElem_map,List.getElem_range,
    List.getElem_map] at he
  rw [getElem!_pos RoughSchedule.grid k hg]
  exact he

theorem final_price : boundB 18 = 0.763 := by
  rw [price_at (by decide : 18 ≤ 18)]
  norm_num [table]

theorem price_range {k : ℕ} (hk : k ≤ 18) : 0 ≤ boundB k ∧ boundB k ≤ 0.763 := by
  constructor
  · rw [←firstBound]
    exact monoB (Nat.zero_le _)
  exact (monoB hk).trans_eq final_price

#print axioms price_table
#print axioms section_table
#print axioms price_at
#print axioms section_at
#print axioms final_price
#print axioms price_range
end PrimeGap37.RoughLookup
end

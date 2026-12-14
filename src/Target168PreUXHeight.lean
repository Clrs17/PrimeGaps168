import Target168PreUXColumns
import Target168PreUMiddle

/-! Use the scheduled row itself, including the 0th single row,
and the unchanged B1 slack. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open GateAuditCenter (Test)
open ExtT PreU RoughSchedule
variable {j k x : ℕ} {T : Test}

theorem height_row (T : Test) : height T = read (actualRow T).2.1 := by
  cases T with
  | inner | last => norm_num [height,actualRow,RoughSchedule.read]
  | single t =>
    cases t with
    | zero =>
      change (0.4:ℝ) = (400000:ℝ)/1000000
      norm_num
    | succ t => rfl

theorem height_range (hl : ExtY.Legal T j k) : 0.4 ≤ height T ∧ height T ≤ 0.44858 := by
  rw [height_row]
  have h := valid_grid _ (actualRow_spec hl).1
  exact ⟨h.2.2.1,h.2.2.2.1⟩

theorem cutoff_range (hl : ExtY.Legal T j k) (hx : 1 ≤ x) :
    0 ≤ cutoff T x ∧ cutoff T x ≤ (x:ℝ)^(0.2:ℝ) ∧ cutoff T x ≤ x := by
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hc : cutoff T x ≤ (x:ℝ)^(0.2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [(height_range hl).1])
  exact ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,hc,hc.trans
    ((Real.rpow_le_rpow_of_exponent_le hx1 (show (0.2:ℝ) ≤ 1 by norm_num)).trans_eq
      (Real.rpow_one _))⟩

theorem size_slack (T : Test) :
    1/2-b1Sigma0 (read (actualRow T).2.1) ≤ height T := by
  rw [height_row,b1Sigma0,micro]
  linarith

#print axioms height_row
#print axioms height_range
#print axioms cutoff_range
#print axioms size_slack
end PrimeGap37.PreUX

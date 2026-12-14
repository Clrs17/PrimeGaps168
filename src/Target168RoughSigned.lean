import Target168RoughCellPrice
import Target168HelmCertReplayCharges

/-! target168_rough_dice.md §1, last display. Price the complete square
    with the same 37 erasures and the original denominator 37*h^37. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughDice
open Helmert.SmallTail
open Helmert.SmallGram

def finiteBase := ∑ y ∈ range 1422, uniform 36 (40*y) * jointUnit .original phi theta y
attribute [local irreducible] phi theta

theorem row_floor {y : ℕ} (hy : y ≤ 1421) :
    uniform 36 (40*y) * jointUnit .original phi theta y ≤ byIndex y := by
  apply price_floor hy
  rintro x rfl
  exact physical_average hy

theorem signed_lower : finiteBase ≤ signedBase := by
  rw [signedBase_sum]
  exact sum_le_sum fun _ h => row_floor (Nat.le_of_lt_succ (mem_range.mp h))

#print axioms row_floor
#print axioms signed_lower
end PrimeGap37.RoughDice
end

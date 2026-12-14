import Target168ExtJValueI0
import Target168ExtJValueI1
import Target168ExtJValueI2
import Target168ExtJValueI3
import Target168ExtJValueJ0
import Target168ExtJValueJ1
import Target168ExtJValueJ2
import Target168ExtJValueJ3
import Target168ExtJValueK0
import Target168ExtJValueK1
import Target168ExtJValueK2
import Target168ExtJValueK3
/-! The 12 exact receipt equalities. This module is independent of the
downstream cost and of the final proof assembly. -/
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

theorem rawI_all (p : Row) : rawI p = readoutI p := by
  fin_cases p
  · exact valueI0
  · exact valueI1
  · exact valueI2
  · exact valueI3
#print axioms rawI_all

theorem rawJ_all (p : Row) : rawJ p = readoutJ p := by
  fin_cases p
  · exact valueJ0
  · exact valueJ1
  · exact valueJ2
  · exact valueJ3
#print axioms rawJ_all

theorem rawK_all (p : Row) : rawK p = readoutK p := by
  fin_cases p
  · exact valueK0
  · exact valueK1
  · exact valueK2
  · exact valueK3
#print axioms rawK_all

theorem all_rows :
    (∀ p, rawI p = readoutI p) ∧ (∀ p, rawJ p = readoutJ p) ∧
    (∀ p, rawK p = readoutK p) :=
  ⟨rawI_all, rawJ_all, rawK_all⟩
#print axioms all_rows

end
end PrimeGap37.ExtJ

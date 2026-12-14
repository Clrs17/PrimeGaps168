import Target168ExtIPilotD
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtI
open RoughCost RoughPack Helmert.SmallGram
set_option Elab.async false
set_option maxHeartbeats 500000000
set_option maxRecDepth 700000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 350

theorem lineD0 : oneRow .den words ExtJ.erased convBits 0 = slotD00 := by
  have h : ∀ f : Helmert.SmallGram.Slot → ℤ,
      ExtL.total9 (fun t => if t ≤ (0 : Slot) then (ExtL.multiplicity (0,t):ℤ) * f t else 0) =
        f 0 := by
    intro f
    rw [ExtL.total9_eq,sum_eq_single 0]
    · simp [ExtL.multiplicity]
    · intro i _ hi
      exact ite_eq_right (fun h => hi (le_antisymm h (Fin.zero_le i)))
    · exact fun h => (h (mem_univ _)).elim
  exact (h (contribution .den words ExtJ.erased convBits 0)).trans slotD00_eq
#print axioms lineD0

end PrimeGap37.ExtI
end

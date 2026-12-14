import Target168ExtKFail
import Target168ExtLAudit

/-! Package Z1.  The two versions of the same rows in
research/dhl37/target168_rough_packed.md §3 use different pattern matching.
Identify the three entire rows, then reuse the certified integer contractions. -/
namespace PrimeGap37.PreKN
attribute [local irreducible] RoughWitness.weight RoughWitness.profile

theorem sameRow (r : Fin 3) : ExtK.U r = ExtL.U r := by
  funext j
  fin_cases r
  · change ExtK.Urow0 j = ExtL.row0 j
    rcases j with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | j))))))) <;> rfl
  · change ExtK.Urow1 j = ExtL.row1 j
    rcases j with _ | (_ | (_ | (_ | (_ | (_ | j))))) <;> rfl
  · change ExtK.Urow2 j = ExtL.row2 j
    rcases j with _ | (_ | (_ | (_ | (_ | j)))) <;> rfl

theorem sameMatrix (r : Fin 3) (l t : Helmert.SmallGram.Slot) :
    ExtK.matrix (ExtK.U r) l t = ExtL.matrix r l t := by
  unfold ExtK.matrix ExtL.matrix
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [ExtK.pairWord, ExtL.pairWord, sameRow]

attribute [local irreducible] ExtK.matrix ExtL.matrix

theorem sameGram (r : Fin 3) (l t : Helmert.SmallGram.Slot) :
    ExtK.G (ExtK.U r) l t = ExtL.G r l t := by
  unfold ExtK.G ExtL.G
  rw [sameMatrix r l t, sameMatrix r 0 0, sameMatrix r l 0, sameMatrix r 0 t]

attribute [local irreducible] ExtK.G ExtL.G
set_option maxRecDepth 8192 in
theorem sameContraction (r : Fin 3) : ExtK.T (ExtK.U r) = ExtL.T r := by
  unfold ExtK.T ExtL.T
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold ExtK.pairSum
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ => ?_
  rw [sameGram]

theorem integerBound (r : Fin 3) : ExtK.integerBound r := by
  unfold ExtK.integerBound
  rw [sameContraction]
  fin_cases r
  · exact ExtL.three_caps.1
  · exact ExtL.three_caps.2.1
  · exact ExtL.three_caps.2.2

/-- All 45 lower gates, with the original physical failure and scaling. -/
theorem fail_le_tinyMass : RoughChoice.fail ≤ RoughBook.tinyMass :=
  ExtK.fail_le_tinyMass (integerBound 0) (integerBound 1) (integerBound 2)

#print axioms sameRow
#print axioms sameMatrix
#print axioms sameGram
#print axioms sameContraction
#print axioms integerBound
#print axioms fail_le_tinyMass
end PrimeGap37.PreKN

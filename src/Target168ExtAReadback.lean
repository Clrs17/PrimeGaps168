import Target168ExtAWeights

/-! Exact public readback. See target168_rough_integer.md §8 and
target168_rough_physical.md §3. Slot and physical positions stay distinct. -/
set_option Elab.async false
namespace PrimeGap37.ExtA
open Helmert.SmallGram (Slot decimalCell)
open RoughCost (charsR readPacked)

theorem profile_bytes :
    (profileText == charsR 42 12798 profileCode) = true := by
  rw [profile_expansion, beq_self_eq_true]

theorem profile_string :
    profileSource = String.ofList (charsR 42 12798 profileCode) :=
  Eq.trans profile_literal (congrArg String.ofList profile_expansion)

theorem profile_cell (l : Slot) (j : ℕ) (h : j ≤ 1421) :
    RoughWitness.profile l j = decimalCell profileSource (1422*l.val + j) := by
  unfold RoughWitness.profile
  exact (ite_eq_left h).trans rfl

theorem read_profiles (l : Slot) {j : ℕ} (hj : j ≤ 1421) :
    RoughWitness.profile l j = readPacked 42 profileCode (1422*l.val + j) := by
  rw [profile_cell l j hj, profile_string]
  have hl : l.val < 9 := l.isLt
  exact RoughCost.read_chars (by omega) (Or.inl rfl)

#print axioms profile_bytes
#print axioms profile_string
#print axioms profile_cell
#print axioms read_profiles

theorem weight_bytes :
    (weightText == charsR 50 12798 weightCode) = true := by
  rw [weight_expansion, beq_self_eq_true]

theorem weight_string :
    weightSource = String.ofList (charsR 50 12798 weightCode) :=
  Eq.trans weight_literal (congrArg String.ofList weight_expansion)

theorem weight_cell (l : Slot) (j : ℕ) (h : j ≤ 1421) :
    RoughWitness.weight l j = decimalCell weightSource (9*j + l.val) := by
  unfold RoughWitness.weight
  exact (ite_eq_left h).trans rfl

theorem read_weights (l : Slot) {j : ℕ} (hj : j ≤ 1421) :
    RoughWitness.weight l j = readPacked 50 weightCode (9*j + l.val) := by
  rw [weight_cell l j hj, weight_string]
  have hl : l.val < 9 := l.isLt
  exact RoughCost.read_chars (by omega) (Or.inr rfl)

#print axioms weight_bytes
#print axioms weight_string
#print axioms weight_cell
#print axioms read_weights

end PrimeGap37.ExtA

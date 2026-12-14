import Target168ExtAReadback
import Target168HelmCertReplayReverse

/-! target168_rough_integer.md §§2,8. The ranges are obtained on the
    original integer tables before using any of the packed products. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtA
open Helmert.SmallGram
variable {j : ℕ}

attribute [local irreducible] RoughWitness.profile RoughWitness.weight
  RoughMass.word profileCode weightCode

theorem profile_cap (l : Slot) {j : ℕ} (hj : j ≤ 1421) :
    |RoughWitness.profile l j| ≤ 2^41 := by
  rw [read_profiles l hj]
  exact RoughCost.read_limit 41 _ _

theorem weight_cap (l : Slot) {j : ℕ} (hj : j ≤ 1421) :
    |RoughWitness.weight l j| ≤ 2^49 := by
  rw [read_weights l hj]
  exact RoughCost.read_limit 49 _ _

theorem word_cap {j : ℕ} (_hj : j ≤ 1421) : RoughMass.word j ≤ 2^108 := by
  rw [RoughMass.word]
  exact min_le_left _ _

theorem summand_cap (l : Slot) {y : ℕ} (h : y+j ≤ 1421) :
    |RoughWitness.profile 0 j * RoughWitness.weight l (y+j)| ≤ 2^90 := by
  rw [abs_mul]
  exact (mul_le_mul (profile_cap _ (show j ≤ 1421 by omega)) (weight_cap l h)
    (abs_nonneg _) (by norm_num)).trans (by decide)

theorem erasure_sum {y : ℕ} (h : y+j ≤ 1421) : |eraseTail j y| ≤ 9*2^90 := by
  rw [eraseTail]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have e (l : Slot) (_hl : l ∈ univ) :
      |RoughWitness.profile l j * RoughWitness.weight l (y+j)| ≤ 2^90 := by
    rw [abs_mul]
    exact (mul_le_mul (profile_cap _ (show j ≤ 1421 by omega)) (weight_cap l h)
      (abs_nonneg _) (by norm_num)).trans (by decide)
  refine (sum_le_sum e).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_rfl

theorem eraseLocal_cap (l : Slot) {y : ℕ} (h : y+j ≤ 1421) :
    |eraseLocal j l y| ≤ 45*2^90 := by
  have h₁ := mul_le_mul_of_nonneg_left (summand_cap l h) (by norm_num : (0:ℤ) ≤ 36)
  have h₂ : |if l = 0 then eraseTail j y else 0| ≤ 9*2^90 := by
    split
    · exact erasure_sum h
    norm_num
  rw [eraseLocal,mul_assoc]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℤ) ≤ 36)]
  exact (add_le_add h₁ h₂).trans (by decide)

theorem erase_cap (l : Slot) {y : ℕ} (hy : y ≤ 1421) :
    |eraseWord l y| ≤ 2^214 := by
  rw [eraseWord]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (j : ℕ) (hj : j ∈ range (1421-y+1)) :
      |(RoughMass.word j:ℤ) * eraseLocal j l y| ≤ 2^108*(45*2^90) := by
    have hj' := mem_range.mp hj
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    have hw : (RoughMass.word j:ℤ) ≤ 2^108 := by
      exact_mod_cast word_cap (show j ≤ 1421 by omega)
    exact mul_le_mul hw (eraseLocal_cap l (by omega)) (abs_nonneg _) (by norm_num)
  refine (sum_le_sum h).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  have hn : ((1421-y+1:ℕ):ℤ) ≤ 1422 := by omega
  exact (mul_le_mul_of_nonneg_right hn (by norm_num : (0:ℤ) ≤ 2^108*(45*2^90))).trans
    (by decide)

/-- The three actual input bounds used by the reverse matrix argument.
No numeric or analytic hypotheses are required. -/
theorem originalBounds : OriginalBounds where
  profile_ok l j hj := profile_cap (j:=j) l hj
  weight_ok l j hj := weight_cap (j:=j) l hj
  erase_ok l y hy := erase_cap (y:=y) l hy

#print axioms originalBounds
#print axioms profile_cap
#print axioms weight_cap
#print axioms word_cap
#print axioms summand_cap
#print axioms erasure_sum
#print axioms eraseLocal_cap
#print axioms erase_cap
end PrimeGap37.ExtA
end

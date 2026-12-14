import Target168RoughMassLog

/-! target168_rough_mass.md. Dyadic upward rounding of the original
    cell cap. The denominator and the summation endpoints are exact. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughMass
open Helmert.SmallTail (W step cap mass mass_bounds step_pos)
open Helmert.SmallGram (uniform_mass mass_unit)
variable {j : ℕ}

def raw (j : ℕ) := high (j+1) - low j
def U (j : ℕ) : ℕ := min base ⌈raw j * base⌉₊
def upper (j : ℕ) : ℝ := U j / (base:ℝ)
def lower (j : ℕ) : ℝ := if j ≤ 748 then 1 else max (1/4) (upper j - delta)

theorem actual (j : ℕ) : mass j = R (j+1) - R j := by
  rw [mass,R,R,Nat.cast_add,Nat.cast_one,sub_div]

theorem raw_bound (hj : j ≤ 1421) :
    mass j ≤ raw j ∧ raw j ≤ mass j + 2*eps := by
  have hk : j ≤ 1422 := by omega
  have hl : j+1 ≤ 1422 := by omega
  obtain ⟨ha,hb⟩ := primitive_bounds hk
  obtain ⟨hc,hd⟩ := primitive_bounds hl
  rw [raw,actual]
  exact ⟨sub_le_sub hd ha, by linarith only [hb,hc,spread hk,spread hl]⟩

theorem raw_pos (hj : j ≤ 1421) : 0 < raw j :=
  (by norm_num : (0:ℝ) < 1/4).trans_le ((uniform_mass hj).trans (raw_bound hj).1)

theorem U_le (j : ℕ) : U j ≤ base := min_le_left _ _

theorem upper_le_one (j : ℕ) : upper j ≤ 1 :=
  (div_le_one base_pos).mpr (by exact_mod_cast U_le j)

theorem mass_le (hj : j ≤ 1421) : mass j ≤ upper j := by
  rw [upper,U,le_div_iff₀ base_pos,Nat.cast_min]
  apply le_min
  · exact mul_le_of_le_one_left base_pos.le (mass_bounds hj).2
  exact (mul_le_mul_of_nonneg_right (raw_bound hj).1 base_pos.le).trans (Nat.le_ceil _)

theorem accurate (hj : j ≤ 1421) : upper j ≤ mass j + delta := by
  have h : (U j:ℝ) ≤ raw j * base + 1 := by
    refine le_trans (Nat.cast_le.mpr (min_le_right _ _)) ?_
    exact (Nat.ceil_lt_add_one (mul_pos (raw_pos hj) base_pos).le).le
  have hd : 3*eps ≤ delta := by norm_num [eps,base,delta]
  have hh := div_le_div_of_nonneg_right h base_pos.le
  rw [add_div,mul_div_cancel_right₀ _ base_pos.ne'] at hh
  change upper j ≤ raw j + eps at hh
  linarith only [hh,hd,(raw_bound hj).2]

theorem one_case (hj : j ≤ 748) : upper j = 1 :=
  le_antisymm (upper_le_one j) ((mass_unit hj).symm.le.trans (mass_le (by omega)))

theorem lower_le (hj : j ≤ 1421) : lower j ≤ mass j := by
  rw [lower]
  split
  next h => exact (mass_unit h).symm.le
  exact max_le (uniform_mass hj) (sub_le_iff_le_add.mpr (accurate hj))

theorem pointwise (hj : j ≤ 1421) :
    1/4 ≤ lower j ∧ lower j ≤ mass j ∧ mass j ≤ upper j ∧ upper j ≤ 1 ∧
    upper j - lower j ≤ delta := by
  refine ⟨?_,lower_le hj,mass_le hj,upper_le_one j,?_⟩
  · rw [lower]
    split
    · norm_num
    exact le_max_left _ _
  rw [lower]
  split
  next h => rw [one_case h,sub_self]; exact delta_pos.le
  exact sub_le_comm.mpr (le_max_right _ _)

theorem error (hj : j ≤ 1421) : |upper j - mass j| ≤ delta := by
  rw [abs_of_nonneg (sub_nonneg.mpr (mass_le hj))]
  linarith only [accurate hj]

#print axioms actual
#print axioms raw_bound
#print axioms raw_pos
#print axioms U_le
#print axioms upper_le_one
#print axioms mass_le
#print axioms accurate
#print axioms one_case
#print axioms lower_le
#print axioms pointwise
#print axioms error
end PrimeGap37.RoughMass
end

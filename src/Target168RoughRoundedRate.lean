import Target168RoughCounts

/-! target168_rough_integer.md §2. The two possible micro-positions
    read the same price. This uses all 720 bins, with the last retained
    cell at physical endpoint 29140. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughCost
open Helmert.SmallTail
open Helmert.SmallGram
open RoughMass (upper delta delta_pos mass_le upper_le_one)
open RoughDice (uniform finiteBase)
variable {k j : ℕ}

open RoughDice (Face Throws total offered)
open RoughPrice (physical)

def avgWord (y : ℕ) : ℤ :=
  ∑ i ∈ range 720, (paired i:ℤ) * rate (20*y+i+1)
def avgDiv : ℕ := 40^36 * scale
def gridRate (y : ℕ) : ℝ := avgWord y / (avgDiv:ℝ)

attribute [local irreducible] count digit paired rate RoughPrice.physical
theorem by_pair (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (2*n+1), f i) =
      f 0 + ∑ i ∈ range n, (f (2*i+1)+f (2*i+2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ]
    ring

theorem both_rates {y i : ℕ} (hy : y ≤ 1421) (hi : i < 720) :
    offered (40*y + (2*i+1)) = physical (20*y+i+1) ∧
    offered (40*y + (2*i+2)) = physical (20*y+i+1) := by
  unfold offered
  constructor <;> apply congrArg physical <;> omega

theorem paired_formula {y : ℕ} (hy : y ≤ 1421) :
    RoughDice.raw 36 (40*y) =
    ∑ i ∈ range 720, (paired i:ℝ) * physical (20*y+i+1) := by
  have h := grouped (fun s => offered (40*y+s))
  rw [RoughDice.raw,h,by_pair 720,count_zero,Nat.cast_zero,zero_mul,zero_add]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  obtain ⟨ha,hb⟩ := both_rates hy hi'
  rw [paired,verified_digit (by omega : 2*i+1 < 1441),
    verified_digit (by omega : 2*i+2 < 1441),Nat.cast_add,ha,hb,add_mul]

theorem avg_floor {y : ℕ} (hy : y ≤ 1421) :
    (avgWord y:ℝ) ≤ scale * RoughDice.raw 36 (40*y) := by
  rw [avgWord,Int.cast_sum,paired_formula hy,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Int.cast_mul,Int.cast_natCast,mul_left_comm (scale:ℝ)]
  exact mul_le_mul_of_nonneg_left (rate_floor _) (Nat.cast_nonneg _)

theorem avgDiv_pos : 0 < (avgDiv:ℝ) := by
  have h := scale_pos
  rw [avgDiv,Nat.cast_mul]
  positivity

theorem grid_le {y : ℕ} (hy : y ≤ 1421) : gridRate y ≤ uniform 36 (40*y) := by
  rw [gridRate,uniform]
  refine (div_le_div_of_nonneg_right (avg_floor hy) avgDiv_pos.le).trans ?_
  rw [avgDiv,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm (scale:ℝ),
    mul_div_mul_right _ _ scale_pos.ne']

def roundedN := step * ∑ x ∈ activeCells 36, gridRate (size x) * roundedLabel x

theorem roundedN_le : roundedN ≤ upperN := by
  rw [roundedN,upperN,activeCells,sum_filter,sum_filter]
  apply mul_le_mul_of_nonneg_left _ step_pos.le
  refine sum_le_sum fun x _ => ?_
  split
  · exact mul_le_mul_of_nonneg_right (grid_le (by assumption))
      (mul_nonneg (vol_nonneg x) (sq_nonneg _))
  exact le_rfl

theorem exact_lower (hd : upperD ≤ RoughBook.denom) :
    roundedN - 42337501915 / (10:ℝ)^30 ≤ finiteBase :=
  (sub_le_sub roundedN_le loss_le).trans (transfer_N hd)

#print axioms by_pair
#print axioms both_rates
#print axioms paired_formula
#print axioms avg_floor
#print axioms avgDiv_pos
#print axioms grid_le
#print axioms roundedN_le
#print axioms exact_lower
end PrimeGap37.RoughCost
end

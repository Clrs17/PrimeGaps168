import Target168RoughUpperN
import Target168RoughLookup

/-! target168_rough_integer.md §2. Integer floor of each true physical
    input, including negative outer prices. The reader uses the actual
    stored difference word through RoughPrice.units, with no monotonicity
    or formula assumption on a replacement table. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughCost
open Helmert.SmallTail hiding fee
open Helmert.SmallGram hiding delta
open RoughMass (upper delta delta_pos mass_le upper_le_one)
open RoughDice (uniform finiteBase)
variable {k j : ℕ}

open RoughPrice (physical boundB fee opening ticks units auxCost)
open RoughLookup (numer)
def scale : ℕ := 2^96
def primeBase : ℕ := 10^8 * 2^28
def paidUnits (i : ℕ) :=
  ∑ a ∈ range 18, ticks a i * (numer (a+1) - numer a)
def rate (j : ℕ) : ℤ :=
  if j ≤ 26248 then
    ((primeBase * scale:ℕ):ℤ) / ((primeBase + paidUnits (10*j):ℕ):ℤ)
  else
    (-((996000*89000+4000*208000:ℤ)*2^28*scale)) /
      ((208000*89000*units ((j-26249)/2):ℕ):ℤ)

attribute [local irreducible] units RoughPrice.rawB
theorem scale_pos : 0 < (scale:ℝ) := by unfold scale; positivity
theorem numer_step (k : ℕ) : numer k ≤ numer (k+1) :=
  sup_mono (range_mono (Nat.le_succ k))

theorem paid_cast (i : ℕ) : (paidUnits i:ℝ) = primeBase * fee i := by
  rw [paidUnits,Nat.cast_sum,fee,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Nat.cast_mul,Nat.cast_sub (numer_step a),opening]
  have eq (k : ℕ) : boundB k = (numer k:ℝ) / (10:ℝ)^8 := rfl
  rw [eq,eq,primeBase]
  push_cast
  ring

theorem inner_ratio (j : ℕ) :
    (((primeBase * scale:ℕ):ℤ):ℝ) / ((primeBase + paidUnits j:ℕ):ℝ) =
    scale * RoughPrice.inner j := by
  have hp : (primeBase:ℝ) ≠ 0 := by unfold primeBase; positivity
  push_cast
  rw [paid_cast,show (primeBase:ℝ) + primeBase*fee j = primeBase*(1+fee j) by ring,
    mul_div_mul_left _ _ hp,RoughPrice.inner]
  ring

theorem outer_ratio (j : ℕ) :
    ((-((996000*89000+4000*208000:ℤ)*2^28*scale):ℤ):ℝ) /
      ((208000*89000*units j:ℕ):ℝ) = scale * RoughPrice.outer j := by
  rw [RoughPrice.outer,auxCost]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem div_floor (n : ℤ) (d : ℕ) : n / (d:ℤ) = ⌊(n:ℝ)/(d:ℝ)⌋ := by
  rw [←Rat.floor_intCast_div_natCast,←Rat.floor_cast (α:=ℝ),Rat.cast_div,
    Rat.cast_intCast,Rat.cast_natCast]

theorem rate_eq (j : ℕ) : rate j = ⌊(scale:ℝ) * physical j⌋ := by
  rw [rate,physical]
  split
  · rw [div_floor,inner_ratio]
  rw [div_floor,outer_ratio]

theorem rate_floor (j : ℕ) : (rate j:ℝ) ≤ scale * physical j := by
  rw [rate_eq]
  exact Int.floor_le _

#print axioms scale_pos
#print axioms numer_step
#print axioms paid_cast
#print axioms inner_ratio
#print axioms outer_ratio
#print axioms div_floor
#print axioms rate_eq
#print axioms rate_floor
end PrimeGap37.RoughCost
end

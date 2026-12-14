import Target168RoughFastRate
import Target168RoughPriceCount
import Target168RoughReverse

/-! target168_rough_integer.md §9. One polynomial product for the
    entire signed price. At the last 290 retained indices the readout
    degree is between 720 and 6500, inclusive. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughCost
open RoughPrice (ticks sectionT units)
open RoughLookup (numer table)
variable {k j y i : ℕ}

open RoughPack
set_option maxRecDepth 100000

def ratePoly := direct 6500 fun i => rate (22640+i)
def pairPoly := back 719 fun i => (paired i:ℤ)
def convPoly := ratePoly * pairPoly
def position (y : ℕ) := 20*(y-1132)+720

attribute [local irreducible] rate paired digit ratePoly pairPoly convPoly direct back
theorem flat_avg (hy : y < 1132) : avgWord y = avgDiv := by
  have he (i : ℕ) (hi : i ∈ range 720) :
      (paired i:ℤ)*rate (20*y+i+1) = (paired i:ℤ)*scale := by
    have := mem_range.mp hi
    rw [free_rate (by omega)]
  rw [avgWord,sum_congr rfl he,←sum_mul,←Nat.cast_sum,all_dice,avgDiv,Nat.cast_mul]

theorem mono_term (hl : 1132 ≤ y) (hy : y ≤ 1421) (hi : i < 720) :
    (ratePoly*Polynomial.monomial (719-i) (paired i:ℤ)).coeff (position y) =
    (paired i:ℤ) * rate (20*y+i+1) := by
  let d := position y - (719-i)
  have he : d+(719-i) = position y := by unfold d position; omega
  have hr : 22640+d = 20*y+i+1 := by unfold d position; omega
  have hd : d ≤ 6500 := by omega
  have hu := Polynomial.coeff_mul_monomial ratePoly (719-i) d (paired i:ℤ)
  rw [he,show ratePoly.coeff d = rate (22640+d) by rw [ratePoly,direct_coeff _ hd],hr,mul_comm (rate _)] at hu
  exact hu

theorem price_coeff (hl : 1132 ≤ y) (hy : y ≤ 1421) :
    convPoly.coeff (position y) = avgWord y := by
  rw [convPoly,pairPoly,back,mul_sum,Polynomial.finsetSum_coeff,avgWord]
  exact sum_congr rfl fun _ hi => mono_term hl hy (mem_range.mp hi)

theorem rate_small : Small ratePoly 6500 (2^127) := by
  intro i hi
  rw [ratePoly,direct_coeff _ hi]
  exact rate_bound (by omega)

theorem pair_coeff (hi : i ≤ 6500) :
    pairPoly.coeff i = if i < 720 then (paired (719-i):ℤ) else 0 := by
  by_cases h : i < 720
  · rw [ite_eq_left h,pairPoly,back_coeff _ (show i ≤ 719 by omega)]
  rw [ite_eq_right h,pairPoly,back,Polynomial.finsetSum_coeff]
  refine sum_eq_zero fun t _ => ?_
  rw [Polynomial.coeff_monomial]
  split
  · omega
  rfl

theorem pair_small : Small pairPoly 6500 (2^192) := by
  intro i hi
  rw [pair_coeff hi]
  split
  · exact pair_bound (by omega)
  norm_num

def priceRadix : ℕ := 2^336
theorem price_small {i : ℕ} (hi : i ≤ 6500) :
    |convPoly.coeff i| < half priceRadix :=
  by
    rw [convPoly]
    exact ((rate_small.mul pair_small) _ hi).trans_lt (by decide +kernel)

#print axioms flat_avg
#print axioms mono_term
#print axioms price_coeff
#print axioms rate_small
#print axioms pair_coeff
#print axioms pair_small
#print axioms price_small
end PrimeGap37.RoughCost
end

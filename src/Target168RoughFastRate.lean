import Target168RoughUnits
import Target168RoughRoundedRate

/-! target168_rough_integer.md §§8,9. Use exactly the two frozen
    integer tables after the verified minimum and maximum operations. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughCost
open RoughPrice (ticks sectionT units)
open RoughLookup (numer table)
variable {k j y i : ℕ}

def census (j : ℕ) : ℕ → ℕ
 | 0 => 0
 | a+1 => census j a +
    codePrice (((RoughSchedule.grid[a]!).1 - 10*j - 262480)/20) * (table[a+1]! - table[a]!)

def quoteRate (j : ℕ) : ℤ :=
  if j ≤ 23356 then scale else if j ≤ 26248 then
    ((primeBase * scale:ℕ):ℤ) / ((primeBase + census j 18:ℕ):ℤ)
  else
    (-((996000*89000+4000*208000:ℤ)*2^28*scale)) /
      ((208000*89000*codePrice ((j-26249)/2):ℕ):ℤ)

attribute [local irreducible] codePrice units numer sectionT
theorem read_numer (hj : j ≤ 18) : numer j = table[j]! := by
  have h : j < (List.range 19).length := by simp; omega
  have he : j < ((List.range 19).map numer).length := by simpa only [List.length_map] using h
  rw [←RoughLookup.price_table,getElem!_pos ((List.range 19).map numer) j he,List.getElem_map,List.getElem_range]

theorem census_eq (j : ℕ) (hk : k ≤ 18) :
    census j k = ∑ a ∈ range k, ticks a (10*j) * (numer (a+1)-numer a) := by
  induction k with
  | zero => rw [census,range_zero,sum_empty]
  | succ k ih =>
    rw [census,ih (by omega),sum_range_succ,ticks,RoughFlag.cutoff,RoughFlag.first,
      RoughLookup.section_at (by omega : k < 18),units_code,read_numer hk,
      read_numer (by omega : k ≤ 18)]

theorem free_census (hj : j ≤ 23356) : paidUnits (10*j) = 0 := by
  apply sum_eq_zero
  intro a _
  have h : 524960 ≤ sectionT a := by
    have he : sectionT 0 = 524960 := RoughLookup.section_at (by decide : 0 < 18)
    exact he.ge.trans (RoughPrice.monoT (Nat.zero_le _))
  rw [ticks,RoughFlag.cutoff,RoughFlag.first,RoughPrice.beyond _ (by omega),zero_mul]

theorem free_rate (hj : j ≤ 23356) : rate j = scale := by
  rw [rate,ite_eq_left (by omega),free_census hj]
  decide +kernel

theorem quote_rate (j : ℕ) : quoteRate j = rate j := by
  by_cases hj : j ≤ 23356
  · rw [quoteRate,ite_eq_left hj,free_rate hj]
  rw [quoteRate,ite_eq_right hj,rate,paidUnits,←census_eq j (le_refl 18),units_code]

#print axioms read_numer
#print axioms census_eq
#print axioms free_census
#print axioms free_rate
#print axioms quote_rate
end PrimeGap37.RoughCost
end

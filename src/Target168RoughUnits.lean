import Target168RoughReadPrices

/-! target168_rough_integer.md §8. Check every adjacent difference on
    the original array. This is what permits the direct price reader. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughCost
open Helmert.SmallGram
variable {q z n j i : ℕ}

open RoughPrice (units dropAt beyond)
def quoteAt (j : ℕ) := readPacked 50 priceCode j
def codePrice (j : ℕ) : ℕ := if j < 1446 then (quoteAt j).toNat else 0
def checkPrices : Bool :=
  (List.range 1446).all fun j => decide (1 ≤ quoteAt j ∧
    (j+1 < 1446 → quoteAt (j+1) ≤ quoteAt j))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 50000 in
theorem all_prices : checkPrices = true := by decide +kernel

attribute [local irreducible] quoteAt priceCode
theorem quote_mono (hj : j < 1446) :
    1 ≤ quoteAt j ∧ (j+1 < 1446 → quoteAt (j+1) ≤ quoteAt j) := by
  have h := all_prices
  rw [checkPrices,List.all_eq_true] at h
  exact of_decide_eq_true (h j (List.mem_range.mpr hj))

theorem entry_eq (hj : j < 1446) :
    RoughWitness.priceNumerator ⟨j,hj⟩ = quoteAt j := by
  rw [quoteAt]
  exact read_prices ⟨j,hj⟩

theorem paid_diff (hj : j < 1446) :
    (dropAt j:ℤ) = -(codePrice (j+1):ℤ) - -(codePrice j:ℤ) := by
  rw [dropAt,dite_eq_left hj,codePrice,codePrice,ite_eq_left hj]
  have h := quote_mono hj
  by_cases hn : j+1 < 1446
  · rw [dite_eq_left hn,ite_eq_left hn,entry_eq,entry_eq]
    have h' := quote_mono hn
    omega
  rw [dite_eq_right hn,ite_eq_right hn,entry_eq]
  omega

theorem units_code (j : ℕ) : units j = codePrice j := by
  by_cases hj : j < 1446
  · have hs : (range 1446).filter (j ≤ ·) = Ico j 1446 := by
      ext i
      simp only [mem_filter,mem_range,mem_Ico,and_comm]
    rw [units,hs]
    have h := sum_Ico_sub (fun i => -(codePrice i:ℤ)) hj.le
    have e : codePrice 1446 = 0 := by rw [codePrice,ite_eq_right (by omega)]
    rw [e,Nat.cast_zero,neg_zero,zero_sub,neg_neg] at h
    apply Int.ofNat_inj.mp
    rw [Nat.cast_sum,←h]
    exact sum_congr rfl fun i hi => paid_diff (mem_Ico.mp hi).2
  rw [beyond j (by omega),codePrice,ite_eq_right hj]

theorem units_read (j : ℕ) : units j =
    if j < 1446 then (readPacked 50 priceCode j).toNat else 0 := by
  rw [units_code,codePrice,quoteAt]

#print axioms all_prices
#print axioms quote_mono
#print axioms entry_eq
#print axioms paid_diff
#print axioms units_code
#print axioms units_read
end PrimeGap37.RoughCost
end

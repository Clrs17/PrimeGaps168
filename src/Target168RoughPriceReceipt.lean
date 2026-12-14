import Target168RoughIntegerReceipt
import Target168HelmCertReplayDyadic

/-! target168_rough_integer.md §§2,4,6. This is the very same integer
    erasure as in the marked rows. Its real scale is 36*2^192. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughCost
open Helmert.SmallTail hiding profile scaled
open Helmert.SmallGram
open RoughMass (upper)
variable {k j : ℕ}

def nWord := ∑ y ∈ range 1422, avgWord y * pairSum 36 y eraseWord
attribute [local irreducible] eraseWord wordMass pairSum radix avgWord avgDiv gridRate

theorem erase_scale : (eraseScale:ℝ) = 36 * (radix:ℝ) := by
  exact_mod_cast (show eraseScale = 36 * radix by decide +kernel)

theorem reprice (l : Slot) (y : ℕ) :
    (eraseWord l y:ℝ) = 36 * (radix:ℝ) * withGrid upper l y := by
  rw [eraseWord_real,erase_scale,roundRows]
  have h : (fun j => (wordMass j:ℝ)) = upper := funext wordMass_real
  rw [h]

theorem paid_square {y : ℕ} (hy : y ≤ 1421) :
    (pairSum 36 y eraseWord : ℝ) = 36 * (radix:ℝ)^38 * boxSum 36 y (withGrid upper) := by
  have h := word_at_level 36 hy reprice
  rw [Nat.cast_ofNat] at h
  exact mul_left_cancel₀ (by norm_num : (36:ℝ) ≠ 0) (h.trans (by ring))

theorem nWord_real : (nWord:ℝ) = nDiv * roundedN := by
  rw [←erase_sum,←mul_assoc,nDiv_scale,nWord,Int.cast_sum,mul_sum]
  refine sum_congr rfl fun y hy => ?_
  have h : (avgWord y:ℝ) = (avgDiv:ℝ) * gridRate y := by
    rw [gridRate,mul_div_cancel₀ _ avgDiv_pos.ne']
  rw [Int.cast_mul,h,paid_square (Nat.le_of_lt_succ (mem_range.mp hy))]
  ring

theorem both_values (hd : dWord ≤ readD) (hn : readN ≤ nWord) :
    D ≤ RoughBook.denom ∧ RoughChoice.numerator ≤ RoughDice.finiteBase := by
  refine ⟨upper_D.trans (D_endpoint hd),N_endpoint hd ?_⟩
  rw [←nWord_real]
  exact_mod_cast hn

#print axioms erase_scale
#print axioms reprice
#print axioms paid_square
#print axioms nWord_real
#print axioms both_values
end PrimeGap37.RoughCost
end

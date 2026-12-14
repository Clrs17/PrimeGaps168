import Target168RoughPricePoly

/-! target168_rough_integer.md §9. Recover exactly avgWord including
    negative values by a single offset on the shortened product. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughCost
open RoughPrice (ticks sectionT units)
open RoughLookup (numer table)
variable {k j y i : ℕ}

open RoughPack
set_option maxRecDepth 100000
def rateBits :=
  padded priceRadix 6501 13 (fun i => quoteRate (22640+i))
def pairedBits :=
  padded priceRadix 720 10 (fun i => (countPair (719-i):ℤ))
def convBits := (rateBits*pairedBits) % (priceRadix:ℤ)^6501
def priceBits (y : ℕ) : ℤ :=
  if y < 1132 then avgDiv else center priceRadix (position y) convBits

attribute [local irreducible] priceRadix rateBits pairedBits rate paired countPair convPoly ratePoly pairPoly convBits direct back
theorem rate_encoded :
    rateBits ≡ ratePoly.eval (priceRadix:ℤ) [ZMOD (priceRadix:ℤ)^6501] := by
  rw [rateBits]
  refine padded_eval _ _ _ (by decide) fun i hi => ?_
  rw [quote_rate,ratePoly,direct_coeff _ (show i ≤ 6500 by omega)]

theorem paired_encoded :
    pairedBits ≡ pairPoly.eval (priceRadix:ℤ) [ZMOD (priceRadix:ℤ)^6501] := by
  have h : pairedBits = padded priceRadix 6501 13
      (fun i => if i < 720 then (countPair (719-i):ℤ) else 0) := by
    rw [pairedBits,padded_eq _ _ (by decide),padded_eq _ _ (by decide)]
    simp only [ite_mul,zero_mul,←sum_filter]
    have he : (range 6501).filter (· < 720) = range 720 := by ext; simp; omega
    rw [he]
  rw [h]
  refine padded_eval _ _ _ (by decide) fun i hi => ?_
  rw [pair_eq,pair_coeff (by omega)]

theorem conv_encoded :
    convBits ≡ convPoly.eval (priceRadix:ℤ) [ZMOD (priceRadix:ℤ)^6501] := by
  rw [convBits,convPoly,Polynomial.eval_mul]
  exact (Int.mod_modEq _ _).trans (rate_encoded.mul paired_encoded)

theorem price_read (hy : y ≤ 1421) : priceBits y = avgWord y := by
  rw [priceBits]
  split
  · exact (flat_avg (by assumption)).symm
  have hl : 1132 ≤ y := by omega
  have he : position y ≤ 6500 := by unfold position; omega
  rw [←price_coeff hl hy]
  exact read_coeff convPoly (by decide +kernel)
    (conv_encoded.of_dvd (pow_dvd_pow _ (show position y+1 ≤ 6501 by omega)))
    (fun _ h => price_small (h.trans he))

#print axioms rate_encoded
#print axioms paired_encoded
#print axioms conv_encoded
#print axioms price_read
end PrimeGap37.RoughCost
end

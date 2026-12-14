import Target168RoughDecimal

/-! target168_rough_integer.md §8. Extraction proposes only a literal and a
    character list. The two equalities are checked by ordinary Lean. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughCost
open Helmert.SmallGram
variable {q z n j i : ℕ}

open Lean in
elab "roughPriceChars%" : term => do
  let d ← getConstInfoDefn ``RoughWitness.priceNumerator
  let some p := d.value.bindingBody!.getAppArgs[0]? | throwError "missing source"
  let source ← getConstInfoDefn p.constName!
  let .lit (.strVal s) := source.value | throwError "expected literal string"
  return toExpr s.toList

set_option maxRecDepth 150000
set_option maxHeartbeats 50000000
open Lean in
elab "roughPriceBits%" : term => do
  let d ← getConstInfoDefn ``RoughWitness.priceNumerator
  let some p := d.value.bindingBody!.getAppArgs[0]? | throwError "missing source"
  let source ← getConstInfoDefn p.constName!
  let .lit (.strVal s) := source.value | throwError "expected literal string"
  let mut r := 0
  for k in [:s.utf8ByteSize/16] do
    let i := s.utf8ByteSize/16 - 1 - k
    let mut j := 0
    for u in [:16] do
      j := j * 10 + (s.toUTF8[16*i+u]!.toNat - 48)
    r := (r <<< 50) + (j + 2^49 - 10^15)
  return toExpr r

def priceCode : ℕ := roughPriceBits%
private def priceText : List Char := roughPriceChars%
private theorem from_prices (j : Fin 1446) : RoughWitness.priceNumerator j =
    decimalCell (String.ofList priceText) j.val := by rfl

theorem price_bytes : (priceText == charsR 50 1446 priceCode) = true := by decide +kernel

attribute [local irreducible] priceText priceCode
theorem read_prices (j : Fin 1446) :
    RoughWitness.priceNumerator j = readPacked 50 priceCode j.val := by
  rw [from_prices,eq_of_beq price_bytes]
  exact read_chars j.isLt (Or.inr rfl)

#print axioms price_bytes
#print axioms read_prices
end PrimeGap37.RoughCost
end

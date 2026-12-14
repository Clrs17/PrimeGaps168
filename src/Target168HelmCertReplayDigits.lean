import Target168HelmCertReplayProjected

section


/-! target168_helmcert_smalltail.md §12.7. Exact decimal witness
decoding, with the same default byte as the original read16. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def decimalCell (s : String) (i : ℕ) : ℤ :=
  let n := (List.range 16).foldl (fun (a j : ℕ) =>
    10*a + ((s.toUTF8[16*i+j]?.getD 48).toNat - 48)) 0
  (n : ℤ) - 1000000000000000

def headCell (l : List UInt8) : ℤ :=
  let n := (List.range 16).foldl (fun (a j : ℕ) =>
    10*a + ((l[j]?.getD 48).toNat - 48)) 0
  (n : ℤ) - 1000000000000000

theorem cell_byte (a : ByteArray) (k : ℕ) : a[k]? = a.data.toList[k]? := by
  rw [Array.getElem?_toList]
  by_cases h : k < a.size
  · rw [getElem?_pos a k h,getElem?_pos a.data k (show k < a.data.size from h)]
    rfl
  rw [getElem?_neg a k h,getElem?_neg a.data k (show ¬ k < a.data.size from h)]

theorem cell_formula (L : List Char) (i : ℕ) :
    decimalCell (String.ofList L) i =
      headCell ((L.flatMap String.utf8EncodeChar).drop (16*i)) := by
  simp only [decimalCell,headCell,cell_byte,String.toUTF8_eq_toByteArray,
    String.ofList,List.utf8Encode,List.toList_data_toByteArray,List.getElem?_drop]

#print axioms cell_byte
#print axioms cell_formula
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §12.7. Only the candidate list
of characters is obtained by elaboration. source_exact and both values
are independently checked by the kernel. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

open RoughWitness (priceNumerator)
open GateAuditFailures (Jfail)

open Lean in
elab "helmCertPriceChars%" : term => do
  let d ← getConstInfoDefn ``RoughWitness.priceNumerator
  let some p := d.value.bindingBody!.getAppArgs[0]? | throwError "missing source"
  let source ← getConstInfoDefn p.constName!
  let .lit (.strVal s) := source.value | throwError "expected literal string"
  return toExpr s.toList

set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
private def frozenPrices : List Char := helmCertPriceChars%

private theorem source_exact (j : Fin 1446) :
    priceNumerator j = decimalCell (String.ofList frozenPrices) j.val := by rfl

private theorem source_word (j : Fin 1446) :
    priceNumerator j =
    headCell ((frozenPrices.flatMap String.utf8EncodeChar).drop (16*j.val)) :=
  (source_exact j).trans (cell_formula _ _)

theorem price545 : priceNumerator ⟨545,by decide⟩ = 1459964669 := by
  rw [source_word]
  decide +kernel

theorem price995 : priceNumerator ⟨995,by decide⟩ = 83825099 := by
  rw [source_word]
  decide +kernel

theorem two_prices : digitPair := ⟨price545.ge,price995.ge⟩

theorem transferred (ht : tableReceipt) :
    signedBase - upperCuts - Jfail fixed / divisor ≤ tierSigned true :=
  checked_book two_prices ht

#print axioms price545
#print axioms price995
#print axioms two_prices
#print axioms transferred
end
end PrimeGap37.Helmert.SmallGram

end

import Target168RoughPriceReceipt
import Target168RoughTransfer
import Target168GateAuditReceipt

/-! target168_20261213_audit.md §8. One and the same denominator
    pays the signed discretization and the marked K correction. -/
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace PrimeGap37.RoughCost
open Helmert.SmallGram
open RoughChoice
open GateAuditSpectrum (ItemPrice scalar_from_items)

theorem margin_values (hs : ItemPrice) (hd : dWord ≤ readD) (hn : readN ≤ nWord)
    (hi : ∀ p, rawI p = readoutI p) (hj : ∀ p, rawJ p = readoutJ p)
    (hk : ∀ p, rawK p = readoutK p) (hf : fail ≤ RoughBook.tinyMass) :
    unit * reserve ≤ margin := by
  obtain ⟨hD,hN⟩ := both_values hd hn
  have ht := transfer_integer hD fun p => integer_from_values p (hi p) (hj p) (hk p)
  exact margin_ge (scalar_from_items hs) ht hN hD hf

theorem conditional_values (hr : Distribution root) (hs : ItemPrice)
    (hd : dWord ≤ readD) (hn : readN ≤ nWord)
    (hi : ∀ p, rawI p = readoutI p) (hj : ∀ p, rawJ p = readoutJ p)
    (hk : ∀ p, rawK p = readoutK p) (hf : fail ≤ RoughBook.tinyMass) :
    liminf (fun n : ℕ =>
      (Nat.nth Nat.Prime (n + 1) : EReal) - (Nat.nth Nat.Prime n : EReal)) atTop ≤ 168 := by
  obtain ⟨hD,hN⟩ := both_values hd hn
  have ht := transfer_integer hD fun p => integer_from_values p (hi p) (hj p) (hk p)
  exact conditional_gap hr (scalar_from_items hs) ht hN hD hf

#print axioms margin_values
#print axioms conditional_values
end PrimeGap37.RoughCost
end

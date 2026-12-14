import Target168ExtIAuditD
import Target168ExtIReadN
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtI
open RoughCost RoughPack Helmert.SmallGram
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
set_option exponentiation.threshold 100000
set_option pp.maxSteps 350

theorem hn : readN ≤ nWord := exactN.ge
theorem comparison : dWord ≤ readD ∧ readN ≤ nWord := ⟨hd,hn⟩
#print axioms exactN
#print axioms hn
#print axioms comparison
#check @comparison
#check RoughCost.both_values hd hn

end PrimeGap37.ExtI
end

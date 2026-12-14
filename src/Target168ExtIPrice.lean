import Target168ExtIFast
import Target168ExtJEF
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtI
open RoughCost RoughPack Helmert.SmallGram
set_option Elab.async false
set_option maxHeartbeats 500000000
set_option maxRecDepth 700000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 350


stageJ rates := rateBits
stageJ pairsCode := pairedBits
stageJ conv := (rates*pairsCode) % (priceRadix:ℤ)^6501
theorem conv_ok : convBits = conv :=
  (congrArg₂ (fun a b : ℤ => (a*b) % (priceRadix:ℤ)^6501) rates_eq pairsCode_eq).trans conv_eq

#print axioms rates_eq
#print axioms pairsCode_eq
#print axioms conv_eq
#print axioms conv_ok

end PrimeGap37.ExtI
end

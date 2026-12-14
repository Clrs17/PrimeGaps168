import Target168ExtIReadD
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

theorem hd : dWord ≤ readD := exactD.le
#print axioms word_cap
#print axioms wordAt_cap
#print axioms exactD
#print axioms hd
#check @hd

end PrimeGap37.ExtI
end

import Target168ExtAProfiles

/-! Fixed witness 2. The second table uses 9*j+l.val, including the last cell. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 300000000
set_option pp.maxSteps 400
namespace PrimeGap37.ExtA
open RoughCost (charsR readPacked)
open Helmert.SmallGram (Slot decimalCell)

certifyExtAWeights

#print axioms weight_literal
#print axioms weight_expansion
end PrimeGap37.ExtA

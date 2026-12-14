import Target168ExtLStage
set_option Elab.async false
set_option maxHeartbeats 500000000
set_option maxRecDepth 700000
set_option pp.maxSteps 500
set_option exponentiation.threshold 100000
namespace PrimeGap37.ExtL
open RoughPack
noncomputable section
proveRowL 2 0
#print axioms eval2_0
end
end PrimeGap37.ExtL

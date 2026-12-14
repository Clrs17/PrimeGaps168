import Target168ExtJRowsK3
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

stageJ narrowK3 := (itemK30 + (itemK31 + (itemK32 + (itemK33 + (itemK34 + (itemK35 + (itemK36 + (itemK37 + (itemK38 + (0)))))))))) % narrowMod row3
theorem heldCompactK3 : orderedPack row3 .K held3 (bitPrice row3 216 eTabVec tagK3) = narrowK3 :=
  (nine_combine row3 .K held3 (bitPrice row3 216 eTabVec tagK3)
    itemK30_eq
    itemK31_eq
    itemK32_eq
    itemK33_eq
    itemK34_eq
    itemK35_eq
    itemK36_eq
    itemK37_eq
    itemK38_eq).trans narrowK3_eq
#print axioms narrowK3_eq
#print axioms heldCompactK3

theorem compactK3 : orderedPack row3 .K (fastAxes row3 cells3) (bitPrice row3 216 eTabVec tagK3) = narrowK3 :=
  (congrArg (fun a => orderedPack row3 .K a (bitPrice row3 216 eTabVec tagK3)) held3_ok).trans heldCompactK3
#print axioms compactK3

end
end PrimeGap37.ExtJ

import Target168ExtIRowsN
import Target168ExtIRowsNEarly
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

stageJ packedN := (literalN0 + (literalN1 + (literalN2 + (literalN3 + (literalN4 + (literalN5 + (literalN6 + (literalN7 + (literalN8 + (0)))))))))) % innerMod .num
theorem packedN_ok : rowSum .num words ExtJ.eTabVec conv = packedN :=
  (rowSum_eq .num words ExtJ.eTabVec conv lineN0_eq
    lineN1_eq lineN2_eq lineN3_eq lineN4_eq lineN5_eq lineN6_eq lineN7_eq lineN8_eq).trans packedN_eq
theorem lastN : readBill .num words packedN = readN := by decide +kernel
theorem exactN : nWord = readN :=
  (readBill_ok .num words_eq conv_ok (e:=ExtJ.eTabVec) (fun i => congrFun ExtJ.eTabVec_ok.symm i) packedN_ok).symm.trans lastN

#print axioms packedN_eq
#print axioms packedN_ok
#print axioms lastN
#print axioms exactN

end PrimeGap37.ExtI
end

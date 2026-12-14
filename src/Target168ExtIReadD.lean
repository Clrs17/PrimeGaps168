import Target168ExtIRowsD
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

stageJ packedD := (slotD00 + (literalD1 + (literalD2 + (literalD3 + (literalD4 + (literalD5 + (literalD6 + (literalD7 + (literalD8 + (0)))))))))) % innerMod .den
theorem packedD_ok : rowSum .den words ExtJ.erased convBits = packedD :=
  (rowSum_eq .den words ExtJ.erased convBits lineD0
    lineD1_eq lineD2_eq lineD3_eq lineD4_eq lineD5_eq lineD6_eq lineD7_eq lineD8_eq).trans packedD_eq
theorem lastD : readBill .den words packedD = readD := by decide +kernel
theorem exactD : dWord = readD :=
  (readBill_ok .den words_eq (v:=convBits) rfl (e:=ExtJ.erased) (fun _ => rfl) packedD_ok).symm.trans lastD

#print axioms packedD_eq
#print axioms packedD_ok
#print axioms lastD
#print axioms exactD

end PrimeGap37.ExtI
end

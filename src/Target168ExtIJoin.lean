import Target168ExtIWord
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

open ExtL (total9)
theorem collapse_nine (f : Slot → ℤ) {w0 w1 w2 w3 w4 w5 w6 w7 w8 : ℤ}
    (h0 : f 0 = w0)
    (h1 : f 1 = w1)
    (h2 : f 2 = w2)
    (h3 : f 3 = w3)
    (h4 : f 4 = w4)
    (h5 : f 5 = w5)
    (h6 : f 6 = w6)
    (h7 : f 7 = w7)
    (h8 : f 8 = w8) :
    total9 f = w0 + (w1 + (w2 + (w3 + (w4 + (w5 + (w6 + (w7 + (w8 + (0))))))))) := by
  simp only [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8]
  rfl
#print axioms collapse_nine

theorem rowSum_eq (r : Bill) (u : ℤ) (e : Slot → ℤ) (v : ℤ)
    {w0 w1 w2 w3 w4 w5 w6 w7 w8 : ℤ}
    (h0 : oneRow r u e v 0 = w0)
    (h1 : oneRow r u e v 1 = w1)
    (h2 : oneRow r u e v 2 = w2)
    (h3 : oneRow r u e v 3 = w3)
    (h4 : oneRow r u e v 4 = w4)
    (h5 : oneRow r u e v 5 = w5)
    (h6 : oneRow r u e v 6 = w6)
    (h7 : oneRow r u e v 7 = w7)
    (h8 : oneRow r u e v 8 = w8) :
    rowSum r u e v = (w0 + (w1 + (w2 + (w3 + (w4 + (w5 + (w6 + (w7 + (w8 + (0)))))))))) % innerMod r :=
  congrArg (fun s : ℤ => s % innerMod r)
    (collapse_nine (oneRow r u e v) h0 h1 h2 h3 h4 h5 h6 h7 h8)
#print axioms rowSum_eq

end PrimeGap37.ExtI
end

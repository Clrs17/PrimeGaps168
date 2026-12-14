import Target168ExtJInteger

/-! Truncated multiplication for the exact signed readouts in §§14.5, 14.8.
The 7104-bit radix is unchanged. A product is needed only modulo d².
Each multiplication below has two operands of at most half the read width
when both arguments have first been reduced to their canonical residues. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
set_option maxHeartbeats 1400000
set_option maxRecDepth 1500
set_option pp.maxSteps 500

theorem center_modEq {b n : ℕ} {z w : ℤ} (h : z ≡ w [ZMOD (b:ℤ)^(n+1)]) :
    center b n z = center b n w := by
  unfold center
  have h' : (z + half b * (((b:ℤ)^(n+1)-1)/((b:ℤ)-1))) % (b:ℤ)^(n+1) =
      (w + half b * (((b:ℤ)^(n+1)-1)/((b:ℤ)-1))) % (b:ℤ)^(n+1) := h.add_right _
  rw [h']

def mulParts (d u v : ℤ) :=
  let a := u % d
  let b := u / d
  let c := v % d
  let e := v / d
  (a*c + d*((a*e + b*c) % d)) % d^2

theorem mulParts_ok (d u v : ℤ) : mulParts d u v ≡ u*v [ZMOD d^2] := by
  unfold mulParts
  refine (Int.mod_modEq _ _).trans ?_
  let a := u%d
  let b := u/d
  let c := v%d
  let e := v/d
  have hu : a + d*b = u := Int.emod_add_mul_ediv u d
  have hv : c + d*e = v := Int.emod_add_mul_ediv v d
  have ht : (a*e+b*c)%d + d*((a*e+b*c)/d) = a*e+b*c := Int.emod_add_mul_ediv _ _
  apply Int.modEq_iff_dvd.mpr
  refine ⟨b*e+(a*e+b*c)/d, ?_⟩
  change u*v - (a*c + d*((a*e+b*c)%d)) = _
  rw [← hu, ← hv]
  linear_combination -d * ht

def mulLo (d u v : ℤ) := mulParts d (u%d^2) (v%d^2)
theorem mulLo_ok (d u v : ℤ) : mulLo d u v ≡ u*v [ZMOD d^2] :=
  (mulParts_ok _ _ _).trans ((Int.mod_modEq _ _).mul (Int.mod_modEq _ _))

def squares (d z : ℤ) : ℕ → ℤ
  | 0 => z % d^2
  | i+1 => let y := squares d z i; mulLo d y y

theorem squares_ok (d z : ℤ) (i : ℕ) :
    squares d z i ≡ sqmod (d^2) z i [ZMOD d^2] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [squares, sqmod, pow_two (sqmod (d^2) z i)]
    exact (mulLo_ok _ _ _).trans ((ih.mul ih).trans (Int.mod_modEq _ _).symm)

def powBlock (d z : ℤ) := mulLo d (squares d z 5) (squares d z 1)

theorem powBlock_ok (d z : ℤ) :
    powBlock d z ≡ pow34 (d^2) z [ZMOD d^2] :=
  (mulLo_ok _ _ _).trans (((squares_ok d z 5).mul (squares_ok d z 1)).trans
    (Int.mod_modEq _ _).symm)

def splitBase (p : Row) : ℤ := (largeBase:ℤ)^(711 * base p)

theorem splitBase_sq (p : Row) : splitBase p ^ 2 = broadMod p := by
  rw [splitBase, ← pow_mul, broadMod, lengthN, show 711 * base p * 2 = 1422 * base p by omega]

theorem edge_mod (p : Row) : (largeBase:ℤ)^(edge p + 1) = broadMod p := by
  have h : 0 < 1422 * base p := (depth_ok p).1
  rw [edge, Nat.sub_add_cancel h, broadMod, lengthN]

def capPow (p : Row) (r : ReceiptLine) (z : ℤ) :=
  let y := powBlock (splitBase p) z
  match r with
  | .I => mulLo (splitBase p) y z
  | _ => y

attribute [local irreducible] splitBase broadMod largeBase intA intX
  Spread.stepWord pow34 intPrice intC orderedPack

theorem capPow_ok (p : Row) (r : ReceiptLine) (z : ℤ) :
    capPow p r z ≡ staple p r z [ZMOD broadMod p] := by
  have hp := powBlock_ok (splitBase p) z
  have hm := mulLo_ok (splitBase p) (powBlock (splitBase p) z) z
  rw [splitBase_sq] at hp hm
  cases r with
  | I => exact hm.trans ((hp.mul_right z).trans (Int.mod_modEq _ _).symm)
  | J => exact hp
  | K => exact hp

def selected (p : Row) (r : ReceiptLine) (u v : ℤ) :=
  center largeBase (edge p)
    (mulLo (splitBase p) (capPow p r (Spread.stepWord 1056 7104 (lengthN p) 17 u))
        (Spread.stepWord 1056 7104 (lengthN p) 17 v))

theorem selected_eq (p : Row) (r : ReceiptLine) (a x : PackedPairs) :
    selected p r (a 0 0) (orderedPack p r a x) = Spread.advanced p r a x := by
  unfold selected Spread.advanced
  apply center_modEq
  rw [edge_mod, ← splitBase_sq]
  refine (mulLo_ok _ _ _).trans ?_
  rw [splitBase_sq]
  exact (capPow_ok _ _ _).mul_right _

theorem selected_exact (p : Row) (r : ReceiptLine) :
    selected p r (intA p 0 0) (orderedPack p r (intA p) (intX p r)) = exactCharge p r :=
  (selected_eq _ _ _ _).trans (Spread.advanced_eq ExtA.originalBounds (matrix_ok p) (price_ok p r))

#print axioms center_modEq
#print axioms mulParts_ok
#print axioms mulLo_ok
#print axioms squares_ok
#print axioms powBlock_ok
#print axioms splitBase_sq
#print axioms edge_mod
#print axioms capPow_ok
#print axioms selected_eq
#print axioms selected_exact
end PrimeGap37.ExtJ
end

import Target168ExtJBind

/-! Cache the 45 actual values of the common symmetric matrix. Reused for the
three price lines. This is the same axesWith as §14.8 at the original precision. -/
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

set_option maxRecDepth 3200
set_option maxHeartbeats 3000000

theorem held_nine {α : Type} (f : Slot → α) {u0 u1 u2 u3 u4 u5 u6 u7 u8 : α}
    (h0 : f 0 = u0)
    (h1 : f 1 = u1)
    (h2 : f 2 = u2)
    (h3 : f 3 = u3)
    (h4 : f 4 = u4)
    (h5 : f 5 = u5)
    (h6 : f 6 = u6)
    (h7 : f 7 = u7)
    (h8 : f 8 = u8) :
    f = ![u0, u1, u2, u3, u4, u5, u6, u7, u8] := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8

theorem bitTree_flip (b c d n : ℕ) (x y z : ℤ) :
    bitTree b c d n x y z = bitTree b c d n y x z := by
  induction d generalizing n x y z with
  | zero =>
    rw [bitTree,bitTree]
    split
    · rfl
    · rw [mul_comm (x - half (2^b))]
  | succ i ih =>
    rw [bitTree,bitTree]
    exact congrArg₂ (· + ·) (ih _ _ _ _)
      (congrArg (fun u : ℤ => u <<< (c*(n/2))) (ih _ _ _ _))

theorem flipAxis (p : Row) (c : ℤ) (l t : Slot) :
    fastAxes p c l t = fastAxes p c t l := by
  unfold fastAxes bitCols
  exact bitTree_flip _ _ _ _ _ _ _

#print axioms held_nine
#print axioms bitTree_flip
#print axioms flipAxis
end
namespace Replay
open Lean
private def axisEval (b c : Nat) : Nat → Nat → Nat → Nat → Nat → Int
  | 0, 0, _, _, _ => 0
  | 0, _, x, y, z => (Int.ofNat x - Int.ofNat (1 <<< (b-1))) *
    (Int.ofNat y - Int.ofNat (1 <<< (b-1))) * (Int.ofNat z - Int.ofNat (1 <<< (c-1)))
  | d+1, n, x, y, z =>
    let m := n/2
    let e := b*m
    let f := c*m
    let lo := fun (s u : Nat) => u &&& ((1 <<< s)-1)
    axisEval b c d m (lo e x) (lo e y) (lo f z) +
      ((axisEval b c d (n-m) (x >>> e) (y >>> e) (z >>> f)) <<< f)


def cachedEntry (nm : Name) (c l t : Nat) (frontName : Name) : CoreM Expr := do
  stamp nm "candidate"
  let x := biased 1422 43 (← lit (.str nm.getPrefix s!"pTab{l}"))
  let y := biased 1422 43 (← lit (.str nm.getPrefix s!"pTab{t}"))
  let z := biased 1422 c (← lit frontName)
  match axisEval 43 c 11 1422 x y z with
  | .ofNat u => return mkApp (mkConst ``Int.ofNat) (mkRawNatLit u)
  | .negSucc u => return mkApp (mkConst ``Int.negSucc) (mkRawNatLit u)

elab "axisJ " name:ident c:num l:num t:num front:ident " := " v:term : command =>
  Lean.Elab.Command.liftTermElabM do
    let lhs ← Lean.Elab.Term.elabTermAndSynthesize v (some (mkConst ``Int))
    let lhs ← instantiateMVars lhs
    let ns ← getCurrNamespace
    let nm := ns ++ name.getId
    let a ← cachedEntry nm c.getNat l.getNat t.getNat (ns ++ front.getId)
    certify nm lhs a
end Replay
end PrimeGap37.ExtJ

import Target168ExtJFields

/-! Candidate generation only. No generated row is admitted until a separate
kernel check by conversion to the original closed expression succeeds. -/
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section


noncomputable def fastAxes (p : Row) (c : ℤ) : PackedPairs := fun l t =>
  bitCols 43 (cellBits p) (pTabVec l) (pTabVec t) c

theorem fastAxes_eq (p : Row) (c : ℤ) : fastAxes p c = bitAxes p c := by
  unfold fastAxes bitAxes
  rw [pTabVec_ok]

#print axioms fastAxes_eq
end
namespace Replay
open Lean

def lit (name : Name) : CoreM Int := do
  let e := (← getConstInfoDefn name).value
  let .lit (.natVal u) := e.appArg! | throwError "not literal {name}"
  if e.isAppOf ``Int.ofNat then return .ofNat u
  if e.isAppOf ``Int.negSucc then return .negSucc u
  throwError "bad constructor {name}"

def biased (n b : Nat) (x : Int) : Nat :=
  let m : Nat := 1 <<< (b*n)
  let v : Nat := (m-1) / ((1 <<< b)-1)
  ((x + Int.ofNat (v <<< (b-1))) % (Int.ofNat m)).toNat

private def compute (b c : Nat) : Nat → Nat → Nat → Nat → Nat → Int
  | 0, 0, _, _, _ => 0
  | 0, _, x, y, z => (Int.ofNat x - Int.ofNat (1 <<< (b-1))) *
    (Int.ofNat y - Int.ofNat (1 <<< (b-1))) * (Int.ofNat z - Int.ofNat (1 <<< (c-1)))
  | d+1, n, x, y, z =>
    let m := n/2
    let e := b*m
    let f := c*m
    let lo := fun (s u : Nat) => u &&& ((1 <<< s)-1)
    compute b c d m (lo e x) (lo e y) (lo f z) +
      ((compute b c d (n-m) (x >>> e) (y >>> e) (z >>> f)) <<< f)

def rowCandidate (name : Name) (b c l k : Nat)
    (frontName backName : Name) (backTab : String) : CoreM Nat := do
  stamp name "candidate"
  let space := name.getPrefix
  let mut left := #[]
  let mut right := #[]
  for i in [:9] do
    left := left.push (biased 1422 43 (← lit (.str space s!"pTab{i}")))
    right := right.push (biased 1422 b (← lit (.str space s!"{backTab}{i}")))
  let z := biased 1422 c (← lit frontName)
  let v := biased 1422 c (← lit backName)
  let a := fun i j => compute 43 c 11 1422 left[i]! left[j]! z
  let x := fun i j => compute b c 11 1422 right[i]! right[j]! v
  let aa := a 0 0
  let al := a l 0
  let m : Int := Int.ofNat (1 <<< (c*1422))
  let mut y : Int := 0
  for t in [l:9] do
    let u := (a l t * aa + Int.ofNat k * (al * a 0 t)) % m
    y := y + (if t == l then 1 else 2) * ((x l t * u) % m)
  return (y % m).toNat

elab "rowJ " name:ident b:num c:num l:num k:num front:ident back:ident tab:ident " := " t:term : command =>
  Lean.Elab.Command.liftTermElabM do
    let lhs ← Lean.Elab.Term.elabTermAndSynthesize t (some (mkConst ``Int))
    let lhs ← instantiateMVars lhs
    let ns ← getCurrNamespace
    let nm := ns ++ name.getId
    let v ← rowCandidate nm b.getNat c.getNat l.getNat k.getNat
      (ns ++ front.getId) (ns ++ back.getId) tab.getId.toString
    certify nm lhs (mkApp (mkConst ``Int.ofNat) (mkRawNatLit v))
end Replay
end PrimeGap37.ExtJ

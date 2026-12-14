import Target168ExtJSplit
/-! Closed arithmetic in §§14.6–14.13. Each candidate literal also receives a
separate Eq.refl check against the original expression in the Lean kernel. -/
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 320
open Finset
namespace PrimeGap37.ExtJ
open Helmert.SmallGram Helmert.SmallTail RoughPack
noncomputable section

def row0 : Row := 0
def row1 : Row := 1
def row2 : Row := 2
def row3 : Row := 3
end

namespace Replay
open Lean
def stamp (n : Name) (s : String) : CoreM Unit := do
  IO.FS.withFile "logs/stages.txt" .append fun h => do
    h.putStrLn s!"{← IO.monoMsNow} {n} {s}"

def certify (n : Name) (lhs val : Expr) : CoreM Unit := do
  let ty := mkConst ``Int
  let eqty := mkApp3 (mkConst ``Eq [.succ .zero]) ty lhs (mkConst n)
  let pr := mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty (mkConst n)
  addDecl (.defnDecl { name := n, levelParams := [], type := ty, value := val, hints := .regular 1, safety := .safe })
  stamp n "checking"
  addDecl (.thmDecl { name := n.appendAfter "_eq", levelParams := [], type := eqty, value := pr })
  stamp n "checked"

def intLiteral (n : Name) (lhs : Expr) : CoreM Expr := do
  stamp n "reducing"
  let env ← getEnv
  let .ok e := Kernel.whnf env {} lhs | throwError "integer failed"
  unless e.isAppOf ``Int.ofNat || e.isAppOf ``Int.negSucc do
    throwError "not a constructor {e.getAppFn}"
  let .ok a := Kernel.whnf env {} e.appArg! | throwError "absolute value failed"
  let .lit (.natVal k) := a | throwError "not a literal {a.getAppFn}"
  stamp n s!"bits={k.log2+1}"
  return mkApp e.getAppFn a

elab "stageJ " n:ident " := " t:term : command =>
  Lean.Elab.Command.liftTermElabM do
    let lhs ← Lean.Elab.Term.elabTermAndSynthesize t (some (mkConst ``Int))
    let lhs ← instantiateMVars lhs
    let nm := (← getCurrNamespace) ++ n.getId
    let v ← intLiteral nm lhs
    certify nm lhs v
end Replay
end PrimeGap37.ExtJ

import Target168ExtACharBlocks

/-!
Frozen witness 2, target168_rough_integer.md §8 and
target168_rough_physical.md §3. This generator submits ordinary definition
and theorem declarations to Lean. Each leaf and every shift is checked by
definitional equality, and the original literal is checked independently
against the concatenation. No result of the generator is a proof oracle.
-/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 300000000
set_option pp.maxSteps 400
namespace PrimeGap37.ExtA
open RoughCost (charsR readPacked)
open Helmert.SmallGram (Slot decimalCell)

/-- One cut of the original digit stream. Keep the complete suffix in z.
The head reads only its low q·a bits. -/
theorem stitch (q a b z t : ℕ) (xs ys : List Char)
    (cut : z >>> (q*a) = t) (left : xs = charsR q a z)
    (right : ys = charsR q b t) :
    List.append xs ys = charsR q (a+b) z := by
  rw [charsR_add, cut, left, right]
  rfl

namespace Builder
open Lean

private def reflOf (ty x : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty x

private def makeDef (name : Name) (type value : Expr) : CoreM Unit :=
  addDecl (.defnDecl { name, levelParams := [], type, value, hints := .regular 1, safety := .safe })

private def makeEq (name : Name) (ty x y value : Expr) : CoreM Unit :=
  addDecl (.thmDecl { name, levelParams := [], type := mkApp3 (mkConst ``Eq [.succ .zero]) ty x y, value })

/-- Extract the actual private string declaration reached by the public
profile or weight definition. No imported file or JSON serves as evidence. -/
private def sourceOf (entry : Name) (suffix : String) : CoreM (Expr × String) := do
  let d ← getConstInfoDefn entry
  let some p := d.value.find? (fun e => e.constName?.any fun m => m.toString.endsWith suffix)
    | throwError "missing witness literal {suffix}"
  let .lit (.strVal s) := (← getConstInfoDefn p.constName!).value
    | throwError "expected a string literal"
  return (mkConst p.constName!,s)

private def build (entry : Name) (stem : String) (q : Nat) : CoreM Unit := do
  let (source, s) ← sourceOf entry ("." ++ stem ++ "s")
  let us := s.toUTF8
  let n := 12798
  let width := 79
  let blocks := 162
  unless us.size == 16*n && width*blocks == n do
    throwError "incorrect table dimensions"
  let name := fun (tail : String) => Name.str `PrimeGap37.ExtA (stem ++ tail)
  let part := fun (i : Nat) (tail : String) =>
    Name.str (Name.str `PrimeGap37.ExtA.Blocks stem) (tail ++ toString i)
  let charTy := mkConst ``Char
  let listTy := mkApp (mkConst ``List [.zero]) charTy
  let natTy := mkConst ``Nat
  let strTy := mkConst ``String
  let cons := mkApp (mkConst ``List.cons [.zero]) charTy
  let nil := mkApp (mkConst ``List.nil [.zero]) charTy
  let app := mkApp (mkConst ``List.append [.zero]) charTy
  let digits := (Array.range 10).map fun k =>
    mkApp (mkConst ``Char.ofNat) (mkRawNatLit (k+48))
  let decode := fun (len packed : Nat) =>
    mkApp3 (mkConst ``RoughCost.charsR) (mkRawNatLit q) (mkRawNatLit len) (mkRawNatLit packed)
  let mut z : Nat := 0
  let mut body := nil
  let mut proof := reflOf listTy nil
  let start ← IO.monoMsNow
  for r in [:blocks] do
    let idx := blocks-1-r
    let off := 16*width*idx
    let t := z
    let mut xs := nil
    for k in [:width] do
      let i := width-1-k
      let mut v := 0
      for j in [:16] do
        let u := us[off + 16*i + j]!.toNat
        unless 48 ≤ u && u ≤ 57 do throwError "non-decimal symbol"
        v := 10*v + (u-48)
      let a := v + 2^(q-1) - 10^15
      z := (z <<< q) + a
      for j in [:16] do
        let u := us[off + 16*i + (15-j)]!.toNat - 48
        xs := mkApp2 cons digits[u]! xs
    let leaf := part idx "text"
    let test := part idx "read"
    makeDef leaf listTy xs
    let block := mkConst leaf
    -- The kernel compares all 1264 characters with the exact original
    -- decimal expansion at this suffix of the single packed integer.
    makeEq test listTy block (decode width z) (reflOf listTy block)
    let cut := reflOf natTy (mkRawNatLit t)
    proof := mkAppN (mkConst ``stitch)
      #[mkRawNatLit q, mkRawNatLit width, mkRawNatLit (r*width),
        mkRawNatLit z, mkRawNatLit t, block, body, cut, mkConst test, proof]
    body := mkApp2 app block body
    IO.FS.writeFile s!"logs/{stem}.stage" s!"checked {r+1}/{blocks} elapsed {(← IO.monoMsNow)-start} ms\n"
    if r == 0 || (r+1)%27 == 0 then
      let out ← IO.getStdout
      out.putStrLn s!"{stem}: block {idx} checked, {r+1}/{blocks}, elapsed {(← IO.monoMsNow)-start} ms"
      out.flush
  makeDef (name "Code") natTy (mkRawNatLit z)
  makeDef (name "Source") strTy source
  makeDef (name "Text") listTy body
  let text := mkConst (name "Text")
  let lit := mkStrLit s
  let packed := mkConst (name "Code")
  let expanded := mkApp3 (mkConst ``RoughCost.charsR) (mkRawNatLit q) (mkRawNatLit n) packed
  IO.FS.writeFile s!"logs/{stem}.stage" "checking joins\n"
  makeEq (name "_expansion") listTy text expanded proof
  let out ← IO.getStdout
  out.putStrLn s!"{stem}: all block joins checked"
  out.flush
  IO.FS.writeFile s!"logs/{stem}.stage" "checking literal\n"
  makeEq (name "_literal") strTy lit (mkApp (mkConst ``String.ofList) body) (reflOf strTy lit)
  IO.FS.writeFile s!"logs/{stem}.stage" "checked literal\n"
  out.putStrLn s!"{stem}: literal and all joins checked, elapsed {(← IO.monoMsNow)-start} ms"
  out.flush

elab "certifyExtAProfiles" : command =>
  Lean.Elab.Command.liftCoreM (build ``RoughWitness.profile "profile" 42)

elab "certifyExtAWeights" : command =>
  Lean.Elab.Command.liftCoreM (build ``RoughWitness.weight "weight" 50)
end Builder

#print axioms stitch

certifyExtAProfiles

#print axioms profile_literal
#print axioms profile_expansion

end PrimeGap37.ExtA

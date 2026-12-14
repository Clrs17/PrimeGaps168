import Target168ExtLModel
/-! Verified row-by-row evaluation of the 45 symmetric pairs in §3.
The generator only proposes integer literals. Each row is checked by conversion. -/
set_option Elab.async false
set_option maxRecDepth 700000
set_option maxHeartbeats 450000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 480
open Finset
namespace PrimeGap37.ExtL
open Helmert.SmallGram RoughPack
noncomputable section

def total9 (f : Slot → ℤ) : ℤ := ((List.finRange 9).map f).sum

theorem total9_eq (f : Slot → ℤ) : total9 f = ∑ i : Slot, f i := by
  rw [total9, Fin.sum_univ_def]

def piece (r : Fin 3) (l t : Slot) : ℤ :=
  if t ≤ l then (multiplicity (l,t) : ℤ) * pairInnerWord r l t else 0

def subtotal (r : Fin 3) (l : Slot) : ℤ := total9 (piece r l)

theorem inner_sum (r : Fin 3) :
    innerWord r = (total9 (subtotal r)) % lowMod := by
  rw [innerWord, pairs, sum_filter, Fintype.sum_prod_type, total9_eq]
  simp only [subtotal, total9_eq, piece]

theorem center_given_sum (r : Fin 3) (z : ℤ) (hz : innerWord r = z) :
    center high 1421 (finalWord r) = center high 1421
      ((power35 r * padded high 1422 11 (fun i => center low i z)) % highMod) := by
  rw [finalWord, rebasedWord, hz]

#print axioms total9_eq
#print axioms inner_sum
#print axioms center_given_sum

end
def digit0 : Slot := 0
def digit1 : Slot := 1
def digit2 : Slot := 2
def digit3 : Slot := 3
def digit4 : Slot := 4
def digit5 : Slot := 5
def digit6 : Slot := 6
def digit7 : Slot := 7
def digit8 : Slot := 8
def gate0 : Fin 3 := 0
def gate1 : Fin 3 := 1
def gate2 : Fin 3 := 2

namespace Check
open Lean

private def literal (n : Name) : CoreM Nat := do
  let .lit (.natVal v) := (← getConstInfoDefn n).value | throwError "expected packed integer"
  return v

private def profileAt (a l i : Nat) : Int :=
  Int.ofNat ((a >>> (42*(1422*l+i))) % 2^42) - 2^41
private def weightAt (a l i : Nat) : Int :=
  Int.ofNat ((a >>> (50*(9*i+l))) % 2^50) - 2^49

private def pack (f : Nat → Int) : Int := Id.run do
  let mut z : Int := 0
  for k in [:1422] do
    z := (z * 2^576) + f (1421-k)
  return z

private def ticks (r i : Nat) : Int :=
  let data : Array (Array Nat) := #[
    #[271475083915594113344010014371495, 187095360559051160397684560309841, 129005345292391656561487157137892, 89014104038587837153811508224250, 61482705231436017070954490876082, 42529106980560405730104906472942, 29480772997534606959998437671896, 23849653977868310133987673869002, 23828933797204476795220313510886],
    #[262216290836782061285944825752990, 167765580704505076123832270265399, 107420579590827916339767484125431, 68865875721372645300026052737859, 44233094827704175896561736693657, 28556066614675932324785489799056, 23828933797204476795220313510886],
    #[251674926770090836664534584043555, 147285441003135964920843616056656, 86306476570567880706041466193628, 50685704268176709753427952515480, 29928691634501241362792075194207, 23828933797204476795220313510886]
  ]
  let u := data[r]!
  Int.ofNat u[min i (u.size-1)]!

private def genRow (r l : Nat) : CoreM Unit := do
  let p ← literal ``PrimeGap37.ExtA.profileCode
  let w ← literal ``PrimeGap37.ExtA.weightCode
  let axis := fun (a b : Nat) => pack fun i =>
    ticks r i * profileAt p a i * profileAt p b i
  let zero := axis 0 0
  let left := axis l 0
  let m : Int := 2^(576*1422)
  let mut v : Int := 0
  for t in [:l+1] do
    let backW := pack fun i => weightAt w l (1421-i) * weightAt w t (1421-i)
    let prod := ((axis l t * zero + 36 * (left * axis 0 t)) % m * backW) % m
    v := v + (if t == l then prod else 2 * prod)
  let pref := ``PrimeGap37.ExtL.subtotal |>.getPrefix
  let sub := fun (tag : String) => Name.str pref tag
  let packed := sub s!"pack{r}_{l}"
  let proofName := sub s!"eval{r}_{l}"
  let ty := mkConst ``Int
  let val := mkApp (mkConst ``Int.ofNat) (mkRawNatLit v.toNat)
  let lhs := mkApp2 (mkConst ``PrimeGap37.ExtL.subtotal)
    (mkConst (sub s!"gate{r}")) (mkConst (sub s!"digit{l}"))
  addDecl (.defnDecl { name := packed, levelParams := [], type := ty, value := val, hints := .regular 1, safety := .safe })
  IO.FS.writeFile "logs/current-row.txt" s!"r={r} l={l} checking {← IO.monoMsNow}"
  let eqty := mkApp3 (mkConst ``Eq [.succ .zero]) ty lhs (mkConst packed)
  let pr := mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty (mkConst packed)
  addDecl (.thmDecl { name := proofName, levelParams := [], type := eqty, value := pr })
  IO.FS.writeFile "logs/current-row.txt" s!"r={r} l={l} checked {← IO.monoMsNow}"
  let out ← IO.getStdout
  out.putStrLn s!"r={r} l={l} checked {← IO.monoMsNow}"
  out.flush

elab "proveRowL" r:num l:num : command =>
  Lean.Elab.Command.liftCoreM (genRow r.getNat l.getNat)
end Check
end PrimeGap37.ExtL

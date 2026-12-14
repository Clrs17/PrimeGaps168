import Target168ExtIZeroD
import Target168ExtJQuick
/-! One literal per actual slot pair. The metaprogram only proposes values.
The kernel checks them against contribution. The row lemma then applies the
proved equality to contribution and the original multiplicity. -/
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

theorem dslot_le (l t : Slot) (h : t ≤ l) {v : ℤ}
    (hv : contribution .den words ExtJ.erased convBits l t = v) :
    (if t ≤ l then (ExtL.multiplicity (l,t):ℤ) *
      contribution .den words ExtJ.erased convBits l t else 0) =
    (ExtL.multiplicity (l,t):ℤ) * v := by
  exact (ite_eq_left h).trans (congrArg (fun z : ℤ => (ExtL.multiplicity (l,t):ℤ) * z) hv)

theorem dslot_gt (l t : Slot) (h : l < t) :
    (if t ≤ l then (ExtL.multiplicity (l,t):ℤ) *
      contribution .den words ExtJ.erased convBits l t else 0) = 0 :=
  ite_eq_right h.not_ge

#print axioms dslot_le
#print axioms dslot_gt

end PrimeGap37.ExtI
end


namespace PrimeGap37.ExtI.DReplay
open Lean PrimeGap37.ExtJ.Replay

private def part (b v i : Nat) : Int :=
  Int.ofNat ((v >>> (b*i)) &&& ((1 <<< b)-1)) - Int.ofNat (1 <<< (b-1))

private def pack (f : Nat → Int) : Int := Id.run do
  let mut a : Int := 0
  for i in [:1422] do
    a := (a <<< 576) + f (1421-i)
  return a

private def computePair (l t : Nat) : CoreM Int := do
  let u := (← lit ``PrimeGap37.ExtI.words).toNat
  let w := fun i => Int.ofNat ((u >>> (109*i)) &&& ((1 <<< 109)-1))
  let x := biased 1422 43 (← lit (.str `PrimeGap37.ExtJ s!"pTab{l}"))
  let y := biased 1422 43 (← lit (.str `PrimeGap37.ExtJ s!"pTab{t}"))
  let z := biased 1422 43 (← lit ``PrimeGap37.ExtJ.pTab0)
  let a := biased 1422 51 (← lit (.str `PrimeGap37.ExtJ s!"wTab{l}"))
  let b := biased 1422 51 (← lit (.str `PrimeGap37.ExtJ s!"wTab{t}"))
  let front := fun g h => pack fun i => w i * part 43 g i * part 43 h i
  let back := pack fun i => part 51 a i * part 51 b i
  let m := Int.ofNat (1 <<< (576*1422))
  return (((front x y * front z z + 36 * (front x z * front z y)) % m) * back) % m

elab "pairD " name:ident l:num t:num " := " v:term : command =>
  Lean.Elab.Command.liftTermElabM do
    let lhs ← Lean.Elab.Term.elabTermAndSynthesize v (some (mkConst ``Int))
    let lhs ← instantiateMVars lhs
    let nm := (← getCurrNamespace) ++ name.getId
    stamp nm "candidate"
    let u ← computePair l.getNat t.getNat
    certify nm lhs (mkApp (mkConst ``Int.ofNat) (mkRawNatLit u.toNat))
end PrimeGap37.ExtI.DReplay

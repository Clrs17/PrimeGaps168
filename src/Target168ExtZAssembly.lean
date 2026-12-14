import Target168PreUniform
import Target168PreFRO
import Target168PreK
import Target168PreN
import Target168ExtIAudit
import Target168ExtJReadouts
import Target168RoughValues

open Finset Filter
open scoped Classical Topology
noncomputable section
namespace PrimeGap37.ExtZ
open GateAuditCenter (Test)
open Helmert.Box (Owner)
open PreUX PreDiv PreSecond
open Helmert GateAuditFrozen RoughChoice

#check @PrimeGap37.PreX.uniform39
#check @PrimeGap37.PreX.y_input
#check @PrimeGap37.PreFRO.fInput
#check @PrimeGap37.PreFRO.yInput_to_R
#check @PrimeGap37.ExtR.distribution
#check @PrimeGap37.PreKN.itemPrice
#check @PrimeGap37.PreKN.fail_le_tinyMass
#check @PrimeGap37.PreKN.sameContraction
#check @PrimeGap37.ExtI.hd
#check @PrimeGap37.ExtI.hn
#check @PrimeGap37.ExtJ.rawI_all
#check @PrimeGap37.ExtJ.rawJ_all
#check @PrimeGap37.ExtJ.rawK_all
#check @PrimeGap37.ExtVH.unit_mean_at_q_holds
#check @PrimeGap37.RoughCost.conditional_values

/-- The actual distribution root, with precisely the seven literature inputs
used by the frozen PreX chain. -/
theorem distribution_root (hDK : ExtR5.DeligneKatzRankFour 19)
    {K : ℝ} (hK : 0 ≤ K) (hw : PreFlat.WeilTwo) (hf : PreFlat.FKM K)
    {ρ : Triple → ℂ} (hρ : Removed ρ)
    (hcrt : ∀ (t : Triple) (a : ℕ), PreSecond.CRT t a)
    (hp : ∀ᶠ x : ℕ in atTop, sy_physical x) (hd : ∀ᶠ x : ℕ in atTop, sy_divisor x) :
    RoughChoice.Distribution RoughChoice.root :=
  ExtR.distribution PreFRO.fInput
    (PreFRO.yInput_to_R (PreX.y_input hDK hK hw hf hρ hcrt hp hd))

/-- All numerical premises except the declared 60 fixed integral inputs. -/
theorem margin_values_actual (hi : PreKN.HighIntegrals) :
    RoughChoice.unit * RoughChoice.reserve ≤ RoughChoice.margin :=
  RoughCost.margin_values (PreKN.itemPrice hi) ExtI.hd ExtI.hn
    ExtJ.rawI_all ExtJ.rawJ_all ExtJ.rawK_all PreKN.fail_le_tinyMass

/-- H₁ ≤ 168 for the original 37-dimensional F3 witness 2.  The explicit
arguments are the seven authorised analytic inputs and the 60 authorised
fixed integral inequalities; no hypothesis is hidden in an axiom. -/
theorem gap168 (hDK : ExtR5.DeligneKatzRankFour 19)
    {K : ℝ} (hK : 0 ≤ K) (hw : PreFlat.WeilTwo) (hf : PreFlat.FKM K)
    {ρ : Triple → ℂ} (hρ : Removed ρ)
    (hcrt : ∀ (t : Triple) (a : ℕ), PreSecond.CRT t a)
    (hp : ∀ᶠ x : ℕ in atTop, sy_physical x) (hd : ∀ᶠ x : ℕ in atTop, sy_divisor x)
    (hi : PreKN.HighIntegrals) :
    liminf (fun n : ℕ =>
      (Nat.nth Nat.Prime (n + 1) : EReal) - (Nat.nth Nat.Prime n : EReal)) atTop ≤ 168 :=
  RoughCost.conditional_values
    (distribution_root hDK hK hw hf hρ hcrt hp hd)
    (PreKN.itemPrice hi) ExtI.hd ExtI.hn
    ExtJ.rawI_all ExtJ.rawJ_all ExtJ.rawK_all PreKN.fail_le_tinyMass

#print axioms distribution_root
#print axioms margin_values_actual
#print axioms gap168
#print distribution_root
#print margin_values_actual
#print gap168

end PrimeGap37.ExtZ

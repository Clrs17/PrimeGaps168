import Target168PreUMiddle
import Target168PreHighGroup
/-! The bare level chooses the grid. Use the full original level for
both selections and both legs. All gates come from the same live hit. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT Helmert GateAuditFrozen RoughChoice PreU
open GateAuditCenter (Test)
open RoughSchedule (read)
open GateAuditOrdinary (physical)
variable {X j k q a : ℕ} {T : Test} {i : Box.Owner} {l m : ℝ}

theorem at_live (hx : 1 < X) (hl : ExtY.Legal T j k)
    (hf : PreFRO.LiveFacts T i j k X (Mass.W H X) a q)
    (hfl : bareFloor X q = l) :
    MicroGap (read (actualRow T).1) l ∧ l ≤ physical X q ∧ physical X q ≤ l+0.000004 ∧
    MissingMacro.GateAudit.Reserved.Gate (RoughInteger.marks X q)
      (read (actualRow T).1) 0 0.000003 := by
  obtain ⟨S,_,rfl,hS,_⟩ := hf.attained
  rw [bareFloor_level] at hfl
  have hb : Squarefree (ExtY.bare S) :=
    hS.squarefree.squarefree_of_dvd (dvd_mul_left _ _)
  have hlv := hS.bare_mass
  rw [ExtO.marks_mass_log hx hb,(actualRow_spec hl).2] at hlv
  have hupper := (ExtO.microFloor_bounds
    (ExtO.physical_nonneg hx (Nat.pos_of_ne_zero hb.ne_zero))).1.trans hlv
  rw [← hfl]
  refine ⟨?_,hS.lower,hS.upper,by rw [← (actualRow_spec hl).2]; exact hS.gate 0⟩
  let n := ⌊1000000*physical X (ExtY.bare S)⌋₊
  have hin : read n ≤ read (actualRow T).1 := hupper
  have hn : n ≤ (actualRow T).1 := by
    unfold RoughSchedule.read at hin
    exact_mod_cast (show (n:ℝ) ≤ (actualRow T).1 by linarith)
  refine ⟨(actualRow T).1-n,?_⟩
  rw [Nat.cast_sub hn]
  change read (actualRow T).1-read n = _
  unfold RoughSchedule.read micro
  ring

theorem original_selection (hx : 1 < X) (hl : ExtY.Legal T j k)
    (hf : PreFRO.LiveFacts T i j k X (Mass.W H X) a q)
    (hfl : bareFloor X q = l) (hlo : 0.499986 ≤ l)
    (hr : (actualRow T).1 ≤ 534000) (hm : 0 ≤ m)
    (hu : m ≤ read (actualRow T).2.2.1 + micro) :
    let Z : Physical := ⟨X,q,hx,hf.squarefree⟩
    Nonempty (SixthSelection Z (read (actualRow T).1) (read (actualRow T).2.2.1)
      (read (actualRow T).2.2.2.2) l m (lossD (read (actualRow T).1) l)) := by
  obtain ⟨hg,hq,_,hgate⟩ := at_live hx hl hf hfl
  exact sixth_row_selection _ (actualRow T) (actualRow_spec hl).1 hr hg hlo hq
    (by unfold RoughSchedule.read; positivity) (by norm_num) hm hu hgate

#print axioms at_live
#print axioms original_selection

end PrimeGap37.PreDiv
end


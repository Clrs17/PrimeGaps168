import Target168RoughScale

/-! target168_rough_threshold.md §5. The 40-subcell bound, the four
    upper masks and the 45 lower masks, all on one physical trial. -/
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace PrimeGap37.RoughChoice
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (shift Pscale)
open RoughHilbert (pair)
open RoughPrice (boundB)
open RoughThreshold (weight width active)
open GateAuditSel (U V terminal row)
open GateAuditCRT (layers retainedJ)
open GateAuditFrozen (fixed H)
open GateAuditWindow (short)
open RoughWitness (trial)
open RoughCompare (test passed)
variable {x w n b j k : ℕ} {i : Owner}

open GateAuditCRT (Frame vector)
open GateAuditCenter (Test gram analytic scalar)
open RoughThreshold (select)
open Mass (W)
variable {a d : ℕ} {r : ℕ → ℕ}

open SmallGram (tierSigned tierTotal divisor divisor_pos D tableReceipt signedBase upperCuts)
open GateAuditFailures (Jfail)
open GateAuditLimit (physicalI physicalJ)
open Bridge (rho)
open RoughBook (ticks tinyMass tinyFee denom)
open RoughDice (finiteBase)

def numerator : ℝ := ticks 1001043559689
def reserve : ℝ := ticks 596362134

theorem dice_balance : reserve ≤ numerator - denom - (upperCuts + tinyFee) := by
  have he : upperCuts + tinyFee = RoughBook.cost := rfl
  rw [he]
  have h := RoughBook.cost_le
  unfold numerator reserve denom
  unfold ticks at *
  linarith only [h]

theorem gross_book (hs : ScalarBounds) (ht : tableReceipt)
    (hn : numerator ≤ finiteBase) (hf : fail ≤ tinyMass) :
    unit * (numerator - upperCuts - tinyMass) ≤ gross := by
  refine le_trans ?_ (gross_ge hs)
  apply mul_le_mul_of_nonneg_left _ unit_pos.le
  exact (sub_le_sub (sub_le_sub (hn.trans RoughDice.signed_lower) le_rfl) hf).trans
    (SmallGram.transferred ht)

theorem margin_ge (hs : ScalarBounds) (ht : tableReceipt)
    (hn : numerator ≤ finiteBase) (hD : SmallGram.D ≤ denom) (hf : fail ≤ tinyMass) :
    unit * reserve ≤ margin := by
  refine (mul_le_mul_of_nonneg_left dice_balance unit_pos.le).trans ?_
  have h := sub_le_sub (sub_le_sub (gross_book hs ht hn hf) (cauchy_small hD hf)) (nominal_le hD)
  refine le_trans ?_ h
  exact le_of_eq (by ring)

theorem beats (hr : Distribution r) (hs : ScalarBounds) (ht : tableReceipt)
    (hn : numerator ≤ finiteBase) (hD : SmallGram.D ≤ denom) (hf : fail ≤ tinyMass) :
    ∀ᶠ x in atTop, (∑ n ∈ short x (W H x) (r x),
      GateAuditOrdinary.sieve trial x (W H x) n ^ 2) < RoughCompare.target x (W H x) (r x) := by
  have hpos : 0 < margin :=
    (mul_pos unit_pos (by norm_num [reserve,ticks] : 0 < reserve)).trans_le
      (margin_ge hs ht hn hD hf)
  filter_upwards [eventually_gt_atTop 1,(surplus_limit hr hs).eventually
    (lt_mem_nhds hpos)] with x hx hp
  have hw := Mass.W_positive H x
  have hh := sub_pos.mp (lt_of_lt_of_le hp (surplus_le hx hw (r x)))
  rw [GateAuditWindow.shortDen,←div_mul_eq_div_div_swap,←Harmonic.relative_scale hx hw] at hh
  exact (div_lt_div_iff_of_pos_right (Harmonic.Pscale_pos hx hw)).mp hh

#print axioms dice_balance
#print axioms gross_book
#print axioms margin_ge
#print axioms beats
end PrimeGap37.RoughChoice
end

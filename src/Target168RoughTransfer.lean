import Target168RoughRoute
import Target168RoughWheel
import Target168RoughBalance

/-! target168_rough_threshold.md §5. Transfer to the pre-existing
    detection theorem at the explicit tuple. Every unproved analytic
    and numerical assumption is listed on the conditional statement. -/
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

open RoughRoute (PositivePrimeDetection tuple37_168)
open GateAuditOrdinary (sieve)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem same_tuple : H = tuple37_168 := by
  apply eq_of_subset_of_card_le
  · have h : ∀ i : Owner, shift i ∈ tuple37_168 := by decide +kernel
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact h i
  rw [GateAuditFrozen.H,card_image_of_injective _ Local.shift_injective,
    card_univ,RoughRoute.tuple37_168_card]
  exact le_rfl

theorem count_true (x w b : ℕ) :
    RoughCompare.target x w b =
      ∑ n ∈ short x w b, ((tuple37_168.filter fun h => (n+h).Prime).card : ℝ) *
        (sieve trial x w n)^2 := by
  rw [RoughCompare.target,RoughCompare.detected,sum_filter,RoughCompare.base,sum_product,sum_comm]
  refine sum_congr rfl fun n _ => ?_
  change (∑ i : Owner, if (n+shift i).Prime then (sieve trial x w n)^2 else 0) = _
  rw [←same_tuple,←nsmul_eq_mul,←sum_const,sum_filter,GateAuditFrozen.H,
    sum_image Local.shift_injective.injOn]

theorem positive_detection (hr : Distribution root) (hs : ScalarBounds) (ht : tableReceipt)
    (hn : numerator ≤ finiteBase) (hD : SmallGram.D ≤ denom) (hf : fail ≤ tinyMass) :
    PositivePrimeDetection tuple37_168 := by
  intro N
  obtain ⟨x,hx,hb⟩ := ((eventually_gt_atTop N).and (beats hr hs ht hn hD hf)).exists
  refine ⟨short x (W H x) (root x),fun n => sieve trial x (W H x) n ^ 2,
    fun n => sq_nonneg _,fun n h => hx.trans_le (mem_Icc.mp (mem_filter.mp h).1).1,?_⟩
  rw [count_true] at hb
  simp only [sub_mul,one_mul,sum_sub_distrib]
  exact sub_pos.mpr hb

/-- Conditional only. In particular, no hypothesis on the gap itself. -/
theorem conditional_gap (hr : Distribution root) (hs : ScalarBounds) (ht : tableReceipt)
    (hn : numerator ≤ finiteBase) (hD : SmallGram.D ≤ denom) (hf : fail ≤ tinyMass) :
    liminf (fun n : ℕ =>
      (Nat.nth Nat.Prime (n + 1) : EReal) - (Nat.nth Nat.Prime n : EReal)) atTop ≤ 168 :=
  RoughRoute.H1_le_168_of_positive_detection (positive_detection hr hs ht hn hD hf)

#print axioms same_tuple
#print axioms count_true
#print axioms positive_detection
#print axioms conditional_gap
end PrimeGap37.RoughChoice
end

import Target168RoughGross
import Target168HelmCertReplayDigits
import Target168RoughSigned

/-! target168_rough_threshold.md §5. Cancel the actual harmonic scale
    against the 37-dimensional physical divisor in every term. -/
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

open MeasureTheory
def unit := (rho^38)⁻¹ * divisor
def fail := Jfail fixed / divisor

theorem unit_pos : 0 < unit :=
  mul_pos (inv_pos.mpr (pow_pos Mass.rho_positive _)) divisor_pos

theorem restore_scale (v : ℝ) : unit * (v/divisor) = (rho^38)⁻¹ * v := by
  rw [unit,mul_assoc,mul_div_cancel₀ _ divisor_pos.ne']

theorem fail_nonneg : 0 ≤ fail := by
  apply div_nonneg _ divisor_pos.le
  refine sum_nonneg fun i _ => integral_nonneg (fun _ => ?_)
  split
  · exact le_rfl
  exact sq_nonneg _

theorem gross_ge (hs : ScalarBounds) :
    unit * tierSigned true ≤ gross := by
  rw [tierSigned,restore_scale,gross,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  refine sum_le_sum fun j _ => le_trans ?_ (income_ge hs i j)
  rw [J,retainedJ,mul_left_comm]

theorem total_eq : unit * tierTotal true = ∑ i : Owner, ∑ j ∈ layers, J i j := by
  rw [tierTotal,restore_scale]
  simp only [mul_sum,J,retainedJ]

theorem useJ_small (hD : SmallGram.D ≤ denom) :
    useJ ≤ unit * (37*0.2916*denom) := by
  refine useJ_le.trans ?_
  rw [←total_eq]
  exact mul_le_mul_of_nonneg_left (SmallGram.test_book hD true) unit_pos.le

theorem nominal_le (hD : SmallGram.D ≤ denom) : nominal ≤ unit * denom := by
  have h := mul_le_mul_of_nonneg_left (SmallGram.denominator_upper.trans hD) unit_pos.le
  rw [restore_scale] at h
  exact h

theorem penalty_eq : penalty = unit * (RoughPrice.auxCost * fail) := by
  rw [fail,mul_left_comm,restore_scale,penalty]

theorem penalty_nonneg : 0 ≤ penalty := by
  rw [penalty_eq]
  exact mul_nonneg unit_pos.le (mul_nonneg (by norm_num [RoughPrice.auxCost]) fail_nonneg)

theorem cauchy_small (hD : SmallGram.D ≤ denom) (hf : fail ≤ tinyMass) :
    2 * Real.sqrt (useJ * penalty) ≤ unit * (tinyFee - tinyMass) := by
  have hc : 0 ≤ RoughPrice.auxCost := by norm_num [RoughPrice.auxCost]
  have h : penalty ≤ unit * (RoughPrice.auxCost * tinyMass) :=
    penalty_eq.le.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hc) unit_pos.le)
  have hu := useJ_small hD
  have hm := mul_le_mul hu h penalty_nonneg (useJ_nonneg.trans hu)
  rw [mul_mul_mul_comm,←sq,←mul_assoc (37*0.2916*denom)] at hm
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [Real.sqrt_mul (sq_nonneg unit),Real.sqrt_sq unit_pos.le,tinyFee,add_sub_cancel_left,
    RoughPrice.auxCost,mul_left_comm,show (0.29160:ℝ) = 0.2916 by norm_num]
  
#print axioms unit_pos
#print axioms restore_scale
#print axioms fail_nonneg
#print axioms gross_ge
#print axioms total_eq
#print axioms useJ_small
#print axioms nominal_le
#print axioms penalty_eq
#print axioms penalty_nonneg
#print axioms cauchy_small
end PrimeGap37.RoughChoice
end

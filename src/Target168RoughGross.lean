import Target168RoughCells

/-! target168_rough_threshold.md §4. Normalize every pair on the same
    progression. Keep actual failureTotal for the single Cauchy application. -/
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

attribute [local irreducible] B gain select weight boundB J W H

open GateAuditCRT (failureTotal)
open GateAuditFailures (Jfail)
open GateAuditWindow (shortDen)
open GateAuditLimit (physicalI)
open Bridge (rho)
open RoughCompare (target risk control core)
open Harmonic (Dscale)

def gross := ∑ i : Owner, ∑ j ∈ layers, income i j
def useJ := ∑ i : Owner, ∑ j ∈ range 26249, gain j * gain j * J i j
def penalty := RoughPrice.auxCost * ((rho^38)⁻¹ * Jfail fixed)
def nominal := (rho^38)⁻¹ * physicalI fixed

theorem gross_limit (hr : Distribution r) (hs : ScalarBounds) :
    Tendsto (fun x => entrySum x (W H x) (r x)) atTop (𝓝 gross) := by
  unfold entrySum gross
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum layers fun j hj => ?_
  have h := tendsto_finsetSum layers fun k hk => entry_limit hr hs i hj hk
  simpa only [sum_ite_eq,ite_eq_left hj] using h

theorem useJ_limit (hr : Distribution r) :
    Tendsto (fun x => controlSum x (W H x) (r x)) atTop (𝓝 useJ) := by
  simp only [active_only,useJ]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum (range 26249) fun j hj => ?_
  have h := tendsto_finsetSum (range 26249) fun k hk =>
    (atom_limit hr i (Nat.le_of_lt_succ (mem_range.mp hj))
      (Nat.le_of_lt_succ (mem_range.mp hk))).const_mul (gain j * gain k)
  simpa only [mul_ite,mul_zero,sum_ite_eq,ite_eq_left hj] using h

theorem useJ_nonneg : 0 ≤ useJ :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (mul_self_nonneg _) (J_nonneg i j)

theorem useJ_le : useJ ≤ ∑ i : Owner, ∑ j ∈ layers, J i j := by
  refine sum_le_sum fun i _ => le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show range 26249 ⊆ layers from range_mono (by decide : 26249 ≤ 29141))
    (fun j _ _ => J_nonneg i j))
  apply sum_le_sum
  intro j _
  have h := gain_range j
  exact mul_le_of_le_one_left (J_nonneg i j)
    ((mul_le_of_le_one_left h.1 h.2).trans h.2)

theorem penalty_limit (r : ℕ → ℕ) :
    Tendsto (fun x => failureTotal trial x (W H x) (r x)) atTop (𝓝 penalty) := by
  rw [penalty,←cost_eq]
  exact GateAuditCauchy.real_failure r

theorem nominal_limit (r : ℕ → ℕ) :
    Tendsto (fun x => shortDen trial x (W H x) (r x) / rho) atTop (𝓝 nominal) := by
  have h := (GateAuditWindow.den_limit fixed H r).div_const rho
  rw [show (rho^37)⁻¹ * physicalI fixed / rho = nominal by
    rw [nominal,show (38:ℕ) = 37+1 from rfl,pow_succ,mul_inv_rev]
    ring]
    at h
  exact h

def surplus (x w b : ℕ) :=
  entrySum x w b - 2 * Real.sqrt (controlSum x w b * failureTotal trial x w b) -
    shortDen trial x w b / rho
def margin := gross - 2 * Real.sqrt (useJ * penalty) - nominal

theorem surplus_limit (hr : Distribution r) (hs : ScalarBounds) :
    Tendsto (fun x => surplus x (W H x) (r x)) atTop (𝓝 margin) :=
  ((gross_limit hr hs).sub (((useJ_limit hr).mul (penalty_limit r)).sqrt.const_mul 2)).sub
    (nominal_limit r)

theorem normalized_risk (hx : 1 < x) (hw : 0 < w) (b : ℕ) :
    Real.sqrt (control x w b * risk x w b) / Pscale x w ≤
      Real.sqrt (controlSum x w b * failureTotal trial x w b) := by
  have hp := Harmonic.Pscale_pos hx hw
  have h : 0 ≤ control x w b / Pscale x w :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hp.le
  rw [control_exact]
  refine le_trans ?_ (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (GateAuditWindow.risk_le hx hw b) h))
  rw [div_mul_div_comm,←sq,Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq hp.le]

theorem surplus_le (hx : 1 < x) (hw : 0 < w) (b : ℕ) :
    surplus x w b ≤ target x w b / Pscale x w - shortDen trial x w b / rho := by
  rw [surplus]
  refine sub_le_sub ?_ le_rfl
  refine le_trans ?_ (div_le_div_of_nonneg_right (RoughCompare.compare hx w b)
    (Harmonic.Pscale_pos hx hw).le)
  rw [sub_div,mul_div_assoc]
  exact sub_le_sub (core_bound hx hw b) (mul_le_mul_of_nonneg_left
    (normalized_risk hx hw b) (by norm_num))

#print axioms gross_limit
#print axioms useJ_limit
#print axioms useJ_nonneg
#print axioms useJ_le
#print axioms penalty_limit
#print axioms nominal_limit
#print axioms surplus_limit
#print axioms normalized_risk
#print axioms surplus_le
end PrimeGap37.RoughChoice
end

import Target168RoughForms
import Target168GateAuditPnt

/-! target168_rough_threshold.md §§2–4. The ordinary parts of the new
    score are exactly the existing short-window vector Gram matrices. -/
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

def J (i : Owner) (j : ℕ) := retainedJ fixed i j true

def side (f : Frame) (x w m : ℕ) : ℝ × ℝ :=
  match f with
  | .outer => V x w m
  | .last => tested 18 x w m

theorem masked_arm (i : Owner) (j x w n : ℕ) (a : GateAuditOrdinary.Arm) :
    GateAuditCRT.masked trial i ⟨j,true,a⟩ x w n = B i j x w n := rfl

theorem identify (i : Owner) (f : Frame) (j x w n : ℕ) :
    vector trial i f j true x w n = B i j x w n • side f x w (n+shift i) := by
  have he : tested 18 x w (n+shift i) = terminal x w (n+shift i) :=
    ite_eq_right (by decide)
  cases f <;> simp only [side,GateAuditSel.joint_eq,he,terminal,GateAuditSel.same_sel,
    vector,GateAuditCRT.legValue,masked_arm,GateAuditCRT.firstArm,GateAuditCRT.secondArm]
    <;> apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem frame_collect (i : Owner) (f g : Frame) (j k x w b : ℕ) :
    GateAuditWindow.frameGram trial i f g j k true true x w b =
      collect i j k x w b (fun m => pair (side f x w m) (side g x w m)) := by
  rw [GateAuditWindow.frameGram]
  refine congrArg (· / Pscale x w) (sum_congr rfl fun n _ => ?_)
  rw [identify,identify]
  exact pair_smul .. 

theorem cost_eq : GateAuditCRT.cost = RoughPrice.auxCost := by
  norm_num [GateAuditCRT.cost,RoughPrice.auxCost]

theorem ordinary_limit (i : Owner) (j k : ℕ) (r : ℕ → ℕ) :
    Tendsto (fun x => ordinary i j k x (W H x) (r x)) atTop
      (𝓝 (RoughPrice.auxCost * (if j = k then J i j else 0))) := by
  have h := GateAuditWindow.outer_limit fixed i j k true true H r
  rw [cost_eq] at h
  apply h.congr'
  exact Eventually.of_forall fun x => frame_collect i .outer .outer j k x _ _

theorem terminal_limit (i : Owner) (hj : j ≤ 26248) (hk : k ≤ 26248) (r : ℕ → ℕ) :
    Tendsto (fun x => joint i j k 18 18 x (W H x) (r x)) atTop
      (𝓝 (1 / 0.237 * (if j = k then J i j else 0))) := by
  apply (GateAuditWindow.last_limit fixed i j k true true hj hk H r).congr'
  exact Eventually.of_forall fun x => frame_collect i .last .last j k x _ _

theorem terminal_cross (i : Owner) (hj : j ≤ 26248) (hk : 26248 < k) (r : ℕ → ℕ) :
    Tendsto (fun x => single i j k 18 x (W H x) (r x)) atTop (𝓝 0) := by
  apply (GateAuditWindow.mixed_limit fixed i j k true true hj hk H r).congr'
  exact Eventually.of_forall fun x => frame_collect i .last .outer j k x _ _

theorem J_nonneg (i : Owner) (j : ℕ) : 0 ≤ J i j := by
  have h := ordinary_limit i j j (fun _ => 0)
  rw [ite_eq_left rfl] at h
  apply nonneg_of_mul_nonneg_right _ (show 0 < RoughPrice.auxCost by norm_num [RoughPrice.auxCost])
  apply ge_of_tendsto h
  filter_upwards [eventually_gt_atTop 1] with x hx
  apply div_nonneg _ (Harmonic.Pscale_pos hx (Mass.W_positive _ _)).le
  refine sum_nonneg fun n _ => mul_nonneg (mul_self_nonneg _) ?_
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

#print axioms masked_arm
#print axioms identify
#print axioms frame_collect
#print axioms cost_eq
#print axioms ordinary_limit
#print axioms terminal_limit
#print axioms terminal_cross
#print axioms J_nonneg
end PrimeGap37.RoughChoice
end

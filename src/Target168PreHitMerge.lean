import Target168PreHitArms
import Target168PreHitDebit
import Target168PreWeaken
/-! First crossing on the original tricolour key, last_solution §§1,5.
Only the crossed axis is expanded to a full pair of terminal slabs. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreHit
open PreUX PreThree SwitchStopping PreU
open GateAuditCenter (Test)
open Helmert.Box (Owner)
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 2000000
variable {x m A R j k : ℕ} {i : Owner} {T : Test} {s : TriKey}
variable {S a₁ a₂ f g : ℕ → ℝ} {V : Finset ℕ} {a l J : ℝ}


def first (T : Test) (i : Owner) (x A R : ℕ) (s : TriKey) :=
  onKey i x A s (hitArm T x A R s 1 2) (roughArm T x) (roughArm T x)
def second (T : Test) (i : Owner) (x A R : ℕ) (s : TriKey) :=
  onKey i x A s (freeArm T x A s 1 2) (hitArm T x A R s 0 2) (roughArm T x)
def third (T : Test) (i : Owner) (x A R : ℕ) (s : TriKey) :=
  onKey i x A s (freeArm T x A s 1 2) (freeArm T x A s 0 2) (hitArm T x A R s 0 1)

theorem hit_split (T : Test) (i : Owner) (hx : 168 ≤ x) (A R : ℕ) (s : TriKey) (q a : ℕ) :
    discrepancy (ExtY.interval i x) (hitColumn T i x A s) q a =
    discrepancy (ExtY.interval i x) (loss T i x A R s) q a +
      triCoeff T i x A s * (discrepancy (ExtY.interval i x) (first T i x A R s) q a +
        discrepancy (ExtY.interval i x) (second T i x A R s) q a +
        discrepancy (ExtY.interval i x) (third T i x A R s) q a) := by
  simp only [PreX.discrepancy_eq,←sum_add_distrib,mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [loss,oneHit_exact T hx hm,oneHit]
  unfold first second third
  ring

def charge (i : Owner) (j k x a : ℕ) (f : ℕ → ℝ) :=
  ∑ q ∈ PreX.moduli i j k x, PreX.weight q * |discrepancy (ExtY.interval i x) f q a|

theorem hit_payment (hx : 168 ≤ x) (hL : 12 ≤ Real.log x)
    (hc : |triCoeff T i x A s| ≤ Real.log x) (a κ : ℕ) (C : ℝ)
    (h₀ : (∑ q ∈ PreX.moduli i j k x, PreX.weight q *
      absoluteError (ExtY.interval i x) (loss T i x A R s) q a) ≤ x/(Real.log x)^(39+κ))
    (h₁ : charge i j k x a (first T i x A R s) ≤ C*x/(Real.log x)^(39+(κ+1)))
    (h₂ : charge i j k x a (second T i x A R s) ≤ C*x/(Real.log x)^(39+(κ+1)))
    (h₃ : charge i j k x a (third T i x A R s) ≤ C*x/(Real.log x)^(39+(κ+1))) :
    charge i j k x a (hitColumn T i x A s) ≤ (1+3*C)*x/(Real.log x)^(39+κ) := by
  have ht := add_le_add h₀ (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃)
    (by linarith : 0 ≤ Real.log x))
  refine le_trans ?_ (ht.trans_eq ?_)
  · unfold charge
    simp only [←sum_add_distrib,mul_sum]
    refine sum_le_sum fun q _ => ?_
    rw [hit_split T i hx A R s q a,←mul_add,←mul_add,mul_left_comm (Real.log x),←mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by unfold PreX.weight; positivity)
    refine (abs_add_le _ _).trans (add_le_add (abs_discrepancy_le_absoluteError ..) ?_)
    rw [abs_mul]
    exact mul_le_mul hc ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
      (abs_nonneg _) (by linarith)
  have hl : 0 < Real.log x := by linarith
  rw [←Nat.add_assoc 39 κ 1,pow_succ]
  field_simp
  ring

#print axioms hit_split
#print axioms hit_payment
end PrimeGap37.PreHit
end

import Target168RoughInput
import Target168RoughLookup

/-! target168_rough_threshold.md §§2,4. The exact diagonal coefficient
    after the square is subtracted. No convergence condition on any two
    distinct tests at the same retained layer. -/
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

attribute [local irreducible] B gain select weight boundB W H

def Z (i : Owner) (a : ℕ) : ℝ :=
  if a < 18 then limUnder atTop (scalar (.inner a a) i) else 1/0.237

theorem scalar_short (hs : ScalarBounds) (i : Owner) (ha : a < 18) :
    Tendsto (scalar (.inner a a) i) atTop (𝓝 (Z i a)) ∧
      keep a * keep a * Z i a ≤ keep a := by
  rw [Z,ite_eq_left ha]
  by_cases he : a = 0
  · subst a
    have h := GateAuditCenter.only_prime (.inner 0 0) i (Or.inr (Or.inl ⟨0,Or.inl rfl⟩))
    rw [h.limUnder_eq,keep,RoughPrice.firstBound]
    exact ⟨h,by norm_num⟩
  obtain ⟨z,hz,hb⟩ := hs i a (by omega) ha
  rw [hz.limUnder_eq]
  exact ⟨hz,hb⟩

theorem price_point (hs : ScalarBounds) (i : Owner) (ha : a ≤ 18) :
    1-keep a-keep a+keep a*keep a*Z i a ≤ boundB a := by
  rcases ha.eq_or_lt with rfl|ha
  · norm_num [keep,Z,RoughLookup.final_price]
  have h := (scalar_short hs i ha).2
  unfold keep at h ⊢
  linarith

theorem same_limit (hr : Distribution r) (hs : ScalarBounds) (i : Owner)
    (hj : j ≤ 26248) (ha : a ≤ 18) :
    Tendsto (fun x => joint i j j a a x (W H x) (r x)) atTop (𝓝 (Z i a * J i j)) := by
  rcases ha.eq_or_lt with rfl|ha
  · simpa only [Z,ite_eq_right (lt_irrefl 18),ite_eq_left rfl,ite_true] using terminal_limit i hj hj r
  apply (GateAuditCenter.same_gram (.inner a a) fixed i j H r
    (hr.inner i hj hj ha ha (Or.inr rfl)) (scalar_short hs i ha).1).congr'
  exact Eventually.of_forall fun _ => (real_inner _ _ _ _ _ _ ha ha).symm

def paid (i : Owner) (j t : ℕ) :=
  gain j * gain j * ((1 - keep (select j t) - keep (select j t)) * J i j +
    keep (select j t) * keep (select j t) * (Z i (select j t) * J i j))
def credit (i : Owner) (j : ℕ) :=
  (gain j + gain j - gain j * gain j) * J i j - (∑ t ∈ active, paid i j t) / width

theorem paid_limit (hr : Distribution r) (hs : ScalarBounds) (i : Owner)
    (hj : j ≤ 26248) (t : ℕ) :
    Tendsto (fun x => gain j * gain j *
      ((1-keep (select j t)-keep (select j t)) * atomSum i j j x (W H x) (r x) +
       keep (select j t) * keep (select j t) * joint i j j (select j t) (select j t)
        x (W H x) (r x))) atTop (𝓝 (paid i j t)) := by
  have hp := atom_limit hr i hj hj
  rw [ite_eq_left rfl] at hp
  unfold paid
  exact ((hp.const_mul _).add ((same_limit hr hs i hj
    (RoughThreshold.select_le j t)).const_mul _)).const_mul _

theorem credit_limit (hr : Distribution r) (hs : ScalarBounds) (i : Owner) (hj : j ≤ 26248) :
    Tendsto (fun x => entry i j j x (W H x) (r x)) atTop (𝓝 (credit i j)) := by
  have hp := atom_limit hr i hj hj
  rw [ite_eq_left rfl] at hp
  apply ((hp.const_mul (gain j + gain j - gain j * gain j)).sub
    ((tendsto_finsetSum active fun t _ => paid_limit hr hs i hj t).div_const width)).congr'
  filter_upwards [eventually_gt_atTop 1] with x hx
  exact (inner_entry hx i _ _ hj hj).symm

theorem paid_le (hs : ScalarBounds) (i : Owner) (j t : ℕ) :
    paid i j t ≤ boundB (select j t) * ((gain j)^2 * J i j) := by
  have h := mul_le_mul_of_nonneg_right (price_point hs i (RoughThreshold.select_le j t))
    (mul_nonneg (sq_nonneg (gain j)) (J_nonneg i j))
  unfold paid
  convert h using 1
  ring

theorem credit_ge (hs : ScalarBounds) (i : Owner) (hj : j ≤ 26248) :
    RoughPrice.physical j * J i j ≤ credit i j := by
  have h := div_le_div_of_nonneg_right (sum_le_sum (s:=active) fun t _ => paid_le hs i j t)
    RoughThreshold.width_pos.le
  rw [←sum_mul,mul_div_right_comm,RoughThreshold.average_price] at h
  apply le_trans _ (sub_le_sub_left h ((gain j + gain j - gain j * gain j) * J i j))
  rw [RoughPrice.physical,ite_eq_left hj,gain_low hj]
  exact le_of_eq (by linear_combination - J i j * RoughPrice.actual_shrink (10*j))

#print axioms scalar_short
#print axioms price_point
#print axioms same_limit
#print axioms paid_limit
#print axioms credit_limit
#print axioms paid_le
#print axioms credit_ge
end PrimeGap37.RoughChoice
end

import Target168RoughDiagonal

/-! target168_rough_threshold.md §4. All physical pairs of layers.
    Even a partly covered outer layer is never input to a prime-distribution
    theorem unless its test coefficient is nonzero and its section permits it. -/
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

theorem inner_off (hr : Distribution r) (i : Owner) (hj : j ≤ 26248)
    (hk : k ≤ 26248) (hne : j ≠ k) :
    Tendsto (fun x => entry i j k x (W H x) (r x)) atTop (𝓝 0) := by
  have hp := atom_limit hr i hj hk
  rw [ite_eq_right hne] at hp
  have h (t : ℕ) := ((hp.const_mul (1-keep (select j t)-keep (select k t))).add
    ((joint_off hr i hj hk hne (RoughThreshold.select_le j t)
     (RoughThreshold.select_le k t)).const_mul (keep (select j t)*keep (select k t)))).const_mul
       (gain j*gain k)
  have ht := (hp.const_mul (gain j+gain k-gain j*gain k)).sub
    ((tendsto_finsetSum active fun t _ => h t).div_const width)
  simp only [mul_zero,add_zero,sum_const_zero,zero_div,sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 1] with x hx
  exact (inner_entry hx i _ _ hj hk).symm

theorem single_off (hr : Distribution r) (i : Owner) (hj : j ≤ 26248)
    (hk : 26249 ≤ k) (hk' : k ≤ 29140) (t : ℕ) :
    Tendsto (fun x => gain j * keep (select j t) * weight k t *
      single i j k (select j t) x (W H x) (r x)) atTop (𝓝 0) := by
  by_cases h : weight k t = 0
  · simp only [h,mul_zero,zero_mul]
    exact tendsto_const_nhds
  have ht := cross_limit hr i hj hk hk' (RoughThreshold.select_le j t)
    (fun hs => RoughThreshold.cut_ok h hs hk)
  simpa only [mul_zero] using ht.const_mul (gain j * keep (select j t) * weight k t)

theorem mixed_off (hr : Distribution r) (i : Owner) (hj : j ≤ 26248)
    (hk : 26249 ≤ k) (hk' : k ≤ 29140) :
    Tendsto (fun x => entry i j k x (W H x) (r x)) atTop (𝓝 0) := by
  have ht := (tendsto_finsetSum active fun t _ => single_off hr i hj hk hk' t).div_const width
  simp only [sum_const_zero,zero_div] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 1] with x hx
  exact (mixed_entry hx i _ _ hj hk hk').symm

theorem outer_cell (i : Owner) (hj : 26248 < j) (hk : 26248 < k) (hj' : j ≤ 29140)
    (r : ℕ → ℕ) :
    Tendsto (fun x => entry i j k x (W H x) (r x)) atTop
      (𝓝 (if j = k then RoughPrice.physical j * J i j else 0)) := by
  have ht := (ordinary_limit i j k r).const_mul
    (-((∑ t ∈ active, weight j t * weight k t) / width))
  have he : -((∑ t ∈ active, weight j t * weight k t) / width) *
      (RoughPrice.auxCost * (if j = k then J i j else 0)) =
      (if j = k then RoughPrice.physical j * J i j else 0) := by
    by_cases h : j = k
    · subst k
      rw [ite_eq_left rfl,ite_eq_left rfl,RoughPrice.physical,ite_eq_right hj.not_ge]
      have hp := RoughThreshold.priced_sq hj'
      rw [←mul_sum] at hp
      simp only [sq,RoughThreshold.column] at hp
      rw [←neg_neg (RoughPrice.outer _),←hp]
      ring
    rw [ite_eq_right h,ite_eq_right h,mul_zero,mul_zero]
  rw [he] at ht
  apply ht.congr'
  exact Eventually.of_forall fun _ => (outer_entry _ _ _ _ hj hk).symm

def income (i : Owner) (j : ℕ) :=
  if j ≤ 26248 then credit i j else RoughPrice.physical j * J i j

theorem entry_limit (hr : Distribution r) (hs : ScalarBounds) (i : Owner)
    (hj : j ∈ layers) (hk : k ∈ layers) :
    Tendsto (fun x => entry i j k x (W H x) (r x)) atTop
      (𝓝 (if j = k then income i j else 0)) := by
  by_cases h : j ≤ 26248
  · by_cases g : k ≤ 26248
    · by_cases e : j = k
      · subst k
        rw [ite_eq_left rfl,income,ite_eq_left h]
        exact credit_limit hr hs i h
      rw [ite_eq_right e]
      exact inner_off hr i h g e
    rw [ite_eq_right (show j ≠ k by omega)]
    exact mixed_off hr i h (by omega) ((under _).mp hk)
  by_cases g : k ≤ 26248
  · rw [ite_eq_right (show j ≠ k by omega)]
    apply (mixed_off hr i g (by omega) ((under _).mp hj)).congr'
    exact Eventually.of_forall fun _ => entry_symm ..
  rw [income,ite_eq_right h]
  exact outer_cell i (not_le.mp h) (not_le.mp g) ((under _).mp hj) r

theorem income_ge (hs : ScalarBounds) (i : Owner) (j : ℕ) :
    RoughPrice.physical j * J i j ≤ income i j := by
  rw [income]
  split
  · exact credit_ge hs i ‹_›
  exact le_rfl

#print axioms inner_off
#print axioms single_off
#print axioms mixed_off
#print axioms outer_cell
#print axioms entry_limit
#print axioms income_ge
end PrimeGap37.RoughChoice
end

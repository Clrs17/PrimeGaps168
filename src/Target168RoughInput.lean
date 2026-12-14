import Target168RoughGrams

/-! target168_rough_threshold.md §3. The outstanding distribution input
    concerns the two frozen rows with their true unit center. The one-variable
    limits here are for scalar (.inner a a) on the actual shifted rough window. -/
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

def distributed (r : ℕ → ℕ) (i : Owner) (j k : ℕ) (q : Test) : Prop :=
  Tendsto (fun x => analytic q trial i j k x (W H x) (r x)) atTop (𝓝 0)

structure Distribution (r : ℕ → ℕ) : Prop where
  inner (i : Owner) {j k a d : ℕ} : j ≤ 26248 → k ≤ 26248 → a < 18 → d < 18 →
    (j ≠ k ∨ a = d) → distributed r i j k (.inner a d)
  last (i : Owner) {j k a : ℕ} : j ≤ 26248 → k ≤ 26248 → j ≠ k → a < 18 →
    distributed r i j k (.last a)
  single (i : Owner) {j k a : ℕ} : j ≤ 26248 → 26249 ≤ k → k ≤ 29140 → a < 18 →
    10*j+10*k ≤ RoughPrice.sectionT a → distributed r i j k (.single a)

def ScalarBounds : Prop :=
  ∀ (i : Owner) (a : ℕ), 1 ≤ a → a < 18 →
    ∃ z : ℝ, Tendsto (scalar (.inner a a) i) atTop (𝓝 z) ∧ keep a * keep a * z ≤ keep a

attribute [local irreducible] U terminal V RoughLabel.A
theorem real_inner (i : Owner) (j k x w b : ℕ) (ha : a < 18) (hd : d < 18) :
    joint i j k a d x w b = gram (.inner a d) trial i j k x w b := by
  simp only [joint,tested,ite_eq_left ha,ite_eq_left hd]
  rfl

theorem real_last (i : Owner) (j k x w b : ℕ) (ha : a < 18) :
    joint i j k a 18 x w b = gram (.last a) trial i j k x w b := by
  simp only [joint,tested,ite_eq_left ha,ite_eq_right (lt_irrefl 18)]
  rfl

theorem real_single (i : Owner) (j k x w b : ℕ) (ha : a < 18) :
    single i j k a x w b = gram (.single a) trial i j k x w b := by
  simp only [single,tested,ite_eq_left ha]
  rfl

theorem atom_limit (hr : Distribution r) (i : Owner) (hj : j ≤ 26248) (hk : k ≤ 26248) :
    Tendsto (fun x => atomSum i j k x (W H x) (r x)) atTop
      (𝓝 (if j = k then J i j else 0)) := by
  have ha : (0:ℕ) < 18 := by decide
  have hc := hr.inner i hj hk ha ha (Or.inr rfl)
  have he : Tendsto (fun x => gram (.inner 0 0) fixed.t i j k x (W H x) (r x)) atTop
      (𝓝 (if j = k then J i j else 0)) := by
    by_cases h : j = k
    · subst k
      have hs := GateAuditCenter.only_prime (.inner 0 0) i (Or.inr (Or.inl ⟨0,Or.inl rfl⟩))
      rw [ite_eq_left rfl]
      simpa only [one_mul,J] using GateAuditCenter.same_gram (.inner 0 0) fixed i j H r hc hs
    rw [ite_eq_right h]
    exact GateAuditCenter.off_gram _ fixed i h H r hc
  apply he.congr'
  filter_upwards [eventually_gt_atTop 1] with x hx
  exact ((atom_joint hx i j k _ _).trans (real_inner i j k x _ _ ha ha)).symm

theorem last_off (hr : Distribution r) (i : Owner) (hj : j ≤ 26248) (hk : k ≤ 26248)
    (hne : j ≠ k) (ha : a < 18) :
    Tendsto (fun x => joint i j k a 18 x (W H x) (r x)) atTop (𝓝 0) := by
  apply (GateAuditCenter.off_gram (.last a) fixed i hne H r (hr.last i hj hk hne ha)).congr'
  exact Eventually.of_forall fun _ => (real_last _ _ _ _ _ _ ha).symm

theorem joint_off (hr : Distribution r) (i : Owner) (hj : j ≤ 26248) (hk : k ≤ 26248)
    (hne : j ≠ k) (ha : a ≤ 18) (hd : d ≤ 18) :
    Tendsto (fun x => joint i j k a d x (W H x) (r x)) atTop (𝓝 0) := by
  rcases ha.eq_or_lt with rfl|ha
  · rcases hd.eq_or_lt with rfl|hd
    · simpa only [ite_eq_right hne,mul_zero] using terminal_limit i hj hk r
    apply (last_off hr i hk hj (Ne.symm hne) hd).congr'
    exact Eventually.of_forall fun _ => joint_swap .. 
  rcases hd.eq_or_lt with rfl|hd
  · exact last_off hr i hj hk hne ha
  apply (GateAuditCenter.off_gram (.inner a d) fixed i hne H r
    (hr.inner i hj hk ha hd (Or.inl hne))).congr'
  exact Eventually.of_forall fun _ => (real_inner _ _ _ _ _ _ ha hd).symm

theorem cross_limit (hr : Distribution r) (i : Owner) (hj : j ≤ 26248) (hk : 26249 ≤ k)
    (hk' : k ≤ 29140) (ha : a ≤ 18) (hc : a < 18 → 10*j+10*k ≤ RoughPrice.sectionT a) :
    Tendsto (fun x => single i j k a x (W H x) (r x)) atTop (𝓝 0) := by
  rcases ha.eq_or_lt with rfl|ha
  · exact terminal_cross i hj hk r
  have hne : j ≠ k := by omega
  apply (GateAuditCenter.off_gram (.single a) fixed i hne H r
    (hr.single i hj hk hk' ha (hc ha))).congr'
  exact Eventually.of_forall fun _ => (real_single _ _ _ _ _ _ ha).symm

#print axioms real_inner
#print axioms real_last
#print axioms real_single
#print axioms atom_limit
#print axioms last_off
#print axioms joint_off
#print axioms cross_limit
end PrimeGap37.RoughChoice
end

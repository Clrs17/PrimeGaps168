import Target168PreUXColumns

/-! The exact marked divisor in P or Q is small. Reuse the existing
GateAuditCenter estimates for a single summand and the power set. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open GateAuditCenter (Test single_bound sum_fixed powers_bound)
open RoughInner (wt mass)
open RoughLabel (single inversion)
open RoughLarge (remaining reduced residual)
open GateAuditOrdinary (Arm radius)
variable {x p : ℕ} {D S : Finset ℕ}

def tiny (x : ℕ) (D : Finset ℕ) : Prop :=
  (∀ p ∈ D, (0.089:ℝ) < wt x p) ∧ mass x D < 0.5

theorem tiny.sub (h : tiny x D) (hs : S ⊆ D) : tiny x S := by
  refine ⟨fun _ hp => h.1 _ (hs hp),lt_of_le_of_lt ?_ h.2⟩
  exact sum_le_sum_of_subset_of_nonneg hs fun p hp _ =>
    (show (0:ℝ) ≤ 0.089 by norm_num).trans (h.1 p hp).le

theorem tiny.card (h : tiny x D) : D.card ≤ 11 := by
  have hh : (D.card:ℝ)*0.089 ≤ mass x D := by
    simpa only [sum_const,nsmul_eq_mul,mass] using sum_le_sum (fun p hp => (h.1 p hp).le)
  have hc : (D.card:ℝ) ≤ 11 := by linarith [h.2]
  exact_mod_cast hc

theorem tiny.wt_mem (h : tiny x D) (hp : p ∈ D) : wt x p ∈ Set.Icc (0:ℝ) 2 := by
  have hu := (h.sub (singleton_subset_iff.mpr hp)).2
  rw [mass,sum_singleton] at hu
  exact ⟨by linarith [h.1 p hp],by linarith⟩

theorem inv_bound (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (x : ℕ) (D : Finset ℕ), tiny x D → |inversion k x D| ≤ C := by
  obtain ⟨B,hb,hf⟩ := single_bound k
  refine ⟨1+11*B,by positivity,fun x D h => ?_⟩
  rw [inversion,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_one]
  exact add_le_add le_rfl ((sum_fixed D 11 h.card hb.le
    (fun _ hp => hf _ (h.wt_mem hp))).trans_eq (by norm_num))

theorem rem_bound (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (x : ℕ) (D : Finset ℕ), tiny x D → |remaining k x D| ≤ C := by
  obtain ⟨B,hb,hf⟩ := inv_bound k
  refine ⟨1+2048*B,by positivity,fun x D h => ?_⟩
  rw [remaining]
  split_ifs
  · rw [abs_one]; exact le_add_of_nonneg_right (by positivity)
  · refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    exact (sum_fixed D.powerset 2048 (powers_bound h.card) hb.le
      (fun _ hs => hf _ _ (h.sub (mem_powerset.mp hs)))).trans_eq (by norm_num)
  rw [abs_zero]
  positivity

theorem reduced_bound (b : Arm) (h : tiny x D) : |reduced b x D| ≤ 2048 := by
  have hr : 0 < radius b := by cases b <;> norm_num [radius]
  refine (sum_fixed D.powerset 2048 (powers_bound h.card) zero_le_one ?_).trans
    (le_of_eq (by norm_num))
  intro S hs
  have hm : 0 ≤ mass x S := sum_nonneg fun p hp => ((h.sub (mem_powerset.mp hs)).wt_mem hp).1
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ (div_nonneg hm hr.le)) zero_le_one

theorem kernel_tiny : ∃ C : ℝ, 0 < C ∧
    ∀ (x : ℕ) (D : Finset ℕ), tiny x D →
    |(residual x D).1| ≤ C ∧ |(residual x D).2| ≤ C := by
  have hc : IsCompact (GateAuditSel.kernels '' Metric.closedBall (0:ℝ × ℝ) 2048) :=
    (isCompact_closedBall _ _).image GateAuditSel.kernels_cont
  obtain ⟨C,hc,h⟩ := hc.isBounded.exists_pos_norm_le
  refine ⟨C,hc,fun x D ht => ?_⟩
  have hs : (reduced .wide x D,reduced .terminal x D) ∈ Metric.closedBall (0:ℝ × ℝ) 2048 := by
    rw [Metric.mem_closedBall,Prod.dist_eq,max_le_iff]
    simpa only [Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero] using
      And.intro (reduced_bound .wide ht) (reduced_bound .terminal ht)
  have hb := h (residual x D) ⟨_,hs,rfl⟩
  rwa [←dist_zero_right,Prod.dist_eq,max_le_iff,Prod.fst_zero,Prod.snd_zero,
    Real.dist_eq,Real.dist_eq,sub_zero,sub_zero] at hb

#print axioms inv_bound
#print axioms rem_bound
#print axioms reduced_bound
#print axioms kernel_tiny
end PrimeGap37.PreUX

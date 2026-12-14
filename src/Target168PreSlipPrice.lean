import Target168PreWindow
/-! §5 of the last solution. This is the second mesh, chosen after
all coarse thresholds. Only the actual nonzero terms are charged. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 2000000

theorem slip_paid (T : GateAuditCenter.Test) (i : Box.Owner) (j k : ℕ)
    (hl : ExtY.Legal T j k) (r b A : ℕ) (K C : ℝ) (hk : 0 < K) (hc : 1 ≤ C) :
    ∀ᶠ x : ℕ in atTop, ProgressionMoment x r b K →
    ∀ (R : ℕ), (Real.log x)^(degree r b A+2) ≤ R →
    ∀ (S : Finset ℕ) (f : ℕ → ℝ), S ⊆ Icc 1 (3*x) →
      (∀ n ∈ S, n ∉ ExtY.interval i x) →
      (∀ n ∈ S, |f n| ≤ divisorWeight r (Real.log x) n) →
      (∀ n ∈ S, f n ≠ 0 → ∃ m ∈ ExtY.interval i x, |(n:ℝ)-m| ≤ C/(R:ℝ)*x) →
      ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ), ExtY.Projects (root x) ω a →
      (∑ q ∈ moduli i j k x, weight q * absoluteError S f q a) ≤ x/(Real.log x)^A := by
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hC := zero_lt_one.trans_le hc
  filter_upwards [weighted_aux T i j k hl r b A K hk, span_live T i j k hl,
    short_log_width (degree r b A+1),log_budget hk hC.le (degree r b A) 0,
    hlog.eventually (eventually_ge_atTop 1)] with x hw hs hwid hlog' hx
  intro hp R hR S f hS hout hf hy ω a ha
  let U := S.filter (fun n => f n ≠ 0)
  let d := C / (Real.log x)^(degree r b A+1)
  have hL := zero_lt_one.trans_le hx
  have hd : 0 < d := by unfold d; positivity
  have hR' : C/(R:ℝ) ≤ d :=
    div_le_div_of_nonneg_left hC.le (by positivity) ((pow_le_pow_right₀ hx (by omega)).trans hR)
  have hu := hwid.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hc (by positivity)) (Nat.cast_nonneg x))
  have hsub : U ⊆ S := filter_subset _ _
  have he : (∑ q ∈ moduli i j k x, weight q * absoluteError S f q a) =
      ∑ q ∈ moduli i j k x, weight q * absoluteError U f q a := by
    rw [joint_abs,joint_abs]
    symm
    refine sum_subset (fun p h => mem_product.mpr ⟨(mem_product.mp h).1,hsub (mem_product.mp h).2⟩) ?_
    intro p hnp hnu
    have hz : f p.2 = 0 := by
      by_contra h
      exact hnu (mem_product.mpr ⟨(mem_product.mp hnp).1,
        mem_filter.mpr ⟨(mem_product.mp hnp).2,h⟩⟩)
    simp [hz]
  rw [he]
  refine hw hp ω a ha U f (fun _ => 1) d (hsub.trans hS) hd.le
    (fun n hn => by simpa using hf n (hsub hn)) ?_ (hlog' _ (by simp [d]))
  simp only [one_pow,mul_one]
  let lo := x + Harmonic.shift i
  let hi := 2*x-168 + Harmonic.shift i
  have hclose (n : ℕ) (hn : n ∈ U) :
      ¬ (lo ≤ n ∧ n ≤ hi) ∧ (lo:ℝ)-n ≤ d*x ∧ (n:ℝ)-hi ≤ d*x := by
    obtain ⟨m,hm,hm'⟩ := hy n (hsub hn) (mem_filter.mp hn).2
    have hh := abs_le.mp (hm'.trans (mul_le_mul_of_nonneg_right hR' (Nat.cast_nonneg _)))
    have hm₁ : (lo:ℝ) ≤ m := Nat.cast_le.mpr (mem_Icc.mp hm).1
    have hm₂ : (m:ℝ) ≤ hi := Nat.cast_le.mpr (mem_Icc.mp hm).2
    exact ⟨fun h => hout n (hsub hn) (mem_Icc.mpr h),by linarith,by linarith⟩
  have h₁ := hs ω a ha (U.filter (· < lo)) (d*x) hu (by
    intro n hn m hm
    have hn' : (n:ℝ) < lo := Nat.cast_lt.mpr (mem_filter.mp hn).2
    linarith [(hclose m (mem_filter.mp hm).1).2.1])
  have h₂ := hs ω a ha (U.filter (fun n => ¬ n < lo)) (d*x) hu (by
    intro n hn m hm
    have hm' : hi < m := lt_of_not_ge fun h =>
      (hclose m (mem_filter.mp hm).1).1 ⟨le_of_not_gt (mem_filter.mp hm).2,h⟩
    have hm'' : (hi:ℝ) < m := Nat.cast_lt.mpr hm'
    linarith [(hclose n (mem_filter.mp hn).1).2.2])
  rw [sum_product] at h₁ h₂ ⊢
  refine le_trans ?_ ((add_le_add h₁ h₂).trans_eq (by ring))
  rw [← sum_add_distrib]
  exact (sum_congr rfl fun q _ =>
    (sum_filter_add_sum_filter_not U (· < lo) (fun n => joint a (q,n))).symm).le

#print axioms slip_paid
end PrimeGap37.PreX
end

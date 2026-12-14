import Target168PreWeighted
import Target168PreWidth
import Target168PreCoarsePrice
/-! Last solution §5.2 Short window endpoints, including smoothing
outside the window, and piecewise-Lipschitz scalar error. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 1600000

theorem window_paid (T : GateAuditCenter.Test) (i : Box.Owner) (j k : ℕ)
    (hl : ExtY.Legal T j k) (r b A : ℕ) (K : ℝ) (hk : 0 < K) (C : ℝ) (hc : 1 ≤ C) :
    ∀ᶠ x : ℕ in atTop, ProgressionMoment x r b K →
    ∀ (S : Finset ℕ) (f : ℕ → ℝ), S ⊆ Icc 1 (3*x) →
      (∀ n ∈ S, |f n| ≤ divisorWeight r (Real.log x) n) →
      (∀ n ∈ S, ∀ m ∈ S, (n:ℝ)-m ≤ C/Real.log x^(degree r b A+1)*x) →
      ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ), ExtY.Projects (root x) ω a →
      (∑ q ∈ moduli i j k x, weight q * absoluteError S f q a) ≤ x/(Real.log x)^A := by
  filter_upwards [weighted_aux T i j k hl r b A K hk, span_live T i j k hl,
    short_log_width (degree r b A+1),log_budget hk (zero_le_one.trans hc) (degree r b A) 0,
    eventually_gt_atTop 1] with x hw hs hwid hl' hx
  intro hp S f hS hf hy ω a ha
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hL := Real.log_pos hx1
  have hC := zero_lt_one.trans_le hc
  have h0 : 0 ≤ logCap x := by unfold logCap; positivity
  let d := C/Real.log x^(degree r b A+1)
  have hd : 0 < d := by unfold d; positivity
  have hu := hwid.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hc (by positivity)) (Nat.cast_nonneg x))
  apply hw hp ω a ha S f (fun _ => 1) d hS hd.le (by simpa using hf)
  · simp only [one_pow,mul_one]
    refine (hs ω a ha S (d*x) hu hy).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) x) hd.le]
  · apply hl'
    simp [d]

theorem scalar_paid (T : GateAuditCenter.Test) (i : Box.Owner) (j k : ℕ)
    (hl : ExtY.Legal T j k) (r b A : ℕ) (K : ℝ) (hk : 0 < K) (C : ℝ) (_hc : 0 ≤ C) :
    ∀ᶠ x : ℕ in atTop, ProgressionMoment x r b K →
    ∀ (S : Finset ℕ) (f : ℕ → ℝ), S ⊆ Icc 1 (3*x) →
      (∀ n ∈ S, |f n| ≤ divisorWeight r (Real.log x) n *
        (C/Real.log x^(degree r b A+1))) →
      ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ), ExtY.Projects (root x) ω a →
      (∑ q ∈ moduli i j k x, weight q * absoluteError S f q a) ≤ x/(Real.log x)^A := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [weighted_aux T i j k hl r b A K hk, span_live T i j k hl,
    log_budget hk (show 0 ≤ 2*C^2 by positivity) (degree r b A) 0,
    hlog.eventually (eventually_ge_atTop 1),eventually_gt_atTop 1] with x hw hs hl' hL hx
  intro hp S f hS hf ω a ha
  change 1 ≤ Real.log (x:ℝ) at hL
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hl0 := zero_lt_one.trans_le hL
  have h0 : 0 ≤ logCap x := by unfold logCap; positivity
  let d := C/Real.log x^(degree r b A+1)
  have hy : (x:ℝ)^(0.539:ℝ) ≤ 3*x := by
    refine (Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num : (0.539:ℝ) ≤ 1)).trans ?_
    rw [Real.rpow_one]; linarith
  apply hw hp ω a ha S f (fun _ => d) (2*d^2) hS (by positivity) hf
  · rw [← sum_mul]
    have hu := hs ω a ha S _ hy (fun n h m _ => by
      have hn : (n:ℝ) ≤ 3*x := by exact_mod_cast (mem_Icc.mp (hS h)).2
      linarith [Nat.cast_nonneg (α:=ℝ) m])
    refine (mul_le_mul_of_nonneg_right hu (sq_nonneg d)).trans ?_
    nlinarith only [show 0 ≤ (x:ℝ)*d^2*logCap x^(2^7:ℕ) by positivity]
  · apply hl'
    simp only [d,div_pow,pow_zero,mul_one,Nat.add_zero,← mul_div_assoc]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact le_self_pow₀ (one_le_pow₀ hL) (by decide)

#print axioms window_paid
#print axioms scalar_paid

end PrimeGap37.PreX
end

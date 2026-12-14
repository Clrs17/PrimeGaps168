import Target168PrePairPrice
/-! Last solution §5 (6). Fine grid chosen only after the coarse
grid; a lower cutoff for moving thresholds is enforced by 1 ≤ δY. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 1600000

theorem log_budget {K C : ℝ} (hk : 0 < K) (hc : 0 ≤ C) (N k : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ d : ℝ, d ≤ C*Real.log x^k / Real.log x^(N+k+1) →
      64*K*d*logCap x^N ≤ 1 := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlog.eventually (eventually_ge_atTop 1),hlog.eventually
    (eventually_ge_atTop (64*K*C*2^N))] with x hx hh
  change 1 ≤ Real.log (x:ℝ) at hx
  change 64*K*C*2^N ≤ Real.log x at hh
  intro d hd
  have hl := zero_lt_one.trans_le hx
  have hp : 0 < logCap x := by unfold logCap; positivity
  have h : logCap x^N ≤ (2*Real.log x)^N :=
    pow_le_pow_left₀ hp.le (by unfold logCap; linarith) _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ 64*K)) (pow_pos hp _).le).trans ?_
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [show 64*K*(C*Real.log x^k/Real.log x^(N+k+1))*(2*Real.log x)^N =
    (64*K*C*2^N)/Real.log x by rw [pow_succ,pow_add,mul_pow]; field_simp]
  exact (div_le_one hl).mpr hh

theorem coarse_paid {ι : Type*} (T : GateAuditCenter.Test) (i : Box.Owner) (j k : ℕ)
    (hl : ExtY.Legal T j k) (r b A c : ℕ) (K C : ℝ) (hk : 0 < K) (hc : 0 ≤ C) :
    ∀ᶠ x : ℕ in atTop, ProgressionMoment x r b K →
    ∀ (I : Finset ι) (M : ι → Finset ℕ) (Y : ι → ℝ) (δ : ℝ) (S : Finset ℕ) (f : ℕ → ℝ),
      0 ≤ δ → δ ≤ 1/2 → δ ≤ C / Real.log x^(degree r b A+c+1) →
      (I.card:ℝ) ≤ Real.log x^c → (∀ l ∈ I, 0 < Y l ∧ 1 ≤ δ*Y l) →
      (∀ l ∈ I, ∀ d ∈ M l, |(d:ℝ)-Y l| ≤ δ*Y l ∧ (d:ℝ) ≤ (x:ℝ)^(0.46:ℝ)) →
      S ⊆ Icc 1 (3*x) →
      (∀ n ∈ S, |f n| ≤ divisorWeight r (Real.log x) n * exceptional (I.biUnion M) n) →
      ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ), ExtY.Projects (root x) ω a →
      (∑ q ∈ moduli i j k x, weight q * absoluteError S f q a) ≤ x/(Real.log x)^A := by
  filter_upwards [weighted_small T i j k hl r b A K hk,
    log_budget hk (show 0 ≤ 6*C by positivity) (degree r b A) c] with x hw hb
  intro hp I M Y δ S f hd hd' he hi hy hm hs hf ω a ha
  apply hw hp ω a ha _ S f hs _ hf
  · apply hb
    refine (coarse_sum I M Y hd hd' hy (fun l h d h' => (hm l h d h').1)).trans ?_
    refine (mul_le_mul hi (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 6))
      (by positivity) ((Nat.cast_nonneg _).trans hi)).trans_eq ?_
    ring
  · intro d h
    obtain ⟨l,h,h'⟩ := mem_biUnion.mp h
    refine ⟨Nat.cast_pos (α:=ℝ) |>.mp ?_,(hm l h d h').2⟩
    nlinarith [(hy l h).1,(abs_le.mp (hm l h d h').1).1]

#print axioms log_budget
#print axioms coarse_paid

end PrimeGap37.PreX
end


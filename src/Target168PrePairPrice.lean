import Target168PreMoment
import Target168PreThin
/-! Last solution §5. Price the actual same-bin mark set from PreUX.
The set and grid are chosen before the coherent representative. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 1500000

theorem grid_budget (K : ℝ) (hk : 0 < K) (N : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ R : ℕ, Real.log x^(N+2) ≤ R → ∀ D : Finset ℕ,
      harmonic D ≤ (1+Real.log x)*(4*(2/(R:ℝ))+2/R) →
      64*K*harmonic D*logCap x^N ≤ 1 := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlog.eventually (eventually_ge_atTop 1),hlog.eventually
    (eventually_ge_atTop (640*K*2^(N+1)))] with x hx hc
  change 1 ≤ Real.log (x:ℝ) at hx
  change 640*K*2^(N+1) ≤ Real.log x at hc
  intro R hr D hD
  have hx0 := zero_lt_one.trans_le hx
  have hp : 0 < (R:ℝ) := (pow_pos hx0 _).trans_le hr
  have h1 : 0 < logCap x := by unfold logCap; positivity
  have hh : logCap x^(N+1) ≤ (2*Real.log x)^(N+1) :=
    pow_le_pow_left₀ h1.le (by unfold logCap; linarith) _
  rw [mul_pow] at hh
  have h : 640*K*logCap x^(N+1) ≤ (R:ℝ) := by
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 640*K)).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
    rw [← pow_succ']
    exact hr
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD
    (by positivity : 0 ≤ 64*K)) (pow_pos h1 _).le).trans ?_
  rw [show 64*K*((1+Real.log x)*(4*(2/(R:ℝ))+2/R))*logCap x^N =
    (640*K*logCap x^(N+1))/R by unfold logCap; ring]
  exact (div_le_one hp).mpr h

theorem pair_under {x : ℕ} (hx : 1 ≤ (x:ℝ)) {Z : ℝ} (hz : 0 ≤ Z)
    (hz' : Z ≤ (x:ℝ)^(0.2:ℝ)) :
    Z^2 ≤ (x:ℝ)^(0.46:ℝ) := by
  refine (pow_le_pow_left₀ hz hz' 2).trans ?_
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hx)]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

theorem pair_paid (T : GateAuditCenter.Test) (i : Box.Owner) (j k : ℕ)
    (hl : ExtY.Legal T j k) (r b A : ℕ) (K : ℝ) (hk : 0 < K) :
    ∀ᶠ x : ℕ in atTop, ProgressionMoment x r b K →
    ∀ (R : ℕ) (Z : ℝ) (D S : Finset ℕ) (f : ℕ → ℝ),
      Real.log x^(degree r b A+2) ≤ R → 0 ≤ Z → Z ≤ (x:ℝ)^(0.2:ℝ) →
      harmonic D ≤ (1+Real.log x)*(4*(2/(R:ℝ))+2/R) →
      (∀ d ∈ D, 0 < d ∧ (d:ℝ) < Z^2) → S ⊆ Icc 1 (3*x) →
      (∀ n ∈ S, |f n| ≤ divisorWeight r (Real.log x) n * exceptional D n) →
      ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ), ExtY.Projects (root x) ω a →
      (∑ q ∈ moduli i j k x, weight q * absoluteError S f q a) ≤ x/(Real.log x)^A := by
  filter_upwards [weighted_small T i j k hl r b A K hk,grid_budget K hk (degree r b A),
    eventually_ge_atTop 1] with x h1 h2 hx
  intro hp R Z D S f hr hz hz' hD hd hs hf ω a ha
  have hx' : 1 ≤ (x:ℝ) := by exact_mod_cast hx
  exact h1 hp ω a ha D S f hs (fun d h => ⟨(hd d h).1,
    (hd d h).2.le.trans (pair_under hx' hz hz')⟩) hf (h2 R hr D hD)

#print axioms grid_budget
#print axioms pair_under
#print axioms pair_paid
end PrimeGap37.PreX
end

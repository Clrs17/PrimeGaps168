import Target168PreProgression
/-! Last solution §5. Cauchy over the two centres and all weighted
moduli once; r is any fixed divisor exponent of the actual expansion. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 1600000

def mdeg (r b : ℕ) := b+2*r+2^(7+b)

theorem moment_bound {X r b a : ℕ} {S Q : Finset ℕ} {K : ℝ}
    (hx : 1 ≤ (X:ℝ)) (hk : 0 ≤ K) (hs : S ⊆ Icc 1 (3*X))
    (hp : ProgressionMoment X r b K)
    (hq : ∀ q ∈ Q, 0 < q ∧ (q:ℝ) ≤ (X:ℝ)^(0.539:ℝ)) :
    moment Q S a r (Real.log X) ≤ 8*K*X*logCap X^mdeg r b := by
  have hl : 0 ≤ logCap X := by unfold logCap; exact add_nonneg zero_le_one (Real.log_nonneg hx)
  have hsub : Q ⊆ Icc 1 X := by
    intro q hh
    refine mem_Icc.mpr ⟨(hq q hh).1,Nat.cast_le (α:=ℝ) |>.mp ?_⟩
    exact (hq q hh).2.trans ((Real.rpow_le_rpow_of_exponent_le hx
      (by norm_num : (0.539:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  let f := fun n => (divisorWeight r (Real.log X) n)^2
  let C := 8*K*X*logCap X^(b+2*r)
  have h0 : 0 ≤ C := by unfold C; positivity
  have h1 : (∑ q ∈ Q, tau q ^ (7+b)/(q:ℝ)) ≤ logCap X^(2^(7+b)) :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by unfold tau; positivity)).trans
      (PrimeGap186.sum_card_divisors_pow_div_le_log_pow (7+b) X)
  rw [moment,sum_product,mdeg,pow_add,← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 h0)
  rw [mul_sum]
  refine sum_le_sum fun q hh => ?_
  obtain ⟨hpos,hcap⟩ := hq q hh
  have h := priced_residue hx hk hs hp hpos hcap
  have hu := unit_of_all hpos S f (fun _ => sq_nonneg _) h
  change ∑ n ∈ S, joint a (q,n) * f n ≤ _
  rw [joint_one]
  refine (mul_le_mul_of_nonneg_left (add_le_add (h a) hu)
    (by unfold weight; positivity : 0 ≤ weight q)).trans_eq ?_
  rw [pow_add (tau q) 7 b]
  unfold weight tau
  ring

def degree (r b A : ℕ) := mdeg r b + (2^7:ℕ) + 2*A

theorem weighted_small (T : GateAuditCenter.Test) (i : Box.Owner) (j k : ℕ)
    (hl : ExtY.Legal T j k) (r b A : ℕ) (K : ℝ) (hk : 0 < K) :
    ∀ᶠ x : ℕ in atTop, ProgressionMoment x r b K →
    ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ), ExtY.Projects (root x) ω a →
    ∀ (D S : Finset ℕ) (f : ℕ → ℝ), S ⊆ Icc 1 (3*x) →
      (∀ d ∈ D, 0 < d ∧ (d:ℝ) ≤ (x:ℝ)^(0.46:ℝ)) →
      (∀ n ∈ S, |f n| ≤ divisorWeight r (Real.log x) n * exceptional D n) →
      64*K*harmonic D*logCap x^degree r b A ≤ 1 →
      (∑ q ∈ moduli i j k x, weight q * absoluteError S f q a) ≤
        (x:ℝ)/(Real.log x)^A := by
  filter_upwards [PreFRO.live_facts_eventually,cost_actual T i j k hl,
    eventually_gt_atTop 1] with x h0 hc hx
  intro hp ω a ha D S f hs hd hf hh
  have hx1 : 1 < (x:ℝ) := by exact_mod_cast hx
  have hL := Real.log_pos hx1
  have hl0 : 0 < logCap x := by unfold logCap; positivity
  have hH : 0 ≤ harmonic D := sum_nonneg fun _ _ => by positivity
  have hu := (h0 T i j k hl ω a ha).2
  have hm := moment_bound (a:=a) (Q:=moduli i j k x) hx1.le hk.le hs hp
    (fun q h => ⟨(hu q h).positive,(hu q h).level_lt.le⟩)
  refine (hc ω a ha D S f r (fun n h => by exact_mod_cast (mem_Icc.mp (hs h)).2) hd hf).trans ?_
  apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans ?_
  rw [div_pow,le_div_iff₀ (by positivity)]
  change 8*K*x*logCap x^mdeg r b*(8*x*harmonic D*logCap x^(2^7:ℕ))*_ ≤ _
  have h1 : (Real.log x ^ A)^2 ≤ logCap x^(2*A) := by
    rw [← pow_mul,Nat.mul_comm]
    exact pow_le_pow_left₀ hL.le (by unfold logCap; linarith) _
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rw [degree,pow_add,pow_add] at hh
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_left hh (sq_nonneg (x:ℝ))).trans_eq (mul_one _))

#print axioms moment_bound
#print axioms weighted_small
end PrimeGap37.PreX
end

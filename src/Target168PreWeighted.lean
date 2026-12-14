import Target168PreMoment
/-! Last solution §5 (2). For translated window endpoints and scalar
approximation use the same Cauchy moment as for thin divisor marks. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 1600000

theorem weighted_aux (T : GateAuditCenter.Test) (i : Box.Owner) (j k : ℕ)
    (hl : ExtY.Legal T j k) (r b A : ℕ) (K : ℝ) (hk : 0 < K) :
    ∀ᶠ x : ℕ in atTop, ProgressionMoment x r b K →
    ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ), ExtY.Projects (root x) ω a →
    ∀ (S : Finset ℕ) (f m : ℕ → ℝ) (d : ℝ), S ⊆ Icc 1 (3*x) → 0 ≤ d →
      (∀ n ∈ S, |f n| ≤ divisorWeight r (Real.log x) n * m n) →
      (∑ p ∈ moduli i j k x ×ˢ S, joint a p * (m p.2)^2) ≤ 8*x*d*logCap x^(2^7:ℕ) →
      64*K*d*logCap x^degree r b A ≤ 1 →
      (∑ q ∈ moduli i j k x, weight q * absoluteError S f q a) ≤
        (x:ℝ)/(Real.log x)^A := by
  filter_upwards [PreFRO.live_facts_eventually,eventually_gt_atTop 1] with x h0 hx
  intro hp ω a ha S f m d hs hd hf hc hh
  have hx1 : 1 < (x:ℝ) := by exact_mod_cast hx
  have hL := Real.log_pos hx1
  have hl0 : 0 < logCap x := by unfold logCap; positivity
  have hu := (h0 T i j k hl ω a ha).2
  let Q := moduli i j k x
  let X := fun p : ℕ × ℕ => Real.sqrt (joint a p) * divisorWeight r (Real.log x) p.2
  let Z := fun p : ℕ × ℕ => Real.sqrt (joint a p) * m p.2
  have hm := moment_bound (a:=a) (Q:=Q) hx1.le hk.le hs hp
    (fun q h => ⟨(hu q h).positive,(hu q h).level_lt.le⟩)
  have hx' : (∑ p ∈ Q ×ˢ S, X p^2) = moment Q S a r (Real.log x) := by
    refine sum_congr rfl fun p _ => ?_
    dsimp only [X]
    rw [mul_pow,Real.sq_sqrt (joint_pos a p)]
  have hz : (∑ p ∈ Q ×ˢ S, Z p^2) ≤ 8*x*d*logCap x^(2^7:ℕ) := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) hc
    intro p _
    dsimp only [Z]
    rw [mul_pow,Real.sq_sqrt (joint_pos a p)]
  rw [joint_abs]
  refine le_trans (b:=∑ p ∈ Q ×ˢ S, X p*Z p) ?_ ?_
  · refine sum_le_sum fun p h => ?_
    refine (mul_le_mul_of_nonneg_left (hf p.2 (mem_product.mp h).2) (joint_pos a p)).trans_eq ?_
    dsimp only [X,Z]
    rw [mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _),← sq,Real.sq_sqrt (joint_pos a p)]
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq _ X Z).trans ?_
  refine (mul_le_mul (hx'.le.trans hm) hz (by positivity) (by positivity)).trans ?_
  rw [div_pow,le_div_iff₀ (by positivity)]
  have h1 : (Real.log x ^ A)^2 ≤ logCap x^(2*A) := by
    rw [← pow_mul,Nat.mul_comm]
    exact pow_le_pow_left₀ hL.le (by unfold logCap; linarith) _
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rw [degree,pow_add,pow_add] at hh
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_left hh (sq_nonneg (x:ℝ))).trans_eq (mul_one _))

#print axioms weighted_aux

end PrimeGap37.PreX
end


import Target168PreMarkerSum
import Target168PreSJoined
/-! Last solution §5 (5)--(6). Handle the rounding unit simultaneously
with the length term whenever qd≤x. This includes all gates ≤.44858
(with slack for the thin layer) and last-pair products ≤x^.4. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 1500000

def harmonic (D : Finset ℕ) : ℝ := ∑ d ∈ D, 1/(d:ℝ)

theorem cost_low (x : ℕ) (Q D : Finset ℕ) (hq : Q ⊆ Icc 1 x)
    (hd : ∀ d ∈ D, 0 < d) (he : ∀ d ∈ D, ∀ q ∈ Q, d*q ≤ x) :
    markerPrice Q D (3*x) ≤ 8*x*harmonic D*(1+Real.log x)^(2^7:ℕ) := by
  have h0 : 0 ≤ harmonic D := sum_nonneg fun _ _ => by positivity
  have h1 : (∑ q ∈ Q, weight q/q) ≤ (1+Real.log x)^(2^7:ℕ) :=
    (sum_le_sum_of_subset_of_nonneg hq (fun q _ _ => by unfold weight; positivity)).trans
      (PrimeGap186.sum_card_divisors_pow_div_le_log_pow 7 x)
  have h2 : D.card * (∑ q ∈ Q, weight q) ≤
      (x:ℝ)*harmonic D*(∑ q ∈ Q, weight q/q) := by
    rw [harmonic,mul_sum (s:=D),sum_mul]
    have h3 : D.card * (∑ q ∈ Q, weight q) = ∑ _d ∈ D, ∑ q ∈ Q, weight q := by
      rw [sum_const,nsmul_eq_mul]
    rw [h3]
    refine sum_le_sum fun d h => ?_
    rw [mul_sum]
    refine sum_le_sum fun q h' => ?_
    have hd' := hd d h
    have hq' : 0 < q := (mem_Icc.mp (hq h')).1
    have hh : (d:ℝ)*q ≤ (x:ℝ) := by exact_mod_cast he d h q h'
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh (show 0 ≤ 1/(d:ℝ) by positivity))
      (show 0 ≤ weight q/q by unfold weight; positivity))
    field_simp
  change 2*(3*x:ℝ)*harmonic D*_+2*(D.card:ℝ)*_ ≤ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8*(x:ℝ)*harmonic D))
  linarith only [h2]

theorem cost_actual (T : GateAuditCenter.Test) (i : Box.Owner) (j k : ℕ) (hl : ExtY.Legal T j k) :
    ∀ᶠ x : ℕ in atTop, ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ),
      ExtY.Projects (root x) ω a → ∀ (D S : Finset ℕ) (f : ℕ → ℝ) (r : ℕ),
      (∀ n ∈ S, (n:ℝ) ≤ 3*x) →
      (∀ d ∈ D, 0 < d ∧ (d:ℝ) ≤ (x:ℝ)^(0.46:ℝ)) →
      (∀ n ∈ S, |f n| ≤ divisorWeight r (Real.log x) n * exceptional D n) →
      (∑ q ∈ moduli i j k x, weight q * absoluteError S f q a) ≤
        Real.sqrt (moment (moduli i j k x) S a r (Real.log x) *
          (8*x*harmonic D*(1+Real.log x)^(2^7:ℕ))) := by
  filter_upwards [PreFRO.live_facts_eventually,eventually_gt_atTop 1] with x h hx
  intro ω a ha D S f r hs hd hf
  have hq := (h T i j k hl ω a ha).2
  have hx1 : 1 ≤ (x:ℝ) := by exact_mod_cast hx.le
  have hx0 := zero_lt_one.trans_le hx1
  have he : moduli i j k x ⊆ Icc 1 x := by
    intro q h'
    refine mem_Icc.mpr ⟨(hq q h').positive,Nat.cast_le (α:=ℝ) |>.mp ?_⟩
    exact (hq q h').level_lt.le.trans ((Real.rpow_le_rpow_of_exponent_le hx1
      (by norm_num : (0.539:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hprod : ∀ d ∈ D, ∀ q ∈ moduli i j k x, d*q ≤ x := by
    intro d hh q h'
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_mul]
    refine (mul_le_mul (hd d hh).2 (hq q h').level_lt.le (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add hx0]
    exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num :
      (0.46:ℝ)+0.539 ≤ 1)).trans_eq (Real.rpow_one _)
  have h0 : ∀ d ∈ D, 0 < d := fun d h' => (hd d h').1
  refine (exceptional_cost a r _ S D (by positivity) hs
    (fun q h' => ⟨(hq q h').positive,(hq q h').unit⟩) h0 f hf).trans ?_
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (cost_low x _ D he h0 hprod) ?_)
  exact sum_nonneg fun p _ => mul_nonneg (joint_pos a p) (sq_nonneg _)

#print axioms cost_low
#print axioms cost_actual
end PrimeGap37.PreX
end

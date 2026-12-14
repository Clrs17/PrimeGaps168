import Target168PreRepeatPrice
import Target168PreRepeatValue
import Target168PreTauCap
import Target168PreUXLetters

/-! Reuse PreX.repeated_paid's original two-centre calculation
on the remaining exact rough columns, before any prime slots open. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 1600000

theorem rough_repeated_paid (T : GateAuditCenter.Test) (i : Box.Owner) (j k : ℕ)
    (hl : ExtY.Legal T j k) (A r : ℕ) (C : ℝ) (hc : 0 < C) :
    ∀ᶠ x : ℕ in atTop, ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ),
    ExtY.Projects (root x) ω a → ∀ (S : Finset ℕ) (f : ℕ → ℝ), S ⊆ Icc 1 (3*x) →
    (∀ n ∈ S, |f n| ≤ tau n^r*C) →
    (∀ n ∈ S, f n ≠ 0 → allRough x n ∧ ¬ Squarefree n) →
    (∑ q ∈ moduli i j k x, weight q * absoluteError S f q a) ≤
      (x:ℝ)/(Real.log x)^A := by
  let ε : ℝ := 0.01 / (r+1:ℝ)
  have hz := power_log (by norm_num : (0.01:ℝ)+0.939 < 1)
    (26*C) (by positivity) (2^8+1+A)
  filter_upwards [hz,PreFRO.live_facts_eventually,tau_cap 2 ε (by unfold ε; positivity),
    eventually_ge_atTop 3] with x hp h0 hτ hx
  intro ω a ha S f hs hf hr
  have hx' : 1 < x := by omega
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx'
  have hL := Real.log_pos hx1
  have hP : 0 < logCap x := by unfold logCap; positivity
  have hu := (h0 T i j k hl ω a ha).2
  let D := (x:ℝ)^(0.01:ℝ)*C
  have hd : 0 < D := by unfold D; positivity
  have h1 := all_counts x (moduli i j k x) hx1.le
    (fun q h => ⟨(hu q h).positive,(hu q h).level_lt.le⟩)
  have hw (n : ℕ) (h : n ∈ S) : |f n| ≤ D := by
    have hh := (mem_Icc.mp (hs h)).2
    refine (hf n h).trans (mul_le_mul_of_nonneg_right ?_ hc.le)
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (hτ n (by nlinarith)) r).trans ?_
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg x)]
    apply Real.rpow_le_rpow_of_exponent_le hx1.le
    unfold ε
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  have ht (n : ℕ) (h : n ∈ S) (hn : f n ≠ 0) : hasSquare x n := by
    obtain ⟨hrough,hbad⟩ := hr n h hn
    rw [Nat.squarefree_iff_prime_squarefree] at hbad
    push Not at hbad
    obtain ⟨p,hp,hd'⟩ := hbad
    have hp' : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hp,dvd_of_mul_right_dvd hd',(Nat.ne_of_gt (mem_Icc.mp (hs h)).1)⟩
    exact ⟨p,(Real.lt_logb_iff_rpow_lt hx1 (by exact_mod_cast hp.pos : (0:ℝ) < p)).mp
      (hrough p hp'),hd'⟩
  refine le_trans (b:=2*D*∑ q ∈ moduli i j k x, weight q * hitPrice x q) ?_ ?_
  · rw [mul_sum]
    refine sum_le_sum fun q h => ?_
    rw [mul_left_comm (2*D)]
    exact mul_le_mul_of_nonneg_left (weight_both hx1.le (hu q h).squarefree (hu q h).unit
      S hs _ ht hd.le hw) (by unfold weight; positivity)
  · rw [le_div_iff₀ (by positivity)]
    have h3 : Real.log x^A ≤ logCap x^A :=
      pow_le_pow_left₀ hL.le (by unfold logCap; linarith) _
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*D))
      h3 (by positivity) (by positivity)).trans ?_
    rw [Real.rpow_one,Real.rpow_add (by positivity : (0:ℝ)<x),pow_add] at hp
    unfold D
    exact le_trans (le_of_eq (by ring)) hp
#print axioms rough_repeated_paid

end PrimeGap37.PreUX
end


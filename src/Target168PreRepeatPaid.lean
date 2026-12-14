import Target168PreRepeatPrice
import Target168PreRepeatValue
import Target168PreTauCap
/-! The actual nonsquarefree part removed in columns_restore. The
q-centres are both paid before the box count, with no upper restriction
on the repeated prime. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 1600000

theorem repeated_paid (T : GateAuditCenter.Test) (i : Box.Owner) (j k : ℕ)
    (hl : ExtY.Legal T j k) (A : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ),
    ExtY.Projects (root x) ω a → ∀ S : Finset ℕ, S ⊆ Icc 1 (3*x) →
    (∑ q ∈ moduli i j k x, weight q * absoluteError S (PreUX.repeated T x) q a) ≤
      (x:ℝ)/(Real.log x)^A := by
  obtain ⟨C,hc,hb⟩ := PreUX.head_bound hl
  have hz := power_log (by norm_num : (0.01:ℝ)+0.939 < 1)
    (26*C) (by positivity) (2^8+1+A)
  filter_upwards [hz,PreFRO.live_facts_eventually,tau_cap 2 0.01 (by norm_num),
    eventually_ge_atTop 3] with x hp h0 hτ hx
  intro ω a ha S hs
  have hx' : 1 < x := by omega
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx'
  have hL := Real.log_pos hx1
  have hP : 0 < logCap x := by unfold logCap; positivity
  have hu := (h0 T i j k hl ω a ha).2
  let D := (x:ℝ)^(0.01:ℝ)*C
  have hd : 0 < D := by unfold D; positivity
  have h1 := all_counts x (moduli i j k x) hx1.le
    (fun q h => ⟨(hu q h).positive,(hu q h).level_lt.le⟩)
  have hw (n : ℕ) (h : n ∈ S) : |PreUX.repeated T x n| ≤ D := by
    have hh := (mem_Icc.mp (hs h)).2
    exact (repeated_bound T hl hc.le (hb x) hx' n).trans
      (mul_le_mul_of_nonneg_right (hτ n (by nlinarith)) hc.le)
  have ht (n : ℕ) (h : n ∈ S) (hn : PreUX.repeated T x n ≠ 0) : hasSquare x n := by
    obtain ⟨p,_,hd',hp'⟩ := PreUX.repeated_support hl hx' (mem_Icc.mp (hs h)).1 hn
    exact ⟨p,hp',hd'⟩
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
#print axioms repeated_paid

end PrimeGap37.PreX
end


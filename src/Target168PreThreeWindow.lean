import Target168PreThreeInterval
import Target168PreThreeSlices
import Target168PreHighLosses
noncomputable section
open Finset Filter PrimeGap186
open scoped Classical
namespace PrimeGap37.PreThree
open PreUX ExtU
set_option maxHeartbeats 2000000
variable {X R b j d n q r a : ℕ}

open PreX (power_log logCap)
open scoped ContDiff

theorem real_window (e : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ R : ℕ, 1 ≤ R → (R:ℝ) ≤ Real.log X ^ e →
    ∀ j L U : ℕ, 1 ≤ L → (U:ℝ) ≤ 2*center R j →
      ∀ q r a : ℕ, 0 < q → 0 < r → a.Coprime q →
      ‖fullDiscrepancy ((∑ n ∈ Icc L U, Finsupp.single n (sample R j n:ℂ)).filter
        (fun n => Nat.Coprime n r)) q a‖ ≤
        12*(X:ℝ)^(0.01:ℝ)*(r.divisors.card:ℝ) := by
  obtain ⟨B,hB,hmain⟩ := sifted_short_geometric_profiles
  filter_upwards [power_log (by norm_num : (0:ℝ) < 0.01) (B 1) (hB 1).le e,
    eventually_gt_atTop 1] with X hX hx
  intro R hR hr j L U hL hU q r a hq hr' ha
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast hx.le
  have ht := theta_range hR
  have hc : 0 < center R j := pow_pos (zero_lt_one.trans ht.1) _
  let ψ := fun t => (bump R t:ℂ)
  obtain ⟨hs,_,_,hd⟩ := hmain _ ht.1 ht.2
  have hi : ContDiff ℝ 1 ψ := hs.of_le (by simp)
  have hb : ∀ u ∈ Set.Icc (0:ℝ) 2, ‖ψ u‖ ≤ (X:ℝ)^(0.01:ℝ) ∧
      ‖deriv ψ u‖ ≤ (X:ℝ)^(0.01:ℝ) := by
    intro u _
    constructor
    · rw [show ψ u = (bump R u:ℂ) from rfl,Complex.norm_real,
        Real.norm_of_nonneg (bump_bound hR u).1]
      exact (bump_bound hR u).2.trans (Real.one_le_rpow hx1 (by norm_num))
    have hh : ‖iteratedDeriv 1 ψ u‖ ≤ B 1 / (theta R - 1)^1 := hd 1 u
    rw [iteratedDeriv_one,pow_one,theta,add_sub_cancel_left,one_div,div_inv_eq_mul] at hh
    simp only [Real.rpow_zero,mul_one] at hX
    exact hh.trans ((mul_le_mul_of_nonneg_left (hr.trans (pow_le_pow_left₀
      (Real.log_natCast_nonneg _) (by unfold logCap;linarith : Real.log X ≤ logCap X) e))
      (hB 1).le).trans hX)
  have h := squarefree_or_integer_interval_discrepancy_le 2 _ _ (by norm_num) hc
    (by positivity) L U hU ψ hi hb false q r a hq hr' ha
  norm_num [max_eq_right hL,ψ,sample] at h ⊢
  exact h

#print axioms real_window
end PrimeGap37.PreThree
end

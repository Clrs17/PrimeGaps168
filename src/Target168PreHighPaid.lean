import Target168PreHighSum
/-! All ordered triples, all half-octaves, original signs and τ(q)^7.
Any common positive saving suffices after paying the two subpower sums. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT PrePoisson
variable {X : ℕ} {H u s l m : ℝ} {Q : Finset ℕ+}

theorem high_paid (A : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ {H u s l m : ℝ} {Q : Finset ℕ+}
    (G : Family X H u s l m Q) (a : ℕ) (ms : Finset ℕ+) (α : ℕ+ → ℂ) (x y z : FreeAxis),
    1 ≤ x.N → 1 ≤ y.N → 1 ≤ z.N →
    (∀ t ∈ G.keys x y z, ∀ w ∈ grid X, (G.slice x y z t w).Nonempty →
      ‖G.piece a ms α x y z t w‖ ≤ (X:ℝ)^(1-δ) * fee t) →
    (∑ q ∈ Q, ExtH.tau q ^ 7 * ‖trueClass q a ms α x y z (trunc X)‖) ≤
      (X:ℝ)/(Real.log X)^A := by
  have he : 0 < δ/4 := by positivity
  filter_upwards [Family.keys_paid he,grid_small he,eventually_gt_atTop 1,
    power_log (by linarith : δ/4+(1-δ)+δ/4 < 1) 1 zero_le_one A] with X ht hw hx hp
  intro H u s l m Q G a ms α x y z h1 h2 h3 h
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have hlog := Real.log_pos hx'
  have hx0 := zero_lt_one.trans hx'
  have hn : 0 ≤ ∑ t ∈ G.keys x y z, fee t :=
    sum_nonneg fun _ _ => by unfold fee; positivity
  refine (G.priced a ms α x y z (by positivity) h).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hw (by positivity))
    (ht G x y z h1 h2 h3) hn (by positivity)).trans ?_
  rw [← Real.rpow_add hx0,← Real.rpow_add hx0,le_div_iff₀ (by positivity)]
  rw [one_mul,Real.rpow_one] at hp
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog.le
    (by unfold logCap; linarith : Real.log X ≤ logCap X) A) (by positivity)).trans hp

#print axioms high_paid

end PrimeGap37.PreDiv
end


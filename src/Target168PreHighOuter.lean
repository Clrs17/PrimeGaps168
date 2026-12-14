import Target168PreHighVolume
/-! Exact Q/H₀ × A/b² normalisation of the first reduction.
Reserve x^(eps/2) for the product count and smooth separation. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT PreCenter
variable {X : ℕ} {H u s l m : ℝ} {t : Triple} {S : Finset ℕ} {R : ℕ → Finset ℕ}

open ExtV ExtVRows PreMoving PreSecond
def outer (Z : Physical) (m : ℝ) (t : Triple) : ℝ :=
  (Z.Q:ℝ)/H0 Z.x Z.q m * (A t:ℝ) / (b t:ℝ)^2

theorem outer_identity (Z : Physical) (m : ℝ) (t : Triple) (z : ℂ) :
    outer Z m t * Real.sqrt (commonHb Z m t) * Real.sqrt ‖z‖ =
      (Z.x:ℝ) * physicalPrice Z m t z := by
  have hx := base_pos Z
  have he : (Z.x:ℝ)^Z.q = Z.Q := index_rpow Z (Nat.pos_of_ne_zero Z.squarefree.ne_zero)
  unfold outer physicalPrice rowContribution prefactor commonHb
  rw [he,index_rpow Z (A_pos t),index_rpow Z (b_pos t)]
  field_simp

theorem first_cost {C : ℝ} (hc : 0 < C) :
    ∀ᶠ X : ℕ in atTop, ∀ {H u s l m : ℝ} {S : Finset ℕ} {R : ℕ → Finset ℕ}
      {t : Triple} {Z : Physical}, Z.x = X → Linked X H u s l m t S R →
      Minimum Z t S R → m ≤ 1 →
      ∀ (a : ℕ) (I : Finset ℕ) (α : ℕ → ℂ) (β : ℕ → ℕ → ℂ) (ψ : ℤ → ℝ),
      (Function.support ψ).Finite → (∀ n, 0 ≤ ψ n) →
      (∀ n ∈ ExtH.freqBox (C*commonHb Z m t), 1 ≤ ψ n) →
      (X:ℝ)^(eps/2)*outer Z m t * Tsum t a S R I α β (C*commonHb Z m t) ≤
        (X:ℝ)*(X:ℝ)^eps * physicalPrice Z m t (T2 t a S R I α β ψ) := by
  have hi : eps/2 + eps/16 * (2:ℕ) < eps := by push_cast;linarith [eps_pos]
  filter_upwards [length_bound C, power_log hi (2*Real.sqrt C) (by positivity) 0]
    with X hv hlog
  intro H u s l m S R t Z hx F hZ hm a I α β ψ hs hp hψ
  subst X
  have hx := base_pos Z
  have hnon := T2_nonneg t a S R I α β ψ hp
  have hH : 0 ≤ commonHb Z m t := by unfold commonHb Hb H0; positivity
  have hw : 0 ≤ outer Z m t := by unfold outer H0; positivity
  have hi := Tsum_sq F a I α β ψ (mul_nonneg hc.le hH) (hv rfl F hZ hm) hs hp hψ
  have ht := (Real.le_sqrt (by unfold Tsum tauThree tau; positivity) (by positivity)).mpr hi
  rw [show 4 * (C*commonHb Z m t) * ((Z.x:ℝ)^(eps/16))^4 *
      T2 t a S R I α β ψ =
      (2*Real.sqrt C*((Z.x:ℝ)^(eps/16))^2 * Real.sqrt (commonHb Z m t) *
        Real.sqrt (T2 t a S R I α β ψ))^2 by
        simp only [mul_pow,Real.sq_sqrt hc.le,Real.sq_sqrt hH,Real.sq_sqrt hnon];ring,
    Real.sqrt_sq (by positivity)] at ht
  rw [pow_zero,mul_one,Real.rpow_add hx,Real.rpow_mul_natCast hx.le] at hlog
  rw [mul_right_comm _ _ (physicalPrice _ _ _ _),← outer_identity,Complex.norm_real,
    Real.norm_of_nonneg hnon]
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans
    (le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right hlog
      (show 0 ≤ outer Z m t * Real.sqrt (commonHb Z m t) * Real.sqrt (T2 t a S R I α β ψ)
        by positivity)).trans_eq (by ring)))

#print axioms outer_identity
#print axioms first_cost

end PrimeGap37.PreDiv
end


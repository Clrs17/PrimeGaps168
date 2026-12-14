import Target168PreInteger
/-! rough_initial §2. Uniform trilinear truncation estimate at the two
original centres. The multiplier 2 comes from the unit average. -/
open Finset
open scoped Classical FourierTransform
noncomputable section
namespace PrimeGap37.PrePoisson
open RoughInitial
variable {q : ℕ} [NeZero q]

theorem prod_error (a b c d e f : ℂ) {L E : ℝ}
    (ha : ‖a‖ ≤ L) (hb : ‖b‖ ≤ L) (he : ‖e‖ ≤ L) (hf : ‖f‖ ≤ L)
    (h1 : ‖a-d‖ ≤ E) (h2 : ‖b-e‖ ≤ E) (h3 : ‖c-f‖ ≤ E) :
    ‖a*b*c-d*e*f‖ ≤ 3*L^2*E := by
  have hL := (norm_nonneg _).trans ha
  have hE := (norm_nonneg _).trans h1
  rw [show a*b*c-d*e*f = a*b*(c-f) + a*(b-e)*f + (a-d)*e*f by ring]
  apply (norm_add_le _ _).trans
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  simp only [norm_mul]
  rw [show 3*L^2*E = L*L*E + L*E*L + E*L*L by ring]
  gcongr

theorem dev_error (A : Root q) (X Y Z F G H : Root q → ℂ) {L E : ℝ}
    (hX : ∀ u, ‖X u‖ ≤ L) (hY : ∀ u, ‖Y u‖ ≤ L)
    (hG : ∀ u, ‖G u‖ ≤ L) (hH : ∀ u, ‖H u‖ ≤ L)
    (h1 : ∀ u, ‖X u-F u‖ ≤ E) (h2 : ∀ u, ‖Y u-G u‖ ≤ E) (h3 : ∀ u, ‖Z u-H u‖ ≤ E) :
    ‖dev A X Y Z - dev A F G H‖ ≤ 6 * (q.totient:ℝ)^2 * L^2 * E := by
  have hr (B : Root q) :
      ‖raw B X Y Z - raw B F G H‖ ≤ (q.totient:ℝ)^2 * (3*L^2*E) := by
    rw [raw,raw,← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    refine le_trans (b := ∑ _u : Root q, ∑ _v : Root q, 3*L^2*E) ?_ ?_
    · refine sum_le_sum fun u _ => ?_
      rw [← sum_sub_distrib]
      exact (norm_sum_le _ _).trans (sum_le_sum fun v _ =>
        prod_error _ _ _ _ _ _ (hX _) (hY _) (hG _) (hH _) (h1 _) (h2 _) (h3 _))
    · simp only [sum_const,card_univ,Root,ZMod.card_units_eq_totient,nsmul_eq_mul]
      exact le_of_eq (by ring)
  rw [dev,dev,sub_sub_sub_comm, ← sub_div,← sum_sub_distrib]
  refine (norm_sub_le _ _).trans ((add_le_add (hr A)
    (show _ ≤ (∑ _b : Root q, (q.totient:ℝ)^2 * (3*L^2*E))/(q.totient:ℝ) from ?_)).trans_eq ?_)
  · rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum fun b _ =>
      hr b)) (Nat.cast_nonneg _)
  · simp only [sum_const,card_univ,Root,ZMod.card_units_eq_totient,nsmul_eq_mul]
    have hp : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
    field_simp
    ring

#print axioms prod_error
#print axioms dev_error
end PrimeGap37.PrePoisson
end

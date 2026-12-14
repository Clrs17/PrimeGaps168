import Target168PreRowsReference
/-! Exact relation between K' of the selected reference pair and
the actual second Poisson kernel on the whole original Q band. -/
noncomputable section
namespace PrimeGap37.PreMoving
open PreRows PreTV ExtT ExtV ExtVRows
variable {Y : Physical} {H u s l m : ℝ}
  (S : SixthSelection Y H u s l m (lossD H l)) (a : Packet)
set_option maxHeartbeats 3000000

theorem hp_pos {x : ℝ} (hx : 0 < x) (q m P : ℝ) : 0 < Hb x q m P truncEps := by
  unfold Hb H0
  positivity

theorem Kref (q : ℝ) :
    Kprime S a * (Leg.w S a.h a.partner:ℝ) * (a.h.b Y:ℝ)^2 * Y.Q *
      Hb Y.x q m (datum S a).P truncEps = ((Y.x:ℝ)^q)^3 := by
  have hx := base_pos Y
  have hq : Y.q = Y.index (a.h.b Y) + Y.index (Leg.w S a.h a.partner) +
      Y.index (Leg.U S a.h a.partner) := by
    change Y.index Y.Q = _
    conv_lhs => rw [← Leg.product S a.h a.partner]
    rw [index_mul Y (Nat.mul_pos (a.h.b_pos Y) (Leg.w_pos S a.h a.partner))
      (Leg.U_pos S a.h a.partner),index_mul Y (a.h.b_pos Y) (Leg.w_pos S a.h a.partner)]
  have hQ : (Y.x:ℝ)^Y.q = Y.Q := index_rpow Y (Nat.pos_of_ne_zero Y.squarefree.ne_zero)
  rw [← index_rpow Y (Leg.w_pos S a.h a.partner),← index_rpow Y (a.h.b_pos Y),← hQ]
  simp only [Kprime,Leg.logK,Hb,H0,datum,Leg.peeled,← Real.rpow_mul_natCast hx.le,
    ← Real.rpow_add hx,← Real.rpow_sub hx]
  congr 1
  push_cast
  linarith only [hq]

theorem aligned {q : ℝ} {U V w C : ℝ} (hu : 0 < U) (hv : 0 < V) (hw : 0 < w)
    (h₁ : (Y.x:ℝ)^q ≤ (a.h.b Y:ℝ)*w*U ∧ (a.h.b Y:ℝ)*w*U ≤ 2*(Y.x:ℝ)^q)
    (h₂ : (Y.x:ℝ)^q ≤ (a.h.b Y:ℝ)*w*V ∧ (a.h.b Y:ℝ)*w*V ≤ 2*(Y.x:ℝ)^q)
    (h₃ : (Y.x:ℝ)^q ≤ Y.Q ∧ (Y.Q:ℝ) ≤ 2*(Y.x:ℝ)^q)
    (h₄ : (Leg.w S a.h a.partner:ℝ) ≤ w ∧ w ≤ 2*(Leg.w S a.h a.partner:ℝ))
    (hc : a.C ≤ C) :
    prefactor Y.x q m (datum S a).A (datum S a).B (datum S a).P truncEps ^ 2 *
      poissonWeight C (U*V*w / Hb Y.x q m (datum S a).P truncEps) ≤
    1024 * (prefactor Y.x Y.q m (datum S a).A (datum S a).B (datum S a).P truncEps ^ 2 *
      poissonWeight a.C (Kprime S a)) := by
  have hx := base_pos Y
  have hp := hp_pos hx q m (datum S a).P
  have hr : 0 < Kprime S a := by unfold Kprime; positivity
  have hw' := Nat.cast_pos (α:=ℝ) |>.mpr (Leg.w_pos S a.h a.partner)
  have hk : 0 < U*V*w / Hb Y.x q m (datum S a).P truncEps := by positivity
  have he := ratio_scale (Real.rpow_pos_of_pos hx q) hr hk hw' h₁ h₂ h₃ h₄ (by
    rw [div_mul_eq_mul_div,div_eq_iff hp.ne',Kref S a q |>.symm];ring)
  have h := poisson_shift a.Cpos hr hk hc he.1 he.2
  have h' := prefactor_shift m (datum S a).A (datum S a).B (datum S a).P hx
    (q':=Y.q) (q:=q) (by
      rw [show (Y.x:ℝ)^Y.q = Y.Q from index_rpow Y (Nat.pos_of_ne_zero Y.squarefree.ne_zero)]
      exact h₃.2)
  have hpw : 0 ≤ poissonWeight C (U*V*w / Hb Y.x q m (datum S a).P truncEps) := by
    rw [poisson_eq (a.Cpos.le.trans hc) hk]
    exact div_nonneg (sq_nonneg _) (pow_nonneg (add_nonneg hk.le (a.Cpos.le.trans hc)) _)
  exact (mul_le_mul h' h hpw (by positivity)).trans_eq (by ring)

end PrimeGap37.PreMoving
end

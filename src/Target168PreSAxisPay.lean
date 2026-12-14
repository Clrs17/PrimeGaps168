import Target168PreSAxisRate

/-! Bilinear §5. Both per-row axis charges at the original scale,
prior to the divisor, position and gcd averages. -/
open Finset
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open ExtG PeriodFront PeriodFront.Outer PeriodFront.Window PeriodFront.Opening PeriodFront.Bilinear

theorem k_compress {X H L V c E n : ℝ} (hx : 0 ≤ X) (hh : 0 ≤ H) (_hc : 0 ≤ c)
    (hn : 0 ≤ n) (hv : 0 < V)
    (hL : L*V ≤ 32*n*c^2*E) (he : E ≤ 8*V*H) (hu : H^3 ≤ X*L) :
    (2*H)^2 ≤ 1024*X*c^2*n := by
  have h : L ≤ 256*n*c^2*H := by
    apply (mul_le_mul_iff_left₀ hv).mp
    exact hL.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring))
  rcases hh.eq_or_lt with h0|h0
  · rw [←h0]
    norm_num
    positivity
  · apply (mul_le_mul_iff_left₀ h0).mp
    refine le_trans (le_of_eq (show (2*H)^2*H = 4*H^3 by ring)) ?_
    exact (mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left h hx))
      (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

namespace Grid
variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ}
    {G i j : ℕ} {ℓ : ℤ} {o : Outer.Label} [NeZero o.1] {χ : Palette G} {dual : Bool}
    {a : Assigned p S V G dual o}
    (g : Grid a χ i j ℓ) (z : Member → ℂ) (α : ℕ) (q : Code) (hq : q ∈ g.points)

theorem det_rate (hφ : ∀ t, |g.φ t| ≤ 1) (hC : 0 ≤ g.C) (ho : o ∈ panels S dual V)
    {J : ℝ} (hpair : ∀ h h' : ℤ,
      ‖pairCoef χ z (g.data q hq).row.t (g.data q hq).row.t' p.Mlong p.ψ h h'‖ ≤ p.coefCap J) :
    ‖g.detAxis z α q hq‖ ≤
      (2*p.x^(-0.000002+11*drift)*Nat.gcd q.w.1 q.w.2) *
        (p.coefCap J*(g.C+3)*(p.c:ℝ)*p.N) := by
  have hx := p.xone
  have hn := p.hn
  have hc := p.hc
  have hcap := p.coefCap_nn J
  have hh := (g.data q hq).row.pair.diag_size g.dy
  refine (g.det_bound z α q hq hφ hC ho hpair).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
    (by norm_num : (0:ℝ)≤2)) (by positivity)).trans ?_
  field_simp
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _) p.cone) hcap

omit [NeZero o.1] in
theorem det_scale_at (h : ℤ × ℤ) (hh : h ∈ frequencies p.A o ×ˢ frequencies p.A o)
    (hn : nonzeroB q h)
    (hB : let u := (g.data q hq).row
      (detPair dual V u.t u.t' h.1 h.2).natAbs.gcd (joined dual V q.y u.t u.t') = q.E₁*q.E₂) :
    p.a*Nat.gcd q.w.1 q.w.2*((q.E₁*q.E₂:ℕ):ℝ) ≤ 8*p.V*p.H₀ := by
  let u := (g.data q hq).row
  let B := det (detB q.w.1 q.w.2) (detA q.w.1 q.w.2) (h,0)
  have hb : B.natAbs.gcd (joined dual V q.y u.t u.t') = q.E₁*q.E₂ := by
    rw [show B = detPair dual V u.t u.t' h.1 h.2 from (u.det_eq (h,0)).symm]
    exact hB
  have hd : ((q.E₁*q.E₂:ℕ):ℤ) ∣ B := Int.natCast_dvd.mpr
    (hb ▸ Nat.gcd_dvd_left B.natAbs (joined dual V q.y u.t u.t'))
  have h₁ : |(h.1:ℝ)| ≤ p.H₀ := by
    exact_mod_cast (g.h.bound g.dy a (mem_product.mp hh).1).2
  have h₂ : |(h.2:ℝ)| ≤ p.H₀ := by
    exact_mod_cast (g.h.bound g.dy a (mem_product.mp hh).2).2
  refine u.pair.det_scale hd hn ?_
  unfold B det
  dsimp only
  push_cast
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul, Nat.abs_cast]
  rw [add_mul,mul_comm _ (p.H₀:ℝ),mul_comm (detB _ _:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _))

set_option maxHeartbeats 1600000 in
theorem k_rate (hα : α.Coprime G) (hj : j.Coprime G) {J : ℝ}
    (hpair : ∀ h h' : ℤ,
      ‖pairCoef χ z (g.data q hq).row.t (g.data q hq).row.t' p.Mlong p.ψ h h'‖ ≤ p.coefCap J) :
    ‖g.kAxis z α q hq‖ ≤ 1024*p.x^(-0.20+3*drift) *
      (p.coefCap J*Window.cap p.ψ p.χ*(p.c:ℝ)*p.N) := by
  have hcap := p.coefCap_nn J
  have hC := (cap_bounds p.ψ p.χ).1
  have hn := p.hn
  have hc := p.hc
  have hx := p.xone
  by_cases he : p.a*Nat.gcd q.w.1 q.w.2*((q.E₁*q.E₂:ℕ):ℝ) ≤ 8*p.V*p.H₀
  · let u := g.data q hq
    have hh := k_compress (by positivity : 0 ≤ p.x^(-0.20+3*drift))
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) p.hv
      (u.row.lower_period u.hdiv) he g.dy.k_power
    have he' : 1 ≤ (q.e:ℝ) := by
      exact_mod_cast (show 1 ≤ q.e from Nat.pos_of_dvd_of_pos u.he (Nat.mul_pos u.h₁ u.h₂))
    have hm : 0 < (q.mod*q.d:ℕ) := Nat.pos_of_ne_zero (u.row.valid u.hdiv).1.of_mul_right.ne_zero
    refine (g.k_bound z α q hq hα hj hpair).trans ?_
    refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
    rw [Nat.cast_mul p.c q.e]
    field_simp
    exact le_mul_of_one_le_right hcap he'
  · have hz : g.kAxis z α q hq = 0 := by
      rw [kAxis]
      refine mul_eq_zero_of_right _ (sum_eq_zero fun h hh => ?_)
      split
      next hb =>
        unfold sample
        dsimp only
        exact ite_eq_right (fun hm => he (g.det_scale_at q hq h hh hb hm))
      · rfl
    rw [hz,norm_zero]
    positivity

end Grid
#print axioms k_compress
#print axioms Grid.det_rate
#print axioms Grid.det_scale_at
#print axioms Grid.k_rate
end PrimeGap37.PreS
end

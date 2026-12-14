import Target168PreSKZero

/-! Bilinear §§2,5. Retain the quantitative margins on both axes
using the corrected full period and the actual E₁ d and E₂ factors. -/
open Finset
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open ExtG PeriodFront PeriodFront.Outer PeriodFront.Window PeriodFront.Opening PeriodFront.Bilinear

variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ}
    {G : ℕ} {o : Outer.Label} {χ : Palette G} {dual : Bool}
    {a : Assigned p S V G dual o} {r s₁ s₂ w w' E₁ E₂ d : ℕ}

theorem Dyadic.q_lower (dy : Dyadic p) : 1 ≤ p.Q := by
  have hs := (shifted dy.hinput dy.hbox).2.2.1
  have ht := (abs_le.mp dy.hbox.dt).1
  rw [dy.hQ]
  apply Real.one_le_rpow p.xone
  unfold drift at hs ht
  linarith only [hs,ht,dy.hinput.tl,dy.hinput.gu]

theorem Dyadic.diag_power (dy : Dyadic p) :
    p.x^drift*p.H ≤ p.x^(-0.000002+11*drift)*p.V := by
  have hx := zero_lt_one.trans_le p.xone
  have hh := (shifted dy.hinput dy.hbox).1
  rw [dy.hH,dy.hV,← Real.rpow_add hx,← Real.rpow_add hx]
  exact Real.rpow_le_rpow_of_exponent_le p.xone (by linarith)

theorem Dyadic.k_power (dy : Dyadic p) :
    (p.H₀:ℝ)^3 ≤ p.x^(-0.20+3*drift)*(p.R*p.Q^2) := by
  have hx := zero_lt_one.trans_le p.xone
  have hr := p.hr
  have hq := p.hq
  have hh := p.hh
  have hm := (shifted dy.hinput dy.hbox).2.2.2.2.2.2.1
  have hu := p.hH₀.trans (div_le_self (by positivity) p.cone)
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 3).trans ?_
  refine le_trans (b:=p.x^(-0.20+3*drift)*(p.R*p.Q)) ?_
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by simpa using pow_le_pow_right₀ dy.q_lower (by decide : 1 ≤ 2)) hr.le) (by positivity))
  rw [dy.hH,dy.hR,dy.hQ,←Real.rpow_add hx,←Real.rpow_mul_natCast hx.le,
    ←Real.rpow_add hx,←Real.rpow_add hx]
  apply Real.rpow_le_rpow_of_exponent_le p.xone
  push_cast
  linarith

theorem Pair.diag_size (h : Pair p s₁ s₂ w w') (dy : Dyadic p) :
    (p.H₀:ℝ)/detB w w' ≤ p.x^(-0.000002+11*drift)*Nat.gcd w w'*p.c := by
  have hb := detB_pos (w':=w') h.wpos
  have hc := p.hc
  have hx := zero_lt_one.trans_le p.xone
  have hbg : (Nat.gcd w w':ℝ)*detB w w' = w := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left w w')
  have hl : p.V ≤ (p.c:ℝ)^2*w := h.wlo.trans (mul_le_mul_of_nonneg_right p.hac (Nat.cast_nonneg _))
  rw [div_le_iff₀ (by positivity)]
  refine p.hH₀.trans ((div_le_iff₀ (by positivity : 0 < (p.c:ℝ))).mpr ?_)
  refine dy.diag_power.trans ((mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq ?_)
  rw [←hbg]
  ring

theorem AtRow.lower_period (u : AtRow a χ r s₁ s₂ w w' E₁ d)
    (hdiv : E₂ ∣ lzero r s₁ s₂ w w') :
    p.L ≤ 32 * ((groupM r s₁ s₂ w w' E₂ * d:ℕ):ℝ) * p.c^2 *
      (p.a * Nat.gcd w w' * ((E₁*E₂:ℕ):ℝ)) := by
  have hu := (u.pair.period_bounds u.sizes hdiv).1
  have hp := p.ha
  have hd := u.lower
  push_cast at hd ⊢
  have h1 := (div_le_iff₀ (by norm_num : (0:ℝ)<32)).mp hu
  refine h1.trans (le_trans (b:=(groupM r s₁ s₂ w w' E₂:ℝ) *
    (((E₁:ℝ)*d)*(p.c:ℝ)^2*p.a*Nat.gcd w w'*E₂)*32) ?_ (le_of_eq (by ring)))
  gcongr

theorem Pair.det_scale (h : Pair p s₁ s₂ w w') {B : ℤ} {E : ℕ}
    (hE : (E:ℤ) ∣ B) (hne : B ≠ 0)
    (hb : |(B:ℝ)| ≤ ((detA w w':ℝ)+detB w w')*p.H₀) :
    p.a*Nat.gcd w w'*E ≤ 8*p.V*p.H₀ := by
  have ha := p.ha
  have hg := h.gone
  have he : (E:ℝ) ≤ |(B:ℝ)| := by
    have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp hE)
    exact_mod_cast (by rw [← Int.natCast_natAbs]; exact_mod_cast hh : (E:ℤ) ≤ |B|)
  have hv := (he.trans hb).trans (mul_le_mul_of_nonneg_right h.det_bound (Nat.cast_nonneg _))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hv
  exact (mul_comm _ _).le.trans hv

#print axioms Dyadic.q_lower
#print axioms Dyadic.diag_power
#print axioms Dyadic.k_power
#print axioms Pair.diag_size
#print axioms AtRow.lower_period
#print axioms Pair.det_scale
end PrimeGap37.PreS
end

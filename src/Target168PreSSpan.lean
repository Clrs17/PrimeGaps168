import Target168PreSBand

/-! Bilinear §6, lines 196–216. Verify Label.freq and Label.box on
the actual E₁,E₂ split. No D'≤Xc or coprimality of k is used. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreS
open ExtG PeriodFront.Bilinear

variable (p : Scales drift)
def Scales.cutK (w w' E₁ E₂ e : ℕ) :=
  ⌊p.x^drift*(p.L/p.N)*e / ((p.c:ℝ)*p.a*Nat.gcd w w'*((E₁:ℝ)*E₂))⌋₊

theorem separation_eventual (C₁ : ℝ) :
    ∀ᶠ x : ℝ in atTop, 64*C₁ < x^(0.000002 - 13*drift) :=
  (tendsto_rpow_atTop (by unfold drift; norm_num : 0 < 0.000002-13*drift)).eventually
    (eventually_gt_atTop _)

variable {p} {w w' E₁ E₂ e r₀ s₁ s₂ : ℕ}

theorem Dyadic.sep (d : Dyadic p) (h : 64*p.C₁ < p.x^(0.000002-13*drift)) :
    64*p.J * p.W * p.D < p.N := by
  have hx := zero_lt_one.trans_le p.xone
  have hs := (shifted d.hinput d.hbox).2.1
  have hd := p.hd
  have hw := p.Wpos
  unfold Scales.J
  rw [← mul_assoc 64]
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h (by positivity)) hw) (by positivity)) ?_
  rw [Scales.W,d.hN,d.hD,d.hH,d.hV,← Real.rpow_add hx,← Real.rpow_add hx,
    ← Real.rpow_add hx,← Real.rpow_add hx]
  exact Real.rpow_le_rpow_of_exponent_le p.xone (by linarith)

theorem Pair.det_bound (h : Pair p s₁ s₂ w w') :
    (detA w w':ℝ)+detB w w' ≤ 8*p.V/(p.a*Nat.gcd w w') := by
  have ha := p.ha
  have hg := h.gone
  have h₁ : (detA w w':ℝ)*Nat.gcd w w' = w' := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right w w')
  have h₂ : (detB w w':ℝ)*Nat.gcd w w' = w := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left w w')
  rw [le_div_iff₀ (by positivity),mul_comm p.a,← mul_assoc,add_mul,h₁,h₂]
  linarith [h.whi,h.w'hi]

theorem Pair.freq (h : Pair p s₁ s₂ w w') (hC : 8 ≤ p.C₁)
    (h₁ : 0 < E₁) (h₂ : 0 < E₂) (e : ℕ) :
    ((detA w w':ℝ)+detB w w')*p.H₀*p.cutK w w' E₁ E₂ e ≤
      ((E₁*E₂:ℕ):ℝ)*p.Xc w w' E₁ E₂ e := by
  have hx := zero_lt_one.trans_le p.xone
  have ha := p.ha
  have hg := h.gone
  have hc := p.hc
  have hL := p.Lpos
  have hN := p.hn
  have hV := p.hv
  have hW := p.Wpos
  have hH := p.hh
  have hK : (p.cutK w w' E₁ E₂ e:ℝ) ≤
      p.x^drift*(p.L/p.N)*e / ((p.c:ℝ)*p.a*Nat.gcd w w'*((E₁:ℝ)*E₂)) :=
    Nat.floor_le (by positivity)
  have hp : p.x^(2*drift) = p.x^drift*p.x^drift := by
    rw [two_mul, Real.rpow_add hx]
  have hxp : 0 ≤ p.Xp w w' E₁ E₂ e := by
    have := p.Xpos
    unfold Scales.Xp
    positivity
  rw [Scales.Xc,Scales.J,hp,Nat.cast_mul]
  refine (mul_le_mul (mul_le_mul h.det_bound p.hH₀ (by positivity) (by positivity))
    hK (by positivity) (by positivity)).trans ?_
  refine le_trans (b:=(E₁:ℝ)*E₂*(8*(p.x^drift*p.x^drift)*p.Xp w w' E₁ E₂ e)) ?_
    (by gcongr)
  unfold Scales.Xp Scales.X Scales.W
  apply le_of_eq
  field_simp

theorem Pair.box (h : Pair p s₁ s₂ w w') (d : Dyadic p)
    (hC : 64*p.C₁ < p.x^(0.000002-13*drift))
    (hr : p.R/2 ≤ (r₀:ℝ)*p.D ∧ (r₀:ℝ)*p.D ≤ 2*p.R)
    (h₁ : 0 < E₁) (h₂ : 0 < E₂) (hdiv : E₂ ∣ lzero r₀ s₁ s₂ w w')
    (he : e ∣ E₁*E₂) :
    2*p.Xc w w' E₁ E₂ e < (groupM r₀ s₁ s₂ w w' E₂:ℝ) := by
  have hm := (h.period_bounds hr hdiv).1
  have hs := d.sep hC
  have ha := p.ha
  have hg := h.gone
  have hc := p.hc
  have hl := p.Lpos
  have hw := p.Wpos
  have hn := p.hn
  have hd := p.hd
  have hj : 0 < p.J := by
    have hJ := p.hC
    have hx := p.xone
    unfold Scales.J
    positivity
  have hE : (e:ℝ)*E₂ ≤ p.a*Nat.gcd w w'*((E₁:ℝ)*E₂)^2 := by
    have hu : (e:ℝ) ≤ (E₁:ℝ)*E₂ := by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos h₁ h₂) he
    have hu' : (E₂:ℝ) ≤ (E₁:ℝ)*E₂ :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast h₁)
    exact (mul_le_mul hu hu' (by positivity) (by positivity)).trans
      (by
        rw [← sq]
        exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le ha hg))
  let g := (Nat.gcd w w':ℝ)
  have hgp : 0 < g := zero_lt_one.trans_le hg
  have hsmall : (64*p.J*p.W*p.D)*((e:ℝ)*E₂) < p.N*(p.a*g*((E₁:ℝ)*E₂)^2) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hE (by positivity))
      (mul_lt_mul_of_pos_right hs (by positivity))
  apply (mul_lt_mul_iff_left₀ (by positivity : 0 < p.D*(p.c:ℝ)^2*p.a*g*E₂)).mp
  refine lt_of_lt_of_le ?_ hm
  unfold Scales.Xc Scales.Xp Scales.X
  unfold g at *
  field_simp
  apply (mul_lt_mul_iff_left₀ (by positivity : 0 < (E₂:ℝ))).mp
  linarith only [hsmall]

#print axioms separation_eventual
#print axioms Dyadic.sep
#print axioms Pair.det_bound
#print axioms Pair.freq
#print axioms Pair.box
end PrimeGap37.PreS
end

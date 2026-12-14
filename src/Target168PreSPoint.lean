import Target168PreSWeight

/-! Bilinear §6. Factor the actual long samples and both coefficients
against the scalar M_* c/(R Q²), then identify the summand in ExtG.groupBand. -/
open Finset
open scoped Classical ComplexConjugate FourierTransform SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open ExtG PeriodFront PeriodFront.Outer PeriodFront.Bilinear PeriodFront.Window
open PeriodFront.Opening

variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ} {G : ℕ}
    {dual : Bool} {o : Outer.Label} {a : Assigned p S V G dual o} {χ : Palette G}
    {r₀ s₁ s₂ w w' E₁ E₂ d d₀ : ℕ}

def sampleLong (p : Scales drift) (r₀ s₁ s₂ w E₁ d : ℕ) (h : ℤ) :=
  (𝓕 p.ψ) (longScale p.Mlong r₀ E₁ p.c s₁ s₂ w (groupD' p.D E₁) *
    h * (groupD' p.D E₁/d))

theorem Assigned.long (a : Assigned p S V G dual o) {t : Entry} (h₁ : 0 < E₁)
    (ht : t ∈ cells S χ dual V o (r₀*(E₁*d),s₁,s₂)) (hw : column dual V t = w) (h : ℤ) :
    sample (Outer.period t) p.Mlong p.ψ h =
      (p.restore:ℂ)*(p.relative t:ℂ)*sampleLong p r₀ s₁ s₂ w E₁ d h := by
  have hr := p.hr
  have hq := p.hq
  have hc := p.hc
  have hd := p.hd
  have hD : 0 < groupD' p.D E₁ := by unfold groupD'; positivity
  have hperiod : 0 < (Outer.period t:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (period_valid a.held (row_facts ht).1).1.ne_zero
  have hrestore : p.Mlong/(Outer.period t:ℝ) = p.restore*p.relative t := by
    unfold Scales.restore Scales.relative
    field_simp
  have harg : (h:ℝ)*p.Mlong/(Outer.period t:ℝ) =
      longScale p.Mlong r₀ E₁ p.c s₁ s₂ w (groupD' p.D E₁) *
      h * (groupD' p.D E₁/d) := by
    rw [row_period a.held ht,hw,← a.c]
    dsimp only
    push_cast
    unfold longScale
    simp only [div_eq_mul_inv,mul_inv_rev]
    have hx := inv_mul_cancel₀ hD.ne'
    linear_combination -((h:ℝ)*p.Mlong*(p.c:ℝ)⁻¹*(r₀:ℝ)⁻¹*(E₁:ℝ)⁻¹*
      (d:ℝ)⁻¹*(s₁:ℝ)⁻¹*(s₂:ℝ)⁻¹*(w:ℝ)⁻¹) * hx
  rw [sample,hrestore,Complex.ofReal_mul,harg,sampleLong]

variable (u : AtRow a χ r₀ s₁ s₂ w w' E₁ d)

theorem AtRow.long (h₁ : 0 < E₁) (z : Member → ℂ) (k : Triple) :
    pairCoef χ z u.t u.t' p.Mlong p.ψ k.1.1 k.1.2 =
      (p.restore:ℂ)^2 * u.modulus z *
        (sampleLong p r₀ s₁ s₂ w E₁ d k.1.1 * conj (sampleLong p r₀ s₁ s₂ w' E₁ d k.1.2)) := by
  rw [pairCoef, a.long h₁ u.left u.first,a.long h₁ u.right u.second,AtRow.modulus]
  simp only [map_mul,Complex.conj_ofReal]
  ring

theorem AtRow.det_eq (k : Triple) :
    detPair dual V u.t u.t' k.1.1 k.1.2 = det (detB w w') (detA w w') k := by
  unfold detPair raiseBy det detB detA
  rw [u.first,u.second]
  dsimp only
  rw [Nat.gcd_comm w' w]

theorem AtRow.edge [NeZero o.1] {e : ℕ}
    (hd : Nat.ModEq (p.c*e) d d₀) (b i j : ℕ) (ℓ : ℤ) (k : Triple) :
    face o.1 ((E₁*E₂)*(groupM r₀ s₁ s₂ w w' E₂*d):ℕ) (r₀*(E₁*d):ℕ) b i j ℓ
      (detPair dual V u.t u.t' k.1.1 k.1.2) =
      faceWeight o.1 (E₁*E₂) (groupM r₀ s₁ s₂ w w' E₂) d₀ r₀ E₁ b i j w w' ℓ k := by
  rw [a.c] at hd
  rw [u.det_eq]
  exact (fixed_face (M:=groupM r₀ s₁ s₂ w w' E₂) (E:=E₁*E₂) hd
    (by ring : d*(r₀*E₁) = r₀*(E₁*d)) rfl b i j ℓ _).1

#print axioms Assigned.long
#print axioms AtRow.long
#print axioms AtRow.det_eq
#print axioms AtRow.edge
end PrimeGap37.PreS
end

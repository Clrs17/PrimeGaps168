import Target168PreSTotal

/-! Bilinear §§6–7. Put the proved modulus and frequency caps into
the real nonzero band. B_short=x^ξ from Outer.short_subpower,
B=(J x^ξ)² from modulus_bound, Vweight=1 from face_norm. -/
open Finset
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront.Outer PeriodFront.Bilinear

def Scales.pref (p : Scales drift) (K C₀ J C : ℝ) :=
  8 * Real.sqrt ((8*(C+3)) *
    (4*(576*(p.capC C₀*J^2*Real.sqrt 32*p.C₁*2)*K^2*(1+2/drift)^2)))

theorem Scales.power_split (p : Scales drift) (K C₀ J C : ℝ)
    (hC : 0 ≤ C) (hb : p.B = (J*p.x^drift)^2) (hv : p.Vweight = 1) :
    8*p.scaleCap K C₀ (p.x^drift) C =
      p.pref K C₀ J C * p.x^(-0.0000005+21*drift) * p.Mlong * p.N := by
  have hx := zero_lt_one.trans_le p.xone
  have hcap := p.capC_nn C₀
  have hC₁ := p.hC
  let A := (8*(C+3)) * (4*(576*(p.capC C₀*J^2*Real.sqrt 32*p.C₁*2)*K^2*(1+2/drift)^2))
  have ha : 0 ≤ A := by unfold A; positivity
  have hxpow : (p.x^(-0.0000005+21*drift))^2 =
      (p.x^drift)^6 * p.x^(-0.000001 + 36*drift) := by
    rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_mul_natCast hx.le,← Real.rpow_add hx]
    congr 1
    push_cast
    ring
  have hrad : (8*(C+3)*(p.x^drift)^4)*(4*p.ratio K C₀) =
      A * (p.x^(-0.0000005+21*drift))^2 := by
    rw [Scales.ratio,Scales.constant,hb,hv,hxpow]
    unfold A
    ring
  rw [Scales.scaleCap,hrad,Real.sqrt_mul ha,Real.sqrt_sq (by positivity)]
  change _ = 8*Real.sqrt A * p.x^(-0.0000005+21*drift) * p.Mlong * p.N
  ring

theorem real_band_power (hDK : ExtR5.DeligneKatzRankFour 19) :
    ∃ C₀ K J : ℝ, 0 < C₀ ∧ 0 < K ∧ 0 < J ∧ ∀ (p : Scales drift)
      {S : Finset Member} {V : Member → ℕ} {G : ℕ} {dual : Bool} {C : ℝ},
      0 ≤ C → 8 ≤ p.C₁ → 64*p.C₁ < p.x^(0.000002-13*drift) →
      p.B = (J*p.x^drift)^2 → p.Vweight = 1 →
      ∀ (b : RealBand p S V G dual C) (z : Member → ℂ) (α β : ℕ),
      (∀ t ∈ S, ‖z t‖ = 1) → α.Coprime G → β.Coprime G →
      b.cost z α β (p.x^drift) ≤
        p.pref K C₀ J C * p.x^(-0.0000005+21*drift) * p.Mlong * p.N *
        (C*p.N/p.R) * (1+Real.log ((2*⌈p.Q⌉₊:ℕ):ℝ))^(2^3) := by
  obtain ⟨C₀,K,J,hc,hK,hJ,h⟩ := real_band hDK
  refine ⟨C₀,K,J,hc,hK,hJ,?_⟩
  intro p S V G dual C hC hsize hsep hb hv b z α β hz hα hβ
  rw [← p.power_split K C₀ J C hC hb hv]
  exact h p hC hsize hsep hb.ge hv.ge b z α β _ hz hα hβ

theorem power_margin : -0.0000005+21*drift < -0.00000045 := by
  unfold drift
  norm_num

#print axioms Scales.power_split
#print axioms real_band_power
#print axioms power_margin
end PrimeGap37.PreS
end

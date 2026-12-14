import Target168PreSFit

/-! Bilinear §§2,4,7. Use the actual outer_positive radical. The
retained nonzero contribution has arbitrary logarithmic saving after
the long-side loss and square root. The remaining payment is written
on the exact two axes and the true Poisson tail. -/
open Finset Filter
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront PeriodFront.Outer PeriodFront.Bilinear

theorem log_two_small : ∀ᶠ x : ℕ in atTop, logAt x 2 ≤ drift := by
  have hd : 0 < drift := by norm_num [drift]
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop 1,h.eventually (eventually_ge_atTop (Real.log (2:ℕ)/drift))]
    with x hx hs
  change Real.log (2:ℕ)/drift ≤ Real.log (x:ℝ) at hs
  rw [logAt,div_le_iff₀ (Real.log_pos (by exact_mod_cast hx : (1:ℝ)<x)),mul_comm drift]
  exact (div_le_iff₀ hd).mp hs

namespace Layer
variable {p : Scales drift} {S : Finset Member} {V D : Member → ℕ} {G : ℕ}
    {dual : Bool} {C : ℝ} {φ : ℝ → ℝ} {α β : ℕ}
    (a : Layer p S V D G dual C φ) (hα : α.Coprime G) (hβ : β.Coprime G)
    (z : Member → ℂ) (W : ℝ) (k : ℕ)

def payment := Real.sqrt (2*longConstant W C k*p.R*p.Mlong*(Real.log p.x)^(logLoss k)*
    a.remaining hα hβ z (p.x^drift))

theorem remaining_nn : 0 ≤ a.remaining hα hβ z (p.x^drift) := by
  refine div_nonneg ?_ (by positivity)
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem square_charge (A : ℝ) (hC : 0 ≤ C) (hm : p.Mlong*p.N ≤ C*p.x)
    (hband : bandCost S G dual V z p.A p.Mlong p.N C (p.x^drift) p.R p.ψ φ α β ≤
      p.Mlong*p.N*(p.N/p.R) * p.x^(-0.00000045:ℝ) *
        (Real.log p.x)^(-(2*A+(logLoss k:ℝ))) + a.remaining hα hβ z (p.x^drift)) :
    Real.sqrt (2*longConstant W C k*p.R*p.Mlong*(Real.log p.x)^(logLoss k)*
        bandCost S G dual V z p.A p.Mlong p.N C (p.x^drift) p.R p.ψ φ α β) ≤
      C*Real.sqrt (2*longConstant W C k)*p.x/(Real.log p.x)^A + a.payment hα hβ z W k := by
  have hx := p.xone
  have hn := p.hn
  have hr := p.hr
  have hl : 0 < Real.log p.x := Real.log_pos (by linarith [p.hx])
  obtain ⟨M,hM,hraised⟩ := a.raised
  have hm' : 0 < p.Mlong := hM.trans_le ((le_max_left _ _).trans_eq hraised.symm)
  have hh : 0 ≤ longConstant W C k := by unfold longConstant; positivity
  have hpow : p.x^(-0.00000045:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  have hg := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
    (by positivity : 0 ≤ p.Mlong*p.N*(p.N/p.R)))
    (by positivity : 0 ≤ (Real.log p.x)^(-(2*A+(logLoss k:ℝ)))))
  conv_rhs at hg => rw [mul_one,show p.Mlong*p.N*(p.N/p.R) = p.Mlong*p.N^2/p.R by ring]
  have hz := hband.trans (add_le_add hg le_rfl)
  have hu := square_root (Z:=bandCost S G dual V z p.A p.Mlong p.N C (p.x^drift) p.R p.ψ φ α β)
    (x:=p.x) (P:=logLoss k) (Q:=1) (H:=longConstant W C k) (R:=p.R)
    (r:=2*p.R) (J:=longConstant W C k*p.Mlong*(Real.log p.x)^(logLoss k))
    A hm' hn hr hl hh zero_le_one (a.remaining_nn hα hβ z) (by positivity) (by positivity)
    hm le_rfl le_rfl (by rw [one_mul]; exact hz)
  rw [mul_one,show 2*p.R*(longConstant W C k*p.Mlong*(Real.log p.x)^logLoss k) =
    2*longConstant W C k*p.R*p.Mlong*(Real.log p.x)^logLoss k by ring] at hu
  exact hu

end Layer

theorem retained_charge (hDK : ExtR5.DeligneKatzRankFour 19) :
    ∃ J : ℝ, 0 < J ∧ ∀ (ψ : 𝓢(ℝ,ℂ)) (C W A : ℝ) (k : ℕ), 1 ≤ C →
    ∀ᶠ x : ℕ in atTop, ∀ (M γ : ℝ) (R Q Y U wheel : ℕ) (dual : Bool)
      (S : Finset Member) (V D : Member → ℕ) (G : ℕ) (φ : ℝ → ℝ) (l : ℝ),
      S.Nonempty → Held V S G → (∀ m ∈ S, retain x wheel γ dual m (V m) (D m)) →
      DyadicIntegers S V D R Q Y U → 0 < M → M*(x:ℝ)^γ ≤ C*x →
      0 < l → Function.support φ ⊆ Set.Icc l (C+1) →
      (∀ t, ψ t=(φ t:ℂ)) → HasCompactSupport ψ →
      ∃ (f : Fit x R Q Y U γ dual) (a : Layer (f.scales M J ψ ψ) S V D G dual C φ),
      ∀ (z : Member → ℂ) (α β : ℕ), (∀ t ∈ S, ‖z t‖ = 1) →
      ∀ (hα : α.Coprime G) (hβ : β.Coprime G),
      let M' := max M ((x:ℝ)/(x:ℝ)^γ)
      Real.sqrt (2*longConstant W C k*R*M'*(Real.log x)^(logLoss k)*
        bandCost S G dual V z ((x:ℝ)^drift*R*Q^2/M') M' ((x:ℝ)^γ) C
          ((x:ℝ)^drift) R ψ φ α β) ≤
        C*Real.sqrt (2*longConstant W C k)*x/(Real.log x)^A + a.payment hα hβ z W k := by
  obtain ⟨J,hJ,h⟩ := band_debit_log hDK
  refine ⟨J,hJ,?_⟩
  intro ψ C W A k hC
  have hc := zero_le_one.trans hC
  have hh := h ψ ψ 8 C (2*A+(logLoss k:ℝ)) le_rfl hc
  filter_upwards [eventually_ge_atTop 32,log_two_small,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hh] with x hx h₂ hx'
  intro M γ R Q Y U wheel dual S V D G φ l hn held ht b hM hm hl hs he hf
  obtain ⟨f,⟨a⟩⟩ := actual_layer hx h₂ hn held ht b hM hl hs he hf J ψ
  refine ⟨f,a,?_⟩
  intro z α β hz hα hβ
  have hN : 0 < (x:ℝ)^γ := by positivity
  have hmn : max M ((x:ℝ)/(x:ℝ)^γ)*(x:ℝ)^γ ≤ C*x := by
    rw [max_mul_of_nonneg _ _ hN.le,div_mul_cancel₀ _ hN.ne']
    exact max_le hm (le_mul_of_one_le_left (by positivity) hC)
  exact a.square_charge hα hβ z W k A hc hmn
    (hx' (f.scales M J ψ ψ) rfl rfl rfl rfl rfl rfl a z α β hz hα hβ)

#print axioms log_two_small
#print axioms Layer.remaining_nn
#print axioms Layer.square_charge
#print axioms retained_charge
end PrimeGap37.PreS
end

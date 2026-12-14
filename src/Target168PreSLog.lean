import Target168PreSRate

/-! Bilinear §7. A common large-x threshold for arbitrary A, fixed
profiles, and all actual box data, coherent classes and phases.
The extra 8ξ from the c-sum is absorbed before applying log_power. -/
open Finset Filter
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront.Outer PeriodFront.Bilinear

theorem Dyadic.log_q {p : Scales drift} (dy : Dyadic p) :
    (1+Real.log ((2*⌈p.Q⌉₊:ℕ):ℝ))^(2^3) ≤
      (1+2/drift)^8 * p.x^(8*drift) := by
  have hx := p.xone
  have hq : p.Q ≤ p.x := by
    rw [dy.hQ]
    have hs := (shifted dy.hinput dy.hbox).2.2.2.2.1
    exact (Real.rpow_le_rpow_of_exponent_le hx (show dy.t'-dy.γ+dy.σ' ≤ 1 from
      by linarith [dy.hinput.gu])).trans_eq (Real.rpow_one p.x)
  have hn : ((2*⌈p.Q⌉₊:ℕ):ℝ) ≤ 4*p.x := by
    push_cast
    linarith [Nat.ceil_lt_add_one p.hq.le]
  have h : (p.x^drift)^8 = p.x^(8*drift) := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ p.x)]
    congr 1
    push_cast
    ring
  rw [← h,← mul_pow]
  exact pow_le_pow_left₀ (log_one_nn _) (log_cap p.hx hn) 8

def fixedCap (ψ χ : 𝓢(ℝ,ℂ)) (C₁ K C₀ J C : ℝ) :=
  8 * Real.sqrt ((8*(C+3)) *
    (4*(576*((5*(PeriodFront.Window.cap ψ χ)^3/2)*Real.sqrt C₀*J^2*Real.sqrt 32*C₁*2)*
      K^2*(1+2/drift)^2)))

theorem real_band_log (hDK : ExtR5.DeligneKatzRankFour 19) :
    ∃ J : ℝ, 0 < J ∧ ∀ (ψ χ : 𝓢(ℝ,ℂ)) (C₁ C A : ℝ), 8 ≤ C₁ → 0 ≤ C →
    ∀ᶠ x : ℝ in atTop, ∀ (p : Scales drift), p.x = x → p.ψ = ψ → p.χ = χ → p.C₁ = C₁ →
      Dyadic p → p.B = (J*x^drift)^2 → p.Vweight = 1 →
      ∀ {S : Finset Member} {V : Member → ℕ} {G : ℕ} {dual : Bool}
        (b : RealBand p S V G dual C) (z : Member → ℂ) (α β : ℕ),
      (∀ t ∈ S, ‖z t‖ = 1) → α.Coprime G → β.Coprime G →
      b.cost z α β (x^drift) ≤
        p.Mlong*p.N*(p.N/p.R) * x^(-0.00000045:ℝ) * (Real.log x)^(-A) := by
  obtain ⟨C₀,K,J,_,_,hJ,h⟩ := real_band_power hDK
  refine ⟨J,hJ,?_⟩
  intro ψ χ C₁ C A h₁ hC
  let P := fixedCap ψ χ C₁ K C₀ J C
  let D := P * C * (1+2/drift)^8
  have hs := log_power (-0.0000005+29*drift) (-0.00000045) 1 D A 0
    (by unfold drift; norm_num) zero_lt_one
  filter_upwards [hs,separation_eventual C₁,eventually_gt_atTop (0:ℝ)] with x hd hsep hx
  intro p hpx hψ hχ hC₁ dy hb hv S V G dual b z α β hz hα hβ
  subst x ψ χ C₁
  have hn := p.hn
  have hr := p.hr
  have hm := b.ppos
  have hp : 0 ≤ p.pref K C₀ J C := by unfold Scales.pref; positivity
  have hd' : D*p.x^(-0.0000005+29*drift) ≤
      p.x^(-0.00000045:ℝ)*(Real.log p.x)^(-A) := by
    apply (mul_le_mul_iff_right₀ hx).mp
    rw [div_one,pow_zero,mul_one] at hd
    linear_combination hd
  have hpow : p.x^(-0.0000005+29*drift) = p.x^(-0.0000005+21*drift)*p.x^(8*drift) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  rw [hpow] at hd'
  refine (h p hC h₁ hsep hb hv b z α β hz hα hβ).trans ?_
  refine (mul_le_mul_of_nonneg_left dy.log_q (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hd'
    (by positivity : 0 ≤ p.Mlong*p.N*(p.N/p.R))).trans_eq (by ring))
  change (p.pref K C₀ J C) * _ * _ * _ * _ * _ =
    _ * ((p.pref K C₀ J C*C*(1+2/drift)^8)*_)
  ring

#print axioms Dyadic.log_q
#print axioms real_band_log
end PrimeGap37.PreS
end

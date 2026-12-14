import Target168PreSMarks

/-! Bilinear §7. Bound the complete two axes and discarded tails in the
same Layer.payment as in high_assigned. No additional asymptotic input. -/
open Finset Filter PrimeGap186
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront PeriodFront.Outer PeriodFront.Opening PeriodFront.Bilinear PeriodFront.Sieved

def axesConst (ψ χ : 𝓢(ℝ,ℂ)) (K J C : ℝ) (n : ℕ) :=
  8 * Real.sqrt ((8*(C+3)) *
    (128*K^3*(1+2/drift)*rowFactor C ψ χ n*J^2*(Window.cap ψ χ)^2))

set_option maxHeartbeats 1400000 in
theorem Scales.axes_split (p : Scales drift) (K J C : ℝ)
    (hC : 0 ≤ C) (hk : 0 < K) (n : ℕ) :
    8*p.axesCap (p.x^drift) C J (K*p.x^drift) n =
      axesConst p.ψ p.χ K J C n * p.x^(-0.000001+10.5*drift) * p.Mlong * p.N := by
  have hx := zero_lt_one.trans_le p.xone
  have hcap := rowFactor_nn hC p.ψ p.χ n
  have hd := drift_pos
  let A := (8*(C+3)) *
    (128*K^3*(1+2/drift)*rowFactor C p.ψ p.χ n*J^2*(Window.cap p.ψ p.χ)^2)
  have ha : 0 ≤ A := by unfold A; positivity
  have hxpow : (p.x^(-0.000001+10.5*drift))^2 =
      (p.x^drift)^10 * p.x^(-0.000002 + 11*drift) := by
    rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_mul_natCast hx.le,← Real.rpow_add hx]
    congr 1
    push_cast
    ring
  have hrad : 8*(C+3)*(p.x^drift)^4*p.axisLoss C J (K*p.x^drift) n =
      A * (p.x^(-0.000001+10.5*drift))^2 := by
    rw [Scales.axisLoss,hxpow]
    unfold A
    ring
  rw [Scales.axesCap,hrad,Real.sqrt_mul ha,Real.sqrt_sq (by positivity)]
  change _ = 8*Real.sqrt A * p.x^(-0.000001+10.5*drift) * p.Mlong * p.N
  ring

theorem remaining_log (ψ χ : 𝓢(ℝ,ℂ)) (C A : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, ∀ (p : Scales drift), p.x = x → p.ψ = ψ → p.χ = χ →
      ∀ {S : Finset Member} {V D : Member → ℕ} {G : ℕ} {dual : Bool} {φ : ℝ → ℝ}
        (a : Layer p S V D G dual C φ) (z : Member → ℂ) {α β : ℕ},
      (∀ t ∈ S, ‖z t‖ = 1) → (∀ t, |φ t| ≤ 1) → ∀ (hα : α.Coprime G) (hβ : β.Coprime G),
      a.remaining hα hβ z (x^drift) ≤ p.Mlong*p.N^2/p.R * (Real.log x)^(-A) := by
  obtain ⟨J,_,h⟩ := remaining_cap
  obtain ⟨K,hK,hU⟩ := divisor_cap drift_pos
  obtain ⟨n,hn⟩ := tail_order
  let P := axesConst ψ χ K J C n
  let D := P * C * (1+2/drift)^8
  have hs := log_power (-0.000001+18.5*drift) 0 1 D A 0
    (by unfold drift; norm_num) zero_lt_one
  filter_upwards [hs,eventually_gt_atTop (0:ℝ)] with x hd hx
  intro p hpx hψ hχ S V D' G dual φ a z α β hz hφ hα hβ
  subst x ψ χ
  have hN := p.hn
  have hr := p.hr
  have hm := (a.real hα hβ).ppos
  have hp : 0 ≤ axesConst p.ψ p.χ K J C n := by unfold axesConst; positivity
  have hd' : D*p.x^(-0.000001+18.5*drift) ≤ (Real.log p.x)^(-A) := by
    apply (mul_le_mul_iff_right₀ hx).mp
    rw [div_one,pow_zero,mul_one,Real.rpow_zero,mul_one] at hd
    linear_combination hd
  have hpow : p.x^(-0.000001+18.5*drift) =
      p.x^(-0.000001+10.5*drift)*p.x^(8*drift) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  rw [hpow] at hd'
  refine (h p a z _ hα hβ hz hC hφ hn (hU p.x p.xone)).trans ?_
  rw [p.axes_split K J C hC hK n]
  refine (mul_le_mul_of_nonneg_left a.actual.log_q (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hd' (by positivity))
  unfold D P
  ring

theorem payment_log (ψ : 𝓢(ℝ,ℂ)) (C W A : ℝ) (k : ℕ) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, ∀ (p : Scales drift), p.x = x → p.ψ = ψ → p.χ = ψ →
      p.Mlong*p.N ≤ C*x →
      ∀ {S : Finset Member} {V D : Member → ℕ} {G : ℕ} {dual : Bool} {φ : ℝ → ℝ}
        (a : Layer p S V D G dual C φ) (z : Member → ℂ) {α β : ℕ},
      (∀ t ∈ S, ‖z t‖ = 1) → (∀ t, |φ t| ≤ 1) → ∀ (hα : α.Coprime G) (hβ : β.Coprime G),
      a.payment hα hβ z W k ≤
        (1+C*Real.sqrt (2*longConstant W C k))*x/(Real.log x)^A := by
  filter_upwards [remaining_log ψ ψ C (2*A+(logLoss k:ℝ)) hC] with x h
  intro p hx hψ hχ hm S V D G dual φ a z α β hz hφ hα hβ
  have hh := h p hx hψ hχ a z hz hφ hα hβ
  subst x
  have hpx := p.xone
  have hn := p.hn
  have hr := p.hr
  have hl : 0 < Real.log p.x := Real.log_pos (by linarith [p.hx])
  obtain ⟨M,hM,hraised⟩ := a.raised
  have hm' : 0 < p.Mlong := hM.trans_le ((le_max_left _ _).trans_eq hraised.symm)
  have hlong : 0 ≤ longConstant W C k := by unfold longConstant; positivity
  have hu := square_root (Z:=a.remaining hα hβ z (p.x^drift))
    (x:=p.x) (P:=logLoss k) (Q:=1) (H:=longConstant W C k) (R:=p.R)
    (r:=2*p.R) (J:=longConstant W C k*p.Mlong*(Real.log p.x)^(logLoss k))
    A hm' hn hr hl hlong zero_le_one (le_refl (0:ℝ)) (by positivity) (by positivity)
    hm le_rfl le_rfl (by rw [one_mul,add_zero]; exact hh)
  rw [mul_one,show 2*p.R*(longConstant W C k*p.Mlong*(Real.log p.x)^logLoss k) =
    2*longConstant W C k*p.R*p.Mlong*(Real.log p.x)^logLoss k by ring,
    mul_zero,Real.sqrt_zero,add_zero] at hu
  refine hu.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (by positivity)) (by positivity))

#print axioms Scales.axes_split
#print axioms remaining_log
#print axioms payment_log
end PrimeGap37.PreS
end


/-! Full assigned high range of the S estimate. Keep the original
fullDiscrepancy, common squarefree envelope and class fixed over T. -/
open Finset Filter PrimeGap186
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront PeriodFront.Outer PeriodFront.Opening PeriodFront.Bilinear PeriodFront.Sieved

set_option maxHeartbeats 1400000 in
theorem high_range {ι : Type*} {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ}
    {α β : ℕ → ι → ℕ →₀ ℂ} {c C W : ℝ} {k s : ℕ}
    (hDK : ExtR5.DeligneKatzRankFour 19) (u : EitherSide active M N α β c C W k s)
    (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
      ∀ (γ : ℝ) (dual : Bool) (T : Finset ℕ) (F : ℕ → Member) (G : ℕ),
      N x i = (x:ℝ)^γ →
      (∀ m ∈ T, Squarefree m ∧ assigned x (tiny (cut x)) γ dual m (F m)) →
      0<G → (∀ m ∈ T, m∣G) →
      ∀ a : ℕ, a.Coprime G →
        (∑ m ∈ T, ‖fullDiscrepancy (finiteConvolution (α x i) (β x i)) m a‖) ≤
          K*x/(Real.log x)^A := by
  obtain ⟨K,J,φ,ψ,hK,hJ,hφ,hs,hf,he,h⟩ := high_assigned hDK u A hA
  let H := 1+C*Real.sqrt (2*longConstant W C k)
  have hC := u.upper
  have hc := zero_le_one.trans hC
  have hH : 0 < H := by unfold H; positivity
  have hp := shellCap_pos
  refine ⟨K+shellCap^4*H,by positivity,?_⟩
  filter_upwards [h,u.data,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (Real.exp 1)),(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (payment_log ψ C W (A+4) k hc)] with x hx hd hl hpay
  intro i hi γ dual T F G hn ht hG hg a ha
  obtain ⟨V,D,hv,hr,f,p,hh⟩ := hx i hi γ dual T F G hn ht hG hg
  obtain ⟨b,hb,z,_,hz,hu⟩ := hh a ha
  have hm := (hd i hi).2.1
  rw [hn] at hm
  have hN : 0 < (x:ℝ)^γ := Real.rpow_pos_of_pos ((Real.exp_pos _).trans_le hl) _
  have hmn : max (M x i) ((x:ℝ)/(x:ℝ)^γ)*(x:ℝ)^γ ≤ C*x := by
    rw [max_mul_of_nonneg _ _ hN.le,div_mul_cancel₀ _ hN.ne']
    exact max_le hm (le_mul_of_one_le_left (by positivity) hC)
  have hpoint (t : LiveBin T F V D) :
      (p t).payment ha (hb t) (z t) W k ≤ H*x/(Real.log x)^(A+4) :=
    hpay ((f t).scales (M x i) J ψ ψ) rfl rfl rfl hmn
      (p t) (z t) (hz t) (fun u => (hφ u).2) ha (hb t)
  refine hu.trans ?_
  refine (add_le_add le_rfl ((sum_le_sum (fun t _ => hpoint t)).trans
    (bin_saving hl hH (count_bins hl hv hr)))).trans_eq ?_
  ring

#print axioms high_range
end PrimeGap37.PreS
end

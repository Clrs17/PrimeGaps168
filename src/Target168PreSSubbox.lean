import Target168PreSCharge

/-! Outer §§15–18. Restrict the original uniform choice of V,D
to each real dyadic subbox. The short support and both possible
Siegel–Walfisz directions survive the raised M length. -/
open Finset Filter PrimeGap186
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront PeriodFront.Outer PeriodFront.Opening PeriodFront.Bilinear PeriodFront.Sieved

set_option maxHeartbeats 1700000 in
theorem subbox {ι : Type*} {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ}
    {α β : ℕ → ι → ℕ →₀ ℂ} {c C W : ℝ} {k s : ℕ}
    (hDK : ExtR5.DeligneKatzRankFour 19) (u : EitherSide active M N α β c C W k s)
    (A : ℝ) (hA : 0 < A) :
    ∃ (K J : ℝ) (φ : ℝ → ℝ) (ψ : 𝓢(ℝ,ℂ)), 0 < K ∧ 0 < J ∧
      (∀ t, 0 ≤ φ t ∧ |φ t| ≤ 1) ∧ Function.support φ ⊆ Set.Icc (min (c/C) 1/2) (C+1) ∧
      HasCompactSupport ψ ∧ (∀ t, ψ t = (φ t:ℂ)) ∧
    ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
      ∀ (γ : ℝ) (dual : Bool) (T : Finset ℕ) (F : ℕ → Member) (G : ℕ),
      N x i = (x:ℝ)^γ →
      (∀ m ∈ T, Squarefree m ∧ assigned x (tiny (cut x)) γ dual m (F m)) →
      0<G → (∀ m ∈ T, m∣G) →
      ∃ V D : Member → ℕ, Held V (T.image F) G ∧
      (∀ p ∈ T.image F, retain x (tiny (cut x)) γ dual p (V p) (D p)) ∧
      ∀ T₀ : Finset ℕ, T₀ ⊆ T → T₀.Nonempty → ∀ R Q Y U : ℕ,
      DyadicIntegers (T₀.image F) V D R Q Y U →
      ∃ (f : Fit x R Q Y U γ dual) (p : Layer (f.scales (M x i) J ψ ψ)
        (T₀.image F) V D G dual C φ),
      ∀ a : ℕ, ∀ ha : a.Coprime G,
      ∃ b ∈ primitiveResidues G, ∃ (hb : b.Coprime G) (z : Member → ℂ),
        (∀ m ∈ T₀.image F, ‖z m‖ = 1) ∧
        (∑ m ∈ T₀, ‖fullDiscrepancy (finiteConvolution (α x i) (β x i)) m a‖) ≤
          K*x/(Real.log x)^A + p.payment ha hb z W k := by
  obtain ⟨φ,ψ,hφ,hs,hf,he,_,hh⟩ := outer_positive (raise_long u)
  obtain ⟨K,hK,h⟩ := hh A hA
  obtain ⟨J,hJ,hb⟩ := retained_charge hDK
  have hC := u.upper
  have hc := u.lower
  have hp : 0 < drift := by norm_num [drift]
  refine ⟨K + C*Real.sqrt (2*longConstant W C k),J,φ,ψ,by positivity,hJ,hφ,hs,hf,he,?_⟩
  filter_upwards [h drift hp,hb ψ C W A k hC,u.data,eventually_gt_atTop 0] with x ht hc' hv hx
  intro i hi γ dual T F G hn hT hG hg
  obtain ⟨V,D,hv',hr,hd⟩ := ht i hi γ dual T F G hn hT hG hg
  refine ⟨V,D,hv',hr,?_⟩
  intro T₀ hT₀ h₀ R Q Y U d
  have hm := (Real.rpow_pos_of_pos (by positivity : 0 < (x:ℝ)) (0.3:ℝ)).trans_le
    (hv i hi).2.2.1
  have hmn := (hv i hi).2.1
  rw [hn] at hmn
  have hsub := image_mono (f:=F) hT₀
  have hheld : Held V (T₀.image F) G :=
    ⟨hv'.pos,fun m h => hv'.primes m (hsub h),fun m h => hv'.total m (hsub h),
      fun m h => hv'.piece m (hsub h)⟩
  obtain ⟨f,p,hal⟩ := hc' (M x i) γ R Q Y U (tiny (cut x)) dual (T₀.image F) V D G φ
    (min (c/C) 1/2) (h₀.image F) hheld (fun m hm => hr m (hsub hm)) d hm hmn
    (by positivity) hs he hf
  refine ⟨f,p,?_⟩
  intro a ha
  obtain ⟨b,hb',z,hz,hbase⟩ := hd T₀ hT₀ R Q d.hr
    (fun m hm => ⟨(d.r m hm).1,(d.r m hm).2.le⟩)
    (fun m hm => by exact_mod_cast (d.q m hm).2.le) a ha
  have hu : b.Coprime G := (mem_filter.mp hb').2
  refine ⟨b,hb',hu,z,hz,?_⟩
  rw [hn] at hbase
  refine (hbase.trans (add_le_add le_rfl (hal z a b hz ha hu))).trans_eq ?_
  ring

#print axioms subbox
end PrimeGap37.PreS
end

import Target168PreSBins

/-! S high part only. Sum Outer.outer_positive over the complete
original set of assigned moduli. The same V,D and class a are used
for every bin; the second comparison b and the common phases z are
allowed to vary only as guaranteed by outer_positive. -/
open Finset Filter PrimeGap186
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront PeriodFront.Outer PeriodFront.Opening PeriodFront.Bilinear PeriodFront.Sieved

abbrev LiveBin (T : Finset ℕ) (F : ℕ → Member) (V D : Member → ℕ) :=
  {t // t ∈ bins T F V D}

abbrev FitAt (x : ℕ) (γ : ℝ) (dual : Bool) (t : Bin) :=
  Fit x (2^t.1) (2^t.2.1) (2^t.2.2.1) (2^t.2.2.2) γ dual

theorem bin_saving {x : ℕ} {A K : ℝ} {T : Finset ℕ} {F : ℕ → Member} {V D : Member → ℕ}
    (hx : Real.exp 1 ≤ (x:ℝ)) (hK : 0 < K)
    (hb : ((bins T F V D).card:ℝ) ≤ shellCap^4 * (Real.log x)^4) :
    (∑ _ ∈ (bins T F V D).attach, K*x/(Real.log x)^(A+4)) ≤
      shellCap^4*K*x/(Real.log x)^A := by
  have hlog : 0 < Real.log x :=
    Real.log_pos ((Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).trans_le hx)
  rw [sum_const,card_attach,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_
  rw [Real.rpow_add hlog,Real.rpow_ofNat]
  field_simp

set_option maxHeartbeats 1600000 in
theorem high_assigned {ι : Type*} {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ}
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
      ∃ (f : ∀ t : LiveBin T F V D, FitAt x γ dual t.val)
        (p : ∀ t : LiveBin T F V D, Layer ((f t).scales (M x i) J ψ ψ)
          ((bucket T F V D t.val).image F) V D G dual C φ),
      ∀ a : ℕ, ∀ ha : a.Coprime G,
      ∃ (b : LiveBin T F V D → ℕ) (hb : ∀ t, (b t).Coprime G)
        (z : LiveBin T F V D → Member → ℂ),
        (∀ t, b t ∈ primitiveResidues G) ∧
        (∀ t, ∀ m ∈ (bucket T F V D t.val).image F, ‖z t m‖ = 1) ∧
        (∑ m ∈ T, ‖fullDiscrepancy (finiteConvolution (α x i) (β x i)) m a‖) ≤
          K*x/(Real.log x)^A +
          ∑ t ∈ (bins T F V D).attach, (p t).payment ha (hb t) (z t) W k := by
  obtain ⟨K,J,φ,ψ,hK,hJ,hφ,hs,hf,he,h⟩ := subbox hDK u (A+4) (by linarith)
  have hp := shellCap_pos
  refine ⟨shellCap^4*K,J,φ,ψ,by positivity,hJ,hφ,hs,hf,he,?_⟩
  filter_upwards [h,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (Real.exp 1))] with x hx hlog
  intro i hi γ dual T F G hn ht hG hg
  obtain ⟨V,D,hv,hr,hh⟩ := hx i hi γ dual T F G hn ht hG hg
  refine ⟨V,D,hv,hr,?_⟩
  have per (t : LiveBin T F V D) := hh _ (bucket_live t.property).1
    (bucket_live t.property).2 _ _ _ _ (shell_box hv hr t.val)
  choose f p hpoint using per
  refine ⟨f,p,?_⟩
  intro a ha
  choose b hm hrest using fun t => hpoint t a ha
  choose hb z hz hbudget using hrest
  refine ⟨b,hb,z,hm,hz,?_⟩
  rw [split_moduli T F V D]
  refine (sum_le_sum (fun t _ => hbudget t)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add (bin_saving hlog hK (count_bins hlog hv hr)) le_rfl

#print axioms bin_saving
#print axioms high_assigned
end PrimeGap37.PreS
end

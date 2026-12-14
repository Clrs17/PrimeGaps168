import Target168PeriodFrontOuterSeries
import Target168PeriodFrontOuterPower

/-! target168_periodfront_outer.md §8. Reduction on the original integer
subfamily with a single comparison unit, arbitrary unit phases and the
actual common window of the nonzero first frequency. -/
noncomputable section
open Finset Filter PrimeGap186
open scoped SchwartzMap FourierTransform
namespace PrimeGap37.PeriodFront.Outer
open Opening Sieved

set_option maxHeartbeats 800000 in
theorem unweighted_finite {ι : Type*} {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ}
    {α β : ℕ → ι → ℕ →₀ ℂ} {c C W B : ℝ} {k s : ℕ}
    (u : EitherSide active M N α β c C W k s)
    (φ : ℝ → ℝ) (ψ : 𝓢(ℝ,ℂ)) (hB : 0≤B)
    (hφ : ∀ t, 0≤φ t ∧ |φ t|≤B) (hsupp : Function.support φ ⊆ Set.Icc c (C+1))
    (hψ : HasCompactSupport ψ) (he : ∀ t, ψ t=(φ t:ℂ))
    (A ξ : ℝ) (hA : 0<A) (J : ℕ) (hj : (111:ℝ)+6*k ≤ ξ*J) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
      (∀ n ∈ (α x i).support, φ (n/M x i)=1) →
      ∀ (γ : ℝ) (dual : Bool) (T : Finset ℕ) (F : ℕ → ℕ × ℕ) (R G a : ℕ) (Q : ℝ),
      N x i = (x:ℝ)^γ →
      (∀ m ∈ T, Squarefree m ∧ assigned x (tiny (cut x)) γ dual m (F m)) →
      0<R → (∀ p ∈ T.image F, R≤p.2 ∧ p.2≤2*R) →
      (∀ p ∈ T.image F, (p.1:ℝ)≤2*Q) →
      0<G → a.Coprime G → (∀ m ∈ T, m∣G) →
      ∃ b ∈ primitiveResidues G, ∃ z : ℕ × ℕ → ℂ,
        (∀ p ∈ T.image F, ‖z p‖ = 1) ∧
        (∑ m ∈ T, ‖fullDiscrepancy (finiteConvolution (α x i) (β x i)) m a‖) ≤
          K*x/(Real.log x)^A +
          Real.sqrt (2*longConstant W C k*R*M x i*(Real.log x)^(logLoss k)*
            (‖bandHigh (T.image F) (β x i) z ((x:ℝ)^ξ*R*Q^2/M x i) (M x i) ψ a b‖ +
              4*tailConstant ψ J*8^J*W^2/(x:ℝ)^103)) := by
  obtain ⟨K,hK,hh⟩ := unweighted_box u φ ψ hB hφ hsupp hψ he A hA
  refine ⟨K,hK,?_⟩
  filter_upwards [hh,u.data,asymptotic_scales C] with x hs hd hx
  intro i hi ho γ dual T F R G a Q hn ht hR hr hq hG ha hg
  obtain ⟨b,hb,z,hz,hbase⟩ := hs i hi ho γ dual T F R G a hn ht hR hr hG ha hg
  refine ⟨b,hb,z,hz,hbase.trans (add_le_add le_rfl (Real.sqrt_le_sqrt ?_))⟩
  have h1 : (1:ℝ)<x := by exact_mod_cast hx.1
  obtain ⟨hm,hn',_,hu,_⟩ := top_pair h1.le u.upper hx.2.1 (hd i hi)
  have hsam := long_sample (zero_lt_one.trans_le hm) u.lower hsupp he
  have hbox : ∀ p ∈ T.image F, (p.1:ℝ)≤2*Q ∧ (p.2:ℝ)≤2*(R:ℝ) := by
    intro p hp
    exact ⟨hq p hp,by exact_mod_cast (hr p hp).2⟩
  have hp : ∀ p ∈ T.image F, p.1*p.2∣G := by
    intro p h
    obtain ⟨m,h',rfl⟩ := mem_image.mp h
    rw [←(ht m h').2.1]
    exact hg m h'
  have h₁ := band_price hx.1 hm hn' (Nat.cast_pos.mpr hR) u.lower u.bound hu
    (hd i hi).2.2.2.2.2 hψ hsam (bounds_image hx.1 ht hn) hbox hG ha
    (mem_filter.mp hb).2 hp hz hj
  have hC := u.upper
  have hL := hx.2.2
  refine mul_le_mul_of_nonneg_left ?_ (by unfold longConstant; positivity)
  exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl h₁)

#print axioms unweighted_finite
end PrimeGap37.PeriodFront.Outer



import Target168PeriodFrontOuterNormalize

/-! target168_periodfront_outer.md §11. The actual integer sum with
one fixed plateau profile, the common frequency bound and no tail.
The band is not assumed small. -/
noncomputable section
open Finset Filter PrimeGap186
open scoped SchwartzMap FourierTransform
namespace PrimeGap37.PeriodFront.Outer
open Opening Sieved

set_option maxHeartbeats 1200000 in
theorem profiled {ι : Type*} {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ}
    {α β : ℕ → ι → ℕ →₀ ℂ} {c C W : ℝ} {k s : ℕ}
    (u : EitherSide active M N α β c C W k s) :
    ∃ (φ : ℝ → ℝ) (ψ : 𝓢(ℝ,ℂ)),
      (∀ t, 0≤φ t ∧ |φ t|≤1) ∧
      Function.support φ ⊆ Set.Icc (min c 1/2) (C+1) ∧
      HasCompactSupport ψ ∧ (∀ t, ψ t=(φ t:ℂ)) ∧
      (∀ t ∈ Set.Icc c C, φ t = 1) ∧ ∀ A : ℝ, 0<A →
    ∃ K : ℝ, 0<K ∧ ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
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
            ‖bandHigh (T.image F) (β x i) z ((x:ℝ)^Bilinear.drift*R*Q^2/M x i) (M x i) ψ a b‖) := by
  obtain ⟨φ,ψ,hφ,hsupp,hψ,he,ho⟩ := profile u.lower u.upper
  refine ⟨φ,ψ,hφ,hsupp,hψ,he,ho,?_⟩
  intro A hA
  have hδ : 0<Bilinear.drift := by unfold Bilinear.drift; norm_num
  obtain ⟨J,hJ⟩ := exists_nat_ge ((111+6*(k:ℝ))/Bilinear.drift)
  rw [div_le_iff₀ hδ,mul_comm (J:ℝ)] at hJ
  obtain ⟨K,hK,h⟩ := unweighted_finite u.widen φ ψ zero_le_one hφ hsupp hψ he
    A Bilinear.drift hA J hJ
  have hC := u.upper
  have hnn := tail_nn ψ J
  have ht := discard_tail hC (show 0≤4*tailConstant ψ J*8^J*W^2 by positivity)
    (2*A+(logLoss k:ℝ))
  have hh : 0≤longConstant W C k := by unfold longConstant; positivity
  let K₁ := K+C*Real.sqrt (2*longConstant W C k*1)
  have hK₁ : 0<K₁ := by unfold K₁; positivity
  refine ⟨K₁,hK₁,?_⟩
  filter_upwards [h,u.data,asymptotic_scales C,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually ht] with x hs hd hx ht'
  intro i hi γ dual T F R G a Q hn ht₀ hR hr hq hG ha hg
  have h1 : (1:ℝ)<x := by exact_mod_cast hx.1
  have hlog := zero_lt_one.trans_le hx.2.2
  obtain ⟨hm,hn',_⟩ := top_pair h1.le hC hx.2.1 (hd i hi)
  have hm' := zero_lt_one.trans_le hm
  have hn'' := zero_lt_one.trans_le hn'
  have hR' : (0:ℝ)<R := Nat.cast_pos.mpr hR
  have hα := profile_active hm' (hd i hi).2.2.2.2.1 ho
  obtain ⟨b,hb,z,hz,hbase⟩ := hs i hi hα γ dual T F R G a Q hn ht₀ hR hr hq hG ha hg
  refine ⟨b,hb,z,hz,?_⟩
  rcases T.eq_empty_or_nonempty with h₀|h₀
  · rw [h₀,sum_empty]
    positivity
  have hr' := r_saving (h₀.image F) (bounds_image hx.1 ht₀ hn) hr
  have ht'' := ht' _ _ _ hm' hn'' hR' (hd i hi).1 hr'
  let E := ‖bandHigh (T.image F) (β x i) z ((x:ℝ)^Bilinear.drift*R*Q^2/M x i)
    (M x i) ψ a b‖
  have hz' : E + 4*tailConstant ψ J*8^J*W^2/(x:ℝ)^103 ≤
      1*(M x i*N x i^2/R)*(Real.log x)^(-(2*A+(logLoss k:ℝ)))+E := by
    rw [one_mul,add_comm E]
    exact add_le_add ht'' le_rfl
  have hsq := square_root (P:=logLoss k) (J:=longConstant W C k*M x i*(Real.log x)^(logLoss k))
    (r:=2*(R:ℝ)) A hm' hn'' hR' hlog hh zero_le_one
    (show 0≤E by unfold E; exact norm_nonneg _) (by positivity) (by positivity)
    (hd i hi).2.1 le_rfl le_rfl hz'
  rw [show 2*(R:ℝ)*(longConstant W C k*M x i*(Real.log x)^(logLoss k)) =
      2*longConstant W C k*R*M x i*(Real.log x)^(logLoss k) by ring] at hsq
  refine hbase.trans ((add_le_add le_rfl hsq).trans_eq ?_)
  unfold K₁ E
  ring

#print axioms profiled
#print axioms mean_saving
#print axioms PrimeGap186.balanced_bv_meanTerm_uniform_log_saving
end PrimeGap37.PeriodFront.Outer



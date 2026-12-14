import Target168PeriodFrontOuterShort
import Target168PeriodFrontOuterDebit

/-! target168_periodfront_outer.md §§15–18. From the original unit
discrepancy to the four genuine positive row sums. The choices V,D are
made for the whole modulus box before the unit a or the phases z. -/
noncomputable section
open Filter Finset PrimeGap186
open scoped SchwartzMap
namespace PrimeGap37.PeriodFront.Outer
open Opening Sieved

set_option maxHeartbeats 1000000 in
theorem outer_positive {ι : Type*} {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ}
    {α β : ℕ → ι → ℕ →₀ ℂ} {c C W : ℝ} {k s : ℕ}
    (u : EitherSide active M N α β c C W k s) :
    ∃ (φ : ℝ → ℝ) (ψ : 𝓢(ℝ,ℂ)),
      (∀ t, 0≤φ t ∧ |φ t|≤1) ∧
      Function.support φ ⊆ Set.Icc (min c 1/2) (C+1) ∧
      HasCompactSupport ψ ∧ (∀ t, ψ t=(φ t:ℂ)) ∧
      (∀ t ∈ Set.Icc c C, φ t = 1) ∧ ∀ A : ℝ, 0<A →
    ∃ K : ℝ, 0<K ∧ ∀ ε : ℝ, 0<ε → ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
      ∀ (γ : ℝ) (dual : Bool) (T : Finset ℕ) (F : ℕ → Member) (G : ℕ),
      N x i = (x:ℝ)^γ →
      (∀ m ∈ T, Squarefree m ∧ assigned x (tiny (cut x)) γ dual m (F m)) →
      0<G → (∀ m ∈ T, m∣G) →
      ∃ V D : Member → ℕ, Held V (T.image F) G ∧
      (∀ p ∈ T.image F, retain x (tiny (cut x)) γ dual p (V p) (D p)) ∧
      ∀ T₀ : Finset ℕ, T₀ ⊆ T → ∀ (R : ℕ) (Q : ℝ),
      0<R → (∀ p ∈ T₀.image F, R≤p.2 ∧ p.2≤2*R) →
      (∀ p ∈ T₀.image F, (p.1:ℝ)≤2*Q) →
      ∀ a : ℕ, a.Coprime G →
      ∃ b ∈ primitiveResidues G, ∃ z : Member → ℂ,
        (∀ p ∈ T₀.image F, ‖z p‖ = 1) ∧
        (∑ m ∈ T₀, ‖fullDiscrepancy (finiteConvolution (α x i) (β x i)) m a‖) ≤
          K*x/(Real.log x)^A +
          Real.sqrt (2*longConstant W C k*R*M x i*(Real.log x)^(logLoss k)*
            bandCost (T₀.image F) G dual V z ((x:ℝ)^Bilinear.drift*R*Q^2/M x i)
              (M x i) (N x i) C ((x:ℝ)^ε) R ψ φ a b) := by
  obtain ⟨φ,ψ,hφ,hs,hψ,hf,ho,h⟩ := profiled u
  refine ⟨φ,ψ,hφ,hs,hψ,hf,ho,?_⟩
  intro A hA
  obtain ⟨K,hK,hb⟩ := h A hA
  refine ⟨K,hK,?_⟩
  intro ε hε
  filter_upwards [hb,u.data,asymptotic_scales C,short_subpower u hε] with x hx hd hsc hβ
  intro i hi γ dual T F G hn ht hG hg
  obtain ⟨V,D,hv,hd'⟩ := fixed_pieces (F:=F) (T:=T) hG
    (fun m hm => ⟨(ht m hm).1,hg m hm,(ht m hm).2⟩)
  refine ⟨V,D,hv,hd',?_⟩
  intro T₀ hT R Q hR hr hq a ha
  have hv₀ : Held V (T₀.image F) G := by
    have hs' := image_mono (f:=F) hT
    exact ⟨hv.pos,fun p hp => hv.primes p (hs' hp),
      fun p hp => hv.total p (hs' hp),fun p hp => hv.piece p (hs' hp)⟩
  obtain ⟨b,hb',z,hz,hbase⟩ := hx i hi γ dual T₀ F R G a Q hn
    (fun m hm => ht m (hT hm)) hR hr hq hG ha (fun m hm => hg m (hT hm))
  refine ⟨b,hb',z,hz,hbase.trans (add_le_add le_rfl (Real.sqrt_le_sqrt ?_))⟩
  have hp := zero_lt_one.trans_le (show (1:ℝ)≤x by exact_mod_cast hsc.1.le)
  have hl := zero_lt_one.trans_le hsc.2.2
  have hm := (Real.rpow_pos_of_pos hp (0.3:ℝ)).trans_le (hd i hi).2.2.1
  have hn' := (Real.rpow_pos_of_pos hp (0.3:ℝ)).trans_le (hd i hi).2.2.2.1
  have hw := u.bound
  have hc := u.upper
  have hu : 0≤longConstant W C k := by unfold longConstant; positivity
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact band_debit hv₀ ha (show b.Coprime G from (mem_filter.mp hb').2)
    u.lower hn' (Nat.cast_pos.mpr hR) (fun p hp => Nat.cast_le.mpr (hr p hp).1)
    (hd i hi).2.2.2.2.2 (by positivity) (hβ i hi) (fun t => (hφ t).1)
    ho dual z _ _ ψ

#print axioms outer_positive
#print axioms profiled
#print axioms band_debit
#print axioms PrimeGap186.balanced_bv_meanTerm_uniform_log_saving
#print axioms PrimeGap186.exists_card_divisors_bound
end PrimeGap37.PeriodFront.Outer

import Target168PeriodFrontOuterBound
import Target168PeriodFrontDivisor
import Target168PeriodFrontEither

/-! target168_periodfront_outer.md §6.
The unweighted sum on the selected integer family, with the sole remaining
term the original signed continuous series h ≠ 0, n₁ ≠ n₂. -/
noncomputable section
open Finset Filter PrimeGap186
open scoped SchwartzMap FourierTransform
namespace PrimeGap37.PeriodFront.Outer
open Opening Sieved

theorem integer_sum (T : Finset ℕ) {F : ℕ → ℕ × ℕ}
    (hf : ∀ m ∈ T, m=(F m).1*(F m).2)
    (α β : ℕ →₀ ℂ) (a : ℕ) :
    (∑ m ∈ T, ‖fullDiscrepancy (finiteConvolution α β) m a‖) =
    ∑ p ∈ T.image F, ‖fullDiscrepancy (finiteConvolution α β) (p.1*p.2) a‖ := by
  have hinj : Set.InjOn F (T:Set ℕ) := by
    intro m hm n hn he
    rw [hf m hm,hf n hn,he]
  rw [sum_image hinj]
  refine sum_congr rfl fun m hm => ?_
  rw [← hf m hm]

theorem zero_input {α : ℕ →₀ ℂ} (h : α.support=∅)
    (β : ℕ →₀ ℂ) (T : Finset ℕ) (a : ℕ) :
    (∑ m ∈ T, ‖fullDiscrepancy (finiteConvolution α β) m a‖) = 0 := by
  have hz : finiteConvolution α β = 0 := by
    apply Finsupp.ext
    intro n
    simp only [finiteConvolution,MonoidAlgebra.coeff_mul,Finsupp.sum,h,
      sum_empty,Finsupp.zero_apply]
  simp [hz,fullDiscrepancy,progressionMass,reducedMass]

set_option maxHeartbeats 800000 in
theorem unweighted_box {ι : Type*} {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ}
    {α β : ℕ → ι → ℕ →₀ ℂ} {c C W B : ℝ} {k s : ℕ}
    (u : EitherSide active M N α β c C W k s)
    (φ : ℝ → ℝ) (ψ : 𝓢(ℝ,ℂ)) (hB : 0≤B)
    (hφ : ∀ t, 0≤φ t ∧ |φ t|≤B) (hsupp : Function.support φ ⊆ Set.Icc c (C+1))
    (hψ : HasCompactSupport ψ) (he : ∀ t, ψ t=(φ t:ℂ))
    (A : ℝ) (hA : 0<A) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
      (∀ n ∈ (α x i).support, φ (n/M x i)=1) →
      ∀ (γ : ℝ) (dual : Bool) (T : Finset ℕ) (F : ℕ → ℕ × ℕ) (R G a : ℕ),
      N x i = (x:ℝ)^γ →
      (∀ m ∈ T, Squarefree m ∧ assigned x (tiny (cut x)) γ dual m (F m)) →
      0<R → (∀ p ∈ T.image F, R≤p.2 ∧ p.2≤2*R) →
      0<G → a.Coprime G → (∀ m ∈ T, m∣G) →
      ∃ b ∈ primitiveResidues G, ∃ z : ℕ × ℕ → ℂ,
        (∀ p ∈ T.image F, ‖z p‖ = 1) ∧
        (∑ m ∈ T, ‖fullDiscrepancy (finiteConvolution (α x i) (β x i)) m a‖) ≤
          K*x/(Real.log x)^A +
          Real.sqrt (2*longConstant W C k*R*M x i*(Real.log x)^(logLoss k)*
            ‖high (T.image F) (β x i) z (M x i) ψ a b‖) := by
  obtain ⟨K,hK,hm⟩ := mean_either u A hA
  have hh : 0≤longConstant W C k := by
    have hc := u.upper
    unfold longConstant
    positivity
  have hq : 0≤axisConstant ψ C := by unfold axisConstant; positivity
  let K₀ := K+C*Real.sqrt (2*longConstant W C k*axisConstant ψ C)
  have hc := u.upper
  have hk : 0<K₀ := by unfold K₀; positivity
  refine ⟨K₀,hk,?_⟩
  filter_upwards [u.data,hm,asymptotic_scales C,
    square_bound k u.lower u.upper u.bound hB (2*A+(logLoss k:ℝ))] with x hd hmean hx hs
  intro i hi ho γ dual T F R G a hn ht hR hr hG ha hg
  have hlog := zero_lt_one.trans_le hx.2.2
  have hne : (primitiveResidues G).Nonempty := card_pos.mp (by
    rw [primitiveResidues_card]; exact Nat.totient_pos.mpr hG)
  by_cases h0 : (α x i).support=∅ ∨ T=∅
  · obtain ⟨b,hb⟩ := hne
    refine ⟨b,hb,fun _ => 1,fun _ _ => norm_one,?_⟩
    rcases h0 with h0|h0
    · rw [zero_input h0]
      positivity
    · rw [h0,sum_empty]
      positivity
  have hw := hd i hi
  have h1 : (1:ℝ)<x := by exact_mod_cast hx.1
  obtain ⟨hM,hN,hmx,_,_⟩ := top_pair h1.le hc hx.2.1 hw
  have hα := nonempty_iff_ne_empty.mpr (not_or.mp h0).1
  have hS : (T.image F).Nonempty := (nonempty_iff_ne_empty.mpr (not_or.mp h0).2).image _
  have hmp := zero_lt_one.trans_le hM
  obtain ⟨hsam,hsub,hw0,hw1,hpos⟩ :=
    long_ready hmp u.lower hsupp he (fun t => (hφ t).1) hα ho
  have hbounds := bounds_image hx.1 ht hn
  have hperm := fun p hp => (hbounds p hp).centre
  have hpair : ∀ p ∈ T.image F, p.1.Coprime p.2 ∧ p.1*p.2∣G := by
    intro p hp
    refine ⟨(hperm p hp).2.2.2.2,?_⟩
    obtain ⟨m,hmem,rfl⟩ := mem_image.mp hp
    rw [← (ht m hmem).2.1]
    exact hg m hmem
  obtain ⟨b,hb,z,hz,hcau⟩ := coherent (α x i) (β x i)
    (longSupport (M x i) (C+1)) (longWeight (M x i) φ) hsub hw0 hw1 (T.image F) hG ha hpair
  refine ⟨b,hb,z,hz,?_⟩
  rw [integer_sum T (F:=F) (fun m hm => (ht m hm).2.1)]
  refine hcau.trans ?_
  have hc' := hmean i hi (T.image F) hperm a
    (fun p hp => ha.of_dvd_right (hpair p hp).2)
  rw [centre_eq _ _ _ (fun p hp => (hpair p hp).1)] at hc'
  have hs' := hs (M x i) (N x i) (α x i) (β x i) φ ψ R (T.image F) hw
    (fun t => (hφ t).2) hψ hsam hpos hR hS hbounds hr z hz G a b hG ha
    (mem_filter.mp hb).2 (fun p hp => (hpair p hp).2)
  have hsq := long_sq u.lower hc u.bound hx.2.2 hM hmx (zero_lt_one.trans h1)
    hw.2.2.2.2.1
  have hv := square_root A hmp (zero_lt_one.trans_le hN) (Nat.cast_pos.mpr hR) hlog
    hh hq (norm_nonneg _) (Nat.cast_nonneg _) (sum_nonneg (fun _ _ => sq_nonneg _))
    hw.2.1 (r_card hr hR) hsq hs'
  refine (add_le_add hc' hv).trans_eq ?_
  unfold K₀
  ring

#print axioms integer_sum
#print axioms zero_input
#print axioms unweighted_box
end PrimeGap37.PeriodFront.Outer


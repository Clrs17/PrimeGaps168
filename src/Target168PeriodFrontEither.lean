import Target168PreUObjects
import Target168PeriodFrontMean

/-! target168_periodfront_sw.md §2. Exchange the two coefficient families
only in the balanced mean and masked BV estimates. The short side of
the actual dispersion is unchanged. -/
noncomputable section
open Finset Filter PrimeGap186
open scoped Classical
namespace PrimeGap37.PeriodFront.Outer

-- Reused from Target168PreUObjects




variable {ι : Type*} {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ}
  {α β : ℕ → ι → ℕ →₀ ℂ} {k s : ℕ} {c C W : ℝ}

def EitherSide (active : ℕ → ι → Prop) (M N : ℕ → ι → ℝ)
    (α β : ℕ → ι → ℕ →₀ ℂ) (c C W : ℝ) (k s : ℕ) : Prop :=
  Uniform active M N α β c C W k s ∨ Uniform active N M β α c C W k s

variable (u : EitherSide active M N α β c C W k s)
include u

theorem EitherSide.lower : 0<c := Or.elim u (fun v => v.lower) (fun v => v.lower)
theorem EitherSide.upper : 1≤C := Or.elim u (fun v => v.upper) (fun v => v.upper)
theorem EitherSide.bound : 0≤W := Or.elim u (fun v => v.bound) (fun v => v.bound)

theorem EitherSide.data :
    ∀ᶠ x : ℕ in atTop, ∀ i, active x i → valid x (M x i) (N x i) c C W k (α x i) (β x i) := by
  rcases u with h|h
  · exact h.data
  filter_upwards [h.data] with x ht
  intro i hi
  obtain ⟨hl,hu,hn,hm,hβ,hα⟩ := ht i hi
  rw [mul_comm] at hl hu
  exact ⟨hl,hu,hm,hn,hα,hβ⟩

theorem mean_either (A : ℝ) (hA : 0<A) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
      ∀ S : Finset (ℕ × ℕ), (∀ p ∈ S, permitted x p) →
      ∀ a : ℕ, (∀ p ∈ S, a.Coprime (p.1*p.2)) →
        (∑ p ∈ S, ‖meanTerm (finiteConvolution (α x i) (β x i)) p.1 p.2 a‖) ≤
          K*x/(Real.log x)^A := by
  rcases u with h|h
  · exact mean_saving h A hA
  obtain ⟨K,hK,ht⟩ := mean_saving h A hA
  refine ⟨K,hK,?_⟩
  filter_upwards [ht] with x hx
  intro i hi S hs a ha
  rw [convolve_comm]
  exact hx i hi S hs a ha

omit u in
theorem masked_short (v : Uniform active M N α β c C W k s) (A : ℝ) (hA : 0<A) :
    ∃ B K : ℝ, 0<B ∧ 0<K ∧ ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
      ∀ h : ℕ, 0<h →
        (∑ q ∈ Finset.Ioc 0 ⌊Real.sqrt x/(Real.log x)^B⌋₊,
          ⨆ a : (ZMod q)ˣ, ‖fullDiscrepancy
            ((finiteConvolution (α x i) (β x i)).filter (fun n => n.Coprime h))
            q (a:ZMod q).val‖) ≤ K*(h.divisors.card:ℝ)^s*x/(Real.log x)^A := by
  obtain ⟨X₀,hX⟩ := eventually_atTop.mp ((eventually_ge_atTop (Real.exp 1)).and (valid_real v))
  have hX₀ := (hX X₀ le_rfl).1
  have h := balanced_bv_masked_uniform_log_saving
    (scaleReal active M) (scaleReal active N) (coeffReal active α) (coeffReal active β)
    c C W 0.3 X₀ k s v.lower v.upper v.bound (by norm_num) hX₀
    (fun x hx i => by
      obtain ⟨hl,hr,hm,hn,_⟩ := (hX x hx).2 i
      exact ⟨hl,hr,hm,hn⟩)
    (fun x hx i => by
      obtain ⟨_,_,_,_,h₁,h₂⟩ := (hX x hx).2 i
      exact ⟨fun n hn => ⟨(h₁ n hn).1,(h₁ n hn).2.1⟩,
        fun n hn => ⟨(h₂ n hn).1,(h₂ n hn).2.1⟩⟩)
    (fun x hx i n => by
      obtain ⟨_,_,_,_,h₁,h₂⟩ := (hX x hx).2 i
      have hx' := Real.one_le_exp_iff.mpr zero_le_one |>.trans (hX x hx).1
      exact ⟨global_bound v.bound hx' h₁ n,global_bound v.bound hx' h₂ n⟩)
    (fun D hD => by
      obtain ⟨L,hL,hb⟩ := sw_real v D hD
      obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_ge_atTop X₀).and hb)
      exact ⟨L,T,hL,(hT T le_rfl).1,fun x hx => (hT x hx).2⟩) A hA
  obtain ⟨B,K,X,hB,hK,_,hh⟩ := h
  refine ⟨B,K,hB,hK,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop X)] with x hx
  intro i hi r hr
  have ht := hh x hx i r hr
  rw [coeff_nat hi,coeff_nat hi] at ht
  exact ht

theorem masked_either (A : ℝ) (hA : 0<A) :
    ∃ B K : ℝ, 0<B ∧ 0<K ∧ ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
      ∀ h : ℕ, 0<h →
        (∑ q ∈ Finset.Ioc 0 ⌊Real.sqrt x/(Real.log x)^B⌋₊,
          ⨆ a : (ZMod q)ˣ, ‖fullDiscrepancy
            ((finiteConvolution (α x i) (β x i)).filter (fun n => n.Coprime h))
            q (a:ZMod q).val‖) ≤ K*(h.divisors.card:ℝ)^s*x/(Real.log x)^A := by
  rcases u with h|h
  · exact masked_short h A hA
  obtain ⟨B,K,hB,hK,ht⟩ := masked_short h A hA
  refine ⟨B,K,hB,hK,?_⟩
  filter_upwards [ht] with x hx
  intro i hi r hr
  rw [convolve_comm]
  exact hx i hi r hr

#print axioms convolve_comm
#print axioms EitherSide.data
#print axioms mean_either
#print axioms masked_short
#print axioms masked_either
#print axioms PrimeGap186.balanced_bv_masked_uniform_log_saving
#print axioms PrimeGap186.balanced_bv_meanTerm_uniform_log_saving
end PrimeGap37.PeriodFront.Outer


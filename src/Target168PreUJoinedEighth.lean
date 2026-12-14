import Target168PreUObjects

/-! target168_rough_inverse.md §6. The lower three-smooth segment needs
both convolution factors at least x^(1/8), not the outer proof's x^0.3.
Specialise the original 186 statements (114602 and 115179) at that
parameter. Reuse the same real extension, support, SW and convolution.
The proof bodies adapt formal/Target168PeriodFrontMean.lean:15-148
and Target168PeriodFrontEither.lean:16-111; the high range is unchanged. -/
noncomputable section
open Finset Filter PrimeGap186
open scoped Classical
namespace PrimeGap37.PreU
open PeriodFront.Outer (supported shortSW atLabel scaleReal coeffReal coeff_nat
  global_bound permitted convolve_comm)
variable {ι : Type*}

def validEighth (x M N c C W : ℝ) (k : ℕ) (α β : ℕ →₀ ℂ) : Prop :=
  x/C ≤ M*N ∧ M*N ≤ C*x ∧ x^((1:ℝ)/8) ≤ M ∧ x^((1:ℝ)/8) ≤ N ∧
  supported x M c C W k α ∧ supported x N c C W k β

structure UniformEighth (active : ℕ → ι → Prop) (M N : ℕ → ι → ℝ)
    (α β : ℕ → ι → ℕ →₀ ℂ) (c C W : ℝ) (k s : ℕ) : Prop where
  lower : 0<c
  upper : 1≤C
  bound : 0≤W
  data : ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
    validEighth x (M x i) (N x i) c C W k (α x i) (β x i)
  sw : ∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 < K ∧
    ∀ᶠ x : ℕ in atTop, ∀ i, active x i → shortSW x (N x i) A K s (β x i)

variable {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ} {α β : ℕ → ι → ℕ →₀ ℂ}
  {k s : ℕ} {c C W : ℝ}

theorem validReal (u : UniformEighth active M N α β c C W k s) :
    ∀ᶠ x : ℝ in atTop, ∀ i,
      validEighth x (scaleReal active M x i) (scaleReal active N x i) c C W k
        (coeffReal active α x i) (coeffReal active β x i) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_nat_floor_atTop (α:=ℝ)).eventually u.data] with x hx hd
  intro i
  by_cases hi : atLabel active x i
  · rw [scaleReal,scaleReal,coeffReal,coeffReal,ite_eq_left hi,ite_eq_left hi,
      ite_eq_left hi,ite_eq_left hi]
    have h := hd i hi.2
    exact Eq.mp (congrArg (fun t => validEighth t (M ⌊x⌋₊ i) (N ⌊x⌋₊ i)
      c C W k (α ⌊x⌋₊ i) (β ⌊x⌋₊ i)) hi.1.symm) h
  rw [scaleReal,scaleReal,coeffReal,coeffReal,ite_eq_right hi,ite_eq_right hi,
    ite_eq_right hi,ite_eq_right hi]
  have hs : x^((1:ℝ)/8) ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have h0 := zero_le_one.trans hx
  unfold validEighth
  rw [Real.mul_self_sqrt h0]
  exact ⟨div_le_self h0 u.upper,le_mul_of_one_le_left h0 u.upper,
    hs,hs,by simp [supported],by simp [supported]⟩

theorem swReal (u : UniformEighth active M N α β c C W k s) (A : ℝ) (hA : 0<A) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ x : ℝ in atTop, ∀ i,
      shortSW x (scaleReal active N x i) A K s (coeffReal active β x i) := by
  obtain ⟨K,hK,h⟩ := u.sw A hA
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_nat_floor_atTop (α:=ℝ)).eventually h] with x hx hd
  intro i
  by_cases hi : atLabel active x i
  · rw [scaleReal,coeffReal,ite_eq_left hi,ite_eq_left hi]
    have ht := hd i hi.2
    exact Eq.mp (congrArg (fun t => shortSW t (N ⌊x⌋₊ i)
      A K s (β ⌊x⌋₊ i)) hi.1.symm) ht
  rw [scaleReal,coeffReal,ite_eq_right hi,ite_eq_right hi]
  intro q r a _ _ _
  simp only [Finsupp.filter_zero,fullDiscrepancy,progressionMass,reducedMass,
    Finsupp.support_zero,sum_empty,zero_div,sub_zero,norm_zero]
  have hl := Real.log_nonneg hx
  positivity

theorem meanSaving (u : UniformEighth active M N α β c C W k s) (A : ℝ) (hA : 0<A) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
      ∀ S : Finset (ℕ × ℕ), (∀ p ∈ S, permitted x p) →
      ∀ a : ℕ, (∀ p ∈ S, a.Coprime (p.1*p.2)) →
        (∑ p ∈ S, ‖meanTerm (finiteConvolution (α x i) (β x i)) p.1 p.2 a‖) ≤
          K*x/(Real.log x)^A := by
  obtain ⟨X₀,hX⟩ := eventually_atTop.mp ((eventually_ge_atTop (Real.exp 1)).and (validReal u))
  have hX₀ := (hX X₀ le_rfl).1
  have h := balanced_bv_meanTerm_uniform_log_saving
    (scaleReal active M) (scaleReal active N) (coeffReal active α) (coeffReal active β)
    c C W (1/8) X₀ k s u.lower u.upper u.bound (by norm_num) hX₀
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
      exact ⟨global_bound u.bound hx' h₁ n,global_bound u.bound hx' h₂ n⟩)
    (fun B hB => by
      obtain ⟨L,hL,hb⟩ := swReal u B hB
      obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_ge_atTop X₀).and hb)
      exact ⟨L,T,hL,(hT T le_rfl).1,fun x hx => (hT x hx).2⟩)
    1 0.499999 (by norm_num) (by norm_num) A hA
  obtain ⟨K,X,hK,_,hh⟩ := h
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop X)] with x hx
  intro i hi S hs a ha
  have ht := hh x hx i S hs a ha
  rw [coeff_nat hi,coeff_nat hi] at ht
  exact ht

def EitherEighth (active : ℕ → ι → Prop) (M N : ℕ → ι → ℝ)
    (α β : ℕ → ι → ℕ →₀ ℂ) (c C W : ℝ) (k s : ℕ) : Prop :=
  UniformEighth active M N α β c C W k s ∨ UniformEighth active N M β α c C W k s

variable (u : EitherEighth active M N α β c C W k s)
include u

theorem EitherEighth.lower : 0<c := Or.elim u (fun v => v.lower) (fun v => v.lower)
theorem EitherEighth.upper : 1≤C := Or.elim u (fun v => v.upper) (fun v => v.upper)
theorem EitherEighth.bound : 0≤W := Or.elim u (fun v => v.bound) (fun v => v.bound)

theorem EitherEighth.data :
    ∀ᶠ x : ℕ in atTop, ∀ i, active x i → validEighth x (M x i) (N x i) c C W k (α x i) (β x i) := by
  rcases u with h|h
  · exact h.data
  filter_upwards [h.data] with x ht
  intro i hi
  obtain ⟨hl,hu,hn,hm,hβ,hα⟩ := ht i hi
  rw [mul_comm] at hl hu
  exact ⟨hl,hu,hm,hn,hα,hβ⟩

theorem low_segment_mean (A : ℝ) (hA : 0<A) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
      ∀ S : Finset (ℕ × ℕ), (∀ p ∈ S, permitted x p) →
      ∀ a : ℕ, (∀ p ∈ S, a.Coprime (p.1*p.2)) →
        (∑ p ∈ S, ‖meanTerm (finiteConvolution (α x i) (β x i)) p.1 p.2 a‖) ≤
          K*x/(Real.log x)^A := by
  rcases u with h|h
  · exact meanSaving h A hA
  obtain ⟨K,hK,ht⟩ := meanSaving h A hA
  refine ⟨K,hK,?_⟩
  filter_upwards [ht] with x hx
  intro i hi S hs a ha
  rw [convolve_comm]
  exact hx i hi S hs a ha

omit u in
theorem maskedEighth (v : UniformEighth active M N α β c C W k s) (A : ℝ) (hA : 0<A) :
    ∃ B K : ℝ, 0<B ∧ 0<K ∧ ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
      ∀ h : ℕ, 0<h →
        (∑ q ∈ Finset.Ioc 0 ⌊Real.sqrt x/(Real.log x)^B⌋₊,
          ⨆ a : (ZMod q)ˣ, ‖fullDiscrepancy
            ((finiteConvolution (α x i) (β x i)).filter (fun n => n.Coprime h))
            q (a:ZMod q).val‖) ≤ K*(h.divisors.card:ℝ)^s*x/(Real.log x)^A := by
  obtain ⟨X₀,hX⟩ := eventually_atTop.mp ((eventually_ge_atTop (Real.exp 1)).and (validReal v))
  have hX₀ := (hX X₀ le_rfl).1
  have h := balanced_bv_masked_uniform_log_saving
    (scaleReal active M) (scaleReal active N) (coeffReal active α) (coeffReal active β)
    c C W (1/8) X₀ k s v.lower v.upper v.bound (by norm_num) hX₀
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
      obtain ⟨L,hL,hb⟩ := swReal v D hD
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

theorem low_segment_bv (A : ℝ) (hA : 0<A) :
    ∃ B K : ℝ, 0<B ∧ 0<K ∧ ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
      ∀ h : ℕ, 0<h →
        (∑ q ∈ Finset.Ioc 0 ⌊Real.sqrt x/(Real.log x)^B⌋₊,
          ⨆ a : (ZMod q)ˣ, ‖fullDiscrepancy
            ((finiteConvolution (α x i) (β x i)).filter (fun n => n.Coprime h))
            q (a:ZMod q).val‖) ≤ K*(h.divisors.card:ℝ)^s*x/(Real.log x)^A := by
  rcases u with h|h
  · exact maskedEighth h A hA
  obtain ⟨B,K,hB,hK,ht⟩ := maskedEighth h A hA
  refine ⟨B,K,hB,hK,?_⟩
  filter_upwards [ht] with x hx
  intro i hi r hr
  rw [convolve_comm]
  exact hx i hi r hr


#print axioms validReal
#print axioms swReal
#print axioms meanSaving
#print axioms EitherEighth.data
#print axioms low_segment_mean
#print axioms maskedEighth
#print axioms low_segment_bv
#print axioms PrimeGap186.balanced_bv_masked_uniform_log_saving
#print axioms PrimeGap186.balanced_bv_meanTerm_uniform_log_saving
#print axioms PrimeGap186.finiteConvolution_support_and_divisor_bound
#print axioms PrimeGap186.weighted_fullDiscrepancy_positiveSupport_log_growth
#print axioms PrimeGap186.sum_divisor_weighted_log_saving_of_two_bounds
end PrimeGap37.PreU

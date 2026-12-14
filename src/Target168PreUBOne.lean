import Target168PreULong
import Target168PreUWitness

/-! 186:130554, target168_periodfront_sw.md §§1–2.
Use the original order for the first moment and lower-order dispersion.
Only the two symmetric BV inputs admit a swap. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreU
open PeriodFront.Outer (atLabel scaleReal coeffReal coeff_nat global_bound)
variable {ι : Type*} {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ}
    {α β : ℕ → ι → ℕ →₀ ℂ} {k s : ℕ} {c C W ω δ σ : ℝ}

def BOneSize (active : ℕ → ι → Prop) (N : ℕ → ι → ℝ) (σ : ℝ) : Prop :=
  ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
    (x:ℝ)^(1/2-σ) ≤ N x i ∧ N x i ≤ (x:ℝ)^(1/2:ℝ)

theorem sizeReal (hs : BOneSize active N σ) (hσ : 0<σ) :
    ∀ᶠ x : ℝ in atTop, ∀ i,
      x^(1/2-σ) ≤ scaleReal active N x i ∧ scaleReal active N x i ≤ x^(1/2:ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_nat_floor_atTop (α:=ℝ)).eventually hs] with x hx hd
  intro i
  by_cases hi : atLabel active x i
  · rw [scaleReal,ite_eq_left hi]
    exact Eq.mp (congrArg (fun t : ℝ => t^(1/2-σ) ≤ N ⌊x⌋₊ i ∧
      N ⌊x⌋₊ i ≤ t^(1/2:ℝ)) hi.1.symm) (hd i hi.2)
  rw [scaleReal,ite_eq_right hi,Real.sqrt_eq_rpow]
  exact ⟨Real.rpow_le_rpow_of_exponent_le hx (by linarith),le_rfl⟩

theorem eitherReal (u : EitherEighth active M N α β c C W k s) :
    ∀ᶠ x : ℝ in atTop, ∀ i,
      validEighth x (scaleReal active M x i) (scaleReal active N x i) c C W k
        (coeffReal active α x i) (coeffReal active β x i) := by
  rcases u with u|v
  · exact validReal u
  filter_upwards [validReal v] with x hv
  intro i
  obtain ⟨hl,hu,hn,hm,hβ,hα⟩ := hv i
  rw [mul_comm] at hl hu
  exact ⟨hl,hu,hm,hn,hα,hβ⟩

set_option maxHeartbeats 1600000 in
theorem dense_b1 (u : EitherEighth active M N α β c C W k s)
    (hs : BOneSize active N σ)
    (hω : 0<ω) (hδ : 0<δ) (hσ : 0<σ)
    (hI : 54*ω + 15*δ + 5*σ < 1) (hII : 68*ω + 14*δ < 1)
    (A : ℝ) (hA : 0<A) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → ∀ a : ℕ, a.Coprime (∏ p ∈ P, p) →
      (∑ q ∈ denseLevels x (1/2+2*ω) δ P,
        ‖fullDiscrepancy (finiteConvolution (α x i) (β x i)) q a‖) ≤
        K*x/(Real.log x)^A := by
  obtain ⟨X₀,hX⟩ := eventually_atTop.mp ((eventually_ge_atTop (Real.exp 1)).and
    ((eitherReal u).and (sizeReal hs hσ)))
  have hX₀ := (hX X₀ le_rfl).1
  let m := scaleReal active M
  let n := scaleReal active N
  let f := coeffReal active α
  let g := coeffReal active β
  have hsize : ∀ x : ℝ, X₀ ≤ x → ∀ i,
      x/C ≤ m x i*n x i ∧ m x i*n x i ≤ C*x ∧
      x^(1/2-σ) ≤ n x i ∧ n x i ≤ x^(1/2:ℝ) := by
    intro x hx i
    obtain ⟨hl,hr,_⟩ := (hX x hx).2.1 i
    exact ⟨hl,hr,(hX x hx).2.2 i⟩
  have hsup : ∀ x : ℝ, X₀ ≤ x → ∀ i,
      (∀ b ∈ (f x i).support, c*m x i ≤ (b:ℝ) ∧ (b:ℝ) ≤ C*m x i) ∧
      (∀ b ∈ (g x i).support, c*n x i ≤ (b:ℝ) ∧ (b:ℝ) ≤ C*n x i) := by
    intro x hx i
    obtain ⟨_,_,_,_,h₁,h₂⟩ := (hX x hx).2.1 i
    exact ⟨fun b hb => ⟨(h₁ b hb).1,(h₁ b hb).2.1⟩,
      fun b hb => ⟨(h₂ b hb).1,(h₂ b hb).2.1⟩⟩
  have hco : ∀ x : ℝ, X₀ ≤ x → ∀ i b,
      ‖f x i b‖ ≤ W*(b.divisors.card:ℝ)^k*(Real.log x)^k ∧
      ‖g x i b‖ ≤ W*(b.divisors.card:ℝ)^k*(Real.log x)^k := by
    intro x hx i b
    obtain ⟨_,_,_,_,h₁,h₂⟩ := (hX x hx).2.1 i
    have hx' := Real.one_le_exp_iff.mpr zero_le_one |>.trans (hX x hx).1
    exact ⟨global_bound u.bound hx' h₁ b,global_bound u.bound hx' h₂ b⟩
  have hh : ∃ K X : ℝ, 0<K ∧ X₀ ≤ X ∧ ∀ x : ℝ, X ≤ x → ∀ i,
      ∀ P : Finset ℕ, (∀ p ∈ P,p.Prime) → ∀ a : ℕ, a.Coprime (∏ p ∈ P,p) →
      (∑ q ∈ denseLevels x (1/2+2*ω) δ P,
        ‖fullDiscrepancy (finiteConvolution (f x i) (g x i)) q a‖) ≤
          K*x/(Real.log x)^A := by
    rcases u with v|v
    · refine sourceTypeI_II_lowerOrder_dense_uniform_log_saving 1 ω δ σ hω hδ hσ
        (.inl ⟨rfl,hI⟩) hII m n f g c C W X₀ k s v.lower v.upper v.bound hX₀
        hsize hsup hco ?_ A hA
      intro B hB
      obtain ⟨L,hL,hb⟩ := swReal v B hB
      obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_ge_atTop X₀).and hb)
      exact ⟨L,T,hL,(hT T le_rfl).1,fun x hx => (hT x hx).2⟩
    refine sourceTypeI_II_lowerOrder_dense_long_SW 1 ω δ σ hω hδ hσ
      (.inl ⟨rfl,hI⟩) hII m n f g c C W X₀ k s v.lower v.upper v.bound hX₀
      hsize hsup hco ?_ A hA
    intro B hB
    obtain ⟨L,hL,hb⟩ := swReal v B hB
    obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_ge_atTop X₀).and hb)
    exact ⟨L,T,hL,(hT T le_rfl).1,fun x hx => (hT x hx).2⟩
  obtain ⟨K,X,hK,_,h⟩ := hh
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop X)] with x hx
  intro i hi P hp a ha
  have ht := h x hx i P hp a ha
  unfold f g at ht
  rw [coeff_nat hi,coeff_nat hi] at ht
  exact ht

#print axioms sizeReal
#print axioms eitherReal
#print axioms dense_b1
end PrimeGap37.PreU

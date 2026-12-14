import Target168PeriodFrontZero

/-! target168_periodfront_opening.md §5. The original 186 logarithmic
saving in the continuous normalisation at the first zero frequency. -/
noncomputable section
open Finset PrimeGap186 Filter
open scoped SchwartzMap FourierTransform
namespace PrimeGap37.PeriodFront.Opening

theorem continuous_zero_saving
    (A E κ ε K B η : ℝ) (k : ℕ) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (sm : Finset ℕ) (w : ℕ → ℝ) (S : Finset (ℕ × ℕ))
        (β : ℕ →₀ ℂ) (z : ℕ × ℕ → ℂ) (N R Q a b₁ b₂ : ℕ) (M : ℝ) (ψ : 𝓢(ℝ,ℂ)),
        0 < N → 0 < R → 0 < Q → 0 < M → 0 < ∑ m ∈ sm, w m →
        β.support ⊆ Icc 1 N →
        (∀ n ∈ β.support, ‖β n‖ ≤ B * ((Nat.divisors n).card:ℝ)^k * (Real.log x)^E) →
        (∀ p ∈ S, ‖z p‖ ≤ 1) →
        (∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ Q ∧ R ≤ p.2 ∧ p.2 ≤ 2*R ∧ p.1.Coprime p.2) →
        (∀ p ∈ S, (a*b₁*b₂).Coprime (p.1*p.2)) →
        (∀ p ∈ S, ∀ t : ℕ, t.Prime → t ∣ p.1 →
          Real.exp ((Real.log x)^(1/3:ℝ)) < (t:ℝ)) →
        (N:ℝ) ≤ x^κ → (Q:ℝ) ≤ x^κ → (R:ℝ) ≤ K*x^(-2*ε)*(N:ℝ) →
        ‖contrast (away S β z M ψ a 0) b₁ b₂‖ ≤
          η * (M*‖(𝓕 ψ) 0‖*(N:ℝ)^2/(R:ℝ)) * (Real.log x)^(-A) := by
  filter_upwards [noncoprimeOffDiagonalZeroMode_four_sign_uniform_log_saving
    A E κ ε K B η k hκ hε hK hB hη] with x h
  intro sm w S β z N R Q a b₁ b₂ M ψ hn hr hq hm hw hb hb' hz hs hu hp hn' hq' hr'
  have hrel := off_diagonal_scale sm w M ψ β z (fun p hmem =>
    ⟨(hs p hmem).1,hr.trans_le (hs p hmem).2.2.1,(hs p hmem).2.2.2.2⟩) hu
  have he := congrArg norm hrel
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw,abs_of_pos hm] at he
  have h0 := h sm w S β z N R Q a b₁ b₂ hn hr hq hb hb' hz hs hu hp hn' hq' hr'
  rw [abs_of_pos hw] at h0
  apply (mul_le_mul_iff_right₀ hw).mp
  rw [he]
  exact (mul_le_mul_of_nonneg_left h0 (mul_nonneg hm.le (norm_nonneg _))).trans_eq (by ring)

theorem tiny_to_rough {x : ℝ} (hx : 1 < Real.log x)
    {p : ℕ} (hp : Real.exp (Real.sqrt (Real.log x)) ≤ (p:ℝ)) :
    Real.exp ((Real.log x)^(1/3:ℝ)) < (p:ℝ) := by
  refine lt_of_lt_of_le (Real.exp_lt_exp.mpr ?_) hp
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_lt_rpow_of_exponent_lt hx (by norm_num)

#print axioms continuous_zero_saving
#print axioms tiny_to_rough
#print axioms PrimeGap186.noncoprimeOffDiagonalZeroMode_norm_le
#print axioms PrimeGap186.noncoprimeOffDiagonalZeroMode_four_sign_uniform_log_saving
end PrimeGap37.PeriodFront.Opening

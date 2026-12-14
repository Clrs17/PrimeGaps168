import Target168PeriodFrontFourSides

/-! target168_periodfront_opening.md §5.
The off-diagonal continuous h = 0 mode and the precise 186 Fourier coefficient.
No replacement of the discrete mass by a continuous integral. -/
noncomputable section
open Finset PrimeGap186 Filter
open scoped SchwartzMap FourierTransform

namespace PrimeGap37.PeriodFront.Opening

def away (S : Finset (ℕ × ℕ)) (β : ℕ →₀ ℂ) (z : ℕ × ℕ → ℂ)
    (M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a : ℕ) (h : ℤ) (b₁ b₂ : ℕ) : ℂ :=
  ∑ r ∈ S.image Prod.snd,
    ∑ p₁ ∈ S.filter (fun p => p.2 = r), ∑ p₂ ∈ S.filter (fun p => p.2 = r),
      z p₁ * star (z p₂) *
        ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support.filter (fun n₂ => n₁ ≠ n₂),
          β n₁ * star (β n₂) * firstWave M ψ a b₁ b₂ h p₁.1 p₂.1 r n₁ n₂

variable {q₁ q₂ r a b₁ b₂ : ℕ} {S : Finset (ℕ × ℕ)}

theorem first_zero_scale [NeZero q₁] [NeZero q₂] [NeZero r]
    (sm : Finset ℕ) (w : ℕ → ℝ) (M : ℝ) (ψ : 𝓢(ℝ,ℂ))
    (h₁ : q₁.Coprime r) (h₂ : q₂.Coprime r) (ha : a.Coprime r)
    (hb : b₁.Coprime q₁) (hb' : b₂.Coprime q₂) (n₁ n₂ : ℕ) :
    ((∑ m ∈ sm, w m:ℝ):ℂ) * firstWave M ψ a b₁ b₂ 0 q₁ q₂ r n₁ n₂ =
    ((M:ℂ) * (𝓕 ψ) 0) * mixedFiberFourierCoefficient sm w q₁ q₂ r a b₁ b₂ n₁ n₂ 0 := by
  rw [firstWave_zero,(mixedFiberFourierCoefficient_zero_and_sum sm w q₁ q₂ r
    a b₁ b₂ n₁ n₂ h₁ h₂ ha hb hb').1,←Complex.ofReal_sum]
  by_cases hg : good q₁ q₂ r b₁ b₂ n₁ n₂
  · rw [ite_eq_left hg]
    unfold good at hg
    rw [ite_eq_left hg,Complex.ofReal_div,Complex.ofReal_natCast]
    ring
  · rw [ite_eq_right hg]
    unfold good at hg
    rw [ite_eq_right hg,mul_zero,mul_zero]

theorem away_zero_scale (sm : Finset ℕ) (w : ℕ → ℝ) (M : ℝ) (ψ : 𝓢(ℝ,ℂ))
    (hr : regular S a b₁ b₂) (β : ℕ →₀ ℂ) (z : ℕ × ℕ → ℂ) :
    ((∑ m ∈ sm, w m:ℝ):ℂ) * away S β z M ψ a 0 b₁ b₂ =
    ((M:ℂ) * (𝓕 ψ) 0) * offDiagonalZeroMode sm w S β z a b₁ b₂ := by
  unfold away offDiagonalZeroMode
  simp_rw [mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun p₁ hp₁ => sum_congr rfl fun p₂ hp₂ => ?_
  have ht (p : ℕ × ℕ) (hp : p ∈ S.filter (fun p => p.2 = r)) :
      0 < p.1 ∧ 0 < r ∧ p.1.Coprime r ∧ a.Coprime r ∧ b₁.Coprime p.1 ∧ b₂.Coprime p.1 := by
    rw [← (mem_filter.mp hp).2]
    exact hr p (mem_filter.mp hp).1
  obtain ⟨hq,hr',h₁,ha,hb,_⟩ := ht p₁ hp₁
  obtain ⟨hq',_,h₂,_,_,hb'⟩ := ht p₂ hp₂
  let : NeZero p₁.1 := ⟨hq.ne'⟩
  let : NeZero p₂.1 := ⟨hq'.ne'⟩
  let : NeZero r := ⟨hr'.ne'⟩
  refine sum_congr rfl fun n₁ _ => sum_congr rfl fun n₂ _ => ?_
  linear_combination (z p₁ * star (z p₂) * (β n₁ * star (β n₂))) *
    first_zero_scale sm w M ψ h₁ h₂ ha hb hb' n₁ n₂

theorem off_diagonal_scale (sm : Finset ℕ) (w : ℕ → ℝ) (M : ℝ) (ψ : 𝓢(ℝ,ℂ))
    (β : ℕ →₀ ℂ) (z : ℕ × ℕ → ℂ)
    (hS : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ p.1.Coprime p.2)
    (hu : ∀ p ∈ S, (a*b₁*b₂).Coprime (p.1*p.2)) :
    ((∑ m ∈ sm, w m:ℝ):ℂ) * contrast (away S β z M ψ a 0) b₁ b₂ =
    ((M:ℂ) * (𝓕 ψ) 0) * contrast (noncoprimeOffDiagonalZeroMode sm w S β z a) b₁ b₂ := by
  have hb : ∀ p ∈ S, b₁.Coprime p.1 := fun p hp =>
    (hu p hp).coprime_mul_right.coprime_mul_left.coprime_mul_right_right
  have hb' : ∀ p ∈ S, b₂.Coprime p.1 := fun p hp =>
    (hu p hp).coprime_mul_left.coprime_mul_right_right
  have he {i j : ℕ} (hi : ∀ p ∈ S, i.Coprime p.1) (hj : ∀ p ∈ S, j.Coprime p.1) :=
    away_zero_scale sm w M ψ (S:=S) (a:=a) (b₁:=i) (b₂:=j) (fun p hp =>
      ⟨(hS p hp).1,(hS p hp).2.1,(hS p hp).2.2,
        (hu p hp).coprime_mul_right.coprime_mul_right.coprime_mul_left_right,
        hi p hp,hj p hp⟩) β z
  unfold contrast
  rw [← offDiagonalZeroMode_four_sign_eq_noncoprime sm w S β z a b₁ b₂ hS hu,
      mul_add,mul_sub,mul_sub,he hb hb,he hb hb',he hb' hb,he hb' hb']
  ring

theorem weight_sum_pos {α : ℕ →₀ ℂ} {sm : Finset ℕ} {w : ℕ → ℝ}
    (hα : α.support.Nonempty) (hm : α.support ⊆ sm)
    (hw : ∀ m ∈ sm, 0 ≤ w m) (hw' : ∀ m ∈ α.support, 1 ≤ w m) :
    0 < ∑ m ∈ sm, w m := by
  obtain ⟨m,hm'⟩ := hα
  exact sum_pos' hw ⟨m,hm hm',lt_of_lt_of_le zero_lt_one (hw' m hm')⟩

#print axioms first_zero_scale
#print axioms away_zero_scale
#print axioms off_diagonal_scale
#print axioms weight_sum_pos
#print axioms PrimeGap186.mixedFiberFourierCoefficient_zero_and_sum
#print axioms PrimeGap186.offDiagonalZeroMode_four_sign_eq_noncoprime
end PrimeGap37.PeriodFront.Opening



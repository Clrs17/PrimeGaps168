import Target168PeriodFrontZero

/-! target168_periodfront_opening.md §6.
Zero displacement is the entire diagonal. Continuous h=0 is split only afterwards. -/
noncomputable section
open Finset PrimeGap186
open scoped SchwartzMap FourierTransform
namespace PrimeGap37.PeriodFront.Opening

def diagonal (sm : Finset ℕ) (w : ℕ → ℝ) (S : Finset (ℕ × ℕ)) (β : ℕ →₀ ℂ)
    (z : ℕ × ℕ → ℂ) (a b₁ b₂ : ℕ) : ℂ :=
  ∑ r ∈ S.image Prod.snd,
    ∑ p₁ ∈ S.filter (fun p => p.2 = r), ∑ p₂ ∈ S.filter (fun p => p.2 = r),
      z p₁ * star (z p₂) *
        ∑ n ∈ β.support, β n * star (β n) *
          (mixedFiberMass sm w p₁.1 p₂.1 r a b₁ b₂ n n:ℂ)

variable {S : Finset (ℕ × ℕ)} {sm : Finset ℕ} {w : ℕ → ℝ}
  {M : ℝ} {ψ : 𝓢(ℝ,ℂ)} {a b₁ b₂ : ℕ}

theorem off_sum (hM : 0<M) (hc : HasCompactSupport ψ) (hs : sampled sm w M ψ)
    (hr : regular S a b₁ b₂) (β : ℕ →₀ ℂ) (z : ℕ × ℕ → ℂ) :
    HasSum (fun h => away S β z M ψ a h b₁ b₂)
      (mixedCorrelation sm w S β z a b₁ b₂ - diagonal sm w S β z a b₁ b₂) := by
  unfold away mixedCorrelation diagonal
  simp only [← sum_sub_distrib,← mul_sub]
  refine hasSum_sum fun r _ => hasSum_sum fun p₁ hp₁ => hasSum_sum fun p₂ hp₂ => ?_
  have ht (p : ℕ × ℕ) (hp : p ∈ S.filter (fun p => p.2 = r)) :
      0 < p.1 ∧ 0 < r ∧ p.1.Coprime r ∧ a.Coprime r ∧ b₁.Coprime p.1 ∧ b₂.Coprime p.1 := by
    rw [← (mem_filter.mp hp).2]
    exact hr p (mem_filter.mp hp).1
  obtain ⟨hq,hr',h₁,ha,hb,_⟩ := ht p₁ hp₁
  obtain ⟨hq',_,h₂,_,_,hb'⟩ := ht p₂ hp₂
  let : NeZero p₁.1 := ⟨hq.ne'⟩
  let : NeZero p₂.1 := ⟨hq'.ne'⟩
  let : NeZero r := ⟨hr'.ne'⟩
  refine HasSum.mul_left _ (hasSum_sum fun n₁ hn₁ => ?_)
  have hfilter : β.support.filter (fun n₂ => n₁ ≠ n₂) = β.support.erase n₁ := by
    ext k
    simp only [mem_filter,mem_erase,ne_comm,and_comm]
  rw [hfilter,← sum_erase_eq_sub hn₁]
  exact hasSum_sum fun n₂ _ => (firstWave_sum hM hc hs h₁ h₂ ha hb hb' n₁ n₂).mul_left _

theorem signed_split {G b : ℕ} (hG : 0<G) (ha : a.Coprime G) (hb : b.Coprime G)
    (hS : ∀ p ∈ S, p.1.Coprime p.2 ∧ p.1*p.2 ∣ G)
    (hM : 0<M) (hc : HasCompactSupport ψ) (hs : sampled sm w M ψ)
    (β : ℕ →₀ ℂ) (z : ℕ × ℕ → ℂ) :
    contrast (mixedCorrelation sm w S β z a) a b =
      contrast (diagonal sm w S β z a) a b +
      contrast (away S β z M ψ a 0) a b +
      ∑' h : ℤ, if h=0 then 0 else contrast (away S β z M ψ a h) a b := by
  have ht {i j : ℕ} (hi : i.Coprime G) (hj : j.Coprime G) :=
    off_sum hM hc hs (regular_of_unit hG ha hi hj hS) β z
  have hu := (((ht ha ha).sub (ht ha hb)).sub (ht hb ha)).add (ht hb hb)
  have he : (∑' h, contrast (away S β z M ψ a h) a b) =
      contrast (mixedCorrelation sm w S β z a) a b -
      contrast (diagonal sm w S β z a) a b := by
    refine hu.tsum_eq.trans ?_
    unfold contrast
    ring
  have hsum : Summable (fun h => contrast (away S β z M ψ a h) a b) := hu.summable
  rw [add_assoc,← hsum.tsum_eq_add_tsum_ite 0,he]
  ring

theorem diagonal_price (d : ℕ) (ρ : ℝ) (hρ : 0<ρ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Finset (ℕ × ℕ)) (sm : Finset ℕ) (w : ℕ → ℝ) (β : ℕ →₀ ℂ)
        (z : ℕ × ℕ → ℂ) (M N U V : ℕ) (B W : ℝ),
        0 ≤ B → 0 ≤ W →
        sm ⊆ Icc 1 M → β.support ⊆ Icc 1 N →
        (∀ n ∈ β.support, ‖β n‖ ≤ B * (n.divisors.card:ℝ)^d) →
        (∀ m ∈ sm, |w m| ≤ W) → (∀ p ∈ S, ‖z p‖ ≤ 1) →
        (∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ U ∧ 1 ≤ p.2 ∧ p.2 ≤ V) →
        (∀ p ∈ S, p.1.Coprime p.2) →
        ∀ a b₁ b₂ : ℕ, ‖diagonal sm w S β z a b₁ b₂‖ ≤
          C * B^2 * W * ((M*N:ℕ):ℝ)^ρ *
            (((M*N:ℕ):ℝ) * (1+Real.log V) * (1+Real.log U)^2 * (2+Real.log U) +
              (V:ℝ) * (U:ℝ)^2) := by
  obtain ⟨C,hC,hs⟩ := mixedFiberMass_diagonal_family_subpower_majorant d ρ hρ
  refine ⟨C,hC,?_⟩
  intro S sm w β z M N U V B W hB hW hm hn hb hw hz hs' hcop a b₁ b₂
  refine le_trans ?_ (hs S sm w β z M N U V B W hB hW hm hn hb hw hz hs' hcop a b₁ b₂)
  unfold diagonal
  exact norm_sum_le_of_le _ fun _ _ => norm_sum_le_of_le _ fun _ _ => norm_sum_le _ _

#print axioms off_sum
#print axioms signed_split
#print axioms diagonal_price
#print axioms PrimeGap186.mixedFiberMass_diagonal_family_subpower_majorant
end PrimeGap37.PeriodFront.Opening


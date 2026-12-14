import Target168PeriodFrontPhysical

/-! target168_periodfront_window.md §§8, 14–15. The only remaining analytic
input is the normalized rank-four bound at primes at least five. -/
noncomputable section
open Finset PrimeGap182Audit
open PrimeGap37.PeriodFront PrimeGap37.PeriodFront.Window
open scoped SchwartzMap Matrix.Norms.L2Operator
namespace PrimeGap37.ExtW4

/-- Eight unit exponential summands give the rank-four bound at p = 3. -/
theorem rank_four_three : IncidenceRankFourBound 3 := by
  intro c _
  have hc : Fintype.card (ZMod 3)ˣ = 2 := by rw [Fintype.card_units,ZMod.card]
  have hu (r : ℝ) (f : (ZMod 3)ˣ → ℂ) (hf : ∀ u, ‖f u‖≤r) :
      ‖∑ u, f u‖≤2*r := by
    refine (norm_sum_le _ _).trans ?_
    simpa [hc,nsmul_eq_mul] using
      (sum_le_sum (s:=univ) (g:=fun _ => r) (fun u _ => hf u))
  have hs : 1≤Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
  refine le_trans (b:=8) ?_ (by norm_num;linarith)
  unfold incidenceKloosterman4Raw
  refine (hu 4 _ ?_).trans (by norm_num)
  intro u
  refine (hu 2 _ ?_).trans (by norm_num)
  intro v
  refine (hu 1 _ ?_).trans (by norm_num)
  intro w
  rw [ZMod.stdAddChar_apply,Circle.norm_coe]

theorem all_rank_four_of_odd_normalized
    (hK : ∀ p : ℕ, ∀ [Fact p.Prime], 3≤p →
      ∀ c : ZMod p, c≠0 → ‖normalized_four c‖≤4) :
    AllIncidenceRankFourBounds := by
  exact all_rank_four_iff.mpr hK

theorem all_rank_four_of_five_normalized
    (hK : ∀ p : ℕ, ∀ [Fact p.Prime], 5≤p →
      ∀ c : ZMod p, c≠0 → ‖normalized_four c‖≤4) :
    AllIncidenceRankFourBounds := by
  apply all_rank_four_of_odd_normalized
  intro p _ hp c hc
  by_cases h3 : p=3
  · subst p
    exact (rank_four_normalization c hc).mpr (rank_four_three c hc)
  have hp4 : p≠4 := by
    intro h
    subst p
    have hbad : Nat.Prime 4 := Fact.out
    norm_num at hbad
  exact hK p (by omega) c hc

theorem squarefree_product_bound_of_five_normalized
    (hK : ∀ p : ℕ, ∀ [Fact p.Prime], 5≤p →
      ∀ c : ZMod p, c≠0 → ‖normalized_four c‖≤4)
    {q : ℕ} [NeZero q] (hq : Squarefree q) (A t : ZMod q)
    (hA : IsUnit A) (ht : IsUnit t) (h ν : ℤ) :
    ‖incidenceModeMod A (t * (h : ZMod q), t * (ν : ZMod q))‖ ≤
      ∏ p ∈ q.primeFactors, incidencePrimeFactorBound p h ν := by
  exact incidenceModeMod_squarefree_product_bound
    (all_rank_four_of_five_normalized hK) hq A t hA ht h ν

theorem squarefree_norm_le_of_five_normalized
    (hK : ∀ p : ℕ, ∀ [Fact p.Prime], 5≤p →
      ∀ c : ZMod p, c≠0 → ‖normalized_four c‖≤4)
    {q : ℕ} [NeZero q] (hq : Squarefree q) (A : ZMod q) (hA : IsUnit A)
    (h ν : ℤ) :
    ‖incidenceModeMod A ((h : ZMod q), (ν : ZMod q))‖ ≤
      (8 : ℝ) ^ q.primeFactors.card * (q : ℝ) * Real.sqrt (q : ℝ) *
        Real.sqrt (Nat.gcd q (Int.gcd h ν) : ℝ) := by
  exact incidenceModeMod_squarefree_norm_le
    (all_rank_four_of_five_normalized hK) hq A hA h ν

/-- Direct instantiation of the actual complete physical window. -/
theorem physical_window_of_five_normalized
    (hK : ∀ p : ℕ, ∀ [Fact p.Prime], 5≤p →
      ∀ c : ZMod p, c≠0 → ‖normalized_four c‖≤4)
    (ε : ℝ) (hε : 0<ε) :
    ∃ C₀ : ℝ, 0<C₀ ∧ ∀ M : ℕ, ∀ [NeZero M], Squarefree M →
      ∀ d₀ c e E : ℕ, ∀ [NeZero (c*e)], 0<E → e∣E →
      ∀ n₀ : ZMod (c*e), ∀ A ρ : Points, ∀ D X : ℝ, 0<D → 0<X → 2*X<M →
      ∀ U : Finset ℕ, (∀ d ∈ U, Squarefree (E*(M*d)) ∧ c.Coprime (E*(M*d)) ∧
        d ≡ d₀ [MOD c*e] ∧ D≤d ∧ (d:ℝ)≤2*D) →
      (∀ d ∈ U, ∀ p ∈ (M*d).primeFactors, IsUnit (A p)) →
      ∀ a b H K : ℕ, a.Coprime b → 0<b → ((a:ℝ)+b)*H*K≤E*X →
      ∀ F : Finset Triple, (∀ t ∈ F, freq_box a b H K t) →
      ∀ v : Triple → ℂ, ∀ V : ℝ, 0≤V → (∀ t ∈ F, ‖v t‖≤V) →
      ∀ B : ℝ, ∀ m : (∀ d, ZMod d → ℂ), (∀ d ∈ U, ∀ t, ‖m d t‖≤B) →
      ∀ ψ χ : 𝓢(ℝ,ℂ), ∀ r s k : ℝ,
      ‖complete_profile M c e E n₀ A ρ U a b F v m D ψ χ r s k‖^2 ≤
        (5*(cap ψ χ)^3/2)^2 * C₀ * (M:ℝ)^ε * D^2 * B^2 *
        (D+X*Real.sqrt M/D+Real.sqrt M) * ((V*((2*H/b+1:ℕ):ℝ))^2*X) := by
  exact physical_window (all_rank_four_of_five_normalized hK) ε hε

#print axioms rank_four_three
#print axioms all_rank_four_of_odd_normalized
#print axioms all_rank_four_of_five_normalized
#print axioms squarefree_product_bound_of_five_normalized
#print axioms squarefree_norm_le_of_five_normalized
#print axioms physical_window_of_five_normalized

end PrimeGap37.ExtW4

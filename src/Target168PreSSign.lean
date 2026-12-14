import Target168PreSLabel

/-! Bilinear §§5–6. On the actual squarefree joint period the subsets
in Outer.short_split are exactly the divisors e with coefficient μ(e).
The first and second owner and all local shifts are kept unchanged. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreS
open ExtG PeriodFront PeriodFront.Outer PeriodFront.Bilinear PeriodFront.Window
open PeriodFront.Opening

theorem mask_sign {e : ℕ} (he : Squarefree e) :
    (ArithmeticFunction.moebius e : ℂ) = (-1:ℂ)^e.primeFactors.card := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree he,ArithmeticFunction.cardFactors_apply,
    Nat.primeFactors,List.toFinset_card_of_nodup he.nodup_primeFactorsList]
  norm_cast

theorem masks_to_divisors {E : ℕ} (hE : Squarefree E)
    (c b M d : ℕ) (A ρ : Points) (B : ℤ) (N C : ℝ) (φ : ℝ → ℝ) :
    (∑ T ∈ E.primeFactors.powerset, (-1:ℂ)^T.card * lineSum c b M d E A ρ B T N C φ) =
    ∑ e ∈ E.divisors, (ArithmeticFunction.moebius e:ℂ) *
      lineSum c b M d E A ρ B e.primeFactors N C φ := by
  have hp {T : Finset ℕ} (h : T ∈ E.primeFactors.powerset) :
      (lineMod T).primeFactors = T :=
    Nat.primeFactors_prod (fun _ ht => Nat.prime_of_mem_primeFactors (mem_powerset.mp h ht))
  refine sum_bij (fun T _ => lineMod T) ?_ ?_ ?_ ?_
  · exact fun T h => Nat.mem_divisors.mpr ⟨Window.line_divisor hE h,hE.ne_zero⟩
  · intro T hT F hF h
    exact (hp hT).symm.trans ((congrArg Nat.primeFactors h).trans (hp hF))
  · intro e he
    have hed := (Nat.mem_divisors.mp he).1
    exact ⟨e.primeFactors,mem_powerset.mpr (Nat.primeFactors_mono hed hE.ne_zero),
      Nat.prod_primeFactors_of_squarefree (hE.squarefree_of_dvd hed)⟩
  · intro T ht
    rw [mask_sign (hE.squarefree_of_dvd (Window.line_divisor hE ht)),hp ht]

variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ} {G : ℕ}
    {dual : Bool} {o : Outer.Label} {a : Assigned p S V G dual o} {χ : Palette G}
    {r₀ s₁ s₂ w w' E₁ E₂ d : ℕ}

theorem AtRow.signed [NeZero o.1] (u : AtRow a χ r₀ s₁ s₂ w w' E₁ d)
    (hdiv : E₂ ∣ lzero r₀ s₁ s₂ w w') (α i j : ℕ) (ℓ k k' : ℤ)
    (hB : ((E₁*E₂:ℕ):ℤ) ∣ detPair dual V u.t u.t' k k')
    (C : ℝ) (φ : ℝ → ℝ) :
    let M := groupM r₀ s₁ s₂ w w' E₂
    let y := (r₀*(E₁*d),s₁,s₂)
    let B := detPair dual V u.t u.t' k k'
    let A := localRoot (owner₁ u.t u.t') (owner₂ u.t u.t') α i j
    let ρ := localShift (owner₂ u.t u.t') (r₀*E₁) ℓ
    shortSum dual V o y u.t u.t' p.N C φ α i j ℓ k k' =
      ∑ b ∈ lines o.1 y.1 i j ℓ, face o.1 ((E₁*E₂)*(M*d):ℕ) y.1 b i j ℓ B *
        ∑ e ∈ (E₁*E₂).divisors, (ArithmeticFunction.moebius e:ℂ) *
          lineSum o.1 b M d (E₁*E₂) A ρ B e.primeFactors p.N C φ := by
  intro M y B A ρ
  have hs := (u.valid hdiv).1
  have hr : d*(r₀*E₁) = y.1 := by dsimp only [y]; ring
  rw [short_split hr (u.period hdiv) (Nat.coprime_of_squarefree_mul hs) hB]
  exact sum_congr rfl fun b _ => congrArg (fun z => face o.1 ((E₁*E₂)*(M*d):ℕ) y.1 b i j ℓ B * z)
    (masks_to_divisors hs.of_mul_left o.1 b M d A ρ B p.N C φ)

#print axioms mask_sign
#print axioms masks_to_divisors
#print axioms AtRow.signed
end PrimeGap37.PreS
end

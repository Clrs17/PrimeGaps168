import Target168PeriodFrontOuterRows

/-! target168_periodfront_outer.md §14. Exact summation with all four
unit comparisons, after pulling out the common colour average. -/
noncomputable section
open Finset
open scoped SchwartzMap Classical
namespace PrimeGap37.PeriodFront.Outer
open Opening

variable {G : ℕ} {S : Finset Member} {R U : ℝ} {β : ℕ →₀ ℂ}

theorem average_front (S : Finset Member) (G : ℕ)
    (dual : Bool) (V : Member → ℕ) (β : ℕ →₀ ℂ) (z : Member → ℂ)
    (A M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a i j : ℕ) (ℓ : ℤ) :
    (∑ χ : Palette G, ∑ d ∈ (entries S).image (outside dual V),
       front S χ dual V d β z A M ψ a i j ℓ) =
      (2:ℂ)^G.primeFactors.card * ∑ t ∈ entries S, moved G β z A M ψ a i j t ℓ := by
  simp_rw [panels_eq]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun t _ => by rw [←sum_mul,sum_colour]

theorem packet_front (hG : 0<G) (hg : ∀ p ∈ S, p.1*p.2∣G)
    (hR : 0<R) (hbox : ∀ p ∈ S, R≤(p.2:ℝ)) (hβ : ∀ n ∈ β.support, (n:ℝ)≤U)
    (dual : Bool) (V : Member → ℕ) (z : Member → ℂ)
    (A M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a i j : ℕ) :
    (2:ℂ)^G.primeFactors.card * packet S β z (band A M ψ a i j) =
      ∑ ℓ ∈ offsets (U/R), ∑ χ : Palette G, ∑ d ∈ (entries S).image (outside dual V),
        front S χ dual V d β z A M ψ a i j ℓ := by
  rw [band_entries hG hg hR hbox hβ,mul_sum]
  exact sum_congr rfl fun ℓ _ => (average_front S G dual V β z A M ψ a i j ℓ).symm

theorem band_front (hG : 0<G) (hg : ∀ p ∈ S, p.1*p.2∣G)
    (hR : 0<R) (hbox : ∀ p ∈ S, R≤(p.2:ℝ)) (hβ : ∀ n ∈ β.support, (n:ℝ)≤U)
    (dual : Bool) (V : Member → ℕ) (z : Member → ℂ)
    (A M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a b : ℕ) :
    (2:ℂ)^G.primeFactors.card * bandHigh S β z A M ψ a b =
      ∑ ℓ ∈ offsets (U/R), ∑ χ : Palette G, ∑ d ∈ (entries S).image (outside dual V),
        contrast (fun i j => front S χ dual V d β z A M ψ a i j ℓ) a b := by
  simp only [bandHigh,contrast,mul_add,mul_sub,
    packet_front hG hg hR hbox hβ dual V,sum_add_distrib,sum_sub_distrib]

#print axioms average_front
#print axioms packet_front
#print axioms band_front
end PrimeGap37.PeriodFront.Outer

import Target168PeriodFrontOuterSum

/-! target168_periodfront_outer.md §14. Actual second positive square.
The extension in the original short variable is performed only after
squaring the entire sum over the movable product and its frequencies. -/
noncomputable section
open Finset
open scoped SchwartzMap Classical
namespace PrimeGap37.PeriodFront.Outer
open Opening

def leftEnergy (S : Finset Member) {G : ℕ} (χ : Palette G)
    (dual : Bool) (V : Member → ℕ) (d : Label) (β : ℕ →₀ ℂ) (i j : ℕ) (ℓ : ℤ) :=
  ∑ y ∈ rows S χ dual V d, ∑ n ∈ β.support, ‖vector β d y i j n ℓ‖^2

def rightEnergy (S : Finset Member) {G : ℕ} (χ : Palette G)
    (dual : Bool) (V : Member → ℕ) (d : Label) (z : Member → ℂ)
    (A M N C : ℝ) (ψ : 𝓢(ℝ,ℂ)) (φ : ℝ → ℝ) (a i j : ℕ) (ℓ : ℤ) :=
  ∑ y ∈ rows S χ dual V d, ∑ n ∈ Icc 1 (top C N),
    φ (n/N) * ‖signal S χ dual V d y z A M ψ a i j n ℓ‖^2

variable {G : ℕ} {S : Finset Member} {c C W x N : ℝ} {β : ℕ →₀ ℂ} {k : ℕ}

theorem second_square (χ : Palette G) (dual : Bool) (V : Member → ℕ)
    (d : Label) (z : Member → ℂ) (A M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (φ : ℝ → ℝ) (a i j : ℕ) (ℓ : ℤ)
    (hc : 0<c) (hn : 0<N) (hβ : supported x N c C W k β)
    (hφ : ∀ t, 0≤φ t) (ho : ∀ t ∈ Set.Icc c C, φ t=1) :
    ‖front S χ dual V d β z A M ψ a i j ℓ‖^2 ≤
      leftEnergy S χ dual V d β i j ℓ * rightEnergy S χ dual V d z A M N C ψ φ a i j ℓ := by
  let Y := rows S χ dual V d
  let T := Y ×ˢ β.support
  let F (u : Label × ℕ) := vector β d u.1 i j u.2 ℓ
  let H (u : Label × ℕ) := signal S χ dual V d u.1 z A M ψ a i j u.2 ℓ
  have he : front S χ dual V d β z A M ψ a i j ℓ = ∑ u ∈ T, F u * H u := by
    rw [show T=Y ×ˢ β.support from rfl,sum_product]
    rfl
  have hl : (∑ u ∈ T, ‖F u‖^2) = leftEnergy S χ dual V d β i j ℓ := by
    rw [show T=Y ×ˢ β.support from rfl,sum_product]
    rfl
  have hr : (∑ u ∈ T, ‖H u‖^2) ≤ rightEnergy S χ dual V d z A M N C ψ φ a i j ℓ := by
    rw [show T=Y ×ˢ β.support from rfl,sum_product,rightEnergy]
    refine sum_le_sum fun y _ => ?_
    refine le_trans (b:=∑ n ∈ β.support, φ (n/N)*‖H (y,n)‖^2) ?_ ?_
    · refine sum_le_sum fun n h => ?_
      have hb := hβ n h
      rw [ho _ ⟨(le_div_iff₀ hn).mpr hb.1,(div_le_iff₀ hn).mpr hb.2.1⟩,one_mul]
    · exact sum_le_sum_of_subset_of_nonneg (top_support hc hn hβ)
        (fun n _ _ => mul_nonneg (hφ _) (sq_nonneg _))
  rw [he,←hl]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le T _) 2).trans ?_
  simp only [norm_mul]
  exact (sum_mul_sq_le_sq_mul_sq T (fun u => ‖F u‖) (fun u => ‖H u‖)).trans
    (mul_le_mul_of_nonneg_left hr (sum_nonneg (fun _ _ => sq_nonneg _)))

#print axioms second_square
end PrimeGap37.PeriodFront.Outer

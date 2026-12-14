import Target168PeriodFrontZero

/-! target168_periodfront_opening.md §8.
The real cutoff of the long variable, sampled on its original interval. -/
noncomputable section
open Finset
open scoped SchwartzMap
namespace PrimeGap37.PeriodFront.Opening

def longSupport (M T : ℝ) := Icc (1:ℕ) ⌊T*M⌋₊
def longWeight (M : ℝ) (φ : ℝ → ℝ) (m : ℕ) := φ (m/M)

variable {M c T : ℝ} {φ : ℝ → ℝ} {ψ : 𝓢(ℝ,ℂ)} {α : ℕ →₀ ℂ}

theorem long_mem (hM : 0<M) (hc : 0<c)
    (hφ : Function.support φ ⊆ Set.Icc c T) (j : ℤ) (hj : φ ((j:ℝ)/M) ≠ 0) :
    0≤j ∧ j.toNat ∈ longSupport M T := by
  obtain ⟨hl,hu⟩ := hφ (show (j:ℝ)/M ∈ Function.support φ from hj)
  have hpos : (0:ℝ)<j := (mul_pos hc hM).trans_le ((le_div_iff₀ hM).mp hl)
  have hpos' : 0<j := by exact_mod_cast hpos
  refine ⟨hpos'.le,mem_Icc.mpr ⟨by omega,Nat.le_floor ?_⟩⟩
  have he : (j.toNat:ℝ)=(j:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hpos'.le
  rw [he]
  exact (div_le_iff₀ hM).mp hu

theorem long_sample (hM : 0<M) (hc : 0<c)
    (hφ : Function.support φ ⊆ Set.Icc c T)
    (he : ∀ t, ψ t=(φ t:ℂ)) :
    sampled (longSupport M T) (longWeight M φ) M ψ := by
  intro j
  rw [he]
  split
  next h =>
    have hj : (j.toNat:ℝ)=(j:ℝ) := by exact_mod_cast Int.toNat_of_nonneg h.1
    rw [longWeight,hj]
  next h =>
    have h0 : φ ((j:ℝ)/M)=0 := by
      by_contra ht
      exact h (long_mem hM hc hφ j ht)
    rw [h0,Complex.ofReal_zero]

theorem long_ready (hM : 0<M) (hc : 0<c)
    (hφ : Function.support φ ⊆ Set.Icc c T) (he : ∀ t, ψ t=(φ t:ℂ))
    (hn : ∀ t, 0 ≤ φ t) (hα : α.support.Nonempty)
    (ho : ∀ m ∈ α.support, φ (m/M) = 1) :
    sampled (longSupport M T) (longWeight M φ) M ψ ∧
    α.support ⊆ longSupport M T ∧
    (∀ m ∈ longSupport M T, 0 ≤ longWeight M φ m) ∧
    (∀ m ∈ α.support, 1 ≤ longWeight M φ m) ∧
    0 < ∑ m ∈ longSupport M T, longWeight M φ m := by
  have hs : α.support ⊆ longSupport M T := by
    intro m hm
    have h := long_mem hM hc hφ (m:ℤ) (by rw [Int.cast_natCast,ho m hm]; exact one_ne_zero)
    simpa only [Int.toNat_natCast] using h.2
  have h1 : ∀ m ∈ longSupport M T, 0 ≤ longWeight M φ m := fun m _ => hn _
  have h2 : ∀ m ∈ α.support, 1 ≤ longWeight M φ m := fun m hm => (ho m hm).ge
  exact ⟨long_sample hM hc hφ he,hs,h1,h2,weight_sum_pos hα hs h1 h2⟩

#print axioms long_mem
#print axioms long_sample
#print axioms long_ready
end PrimeGap37.PeriodFront.Opening

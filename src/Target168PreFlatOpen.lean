import Target168PreSectors
/-! The complete positive square is opened only after extending j.
Keep the short interval itself a set, with no multiplicity loss. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreFlat
open PreRows PreHit
variable {g e N p : ℕ}
set_option maxHeartbeats 1600000

def four (X Y : ℕ → ℕ → ℂ) (m n k : ℕ) :=
  star (X k m) * Y k m * star (star (X k n) * Y k n)

theorem open_complete (m : Fin N → ℕ) (hi : Function.Injective m)
    (γ : ℕ) (X Y : ℕ → ℕ → ℂ) :
    ((∑ k ∈ range γ, pair (X k ∘ m) (Y k ∘ m) : ℝ) : ℂ) =
      ∑ i ∈ univ.image m, ∑ j ∈ univ.image m, ∑ k ∈ range γ, four X Y i j k := by
  rw [Complex.ofReal_sum]
  conv_rhs => enter [2,i]; rw [sum_comm]
  rw [sum_comm (s:=univ.image m)]
  refine sum_congr rfl fun k _ => ?_
  rw [pair,Complex.ofReal_pow,← Complex.mul_conj']
  simp only [four,star_mul,star_star]
  simp only [sum_image hi.injOn, dotProduct,Pi.star_apply,Function.comp_apply,
    ← Finset.mul_sum,← Finset.sum_mul,Complex.star_def, map_sum,map_mul,starRingEnd_self_apply]
  exact congrArg (_ * ·) (sum_congr rfl fun x _ => mul_comm _ _)

theorem complete_price (m : Fin N → ℕ) (hi : Function.Injective m)
    (γ : ℕ) (X Y : ℕ → ℕ → ℂ) (z : ℤ) (B : ℝ)
    (hf : ∀ i ∈ univ.image m, ∀ j ∈ univ.image m,
      ‖∑ k ∈ range γ, four X Y i j k‖ ≤ B * cell γ z i j) :
    (∑ k ∈ range γ, pair (X k ∘ m) (Y k ∘ m)) ≤
      B * ∑ i ∈ univ.image m, ∑ j ∈ univ.image m, cell γ z i j := by
  refine le_trans (b:=‖((∑ k ∈ range γ, pair (X k ∘ m) (Y k ∘ m) : ℝ) : ℂ)‖)
    (by rw [Complex.norm_real,Real.norm_eq_abs]; exact le_abs_self _) ?_
  rw [open_complete m hi,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i h => ?_)
  rw [mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum (hf i h))

#print axioms open_complete
#print axioms complete_price

end PrimeGap37.PreFlat
end

import Target168PreWCube
import Target168ExtSixthMeanInterface
/-! 80:1668. Average of the retained blocks of a *fixed* primitive matrix
with respect to a cubed unit. The underlying cell can be empty. -/
open Finset Matrix
open scoped Classical
noncomputable section
namespace PrimeGap37.PreW
open ExtSixthMean
variable {d : ℕ} [NeZero d] {m n : Type*} [Fintype m] [Fintype n]
set_option maxHeartbeats 400000
abbrev Unit (d : ℕ) := (ZMod d)ˣ

theorem cube_average (hd : Squarefree d) (a : Unit d) (f : Unit d → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ t : Unit d, f (t^3*a) ≤ (3:ℝ)^d.primeFactors.card * ∑ b, f b := by
  have h : ∀ t : Unit d, f (t^3*a) = ∑ b : Unit d, if t^3 = b / a then f b else 0 := by
    intro t
    simp [eq_div_iff_mul_eq']
  simp_rw [h]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast cube_fiber_le d hd (b/a)) (hf b)

def cellTrace {α β : Type*} (B : Matrix m n ℂ) (ρ : m → α) (σ : n → β)
    (a : α) (b : β) : ℝ :=
  sixthTrace (ExtSixthMean.block B (univ.filter fun i => ρ i=a) (univ.filter fun j => σ j=b))

theorem matrix_average (hd : Squarefree d) (f : Unit d → Unit d → ℝ)
    (hf : ∀ a b, 0 ≤ f a b) :
    (∑ t : Unit d, ∑ a : Unit d, f a (t^3*a)) ≤
      (3:ℝ)^d.primeFactors.card * ∑ a : Unit d, ∑ b : Unit d, f a b := by
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun a _ => cube_average hd a (f a) (hf a)

theorem all_cells {α β : Type*} [Fintype α] [Fintype β]
    (B : Matrix m n ℂ) (ρ : m → α) (σ : n → β) :
    (∑ a : α, ∑ b : β, sixthTrace (ExtSixthMean.block B
      (univ.filter fun i => ρ i=a) (univ.filter fun j => σ j=b))) ≤ sixthTrace B := by
  have hp := pinching ρ σ B
  unfold Pinching at hp
  rw [Fintype.sum_prod_type] at hp
  exact hp

theorem block_average (hd : Squarefree d) (B : Matrix m n ℂ)
    (ρ : m → Unit d) (σ : n → Unit d) :
    (∑ t : Unit d, ∑ a : Unit d, cellTrace B ρ σ a (t^3*a)) / d.totient ≤
      (3:ℝ)^d.primeFactors.card/d.totient * sixthTrace B := by
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg d.totient)
  have hp := all_cells B ρ σ
  have h0 (a b : Unit d) : 0 ≤ cellTrace B ρ σ a b := sixthTrace_nonneg _
  have h1 := matrix_average hd (cellTrace B ρ σ) h0
  exact h1.trans (mul_le_mul_of_nonneg_left hp (by positivity))

#print axioms cube_average
#print axioms block_average
end PrimeGap37.PreW
end

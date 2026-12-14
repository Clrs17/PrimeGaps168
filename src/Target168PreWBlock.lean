import Target168PreWCube
/-! 80:1668. A mask with prescribed dilation is one union of matching
blocks, not a sum of all their norms. Identify the unique possible
intermediate residues in each entry of A* A A*. -/
open Finset Matrix
open scoped Classical
noncomputable section
namespace PrimeGap37.PreW
open ExtSixthMean
variable {m n α β : Type*} [Fintype m] [Fintype n] [Fintype α]
set_option maxHeartbeats 1800000

def retain (B : Matrix m n ℂ) (ρ : m → α) (σ : n → β) (t : α → β) :
    Matrix m n ℂ := fun i j => if σ j = t (ρ i) then B i j else 0

omit [Fintype α] in
theorem match_entry (B : Matrix m n ℂ) (ρ : m → α) (σ : n → β) (t : α → β)
    (ht : Function.Injective t) (i : n) (j : m) :
    let A := retain B ρ σ t
    let D := ExtSixthMean.block B (univ.filter fun x => ρ x = ρ j)
      (univ.filter fun y => σ y = t (ρ j))
    (Aᴴ * A * Aᴴ) i j = (Dᴴ * D * Dᴴ) i j := by
  dsimp only
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply,Matrix.mul_apply,sum_mul,sum_mul]
  refine sum_congr rfl fun l _ => ?_
  simp only [conjTranspose_apply,retain,ExtSixthMean.block,mem_filter,mem_univ,true_and]
  by_cases hk : σ k = t (ρ j)
  · by_cases hl : ρ l = ρ j
    · simp [hl,hk]
    · have h : σ k ≠ t (ρ l) := fun e => hl (ht (e.symm.trans hk))
      simp [hl,h]
  · simp [hk]

theorem match_le (B : Matrix m n ℂ) (ρ : m → α) (σ : n → β) (t : α → β)
    (ht : Function.Injective t) :
    sixthTrace (retain B ρ σ t) ≤
      ∑ a, sixthTrace (ExtSixthMean.block B (univ.filter fun i => ρ i=a)
        (univ.filter fun j => σ j=t a)) := by
  let D := fun a => ExtSixthMean.block B (univ.filter fun i => ρ i=a)
        (univ.filter fun j => σ j=t a)
  unfold sixthTrace
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext i
    rw [sum_comm]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  change ‖_‖ ^ 2 ≤ ∑ a, ‖((D a)ᴴ * D a * (D a)ᴴ) i j‖ ^ 2
  rw [match_entry B ρ σ t ht i j]
  exact single_le_sum (fun a _ => sq_nonneg ‖((D a)ᴴ * D a * (D a)ᴴ) i j‖) (mem_univ (ρ j))

#print axioms match_entry
#print axioms match_le
end PrimeGap37.PreW
end

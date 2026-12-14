import Target168PreWBlock
import Target168PreWProb
import Target168PreWFee
import Target168PreWSixth
/-! 80:1668. Pinching and the actual cubed-unit probability,
for any fixed primitive matrix on the original label sets. -/
open Finset Matrix
open scoped Classical
noncomputable section
namespace PrimeGap37.PreW
open ExtSixthMean
set_option maxHeartbeats 600000

theorem masked_average {d : ℕ} [NeZero d] (hd : Squarefree d)
    {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℂ) (ρ : m → Unit d) (σ : n → Unit d) :
    (∑ t : Unit d, sixthTrace (retain B ρ σ (fun a => t^3*a))) / d.totient ≤
      (3:ℝ)^d.primeFactors.card/d.totient * sixthTrace B := by
  refine le_trans ?_ (block_average hd B ρ σ)
  refine div_le_div_of_nonneg_right (sum_le_sum fun t _ => ?_) (Nat.cast_nonneg _)
  exact match_le B ρ σ (fun a => t^3*a) (mul_right_injective (t^3))

#print axioms masked_average
#print axioms pinching
#print axioms pinching_cost
#print axioms sixth_bound
#print axioms PreInterp.pointwise
end PrimeGap37.PreW
end

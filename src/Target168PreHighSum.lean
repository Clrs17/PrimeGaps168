import Target168PreHighCells
import Target168PreHighPoints
/-! The physical cells after linearisation. In particular an empty cell
costs zero, and the triangle inequality precedes no frequency aggregation
inside any one cell. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT PrePoisson
variable {X : ℕ} {H u s l m : ℝ} {Q : Finset ℕ+}

namespace Family
variable (G : Family X H u s l m Q)
def piece (a : ℕ) (ms : Finset ℕ+) (α : ℕ+ → ℂ) (x y z : FreeAxis)
    (t : Triple) (w : ℕ × ℕ) :=
  ∑ p ∈ G.slice x y z t w, summand Q a ms α x y z X p

theorem cell_sum (a : ℕ) (ms : Finset ℕ+) (α : ℕ+ → ℂ) (x y z : FreeAxis) :
    (∑ q ∈ Q, ExtH.tau q ^ 7 * ‖trueClass q a ms α x y z (trunc X)‖) =
      ‖∑ t ∈ G.keys x y z, ∑ w ∈ grid X, G.piece a ms α x y z t w‖ := by
  rw [sum_points]
  congr 1
  have h : ∀ p ∈ points X Q x y z, G.key p ∈ G.keys x y z :=
    fun p hp => mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_fiberwise_of_maps_to (show ∀ p ∈ (points X Q x y z).filter
    (fun p => G.key p = t), G.cell p ∈ grid X from fun p _ => G.cell_mem p)]
  rfl

theorem priced (a : ℕ) (ms : Finset ℕ+) (α : ℕ+ → ℂ) (x y z : FreeAxis)
    {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ t ∈ G.keys x y z, ∀ w ∈ grid X, (G.slice x y z t w).Nonempty →
      ‖G.piece a ms α x y z t w‖ ≤ B * fee t) :
    (∑ q ∈ Q, ExtH.tau q ^ 7 * ‖trueClass q a ms α x y z (trunc X)‖) ≤
    (grid X).card * B * ∑ t ∈ G.keys x y z, fee t := by
  rw [G.cell_sum,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
  rw [mul_assoc,← nsmul_eq_mul,← sum_const]
  refine (norm_sum_le _ _).trans (sum_le_sum fun w hw => ?_)
  by_cases h : (G.slice x y z t w).Nonempty
  · exact hb _ ht _ hw h
  rw [piece,not_nonempty_iff_eq_empty.mp h,sum_empty,norm_zero]
  unfold fee
  positivity

#print axioms cell_sum
#print axioms priced
end Family

end PrimeGap37.PreDiv
end


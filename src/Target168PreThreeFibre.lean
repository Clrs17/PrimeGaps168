import Target168PreThreeAlpha
import Target168PreThreeSize
import Target168PreFull
/-! Three original Möbius primesets and frozen scalar. Exactly one
fibre per actual short integer. Includes the original signed sum. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreThree
open PrePoisson
set_option maxHeartbeats 2000000
variable {X R i j k n : ℕ}

def shortLabels (D : Finset ShortTag) := positives (D.image shortN)

theorem mem_shortLabels (D : Finset ShortTag) (m : ℕ+) :
    m ∈ shortLabels D ↔ ∃ z ∈ D, shortN z = m.val := by
  rw [shortLabels,mem_positives,mem_image]

def cube (R i j k m n : ℕ) : ℝ :=
  ∑ u ∈ axisSet R i, ∑ v ∈ axisSet R j, ∑ w ∈ axisSet R k,
    if n = m*(u*v*w) then sample R i u * sample R j v * sample R k w else 0

def signedCube (R i j k : ℕ) (D : Finset ShortTag) (c : ℝ) (n : ℕ) : ℝ :=
  ∑ z ∈ D, c * sign3 z * cube R i j k (shortN z) n

theorem fibre_sum (D : Finset ShortTag) (c : ℝ) (hD : ∀ z ∈ D, 0 < shortN z) :
    signedCube R i j k D c n =
      ∑ m ∈ shortLabels D, (∑ z ∈ tagsAt D m.val, c * sign3 z) * cube R i j k m.val n := by
  let g := fun m => (∑ z ∈ tagsAt D m, c * sign3 z) * cube R i j k m n
  have hp : ∀ m ∈ D.image shortN, 0 < m := by
    intro m hm
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
    exact hD z hz
  refine Eq.trans ?_ (PrePoisson.sum_pos (D.image shortN) g hp)
  unfold signedCube
  rw [← sum_fiberwise_of_maps_to (show ∀ z ∈ D, shortN z ∈ D.image shortN from
    fun _ h => mem_image_of_mem _ h)]
  refine sum_congr rfl fun m _ => ?_
  dsimp only [g]
  rw [sum_mul]
  exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]

theorem as_ordered (hR : 1 ≤ R) (D : Finset ShortTag) (c : ℝ)
    (hD : ∀ z ∈ D, 0 < shortN z) :
    (signedCube R i j k D c n : ℂ) = ordered (shortLabels D) (shortAlpha D c)
      (realAxis hR i) (realAxis hR j) (realAxis hR k) n := by
  rw [fibre_sum D c hD,Complex.ofReal_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [cube, Complex.ofReal_mul, Complex.ofReal_sum, apply_ite Complex.ofReal,
    Complex.ofReal_zero, mul_sum, mul_ite, mul_zero, coeff, on_axis, shortAlpha]
  rfl

#print axioms mem_shortLabels
#print axioms fibre_sum
#print axioms as_ordered
end PrimeGap37.PreThree
end

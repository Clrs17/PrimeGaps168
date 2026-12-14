import Target168PreFlatTrace
import Target168PreFlatFour
/-! Rows §3. Removing all four scalar corrections costs ≤108 over
the entire prime field. The literature hypothesis sees only Kl₂. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreFlat
open PreRows PreHit PreRegular ExtW6
variable {g e N p : ℕ}
set_option maxHeartbeats 1600000

def FKM (B : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b r s m n : ZMod p),
    a ≠ 0 → b ≠ 0 → a*s ≠ b*r → m ≠ 0 → n ≠ 0 → n ≠ m →
    ‖∑ k : ZMod p, squareLocal (uncorrected p ((r+a*k)/m))
      (uncorrected p ((s+b*k)/m)) (uncorrected p ((r+a*k)/n))
      (uncorrected p ((s+b*k)/n))‖ ≤ B * Real.sqrt p

theorem delta_pair {A D : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ D) (x y X Y : ℂ)
    (hx : ‖x‖ ≤ A) (hy : ‖Y‖ ≤ A) (h : ‖x-X‖ ≤ D) (h' : ‖y-Y‖ ≤ D) :
    ‖star x*y-star X*Y‖ ≤ 2*A*D := by
  rw [show star x*y-star X*Y = star x*(y-Y)+star (x-X)*Y by rw [star_sub]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_star,norm_star]
  exact (add_le_add (mul_le_mul hx h' (norm_nonneg _) ha)
    (mul_le_mul h hy (norm_nonneg _) hd)).trans_eq (by ring)

theorem corrected_four [hp : Fact p.Prime] (hw : WeilTwo) (x y m n : ZMod p) :
    ‖squareLocal (corrAt p x m) (corrAt p y m) (corrAt p x n) (corrAt p y n) -
      squareLocal (uncorrected p (x/m)) (uncorrected p (y/m)) (uncorrected p (x/n))
        (uncorrected p (y/n))‖ ≤ 108/p := by
  have h (u v : ZMod p) : ‖uncorrected p (u/v)‖ ≤ 3 := by linarith [hw p hp.out (u/v)]
  have hp' : (0:ℝ) ≤ 1/p := by positivity
  have h1 (k : ZMod p) := delta_pair (by norm_num : (0:ℝ) ≤ 3) hp' _ _ _ _
    (column_cap hw x k) (h y k) (column_delta x k) (column_delta y k)
  unfold squareLocal
  rw [mul_comm (star (corrAt _ _ _)*_),mul_comm (star (uncorrected _ _)*_)]
  refine (delta_pair (by norm_num : (0:ℝ) ≤ 3*3) (show (0:ℝ) ≤ 2*3*(1/p) by positivity)
    _ _ _ _ ?_ ?_ (h1 n) (h1 m)).trans_eq (by ring)
  · rw [norm_mul,norm_star]
    exact mul_le_mul (column_cap hw x n) (column_cap hw y n) (norm_nonneg _) (by norm_num)
  · rw [norm_mul,norm_star]
    exact mul_le_mul (h x m) (h y m) (norm_nonneg _) (by norm_num)

#print axioms delta_pair
#print axioms corrected_four

end PrimeGap37.PreFlat
end


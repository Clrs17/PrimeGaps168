import Target168PreFlatSplit
import Target168PreFlatOpen
/-! The four columns on the actual residue line, CRT after the positive
square. Unique primes are independent of the complete variable. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreFlat
open PreRows PreHit PreRegular ExtW6
variable {g e N p : ℕ}
set_option maxHeartbeats 1600000

open PeriodFront.Window
theorem square_mul (x y z w X Y Z W : ℂ) :
    squareLocal (x*X) (y*Y) (z*Z) (w*W) =
      squareLocal x y z w * squareLocal X Y Z W := by
  simp only [squareLocal,star_mul]
  ring

theorem line_crt (a b : Sample g e) (J : Roots) (r s : ℤ) (m n : ℕ)
    (ha : Squarefree a.u.val) (hb : Squarefree b.u.val) :
    (∑ k ∈ range (gamma a b), four (run a b J r) (run b a J s) m n k) =
      fixedFour a b J r s m n *
        ∏ p ∈ (gamma a b).primeFactors, prime_transform p (lineFour a b J r s m n) 0 := by
  have hγ : Squarefree (gamma a b) := ha.squarefree_of_dvd (Nat.gcd_dvd_left _ _)
  rw [← raw_line hγ,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  change squareLocal _ _ _ _ = _
  rw [split_entry a b J r m k ha,split_entry b a J s m k hb,
    split_entry a b J r n k ha,split_entry b a J s n k hb,
    show gamma b a = gamma a b from Nat.gcd_comm _ _,square_mul,square_prod]
  rfl

theorem sq_norm (x y z w : ℂ) :
    ‖squareLocal x y z w‖ = ‖x‖ * ‖y‖ * ‖z‖ * ‖w‖ := by
  simp only [squareLocal,norm_mul,norm_star]
  ring

#print axioms line_crt
#print axioms sq_norm

end PrimeGap37.PreFlat
end


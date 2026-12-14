import Target168PreFlatTrace
import Target168PreFlatFour
/-! The moduli with a Ramanujan scalar are retained through the line
completion. In particular a prime dividing f or f' can be charged in full. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreFlat
open PreRows PreHit PreRegular ExtW6
variable {g e N p : ℕ}
set_option maxHeartbeats 1600000

theorem entry_bound (hw : WeilTwo) (a : Sample g e) (J : Roots)
    [hp : Fact p.Prime] (v : ZMod p) (m : ℕ) :
    ‖entry a J p v m‖ ≤ 3 := by
  unfold entry
  split
  · exact column_cap hw _ _
  · norm_num

theorem fixed_bound (hw : WeilTwo) (a b : Sample g e) (J : Roots) (r : ℤ) (m : ℕ) :
    ‖fixed a b J r m‖ ≤ ‖scalar (f a)‖ * 3^(A a b).primeFactors.card := by
  rw [fixed,norm_mul,norm_prod]
  refine mul_le_mul ?_ ?_ (by positivity) (norm_nonneg _)
  · unfold front
    split <;> simp
  · rw [← prod_const]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p h => ?_
    let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors h⟩
    exact entry_bound hw _ _ _ _

theorem fixed_four_bound (hw : WeilTwo) (a b : Sample g e) (J : Roots) (r s : ℤ) (m n : ℕ) :
    ‖fixedFour a b J r s m n‖ ≤
      (9:ℝ)^((A a b).primeFactors.card + (A b a).primeFactors.card) /
        ((f a:ℝ)*(f b:ℝ))^3 := by
  rw [fixedFour,sq_norm]
  refine (mul_le_mul (mul_le_mul (mul_le_mul (fixed_bound hw a b J r m)
    (fixed_bound hw b a J s m) (norm_nonneg _) (by positivity))
    (fixed_bound hw a b J r n) (norm_nonneg _) (by positivity))
    (fixed_bound hw b a J s n) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [show (9:ℝ) = 3^2 by norm_num,pow_add,← pow_mul,← pow_mul,
    Nat.mul_comm 2,Nat.mul_comm 2,pow_mul,pow_mul,mul_pow (f a:ℝ)]
  generalize (3:ℝ)^(A a b).primeFactors.card = X
  generalize (3:ℝ)^(A b a).primeFactors.card = Y
  calc
    _ = ‖scalar (f a)‖^2 * ‖scalar (f b)‖^2 * (X^2*Y^2) := by ring
    _ = _ := by rw [scalar_norm,scalar_norm]; ring
#print axioms entry_bound
#print axioms fixed_bound
#print axioms fixed_four_bound

end PrimeGap37.PreFlat
end

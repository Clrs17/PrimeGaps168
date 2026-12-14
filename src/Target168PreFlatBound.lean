import Target168PreFlatFee
import Target168PreFlatPrime
/-! Rows §3. The price at every fixed nonzero z and every ordered
pair of physical labels. The constants are only powers of ω. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreFlat
open PreRows PreHit PreRegular ExtW6
variable {g e N p : ℕ}
set_option maxHeartbeats 1600000

open PeriodFront.Window
def price (B : ℝ) (a b : Sample g e) :=
  (9:ℝ)^((A a b).primeFactors.card + (A b a).primeFactors.card) *
    (108+B)^(gamma a b).primeFactors.card

theorem line_bound {B : ℝ} (hb : 0 ≤ B) (hw : WeilTwo) (hf : FKM B)
    (a b : Sample g e) (J : Roots) (ρ : UnitAt (modulus a)) (τ : UnitAt (modulus b))
    (ha : Squarefree a.u.val) (hb' : Squarefree b.u.val)
    (hla : leg a (modulus a) J ρ) (hlb : leg b (modulus b) J τ)
    (r s z : ℤ) (m n : ℕ)
    (hz : (A b a:ℤ)*r - (A a b:ℤ)*s = ((a.s.val*g:ℕ):ℤ)*z) :
    ‖∑ k ∈ range (gamma a b), four (run a b J r) (run b a J s) m n k‖ ≤
      price B a b * PreHit.cell (gamma a b) z m n := by
  let D := f a * f b
  have hp : 0 < D := Nat.mul_pos (f_pos a) (f_pos b)
  have hγ : Squarefree (gamma a b) := ha.squarefree_of_dvd (Nat.gcd_dvd_left _ _)
  let F := lineFour a b J r s m n
  have h (p : ℕ) (h : p ∈ (gamma a b).primeFactors) :
      ‖prime_transform p F 0‖ ≤ (108+B)*localCell p z m n*localD p D := by
    let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors h⟩
    exact local_price hb z m n D (bad_prime hw a b J r s m n)
      (good_prime hb hw hf a b J ρ τ ha hb' hla hlb (Nat.dvd_of_mem_primeFactors h) r s z m n hz)
  have prod := prod_le_prod₀ (fun p _ => norm_nonneg _) h
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,localCell_prod hγ,localD_prod hγ] at prod
  rw [line_crt a b J r s m n ha hb',norm_mul,norm_prod]
  refine (mul_le_mul (fixed_four_bound hw a b J r s m n) prod
    (by positivity) (by positivity)).trans ?_
  have hc : 0 ≤ PreHit.cell (gamma a b) z m n := by
    unfold PreHit.cell rt
    split <;> positivity
  have hD : (Nat.gcd (gamma a b) D : ℝ) ≤ (D:ℝ)^3 := by
    exact (Nat.cast_le.mpr (Nat.gcd_le_right _ hp)).trans
      (le_self_pow₀ (by exact_mod_cast hp) (by decide))
  rw [← Nat.cast_mul,show f a * f b = D from rfl,price]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD
    (by positivity)) (by positivity)).trans_eq ?_
  field_simp

#print axioms line_bound

end PrimeGap37.PreFlat
end


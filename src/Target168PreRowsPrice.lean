import Target168PreRowsOrient
import Target168PreRowsSelected
import Target168PreFlatPaid
/-! One subpower estimate suffices for the Weil bounds, the flat
FKM costs at A,A',γ and the inactive-prime sixth moment. -/
noncomputable section
open Finset
namespace PrimeGap37.PreMoving
open PreRows PreRegular PreShared PreHit
variable {N e g : ℕ} {ι : Type*}
set_option maxHeartbeats 2100000

def base (B : ℝ) := (9:ℝ)^6 + 108 + B

def omegaCap (x R B L : ℝ) :=
  ∀ n : ℕ, Squarefree n → (n:ℝ) ≤ x^R → (base B)^n.primeFactors.card ≤ L

theorem cap_uniform {R B ε : ℝ} (hB : 0 ≤ B) (hR : 0 < R) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → omegaCap x R B (C*x^ε) :=
  PreW.omega_cost (by unfold base; linarith : 1 ≤ base B) hR hε

theorem prime_cost {x R B L : ℝ} (hc : omegaCap x R B L)
    {n d : ℕ} (hs : Squarefree n) (hn : (n:ℝ) ≤ x^R)
    (hd : d ∣ n) {b : ℝ} (hb : 1 ≤ b) (h : b ≤ base B) :
    b^d.primeFactors.card ≤ L := by
  have hsub : d.primeFactors ⊆ n.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      dvd_trans (Nat.dvd_of_mem_primeFactors hp) hd,hs.ne_zero⟩
  exact (pow_le_pow_right₀ hb (card_le_card hsub)).trans
    ((pow_le_pow_left₀ (zero_le_one.trans hb) h _) |>.trans (hc n hs hn))

theorem flat_price {x R B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hc : omegaCap x R B L) (a b : Sample g e)
    (ha : Squarefree a.u.val) (hb : Squarefree b.u.val)
    (ha' : (a.u.val:ℝ) ≤ x^R) (hb' : (b.u.val:ℝ) ≤ x^R) :
    PreFlat.price B a b ≤ L^3 := by
  have h9 : (9:ℝ) ≤ base B := by unfold base; linarith
  have h1 := prime_cost hc ha ha' (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ b.u.val))
    (by norm_num) h9
  have h2 := prime_cost hc hb hb' (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ a.u.val))
    (by norm_num) h9
  have h3 := prime_cost hc ha ha' (Nat.gcd_dvd_left _ b.u.val) (by linarith : 1 ≤ 108+B)
    (by unfold base; linarith)
  rw [PreFlat.price,pow_add,show L^3=L*L*L by ring]
  exact mul_le_mul (mul_le_mul h1 h2 (by positivity) hL) h3 (by positivity) (by positivity)

theorem gamma_price (a b : Sample g e) :
    (PreHit.gamma a b).divisors.card ≤ (a.u.val*a.c₀.natAbs).divisors.card :=
  card_le_card (Nat.divisors_subset_of_dvd
    (mul_ne_zero a.u.property.ne' (Int.natAbs_pos.mpr a.nonzero).ne')
    ((Nat.gcd_dvd_left a.u.val b.u.val).trans (dvd_mul_right _ _)))

end PrimeGap37.PreMoving
end

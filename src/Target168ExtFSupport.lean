import Target168ExtFAverage

/-! target168_rough_colouring.md §2, last paragraph. The map S ↦ Q(S) is
injective, so different supports never reuse the same divisor weight, and
the colouring compensation 108^{|S|} is paid by τ(Q(S))^7. -/

open Finset
open scoped Classical

namespace PrimeGap37.ExtF

open PrimeGap37.Helmert
open Box (Owner)
open Local (Index)
open GateAuditCenter (Hits support modulus)

noncomputable section

/-- The analytic modulus of a support: Q(S) = W * prod_{p in S} p. -/
def Q (x w : ℕ) (S : Finset (Index x w)) : ℕ := w * ∏ p ∈ S, p.val

/-- The divisor count. -/
def tau (n : ℕ) : ℕ := n.divisors.card

theorem modulus_eq_Q {x w : ℕ} (e : Hits x w) : modulus e = Q x w (support e) := rfl

/-- A prime dividing a product of actual primes divides one of the factors. -/
theorem dvd_prod_val_mem {x w : ℕ} {T : Finset (Index x w)} {p : Index x w}
    (hp : p.val.Prime) (h : p.val ∣ ∏ q ∈ T, q.val) : ∃ q ∈ T, p.val ∣ q.val := by
  induction T using Finset.induction_on with
  | empty =>
    rw [prod_empty] at h
    exact absurd (Nat.dvd_one.mp h) hp.ne_one
  | @insert q S hq ih =>
    rw [prod_insert hq] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h2
    · exact ⟨q, mem_insert_self q S, h1⟩
    · obtain ⟨q', hq', hd⟩ := ih h2
      exact ⟨q', mem_insert_of_mem hq', hd⟩

/-- Distinct sets of actual non-wheel primes have distinct products. -/
theorem prod_val_injective (x w : ℕ) :
    Function.Injective (fun T : Finset (Index x w) => ∏ p ∈ T, p.val) := by
  intro T T' h
  have h' : ∏ p ∈ T, p.val = ∏ p ∈ T', p.val := h
  ext p
  constructor
  · intro hp
    have hd : p.val ∣ ∏ q ∈ T', q.val := by
      rw [← h']
      exact Finset.dvd_prod_of_mem (fun q : Index x w => q.val) hp
    obtain ⟨q, hq, hdq⟩ := dvd_prod_val_mem (Local.is_prime p) hd
    have hpq : p.val = q.val := by
      rcases (Nat.dvd_prime (Local.is_prime q)).mp hdq with h1 | h2
      · exact absurd h1 (Local.is_prime p).ne_one
      · exact h2
    rw [Subtype.ext hpq]
    exact hq
  · intro hp
    have hd : p.val ∣ ∏ q ∈ T, q.val := by
      rw [h']
      exact Finset.dvd_prod_of_mem (fun q : Index x w => q.val) hp
    obtain ⟨q, hq, hdq⟩ := dvd_prod_val_mem (Local.is_prime p) hd
    have hpq : p.val = q.val := by
      rcases (Nat.dvd_prime (Local.is_prime q)).mp hdq with h1 | h2
      · exact absurd h1 (Local.is_prime p).ne_one
      · exact h2
    rw [Subtype.ext hpq]
    exact hq

/-- The map S ↦ Q(S) is injective. -/
theorem Q_injective (x w : ℕ) (hw : 0 < w) : Function.Injective (Q x w) := by
  intro S S' h
  unfold Q at h
  exact prod_val_injective x w (Nat.mul_left_cancel hw h)

/-- Q(S) has at least 2^{|S|} divisors: every subset of S gives a distinct one. -/
theorem two_pow_le_tau (x w : ℕ) (hw : 0 < w) (S : Finset (Index x w)) :
    2 ^ S.card ≤ tau (Q x w S) := by
  rw [tau, ← card_powerset]
  refine Finset.card_le_card_of_injOn (fun T => ∏ p ∈ T, p.val) ?_ ?_
  · intro T hT
    have hT' : T ∈ S.powerset := Finset.mem_coe.mp hT
    have hTS : T ⊆ S := mem_powerset.mp hT'
    rw [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [Q]
      exact dvd_mul_of_dvd_right
        (Finset.prod_dvd_prod_of_subset T S (fun p : Index x w => p.val) hTS) w
    · have hne : ∏ p ∈ S, p.val ≠ 0 :=
        prod_ne_zero_iff.mpr fun p _ => (Local.is_prime p).ne_zero
      exact mul_ne_zero hw.ne' hne
  · intro T₁ _ T₂ _ h
    exact prod_val_injective x w h

/-- The colouring compensation is paid by the divisor function:
108^{|S|} ≤ τ(Q(S))^7. -/
theorem pow108_le_tau_pow (x w : ℕ) (hw : 0 < w) (S : Finset (Index x w)) :
    (108 : ℝ) ^ S.card ≤ (tau (Q x w S) : ℝ) ^ 7 := by
  have h2 : (2 : ℝ) ^ S.card ≤ (tau (Q x w S) : ℝ) := by
    exact_mod_cast two_pow_le_tau x w hw S
  calc (108 : ℝ) ^ S.card ≤ (128 : ℝ) ^ S.card :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) S.card
    _ = ((2 : ℝ) ^ S.card) ^ 7 := by
        rw [← pow_mul, mul_comm, pow_mul]
        congr 1
        norm_num
    _ ≤ (tau (Q x w S) : ℝ) ^ 7 := pow_le_pow_left₀ (by positivity) h2 7

#print axioms dvd_prod_val_mem
#print axioms prod_val_injective
#print axioms Q_injective
#print axioms two_pow_le_tau
#print axioms pow108_le_tau_pow

end
end PrimeGap37.ExtF

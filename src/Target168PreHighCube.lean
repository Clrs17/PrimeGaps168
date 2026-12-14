import Target168PreTVSum
import Target168PreTauCap
/-! rough_continuous §2. Finite accounting for the geometric tail of
each high valuation: group three successive powers at a time. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

def thirds (n : ℕ) := n.factorization.mapRange (· / 3) (by decide)
def cubePart (n : ℕ) := (thirds n).prod (· ^ ·)
def leftover (n : ℕ) := n/(cubePart n)^3

theorem thirds_le (n : ℕ) : thirds n ≤ n.factorization := by
  intro p
  simp only [thirds,Finsupp.mapRange_apply]
  exact Nat.div_le_self _ _

theorem valuation (n p : ℕ) : (cubePart n).factorization p = n.factorization p / 3 := by
  rw [cubePart,Nat.factorization_prod_pow_eq_self_of_le_factorization (thirds_le n)]
  rfl

theorem cube_pos {n : ℕ} (hn : 0<n) : 0 < cubePart n :=
  Nat.pos_of_dvd_of_pos (Nat.prod_pow_dvd_of_le_factorization (thirds_le n)) hn

theorem cube_dvd {n : ℕ} (hn : 0<n) : (cubePart n)^3 ∣ n := by
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ (cube_pos hn).ne') hn.ne').mp
  intro p
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,valuation]
  omega

theorem leftover_dvd {n : ℕ} (hn : 0<n) : leftover n ∣ rad n ^ 2 := by
  have hl := Nat.div_pos (Nat.le_of_dvd hn (cube_dvd hn)) (pow_pos (cube_pos hn) 3)
  apply (Nat.factorization_le_iff_dvd hl.ne' (pow_ne_zero _ (rad_pos n).ne')).mp
  intro p
  rw [Nat.factorization_div (cube_dvd hn),Finsupp.tsub_apply,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul,valuation,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul]
  by_cases h : n.factorization p = 0
  · omega
  have hh : p ∈ n.primeFactors := by rwa [← Nat.support_factorization,Finsupp.mem_support_iff]
  have h' : p ∣ rad n := dvd_prod_of_mem (fun m => m) hh
  have he := ((Nat.prime_of_mem_primeFactors hh).dvd_iff_one_le_factorization (rad_pos n).ne').mp h'
  omega
#print axioms valuation
#print axioms cube_pos
#print axioms cube_dvd
#print axioms leftover_dvd

end PrimeGap37.PreDiv
end

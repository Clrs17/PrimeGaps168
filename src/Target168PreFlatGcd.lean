import Target168PreSectors
/-! Product over all common primes, keeping the bad sets p|z, p|(m-n)
and p|ff' as three separate gcd factors, without a square-root loss at m=n. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreFlat
open PreRows PreHit
variable {g e N p : ℕ}
set_option maxHeartbeats 1600000

def localD (p d : ℕ) : ℝ := if p ∣ d then p else 1
def localCell (p : ℕ) (z : ℤ) (m n : ℕ) : ℝ :=
  if n=m then (p:ℝ) else Real.sqrt p * Real.sqrt (localD p z.natAbs)
    * Real.sqrt (localD p ((m:ℤ)-n).natAbs)

theorem localD_one [hp : Fact p.Prime] (d : ℕ) : 1 ≤ localD p d := by
  unfold localD
  split
  · exact_mod_cast hp.out.one_le
  · exact le_rfl

theorem localD_prod {γ : ℕ} (h : Squarefree γ) (d : ℕ) :
    ∏ p ∈ γ.primeFactors, localD p d = (Nat.gcd γ d : ℝ) := by
  have hg := h.squarefree_of_dvd (Nat.gcd_dvd_left γ d)
  have he : γ.primeFactors.filter (· ∣ d) = (Nat.gcd γ d).primeFactors := by
    ext p
    simp only [mem_filter,Nat.mem_primeFactors,h.ne_zero,hg.ne_zero,Nat.dvd_gcd_iff,
      and_true,ne_eq,not_false_eq_true,and_assoc]
  unfold localD
  rw [← prod_filter,he,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hg]

theorem localCell_prod {γ : ℕ} (h : Squarefree γ) (z : ℤ) (m n : ℕ) :
    ∏ p ∈ γ.primeFactors, localCell p z m n = cell γ z m n := by
  have hγ : (∏ p ∈ γ.primeFactors, (p:ℝ)) = γ := by
    rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree h]
  by_cases he : n = m
  · simpa only [localCell,cell,he,ite_true] using hγ
  simp only [localCell,cell,he,ite_false,prod_mul_distrib,rt]
  rw [← Real.sqrt_prod _ (fun _ _ => Nat.cast_nonneg _), hγ,
    ← Real.sqrt_prod _ (fun _ _ => by unfold localD; split <;> positivity),
    ← Real.sqrt_prod _ (fun _ _ => by unfold localD; split <;> positivity),
    localD_prod h,localD_prod h]
#print axioms localD_one
#print axioms localD_prod
#print axioms localCell_prod

end PrimeGap37.PreFlat
end


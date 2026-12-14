import Target168PreThin
import Target168SwitchStoppingIdentity

/-! Fixed relative prime intervals of target168_rough_inverse.md §5.
Only distinct primes enter this boundary. The selected prime may divide
the quotient again, exactly as in the original stopping identity. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open SwitchStopping
variable {x R p q d : ℕ} {Z : ℝ}

def bin (R p : ℕ) : ℕ :=
  if p ≤ R then p else R+1+⌊(R:ℝ)*Real.log p⌋₊

def firsts (R : ℕ) (Z : ℝ) := (smallPrimes Z).filter fun p => R < p
def seconds (R : ℕ) (Z : ℝ) (p : ℕ) :=
  (smallPrimes Z).filter fun q => p < q ∧ bin R p = bin R q
def pairMarks (R : ℕ) (Z : ℝ) :=
  (firsts R Z).biUnion fun p => (seconds R Z p).image (p*·)

theorem bin_mono (R : ℕ) : Monotone (bin R) := by
  intro p q hpq
  by_cases hp : p ≤ R
  · by_cases hq : q ≤ R
    · simpa [bin,hp,hq] using hpq
    rw [bin,ite_eq_left hp,bin,ite_eq_right hq]
    omega
  have hq := not_le.mpr ((lt_of_not_ge hp).trans_le hpq)
  rw [bin,ite_eq_right hp,bin,ite_eq_right hq]
  apply Nat.add_le_add_left
  refine Nat.floor_mono (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact Real.log_le_log (by exact_mod_cast (show 0 < p by omega))
    (by exact_mod_cast hpq)

theorem same_bin_large (hpq : p < q) (he : bin R p = bin R q) : R < p := by
  by_contra! hp
  rw [bin,ite_eq_left hp,bin] at he
  split at he <;> omega

theorem bin_close (hR : 4 ≤ R) (hpq : p < q) (he : bin R p = bin R q) :
    |(q:ℝ)-p| ≤ (2/(R:ℝ))*p := by
  have h := same_bin_large hpq he
  have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hpq' : (p:ℝ) < q := by exact_mod_cast hpq
  have hq0 := hp0.trans hpq'
  have hr : (4:ℝ) ≤ R := by exact_mod_cast hR
  have hr0 : (0:ℝ) < R := by linarith
  have hl := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (show 1 ≤ p by omega))
  rw [bin,ite_eq_right (not_le.mpr h),bin,ite_eq_right (not_le.mpr (h.trans hpq))] at he
  have hfl := Nat.add_left_cancel he
  have hq := Nat.lt_floor_add_one ((R:ℝ) * Real.log q)
  rw [←hfl] at hq
  have hp := Nat.floor_le (mul_nonneg hr0.le hl)
  have hdiff : (R:ℝ)*(Real.log q - Real.log p) ≤ 1 := by linarith
  have hl' := Real.log_le_sub_one_of_pos (div_pos hp0 hq0)
  rw [Real.log_div hp0.ne' hq0.ne'] at hl'
  have ht : (R:ℝ)*(1 - (p:ℝ)/q) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left (by linarith) hr0.le).trans hdiff
  have he' : (R:ℝ)*((q:ℝ)-p) ≤ q := by
    have hmul := mul_le_mul_of_nonneg_right ht hq0.le
    rw [mul_assoc,sub_mul,div_mul_cancel₀ _ hq0.ne',one_mul] at hmul
    exact hmul
  rw [abs_of_nonneg (sub_nonneg.mpr hpq'.le),div_mul_eq_mul_div,le_div_iff₀ hr0]
  nlinarith

theorem pair_range (hd : d ∈ pairMarks R Z) : 0 < d ∧ (d:ℝ) < Z^2 := by
  obtain ⟨p,hp,hd⟩ := mem_biUnion.mp hd
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
  obtain ⟨hp,h1⟩ := mem_smallPrimes.mp (mem_filter.mp hp).1
  obtain ⟨hq,h2⟩ := mem_smallPrimes.mp (mem_filter.mp hq).1
  refine ⟨Nat.mul_pos hp.pos hq.pos,?_⟩
  rw [Nat.cast_mul,sq]
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq.pos
  exact (mul_lt_mul_of_pos_right h1 hq0).trans (mul_lt_mul_of_pos_left h2 (hq0.trans h2))

theorem pair_bound (hR : 4 ≤ R) (hZ : Z ≤ x) :
    PreX.harmonic (pairMarks R Z) ≤ (1+Real.log x)*(4*(2/(R:ℝ))+2/R) := by
  have hr : (4:ℝ) ≤ R := by exact_mod_cast hR
  have hr0 : (0:ℝ) < R := by linarith
  refine PreX.pair_sum (firsts R Z) (seconds R Z) (by positivity)
    ((div_le_iff₀ hr0).mpr (by linarith)) hr0 ?_ ?_
  · intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    exact ⟨by exact_mod_cast h.le,by exact_mod_cast (mem_smallPrimes.mp hp).2.le.trans hZ⟩
  · intro p _ q hq
    exact bin_close hR (mem_filter.mp hq).2.1 (mem_filter.mp hq).2.2

#print axioms bin_mono
#print axioms bin_close
#print axioms pair_range
#print axioms pair_bound
end PrimeGap37.PreUX

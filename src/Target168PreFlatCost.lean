import Target168PreFlatBound
/-! Sum over nonzero z before replacing γ by the flat-sector range.
This is where the 1 in the short interval count must be avoided. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreFlat
open PreRows PreHit PreRegular ExtW6
variable {g e N p : ℕ}
set_option maxHeartbeats 1600000

theorem cost_z (a b : Sample g e) {V U C0 H M T K : ℝ} (Z : Finset ℤ) (I : Finset ℕ)
    (hU : 0 < U) (hc : 0 < C0) (hh : 0 < H) (hm : 0 < M) (hk : 0 ≤ K)
    (ha : U ≤ 2*(a.u.val:ℝ)) (hb : Window V U C0 b) (he : collinear a b)
    (ht : ((gamma a b).divisors.card:ℝ) ≤ T)
    (hz : ∀ z ∈ Z, z ≠ 0 ∧ (z.natAbs:ℝ) ≤ 4*(U/gamma a b)*H)
    (hi : ∀ m ∈ I, 0 < m ∧ (m:ℝ) ≤ 2*M) :
    (∑ z ∈ Z, 5*(K * ∑ m ∈ I, ∑ n ∈ I, PreHit.cell (gamma a b) z m n)) ≤
      640*K*T^2*H*U*(M+M^2*Real.sqrt (C0/U)) := by
  have hp := gam_pos a b
  have hγ : (0:ℝ) < gamma a b := by exact_mod_cast hp
  have h0 := flat_grid hp Z I (by positivity) hm.le hz hi
  have h1 := flat_sqrt hp hU hc (flat_cap a b he hb ha)
  have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2
  have h3 : U / gamma a b * ((gamma a b:ℝ)*M + Real.sqrt (gamma a b) * M^2) ≤
      2*U*(M+M^2*Real.sqrt (C0/U)) := by
    rw [mul_add,← mul_assoc,div_mul_cancel₀ _ hγ.ne',← mul_assoc]
    nlinarith only [mul_nonneg hU.le hm.le, mul_le_mul_of_nonneg_right h1 (sq_nonneg M)]
  rw [← mul_sum,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h0 hk) (by norm_num :
    (0:ℝ) ≤ 5)).trans ?_
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (by positivity) (sq_nonneg T))
    (by positivity : 0 ≤ 320*K*H)
  exact le_trans (le_of_eq (by ring)) (h4.trans_eq (by ring))
#print axioms cost_z

end PrimeGap37.PreFlat
end


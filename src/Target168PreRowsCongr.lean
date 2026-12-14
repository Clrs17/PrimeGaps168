import Target168PreRowsRefine
/-! Congruence of the signed determinants in a fixed reduced residue.
For the area bound separate the two signs of h z. -/
noncomputable section
open Finset
namespace PrimeGap37.PreRegular
open PreRows
open PreHit (A z)
variable {g e p m : ℕ}
set_option maxHeartbeats 2000000

theorem cross_dvd (a b c d : Sample g e)
    (ha : Squarefree (A a b*A b a)) (hc : Squarefree (A c d*A d c))
    (hqa : m = q a b) (hqc : m = q c d) (heq : readDir a b m = readDir c d m) :
    (m:ℤ) ∣ direct c d * (denom a b:ℤ) - direct a b * (denom c d:ℤ) := by
  have hm : Squarefree m := by
    rw [hqa]
    exact Squarefree.squarefree_of_dvd (D_q a b ▸ dvd_mul_left _ _) ha
  have hp : (m:ℤ) = ∏ i ∈ m.primeFactors, (i:ℤ) := by
    rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hm]
  rw [hp]
  apply Finset.prod_dvd_of_coprime
  · intro i hi k hk hik
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
      (Nat.prime_of_mem_primeFactors hk)).mpr hik).isCoprime
  intro i hi
  let _ : Fact i.Prime := ⟨Nat.prime_of_mem_primeFactors hi⟩
  have hd := Nat.dvd_of_mem_primeFactors hi
  have hac := (q_denom a b ha).coprime_dvd_left (show i ∣ q a b from hqa ▸ hd)
  have hcc := (q_denom c d hc).coprime_dvd_left (show i ∣ q c d from hqc ▸ hd)
  have ha' := ((ZMod.isUnit_iff_coprime (denom a b) i).mpr hac.symm).ne_zero
  have hc' := ((ZMod.isUnit_iff_coprime (denom c d) i).mpr hcc.symm).ne_zero
  have h : ratio a b i = ratio c d i := congrFun heq ⟨i,hi⟩
  unfold ratio at h
  rw [div_eq_div_iff ha' hc'] at h
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ i).mp
  simpa only [Int.cast_mul,Int.cast_natCast] using h

theorem cross_mod (a b c d : Sample g e)
    (ha : Squarefree (A a b*A b a)) (hc : Squarefree (A c d*A d c))
    (hqa : m = q a b) (hqc : m = q c d) (heq : readDir a b m = readDir c d m)
    (hsign : (0 ≤ direct a b ∧ 0 ≤ direct c d) ∨ (direct a b ≤ 0 ∧ direct c d ≤ 0)) :
    Nat.ModEq m ((direct a b).natAbs * denom c d) ((direct c d).natAbs * denom a b) := by
  have h := cross_dvd a b c d ha hc hqa hqc heq
  rw [Nat.modEq_iff_dvd,Nat.cast_mul,Nat.cast_mul,Int.natCast_natAbs,Int.natCast_natAbs]
  rcases hsign with ⟨hs,hs'⟩|⟨hs,hs'⟩
  · rwa [abs_of_nonneg hs,abs_of_nonneg hs']
  · rw [abs_of_nonpos hs,abs_of_nonpos hs',neg_mul,neg_mul,← neg_sub_neg,neg_neg,neg_neg]
    exact (dvd_sub_comm.mp h)

end PrimeGap37.PreRegular
end


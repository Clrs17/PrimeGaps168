import Target168PreUXSlice
import Target168PreThreeMesh
/-! PrimeGaps186.lean, norm_fullDiscrepancy_weighted_prime_windows_le,
transport argument with a smooth integer in place of a prime.
Both masks are on the full product before transporting the unit. -/
noncomputable section
open Finset Filter PrimeGap186
open scoped Classical
namespace PrimeGap37.PreThree
open PreUX ExtU
set_option maxHeartbeats 2000000
variable {X R b j d n q r a : ℕ}

def inverseLabel (d a q : ℕ) [NeZero q] := ((d:ZMod q)⁻¹ * (a:ZMod q)).val

theorem inverse_unit [NeZero q] (ha : a.Coprime q) (hd : d.Coprime q) :
    (inverseLabel d a q).Coprime q := by
  simpa only [inverseLabel,Units.val_mul,← ZMod.inv_coe_unit,ZMod.coe_unitOfCoprime] using
    ZMod.val_coe_unit_coprime ((ZMod.unitOfCoprime d hd)⁻¹ * ZMod.unitOfCoprime a ha)

def value (q r a n : ℕ) (z : ℂ) :=
  fullDiscrepancy ((Finsupp.single n z).filter (fun k => Nat.Coprime k r)) q a

theorem calc_value (q r a n : ℕ) (z : ℂ) : value q r a n z =
    if n.Coprime r then
      (if n%q = a%q then z else 0) - (if n.Coprime q then z else 0)/(q.totient:ℂ)
    else 0 := by
  have he : ((Finsupp.single n z).filter (fun k => Nat.Coprime k r)) =
      if n.Coprime r then Finsupp.single n z else 0 := by
    split
    next h =>
      ext i
      rw [Finsupp.filter_apply]
      by_cases hi : i = n
      · subst i; rw [ite_eq_left h]
      rw [Finsupp.single_eq_of_ne hi,ite_self]
    next h =>
      ext i
      rw [Finsupp.filter_apply,Finsupp.zero_apply]
      by_cases hi : i = n
      · subst i; rw [ite_eq_right h]
      rw [Finsupp.single_eq_of_ne hi,ite_self]
  rw [value,he]
  split
  · rw [fullDiscrepancy_eq_finsupp_sum,Finsupp.sum_single_index]
    simp
  rw [fullDiscrepancy_zero]

theorem scaled_value [NeZero q] (ha : a.Coprime q) (r d n : ℕ) (z w : ℂ) :
    value q r a (d*n) (w*z) =
      if d.Coprime (q*r) then w * value q r (inverseLabel d a q) n z else 0 := by
  rw [calc_value,calc_value]
  by_cases h : d.Coprime q
  · have he : (d*n)%q = a%q ↔ n%q = inverseLabel d a q%q := by
      rw [← ZMod.natCast_eq_natCast_iff' (d*n) a q,
        ← ZMod.natCast_eq_natCast_iff' n (inverseLabel d a q) q,Nat.cast_mul]
      simpa only [inverseLabel,ZMod.natCast_zmod_val,← ZMod.inv_coe_unit,
        ZMod.coe_unitOfCoprime] using
        (Units.eq_inv_mul_iff_mul_eq (ZMod.unitOfCoprime d h)
          (a := (n:ZMod q)) (c := (a:ZMod q))).symm
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,eq_true h,true_and,he]
    by_cases hr : d.Coprime r
    · simp only [eq_true hr,true_and,ite_true]
      split_ifs <;> ring
    simp only [hr,false_and,ite_false]
  have h0 : ¬(d*n)%q = a%q := fun e => h (Nat.Coprime.coprime_mul_right
    ((show Nat.ModEq q (d*n) a from e).gcd_eq.trans ha))
  simp [h0,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,h]

theorem transport [NeZero q] (ha : a.Coprime q) (r d : ℕ) (w : ℂ)
    (S : Finset ℕ) (f : ℕ → ℂ) :
    fullDiscrepancy ((∑ n ∈ S, Finsupp.single (d*n) (w*f n)).filter
      (fun k => Nat.Coprime k r)) q a =
    if d.Coprime (q*r) then w * fullDiscrepancy
      ((∑ n ∈ S, Finsupp.single n (f n)).filter (fun k => Nat.Coprime k r))
        q (inverseLabel d a q) else 0 := by
  rw [filter_finset_sum,filter_finset_sum,fullDiscrepancy_finset_sum,fullDiscrepancy_finset_sum]
  change (∑ n ∈ S, value q r a (d*n) (w*f n)) = _
  simp_rw [scaled_value ha]
  split <;> simp_all only [value,sum_const_zero,mul_sum]

#print axioms inverse_unit
#print axioms calc_value
#print axioms scaled_value
#print axioms transport
end PrimeGap37.PreThree
end

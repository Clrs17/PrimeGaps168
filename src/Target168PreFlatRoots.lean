import Target168PreFlatSplit
/-! Two distinct roots for the actual affines whenever p∤z.
The first line origin is r%a, the second may be negative. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreFlat
open PreRows PreHit PreRegular ExtW6
variable {g e N p : ℕ}
set_option maxHeartbeats 1600000

theorem lead_ne (a : Sample g e) (J : Roots) (ρ : UnitAt (modulus a))
    (hl : leg a (modulus a) J ρ) [Fact p.Prime] (hd : p ∣ (modulus a).val) :
    leading a J p ≠ 0 := by
  have h := (Units.map (ZMod.castHom hd (ZMod p)).toMonoidHom ρ).ne_zero
  apply left_ne_zero_of_mul (b:=(a.v.val:ZMod p))
  rw [coeff_root a J ρ hl hd]
  exact h

theorem good_gam (a b : Sample g e) [hp : Fact p.Prime] (hs : Squarefree a.u.val)
    (hp' : p ∣ gamma a b) (hf : ¬p ∣ f a) :
    p ∣ (modulus a).val ∧ (A a b : ZMod p) ≠ 0 := by
  have hd : p ∣ a.u.val := hp'.trans (Nat.gcd_dvd_left _ _)
  rw [← f_modulus] at hd
  exact ⟨(hp.out.dvd_mul.mp hd).resolve_left hf,((ZMod.isUnit_iff_coprime _ _).mpr
    ((gam_cop a b hs).coprime_dvd_left hp').symm).ne_zero⟩

theorem separate [hp : Fact p.Prime] (a b : Sample g e)
    (hp' : p ∣ gamma a b) (r s z : ℤ)
    (hz : (A b a:ℤ)*r - (A a b:ℤ)*s = ((a.s.val*g:ℕ):ℤ)*z)
    (hn : ¬p ∣ z.natAbs) (c d : ZMod p) (hc : c ≠ 0) (hd : d ≠ 0) :
    (c*A a b)*(d*s) ≠ (d*A b a)*(c*r) := by
  have h1 : (z:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun h => hn (by exact_mod_cast (Int.natAbs_dvd_natAbs.mpr h))
  have h2 := ((ZMod.isUnit_iff_coprime (a.s.val*g) p).mpr
    (a.coprimeU.coprime_dvd_left (hp'.trans (Nat.gcd_dvd_left _ _))).symm).ne_zero
  have h3 := congrArg (fun x : ℤ => (x : ZMod p)) hz
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] at h3
  intro he
  apply mul_ne_zero h2 h1
  rw [← h3,sub_eq_zero]
  apply mul_left_cancel₀ (mul_ne_zero hc hd)
  linear_combination -he
#print axioms lead_ne
#print axioms good_gam
#print axioms separate

end PrimeGap37.PreFlat
end


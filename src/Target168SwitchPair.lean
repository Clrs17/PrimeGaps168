import Target168SwitchCRT

/-!
target168_switch_divisor.md §§2,4. Signed integral labels n and n', positive
d and the possibly negative complementary divisor z. Neither k nor n is
assumed to be a unit. Local terms retain the mask (d,p)=1.
-/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace PrimeGap37.SwitchLocal

def masked (p : ℕ) (η : ZMod p) (n n' : ℤ) (d : ℕ) : ℂ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    if (d : ZMod p) = 0 then 0 else
    kl (η*(n:ZMod p)/(d:ZMod p)^2) * conj (kl (η*(n':ZMod p)/(d:ZMod p)^2))
  else 0

def unitProduct (S : Finset ℕ) (η : ∀ p, ZMod p) (n n' : ℤ) (d : ℕ) :=
  ∏ p ∈ S, masked p (η p) n n' d

theorem val_mod {m p : ℕ} [NeZero m] (hp : p ∣ m) (z : ℤ) :
    ((z:ZMod m).val : ZMod p) = (z:ZMod p) := by
  have h := map_intCast (ZMod.castHom hp (ZMod p)) z
  rw [ZMod.castHom_apply,ZMod.cast_eq_val] at h
  exact h

theorem full_switch {m : ℕ} [NeZero m] (η : ∀ p, ZMod p)
    {z n n' : ℤ} {d : ℕ}
    (hz : ∀ p ∈ m.primeFactors, ¬ (p:ℤ) ∣ z) (hd : n-n'=z*d) :
    unitProduct m.primeFactors η n n' d =
    crtEntry m.primeFactors (fun p => η p * (z : ZMod p)^2)
       (n : ZMod m) (n' : ZMod m) := by
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨hP,hm,_⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hP⟩
  rw [masked,dite_eq_left hP, localEntry,dite_eq_left hP,val_mod hm,val_mod hm]
  apply nonunit_switch
  · exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp (hz p hp)
  · simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using
      congrArg (fun x : ℤ => (x:ZMod p)) hd

/-- The shared-prime modulus uses all of z*e, including multiplicities in z. -/
theorem common_quotient {n n' u u' z : ℤ} {d b e : ℕ} (hz : z ≠ 0)
    (hd : n-n'=z*d) (hb : u-u'=z*b)
    (hx : z*(e:ℤ) ∣ n-u) (hy : z*(e:ℤ) ∣ n'-u') :
    (e:ℤ) ∣ (d:ℤ)-b := by
  have h := dvd_sub hx hy
  rw [show n-u-(n'-u') = z*((d:ℤ)-b) by linear_combination hd - hb] at h
  exact (mul_dvd_mul_iff_left hz).mp h

theorem common_value (η : ∀ p, ZMod p) {n n' u u' z : ℤ} {d b e : ℕ}
    (hz : z ≠ 0) (hd : n-n'=z*d) (hb : u-u'=z*b)
    (hx : z*(e:ℤ) ∣ n-u) (hy : z*(e:ℤ) ∣ n'-u') :
    unitProduct e.primeFactors η n n' d = unitProduct e.primeFactors η u u' b := by
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨hP,he,_⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hP⟩
  have hpz : (p:ℤ) ∣ (e:ℤ) := by exact_mod_cast he
  have eq {i j : ℤ} (h : (e:ℤ) ∣ i-j) : (i:ZMod p) = (j:ZMod p) := by
    have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hpz.trans h)
    rwa [Int.cast_sub,sub_eq_zero] at h'
  have hdb := eq (common_quotient hz hd hb hx hy)
  simp only [Int.cast_natCast] at hdb
  simp only [masked,dite_eq_left hP,eq ((dvd_mul_left (e:ℤ) z).trans hx),
    eq ((dvd_mul_left (e:ℤ) z).trans hy),hdb]

theorem surviving_units {m : ℕ} (hm : Squarefree m) {z : ℤ} (hz : z ≠ 0) :
    ∀ p ∈ (m/m.gcd z.natAbs).primeFactors, ¬ (p:ℤ) ∣ z := by
  have hn : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  rw [Nat.primeFactors_div_gcd hm hn]
  intro p hp h
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
  apply hb
  exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp ha).1, Int.natCast_dvd.mp h, hn⟩

theorem decompose_shared {m : ℕ} (η : ∀ p, ZMod p) (hm : Squarefree m)
    {z n n' : ℤ} {d : ℕ} (hz : z ≠ 0) (hd : n-n'=z*d)
    [NeZero (m/m.gcd z.natAbs)] :
    unitProduct m.primeFactors η n n' d =
    unitProduct (m.gcd z.natAbs).primeFactors η n n' d *
    crtEntry (m/m.gcd z.natAbs).primeFactors (fun p => η p * (z:ZMod p)^2)
      (n : ZMod (m/m.gcd z.natAbs)) (n' : ZMod (m/m.gcd z.natAbs)) := by
  rw [← full_switch η (surviving_units hm hz) hd]
  have hn : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  unfold unitProduct
  rw [Nat.primeFactors_gcd hm.ne_zero hn,Nat.primeFactors_div_gcd hm hn]
  rw [← prod_union (disjoint_left.mpr (fun p hp hq =>
    (mem_sdiff.mp hq).2 (mem_inter.mp hp).2))]
  congr 1
  ext p
  simp only [mem_union,mem_inter,mem_sdiff]
  tauto

theorem kernel_parameter_units {m : ℕ} (η : ∀ p, ZMod p) (hm : Squarefree m)
    {z : ℤ} (hz : z ≠ 0) (hη : ∀ p ∈ m.primeFactors, η p ≠ 0) :
    ∀ p ∈ (m/m.gcd z.natAbs).primeFactors, η p * (z:ZMod p)^2 ≠ 0 := by
  intro p hp
  have hu := surviving_units hm hz p hp
  rw [Nat.primeFactors_div_gcd hm (Int.natAbs_ne_zero.mpr hz)] at hp
  have hs := (mem_sdiff.mp hp).1
  have : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hs).1⟩
  exact mul_ne_zero (hη p hs) (pow_ne_zero 2 (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hu))

#print axioms surviving_units
#print axioms decompose_shared
#print axioms kernel_parameter_units
#print axioms val_mod
#print axioms full_switch
#print axioms common_quotient
#print axioms common_value
end PrimeGap37.SwitchLocal

import Target168PeriodFrontOuterOwners

/-! research/dhl37/target168_periodfront_outer.md §20. The c-conditions together
with nonvanishing of the genuine pole product suffice for all of
the original guards. This also handles p dividing the determinant. -/
noncomputable section
open Finset
namespace PrimeGap37.PeriodFront.Outer
open Opening Window

def edge (c i j n m : ℕ) :=
  n.Coprime c ∧ m.Coprime c ∧ Nat.ModEq c (i*m) (j*n)

def poleProduct (L d c u v a i j s : ℕ) (ℓ B : ℤ) (n : ℕ) :=
  ∏ p ∈ L.primeFactors, polar L d c 1 (localRoot u v a i j)
    (localShift v s ℓ) B p (n:ZMod p)

variable {G q₁ q₂ u v c L a i j n m r d s p : ℕ} {ℓ B : ℤ}

theorem pole_unit (h : poleProduct L d c u v a i j s ℓ B n ≠ 0)
    (hp : p ∈ L.primeFactors) : (n:ZMod p) + localShift v s ℓ p*d ≠ 0 := by
  intro he
  apply h
  unfold poleProduct
  refine prod_eq_zero hp ?_
  rw [polar,dite_eq_left (Nat.prime_of_mem_primeFactors hp),ite_eq_left he]

theorem Side.edge_of_good (h : Side G u v c L r q₁ q₂)
    (hg : good q₁ q₂ r i j n m) : edge c i j n m := by
  rw [← h.base]
  exact ⟨hg.1.of_dvd_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) r),
    hg.2.1.of_dvd_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) r),hg.2.2.2⟩

theorem Side.outside_prime [NeZero L] (h : Side G u v c L r q₁ q₂)
    (hp : p.Prime) (hc : ¬p∣c) (hp' : p∣r*Nat.lcm q₁ q₂) : p∈L.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hp,(hp.dvd_mul.mp (dvd_trans hp' h.full)).resolve_left hc,
    NeZero.ne _⟩

theorem Side.good_of_poles [NeZero L] (h : Side G u v c L r q₁ q₂)
    (hr : r=d*s) (hn : (m:ℤ)=(n:ℤ)+ℓ*r)
    (he : edge c i j n m) (hz : poleProduct L d c u v a i j s ℓ B n ≠ 0) :
    good q₁ q₂ r i j n m := by
  have hnm : Nat.ModEq r n m := by
    apply Int.natCast_modEq_iff.mp
    rw [Int.modEq_iff_dvd,hn,add_sub_cancel_left]
    exact dvd_mul_left _ _
  refine ⟨?_,?_,hnm,h.base.symm ▸ he.2.2⟩
  · apply Nat.coprime_of_dvd
    intro p hp h₁ h₂
    by_cases hc : p∣c
    · exact hp.not_dvd_one (he.1.gcd_eq_one ▸ Nat.dvd_gcd h₁ hc)
    have hp' := h.outside_prime hp hc (dvd_trans h₂ (show q₁*r∣r*Nat.lcm q₁ q₂ by
      rw [mul_comm q₁ r]
      exact Nat.mul_dvd_mul_left r (Nat.dvd_lcm_left _ _)))
    have hv : ¬p∣v := by
      rcases hp.dvd_mul.mp h₂ with hq|hrt
      · exact h.split p hp' (dvd_trans hq h.first)
      exact fun hv => hp.not_dvd_one (h.outside.2.gcd_eq_one ▸ Nat.dvd_gcd hv hrt)
    apply pole_unit hz hp'
    rw [localShift,ite_eq_right hv,zero_mul,add_zero]
    exact (ZMod.natCast_eq_zero_iff n p).mpr h₁
  · apply Nat.coprime_of_dvd
    intro p hp h₁ h₂
    by_cases hc : p∣c
    · exact hp.not_dvd_one (he.2.1.gcd_eq_one ▸ Nat.dvd_gcd h₁ hc)
    have hp' := h.outside_prime hp hc (dvd_trans h₂ (show q₂*r∣r*Nat.lcm q₁ q₂ by
      rw [mul_comm q₂ r]
      exact Nat.mul_dvd_mul_left r (Nat.dvd_lcm_right _ _)))
    have hm := (ZMod.natCast_eq_zero_iff m p).mpr h₁
    apply pole_unit hz hp'
    by_cases hv : p∣v
    · rw [localShift,ite_eq_left hv,←leg_shift hr hn]
      exact hm
    have hrt := (hp.dvd_mul.mp h₂).resolve_left (fun hq => hv (dvd_trans hq h.second))
    rw [localShift,ite_eq_right hv,zero_mul,add_zero,
      (ZMod.natCast_eq_natCast_iff n m p).mpr (hnm.of_dvd hrt)]
    exact hm

theorem Side.edge_root [NeZero q₁] [NeZero q₂] [NeZero r]
    (h : Side G u v c L r q₁ q₂)
    (ha : a.Coprime G) (hi : i.Coprime G) (hj : j.Coprime G) (hg : good q₁ q₂ r i j n m) :
    (root q₁ q₂ r a i j n m : ZMod c) = (i:ZMod c)*(n:ZMod c)⁻¹ := by
  have hleg := h.leg ha hi hj hg
  obtain ⟨_,_,_,he,_⟩ := root_solves
    (h.outside.1.of_dvd_left h.first) (h.outside.2.of_dvd_left h.second)
      hleg.ar hleg.left hleg.right hg
  have hd : c ∣ q₁ := h.base ▸ Nat.gcd_dvd_left q₁ q₂
  have hx := (ZMod.natCast_eq_natCast_iff _ _ c).mpr (he.of_dvd hd)
  rw [Nat.cast_mul] at hx
  rw [←hx,mul_assoc,ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime n c).mpr
    (h.edge_of_good hg).1),mul_one]

#print axioms pole_unit
#print axioms Side.edge_of_good
#print axioms Side.outside_prime
#print axioms Side.good_of_poles
#print axioms Side.edge_root
end PrimeGap37.PeriodFront.Outer

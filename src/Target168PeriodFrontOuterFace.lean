import Target168PeriodFrontOuterPhase

/-! research/dhl37/target168_periodfront_outer.md §§20–21. The physical c-factor
depends only on residues L, r and n modulo c. The joint mask is read
on the actual n after returning from the two nonnegative representatives. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PeriodFront.Outer
open Opening Window

def face (c : ℕ) [NeZero c] (L r n : ZMod c) (i j : ℕ) (ℓ B : ℤ) :=
  let m := n+(ℓ:ZMod c)*r
  if IsUnit n ∧ IsUnit m ∧ (i:ZMod c)*m=(j:ZMod c)*n then
    ZMod.stdAddChar (L⁻¹*((B:ZMod c)*(i:ZMod c)*n⁻¹))
  else 0

variable {G L d c u v i j a r n m s : ℕ} {ℓ B : ℤ}

theorem at_rep (hc : c∣G) (n r : ℕ) (ℓ : ℤ) :
    (leftRep G n r ℓ:ZMod c)=(n:ZMod c) :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr (shift_congr hc n r ℓ)

theorem at_right (hG : 0<G) (hc : c∣G) (n r : ℕ) (ℓ : ℤ) :
    (rightRep G n r ℓ:ZMod c)=(n:ZMod c)+(ℓ:ZMod c)*r := by
  have ht := congrArg (fun z : ℤ => (z:ZMod c)) (rep_signed hG n r ℓ)
  push_cast at ht
  rw [ht,at_rep hc]

theorem face_rep [NeZero c] (hG : 0<G) (hc : c∣G)
    (L r n i j : ℕ) (ℓ B : ℤ) :
    edgePhase c L i j (leftRep G n r ℓ) (rightRep G n r ℓ) B =
      face c L r n i j ℓ B := by
  have h : edge c i j (leftRep G n r ℓ) (rightRep G n r ℓ) ↔
      IsUnit (n:ZMod c) ∧ IsUnit ((n:ZMod c)+(ℓ:ZMod c)*r) ∧
      (i:ZMod c)*((n:ZMod c)+(ℓ:ZMod c)*r)=(j:ZMod c)*n := by
    rw [edge,←ZMod.isUnit_iff_coprime,←ZMod.isUnit_iff_coprime,
      ←ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_mul,at_rep hc,at_right hG hc]
  simp only [edgePhase,face,h,at_rep hc]

theorem pole_rep (hl : L∣G) (d c u v a i j s r : ℕ) (ℓ B : ℤ) (n : ℕ) :
    poleProduct L d c u v a i j s ℓ B (leftRep G n r ℓ) =
      poleProduct L d c u v a i j s ℓ B n := by
  unfold poleProduct
  exact prod_congr rfl fun p hp =>
    congrArg _ (at_rep (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hl) n r ℓ)

theorem pole_prime_unit (hl : L∣G) (ha : a.Coprime G) (hi : i.Coprime G)
    (hj : j.Coprime G) (u v : ℕ) (p : ℕ) (hp : p ∈ L.primeFactors) :
    IsUnit (localRoot u v a i j p) := by
  have hd := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hl
  unfold localRoot
  split_ifs
  · exact (ZMod.isUnit_iff_coprime i p).mpr (hi.of_dvd_right hd)
  · exact (ZMod.isUnit_iff_coprime j p).mpr (hj.of_dvd_right hd)
  · exact (ZMod.isUnit_iff_coprime a p).mpr (ha.of_dvd_right hd)

theorem pole_restrict (hd : d*s=r) (L c u v a i j n : ℕ) (ℓ B : ℤ) :
    poleProduct L d c u v a i j s ℓ B n =
      poleProduct L 1 c u v a i j r ℓ B n := by
  unfold poleProduct
  refine prod_congr rfl fun p hp => ?_
  have h : localShift v s ℓ p * (d:ZMod p) = localShift v r ℓ p * (1:ℕ) := by
    unfold localShift
    rw [←hd,Nat.cast_mul,Nat.cast_one,mul_one]
    split <;> ring
  simp only [polar,h]

#print axioms at_rep
#print axioms at_right
#print axioms face_rep
#print axioms pole_rep
#print axioms pole_prime_unit
#print axioms pole_restrict
end PrimeGap37.PeriodFront.Outer

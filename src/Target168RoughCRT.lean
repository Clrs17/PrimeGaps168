import Target168RoughInitial

/-! target168_rough_initial.md §3. Factor the actual smooth complete sum
    before removing the prime powers supported on the modulus. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughInitial
open PeriodFront.Gram (fstPart sndPart)
variable {f q : ℕ} [NeZero f] [NeZero q]

def split (h : Nat.Coprime f q) : Root (f*q) ≃* Root f × Root q :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

variable (h : Nat.Coprime f q) (χ : AddChar (ZMod (f*q)) ℂ)

omit [NeZero f] [NeZero q] in
theorem phase_crt (k : ZMod (f*q)) (w : Root (f*q)) :
    phase χ k w = phase (fstPart h χ) ((ZMod.chineseRemainder h k).1) (split h w).1 *
      phase (sndPart h χ) ((ZMod.chineseRemainder h k).2) (split h w).2 := by
  have he (z : ZMod (f*q)) :
      χ z = fstPart h χ ((ZMod.chineseRemainder h z).1) * sndPart h χ ((ZMod.chineseRemainder h z).2) := by
    unfold fstPart sndPart
    change χ z = χ ((ZMod.chineseRemainder h).symm (((ZMod.chineseRemainder h z).1),0)) *
      χ ((ZMod.chineseRemainder h).symm (0,((ZMod.chineseRemainder h z).2)))
    rw [←AddChar.map_add_eq_mul,←map_add]
    simp
  unfold phase
  rw [he]
  rw [map_mul]
  rfl

theorem ram_crt (k : ZMod (f*q)) :
    ram χ k = ram (fstPart h χ) ((ZMod.chineseRemainder h k).1) * ram (sndPart h χ) ((ZMod.chineseRemainder h k).2) := by
  have e := (split h).toEquiv.sum_comp
    (fun p => phase (fstPart h χ) ((ZMod.chineseRemainder h k).1) p.1 * phase (sndPart h χ) ((ZMod.chineseRemainder h k).2) p.2)
  rw [Fintype.sum_prod_type] at e
  unfold ram
  simp_rw [phase_crt h χ k]
  refine e.trans ?_
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]

private def factor {n : ℕ} (ψ : AddChar (ZMod n) ℂ) (A : Root n)
    (a b c : ZMod n) (u v : Root n) :=
  phase ψ a u * phase ψ b v * phase ψ c (A/(u*v))

set_option maxHeartbeats 1400000 in
theorem complete_crt (A : Root (f*q)) (a b c : ZMod (f*q)) :
    complete χ A a b c =
      complete (fstPart h χ) (split h A).1 ((ZMod.chineseRemainder h a).1) ((ZMod.chineseRemainder h b).1) ((ZMod.chineseRemainder h c).1) *
      complete (sndPart h χ) (split h A).2 ((ZMod.chineseRemainder h a).2) ((ZMod.chineseRemainder h b).2) ((ZMod.chineseRemainder h c).2) := by
  let L := factor (fstPart h χ) (split h A).1 ((ZMod.chineseRemainder h a).1) ((ZMod.chineseRemainder h b).1) ((ZMod.chineseRemainder h c).1)
  let R := factor (sndPart h χ) (split h A).2 ((ZMod.chineseRemainder h a).2) ((ZMod.chineseRemainder h b).2) ((ZMod.chineseRemainder h c).2)
  have hm (u v : Root (f*q)) :
      factor χ A a b c u v =
        L (split h u).1 (split h v).1 * R (split h u).2 (split h v).2 := by
    unfold L R factor
    rw [phase_crt h χ a, phase_crt h χ b, phase_crt h χ c, map_div, map_mul]
    simp only [Prod.fst_div,Prod.fst_mul,Prod.snd_div,Prod.snd_mul]
    ac_rfl
  have inner (u : Root (f*q)) :
      (∑ v, factor χ A a b c u v) =
        (∑ v, L (split h u).1 v) * (∑ v, R (split h u).2 v) := by
    simp_rw [hm]
    have e := (split h).toEquiv.sum_comp
      (fun p => L (split h u).1 p.1 * R (split h u).2 p.2)
    rw [Fintype.sum_prod_type] at e
    refine e.trans ?_
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
  change (∑ u, ∑ v, factor χ A a b c u v) = (∑ u, ∑ v, L u v) * (∑ u, ∑ v, R u v)
  simp_rw [inner]
  have e := (split h).toEquiv.sum_comp
    (fun p => (∑ v, L p.1 v) * (∑ v, R p.2 v))
  rw [Fintype.sum_prod_type] at e
  refine e.trans ?_
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]

section Prime
variable {p : ℕ} [Fact p.Prime] (ψ : AddChar (ZMod p) ℂ)
theorem prime_ram (hi : Function.Injective ψ) {k : ZMod p} (hk : k ≠ 0) :
    ram ψ k = -1 := by
  have hu := isUnit_iff_ne_zero.mpr hk
  rw [← hu.unit_spec, ram_scale]
  refine Eq.trans ?_ (PeriodFront.Gram.sum_prime ψ hi)
  rw [←sum_filter]
  have he : univ.filter (fun a : ZMod p => IsUnit a) = univ.erase 0 := by
    ext i
    simp [isUnit_iff_ne_zero]
  rw [he,sum_subtype (p:=fun a : ZMod p => a ≠ 0) (univ.erase 0) (by simp)]
  exact Fintype.sum_equiv unitsEquivNeZero _ _ (fun u => by simp [phase])

theorem one_removed (hi : Function.Injective ψ) (A : Root p)
    {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) : complete ψ A a b 0 = 1 := by
  rw [drop_third,prime_ram ψ hi ha,prime_ram ψ hi hb,neg_mul_neg,one_mul]

theorem two_removed (hi : Function.Injective ψ) (A : Root p)
    {a : ZMod p} (ha : a ≠ 0) :
    complete ψ A a 0 0 = -(Nat.totient p : ℂ) := by
  rw [drop_third,prime_ram ψ hi ha,ram_zero,neg_one_mul]

theorem three_removed (A : Root p) :
    complete ψ A 0 0 0 = (Nat.totient p : ℂ)^2 := by
  rw [drop_third,ram_zero,sq]
end Prime

#print axioms phase_crt
#print axioms ram_crt
#print axioms complete_crt
#print axioms prime_ram
#print axioms one_removed
#print axioms two_removed
#print axioms three_removed
end PrimeGap37.RoughInitial
end

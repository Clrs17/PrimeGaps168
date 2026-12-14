import Target168ExtW6LocalKernel

/-!
The squarefree small-prime split used by Song--Yue 80:1529--1545.
Only the primes 2, 3, 5 are separated; every prime of `largePart` is at
least seven. The CRT formula is the one for the actual normalized kernel.
-/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtW6

open RoughInitial

def SmallPrime (p : ℕ) : Prop := p = 2 ∨ p = 3 ∨ p = 5

def smallPart (r : ℕ) : ℕ := ∏ p ∈ r.primeFactors.filter SmallPrime, p

def largePart (r : ℕ) : ℕ := ∏ p ∈ r.primeFactors.filter (fun p => ¬SmallPrime p), p

theorem smallPrime_prime {p : ℕ} (h : SmallPrime p) : p.Prime := by
  rcases h with rfl | rfl | rfl <;> norm_num

theorem smallPrime_le_five {p : ℕ} (h : SmallPrime p) : p ≤ 5 := by
  rcases h with rfl | rfl | rfl <;> norm_num

theorem smallPrime_iff_lt_seven {p : ℕ} (hp : p.Prime) : SmallPrime p ↔ p < 7 := by
  constructor
  · intro h
    rcases h with rfl | rfl | rfl <;> norm_num
  · intro h
    have h2 := hp.two_le
    have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
    have h6 : p ≠ 6 := by rintro rfl; norm_num at hp
    unfold SmallPrime
    omega

theorem smallPart_mul_largePart {r : ℕ} (hr : Squarefree r) :
    smallPart r * largePart r = r := by
  unfold smallPart largePart
  rw [prod_filter_mul_prod_filter_not, Nat.prod_primeFactors_of_squarefree hr]

theorem smallPart_dvd_thirty (r : ℕ) : smallPart r ∣ 30 := by
  have hs : r.primeFactors.filter SmallPrime ⊆ ({2,3,5} : Finset ℕ) := by
    intro p hp
    have hsp := (mem_filter.mp hp).2
    rcases hsp with rfl | rfl | rfl <;> simp
  have hd := prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hs
  have h30 : ∏ p ∈ ({2,3,5} : Finset ℕ), p = 30 := by norm_num
  unfold smallPart
  rw [← h30]
  exact hd

theorem smallPart_le_thirty (r : ℕ) : smallPart r ≤ 30 :=
  Nat.le_of_dvd (by norm_num) (smallPart_dvd_thirty r)

theorem smallPart_squarefree (r : ℕ) : Squarefree (smallPart r) :=
  Squarefree.squarefree_of_dvd (smallPart_dvd_thirty r) (by decide +kernel)

theorem smallPart_coprime_largePart (r : ℕ) :
    Nat.Coprime (smallPart r) (largePart r) := by
  unfold smallPart largePart
  rw [Nat.coprime_prod_left_iff]
  intro p hp
  rw [Nat.coprime_prod_right_iff]
  intro q hq
  have hpData := mem_filter.mp hp
  have hqData := mem_filter.mp hq
  have hpp := Nat.prime_of_mem_primeFactors hpData.1
  have hqq := Nat.prime_of_mem_primeFactors hqData.1
  refine (Nat.coprime_primes hpp hqq).mpr ?_
  intro heq
  subst q
  exact hqData.2 hpData.2

theorem largePart_prime_geSeven {r p : ℕ} (hp : p.Prime) (hd : p ∣ largePart r) :
    7 ≤ p := by
  unfold largePart at hd
  obtain ⟨q,hq,hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime (fun p : ℕ => p)).1 hd
  have hqq := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqq).mp hpq
  subst q
  have hn := (mem_filter.mp hq).2
  exact le_of_not_gt fun hlt => hn ((smallPrime_iff_lt_seven hp).mpr hlt)

theorem smallPart_pos (r : ℕ) : 0 < smallPart r := by
  unfold smallPart
  exact prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos

theorem largePart_pos (r : ℕ) : 0 < largePart r := by
  unfold largePart
  exact prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos

instance smallPart_neZero (r : ℕ) : NeZero (smallPart r) := ⟨(smallPart_pos r).ne'⟩
instance largePart_neZero (r : ℕ) : NeZero (largePart r) := ⟨(largePart_pos r).ne'⟩

theorem normalizedTransform3_smallPart_crt {r : ℕ}
    (χ : AddChar (ZMod (smallPart r * largePart r)) ℂ)
    (A : Root (smallPart r * largePart r)) (d : ZMod (smallPart r * largePart r)) :
    normalizedTransform3 χ A d =
      normalizedTransform3 (PeriodFront.Gram.fstPart (smallPart_coprime_largePart r) χ)
        (split (smallPart_coprime_largePart r) A).1
        ((ZMod.chineseRemainder (smallPart_coprime_largePart r) d).1) *
      normalizedTransform3 (PeriodFront.Gram.sndPart (smallPart_coprime_largePart r) χ)
        (split (smallPart_coprime_largePart r) A).2
        ((ZMod.chineseRemainder (smallPart_coprime_largePart r) d).2) :=
  normalizedTransform3_crt (smallPart_coprime_largePart r) χ A d

section LocalBounds

variable {p : ℕ} [Fact p.Prime] (χ : AddChar (ZMod p) ℂ)

omit [Fact p.Prime] in
theorem threeHalfInv_norm : ‖threeHalfInv p‖ = ((p : ℝ) * Real.sqrt p)⁻¹ := by
  simp only [threeHalfInv, norm_inv, norm_mul, norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem threeHalfInv_norm_le : ‖threeHalfInv p‖ ≤ 1 := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hs : 1 ≤ Real.sqrt p := Real.one_le_sqrt.mpr hp
  have hprod : 1 ≤ (p : ℝ) * Real.sqrt p := by
    nlinarith [Real.sqrt_nonneg (p : ℝ)]
  rw [threeHalfInv_norm]
  exact inv_le_one_of_one_le₀ hprod

omit [Fact p.Prime] in
private theorem totient_div_sqrt_le : (Nat.totient p : ℝ) / Real.sqrt p ≤ Real.sqrt p := by
  calc
    _ ≤ (p : ℝ) / Real.sqrt p :=
      div_le_div_of_nonneg_right (by exact_mod_cast (Nat.totient_le p : p.totient ≤ p))
        (Real.sqrt_nonneg _)
    _ = _ := Real.div_sqrt

theorem normalizedTransform3_norm_le (hi : Function.Injective χ)
    (A : Root p) (d : ZMod p) : ‖normalizedTransform3 χ A d‖ ≤ Real.sqrt p + 1 := by
  by_cases hd : d = 0
  · subst d
    rw [normalizedTransform3_zero χ hi, norm_neg]
    have hs := Real.sqrt_nonneg (p : ℝ)
    linarith [threeHalfInv_norm_le (p := p)]
  · have hu : IsUnit d := isUnit_iff_ne_zero.mpr hd
    rw [← hu.unit_spec, normalizedTransform3_nonzero χ hi]
    calc
      ‖trace2 χ (-A/hu.unit) - threeHalfInv p‖ ≤
          ‖trace2 χ (-A/hu.unit)‖ + ‖threeHalfInv p‖ := norm_sub_le _ _
      _ ≤ (Nat.totient p : ℝ) / Real.sqrt p + 1 :=
        add_le_add (trace2_norm_le χ (-A/hu.unit)) (threeHalfInv_norm_le (p := p))
      _ ≤ Real.sqrt p + 1 := add_le_add (totient_div_sqrt_le (p := p)) (le_refl 1)

end LocalBounds

theorem smallPrime_normalizedTransform3_norm_le {p : ℕ} [Fact p.Prime] (hp : SmallPrime p)
    (χ : AddChar (ZMod p) ℂ) (hi : Function.Injective χ) (A : Root p) (d : ZMod p) :
    ‖normalizedTransform3 χ A d‖ ≤ Real.sqrt 5 + 1 := by
  have hp5 : (p : ℝ) ≤ 5 := by exact_mod_cast smallPrime_le_five hp
  exact (normalizedTransform3_norm_le χ hi A d).trans
    (add_le_add (Real.sqrt_le_sqrt hp5) (le_refl 1))

#print axioms smallPrime_prime
#print axioms threeHalfInv_norm
#print axioms threeHalfInv_norm_le
#print axioms normalizedTransform3_norm_le
#print axioms smallPrime_normalizedTransform3_norm_le

#print axioms smallPrime_le_five
#print axioms smallPrime_iff_lt_seven
#print axioms smallPart_mul_largePart
#print axioms smallPart_dvd_thirty
#print axioms smallPart_le_thirty
#print axioms smallPart_squarefree
#print axioms smallPart_coprime_largePart
#print axioms largePart_prime_geSeven
#print axioms smallPart_pos
#print axioms largePart_pos
#print axioms normalizedTransform3_smallPart_crt
end PrimeGap37.ExtW6
end

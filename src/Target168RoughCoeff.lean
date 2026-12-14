import Target168RoughBlock

/-! target168_rough_integer.md §§2,5. Signed coefficient caps under
    truncated products. Bounds are only needed through the read position. -/
open Finset
namespace PrimeGap37.RoughPack
variable {b n : ℕ} {P : Polynomial ℤ} {z : ℤ}

def Small (P : Polynomial ℤ) (n : ℕ) (a : ℤ) : Prop :=
  ∀ i ≤ n, |P.coeff i| ≤ a

variable {Q : Polynomial ℤ} {a c : ℤ}
theorem Small.nonneg (h : Small P n a) : 0 ≤ a := (abs_nonneg _).trans (h 0 (Nat.zero_le _))

theorem Small.weaken (h : Small P n a) (hac : a ≤ c) : Small P n c :=
  fun i hi => (h i hi).trans hac

theorem Small.add (hp : Small P n a) (hq : Small Q n c) : Small (P+Q) n (a+c) := by
  intro i hi
  rw [Polynomial.coeff_add]
  exact (abs_add_le _ _).trans (add_le_add (hp i hi) (hq i hi))

theorem Small.mul (hp : Small P n a) (hq : Small Q n c) :
    Small (P*Q) n (((n:ℤ)+1)*(a*c)) := by
  intro i hi
  rw [Polynomial.coeff_mul]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (show (i:ℤ)+1 ≤ n+1 by omega) (mul_nonneg hp.nonneg hq.nonneg)))
  have hs : ((antidiagonal i).card:ℤ) = i+1 := by simp
  rw [←hs,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun z hz => ?_
  have he := mem_antidiagonal.mp hz
  rw [abs_mul]
  exact mul_le_mul (hp z.1 (by omega)) (hq z.2 (by omega)) (abs_nonneg _) hp.nonneg

theorem Small.times (hp : Small P n a) (j : ℕ) : Small (j • P) n (j*a) := by
  intro i hi
  rw [Polynomial.coeff_smul,nsmul_eq_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hp i hi) (Int.natCast_nonneg _)

theorem Small.pow (hp : Small P n a) (k : ℕ) :
    Small (P^k) n ((((n:ℤ)+1)*a)^k) := by
  induction k with
  | zero =>
    intro i _
    rw [pow_zero,pow_zero,Polynomial.coeff_one]
    split <;> norm_num
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact (ih.mul hp).weaken (le_of_eq (by ring))

theorem Small.sum {ι : Type} {s : Finset ι} {f : ι → Polynomial ℤ}
    (hf : ∀ i ∈ s, Small (f i) n a) :
    Small (∑ i ∈ s, f i) n (s.card*a) := by
  intro j hj
  rw [Polynomial.finsetSum_coeff,←nsmul_eq_mul,←sum_const]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => hf i hi _ hj)

theorem recover (P : Polynomial ℤ) (hb : 1 < b)
    (hz : z ≡ P.eval (b:ℤ) [ZMOD (b:ℤ)^(n+1)])
    (hs : Small P n a) (ha : a < ((b/2:ℕ):ℤ)) :
    center b n z = P.coeff n :=
  read_coeff P hb hz fun i hi => (hs i hi).trans_lt ha

#print axioms Small.nonneg
#print axioms Small.weaken
#print axioms Small.add
#print axioms Small.mul
#print axioms Small.times
#print axioms Small.pow
#print axioms Small.sum
#print axioms recover
end PrimeGap37.RoughPack

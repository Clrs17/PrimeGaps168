import Target168PreUXDivisors
import Target168SwitchStoppingIdentity

/-! target168_rough_inverse.md §4 and SY 80_proof L1849-1853.
Exact first crossing for U1,U2 and the single inversion column.
A is the marked integer coefficient. No squarefree test on the
quotient or on the product of the two convolution sides. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open SwitchStopping
open ExtQ (factorProduct)
variable {m t d p : ℕ} {B Z : ℝ}

theorem lift_index (ht : 0 < t) (f : ℕ → ℕ → ℝ) (m : ℕ) :
    (∑ d ∈ m.divisors, if t ∣ m/d then f d (m/d/t) else 0) =
      ∑ y ∈ m.divisors, if t ∣ y then f (y/t) (m/y) else 0 := by
  rw [←sum_filter,←sum_filter]
  refine sum_bij (fun d _ => d*t) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    obtain ⟨hd,hm⟩ := Nat.mem_divisors.mp hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hd).mp h,hm⟩,
      dvd_mul_left _ _⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right ht h
  · intro y hy
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    obtain ⟨hd,hm⟩ := Nat.mem_divisors.mp hy
    have hd' := dvd_trans (Nat.div_dvd_of_dvd h) hd
    have he := Nat.div_mul_cancel h
    exact ⟨y/t,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd',hm⟩,
      (Nat.dvd_div_iff_mul_dvd hd').mpr (by rwa [he])⟩,he⟩
  · intro d _
    rw [Nat.mul_div_cancel _ ht,Nat.div_div_eq_div_mul]

def roughQ (Z : ℝ) (w : ℕ) : ℝ :=
  ((∏ q ∈ smallPrimes Z, if q ∣ w then (0:ℤ) else 1):ℤ)

def after (Z : ℝ) (p w : ℕ) : ℝ :=
  if ∀ q, q.Prime → q ∣ w → ¬(p < q ∧ (q:ℝ) < Z) then 1 else 0

def before (Z : ℝ) (p : ℕ) : Finset (Finset ℕ) :=
  ((smallPrimes Z).filter fun q => q < p).powerset

def freeHead (A : ℕ → ℝ) (B : ℝ) (S : Finset ℕ) (d : ℕ) : ℝ :=
  if ((d * factorProduct S : ℕ):ℝ) < B then
    A d * (ArithmeticFunction.moebius (factorProduct S):ℤ) else 0

def crossHead (A : ℕ → ℝ) (B : ℝ) (p : ℕ) (S : Finset ℕ) (d : ℕ) : ℝ :=
  if ((d * factorProduct S : ℕ):ℝ) < B ∧ B ≤ ((d * factorProduct S * p : ℕ):ℝ) then
    A d * (-(ArithmeticFunction.moebius (factorProduct S):ℤ) : ℤ) else 0

def freeCoeff (A : ℕ → ℝ) (Z B : ℝ) (y : ℕ) : ℝ :=
  ∑ S ∈ (smallPrimes Z).powerset, if factorProduct S ∣ y then
      freeHead A B S (y / factorProduct S) else 0

def crossCoeff (A : ℕ → ℝ) (Z B : ℝ) (p y : ℕ) : ℝ :=
  ∑ S ∈ before Z p, if factorProduct S * p ∣ y then
      crossHead A B p S (y / (factorProduct S * p)) else 0

theorem cross_pred {S : Finset ℕ} (hp : p ∈ smallPrimes Z) (hS : S ∈ before Z p)
    (hw : factorProduct S * p ∣ m) :
    (∀ q ∈ (smallPrimes Z).filter (fun x => p < x), ¬q ∣ m) ↔
    (∀ q, q.Prime → q ∣ m / (factorProduct S*p) → ¬(p < q ∧ (q:ℝ) < Z)) := by
  have h := remaining_indicator Z p (factorProduct S) (m/(factorProduct S*p))
    (mem_smallPrimes.mp hp).1 (largest_prime_lt Z p S (mem_powerset.mp hS))
  rwa [Nat.mul_div_cancel' hw] at h

theorem free_pos {S : Finset ℕ} (h : S ∈ (smallPrimes Z).powerset) : 0 < factorProduct S :=
  prod_pos fun _ hp => (mem_smallPrimes.mp (mem_powerset.mp h hp)).1.pos

theorem cross_pos {S : Finset ℕ} (hp : p ∈ smallPrimes Z) (hS : S ∈ before Z p) :
    0 < factorProduct S * p :=
  Nat.mul_pos (free_pos (Z:=Z) (mem_powerset.mpr
    ((mem_powerset.mp hS).trans (filter_subset _ _)))) (mem_smallPrimes.mp hp).1.pos

theorem stopped_point (A : ℕ → ℝ) (hA : ∀ d, A d ≠ 0 → (d:ℝ) < B) (d w : ℕ) :
    A d * roughQ Z w =
      (∑ p ∈ smallPrimes Z, ∑ S ∈ before Z p,
        if factorProduct S*p ∣ w then
          crossHead A B p S d * after Z p (w/(factorProduct S*p)) else 0) +
      (∑ S ∈ (smallPrimes Z).powerset, if factorProduct S ∣ w then
        freeHead A B S d * (1:ℝ) else 0) := by
  by_cases hd : A d = 0
  · simp [crossHead,freeHead,hd]
  rw [roughQ,stopping_identity Z B d w (hA d hd),Int.cast_add,mul_add,Int.cast_sum,
    Int.cast_sum,mul_sum,mul_sum]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun p hp => ?_
    rw [Int.cast_sum,mul_sum]
    refine sum_congr rfl fun S hS => ?_
    by_cases hw : factorProduct S*p ∣ w
    · have he := cross_pred hp (show S ∈ before Z p from hS) hw
      change (∏ q ∈ S,q)*p ∣ w at hw
      unfold factorProduct at he
      unfold crossHead after factorProduct
      simp only [hw,ite_true,and_true,he,Int.cast_ite,Int.cast_mul,Int.cast_zero,Int.cast_one]
      split_ifs <;> simp
    · unfold crossHead factorProduct
      change ¬(∏ q ∈ S,q)*p ∣ w at hw
      simp [hw]
  refine sum_congr rfl fun S _ => ?_
  unfold freeHead factorProduct
  split_ifs <;> simp_all only [Int.cast_zero,mul_zero,mul_one] <;> tauto

#print axioms SwitchStopping.stopping_identity
#print axioms lift_index
#print axioms stopped_point
end PrimeGap37.PreUX

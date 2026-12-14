import Target168PreUXFamily

/-! Bound the entire panel at an integer using divisors. The number
of cells is paid only in the signed distribution estimates. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open Helmert ExtY
open Helmert.Box (Owner)
open SwitchStopping
open PreX (divisorWeight)
variable {R x m n y z b : ℕ} {i : Owner} {Z B M : ℝ} {A : ℕ → ℝ}

theorem head_sum_bound (hM : 0 ≤ M) (hm : 0 < m)
    (hA : ∀ d, d ∣ m → |A d| ≤ M) (hy : y ∣ m) (Z B : ℝ) (R : ℕ) :
    (∑ b ∈ cells Z R, |frozenHead A Z B R b y|) ≤ tau m*(tau m*M) := by
  let P := (smallPrimes Z).filter fun p => p ∣ m
  have hp : (P.card:ℝ) ≤ tau m :=
    Nat.cast_le.mpr (card_le_card fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hm.ne'⟩)
  have hmap : ∀ p ∈ smallPrimes Z, bin R p ∈ cells Z R := fun _ h => mem_image_of_mem _ h
  refine le_trans (sum_le_sum (fun b _ =>
    abs_sum_le_sum_abs (fun p => crossCoeff A Z B p y) (cell Z R b))) ?_
  unfold cell
  rw [sum_fiberwise_of_maps_to hmap]
  rw [←sum_subset (show P ⊆ smallPrimes Z from filter_subset _ _) (fun p h h' => by
    rw [abs_eq_zero]
    by_contra he
    exact h' (mem_filter.mpr ⟨h,dvd_trans (cross_dvd A he) hy⟩))]
  refine (sum_le_sum (fun p _ => cross_bound hM hm hA hy Z B p)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have ht : 0 ≤ tau m := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_right hp (by positivity)

theorem own_bound (F G : ℕ → ℝ) (U : Finset (ℕ × ℕ)) (R x y z : ℕ)
    (hg : |G z| ≤ 1) :
    |∑ u ∈ U, axis F R x u.1 y * axis G R x u.2 z| ≤ |F y| := by
  by_cases hy : y ∈ Icc 1 (2*x)
  swap
  · simp [axis,slab,hy]
  by_cases hz : z ∈ Icc 1 (2*x)
  swap
  · simp [axis,slab,hz]
  rw [own_sum hy hz]
  split
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hg
  rw [abs_zero]
  exact abs_nonneg _

theorem family_bound (hM : 0 ≤ M) (hm : 0 < m)
    (hA : ∀ d, d ∣ m → |A d| ≤ M) (Z B : ℝ) (R x : ℕ) (i : Owner) :
    |∑ b ∈ keys i x R A Z B, value x R A Z B b m| ≤ tau m^3*M := by
  rw [key_sum]
  unfold box conv
  have hh (p : ℕ) := sum_comm (s:=boxes i R x (frozenHead A Z B R p)) (t:=m.divisors)
    (f:=fun u d => axis (frozenHead A Z B R p) R x u.1 d *
      axis (frozenAfter Z R p) R x u.2 (m/d))
  simp_rw [hh]
  rw [sum_comm,show tau m^3*M = tau m*(tau m*(tau m*M)) by ring]
  refine bound_by_card _ _ fun y hy => ?_
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans
    (head_sum_bound hM hm hA (Nat.mem_divisors.mp hy).1 Z B R))
  intro p _
  exact own_bound _ _ _ _ _ _ _ (by unfold frozenAfter; split <;> norm_num)

theorem family_divisor {r : ℕ} (hl : 1 ≤ Real.log x) (hm : 0 < m)
    (hA : ∀ d, d ∣ m → |A d| ≤ divisorWeight r (Real.log x) d)
    (Z B : ℝ) (R : ℕ) (i : Owner) :
    |∑ b ∈ keys i x R A Z B, value x R A Z B b m| ≤ divisorWeight (r+3) (Real.log x) m := by
  have ht : 0 ≤ tau m := Nat.cast_nonneg _
  have hlog := zero_le_one.trans hl
  have hf : ∀ d, d ∣ m → |A d| ≤ tau m^r*(Real.log x)^r := by
    intro d hd
    exact (hA _ hd).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (tau_mono hm hd) _) (by positivity))
  apply (family_bound (by positivity) hm hf Z B R x i).trans
  change _ ≤ tau m^(r+3)*(Real.log x)^(r+3)
  rw [pow_add,pow_add]
  calc
    _ = tau m ^ r * tau m ^ 3 * ((Real.log x)^r*1) := by ring
    _ ≤ _ := by gcongr; exact one_le_pow₀ hl

#print axioms head_sum_bound
#print axioms family_bound
#print axioms family_divisor
end PrimeGap37.PreUX

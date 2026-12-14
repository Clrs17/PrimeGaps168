import Target168RoughRoundedRate

/-! target168_rough_integer.md §9. The 40-face polynomial is read once.
    Its value at 1 accounts for every pair of consecutive coefficients. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughCost
open RoughPrice (ticks sectionT units)
open RoughLookup (numer table)
variable {k j y i : ℕ}

def roll0 : ℕ := ∑ i ∈ range 40, radix^(i+1)
def coeffAt (s : ℕ) := (roll0^36 >>> (192*s)) % radix
def countPair (i : ℕ) := coeffAt (2*i+1) + coeffAt (2*i+2)

attribute [local irreducible] count paired digit rate RoughPrice.physical
theorem roll_eq : roll0 = roll := by
  rw [roll,roll0]
  exact (Fin.sum_univ_eq_sum_range (fun a => radix^(a+1)) 40).symm

theorem coeff_eq (s : ℕ) : coeffAt s = digit s := by
  rw [coeffAt,digit,Nat.shiftRight_eq_div_pow,roll_eq,radix,pow_mul]

theorem pair_eq (i : ℕ) : countPair i = paired i := by
  rw [countPair,paired,coeff_eq,coeff_eq]

theorem all_dice : (∑ i ∈ range 720, paired i) = 40^36 := by
  have h := grouped (fun _ => (1:ℝ))
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
    mul_one] at h
  rw [by_pair 720,count_zero,Nat.cast_zero,zero_add] at h
  have h' : ((∑ i ∈ range 720, paired i):ℝ) = ((40^36:ℕ):ℝ) := by
    rw [h]
    refine sum_congr rfl fun i hi => ?_
    have hu := mem_range.mp hi
    rw [paired,verified_digit (by omega : 2*i+1 < 1441),
      verified_digit (by omega : 2*i+2 < 1441),Nat.cast_add]
  exact_mod_cast h'

theorem pair_bound (hi : i < 720) : |(paired i:ℤ)| ≤ 2^192 := by
  have h := single_le_sum (s:=range 720) (f:=paired) (fun a _ => Nat.zero_le _)
    (mem_range.mpr hi)
  rw [all_dice] at h
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast h.trans (by decide : 40^36 ≤ (2:ℕ)^192)

theorem rate_bound (hj : j ≤ 29140) : |rate j| ≤ 2^127 := by
  have h : |(scale:ℝ) * RoughPrice.physical j| ≤ 2^127 := by
    rw [abs_mul,abs_of_pos scale_pos]
    refine (mul_le_mul_of_nonneg_left (max_rate hj) scale_pos.le).trans ?_
    norm_num [scale,major]
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rw [rate_eq,abs_le]
  constructor
  · exact Int.le_floor.mpr (by norm_num at hl ⊢; exact hl)
  have h' := (Int.floor_le _).trans hu
  exact_mod_cast h'

theorem avg_bound (hy : y ≤ 1421) : |avgWord y| ≤ 2^319 := by
  rw [avgWord]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (i : ℕ) (hi : i ∈ range 720) :
      |(paired i:ℤ)*rate (20*y+i+1)| ≤ (paired i:ℤ) * 2^127 := by
    have hi' := mem_range.mp hi
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (rate_bound (by omega)) (Int.natCast_nonneg _)
  refine (sum_le_sum h).trans ?_
  rw [←sum_mul,←Nat.cast_sum,all_dice]
  decide +kernel

#print axioms roll_eq
#print axioms coeff_eq
#print axioms pair_eq
#print axioms all_dice
#print axioms pair_bound
#print axioms rate_bound
#print axioms avg_bound
end PrimeGap37.RoughCost
end

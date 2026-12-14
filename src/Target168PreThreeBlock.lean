import Target168PreThreeSlices
import Target168PreThreeMesh
/-! PrimeGaps186.lean, norm_fullDiscrepancy_weighted_prime_windows_le,
transport argument with a smooth integer in place of a prime.
Both masks are on the full product before transporting the unit. -/
noncomputable section
open Finset Filter PrimeGap186
open scoped Classical
namespace PrimeGap37.PreThree
open PreUX ExtU
set_option maxHeartbeats 2000000
variable {X R b j d n q r a : ℕ}

def block (X R b j d : ℕ) (g : ℕ → ℝ) : ℕ →₀ ℂ :=
  ∑ n ∈ sliceI X R b j d, Finsupp.single (d*n) ((g d:ℂ)*sample R j n)

theorem block_val (g : ℕ → ℝ) (hd : d ∈ Icc 1 (2*X)) (z : ℕ) :
    block X R b j d g z =
      if z ∈ slab R X b ∧ d ∣ z then (g d:ℂ)*sample R j (z/d) else 0 := by
  rw [block,Finsupp.finsetSum_apply]
  have hd' := (mem_Icc.mp hd).1
  by_cases h : z ∈ slab R X b ∧ d ∣ z
  · rw [ite_eq_left h]
    have hz := mem_Icc.mp (mem_filter.mp h.1).1
    by_cases hs : sample R j (z/d) = 0
    · rw [hs,Complex.ofReal_zero,mul_zero]
      refine sum_eq_zero fun n hn => Finsupp.single_eq_of_ne ?_
      rintro rfl
      rw [Nat.mul_div_cancel_left _ hd'] at hs
      exact (mem_filter.mp (mem_filter.mp hn).1).2 hs
    have hv : z/d ∈ sliceI X R b j d := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hz.1 h.2) hd',
        (Nat.div_le_self _ _).trans hz.2⟩,hs⟩,by rw [Nat.mul_div_cancel' h.2]; exact h.1⟩
    rw [sum_eq_single_of_mem _ hv]
    · rw [Nat.mul_div_cancel' h.2,Finsupp.single_eq_same]
    intro n _ hn
    exact Finsupp.single_eq_of_ne fun he => hn (by rw [he,Nat.mul_div_cancel_left _ hd'])
  rw [ite_eq_right h]
  refine sum_eq_zero fun n hn => Finsupp.single_eq_of_ne ?_
  rintro rfl
  exact h ⟨(mem_filter.mp hn).2,dvd_mul_right _ _⟩

theorem block_sum (X R b j : ℕ) (g : ℕ → ℝ) :
    side (conv g (sample R j)) R X b = ∑ d ∈ sliceD X R b j, block X R b j d g := by
  trans ∑ d ∈ Icc 1 (2*X), block X R b j d g
  · ext z
    rw [side_val,axis,Finsupp.finsetSum_apply]
    by_cases h : z ∈ slab R X b
    · have hz := mem_Icc.mp (mem_filter.mp h).1
      have he : z.divisors = (Icc 1 (2*X)).filter (fun d => d ∣ z) := by
        ext d
        rw [Nat.mem_divisors,mem_filter]
        exact ⟨fun hd => ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd.1 hz.1,
          (Nat.le_of_dvd hz.1 hd.1).trans hz.2⟩,hd.1⟩,fun hd => ⟨hd.2,(show 0 < z from hz.1).ne'⟩⟩
      rw [ite_eq_left h,conv,he,Complex.ofReal_sum,sum_filter]
      exact sum_congr rfl fun d hd => by rw [block_val g hd];simp [h]
    rw [ite_eq_right h,Complex.ofReal_zero]
    exact (sum_eq_zero fun d hd => by rw [block_val g hd];simp [h]).symm
  rw [sliceD,portions,sum_filter]
  refine sum_congr rfl fun d _ => ?_
  split
  · rfl
  next h =>
    rw [block,sliceI,not_nonempty_iff_eq_empty.mp h,sum_empty]

#print axioms block_val
#print axioms block_sum
end PrimeGap37.PreThree
end

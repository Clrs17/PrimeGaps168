import Target168PreUXScale
import Target168PreUXEdges
import Target168PreUXMass
import Target168PreUJoinedEighth

/-! Restrict the actual crossing coefficient to one of its cells.
The coefficient exponent is fixed before either orientation. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open PeriodFront.Outer (supported)
open PreX (divisorWeight)
variable {R x y b n : ℕ} {A : ℕ → ℝ} {Z B Y : ℝ}

theorem slab_support (hR : 4 ≤ R) (hy : y ∈ slab R x b)
    (hl : Y ≤ y) (hu : (y:ℝ) ≤ 2*Y)
    (hA : ∀ n, 0 < n → |A n| ≤ divisorWeight 3 (Real.log x) n) :
    supported x Y (1/2) 4 1 3 (side A R x b) := by
  intro n hn
  have hh := side_support hn
  have hs := bin_rel hR ((mem_filter.mp hh).2.trans (mem_filter.mp hy).2.symm)
  have h4 : (4:ℝ) ≤ R := by exact_mod_cast hR
  have h2 : 2/(R:ℝ) ≤ 1/2 := (div_le_iff₀ (by linarith : (0:ℝ) < R)).mpr (by linarith)
  have h := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α:=ℝ) y)
  refine ⟨by linarith [hs.1],by linarith [hs.2,Nat.cast_nonneg (α:=ℝ) y],?_⟩
  rw [side_val,axis,ite_eq_left hh,Complex.norm_real,Real.norm_eq_abs,one_mul]
  exact hA n (mem_Icc.mp (mem_filter.mp hh).1).1

theorem head_axis (hl : 1 ≤ Real.log x) (hb : b ∈ cells Z R)
    (hA : ∀ n, 0 < n → |A n| ≤ divisorWeight 1 (Real.log x) n) (hn : 0 < n) :
    |frozenHead A Z B R b n| ≤ divisorWeight 3 (Real.log x) n := by
  have ht : 0 ≤ tau n := Nat.cast_nonneg _
  have h0 := zero_le_one.trans hl
  have hd : ∀ d, d ∣ n → |A d| ≤ tau n * Real.log x := by
    intro d h
    have hd' := hA d (Nat.pos_of_dvd_of_pos h hn)
    rw [divisorWeight,pow_one,pow_one] at hd'
    exact hd'.trans (mul_le_mul_of_nonneg_right (tau_mono hn h) h0)
  refine (single_le_sum (f:=fun c => |frozenHead A Z B R c n|)
    (fun _ _ => abs_nonneg _) hb).trans ((head_sum_bound (by positivity) hn hd
      (dvd_refl n) Z B R).trans ?_)
  change tau n*(tau n*(tau n*Real.log x)) ≤ tau n^3 * Real.log x^3
  rw [show tau n*(tau n*(tau n*Real.log x)) = tau n^3*Real.log x by ring]
  exact mul_le_mul_of_nonneg_left (by simpa only [pow_one] using pow_le_pow_right₀ hl (show 1 ≤ 3 by omega)) (by positivity)

theorem after_axis (hl : 1 ≤ Real.log x) (hn : 0 < n) :
    |frozenAfter Z R b n| ≤ divisorWeight 3 (Real.log x) n := by
  have ht : (1:ℝ) ≤ n.divisors.card := by
    exact_mod_cast (show 1 ≤ n.divisors.card from
      card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩⟩)
  exact le_trans (by unfold frozenAfter; split <;> norm_num : |frozenAfter Z R b n| ≤ 1)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht) (one_le_pow₀ hl))

#print axioms slab_support
#print axioms head_axis
#print axioms after_axis
end PrimeGap37.PreUX

import Target168PreHighTriple
/-! The surviving common loss on each ordered triple after the root,
with the same normalization for the two central terms. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

def fee (t : Triple) :=
  (b t : ℝ)^(-(14:ℝ)/9) * (hi t : ℝ)^(-(17:ℝ)/36)
def keyPrice (u : ℕ × ℕ) := 1/(u.1:ℝ)*(1/u.2)

theorem fee_le (t : Triple) : fee t ≤ keyPrice (tag t) := by
  have h1 : (1:ℝ) ≤ b t := by exact_mod_cast b_pos t
  have h2 : (1:ℝ) ≤ k t := by exact_mod_cast k_pos t
  have h3 : (1:ℝ) ≤ hi t := by exact_mod_cast hi_pos t
  have h4 := zero_lt_one.trans_le h2
  have h5 := zero_lt_one.trans_le h3
  have hc : (k t:ℝ)^3 ≤ (hi t:ℝ) := by exact_mod_cast k_cube t
  have h6 : (k t:ℝ) ≤ (hi t:ℝ)^((17:ℝ)/36) := by
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hc (by norm_num :
      (0:ℝ) ≤ 17/36))
    rw [← Real.rpow_natCast_mul h4.le]
    exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le h2 (by norm_num))
  change _ ≤ 1/(b t:ℝ)*(1/k t)
  rw [fee,neg_div,neg_div,Real.rpow_neg (zero_le_one.trans h1),Real.rpow_neg h5.le,
    ← one_div,← one_div]
  have hb := (Real.rpow_one (b t:ℝ)).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1:ℝ) ≤ 14/9))
  exact mul_le_mul (one_div_le_one_div_of_le (zero_lt_one.trans_le h1) hb)
    (one_div_le_one_div_of_le h4 h6) (by positivity) (by positivity)

theorem high_index (M : ExtT.Physical) (h : Fourier) :
    M.index (hi (triple M h)) = M.index (h.P M) - M.index (h.A M) := by
  have he := index_mul M (h.A_pos M) (hi_pos (triple M h))
  change M.index (h.A M * (h.P M / h.A M)) = _ at he
  rw [Nat.mul_div_cancel' (h.A_dvd M)] at he
  rw [he]
  ring

theorem fee_eq (M : ExtT.Physical) (h : Fourier) :
    (M.x:ℝ)^retained M h = (M.x:ℝ)^(-ExtV.saving) * fee (triple M h) := by
  have hx := base_pos M
  let t := triple M h
  have h1 := index_rpow M (b_pos t)
  have h2 := index_rpow M (hi_pos t)
  rw [fee,← h1,← h2,← Real.rpow_mul hx.le,← Real.rpow_mul hx.le,
    ← Real.rpow_add hx,← Real.rpow_add hx]
  congr 1
  rw [retained,← high_index M h]
  change -ExtV.saving - 14*M.index (b t)/9 - 17*M.index (hi t)/36 = _
  ring
#print axioms fee_le
#print axioms high_index
#print axioms fee_eq

end PrimeGap37.PreDiv
end


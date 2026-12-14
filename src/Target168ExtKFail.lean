import Target168ExtKGram

open Finset
open scoped Classical BigOperators
noncomputable section
namespace PrimeGap37.ExtK
open PrimeGap37.Helmert
open PrimeGap37.RoughCost

def cap (r : Fin 3) : ℤ :=
  if r = 0 then 14166613770086 else if r = 1 then 550074124623 else 22110132198

def integerBound (r : Fin 3) : Prop :=
  500 * 1458 * 87946982652 * 10 ^ 24 * T (U r) ≤
    5000 * (RoughCost.dDiv : ℤ) * cap r

theorem scaled_T_le (r : Fin 3) (hL : integerBound r) :
    500 * ExtB.S * 87946982652 * ((T (U r) : ℝ) / (RoughCost.dDiv : ℝ)) ≤
      (cap r : ℝ) / 10 ^ 24 := by
  have hR : (500 : ℝ) * 1458 * 87946982652 * 10 ^ 24 * (T (U r) : ℝ) ≤
      5000 * (RoughCost.dDiv : ℝ) * (cap r : ℝ) := by
    exact_mod_cast hL
  have hd : 0 < (RoughCost.dDiv : ℝ) := RoughCost.dDiv_pos
  have hS : ExtB.S = 1458 / 5000 := by norm_num [ExtB.S, ExtB.h]
  rw [hS]
  calc
    500 * (1458 / 5000) * 87946982652 * ((T (U r) : ℝ) / (RoughCost.dDiv : ℝ)) =
        (500 * 1458 * 87946982652 * (T (U r) : ℝ)) /
          (5000 * (RoughCost.dDiv : ℝ)) := by
      field_simp [hd.ne']
    _ ≤ (cap r : ℝ) / 10 ^ 24 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      convert hR using 1 <;> ring

theorem cap_weighted_sum :
    cap 0 + cap 1 + 43 * cap 2 = 15667423579223 := by
  norm_num [cap]

theorem cap_weighted_lt :
    cap 0 + cap 1 + 43 * cap 2 < 15667425000000 := by
  norm_num [cap]

theorem fail_le_tinyMass
    (h0 : integerBound 0) (h1 : integerBound 1) (h2 : integerBound 2) :
    RoughChoice.fail ≤ RoughBook.tinyMass := by
  have hS : 0 ≤ ExtB.S := by norm_num [ExtB.S, ExtB.h]
  have hD : ExtB.D ExtB.b0 + ExtB.D ExtB.b1 + 43 * ExtB.D ExtB.b2 ≤
      (T (U 0) : ℝ) / (RoughCost.dDiv : ℝ) +
      (T (U 1) : ℝ) / (RoughCost.dDiv : ℝ) +
      43 * ((T (U 2) : ℝ) / (RoughCost.dDiv : ℝ)) :=
    add_le_add (add_le_add D_b0_le D_b1_le)
      (mul_le_mul_of_nonneg_left D_b2_le (by norm_num))
  have hs0 := scaled_T_le 0 h0
  have hs1 := scaled_T_le 1 h1
  have hs2 := scaled_T_le 2 h2
  calc RoughChoice.fail
      ≤ 500 * ExtB.S * Real.exp 25.2 *
          (ExtB.D ExtB.b0 + ExtB.D ExtB.b1 + 43 * ExtB.D ExtB.b2) := ExtB.fail_bound
    _ ≤ 500 * ExtB.S * 87946982652 *
          (ExtB.D ExtB.b0 + ExtB.D ExtB.b1 + 43 * ExtB.D ExtB.b2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ExtC.exp_252_lt.le (mul_nonneg (by norm_num) hS))
          ExtB.D_grouped_nonneg
    _ ≤ 500 * ExtB.S * 87946982652 *
          ((T (U 0) : ℝ) / (RoughCost.dDiv : ℝ) +
           (T (U 1) : ℝ) / (RoughCost.dDiv : ℝ) +
           43 * ((T (U 2) : ℝ) / (RoughCost.dDiv : ℝ))) :=
        mul_le_mul_of_nonneg_left hD
          (mul_nonneg (mul_nonneg (by norm_num) hS) (by norm_num))
    _ = 500 * ExtB.S * 87946982652 * ((T (U 0) : ℝ) / (RoughCost.dDiv : ℝ)) +
          500 * ExtB.S * 87946982652 * ((T (U 1) : ℝ) / (RoughCost.dDiv : ℝ)) +
          43 * (500 * ExtB.S * 87946982652 * ((T (U 2) : ℝ) / (RoughCost.dDiv : ℝ))) := by ring
    _ ≤ (cap 0 : ℝ) / 10 ^ 24 + (cap 1 : ℝ) / 10 ^ 24 +
          43 * ((cap 2 : ℝ) / 10 ^ 24) :=
        add_le_add (add_le_add hs0 hs1) (mul_le_mul_of_nonneg_left hs2 (by norm_num))
    _ ≤ RoughBook.tinyMass := by norm_num [cap, RoughBook.tinyMass]

#print axioms scaled_T_le
#print axioms cap_weighted_sum
#print axioms cap_weighted_lt
#print axioms fail_le_tinyMass

end PrimeGap37.ExtK
end

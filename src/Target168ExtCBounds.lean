import Mathlib

 

open scoped BigOperators
open Finset

namespace PrimeGap37.ExtC
noncomputable section

 
def hStep : ℝ := 1/5000

 
def center (r : Fin 3) : ℝ := if r = 0 then 3/400 else if r = 1 then 1/160 else 1/192

 
def cross (r : Fin 3) : ℕ := if r = 0 then 7 else if r = 1 then 5 else 4

 
def rInt (r : Fin 3) : ℕ :=
  if r = 0 then 6884357160212 else if r = 1 then 6389046840319 else 5841485278381

/-- r_- = r/10^13。 -/
def rLo (r : Fin 3) : ℝ := (rInt r : ℝ)/10^13

/-- r_+ = (r+1)/10^13。 -/
def rHi (r : Fin 3) : ℝ := ((rInt r + 1 : ℕ) : ℝ)/10^13

/-- d = 14h/b。 -/
def dExp (r : Fin 3) : ℝ := 14*hStep/center r

 
def logLo : ℝ := 263905732961/10^11

 
def rad : ℝ := 19/(18*((18:ℕ).factorial : ℝ))

theorem center_zero : center 0 = 3/400 := by simp [center]
theorem center_one : center 1 = 1/160 := by simp [center]
theorem center_two : center 2 = 1/192 := by simp [center]

theorem cross_zero : cross 0 = 7 := by simp [cross]
theorem cross_one : cross 1 = 5 := by simp [cross]
theorem cross_two : cross 2 = 4 := by simp [cross]

theorem rInt_zero : rInt 0 = 6884357160212 := by simp [rInt]
theorem rInt_one : rInt 1 = 6389046840319 := by simp [rInt]
theorem rInt_two : rInt 2 = 5841485278381 := by simp [rInt]

theorem rLo_zero : rLo 0 = (6884357160212:ℝ)/10^13 := by norm_num [rLo, rInt]
theorem rLo_one : rLo 1 = (6389046840319:ℝ)/10^13 := by norm_num [rLo, rInt]
theorem rLo_two : rLo 2 = (5841485278381:ℝ)/10^13 := by norm_num [rLo, rInt]

theorem rHi_zero : rHi 0 = ((6884357160212+1:ℕ):ℝ)/10^13 := by norm_num [rHi, rInt]
theorem rHi_one : rHi 1 = ((6389046840319+1:ℕ):ℝ)/10^13 := by norm_num [rHi, rInt]
theorem rHi_two : rHi 2 = ((5841485278381+1:ℕ):ℝ)/10^13 := by norm_num [rHi, rInt]

theorem center_pos (r : Fin 3) : 0 < center r := by
  fin_cases r <;> norm_num [center]

theorem dExp_zero : dExp 0 = 28/75 := by norm_num [dExp, hStep, center]
theorem dExp_one : dExp 1 = 56/125 := by norm_num [dExp, hStep, center]
theorem dExp_two : dExp 2 = 336/625 := by norm_num [dExp, hStep, center]

theorem dExp_pos (r : Fin 3) : 0 < dExp r := by
  fin_cases r <;> norm_num [dExp, hStep, center]

theorem rLo_pos (r : Fin 3) : 0 < rLo r := by
  fin_cases r <;> norm_num [rLo, rInt]

 
theorem abs_exp_sub_sum_le (x : ℝ) (hx : |x| ≤ 1) :
    |Real.exp x - (∑ m ∈ Finset.range 18, x ^ m / m.factorial)| ≤ rad := by
  have h := Real.exp_bound hx (by norm_num : 0 < 18)
  have h1 : |x| ^ 18 ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
  calc |Real.exp x - (∑ m ∈ Finset.range 18, x ^ m / m.factorial)|
      ≤ |x| ^ 18 * (((18:ℕ).succ : ℝ) / (((18:ℕ).factorial : ℝ) * 18)) := h
    _ ≤ 1 * (((18:ℕ).succ : ℝ) / (((18:ℕ).factorial : ℝ) * 18)) :=
        mul_le_mul_of_nonneg_right h1 (by norm_num)
    _ = rad := by norm_num [rad]

private theorem exp_neg_bounds_of (d : ℝ) (n : ℕ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hlo : (n:ℝ)/10^13 ≤ (∑ m ∈ Finset.range 18, (-d)^m/m.factorial) - rad)
    (hhi : (∑ m ∈ Finset.range 18, (-d)^m/m.factorial) + rad ≤ ((n+1:ℕ):ℝ)/10^13) :
    (n:ℝ)/10^13 ≤ Real.exp (-d) ∧ Real.exp (-d) ≤ ((n+1:ℕ):ℝ)/10^13 := by
  have h := abs_exp_sub_sum_le (-d) (by rw [abs_neg, abs_of_nonneg hd0]; exact hd1)
  have h2 := abs_le.mp h
  constructor <;> linarith

theorem exp_neg_dExp_bounds_zero :
    rLo 0 ≤ Real.exp (-dExp 0) ∧ Real.exp (-dExp 0) ≤ rHi 0 := by
  rw [dExp_zero, rLo_zero, rHi_zero]
  exact exp_neg_bounds_of (28/75) 6884357160212 (by norm_num) (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [rad])
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [rad])

theorem exp_neg_dExp_bounds_one :
    rLo 1 ≤ Real.exp (-dExp 1) ∧ Real.exp (-dExp 1) ≤ rHi 1 := by
  rw [dExp_one, rLo_one, rHi_one]
  exact exp_neg_bounds_of (56/125) 6389046840319 (by norm_num) (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [rad])
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [rad])

theorem exp_neg_dExp_bounds_two :
    rLo 2 ≤ Real.exp (-dExp 2) ∧ Real.exp (-dExp 2) ≤ rHi 2 := by
  rw [dExp_two, rLo_two, rHi_two]
  exact exp_neg_bounds_of (336/625) 5841485278381 (by norm_num) (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [rad])
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [rad])

 
theorem exp_neg_dExp_bounds (r : Fin 3) :
    rLo r ≤ Real.exp (-dExp r) ∧ Real.exp (-dExp r) ≤ rHi r := by
  fin_cases r
  · dsimp only; exact exp_neg_dExp_bounds_zero
  · dsimp only; exact exp_neg_dExp_bounds_one
  · dsimp only; exact exp_neg_dExp_bounds_two

/-- r_-^m > 1/14。 -/
theorem rLo_pow_gt (r : Fin 3) : 1/14 < rLo r ^ cross r := by
  fin_cases r <;> norm_num [rLo, rInt, cross]

/-- 1/14 > r_+^(m+1)。 -/
theorem rHi_pow_lt (r : Fin 3) : rHi r ^ (cross r + 1) < 1/14 := by
  fin_cases r <;> norm_num [rHi, rInt, cross]

 
theorem exp_logLo_lt : Real.exp logLo < 14 := by
  have hx : |logLo/4| ≤ 1 := by norm_num [logLo]
  have h := abs_exp_sub_sum_le (logLo/4) hx
  have hE : Real.exp (logLo/4) ≤
      (∑ m ∈ Finset.range 18, (logLo/4)^m/m.factorial) + rad := by
    linarith [(abs_le.mp h).2]
  have h4 : ((∑ m ∈ Finset.range 18, (logLo/4)^m/m.factorial) + rad)^4 < 14 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [logLo, rad]
  have hpow : Real.exp (logLo/4)^4 ≤
      ((∑ m ∈ Finset.range 18, (logLo/4)^m/m.factorial) + rad)^4 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hE 4
  have hmul : (4:ℕ) * (logLo/4) = logLo := by norm_num [logLo]
  rw [← hmul, Real.exp_nat_mul]
  exact lt_of_le_of_lt hpow h4

/-- L < log 14。 -/
theorem logLo_lt_log14 : logLo < Real.log 14 := by
  have h : Real.exp logLo < Real.exp (Real.log 14) := by
    rw [Real.exp_log (by norm_num)]
    exact exp_logLo_lt
  exact Real.exp_lt_exp.mp h

/-- exp 25.2 < 87946982652。 -/
theorem exp_252_lt : Real.exp 25.2 < 87946982652 := by
  have hx : |(25.2:ℝ)/32| ≤ 1 := by norm_num
  have h := abs_exp_sub_sum_le ((25.2:ℝ)/32) hx
  have hE : Real.exp ((25.2:ℝ)/32) ≤
      (∑ m ∈ Finset.range 18, ((25.2:ℝ)/32)^m/m.factorial) + rad := by
    linarith [(abs_le.mp h).2]
  have h32 : ((∑ m ∈ Finset.range 18, ((25.2:ℝ)/32)^m/m.factorial) + rad)^32 <
      87946982652 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [rad]
  have hpow : Real.exp ((25.2:ℝ)/32)^32 ≤
      ((∑ m ∈ Finset.range 18, ((25.2:ℝ)/32)^m/m.factorial) + rad)^32 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hE 32
  have hmul : (32:ℕ) * ((25.2:ℝ)/32) = 25.2 := by norm_num
  rw [← hmul, Real.exp_nat_mul]
  exact lt_of_le_of_lt hpow h32

#print axioms abs_exp_sub_sum_le
#print axioms exp_neg_dExp_bounds
#print axioms rLo_pow_gt
#print axioms rHi_pow_lt
#print axioms exp_logLo_lt
#print axioms logLo_lt_log14
#print axioms exp_252_lt

end
end PrimeGap37.ExtC

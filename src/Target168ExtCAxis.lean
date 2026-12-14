import Target168HelmCertReplayCurve
import Target168ExtCBounds

 

open Finset
open scoped BigOperators
open PrimeGap37.Helmert
open PrimeGap37.Helmert.SmallTail
open PrimeGap37.Helmert.Box (Owner)

namespace PrimeGap37.ExtC
noncomputable section

theorem step_eq : step = hStep := by norm_num [step, hStep]

 
theorem center_eq_block (r : Fin 3) : center r = block ⟨r.val, by omega⟩ := by
  fin_cases r <;> simp [center, block]

 
def Urow0 (j : ℕ) : ℕ :=
  if j = 0 then 271475083915594113344010014371495
  else if j = 1 then 187095360559051160397684560309841
  else if j = 2 then 129005345292391656561487157137892
  else if j = 3 then 89014104038587837153811508224250
  else if j = 4 then 61482705231436017070954490876082
  else if j = 5 then 42529106980560405730104906472942
  else if j = 6 then 29480772997534606959998437671896
  else if j = 7 then 23849653977868310133987673869002
  else 23828933797204476795220313510886

 
def Urow1 (j : ℕ) : ℕ :=
  if j = 0 then 262216290836782061285944825752990
  else if j = 1 then 167765580704505076123832270265399
  else if j = 2 then 107420579590827916339767484125431
  else if j = 3 then 68865875721372645300026052737859
  else if j = 4 then 44233094827704175896561736693657
  else if j = 5 then 28556066614675932324785489799056
  else 23828933797204476795220313510886

 
def Urow2 (j : ℕ) : ℕ :=
  if j = 0 then 251674926770090836664534584043555
  else if j = 1 then 147285441003135964920843616056656
  else if j = 2 then 86306476570567880706041466193628
  else if j = 3 then 50685704268176709753427952515480
  else if j = 4 then 29928691634501241362792075194207
  else 23828933797204476795220313510886

 
def U (r : Fin 3) (j : ℕ) : ℕ :=
  match r.val with
  | 0 => Urow0 j
  | 1 => Urow1 j
  | _ => Urow2 j

theorem U_zero (j : ℕ) : U 0 j = Urow0 j := by simp [U]
theorem U_one (j : ℕ) : U 1 j = Urow1 j := by simp [U]
theorem U_two (j : ℕ) : U 2 j = Urow2 j := by simp [U]

 
def A (r : Fin 3) (j : ℕ) : ℝ :=
  if j < cross r then (rHi r ^ j - rLo r ^ (j+1)) / dExp r
  else if j = cross r then
    (rHi r ^ cross r - 1/14) / dExp r + ((cross r : ℝ) + 1 - logLo / dExp r) / 14
  else 1/14

private lemma curve_antitone {b : ℝ} (hb : 0 < b) {s t : ℝ} (h : s ≤ t) :
    curve b t ≤ curve b s := by
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h ?_)
  exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hb.le

private lemma curve_pow (b : ℝ) (j : ℕ) :
    curve b ((j:ℝ)*step) = (Real.exp (-(14*step/b)))^j := by
  rw [curve, ← Real.exp_nat_mul]
  congr 1
  ring

private lemma curve_pow_succ (b : ℝ) (j : ℕ) :
    curve b (((j:ℝ)+1)*step) = (Real.exp (-(14*step/b)))^(j+1) := by
  have h : ((j:ℝ)+1) = ((j+1:ℕ):ℝ) := by push_cast; ring
  rw [h, curve_pow]

private theorem charge_div_le_of_lt {b : ℝ} (hb : 0 < b) {m j : ℕ} (hjm : j < m)
    (hstop : (m:ℝ)*step ≤ stop b) {rlo rhi : ℝ} (hrlo : 0 ≤ rlo)
    (hRlo : rlo ≤ Real.exp (-(14*step/b))) (hRhi : Real.exp (-(14*step/b)) ≤ rhi) :
    charge b j / step ≤ (rhi^j - rlo^(j+1))/(14*step/b) := by
  have hs : 0 < step := step_pos
  have hb' : b ≠ 0 := hb.ne'
  have hj1 : ((j:ℝ)+1)*step ≤ stop b := by
    have h1 : ((j:ℝ)+1) ≤ (m:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hjm
    calc ((j:ℝ)+1)*step ≤ (m:ℝ)*step := mul_le_mul_of_nonneg_right h1 hs.le
      _ ≤ stop b := hstop
  have hj0 : (j:ℝ)*step ≤ stop b := by
    have h1 : (j:ℝ) ≤ ((j:ℝ)+1) := by linarith
    calc (j:ℝ)*step ≤ ((j:ℝ)+1)*step := mul_le_mul_of_nonneg_right h1 hs.le
      _ ≤ stop b := hj1
  have hch : charge b j = b*(curve b ((j:ℝ)*step) - curve b (((j:ℝ)+1)*step))/14 := by
    rw [charge, primitive, primitive, min_eq_left hj0, min_eq_left hj1]
    ring
  rw [hch, curve_pow b j, curve_pow_succ b j]
  have hkey : (rhi^j - rlo^(j+1))/(14*step/b) = (rhi^j - rlo^(j+1))*(b/(14*step)) := by
    field_simp
  have hch2 : b*((Real.exp (-(14*step/b)))^j - (Real.exp (-(14*step/b)))^(j+1))/14/step =
      ((Real.exp (-(14*step/b)))^j - (Real.exp (-(14*step/b)))^(j+1))*(b/(14*step)) := by
    field_simp
  rw [hkey, hch2]
  have hmono : (Real.exp (-(14*step/b)))^j - (Real.exp (-(14*step/b)))^(j+1) ≤
      rhi^j - rlo^(j+1) := by
    have ha : (Real.exp (-(14*step/b)))^j ≤ rhi^j :=
      pow_le_pow_left₀ (Real.exp_pos _).le hRhi j
    have hc : rlo^(j+1) ≤ (Real.exp (-(14*step/b)))^(j+1) :=
      pow_le_pow_left₀ hrlo hRlo (j+1)
    linarith
  exact mul_le_mul_of_nonneg_right hmono (by positivity)

private theorem charge_div_le_of_eq {b : ℝ} (hb : 0 < b) (m : ℕ)
    (hlo : (m:ℝ)*step ≤ stop b) (hhi : stop b ≤ ((m:ℝ)+1)*step)
    {rhi L : ℝ} (hRhi : Real.exp (-(14*step/b)) ≤ rhi) (hL : L ≤ Real.log 14) :
    charge b m / step ≤ (rhi^m - 1/14)/(14*step/b) + ((m:ℝ)+1 - L/(14*step/b))/14 := by
  have hs : 0 < step := step_pos
  have hb' : b ≠ 0 := hb.ne'
  have hch : charge b m =
      b*(curve b ((m:ℝ)*step) - 1/14)/14 + (((m:ℝ)+1)*step - stop b)/14 := by
    rw [charge, primitive, primitive, min_eq_left hlo, min_eq_right hhi, curve_stop hb]
    ring
  rw [hch, curve_pow b m]
  have hch2 : (b*((Real.exp (-(14*step/b)))^m - 1/14)/14 +
        (((m:ℝ)+1)*step - stop b)/14)/step =
      ((Real.exp (-(14*step/b)))^m - 1/14)*(b/(14*step)) +
        (((m:ℝ)+1)*step - stop b)/(14*step) := by
    field_simp
  rw [hch2]
  have h1 : ((Real.exp (-(14*step/b)))^m - 1/14)*(b/(14*step)) ≤
      (rhi^m - 1/14)*(b/(14*step)) :=
    mul_le_mul_of_nonneg_right
      (by linarith [pow_le_pow_left₀ (Real.exp_pos _).le hRhi m]) (by positivity)
  have hstopL : L*b/14 ≤ stop b := by
    have h : L*(b/14) ≤ Real.log 14*(b/14) := mul_le_mul_of_nonneg_right hL (by positivity)
    have h2 : L*b/14 = L*(b/14) := by ring
    have h3 : stop b = Real.log 14*(b/14) := by rw [stop]; ring
    linarith
  have h2 : (((m:ℝ)+1)*step - stop b)/(14*step) ≤ ((m:ℝ)+1 - L/(14*step/b))/14 := by
    have hkey : ((m:ℝ)+1 - L/(14*step/b))/14 = (((m:ℝ)+1)*step - L*b/14)/(14*step) := by
      field_simp
    rw [hkey]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hkey2 : (rhi^m - 1/14)/(14*step/b) = (rhi^m - 1/14)*(b/(14*step)) := by field_simp
  rw [hkey2]
  linarith

private theorem charge_div_eq_of_gt {b : ℝ} (hb : 0 < b) {m j : ℕ} (hmj : m < j)
    (hhi : stop b ≤ ((m:ℝ)+1)*step) :
    charge b j / step = 1/14 := by
  have hs : 0 < step := step_pos
  have hj0 : stop b ≤ (j:ℝ)*step := by
    have h1 : ((m:ℝ)+1) ≤ (j:ℝ) := by exact_mod_cast hmj
    calc stop b ≤ ((m:ℝ)+1)*step := hhi
      _ ≤ (j:ℝ)*step := mul_le_mul_of_nonneg_right h1 hs.le
  have hj1 : stop b ≤ ((j:ℝ)+1)*step := by
    have h1 : (j:ℝ) ≤ ((j:ℝ)+1) := by linarith
    calc stop b ≤ (j:ℝ)*step := hj0
      _ ≤ ((j:ℝ)+1)*step := mul_le_mul_of_nonneg_right h1 hs.le
  have hch : charge b j = step/14 := by
    rw [charge, primitive, primitive, min_eq_right hj0, min_eq_right hj1, curve_stop hb]
    ring
  rw [hch]
  field_simp

 
theorem axis_le_bound {b : ℝ} (hb : 0 < b) (m : ℕ) (rlo rhi L : ℝ)
    (hrlo : 0 ≤ rlo) (hRlo : rlo ≤ Real.exp (-(14*step/b)))
    (hRhi : Real.exp (-(14*step/b)) ≤ rhi)
    (hmlo : 1/14 < rlo^m) (hmhi : rhi^(m+1) < 1/14) (hL : L ≤ Real.log 14) (j : ℕ) :
    axis b j ≤
      (if j < m then (rhi^j - rlo^(j+1))/(14*step/b)
       else if j = m then (rhi^m - 1/14)/(14*step/b) + ((m:ℝ)+1 - L/(14*step/b))/14
       else 1/14) + 1/500 := by
  have hcm : 1/14 < curve b ((m:ℝ)*step) := by
    rw [curve_pow b m]
    exact lt_of_lt_of_le hmlo (pow_le_pow_left₀ hrlo hRlo m)
  have hc1 : curve b (((m:ℝ)+1)*step) < 1/14 := by
    rw [curve_pow_succ b m]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le hRhi (m+1)) hmhi
  have hcs : curve b (stop b) = 1/14 := curve_stop hb
  have hlo : (m:ℝ)*step ≤ stop b := by
    by_contra h
    have h' : stop b ≤ (m:ℝ)*step := (not_le.mp h).le
    have hmono : curve b ((m:ℝ)*step) ≤ curve b (stop b) := curve_antitone hb h'
    linarith
  have hhi : stop b ≤ ((m:ℝ)+1)*step := by
    by_contra h
    have h' : ((m:ℝ)+1)*step ≤ stop b := (not_le.mp h).le
    have hmono : curve b (stop b) ≤ curve b (((m:ℝ)+1)*step) := curve_antitone hb h'
    linarith
  rw [axis]
  split_ifs with h1 h2
  · have h := charge_div_le_of_lt hb h1 hlo hrlo hRlo hRhi
    linarith
  · have h := charge_div_le_of_eq hb m hlo hhi hRhi hL
    have h' : charge b j / step ≤
        (rhi^m - 1/14)/(14*step/b) + ((m:ℝ)+1 - L/(14*step/b))/14 := by
      rw [h2]; exact h
    linarith
  · have hmj : m < j := Nat.lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
    have h := charge_div_eq_of_gt hb hmj hhi
    linarith

 
theorem cross_cell (r : Fin 3) :
    (cross r : ℝ)*step < stop (center r) ∧
      stop (center r) ≤ ((cross r : ℝ)+1)*step := by
  have hb : 0 < center r := center_pos r
  have hcm : 1/14 < curve (center r) ((cross r : ℝ)*step) := by
    rw [curve_pow (center r) (cross r), step_eq]
    exact lt_of_lt_of_le (rLo_pow_gt r)
      (pow_le_pow_left₀ (rLo_pos r).le (exp_neg_dExp_bounds r).1 (cross r))
  have hc1 : curve (center r) (((cross r : ℝ)+1)*step) < 1/14 := by
    rw [curve_pow_succ (center r) (cross r), step_eq]
    exact lt_of_le_of_lt
      (pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_dExp_bounds r).2 (cross r + 1))
      (rHi_pow_lt r)
  have hcs : curve (center r) (stop (center r)) = 1/14 := curve_stop hb
  constructor
  · by_contra h
    have h' : stop (center r) ≤ (cross r : ℝ)*step := not_lt.mp h
    have hmono : curve (center r) ((cross r : ℝ)*step) ≤ curve (center r) (stop (center r)) :=
      curve_antitone hb h'
    linarith
  · by_contra h
    have h' : ((cross r : ℝ)+1)*step ≤ stop (center r) := (not_le.mp h).le
    have hmono : curve (center r) (stop (center r)) ≤
        curve (center r) (((cross r : ℝ)+1)*step) := curve_antitone hb h'
    linarith

/-- axis (b_r) j ≤ A_{r,j} + 1/500。 -/
theorem axis_le_A (r : Fin 3) (j : ℕ) : axis (center r) j ≤ A r j + 1/500 := by
  have h := axis_le_bound (center_pos r) (cross r) (rLo r) (rHi r) logLo
    (rLo_pos r).le (by rw [step_eq]; exact (exp_neg_dExp_bounds r).1)
    (by rw [step_eq]; exact (exp_neg_dExp_bounds r).2)
    (rLo_pow_gt r) (rHi_pow_lt r) logLo_lt_log14.le j
  rw [step_eq] at h
  exact h

theorem Urow0_tail {j : ℕ} (hj : 7 < j) : Urow0 j = 23828933797204476795220313510886 := by
  unfold Urow0; split_ifs <;> omega

theorem Urow1_tail {j : ℕ} (hj : 5 < j) : Urow1 j = 23828933797204476795220313510886 := by
  unfold Urow1; split_ifs <;> omega

theorem Urow2_tail {j : ℕ} (hj : 4 < j) : Urow2 j = 23828933797204476795220313510886 := by
  unfold Urow2; split_ifs <;> omega

 
theorem A_le_U_zero (j : ℕ) : A 0 j + 1/500 ≤ (U 0 j : ℝ)/2^108 := by
  by_cases h0 : j < 7
  · interval_cases j <;>
      norm_num [A, U, Urow0, cross, rHi, rLo, rInt, dExp, hStep, center, logLo]
  · by_cases h1 : j = 7
    · subst h1
      norm_num [A, U, Urow0, cross, rHi, rLo, rInt, dExp, hStep, center, logLo]
    · have hA : A 0 j = 1/14 := by simp only [A, cross_zero, h0, h1, ite_false]
      rw [hA, U_zero, Urow0_tail (by omega)]
      norm_num

theorem A_le_U_one (j : ℕ) : A 1 j + 1/500 ≤ (U 1 j : ℝ)/2^108 := by
  by_cases h0 : j < 5
  · interval_cases j <;>
      norm_num [A, U, Urow1, cross, rHi, rLo, rInt, dExp, hStep, center, logLo]
  · by_cases h1 : j = 5
    · subst h1
      norm_num [A, U, Urow1, cross, rHi, rLo, rInt, dExp, hStep, center, logLo]
    · have hA : A 1 j = 1/14 := by simp only [A, cross_one, h0, h1, ite_false]
      rw [hA, U_one, Urow1_tail (by omega)]
      norm_num

theorem A_le_U_two (j : ℕ) : A 2 j + 1/500 ≤ (U 2 j : ℝ)/2^108 := by
  by_cases h0 : j < 4
  · interval_cases j <;>
      norm_num [A, U, Urow2, cross, rHi, rLo, rInt, dExp, hStep, center, logLo]
  · by_cases h1 : j = 4
    · subst h1
      norm_num [A, U, Urow2, cross, rHi, rLo, rInt, dExp, hStep, center, logLo]
    · have hA : A 2 j = 1/14 := by simp only [A, cross_two, h0, h1, ite_false]
      rw [hA, U_two, Urow2_tail (by omega)]
      norm_num

 
theorem A_le_U (r : Fin 3) (j : ℕ) : A r j + 1/500 ≤ (U r j : ℝ)/2^108 := by
  fin_cases r
  · exact A_le_U_zero j
  · exact A_le_U_one j
  · exact A_le_U_two j

 
private theorem ceil_eq_of {q : ℝ} {n : ℕ} (hn : 0 < n) (h1 : (n : ℝ) - 1 < q)
    (h2 : q ≤ (n : ℝ)) : Nat.ceil q = n := by
  refine (Nat.ceil_eq_iff hn.ne').mpr ⟨?_, h2⟩
  have h : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]
  linarith

private theorem Urow0_ceil (j : ℕ) : Nat.ceil ((A 0 j + 1/500) * 2^108) = Urow0 j := by
  by_cases h0 : j < 7
  · interval_cases j <;>
      exact ceil_eq_of (by norm_num [Urow0])
        (by norm_num [A, Urow0, cross, rHi, rLo, rInt, dExp, hStep, center, logLo])
        (by norm_num [A, Urow0, cross, rHi, rLo, rInt, dExp, hStep, center, logLo])
  · by_cases h1 : j = 7
    · subst h1
      exact ceil_eq_of (by norm_num [Urow0])
        (by norm_num [A, Urow0, cross, rHi, rLo, rInt, dExp, hStep, center, logLo])
        (by norm_num [A, Urow0, cross, rHi, rLo, rInt, dExp, hStep, center, logLo])
    · have hA : A 0 j = 1/14 := by simp only [A, cross_zero, h0, h1, ite_false]
      rw [hA, Urow0_tail (by omega)]
      exact ceil_eq_of (by norm_num) (by norm_num) (by norm_num)

private theorem Urow1_ceil (j : ℕ) : Nat.ceil ((A 1 j + 1/500) * 2^108) = Urow1 j := by
  by_cases h0 : j < 5
  · interval_cases j <;>
      exact ceil_eq_of (by norm_num [Urow1])
        (by norm_num [A, Urow1, cross, rHi, rLo, rInt, dExp, hStep, center, logLo])
        (by norm_num [A, Urow1, cross, rHi, rLo, rInt, dExp, hStep, center, logLo])
  · by_cases h1 : j = 5
    · subst h1
      exact ceil_eq_of (by norm_num [Urow1])
        (by norm_num [A, Urow1, cross, rHi, rLo, rInt, dExp, hStep, center, logLo])
        (by norm_num [A, Urow1, cross, rHi, rLo, rInt, dExp, hStep, center, logLo])
    · have hA : A 1 j = 1/14 := by simp only [A, cross_one, h0, h1, ite_false]
      rw [hA, Urow1_tail (by omega)]
      exact ceil_eq_of (by norm_num) (by norm_num) (by norm_num)

private theorem Urow2_ceil (j : ℕ) : Nat.ceil ((A 2 j + 1/500) * 2^108) = Urow2 j := by
  by_cases h0 : j < 4
  · interval_cases j <;>
      exact ceil_eq_of (by norm_num [Urow2])
        (by norm_num [A, Urow2, cross, rHi, rLo, rInt, dExp, hStep, center, logLo])
        (by norm_num [A, Urow2, cross, rHi, rLo, rInt, dExp, hStep, center, logLo])
  · by_cases h1 : j = 4
    · subst h1
      exact ceil_eq_of (by norm_num [Urow2])
        (by norm_num [A, Urow2, cross, rHi, rLo, rInt, dExp, hStep, center, logLo])
        (by norm_num [A, Urow2, cross, rHi, rLo, rInt, dExp, hStep, center, logLo])
    · have hA : A 2 j = 1/14 := by simp only [A, cross_two, h0, h1, ite_false]
      rw [hA, Urow2_tail (by omega)]
      exact ceil_eq_of (by norm_num) (by norm_num) (by norm_num)

 
theorem U_eq_ceil (r : Fin 3) (j : ℕ) : Nat.ceil ((A r j + 1/500) * 2^108) = U r j := by
  fin_cases r
  · exact (Urow0_ceil j).trans (U_zero j).symm
  · exact (Urow1_ceil j).trans (U_one j).symm
  · exact (Urow2_ceil j).trans (U_two j).symm

 
theorem axis_le_U (r : Fin 3) (j : ℕ) : axis (center r) j ≤ (U r j : ℝ)/2^108 :=
  (axis_le_A r j).trans (A_le_U r j)

theorem axis_le_U_upto (r : Fin 3) (j : ℕ) (_ : j ≤ 1421) :
    axis (center r) j ≤ (U r j : ℝ)/2^108 := axis_le_U r j

theorem Urow0_pos (j : ℕ) : 0 < Urow0 j := by unfold Urow0; split_ifs <;> norm_num
theorem Urow1_pos (j : ℕ) : 0 < Urow1 j := by unfold Urow1; split_ifs <;> norm_num
theorem Urow2_pos (j : ℕ) : 0 < Urow2 j := by unfold Urow2; split_ifs <;> norm_num

theorem Urow0_le (j : ℕ) : Urow0 j ≤ 2^108 := by unfold Urow0; split_ifs <;> norm_num
theorem Urow1_le (j : ℕ) : Urow1 j ≤ 2^108 := by unfold Urow1; split_ifs <;> norm_num
theorem Urow2_le (j : ℕ) : Urow2 j ≤ 2^108 := by unfold Urow2; split_ifs <;> norm_num

theorem U_pos (r : Fin 3) (j : ℕ) : 0 < U r j := by
  fin_cases r
  · simpa [U] using Urow0_pos j
  · simpa [U] using Urow1_pos j
  · simpa [U] using Urow2_pos j

theorem U_le (r : Fin 3) (j : ℕ) : U r j ≤ 2^108 := by
  fin_cases r
  · simpa [U] using Urow0_le j
  · simpa [U] using Urow1_le j
  · simpa [U] using Urow2_le j

theorem U_bounds_upto (r : Fin 3) (j : ℕ) (_ : j ≤ 1421) :
    0 < U r j ∧ U r j ≤ 2^108 := ⟨U_pos r j, U_le r j⟩

 
theorem batch_le_U (r : Fin 3) (x : CellVector) :
    batch (center r) x ≤ ∏ i : Owner, (U r (x i) : ℝ)/2^108 := by
  rw [batch]
  exact Finset.prod_le_prod₀ (fun i _ => axis_nonneg (center_pos r) (x i))
    (fun i _ => axis_le_U r (x i))

theorem batch_le_U_upto (r : Fin 3) (x : CellVector) (_ : ∀ i : Owner, x i ≤ 1421) :
    batch (center r) x ≤ ∏ i : Owner, (U r (x i) : ℝ)/2^108 := batch_le_U r x

theorem batch_center_nonneg (r : Fin 3) (x : CellVector) : 0 ≤ batch (center r) x :=
  batch_nonneg (center_pos r) x

theorem Uprod_nonneg (r : Fin 3) (x : CellVector) :
    0 ≤ ∏ i : Owner, (U r (x i) : ℝ)/2^108 :=
  Finset.prod_nonneg fun _ _ => by positivity

#print axioms step_eq
#print axioms center_eq_block
#print axioms axis_le_bound
#print axioms cross_cell
#print axioms axis_le_A
#print axioms A_le_U_zero
#print axioms A_le_U_one
#print axioms A_le_U_two
#print axioms A_le_U
#print axioms U_eq_ceil
#print axioms axis_le_U
#print axioms axis_le_U_upto
#print axioms U_pos
#print axioms U_le
#print axioms U_bounds_upto
#print axioms batch_le_U
#print axioms batch_le_U_upto
#print axioms batch_center_nonneg
#print axioms Uprod_nonneg

end
end PrimeGap37.ExtC

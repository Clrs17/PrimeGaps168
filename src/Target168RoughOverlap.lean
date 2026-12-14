import Target168RoughFlag

/-! target168_rough_flag.md §2. The ordinate t in the finite comparison
has a common rational mesh, the two kernels below are exact counts.
y,z,X,T,step are in the same physical units, rounded up as in rough_base.py. -/
open Finset
noncomputable section
namespace PrimeGap37.RoughFlag

def first (X T y step : ℕ) := (T - y - X)/step
def cutoff (W : ℕ → ℕ) (X T y step : ℕ) := W (first X T y step)
def side (u t : ℕ) : ℝ := if t < u then 1 else 0
def out (u t : ℕ) : ℝ := side u t / (u : ℝ)
def outerZ (X step j : ℕ) := X + (j+1)*step

variable {W : ℕ → ℕ} {X T y j step n a b : ℕ}

theorem first_le (hu : 0 < step) (h : T < y + outerZ X step j) :
    first X T y step ≤ j := by
  unfold first
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hu]
  rw [Nat.succ_eq_add_one]
  unfold outerZ at h
  have ht : 0 < (j+1)*step := by positivity
  omega

theorem first_free (hu : 0 < step) (hj : j < first X T y step) :
    y + outerZ X step j ≤ T := by
  have h := Nat.le_of_not_gt (fun he : T < y + outerZ X step j =>
    Nat.not_lt.mpr (first_le hu he) hj)
  exact h

theorem cutoff_dec (hw : Antitone W) : Antitone (fun t => cutoff W X t y step) := by
  intro s t h
  exact hw (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.sub_le_sub_right h y) X))

theorem cutoff_inc (hw : Antitone W) : Monotone (fun z => cutoff W X T z step) := by
  intro c d h
  exact hw (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.sub_le_sub_left h T) X))

theorem finite_length (ha : a ≤ n) : (∑ t ∈ range n, side a t) = a := by
  have hf : (range n).filter (fun i => i < a) = range a := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  simp only [side,← sum_filter,hf,sum_const,card_range,nsmul_eq_mul,mul_one]

theorem inner_price (ha : a ≤ n) :
    (∑ t ∈ range n, (side a t)^2) = a := by
  calc
    _ = ∑ t ∈ range n, side a t := by
      apply sum_congr rfl
      intro i _
      unfold side
      split <;> norm_num
    _ = _ := finite_length ha

theorem outer_price (hb : b ≤ n) (hp : 0 < b) :
    (∑ t ∈ range n, (out b t)^2) = 1/(b:ℝ) := by
  have hh : (b : ℝ) ≠ 0 := by positivity
  simp only [out,div_pow,←sum_div,inner_price hb]
  field_simp

theorem overlap (hab : b ≤ a) (hb : b ≤ n) (hp : 0 < b) :
    (∑ t ∈ range n, side a t * out b t) = 1 := by
  calc
    _ = ∑ t ∈ range n, side b t / (b : ℝ) := by
      apply sum_congr rfl
      intro t _
      by_cases h : t < b
      · simp [out, side,h,h.trans_le hab]
      · simp [out,side,h]
    _ = 1 := by
      rw [←sum_div,finite_length hb]
      exact div_self (by positivity)

theorem paid_overlap (hw : Antitone W) (hu : 0 < step)
    (h : T < y + outerZ X step j) (hp : 0 < W j) :
    (∑ t ∈ range (W 0), side (cutoff W X T y step) t * out (W j) t) = 1 :=
  overlap (hw (first_le hu h)) (hw (Nat.zero_le _)) hp

#print axioms first_le
#print axioms first_free
#print axioms cutoff_dec
#print axioms cutoff_inc
#print axioms finite_length
#print axioms inner_price
#print axioms outer_price
#print axioms overlap
#print axioms paid_overlap
end PrimeGap37.RoughFlag

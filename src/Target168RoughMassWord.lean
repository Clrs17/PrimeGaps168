import Target168RoughMassNumerator

/-! target168_rough_mass.md. Exact integer computation for each entry
    in target168_rough_mass.json. Signed differences use Euclidean division. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughMass
open Helmert.SmallTail (W step cap mass mass_bounds step_pos)
open Helmert.SmallGram (uniform_mass mass_unit)
variable {j : ℕ}

def den (j : ℕ) : ℕ := if j ≤ 749 then 1 else 2*f*v j*t j
def up (j : ℕ) : ℤ :=
  if j ≤ 749 then j else (4*(j:ℤ)-1499)*f*v j*t j - 4*j*A j*t j
def down (j : ℕ) : ℤ :=
  if j ≤ 749 then j else up j - 4*(j:ℤ)*p j^81*f
def top (j : ℕ) : ℤ := (up (j+1)*den j - down j*den (j+1))*base
def bottom (j : ℕ) := den (j+1)*den j
def word (j : ℕ) := min base (-( -top j / (bottom j:ℤ))).toNat

attribute [local irreducible] p q t v f A r L E
theorem den_pos (j : ℕ) : 0 < (den j:ℝ) := by
  have h₀ : 0 < f := by rw [f]; exact Nat.factorial_pos _
  have h₁ : 0 < v j := by
    rw [v]
    exact pow_pos (Nat.cast_pos (α:=ℝ) |>.mp (q_pos j)) _
  have h₂ := t_pos j
  unfold den
  split <;> positivity

theorem up_real (j : ℕ) : (up j:ℝ) = high j * (den j:ℝ) := by
  by_cases h : j ≤ 749
  · simp only [up,high,den,ite_eq_left h,Int.cast_natCast,Nat.cast_one,mul_one]
  rw [up,high,den,ite_eq_right h,ite_eq_right h,ite_eq_right h]
  push_cast
  linear_combination -2*(j:ℝ)*(t j:ℝ) * series_cast (by omega : 750 ≤ j)

theorem down_real (j : ℕ) : (down j:ℝ) = low j * (den j:ℝ) := by
  by_cases h : j ≤ 749
  · simp only [down,low,den,ite_eq_left h,Int.cast_natCast,Nat.cast_one,mul_one]
  rw [down,ite_eq_right h,Int.cast_sub,up_real,high,low,den,ite_eq_right h,ite_eq_right h,ite_eq_right h]
  push_cast
  linear_combination 2*(j:ℝ)*(f:ℝ) * tail_cast (by omega : 750 ≤ j)

theorem top_real (j : ℕ) : (top j:ℝ) = raw j * base * (bottom j:ℝ) := by
  rw [top,bottom,raw]
  push_cast
  rw [up_real,down_real]
  ring

theorem rounded (j : ℕ) :
    ⌈raw j * (base:ℝ)⌉₊ = (-( -top j / (bottom j:ℤ))).toNat := by
  have hb : (bottom j:ℝ) ≠ 0 := by
    rw [bottom,Nat.cast_mul]
    exact (mul_pos (den_pos _) (den_pos _)).ne'
  have h : raw j * (base:ℝ) = (top j:ℝ) / (bottom j:ℝ) := by
    rw [top_real,mul_div_cancel_right₀ _ hb]
  rw [←Int.ceil_toNat,h,←Rat.ceil_intCast_div_natCast,←Rat.ceil_cast (α:=ℝ),
    Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]

theorem U_word (j : ℕ) : U j = word j := by rw [U,rounded,word]
theorem word_upper (hj : j ≤ 1421) : mass j ≤ (word j:ℝ)/base := by
  rw [←U_word]
  exact mass_le hj
theorem word_error (hj : j ≤ 1421) : |(word j:ℝ)/base - mass j| ≤ delta := by
  rw [←U_word]
  exact error hj

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem endpoint_check :
    word 748 = 324518553658426726783156020576256 ∧
    word 749 = 324464443182379987392304976315022 ∧
    word 1421 = 116806691269091378523473760525898 := by decide +kernel

#print axioms endpoint_check
#print axioms den_pos
#print axioms up_real
#print axioms down_real
#print axioms top_real
#print axioms rounded
#print axioms U_word
#print axioms word_upper
#print axioms word_error
end PrimeGap37.RoughMass
end

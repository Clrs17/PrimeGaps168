import Target168RoughMass

/-! target168_rough_mass.md, common-denominator expression.
    Every quotient inside the forty-term sum is an exact division. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughMass
open Helmert.SmallTail (W step cap mass mass_bounds step_pos)
open Helmert.SmallGram (uniform_mass mass_unit)
variable {j : ℕ}

def p (j : ℕ) := 2*j-1499
def q (j : ℕ) := 2*j+1499
def t (j : ℕ) := q j^2-p j^2
def f := Nat.factorial 80
def v (j : ℕ) := q j^79
def A (j : ℕ) := ∑ i ∈ range 40,
  (f/(2*i+1)) * p j^(2*i+1) * q j^(79-(2*i+1))

theorem q_pos (j : ℕ) : 0 < (q j:ℝ) := by unfold q; positivity
theorem t_pos (j : ℕ) : 0 < t j := by
  have h : p j < q j := by unfold p q; omega
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0))

theorem t_cast (j : ℕ) : (t j:ℝ) = (q j:ℝ)^2 - (p j:ℝ)^2 := by
  rw [t,Nat.cast_sub (by have h := t_pos j; unfold t at h; omega),Nat.cast_pow,Nat.cast_pow]

set_option maxRecDepth 8192
attribute [local irreducible] p q v t
theorem r_eq (hj : 750 ≤ j) : r j = (p j:ℝ) / q j := by
  have h₁ : (p j:ℝ) = 2*(j:ℝ)-1499 := by
    have he : p j + 1499 = 2*j := by unfold p; omega
    rw [eq_sub_iff_add_eq]
    exact_mod_cast he
  have h₂ : (q j:ℝ) = 2*(j:ℝ)+1499 := by
    rw [q,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  rw [h₁,h₂,r]

attribute [local irreducible] f
theorem exact_div {i : ℕ} (hi : i < 40) : ((f/(2*i+1):ℕ):ℝ) = (f:ℝ)/(2*i+1) := by
  have h₀ : (2*i+1) ∣ f := by
    rw [f]
    exact Nat.dvd_factorial (by omega) (by omega)
  rw [Nat.cast_div h₀ (by positivity : ((2*i+1:ℕ):ℝ) ≠ 0)]
  push_cast
  rfl

theorem power_div (j : ℕ) {k : ℕ} (hk : k ≤ 79) :
    ((p j:ℝ) / q j)^k * (v j:ℝ) = (p j:ℝ)^k * (q j:ℝ)^(79-k) := by
  rw [v,Nat.cast_pow,div_pow,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero _ (q_pos j).ne'),
    mul_assoc,←pow_add,Nat.sub_add_cancel hk]

theorem series_cast (hj : 750 ≤ j) :
    2 * (A j:ℝ) = (f:ℝ) * L j * (v j:ℝ) := by
  rw [A,Nat.cast_sum,L,mul_sum,mul_left_comm (f:ℝ),mul_sum,mul_sum,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [Nat.cast_mul,Nat.cast_mul,exact_div h,Nat.cast_pow,Nat.cast_pow,r_eq hj]
  have he := power_div j (by omega : 2*i+1 ≤ 79)
  rw [mul_assoc (2:ℝ) _ (v j:ℝ),mul_assoc (f:ℝ),div_mul_eq_mul_div _ _ (v j:ℝ),he]
  ring

theorem tail_cast (hj : 750 ≤ j) :
    E j * (v j:ℝ) * (t j:ℝ) = 2 * (p j:ℝ)^81 := by
  have hq := (q_pos j).ne'
  have ht : (q j:ℝ)^2 - (p j:ℝ)^2 ≠ 0 := by
    rw [←t_cast]
    exact (Nat.cast_pos.mpr (t_pos j)).ne'
  rw [E,r_eq hj,t_cast,v,Nat.cast_pow,div_pow,div_pow,
    one_sub_div (pow_ne_zero 2 hq)]
  field_simp

#print axioms q_pos
#print axioms t_pos
#print axioms t_cast
#print axioms r_eq
#print axioms exact_div
#print axioms power_div
#print axioms series_cast
#print axioms tail_cast
end PrimeGap37.RoughMass
end

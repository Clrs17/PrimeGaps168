import Target168PeriodFrontRamanujan

/-! target168_rough_initial.md §§1 and 3. Exact complete sums from the
    initial Poisson transform of the three smooth original variables.
    The unit A is the coherent root divided by the actual short label. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughInitial

variable {q : ℕ} [NeZero q]
abbrev Root (q : ℕ) := (ZMod q)ˣ

def phase (χ : AddChar (ZMod q) ℂ) (h : ZMod q) (u : Root q) := χ (h * (u : ZMod q))
def ram (χ : AddChar (ZMod q) ℂ) (h : ZMod q) := ∑ u, phase χ h u
def complete (χ : AddChar (ZMod q) ℂ) (A : Root q) (h k l : ZMod q) :=
  ∑ u, ∑ v, phase χ h u * phase χ k v * phase χ l (A/(u*v))
def centered (χ : AddChar (ZMod q) ℂ) (A : Root q) (h k l : ZMod q) :=
  complete χ A h k l - (∑ B, complete χ B h k l) / (Nat.totient q : ℂ)
def trace3 (χ : AddChar (ZMod q) ℂ) (A : Root q) :=
  complete χ A 1 1 1 / (q : ℂ)

variable (χ : AddChar (ZMod q) ℂ) (A : Root q) (h k l : ZMod q)

omit [NeZero q] in
theorem phase_zero (u : Root q) : phase χ 0 u = 1 := by simp [phase]
theorem ram_zero : ram χ 0 = (Nat.totient q : ℂ) := by
  unfold ram
  simp only [phase_zero,sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [ZMod.card_units_eq_totient]

theorem complete_all :
    (∑ B, complete χ B h k l) = ram χ h * ram χ k * ram χ l := by
  unfold complete
  rw [sum_comm]
  unfold ram
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  conv_rhs => lhs; rw [mul_sum]
  rw [sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [←mul_sum]
  exact congrArg (phase χ h u * phase χ k v * ·)
    ((Equiv.divRight (u*v)).sum_comp (phase χ l))

theorem actual_mean :
    centered χ A h k l =
      complete χ A h k l - ram χ h * ram χ k * ram χ l / (Nat.totient q : ℂ) := by
  rw [centered,complete_all]

theorem drop_third : complete χ A h k 0 = ram χ h * ram χ k := by
  unfold complete ram
  simp only [phase_zero,mul_one]
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => (mul_sum ..).symm

theorem drop_second : complete χ A h 0 l = ram χ h * ram χ l := by
  unfold complete ram
  simp only [phase_zero,mul_one]
  rw [sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [←mul_sum]
  have he (v : Root q) : A/(u*v) = A/u/v := div_mul_eq_div_div ..
  simp_rw [he]
  exact congrArg (phase χ h u * ·) ((Equiv.divLeft (A/u)).sum_comp (phase χ l))

theorem exchange : complete χ A h k l = complete χ A k h l := by
  unfold complete
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [mul_comm u v, mul_comm (phase χ h v)]

theorem drop_first : complete χ A 0 k l = ram χ k * ram χ l := by
  rw [exchange,drop_second]

theorem zero_entry (hz : h = 0 ∨ k = 0 ∨ l = 0) : centered χ A h k l = 0 := by
  have ht : (Nat.totient q : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [actual_mean]
  rcases hz with rfl | rfl | rfl
  · rw [drop_first,ram_zero]
    field_simp
    ring
  · rw [drop_second,ram_zero]
    field_simp
    ring
  · rw [drop_third,ram_zero,mul_div_cancel_right₀ _ ht,sub_self]

theorem scale (r s t : Root q) :
    complete χ A (r : ZMod q) (s : ZMod q) (t : ZMod q) =
      complete χ (A*r*s*t) 1 1 1 := by
  unfold complete
  conv_rhs => rw [←Equiv.sum_comp (Equiv.mulLeft r)]
  refine sum_congr rfl fun u _ => ?_
  conv_rhs => rw [←Equiv.sum_comp (Equiv.mulLeft s)]
  refine sum_congr rfl fun v _ => ?_
  have hz : A*r*s*t/(r*u*(s*v)) = t * (A/(u*v)) := by
    rw [show r*u*(s*v) = (u*v)*(r*s) by ac_rfl,
      show A*r*s*t = (t*A)*(r*s) by ac_rfl, mul_div_mul_right_eq_div]
    rw [mul_div_assoc]
  change _ = phase χ 1 (r*u) * phase χ 1 (s*v) * phase χ 1 (A*r*s*t/(r*u*(s*v)))
  rw [hz]
  simp [phase]

theorem unit_trace (r s t : Root q) :
    complete χ A (r : ZMod q) (s : ZMod q) (t : ZMod q) / (q : ℂ) =
      trace3 χ (A*r*s*t) := by rw [scale,trace3]

theorem ram_scale (r : Root q) : ram χ (r : ZMod q) = ram χ 1 := by
  rw [ram,ram]
  conv_rhs => rw [←Equiv.sum_comp (Equiv.mulLeft r)]
  refine sum_congr rfl fun u _ => ?_
  change phase χ _ u = phase χ 1 (r*u)
  simp [phase]

#print axioms phase_zero
#print axioms ram_zero
#print axioms complete_all
#print axioms actual_mean
#print axioms drop_third
#print axioms drop_second
#print axioms exchange
#print axioms drop_first
#print axioms zero_entry
#print axioms scale
#print axioms unit_trace
#print axioms ram_scale
end PrimeGap37.RoughInitial
end

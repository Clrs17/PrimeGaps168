import Target168PreFlatLeg
/-! Rows §3. The two allowed local inputs are the classical rank-two
Weil bound and the four distinct affine maps case of FKM (SY 10:996).
Both are stated for uncorrected traces, extended by zero off G_m. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreFlat
open PreRows PreHit PreRegular ExtW6
variable {g e N p : ℕ}
set_option maxHeartbeats 1600000

def uncorrected (p : ℕ) (z : ZMod p) : ℂ :=
  if h : p.Prime then
    letI : Fact p.Prime := ⟨h⟩
    if hz : IsUnit z then trace2 ZMod.stdAddChar hz.unit else 0
  else 0

def WeilTwo : Prop := ∀ (p : ℕ), p.Prime → ∀ z : ZMod p, ‖uncorrected p z‖ ≤ 2

theorem small_scalar [hp : Fact p.Prime] : ‖threeHalfInv p‖ ≤ 1/(p:ℝ) := by
  have h : (1:ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  rw [threeHalfInv,norm_inv,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),← one_div]
  exact div_le_div_of_nonneg_left zero_le_one (zero_lt_one.trans_le h)
    (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr h))

theorem column_delta [hp : Fact p.Prime] (z m : ZMod p) :
    ‖corrAt p z m - uncorrected p (z/m)‖ ≤ 1/(p:ℝ) := by
  by_cases hm : m = 0
  · subst m
    simp only [corrAt,uncorrected,dite_eq_left hp.out,div_zero,not_isUnit_zero,
      dite_false]
    split <;> simp [correctedColumn_zero]
  by_cases hz : z = 0
  · subst z
    simp only [corrAt,uncorrected,dite_eq_left hp.out,zero_div,not_isUnit_zero,
      dite_false,sub_self,norm_zero]
    positivity
  have hzm := isUnit_iff_ne_zero.mpr (div_ne_zero hz hm)
  have hu := isUnit_iff_ne_zero.mpr hz
  have hv := isUnit_iff_ne_zero.mpr hm
  have he : hzm.unit = hu.unit / hv.unit := by
    apply Units.ext
    rw [Units.val_div_eq_div_val,hzm.unit_spec,hu.unit_spec,hv.unit_spec]
  rw [corrAt,dite_eq_left hp.out,dite_eq_left hu,uncorrected,dite_eq_left hp.out,dite_eq_left hzm,
    correctedColumn_of_unit _ _ hv,he,sub_right_comm,sub_self,zero_sub,norm_neg]
  exact small_scalar

theorem column_cap [hp : Fact p.Prime] (hw : WeilTwo) (z m : ZMod p) :
    ‖corrAt p z m‖ ≤ 3 := by
  have h : (1:ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have hu := (column_delta z m).trans (one_div_le_one_div_of_le zero_lt_one h)
  linarith [hw p hp.out (z/m),norm_le_norm_sub_add (corrAt p z m) (uncorrected p (z/m))]
#print axioms small_scalar
#print axioms column_delta
#print axioms column_cap

end PrimeGap37.PreFlat
end

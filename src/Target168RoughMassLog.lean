import Target168HelmCertReplaySupport

/-! target168_rough_mass.md. Two-sided physical primitive including the
    one straddling cell. All estimates are uniform over the original grid. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughMass
open Helmert.SmallTail (W step cap mass mass_bounds step_pos)
open Helmert.SmallGram (uniform_mass mass_unit)
variable {j : ℕ}

def r (j : ℕ) := (2*(j:ℝ)-1499)/(2*j+1499)
def L (j : ℕ) := 2 * ∑ i ∈ range 40, r j ^ (2*i+1) / (2*i+1:ℝ)
def E (j : ℕ) := 2 * (r j ^ 81 / (1-r j^2))
def high (j : ℕ) : ℝ :=
  if j ≤ 749 then j else 2*j-1499/2-(j:ℝ)*L j
def low (j : ℕ) : ℝ :=
  if j ≤ 749 then j else 2*j-1499/2-(j:ℝ)*(L j + E j)
def R (j : ℕ) := W cap (j*step) / step
def base : ℕ := 2^108
def eps : ℝ := 1 / base
def delta : ℝ := 1 / 2^106

theorem base_pos : 0 < (base:ℝ) := by unfold base; positivity
theorem eps_pos : 0 < eps := div_pos one_pos base_pos
theorem delta_pos : 0 < delta := by unfold delta; positivity

theorem ratio_ok (hl : 750 ≤ j) (hu : j ≤ 1422) : 0 ≤ r j ∧ r j ≤ 1/3 := by
  have h₀ : 750 ≤ (j:ℝ) := by exact_mod_cast hl
  have h₁ : (j:ℝ) ≤ 1422 := by exact_mod_cast hu
  have h₂ : 0 < 2*(j:ℝ)+1499 := by positivity
  exact ⟨div_nonneg (by linarith) h₂.le, (div_le_iff₀ h₂).mpr (by linarith)⟩

theorem log_argument (j : ℕ) : (1+r j)/(1-r j) = 2*(j:ℝ)/1499 := by
  have h : 2*(j:ℝ)+1499 ≠ 0 := by positivity
  have hn : 1-r j ≠ 0 := by
    unfold r
    field_simp
    norm_num
    exact h
  rw [div_eq_iff hn]
  unfold r
  field_simp
  ring

theorem logarithm (hl : 750 ≤ j) (hu : j ≤ 1422) :
    L j ≤ Real.log (2*(j:ℝ)/1499) ∧ Real.log (2*(j:ℝ)/1499) ≤ L j + E j := by
  obtain ⟨h₀,h₁⟩ := ratio_ok hl hu
  have h₂ : r j < 1 := h₁.trans_lt (by norm_num)
  have h₃ := Real.sum_range_le_log_div h₀ h₂ 40
  have h₄ := Real.log_div_le_sum_range_add h₀ h₂ 40
  rw [log_argument] at h₃ h₄
  unfold L E
  constructor <;> linarith only [h₃,h₄]

theorem primitive_eq (hl : 750 ≤ j) :
    R j = 2*(j:ℝ)-1499/2-(j:ℝ)*Real.log (2*(j:ℝ)/1499) := by
  have h₀ : 750 ≤ (j:ℝ) := by exact_mod_cast hl
  have hm : ¬ (j:ℝ)*step ≤ cap := by unfold step cap; linarith
  have he : (j:ℝ)*step/cap = 2*(j:ℝ)/1499 := by unfold step cap; ring
  rw [R,W,ite_eq_right hm,he]
  unfold cap step
  ring

theorem primitive_bounds (hu : j ≤ 1422) : low j ≤ R j ∧ R j ≤ high j := by
  by_cases h : j ≤ 749
  · have h₀ : (j:ℝ) ≤ 749 := by exact_mod_cast h
    have hm : (j:ℝ)*step ≤ cap := by unfold step cap; linarith
    rw [R,W,ite_eq_left hm,mul_div_cancel_right₀ _ step_pos.ne',low,high,
      ite_eq_left h,ite_eq_left h]
    exact ⟨le_rfl,le_rfl⟩
  obtain ⟨ha,hb⟩ := logarithm (by omega : 750 ≤ j) hu
  rw [primitive_eq (by omega : 750 ≤ j),high,low,ite_eq_right h,ite_eq_right h]
  exact ⟨sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)),
    sub_le_sub le_rfl (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _))⟩

theorem residual (hl : 750 ≤ j) (hu : j ≤ 1422) : (j:ℝ)*E j ≤ eps := by
  obtain ⟨h₀,h₁⟩ := ratio_ok hl hu
  have h₂ : (j:ℝ) ≤ 1422 := by exact_mod_cast hu
  have hb := pow_le_pow_left₀ h₀ h₁ 2
  have ha := pow_le_pow_left₀ h₀ h₁ 81
  have hc : 1-(1/3:ℝ)^2 ≤ 1-r j^2 := sub_le_sub le_rfl hb
  have he := div_le_div₀ (by norm_num) ha (by norm_num) hc
  have hp : 0 ≤ (r j)^81 / (1-r j^2) :=
    div_nonneg (pow_nonneg h₀ _) ((by norm_num : (0:ℝ) ≤ 1-(1/3:ℝ)^2).trans hc)
  refine (mul_le_mul h₂ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
    (by positivity) (by norm_num)).trans ?_
  norm_num [eps,base]

theorem spread (hu : j ≤ 1422) : high j - low j ≤ eps := by
  by_cases h : j ≤ 749
  · rw [high,low,ite_eq_left h,ite_eq_left h,sub_self]
    exact eps_pos.le
  rw [high,low,ite_eq_right h,ite_eq_right h]
  exact le_trans (le_of_eq (by ring : _ = (j:ℝ)*E j)) (residual (by omega) hu)

#print axioms base_pos
#print axioms eps_pos
#print axioms delta_pos
#print axioms ratio_ok
#print axioms log_argument
#print axioms logarithm
#print axioms primitive_eq
#print axioms primitive_bounds
#print axioms residual
#print axioms spread
end PrimeGap37.RoughMass
end

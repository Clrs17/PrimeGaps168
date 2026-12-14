import Target168PreSpan
/-! Eventual comparison used for the endpoint rounding in §5. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 1600000

theorem short_log_width (N : ℕ) :
    ∀ᶠ x : ℕ in atTop, (x:ℝ)^(0.539:ℝ) ≤ (1/Real.log x^N)*x := by
  have h := (isLittleO_log_rpow_rpow_atTop (N:ℝ) (by norm_num : (0:ℝ)<1-0.539)).eventuallyLE
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_gt_atTop 1] with x h' hx
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hp := zero_lt_one.trans hx1
  have hl := Real.log_pos hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hp _),
    Real.rpow_natCast] at h'
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h') (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hp,add_sub_cancel,Real.rpow_one]

theorem span_live (T : GateAuditCenter.Test) (i : Box.Owner) (j k : ℕ)
    (hl : ExtY.Legal T j k) :
    ∀ᶠ x : ℕ in atTop, ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ),
    ExtY.Projects (root x) ω a → ∀ (S : Finset ℕ) (Y : ℝ), (x:ℝ)^(0.539:ℝ) ≤ Y →
    (∀ n ∈ S, ∀ m ∈ S, (n:ℝ)-m ≤ Y) →
    (∑ p ∈ moduli i j k x ×ˢ S, joint a p) ≤ 4*Y*logCap x^(2^7:ℕ) := by
  filter_upwards [PreFRO.live_facts_eventually,eventually_gt_atTop 1] with x h hx
  intro ω a ha S Y hy hs
  have hq := (h T i j k hl ω a ha).2
  have hx1 : 1 ≤ (x:ℝ) := by exact_mod_cast hx.le
  apply span_joint S _ a x ((by positivity : (0:ℝ) ≤ (x:ℝ)^(0.539:ℝ)).trans hy) _
    (fun q h' => (hq q h').level_lt.le.trans hy) hs
  intro q h'
  refine mem_Icc.mpr ⟨(hq q h').positive,Nat.cast_le (α:=ℝ) |>.mp ?_⟩
  exact (hq q h').level_lt.le.trans ((Real.rpow_le_rpow_of_exponent_le hx1
      (by norm_num : (0.539:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))

#print axioms short_log_width
#print axioms span_live

end PrimeGap37.PreX
end


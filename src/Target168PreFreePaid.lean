import Target168PreFreeCoeff
import Target168PrePowerSave
/-! Original P/Q free remainder at all legal tests and all actual
moduli. The short-divisor exponent .44858+.539=.98758 is strict. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 1600000

open PreUX (freeCoeff free head cutoff target)
theorem free_paid (T : GateAuditCenter.Test) (i : Box.Owner) (j k : ℕ)
    (hl : ExtY.Legal T j k) (A : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ),
    ExtY.Projects (root x) ω a →
    (∑ q ∈ moduli i j k x, weight q * |discrepancy (ExtY.interval i x) (free T x) q a|) ≤
      (x:ℝ)/(Real.log x)^A := by
  obtain ⟨C,hc,hb⟩ := PreUX.head_bound hl
  have hh := (PreUX.height_range hl).2
  have hz := power_log (by norm_num : (0.539:ℝ)+0.44858 < 1)
    (2*C) (by positivity) (2^7+2+A)
  filter_upwards [hz,PreFRO.live_facts_eventually,eventually_gt_atTop 1] with x hp h0 hx
  intro ω a ha
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hL := Real.log_pos hx1
  have hP : 0 < logCap x := by unfold logCap; positivity
  have hu := (h0 T i j k hl ω a ha).2
  let F := freeCoeff (head T x) (cutoff T x) (target T x)
  let S := Icc 1 ⌊target T x⌋₊
  have hd : (⌊target T x⌋₊:ℝ) ≤ (x:ℝ)^(0.44858:ℝ) :=
    (Nat.floor_le (show 0 ≤ target T x by unfold target; positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hx1.le hh)
  have h1 := short_sum hx1.le hd F hc.le (fun n h => coeff_bound (head T x) hc.le
    (hb x) _ _ (mem_Icc.mp h).1)
  have h2 := short_weight x (moduli i j k x) hx1.le
    (fun q h => ⟨(hu q h).positive,(hu q h).level_lt.le⟩) 7
  let D := 2*(C*(x:ℝ)^(0.44858:ℝ)*logCap x^2)
  refine le_trans (b:= ∑ q ∈ moduli i j k x, tau q^7*D) ?_ ?_
  · refine sum_le_sum fun q h => mul_le_mul_of_nonneg_left ?_ (by unfold weight; positivity)
    refine (free_dev (hu q h).positive (hu q h).unit _ _ F S
      (fun d h' => (mem_Icc.mp h').1) (free T x) ?_).trans
        (mul_le_mul_of_nonneg_left h1 (by norm_num))
    intro n hn
    exact free_expand T (lt_of_lt_of_le (by omega : 0 < x + Harmonic.shift i) (mem_Icc.mp hn).1)
  · rw [← sum_mul,le_div_iff₀ (by positivity)]
    have h3 : Real.log x^A ≤ logCap x^A :=
      pow_le_pow_left₀ hL.le (by unfold logCap; linarith) _
    have hd' : 0 ≤ D := by unfold D; positivity
    refine (mul_le_mul (mul_le_mul_of_nonneg_right h2 hd') h3 (by positivity)
      (by positivity)).trans ?_
    rw [Real.rpow_one,Real.rpow_add (by positivity : (0:ℝ)<x),pow_add,pow_add] at hp
    unfold D
    exact le_trans (le_of_eq (by ring)) hp
#print axioms free_paid

end PrimeGap37.PreX
end


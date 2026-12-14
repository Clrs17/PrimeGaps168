import Target168PreUXCost

/-! Transfer one signed error of the whole terminal-prime grouping, with
both centres, to PreX.pair_paid. This does not use any per-bin triangle
loss outside the fibre divisor estimate. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open Helmert GateAuditFrozen RoughChoice UnifiedError
open PreX (ProgressionMoment divisorWeight weight moduli degree)
open GateAuditCenter (Test)

theorem stopped_paid (T : Test) (i : Box.Owner) (j k : ℕ)
    (hl : ExtY.Legal T j k) (r b A : ℕ) (K : ℝ) (hk : 0 < K) :
    ∀ᶠ x : ℕ in atTop, ProgressionMoment x (r+3) b K →
    ∀ (R : ℕ) (Z B : ℝ) (S : Finset ℕ) (F : ℕ → ℝ),
      4 ≤ R → Real.log x^(degree (r+3) b A+2) ≤ R →
      0 ≤ Z → Z ≤ (x:ℝ)^(0.2:ℝ) → S ⊆ Icc 1 (3*x) →
      (∀ d ∈ Icc 1 (3*x), |F d| ≤ divisorWeight r (Real.log x) d) →
      ∀ (col : ExtY.Colour x (Mass.W H x) i) (a : ℕ), ExtY.Projects (root x) col a →
      (∑ q ∈ moduli i j k x, weight q * absoluteError S
        (fun m => stopped F Z B m - frozen F Z B R m) q a) ≤ x/(Real.log x)^A := by
  filter_upwards [PreX.pair_paid T i j k hl (r+3) b A K hk,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (Real.exp 1))] with x hp hx
  intro hm R Z B S F hR hr hz hZ hs hF
  have hx1 := (Real.one_le_exp_iff.mpr zero_le_one).trans hx
  have hx0 := zero_lt_one.trans_le hx1
  have hlog := (Real.le_log_iff_exp_le hx0).mpr hx
  have hzx : Z ≤ x := hZ.trans ((Real.rpow_le_rpow_of_exponent_le hx1
    (show (0.2:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _))
  refine hp hm R Z (pairMarks R Z) S _ hr hz hZ (pair_bound hR hzx) (fun _ h => pair_range h) hs ?_
  intro n hn
  obtain ⟨hn,hu⟩ := mem_Icc.mp (hs hn)
  exact freeze_cost_divisor hlog hn (A:=F) (r:=r)
    (fun d hd => hF d (mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hn,
      (Nat.le_of_dvd hn hd).trans hu⟩)) Z B R

#print axioms stopped_paid
end PrimeGap37.PreUX

import Target168PreDecay
import Target168PreTailSum
/-! Exit from the initial Poisson step. Both the unit average and
the entire tail are paid. The only oscillating sum is the true class. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PrePoisson
open UnifiedError ExtH Helmert GateAuditFrozen RoughChoice
set_option maxHeartbeats 1400000
theorem free_box (T : GateAuditCenter.Test) (i : Box.Owner) (j k : ℕ)
    (hl : ExtY.Legal T j k) (e r A J : ℕ) (hj : 10000000000 ≤ J) :
    ∀ᶠ X : ℕ in atTop,
    ∀ ω : ExtY.Colour X (Mass.W H X) i, ∀ a, ExtY.Projects (root X) ω a →
    ∀ (Q S : Finset ℕ) (f : ℕ → ℝ) (ms : Finset ℕ+) (α : ℕ+ → ℂ)
      (x y z : FreeAxis) (M Bw B : ℝ),
      Q ⊆ PreX.moduli i j k X →
      (∀ m ∈ ms, ∀ u ∈ x.I, ∀ v ∈ y.I, ∀ w ∈ z.I, m.val*(u*v*w) ∈ S) →
      (∀ n ∈ S, (f n:ℂ) = ordered ms α x y z n) →
      (∀ b ∈ ({x,y,z} : Finset FreeAxis),
        1 ≤ b.N ∧ b.sup ≤ (X:ℝ)^2 ∧ seminorm b.F J ≤ X) →
      (∑ m ∈ ms, ‖α m‖) ≤ (X:ℝ)^3 →
      0 < M → M ≤ (X:ℝ)^(0.129486:ℝ) → 0 ≤ Bw → 0 ≤ B → B*Bw^3 ≤ (Real.log X)^r →
      (∀ m ∈ ms, (m.val:ℝ) ≤ 2*M ∧ m.val ≤ X^2) →
      (∀ t, ‖x.ft t‖ ≤ Bw ∧ ‖y.ft t‖ ≤ Bw ∧ ‖z.ft t‖ ≤ Bw) →
      (∀ m ∈ ms, ‖α m‖ ≤ B * tau m ^ e) →
    (∑ q ∈ Q, PreX.weight q * |discrepancy S f q a|) ≤
      (∑ q ∈ positives Q, tau q ^ 7 * ‖trueClass q a ms α x y z (trunc X)‖) +
      2*((X:ℝ)/(Real.log X)^A) := by
  filter_upwards [PreFRO.live_facts_eventually,full_box T i j k hl e r A,
    cap_ready J hj,weighted_decay A,eventually_gt_atTop 1] with X hf hb ht hd hx
  intro ω a ha Q S f ms α x y z M Bw B hq hS hF hcap hw hM hm hs hB hBw hms hft hα
  have hg := (hf T i j k hl ω a ha).2
  have hq0 : Q ⊆ Icc 1 X := by
    intro q h
    have h0 := hg q (hq h)
    have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast hx.le
    exact mem_Icc.mpr ⟨h0.positive,Nat.cast_le (α:=ℝ) |>.mp (h0.level_lt.le.trans
      ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (0.539:ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _)))⟩
  have h1 := hb ω a ha Q S f ms α x y z (1/(X:ℝ)^40) ((X:ℝ)^3) M Bw B
    hq hS hF (by positivity) (fun q h b h' => ht q
      (mem_Icc.mp (hq0 ((mem_positives _ q).mp h))).2 b (hcap b h').1 (hcap b h').2.1
        (hcap b h').2.2) hM hm hs hB hBw hms hft hα
  rw [two_mul,← add_assoc]
  exact h1.trans (add_le_add_right (hd Q hq0 ms α hw) _)
#print axioms free_box
end PrimeGap37.PrePoisson
end

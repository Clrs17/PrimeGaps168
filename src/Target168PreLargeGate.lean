import Target168PreLargeGateJoint
import Target168PrePowerSave
/-! Large original D thresholds, for example x^(1−a) in rawA.
This is complementary *counting* on each class, without changing D.
All charges precede separation into the final fine boxes. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 1600000

theorem large_gate_paid {ι : Type*} (T : GateAuditCenter.Test) (i : Box.Owner) (j k : ℕ)
    (hl : ExtY.Legal T j k) (r b A c : ℕ) (K C : ℝ) (hk : 0 < K) (hc : 0 ≤ C) :
    ∀ᶠ x : ℕ in atTop, ProgressionMoment x r b K →
    ∀ (I : Finset ι) (M : ι → Finset ℕ) (Y : ι → ℝ) (δ : ℝ) (S : Finset ℕ) (f : ℕ → ℝ),
      0 ≤ δ → δ ≤ 1/2 → δ ≤ C / Real.log x^(degree r b A+c+1) →
      (I.card:ℝ) ≤ Real.log x^c → (∀ l ∈ I, (x:ℝ)^(0.54:ℝ) ≤ Y l ∧ Y l ≤ 3*x) →
      (∀ l ∈ I, ∀ d ∈ M l, |(d:ℝ)-Y l| ≤ δ*Y l) →
      S ⊆ Icc 1 (3*x) →
      (∀ n ∈ S, |f n| ≤ divisorWeight r (Real.log x) n * exceptional (I.biUnion M) n) →
      ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ), ExtY.Projects (root x) ω a →
      (∑ q ∈ moduli i j k x, weight q * absoluteError S f q a) ≤ x/(Real.log x)^A := by
  let N := degree r b A+c+1
  filter_upwards [weighted_aux T i j k hl r b A K hk,PreFRO.live_facts_eventually,
    power_log (by norm_num : (0.539:ℝ) < 0.54) 1 zero_le_one N,
    log_budget hk (show 0 ≤ 6*(C+1) by positivity) (degree r b A) c,
    eventually_gt_atTop 1] with x hw hv hlog hb hx
  intro hp I M Y δ S f hd hd' he hi hy hm hs hf ω a ha
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hl0 := Real.log_pos hx1
  have hx0 := zero_lt_one.trans hx1
  let D := (C+1)/Real.log x^N
  have hpD : 0 < D := by unfold D; positivity
  have hδ : δ ≤ D := he.trans (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (by positivity))
  have hq := (hv T i j k hl ω a ha).2
  have hQ : moduli i j k x ⊆ Icc 1 x := by
    intro q h
    refine mem_Icc.mpr ⟨(hq q h).positive,Nat.cast_le (α:=ℝ) |>.mp ?_⟩
    exact (hq q h).level_lt.le.trans ((Real.rpow_le_rpow_of_exponent_le hx1.le
      (by norm_num : (0.539:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hcap : (x:ℝ)^(0.539:ℝ) ≤ D*(x:ℝ)^(0.54:ℝ) := by
    unfold D
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    rw [one_mul] at hlog
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0.le
      (by unfold logCap; linarith : Real.log x ≤ logCap x) N) (by positivity)).trans
      (hlog.trans (le_mul_of_one_le_left (by positivity) (by linarith)))
  apply hw hp ω a ha S f (exceptional (I.biUnion M)) (6*I.card*D) hs (by positivity) hf
  · exact gate_union hQ (fun q h => (hq q h).unit) I M Y S hd hd' hδ
      (fun l h => (Real.rpow_pos_of_pos hx0 _).trans_le (hy l h).1)
      (fun q h l h' => (hq q h).level_lt.le.trans (hcap.trans
        (mul_le_mul_of_nonneg_left (hy l h').1 hpD.le))) hm hs
  · apply hb
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi
      (by norm_num : (0:ℝ) ≤ 6)) hpD.le).trans_eq ?_
    unfold D N
    ring

#print axioms large_gate_paid

end PrimeGap37.PreX
end

import Target168PreWindow
import Target168PrePowerSave
/-! §5 of the last solution. This is the second mesh, chosen after
all coarse thresholds. Only the actual nonzero terms are charged. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 2000000

theorem fine_paid (T : GateAuditCenter.Test) (i : Box.Owner) (j k : ℕ)
    (hl : ExtY.Legal T j k) (r b A c : ℕ) (K C : ℝ) (hk : 0 < K) (hc : 1 ≤ C) :
    ∀ᶠ x : ℕ in atTop, ProgressionMoment x r b K →
    ∀ (R : ℕ), (Real.log x)^(degree r b A+c+2) ≤ R →
    ∀ (I : Finset ℝ) (S : Finset ℕ) (f : ℕ → ℝ),
      (I.card:ℝ) ≤ Real.log x^c → S ⊆ Icc 1 (3*x) →
      (∀ n ∈ S, |f n| ≤ divisorWeight r (Real.log x) n) →
      (∀ n ∈ S, f n ≠ 0 → ∃ Y ∈ I, ∃ d : ℕ, d ∣ n ∧
        Real.log x^(degree r b A+c+1) ≤ Y ∧ Y ≤ (x:ℝ)^(0.45:ℝ) ∧
        |(d:ℝ)-Y| ≤ C/(R:ℝ)*Y) →
      ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ), ExtY.Projects (root x) ω a →
      (∑ q ∈ moduli i j k x, weight q * absoluteError S f q a) ≤ x/(Real.log x)^A := by
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hC := zero_lt_one.trans_le hc
  filter_upwards [coarse_paid (ι:=ℝ) T i j k hl r b A c K C hk hC.le,
    hlog.eventually (eventually_ge_atTop (2*C)),eventually_gt_atTop 1,
    power_log (by norm_num : (0:ℝ)<0.01) 2 (by norm_num) 0] with x pay hL hx hgap
  intro hP R hR I S f hI hS hf he ω a ha
  have hx' : (1:ℝ) < x := by exact_mod_cast hx
  let L := (Real.log x)^(degree r b A+c+1)
  have hl' : 1 ≤ Real.log x := by linarith
  have hL' : 2*C ≤ L := hL.trans (le_self_pow₀ hl' (by omega))
  have hL0 : 0 < L := by linarith
  have hLR : L ≤ R := (pow_le_pow_right₀ hl' (by omega)).trans hR
  let δ := C/L
  have hd : 0 < δ := div_pos hC hL0
  have hd' : δ ≤ 1/2 := (div_le_iff₀ hL0).mpr (by linarith)
  have hdR : C/(R:ℝ) ≤ δ := div_le_div_of_nonneg_left hC.le hL0 hLR
  let J := I.filter fun Y => L ≤ Y ∧ Y ≤ (x:ℝ)^(0.45:ℝ)
  let M := fun Y : ℝ => (Icc 1 (3*x) : Finset ℕ).filter (fun d : ℕ => |(d:ℝ)-Y| ≤ δ*Y)
  refine pay hP J M id δ S f hd.le hd' le_rfl
    ((Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hI) ?_ ?_ hS ?_ ω a ha
  · intro Y h
    have hY := (mem_filter.mp h).2.1
    refine ⟨hL0.trans_le hY,hc.trans ?_⟩
    exact le_trans (le_of_eq (div_mul_cancel₀ C hL0.ne').symm)
      (mul_le_mul_of_nonneg_left hY hd.le)
  · intro Y h d hdY
    have hy := (mem_filter.mp h).2
    refine ⟨(mem_filter.mp hdY).2,?_⟩
    have ht := (abs_le.mp (mem_filter.mp hdY).2).2
    have hY := hL0.trans_le hy.1
    have hh : (d:ℝ) ≤ 2*(x:ℝ)^(0.45:ℝ) := by
      nlinarith [hy.2]
    rw [pow_zero,Real.rpow_zero,mul_one,mul_one] at hgap
    refine hh.trans ((mul_le_mul_of_nonneg_right hgap (by positivity)).trans_eq ?_)
    rw [← Real.rpow_add (by positivity)]
    norm_num
  intro n hn
  have hn' := mem_Icc.mp (hS hn)
  by_cases h : f n = 0
  · rw [h,abs_zero]
    have h0 := Real.log_natCast_nonneg x
    unfold exceptional divisorWeight
    split <;> positivity
  obtain ⟨Y,hY,d,hdiv,hlo,hhi,ht⟩ := he n hn h
  have hD : d ∈ J.biUnion M := mem_biUnion.mpr ⟨Y,mem_filter.mpr ⟨hY,hlo,hhi⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdiv hn'.1,
      (Nat.le_of_dvd hn'.1 hdiv).trans hn'.2⟩,
      ht.trans (mul_le_mul_of_nonneg_right hdR (hL0.le.trans hlo))⟩⟩
  rw [exceptional,ite_eq_left (show ∃ d ∈ J.biUnion M, d ∣ n from ⟨d,hD,hdiv⟩),mul_one]
  exact hf n hn

#print axioms fine_paid
end PrimeGap37.PreX
end

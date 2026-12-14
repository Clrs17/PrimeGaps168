import Target168PeriodFrontMean

/-! target168_periodfront_outer.md §3. Restore the fixed divisor power at the
original coherent class without changing the unweighted summation domain. -/
noncomputable section
open Finset Filter PrimeGap186
namespace PrimeGap37.PeriodFront.Outer

theorem actual_growth (k J : ℕ) {C W : ℝ} (hC : 1≤C) (hW : 0≤W) :
    ∃ P : ℕ, ∃ K : ℝ, 0<K ∧
      ∀ (x M N c : ℝ) (α β : ℕ →₀ ℂ) (U : Finset ℕ) (a : ℕ → ℕ),
      Real.exp 1 ≤ x → 0<c → valid x M N c C W k α β →
      U ⊆ Icc 1 ⌊x^(0.539:ℝ)⌋₊ → (∀ m ∈ U, (a m).Coprime m) →
      (∑ m ∈ U, (m.divisors.card:ℝ)^J *
        ‖fullDiscrepancy (finiteConvolution α β) m (a m)‖) ≤ K*x*(Real.log x)^P := by
  obtain ⟨P,K,hK,h⟩ := weighted_fullDiscrepancy_positiveSupport_log_growth
    0.539 (by norm_num) (by norm_num) (2*k+1) J ((2*k:ℕ):ℝ) (C^3) (one_le_pow₀ hC)
  refine ⟨P,K*(W^2+1),by positivity,?_⟩
  intro x M N c α β U a hx hc hd hU ha
  have hx' := (Real.one_le_exp zero_le_one).trans hx
  have hp := zero_lt_one.trans_le hx'
  obtain ⟨_,hmn,hm,hn,hα,hβ⟩ := hd
  obtain ⟨hs,hb⟩ := finiteConvolution_support_and_divisor_bound α β x M N c C W k
    hx' ((Real.rpow_pos_of_pos hp _).trans_le hm) ((Real.rpow_pos_of_pos hp _).trans_le hn)
    hc hC hW hmn
    (fun n h' => ⟨(hα n h').1,(hα n h').2.1⟩)
    (fun n h' => ⟨(hβ n h').1,(hβ n h').2.1⟩)
    (fun n h' => (hα n h').2.2) (fun n h' => (hβ n h').2.2)
  refine h x hx (W^2+1) (by positivity) U hU a ha (finiteConvolution α β) hs ?_
  intro n _
  rw [Real.rpow_natCast]
  have hlog := Real.log_nonneg hx'
  refine (hb n).trans ?_
  gcongr
  exact le_add_of_nonneg_right zero_le_one

theorem actual_weight (k J : ℕ) {C W : ℝ} (hC : 1≤C) (hW : 0≤W) :
    ∃ P : ℕ, ∃ K : ℝ, 0<K ∧
      ∀ (x M N c : ℝ) (α β : ℕ →₀ ℂ) (U : Finset ℕ) (a : ℕ → ℕ),
      Real.exp 1 ≤ x → 0<c → valid x M N c C W k α β →
      U ⊆ Icc 1 ⌊x^(0.539:ℝ)⌋₊ → (∀ m ∈ U, (a m).Coprime m) →
      ∀ A K₀ : ℝ, 0<K₀ →
      (∑ m ∈ U, ‖fullDiscrepancy (finiteConvolution α β) m (a m)‖) ≤
        K₀*x/(Real.log x)^(2*A+(P:ℝ)) →
      (∑ m ∈ U, (m.divisors.card:ℝ)^J *
        ‖fullDiscrepancy (finiteConvolution α β) m (a m)‖) ≤ (K₀+K)*x/(Real.log x)^A := by
  obtain ⟨P,K,hK,h⟩ := actual_growth k (2*J) hC hW
  refine ⟨P,K,hK,?_⟩
  intro x M N c α β U a hx hc hd hU ha A K₀ hK₀ hsmall
  have hp := (Real.exp_pos 1).trans_le hx
  have hlog := Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hx)
  exact sum_divisor_weighted_log_saving_of_two_bounds U J
    (fun m => ‖fullDiscrepancy (finiteConvolution α β) m (a m)‖)
    (fun _ _ => norm_nonneg _) x (Real.log x) A K₀ K P hp.le hlog hK₀ hK
    hsmall (h x M N c α β U a hx hc hd hU ha)

#print axioms actual_growth
#print axioms actual_weight
#print axioms PrimeGap186.sum_divisor_weighted_log_saving_of_two_bounds
#print axioms PrimeGap186.weighted_fullDiscrepancy_positiveSupport_log_growth
end PrimeGap37.PeriodFront.Outer

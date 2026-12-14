import Target168PreULayer
import Target168PreUCofactors

/-! Independent import test and the separated ordered-slot specialization. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreU
open ExtT Helmert GateAuditFrozen RoughChoice
open GateAuditCenter (Test)
open UnifiedError (discrepancy)
open RoughSchedule (read)

variable {τ ι : Type*} {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ}
    {α β : ℕ → ι → ℕ →₀ ℂ} {k e : ℕ} {c C W L : ℝ}
    {T : Test} {j l : ℕ}

theorem through_b1_of_slots (hle : ExtY.Legal T j l)
    (hc : 0<c) (hC : 1≤C) (hW : 0≤W) (hL : 0≤L)
    (hd : ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
      validEighth x (M x i) (N x i) c C W k (α x i) (β x i))
    (hw : ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
      SlotFibres τ x (N x i) C L e (β x i))
    (hs : BOneSize active N (b1Sigma0 (read (actualRow T).2.1))) (κ : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℕ in atTop,
      ∀ i : Box.Owner, ∀ col : ExtY.Colour x (Mass.W H x) i, ∀ a,
      ExtY.Projects (root x) col a → ∀ b, active x b →
      ∀ (window : Finset ℕ) (g : ℕ → ℝ),
        (∀ n, finiteConvolution (α x b) (β x b) n =
          if n ∈ window then (g n : ℂ) else 0) →
        (∑ q ∈ b1Moduli i j l x, PreX.weight q * |discrepancy window g q a|) ≤
          D*x/(Real.log x)^(39+κ) :=
  through_b1 hle (Or.inl (of_slot_fibres hc hC hW hL hd hw)) hs κ

#print axioms PrimeGap186.balanced_bv_masked_uniform_log_saving
#print axioms PrimeGap186.balanced_bv_meanTerm_uniform_log_saving
#print axioms PrimeGap186.weighted_fullDiscrepancy_positiveSupport_log_growth
#print axioms PrimeGap186.sum_divisor_weighted_log_saving_of_two_bounds
#print axioms PrimeGap186.exists_siegelWalfisz_norm_twistedChebyshevSum_le
#print axioms PrimeGap186.largest_prime_windows_all_moduli_siegelWalfisz
#print axioms PrimeGap186.sum_card_divisors_pow_div_le_log_pow
#print axioms PrimeGap186.single_dense_iff
#print axioms PrimeGap186.sourceDeltaZero_rough_dyadic_lowerOrder_uniform_log_saving
#print axioms PrimeGap186.sourceTypeI_II_lowerOrder_dense_uniform_log_saving
#print axioms PrimeGap186.sourceTypeI_II_lowerOrder_dense_long_SW
#print axioms low_separated
#print axioms of_windows
#print axioms of_slot_fibres
#print axioms physical_dense
#print axioms middle_moduli_eventually
#print axioms dense_b1
#print axioms weighted_b1
#print axioms middle_separated
#print axioms through_b1
#print axioms through_b1_of_slots
end PrimeGap37.PreU

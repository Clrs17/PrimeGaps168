import Target168PreRowsGeometric
import Target168PreHighTotal
import Target168PreFull
/-! Uniform small constants before the choice of any separated panel.
The short label is the same on both legs and does not carry the modulus
sign. The geometric sum has a single logarithmic loss. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open PreMoving
theorem geo_sqrt {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, Real.sqrt (geoFee x) ≤ (x:ℝ)^ε := by
  have hp : 0 < 1-ratio := sub_pos.mpr ratio_lt
  let C := (∑' n : ℕ, gCost n)^2 * ((1-ratio)⁻¹*4)
  filter_upwards [power_log (show 0 < ε * (2:ℕ) by positivity) C
    (by unfold C; positivity) 1] with x h
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [← Real.rpow_mul_natCast (by positivity)]
  refine le_trans (le_of_eq ?_) h
  simp only [C,geoFee,geBound,logCap,Real.rpow_zero,pow_one]
  ring

theorem coefficient_cap (e r : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ (ms : Finset ℕ+) (α : ℕ+ → ℂ) (B : ℝ),
      B ≤ (Real.log x)^r → (∀ m ∈ ms, m.val ≤ x^2) →
      (∀ m ∈ ms, ‖α m‖ ≤ B*(ExtH.tau m)^e) →
      ∀ m ∈ ms, ‖α m‖ ≤ (x:ℝ)^ε := by
  let δ := ε/(e+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have h : δ*e < ε := by
    rw [show δ = ε/((e:ℝ)+1) from rfl,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith
  filter_upwards [power_log h 1 zero_le_one r,tau_cap 2 _ hδ,eventually_gt_atTop 1]
    with x hp ht hx
  intro ms α B hb hm ha n hn
  have hu : ExtH.tau n ≤ (x:ℝ)^δ := ht _ (hm n hn)
  have hn' : 0 ≤ ExtH.tau n := by unfold ExtH.tau; positivity
  have hl : 0 ≤ Real.log x := Real.log_natCast_nonneg _
  have hw : B ≤ logCap x^r :=
    hb.trans (pow_le_pow_left₀ hl (by unfold logCap; linarith) _)
  rw [one_mul,Real.rpow_mul_natCast (by positivity),mul_comm] at hp
  exact (ha n hn).trans ((mul_le_mul hw (pow_le_pow_left₀ hn' hu _) (pow_nonneg hn' _)
    (by unfold logCap; positivity)).trans hp)

#print axioms geo_sqrt
#print axioms coefficient_cap

end PrimeGap37.PreDiv
end


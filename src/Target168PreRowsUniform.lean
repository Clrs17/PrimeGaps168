import Target168PreRowsLoss
import Target168PreTauCap
/-! One eventual threshold, chosen before the moduli, sign, dyadic
labels and all the samples. The cap includes the active-prime prices. -/
noncomputable section
open Finset Filter
namespace PrimeGap37.PreMoving
open PreRows PreRegular PreX Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 2300000

theorem bins_le {x : ℕ} {M : ℝ} (hx : 1 ≤ (x:ℝ)) (hM : 1 ≤ M) (hm : M ≤ x) :
    (nBins M:ℝ) ≤ (1+(Real.log 2)⁻¹)*logCap x := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : (2:ℝ)^(Nat.log 2 ⌊M⌋₊) ≤ x := by
    have hz : 0 < ⌊M⌋₊ := Nat.le_floor (by simpa using hM)
    exact le_trans (by exact_mod_cast Nat.pow_log_le_self 2 hz.ne' :
      (2:ℝ)^(Nat.log 2 ⌊M⌋₊) ≤ (⌊M⌋₊:ℝ)) ((Nat.floor_le (by linarith)).trans hm)
  have h := Real.log_le_log (by positivity) hl
  rw [Real.log_pow] at h
  have h' := (le_div_iff₀ hp).mpr h
  unfold nBins logCap
  push_cast
  rw [div_eq_mul_inv] at h'
  nlinarith [Real.log_nonneg hx, inv_pos.mpr hp]

theorem small_constant {η : ℝ} (hη : 0 < η) (D : ℝ) (hd : 0 ≤ D) :
    ∀ᶠ x : ℕ in atTop, D ≤ (x:ℝ)^η := by
  simpa only [Real.rpow_zero,pow_zero,mul_one] using PreX.power_log hη D hd 0

theorem omega_eventually {R B ε : ℝ} (hr : 0 < R) (hb : 0 ≤ B) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, omegaCap x R B ((x:ℝ)^ε) := by
  obtain ⟨C,hc,h⟩ := cap_uniform hb hr (half_pos he)
  filter_upwards [PreX.power_log (half_lt_self he) C hc.le 0,eventually_ge_atTop 1] with x hx h1
  rw [pow_zero,mul_one] at hx
  exact fun n hs hn => (h x (by exact_mod_cast h1) n hs hn).trans hx

structure Uniform (x R B t : ℝ) (X : ℕ) : Prop where
  omega : omegaCap x R B t
  tau : ∀ n : ℕ, n ≤ X → (n.divisors.card:ℝ) ≤ t
  all : ∀ M P Q : ℝ, 1 ≤ M → M ≤ x → P ≤ t → Q ≤ t → Caps t t t P Q M ⌊t⌋₊

theorem uniform {R B η : ℝ} (hr : 0 < R) (hb : 0 ≤ B) (hη : 0 < η) (J : ℕ) :
    ∀ᶠ x : ℕ in atTop, Uniform x R B ((x:ℝ)^(η/100)) (x^J) := by
  have he : 0 < η/100 := by positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [omega_eventually hr hb he,PreX.tau_cap J _ he,
    small_constant he 13107200 (by norm_num),small_constant he _ (pSum_nonneg (3/2)),
    small_constant he _ (pSum_nonneg (4/3)),small_constant he _ (pSum_nonneg (7/3)),
    PreX.power_log he (1+(Real.log 2)⁻¹) (by positivity) 1,eventually_ge_atTop 1]
    with x ho ht hc hp₁ hp₂ hp₃ hn hx
  rw [Real.rpow_zero,mul_one,pow_one] at hn
  refine ⟨ho,ht,fun M P Q hM hm hp hq => ⟨hc,hp₁,hp₂,hp₃,le_rfl,le_rfl,hp,hq,?_,
    Nat.floor_le (by positivity)⟩⟩
  exact (bins_le (by exact_mod_cast hx) hM hm).trans hn

end PrimeGap37.PreMoving
end

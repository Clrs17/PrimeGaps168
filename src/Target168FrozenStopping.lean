import Target168SwitchStoppingIdentity

/-! Frozen stopping thresholds and the exact length bookkeeping for the
    tricolour separation in target168_last_solution.md. -/
noncomputable section
open Finset
namespace PrimeGap37.SwitchStopping

/-- The stopping expansion remains exact when the other complete colour is
    replaced by a positive representative of its multiplicative cell. -/
theorem frozen_stopping_identity (Z B J : ℝ) (w : ℕ) (hJ : 0 < J) (hJB : J < B) :
    roughProd (smallPrimes Z) w =
      crossSum (B / J) 1 w (smallPrimes Z) + freeSum (B / J) 1 w (smallPrimes Z) := by
  have hP : ∀ q ∈ smallPrimes Z, q.Prime :=
    fun q hq => (mem_smallPrimes.mp hq).1
  have h1 : ((1 : ℕ) : ℝ) < B / J := by
    rw [Nat.cast_one]
    exact (one_lt_div hJ).2 hJB
  exact stopping_identity_aux (smallPrimes Z) hP (B / J) 1 w h1

/-- Changing the frozen anchor only changes the exact decomposition; it does
    not create a boundary error or alter the original rough weight. -/
theorem frozen_anchor_change (Z B J K : ℝ) (w : ℕ)
    (hJ : 0 < J) (hJB : J < B) (hK : 0 < K) (hKB : K < B) :
    crossSum (B / J) 1 w (smallPrimes Z) + freeSum (B / J) 1 w (smallPrimes Z) =
      crossSum (B / K) 1 w (smallPrimes Z) + freeSum (B / K) 1 w (smallPrimes Z) := by
  rw [← frozen_stopping_identity Z B J w hJ hJB,
    ← frozen_stopping_identity Z B K w hK hKB]

/-- On the surviving three-smooth branch, pairwise lower bounds on the free
    axes bound the complete short product, including the specified prime product. -/
theorem three_smooth_short_bound {θ a m₀ ε κ₁ κ₂ κ₃ : ℝ}
    (hm₀ : m₀ = θ - (κ₁ + κ₂ + κ₃))
    (h₁₂ : 1 - a - ε < κ₁ + κ₂)
    (h₁₃ : 1 - a - ε < κ₁ + κ₃)
    (h₂₃ : 1 - a - ε < κ₂ + κ₃) :
    m₀ < (3 * a - 1) / 2 + (θ - 1) + 3 * ε / 2 := by
  linarith

/-- The high-row refinement uses the middle colour's anchor and the other two
    free axes. The specified prime mass `p` stays in `m₀`. -/
theorem high_row_short_bound {θ p a u lam m₀ ε η : ℝ}
    {x₁ x₂ x₃ d₂ κ₁ κ₂ κ₃ : ℝ}
    (hsum : x₁ + x₂ + x₃ = θ - p)
    (hm₀ : m₀ = θ - (κ₁ + κ₂ + κ₃))
    (hκ₂ : κ₂ = x₂ - d₂)
    (h₁₃ : 1 - a - ε < κ₁ + κ₃)
    (hd₂ : d₂ < a - p - x₃ + η)
    (hx₁ : x₁ < lam + u) (hlam : lam = 1 - 2 * a) :
    m₀ < u + ε + η := by
  linarith

/-- Adding the two pairs containing one free axis gives the lower bound used
    by the high-row minimum-colour gate. -/
theorem three_smooth_free_axis_lower {θ a m₀ ε κᵢ κⱼ κₖ : ℝ}
    (hm₀ : m₀ = θ - (κᵢ + κⱼ + κₖ))
    (hij : 1 - a - ε < κᵢ + κⱼ)
    (hik : 1 - a - ε < κᵢ + κₖ) :
    κᵢ > (1 - 2 * a) + m₀ - (θ - 1) - 2 * ε := by
  linarith

/-- A larger complete-colour anchor leaves a fixed positive free cofactor. -/
theorem free_axis_lower_bound {θ p a lam δ η xᵢ xⱼ dᵢ κᵢ : ℝ}
    (hκ : κᵢ = xᵢ - dᵢ)
    (hanchor : θ - p - xᵢ - η ≤ 2 * xⱼ)
    (hd : dᵢ < a - p - xⱼ + η)
    (hxi : lam + p < xᵢ) (hp : 0 ≤ p)
    (hθ : -δ ≤ θ - 1) (hlam : lam = 1 - 2 * a)
    (hsmall : δ + 3 * η < lam) :
    lam / 2 < κᵢ := by
  linarith

/-- The same free cofactor is at most the original small colour. -/
theorem free_axis_upper_bound {p a xᵢ dᵢ κᵢ : ℝ}
    (hκ : κᵢ = xᵢ - dᵢ) (hd : 0 ≤ dᵢ)
    (hxi : xᵢ < a - p) (hp : 0 ≤ p) (ha : a ≤ 0.43662) :
    κᵢ < 0.43663 := by
  linarith

/-- Uniform power saving for fixed-scale and moving coarse-cell endpoints. -/
theorem moving_endpoint_exponent {a : ℝ} (ha : a ≤ 0.43662) :
    (0.539 : ℝ) + a ≤ 0.97562 := by
  norm_num at *
  linarith

/-- Uniform power saving for the same-cell two-prime endpoint count. -/
theorem same_cell_prime_exponent {a : ℝ} (ha : 0.4 ≤ a) :
    (0.539 : ℝ) + 2 * (1 - 2 * a) ≤ 0.939 := by
  norm_num at *
  linarith

/-- The backfill threshold starts above one, so a genuine last prime exists;
    an empty prefix before that first prime is still allowed. -/
theorem backfill_threshold_gt_one {x a ε η W₁ W₂ : ℝ}
    (hx : 1 < x) (hεη : η < ε) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂)
    (hW : W₁ * W₂ < x ^ (a - 2 * ε + η)) :
    1 < x ^ (a - ε) / (W₁ * W₂) := by
  have hpow : x ^ (a - 2 * ε + η) < x ^ (a - ε) :=
    Real.rpow_lt_rpow_of_exponent_lt hx (by linarith)
  rw [lt_div_iff₀ (mul_pos hW₁ hW₂)]
  simpa only [one_mul] using hW.trans hpow

#print axioms frozen_stopping_identity
#print axioms frozen_anchor_change
#print axioms three_smooth_short_bound
#print axioms high_row_short_bound
#print axioms three_smooth_free_axis_lower
#print axioms free_axis_lower_bound
#print axioms free_axis_upper_bound
#print axioms moving_endpoint_exponent
#print axioms same_cell_prime_exponent
#print axioms backfill_threshold_gt_one
end PrimeGap37.SwitchStopping

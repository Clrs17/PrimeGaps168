import Target168PreFull
/-! rough_initial §§1--2. Bounds for the true 1/10^8 cut. Fix the
order of smoothness before taking x large. The proof is symbolic in J. -/
open Finset Filter
open scoped Classical FourierTransform SchwartzMap
noncomputable section
namespace PrimeGap37.PrePoisson
open PeriodFront.Window ExtH
set_option maxHeartbeats 1600000

def seminorm (F : 𝓢(ℝ,ℂ)) (J : ℕ) := SchwartzMap.seminorm ℝ (J+2) 0 (𝓕 F)
def tailConst (J : ℕ) : ℝ := 2^J * ∑' k : ℤ, 1/(k:ℝ)^2

theorem trunc_pow {X : ℕ} (hx : 1 ≤ (X:ℝ)) {J : ℕ} (hj : 10000000000 ≤ J) :
    (X:ℝ)^50 ≤ (trunc X)^J := by
  unfold trunc
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hx),← Real.rpow_natCast (X:ℝ) 50]
  apply Real.rpow_le_rpow_of_exponent_le hx
  have h : (10000000000:ℝ) ≤ J := by exact_mod_cast hj
  push_cast
  linarith

theorem cap_small {X : ℕ} (hx : 1 ≤ (X:ℝ)) (q : ℕ+) (hq : q.val ≤ X)
    (a : FreeAxis) (hn : 1 ≤ a.N) {J : ℕ} (hj : 10000000000 ≤ J)
    (hC : tailConst J ≤ X) (hF : seminorm a.F J ≤ X) :
    tailCost a.F J q.val a.N (trunc X / 2) ≤ 1/(X:ℝ)^40 := by
  have hq0 : 0 < (q.val:ℝ) := Nat.cast_pos.mpr q.property
  have hn0 := zero_lt_one.trans_le hn
  have hx0 := zero_lt_one.trans_le hx
  have ht : 0 < trunc X := by unfold trunc; positivity
  have hs : 0 ≤ tailConst J := mul_nonneg (by positivity) (tsum_nonneg (fun _ => by positivity))
  have hF0 : 0 ≤ seminorm a.F J := apply_nonneg _ _
  have ht' : (q.val:ℝ)/a.N ≤ X := (div_le_self hq0.le hn).trans (Nat.cast_le.mpr hq)
  have eq : tailCost a.F J q.val a.N (trunc X / 2) =
      (q.val/a.N)*seminorm a.F J*tailConst J/(trunc X)^J := by
    rw [tailCost,tailCap,div_pow (trunc X) 2 J]
    unfold seminorm tailConst
    field_simp
  rw [eq]
  refine (div_le_div₀ (by positivity : 0 ≤ (X:ℝ)*X*X) (mul_le_mul (mul_le_mul ht' hF hF0 (by positivity))
    hC hs (by positivity)) (by positivity) (trunc_pow hx hj)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rw [show (X:ℝ)*X*X*X^40 = (X:ℝ)^43 by ring]
  exact pow_le_pow_right₀ hx (by norm_num)

theorem cap_ready (J : ℕ) (hj : 10000000000 ≤ J) :
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ+, q.val ≤ X → ∀ a : FreeAxis, 1 ≤ a.N →
    a.sup ≤ (X:ℝ)^2 → seminorm a.F J ≤ X →
    a.sup + 1/(X:ℝ)^40 ≤ (X:ℝ)^3 ∧
      ∃ j, tailCost a.F j q.val a.N (trunc X/2) ≤ 1/(X:ℝ)^40 := by
  filter_upwards [eventually_ge_atTop 2,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (tailConst J))] with X h hc
  intro q hq a hn hs hf
  have h2 : 2 ≤ (X:ℝ) := by exact_mod_cast h
  have h1 : 1 ≤ (X:ℝ) := by linarith
  refine ⟨?_,J,cap_small h1 q hq a hn hj hc hf⟩
  have h3 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (one_le_pow₀ h1 (n:=40))
  nlinarith only [hs,h3,one_le_pow₀ h1 (n:=2),mul_le_mul_of_nonneg_right h2 (sq_nonneg (X:ℝ))]

#print axioms trunc_pow
#print axioms cap_small
#print axioms cap_ready
end PrimeGap37.PrePoisson
end

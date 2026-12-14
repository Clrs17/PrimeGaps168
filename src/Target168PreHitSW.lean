import Target168PreHitCofactor
import Target168PreHitWindow
/-! last_solution §1. Keep the whole non-crossed anchor in one
factor. For the SW test only, pull its selected divisor into the
cofactor of the interval. The old and new slab constraints are both
retained on the unmarked quotient. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreHit
open PreUX PreThree ExtU
open PeriodFront.Outer (shortSW)
variable {x R A j b d k t q r a : ℕ} {V : Finset ℕ} {h l J : ℝ}
set_option maxHeartbeats 2000000

variable {N : ℝ}

theorem remain_sw (s : ℕ) (B : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ (R b : ℕ) (N h l J : ℝ) (g : ℕ → ℝ) (V : Finset ℕ),
    0 ≤ N → Set.OrdConnected (V : Set ℕ) →
    (∀ n ∈ slab R X b, (n:ℝ) ≤ 4*N) →
    (∀ u ∈ V, ∀ k ∈ parts X h l J u, (X:ℝ)^(0.05:ℝ) ≤ ((u/k:ℕ):ℝ)) →
    (∀ d, 0 < d → |g d| ≤ tau d^s*(Real.log X)^s) →
    shortSW X N B 1 1 (side (conv g (remain V X h l J)) R X b) := by
  filter_upwards [PreDiv.coefficient_cap s s (by norm_num : (0:ℝ)<0.01),
    PreX.tau_cap 2 0.01 (by norm_num),sw_absorb B,eventually_ge_atTop 2] with X hw ht ha hx
  intro R b N h l J g V hN hc hb hv hg q r a hq hr hu
  rw [segments g (by omega : 0 < X) hb hv,filter_finset_sum,fullDiscrepancy_finset_sum]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (ha N ((X:ℝ)^(0.05:ℝ)) _ hN le_rfl (Nat.cast_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (cofactor_count hN) (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun d hd => ?_
  have hd₀ := (mem_filter.mp hd).1
  obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd₀
  have hd' : d ≤ X^2 := hd₂.trans (by rw [sq];exact Nat.mul_le_mul_right _ hx)
  have hc' : ((parts X h l J d).card:ℝ) ≤ (X:ℝ)^(0.01:ℝ) :=
    (parts_le hd₁).trans (ht d hd')
  rw [filter_finset_sum,fullDiscrepancy_finset_sum]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b:=∑ _ ∈ parts X h l J d,
    (X:ℝ)^(0.01:ℝ)*(12*((q*r).divisors.card:ℝ))) (sum_le_sum ?_) ?_
  · intro k hk
    have hkd := (mem_filter.mp hk).2
    have hk' := Nat.div_pos (Nat.le_of_dvd hd₁ hkd) (Nat.pos_of_dvd_of_pos hkd hd₁)
    refine segment_bound g (by positivity) ?_ hc hd₀ hq hr hu
    let u : ℕ+ := ⟨d/k,hk'⟩
    have hh := hw {u} (fun n => (g n.val:ℂ)) _ (le_refl ((Real.log X)^s))
    have hv' : ‖(g u.val:ℂ)‖ ≤ (X:ℝ)^(0.01:ℝ) := by
      refine hh ?_ ?_ u (mem_singleton_self _)
      · intro n hn
        rw [mem_singleton.mp hn]
        exact (Nat.div_le_self d k).trans hd'
      intro n hn
      rw [mem_singleton.mp hn,Complex.norm_real,Real.norm_eq_abs,mul_comm]
      exact hg _ hk'
    rw [Complex.norm_real,Real.norm_eq_abs] at hv'
    exact hv'
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc' (by positivity)).trans_eq (by ring)

#print axioms remain_sw
end PrimeGap37.PreHit
end

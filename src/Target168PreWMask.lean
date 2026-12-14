import Target168PreWParseval
/-! 80:1668--1670, exact sixth-power multiplier with the shared
zero-mode correction. The elementary prime estimate includes p=2. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreW
set_option maxHeartbeats 1500000

def chance (p : ℕ) : ℝ := (Nat.gcd 3 (p-1):ℝ)/((p:ℝ)-1)
def cost (p : ℕ) := (‖kappa3 p‖ + p * chance p ^ (1/6:ℝ)) ^ 6
def multiplier (e : ℕ) : ℝ := ∏ p ∈ e.primeFactors, cost p

theorem kappa3_norm {p : ℕ} (hp : p.Prime) : ‖kappa3 p‖ ≤ 3 := by
  have hh : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have hi : ‖(p:ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv,Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ hh
  unfold kappa3
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) (le_refl _)).trans
  rw [norm_one,norm_pow]
  nlinarith [norm_nonneg (p:ℂ)⁻¹]

theorem chance_bound {p : ℕ} (hp : p.Prime) : 0 ≤ chance p ∧ chance p ≤ 6/(p:ℝ) := by
  have h2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h3 : (Nat.gcd 3 (p-1):ℝ) ≤ 3 := by exact_mod_cast Nat.gcd_le_left (p-1) (by decide : 0 < 3)
  unfold chance
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ h1 (by linarith)]
  nlinarith

theorem cost_bound {p : ℕ} (hp : p.Prime) : cost p ≤ 9^6 * (p:ℝ)^5 := by
  have h2 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have h0 := zero_lt_one.trans_le h2
  obtain ⟨hc,hc'⟩ := chance_bound hp
  have h1 : (p:ℝ)*chance p^(1/6:ℝ) ≤ 6 * (p:ℝ)^(5/6:ℝ) := by
    have h := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc hc' (by norm_num : (0:ℝ) ≤ 1/6)) h0.le
    rw [Real.div_rpow (by norm_num) h0.le,← mul_div_assoc,mul_comm _ ((6:ℝ)^(1/6:ℝ)),
      mul_div_assoc] at h
    have he : (p:ℝ)/(p:ℝ)^(1/6:ℝ) = (p:ℝ)^(5/6:ℝ) := by
      rw [show (5/6:ℝ) = 1-1/6 by norm_num,Real.rpow_sub h0,Real.rpow_one]
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (6:ℝ))
        (by norm_num : (1/6:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)) (by positivity))
  have h3 := Real.one_le_rpow h2 (by norm_num : (0:ℝ) ≤ 5/6)
  have h4 : ‖kappa3 p‖ + p * chance p ^ (1/6:ℝ) ≤ 9*(p:ℝ)^(5/6:ℝ) := by
    linarith [kappa3_norm hp]
  refine (pow_le_pow_left₀ (by positivity) h4 6).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast h0.le]
  norm_num

theorem multiplier_bound {e : ℕ} (he : Squarefree e) :
    multiplier e ≤ ((9:ℝ)^6)^e.primeFactors.card * (e:ℝ)^5 := by
  refine (prod_le_prod₀ (s:=e.primeFactors) (f:=cost) (fun p _ => by unfold cost; positivity)
    (fun _ h => cost_bound (Nat.prime_of_mem_primeFactors h))).trans_eq ?_
  rw [prod_mul_distrib,prod_const,prod_pow,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree he]

#print axioms kappa3_norm
#print axioms chance_bound
#print axioms cost_bound
#print axioms multiplier_bound
end PrimeGap37.PreW
end

import Target168PreHighMultiplicity
/-! Aggregate signed products only after fixing the common modulus
phase. Actual frequencies have multiplicity ≤ 4τ(P|k|)². -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT PrePoisson
variable {X : ℕ} {H u s l m : ℝ} {Q : Finset ℕ+}

open PreSecond
theorem tauThree_one {k : ℕ} (hk : k ≠ 0) : 1 ≤ tauThree k := by
  have h := single_le_sum (f:=tau) (fun _ _ => Nat.cast_nonneg _)
    (Nat.mem_divisors.mpr ⟨one_dvd k,hk⟩)
  simpa [tauThree,tau] using h

theorem group_products : ∀ᶠ X : ℕ in atTop,
    ∀ {L : ℝ} {D : Finset Fourier} {t : Triple},
    P t ≤ X^3 → L ≤ (X:ℝ)^11 → (∀ h ∈ D, divides t h) →
    (∀ h ∈ D, ell t h ∈ ExtH.freqBox L) →
    ∀ (f : ℤ → ℂ), (∑ h ∈ D, ‖f (ell t h)‖) ≤
      (X:ℝ)^(eps/4) * ∑ k ∈ ExtH.freqBox L, tauThree k.natAbs * ‖f k‖ := by
  have he := eps_pos
  have hε : eps/32*(2:ℕ) < eps/4 := by push_cast;linarith
  filter_upwards [tau_cap 14 (eps/32) (by positivity),power_log hε 4 (by norm_num) 0]
    with X hu hlog
  intro L D t ht hL hd hm f
  rw [← sum_fiberwise_of_maps_to hm,mul_sum]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨hk₀,hk'⟩ := ExtH.mem_freqBox.mp hk
  have hb := hk'.trans hL
  rw [← Int.natCast_natAbs,Int.cast_natCast] at hb
  have hk1 : k.natAbs ≤ X^11 := by exact_mod_cast hb
  have hn := hu (P t*k.natAbs) ((Nat.mul_le_mul ht hk1).trans_eq (by ring))
  have h := pow_le_pow_left₀ (show 0 ≤ 2 * tau (P t*k.natAbs) by unfold tau; positivity)
    (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2)) 2
  rw [pow_zero,mul_one,Real.rpow_mul_natCast (Nat.cast_nonneg _)] at hlog
  have hf := (triple_count hd hk₀).trans (h.trans ((le_of_eq (by ring)).trans hlog))
  simp_rw [← mul_assoc]
  refine le_trans (b:=∑ _ ∈ D.filter (fun i => ell t i = k), ‖f k‖) ?_ ?_
  · exact sum_le_sum fun i hi => le_of_eq (by rw [(mem_filter.mp hi).2])
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hf.trans (le_mul_of_one_le_right (by positivity)
    (tauThree_one (by simpa using hk₀)))) (norm_nonneg _)

#print axioms tauThree_one
#print axioms group_products

end PrimeGap37.PreDiv
end


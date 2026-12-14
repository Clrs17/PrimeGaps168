import Target168PreRowsTransformed
/-! Restore the minimum original modulus Q and the actual Poisson scale
uvw/H_b(Q). No change of the denominator in the final comparison. -/
noncomputable section
namespace PrimeGap37.PreMoving
open PreRows PreTV ExtT ExtV ExtVRows
set_option maxHeartbeats 2600000

theorem prefactor_shift {x q q' : ℝ} (m A B P : ℝ) (hx : 0 < x) (h : x^q' ≤ 2*x^q) :
    prefactor x q m A B P truncEps ^ 2 ≤ 2 * prefactor x q' m A B P truncEps ^ 2 := by
  rw [prefactor_eq hx,prefactor_eq hx,← Real.rpow_mul_natCast hx.le,← Real.rpow_mul_natCast hx.le]
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hx q)
  rw [mul_right_comm (2:ℝ),← Real.rpow_add hx]
  have hh : prefactorExp q m A B P truncEps * (2:ℕ) + q =
      prefactorExp q' m A B P truncEps * (2:ℕ) + q' := by
    unfold prefactorExp logHb logH0
    push_cast
    ring
  rw [hh,Real.rpow_add hx,mul_comm _ ((x:ℝ)^q')]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem poisson_eq {C K : ℝ} (hc : 0 ≤ C) (hk : 0 < K) :
    poissonWeight C K = K^2 / (K+C)^3 := by
  rw [poissonWeight,show (-3:ℝ)=-((3:ℕ):ℝ) by norm_num,
    Real.rpow_neg (by positivity),Real.rpow_natCast]
  have h : 1+C/K = (K+C)/K := by field_simp
  rw [h]
  field_simp

theorem poisson_shift {C K c k : ℝ} (hc : 0 < C) (hk : 0 < K) (hp : 0 < k)
    (h₁ : C ≤ c) (h₂ : K ≤ 2*k) (h₃ : k ≤ 8*K) :
    poissonWeight c k ≤ 512 * poissonWeight C K := by
  have hq := hc.trans_le h₁
  rw [poisson_eq hq.le hp,poisson_eq hc.le hk,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h₄ : K+C ≤ 2*(k+c) := by linarith
  exact (mul_le_mul (pow_le_pow_left₀ hp.le h₃ 2)
    (pow_le_pow_left₀ (by positivity) h₄ 3) (by positivity) (by positivity)).trans_eq (by ring)

theorem ratio_scale {Q q₁ q₂ q₃ K k W w : ℝ}
    (hQ : 0 < Q) (hK : 0 < K) (hk : 0 < k) (hW : 0 < W)
    (h₁ : Q ≤ q₁ ∧ q₁ ≤ 2*Q) (h₂ : Q ≤ q₂ ∧ q₂ ≤ 2*Q)
    (h₃ : Q ≤ q₃ ∧ q₃ ≤ 2*Q) (hw : W ≤ w ∧ w ≤ 2*W)
    (h : k*(w*Q^3) = K*(W*(q₁*q₂*q₃))) : K ≤ 2*k ∧ k ≤ 8*K := by
  have ha := hQ.trans_le h₁.1
  have hb := hQ.trans_le h₂.1
  have hc := hQ.trans_le h₃.1
  have hlo : Q^3 ≤ q₁*q₂*q₃ := by rw [pow_succ,sq];gcongr <;> tauto
  have hhi : q₁*q₂*q₃ ≤ (2*Q)^3 := by rw [pow_succ,sq];gcongr <;> tauto
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < W*Q^3 by positivity)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo hW.le) hK.le).trans
      (h.symm.le.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw.2
        (by positivity)) hk.le).trans_eq (by ring)))
  · apply le_of_mul_le_mul_right _ (show 0 < W*Q^3 by positivity)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw.1
      (by positivity)) hk.le).trans (h.le.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hhi hW.le) hK.le).trans_eq (by ring)))

end PrimeGap37.PreMoving
end

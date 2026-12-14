import Target168PreRowsGlobal
/-! Conversion from the literal primitive mean for r=w/e and the
pinching cost e⁵ to the dyadic form in rows §5. -/
open Finset
noncomputable section
namespace PrimeGap37.PreW
open PreRows
set_option maxHeartbeats 1500000

theorem peel_w {w e : ℕ} (he : e ∣ w) (M : ℝ) :
    (e:ℝ)^5 * (((w/e:ℕ):ℝ)^3*M^4+((w/e:ℕ):ℝ)^2*M^6) =
    (w:ℝ)^3*e^2*M^4 + (w:ℝ)^2*e^3*M^6 := by
  have h : (e:ℝ) * ((w/e:ℕ):ℝ) = (w:ℝ) := by exact_mod_cast Nat.mul_div_cancel' he
  conv_rhs => rw [← h]
  ring

theorem priced_mean {s g e : ℕ} {K W M : ℝ}
    (hd : e ∣ s*g) (hw : (s:ℝ)*g ≤ 2*W) (hW : 0 < W) (hk : 0 ≤ K) :
    ((s*g).totient:ℝ)^2 * (K * (e:ℝ)^5 *
      ((((s*g/e:ℕ):ℝ)^3*M^4+((s*g/e:ℕ):ℝ)^2*M^6))) ≤
    32*K*W^2*(W^3*e^2*M^4+W^2*e^3*M^6) := by
  have hφ : ((s*g).totient:ℝ) ≤ 2*W := by
    exact (Nat.cast_le.mpr (Nat.totient_le (s*g))).trans (by rw [Nat.cast_mul]; exact hw)
  rw [mul_assoc K,peel_w hd,Nat.cast_mul]
  have h1 := pow_le_pow_left₀ (by positivity) hw 3
  have h2 := pow_le_pow_left₀ (by positivity) hw 2
  have h3 := pow_le_pow_left₀ (by positivity) hφ 2
  refine (mul_le_mul h3 (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1
      (sq_nonneg (e:ℝ))) (by positivity : 0 ≤ M^4))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2
      (by positivity : 0 ≤ (e:ℝ)^3)) (by positivity : 0 ≤ M^6))) hk)
        (by positivity) (by positivity)).trans ?_
  nlinarith only [show 0 ≤ 16*K*W^4*(e:ℝ)^3*M^6 by positivity]

theorem end_price {W V U H M E Es K : ℝ}
    (hw : 0 < W) (hv : 0 < V) (hu : 0 < U) (hes : 0 < Es) (hh : H=U/W) :
    H^2/(V*U^2) * ((2*(V/Es)) * (32*K*W^2*(W^3*E^2*M^4+W^2*E^3*M^6))) =
      (64*K) * sixthCap W M E Es := by
  rw [hh,sixthCap]
  field_simp
  ring

#print axioms peel_w
#print axioms priced_mean
#print axioms end_price
end PrimeGap37.PreW
end

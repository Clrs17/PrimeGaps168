import Target168PreFlatGcd
/-! A uniform local price, before taking the product over γ. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreFlat
open PreRows PreHit
variable {g e N p : ℕ}
set_option maxHeartbeats 1600000

theorem local_price [hp : Fact p.Prime] {B y : ℝ} (hb : 0 ≤ B)
    (z : ℤ) (m n D : ℕ) (hbad : y ≤ 81*p)
    (hgood : ¬p ∣ z.natAbs → ¬p ∣ ((m:ℤ)-n).natAbs → ¬p ∣ D →
      y ≤ (108+B)*Real.sqrt p) :
    y ≤ (108+B)*localCell p z m n * localD p D := by
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have hu := Real.one_le_sqrt.mpr h1
  have hz := Real.one_le_sqrt.mpr (localD_one (p:=p) z.natAbs)
  have hd := Real.one_le_sqrt.mpr (localD_one (p:=p) ((m:ℤ)-n).natAbs)
  have hD := localD_one (p:=p) D
  have h0 : (0:ℝ) ≤ 108+B := by positivity
  have h2 : y ≤ (108+B)*p := hbad.trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  by_cases h : n=m
  · rw [localCell,ite_eq_left h]
    exact h2.trans (le_mul_of_one_le_right (by positivity) hD)
  rw [localCell,ite_eq_right h]
  have h3 : Real.sqrt p ≤ Real.sqrt p * Real.sqrt (localD p z.natAbs) *
      Real.sqrt (localD p ((m:ℤ)-n).natAbs) :=
    (le_mul_of_one_le_right (by positivity) hz).trans
      (le_mul_of_one_le_right (by positivity) hd)
  by_cases hF : p ∣ D
  · rw [show localD p D = p by rw [localD,ite_eq_left hF]]
    exact h2.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right h0 (hu.trans h3)) (by positivity))
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hD)
  by_cases ha : p ∣ z.natAbs
  · rw [show localD p z.natAbs = p by rw [localD,ite_eq_left ha],
      Real.mul_self_sqrt (by positivity)]
    exact h2.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (by positivity) hd) h0)
  by_cases hc : p ∣ ((m:ℤ)-n).natAbs
  · rw [show localD p ((m:ℤ)-n).natAbs = p by rw [localD,ite_eq_left hc],
      mul_right_comm (Real.sqrt p),Real.mul_self_sqrt (by positivity)]
    exact h2.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (by positivity) hz) h0)
  exact (hgood ha hc hF).trans (mul_le_mul_of_nonneg_left h3 h0)
#print axioms local_price

end PrimeGap37.PreFlat
end


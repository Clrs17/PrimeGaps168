import Target168PreRowsWMask
/-! 80:1668. Split the two physical unit variables by CRT, preserving both
totient squares. The primitive matrix is fixed before averaging at e. -/
noncomputable section
open Finset
namespace PrimeGap37.PreShared
open PreW ExtSixthMean
variable {w r e N : ℕ}
set_option maxHeartbeats 2000000

theorem split_two [NeZero r] [NeZero e] (hc : Nat.Coprime r e)
    (F : Unit r → Unit r → Unit e → ℝ) :
    (∑ i : Unit (r*e), ∑ j : Unit (r*e), F (down (dvd_mul_right r e) i)
      (down (dvd_mul_right r e) j)
      (down (dvd_mul_left e r) i / down (dvd_mul_left e r) j)) =
      ∑ a, ∑ b, (e.totient:ℝ) * ∑ t, F a b t := by
  let G := fun a u => ∑ j : Unit (r*e),
    F a (down (dvd_mul_right r e) j) (u / down (dvd_mul_left e r) j)
  rw [split_sum hc G]
  apply sum_congr rfl
  intro a _
  have h (u : Unit e) : G a u = ∑ b, ∑ v, F a b (u/v) :=
    split_sum hc (fun b v => F a b (u/v))
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl (fun b _ => quotient_sum (F a b))

def physicalMean (r : ℕ) [NeZero r] (B : Unit r → Unit r → Mat N) :=
  (∑ i, ∑ k, sixthTrace (B i k)) / (r.totient:ℝ)^2

theorem mean_split [NeZero r] [NeZero e] [NeZero w]
    (hwe : r*e = w) (hc : Nat.Coprime r e) (hs : Squarefree e)
    (B : Unit r → Unit r → Mat N) (ρ σ : Fin N → Unit e)
    (L : Unit w → Unit w → Mat N)
    (hL : ∀ i k, L i k =
      mask (B (down (hwe ▸ dvd_mul_right r e) i) (down (hwe ▸ dvd_mul_right r e) k)) ρ σ
        (down (hwe ▸ dvd_mul_left e r) i / down (hwe ▸ dvd_mul_left e r) k)) :
    physicalMean w L ≤ maskPrice e * physicalMean r B := by
  subst w
  have hφ := Nat.totient_pos.mpr (NeZero.pos e)
  have hφ' := Nat.totient_pos.mpr (NeZero.pos r)
  let F := fun i k t => sixthTrace (mask (B i k) ρ σ t)
  unfold physicalMean
  simp_rw [hL]
  rw [split_two hc F,Nat.totient_mul hc,Nat.cast_mul]
  calc
    _ ≤ (∑ i, ∑ k, (e.totient:ℝ) *
      (e.totient * maskPrice e * sixthTrace (B i k))) /
         ((r.totient:ℝ)*e.totient)^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply sum_le_sum
      intro i _
      exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
        (mask_sum (B i k) e hs ρ σ) (Nat.cast_nonneg _)
    _ = _ := by
      simp only [← mul_sum]
      field_simp

theorem mean_cost (G s : ℕ+) [NeZero r] [NeZero e]
    (hwe : r*e = s.val*G.val) (hc : Nat.Coprime r e) (hs : Squarefree e)
    (B : Unit r → Unit r → Mat N) (ρ σ : Fin N → Unit e)
    (L : PreRows.Key → Mat N)
    (hL : ∀ i k, L (code G s (i,k)) =
      mask (B (down (hwe ▸ dvd_mul_right r e) i) (down (hwe ▸ dvd_mul_right r e) k)) ρ σ
        (down (hwe ▸ dvd_mul_left e r) i / down (hwe ▸ dvd_mul_left e r) k)) :
    meanCost G L s ≤ maskPrice e * physicalMean r B := by
  rw [meanCost,mass,Fintype.sum_prod_type]
  exact mean_split hwe hc hs B ρ σ (fun i k => L (code G s (i,k))) hL

end PrimeGap37.PreShared
end


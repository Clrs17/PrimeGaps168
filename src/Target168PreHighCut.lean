import Target168PreHighEll
import Target168PreHighSquare
/-! H_b at an actual q. The only length slack is the comparison factor
between the product of the original long scales and x/M. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT PreCenter
variable {X : ℕ} {H u s l m : ℝ} {t : Triple} {S : Finset ℕ} {R : ℕ → Finset ℕ}

open ExtV ExtVRows PreMoving PrePoisson
theorem common_length (Z : Physical) (m : ℝ) (t : Triple) :
    commonHb Z m t =
      (trunc Z.x * Z.Q)^3 * (Z.x:ℝ)^m / ((Z.x:ℝ)*P t) := by
  have hx := base_pos Z
  have he : (Z.x:ℝ)^Z.q = Z.Q := index_rpow Z (Nat.pos_of_ne_zero Z.squarefree.ne_zero)
  rw [commonHb,Hb,H0,index_rpow Z (P_pos t),
    show 3*Z.q+m-1 = Z.q*(3:ℕ)+m-1 by push_cast;ring,Real.rpow_sub hx,
    Real.rpow_add hx,Real.rpow_mul_natCast hx.le,Real.rpow_one,he,mul_pow]
  have h : trunc Z.x ^ 3 = (Z.x:ℝ)^(3*truncEps/2) := by
    rw [trunc,← Real.rpow_mul_natCast hx.le]
    norm_num [truncEps]
  rw [h]
  ring

theorem ell_length (Z : Physical) {q : ℕ+} (hq : q.val = Z.Q)
    {x y z : FreeAxis} {h : Fourier} {C : ℝ} (hc : 0 < C)
    (hn : (Z.x:ℝ) ≤ C*(Z.x:ℝ)^m*(x.N*y.N*z.N))
    (hh : h ∈ Family.window Z.x q x y z t) :
    ell t h ∈ ExtH.freqBox (C*commonHb Z m t) := by
  have hx := base_pos Z
  have hp := P_pos t
  have h1 := x.hn
  have h2 := y.hn
  have h3 := z.hn
  obtain ⟨he,hb⟩ := ell_box hh
  have hu := hb.trans (pow_le_pow_left₀
    (by unfold trunc scale; positivity) (mul_le_mul_of_nonneg_left
      ((in_band q).1.trans_eq (congrArg Nat.cast hq)) (by unfold trunc; positivity)) 3)
  refine ExtH.mem_freqBox.mpr ⟨he,?_⟩
  rw [Int.cast_abs,common_length,← mul_div_assoc,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn
    (show 0 ≤ (P t:ℝ) by positivity)) (abs_nonneg (ell t h:ℝ))).trans ?_
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left hu
    (show 0 ≤ C*(Z.x:ℝ)^m by positivity)).trans_eq (by ring))

#print axioms common_length
#print axioms ell_length

end PrimeGap37.PreDiv
end


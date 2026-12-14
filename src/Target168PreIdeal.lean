import Target168PreInterp
/-! rows §2. Remove the common diagonal coefficient only on the positive
Hilbert--Schmidt square of a whole group. The f and u/f masks stay in X. -/
open Finset Matrix
open scoped Classical ComplexOrder
noncomputable section
namespace PrimeGap37.PreHit
open PreRows ExtVRows
variable {N e g : ℕ} {ι : Type*}
set_option maxHeartbeats 1400000

def scaleX (d : Fin N → ℂ) (X : ι → Fin N → ℂ) (i : ι) (m : Fin N) := d m * X i m

theorem gram_entry (S : Finset ι) (d : Fin N → ℂ) (X : ι → Fin N → ℂ) (m n : Fin N) :
    ExtVRows.gram S (scaleX d X) m n =
      d m * star (d n) * ExtVRows.gram S X m n := by
  simp only [ExtVRows.gram,Matrix.sum_apply,Matrix.vecMulVec,Matrix.of_apply,
    Pi.star_apply,scaleX,star_mul,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem gram_sq (S : Finset ι) (X : ι → Fin N → ℂ) :
    ((ExtVRows.gram S X)^2).trace.re = ∑ m, ∑ n, ‖ExtVRows.gram S X m n‖^2 := by
  have hp := PreInterp.density_pos S X (H:=1) (show (0:ℝ)<1 by norm_num)
  simp only [densityMat,one_pow,mul_one,div_one,Complex.ofReal_one,one_smul] at hp
  rw [sq,← show ExtVRows.gram S X * (ExtVRows.gram S X)ᴴ =
      ExtVRows.gram S X * ExtVRows.gram S X from by rw [hp.isHermitian.eq],
    Matrix.trace,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]

theorem ideal {B : ℝ} (d : Fin N → ℂ) (hd : ∀ i, ‖d i‖ ≤ B)
    (S : Finset ι) (X : ι → Fin N → ℂ) :
    (∑ a ∈ S, ∑ b ∈ S, pair (scaleX d X a) (scaleX d X b)) ≤
      B^4 * ∑ a ∈ S, ∑ b ∈ S, pair (X a) (X b) := by
  rw [← pair_sum,← pair_sum,gram_sq,gram_sq,Finset.mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [gram_entry,norm_mul,norm_mul,norm_star]
  have hb := (norm_nonneg _).trans (hd m)
  exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
    (mul_le_mul (hd m) (hd n) (norm_nonneg _) hb)
    (norm_nonneg (ExtVRows.gram S X m n))) 2).trans_eq (by ring)

theorem common_ideal (I : Finset ι) (σ : ι → Sample g e) (X : ι → Fin N → ℂ)
    (d : Key → Fin N → ℂ) {B : ℝ} (hd : ∀ k ∈ keys I σ, ∀ i, ‖d k i‖ ≤ B)
    {C0 H V U : ℝ} (hc : 0 < C0) (hh : 0 < H) (hv : 0 < V) (hu : 0 < U) :
    density I σ (fun i => scaleX (d (group (σ i))) X i) C0 H V U ≤
      B^4 * density I σ X C0 H V U := by
  rw [density,density,Finset.mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [fiber_pairs _ _ hc hh hv hu,fiber_pairs _ _ hc hh hv hu,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine le_trans (le_of_eq ?_) (ideal (d k) (hd k hk) (fiber I σ k) X)
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2]

#print axioms gram_entry
#print axioms gram_sq
#print axioms ideal
#print axioms common_ideal
end PrimeGap37.PreHit
end

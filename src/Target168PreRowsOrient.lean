import Target168PreRowsNormXY
/-! The convention of ExtVRows.rowInner conjugates the first vector.
Conjugate the shared matrix entrywise to recover the absolute value of
the original two-label sum, with identical sixth trace. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreMoving
open PreRows PreRegular PreShared PreHit PreW
variable {N e g : ℕ} {ι : Type*}
set_option maxHeartbeats 2100000

def conjM (B : Mat N) : Mat N := fun i k => star (B i k)
def sharedL (G : ℕ+) (e : ℕ) (j : Coherent) (m : Fin N → ℕ) (k : Key) :=
  conjM (actual G e j m m k)

theorem conj_sixth (B : Mat N) :
    ExtSixthMean.sixthTrace (conjM B) = ExtSixthMean.sixthTrace B := by
  have h (i k : Fin N) : ((conjM B).conjTranspose * conjM B * (conjM B).conjTranspose) i k =
      star ((B.conjTranspose * B * B.conjTranspose) i k) := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,conjM,star_sum,star_mul,star_star]
    apply sum_congr rfl
    intro t _
    rw [mul_comm]
    congr 1
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp only [ExtSixthMean.sixthTrace,h,norm_star]

theorem shared_mean (G s : ℕ+) (j : Coherent) (m : Fin N → ℕ) :
    meanCost G (sharedL G e j m) s = meanCost G (actual G e j m m) s := by
  simp only [meanCost,mass,tr,sharedL,conj_sixth]

theorem row_abs (L : Mat N) (x y : Fin N → ℂ) :
    ‖ExtVRows.rowInner (conjM L) x y‖ =
    ‖∑ i, ∑ k, x i * star (y k) * L i k‖ := by
  rw [← norm_star (∑ i, ∑ k, x i * star (y k) * L i k)]
  congr 1
  simp only [ExtVRows.rowInner,dotProduct,Matrix.mulVec,Pi.star_apply,conjM,
    star_sum,star_mul,star_star,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem raw_abs (G : ℕ+) (a : Sample G.val e) (he : 0 < e) (j : Coherent)
    (m : Fin N → ℕ) (x y : Fin N → ℂ) :
    ‖ExtVRows.rowInner (sharedL G e j m (group a)) x y‖ =
    ‖∑ i, ∑ k, x i * star (y k) *
      (if Nat.Coprime (m i) (a.s.val*G.val) ∧ Nat.Coprime (m k) (a.s.val*G.val) then
        ∏ p ∈ (a.s.val*G.val).primeFactors, original a j (m i) (m k) p
      else 0)‖ := by
  simp only [sharedL,row_abs,actual_eq G a he]

end PrimeGap37.PreMoving
end


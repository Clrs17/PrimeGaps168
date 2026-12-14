import Target168PreHighMin
import Target168PreFull
/-! The use of Cauchy in the original smoothed reduction needs only
the observed half-octave. It is independent of the rule selecting s. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT PreCenter
variable {X : ℕ} {H u s l m : ℝ} {t : Triple} {S : Finset ℕ} {R : ℕ → Finset ℕ}

theorem shared_cauchy (F : Linked X H u s l m t S R) (f : ℕ → ℂ) :
    ‖∑ v ∈ S, f v‖^2 ≤ 2 * ∑ v ∈ S, (v:ℝ)*‖f v‖^2 := by
  obtain ⟨_,_,_,_,w,_,hp,_,hs,_⟩ := F.span
  have hcard : (S.card:ℝ) ≤ 2*w := card_cap S (fun v hv =>
    ⟨hp.trans_le (Nat.cast_le.mp (hs v hv).1),(hs v hv).2⟩) (by positivity)
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun v => ‖f v‖)
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (h.trans ?_)
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun v hv => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hcard.trans
    (mul_le_mul_of_nonneg_left (hs v hv).1 (by norm_num))) (sq_nonneg _)

theorem box_card {L : ℝ} (hl : 0 ≤ L) :
    ((ExtH.freqBox L).card:ℝ) ≤ 2*L := by
  have h := ExtH.card_filter_dvd_freqBox L hl 1 (by decide)
  simp only [Nat.cast_one,one_dvd,filter_true,Nat.div_one] at h
  rw [h,Nat.cast_mul,Nat.cast_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (Int.floor_nonneg.mpr hl)]
  exact Int.floor_le _

theorem box_weight {L U : ℝ} (hl : 0 ≤ L)
    (h : ∀ n ∈ ExtH.freqBox L, tau n.natAbs ≤ U) :
    (∑ n ∈ ExtH.freqBox L, (tau n.natAbs ^ 2)^2) ≤ 2*L*U^4 := by
  refine le_trans (b:=∑ _n ∈ ExtH.freqBox L, U^4) ?_ ?_
  · refine sum_le_sum fun n hn => ?_
    rw [← pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (h n hn) _
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (box_card hl) (by positivity)

#print axioms shared_cauchy
#print axioms box_card
#print axioms box_weight

end PrimeGap37.PreDiv
end


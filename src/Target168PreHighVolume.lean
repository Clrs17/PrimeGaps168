import Target168PreHighAnchor
import Target168PreHighSecond
import Target168PreTauCap
/-! 182 §Fourier divisors, L775–800. Keep the original short length,
use the lower observed modulus and an explicit constant for the
comparability of the three long lengths. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT PreCenter
variable {X : ℕ} {H u s l m : ℝ} {t : Triple} {S : Finset ℕ} {R : ℕ → Finset ℕ}

open ExtV ExtVRows PreMoving PreSecond PrePoisson

theorem volume_cap (Z : Physical) (t : Triple) {C : ℝ}
    (hc : C ≤ Z.x) (hq : Z.Q ≤ Z.x^2) (hm : m ≤ 1) :
    C*commonHb Z m t ≤ (Z.x:ℝ)^11 := by
  have hx := base_pos Z
  have hx1 : 1 ≤ (Z.x:ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr (Nat.cast_pos.mp hx)
  have hm1 : (Z.x:ℝ)^m ≤ (Z.x:ℝ) := (Real.rpow_le_rpow_of_exponent_le hx1 hm).trans_eq (Real.rpow_one _)
  have ht : trunc Z.x ≤ (Z.x:ℝ) := (Real.rpow_le_rpow_of_exponent_le hx1 (show ((1/100000000:ℝ)/2) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  have hp1 : (1:ℝ) ≤ P t := by exact_mod_cast P_pos t
  have hq1 : (Z.Q:ℝ) ≤ (Z.x:ℝ)^2 := by exact_mod_cast hq
  rw [common_length]
  have hbase : 0 ≤ trunc Z.x := by unfold trunc; positivity
  apply le_trans (mul_le_mul_of_nonneg_right hc (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hx1 hp1)) hx.le)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_left₀ (by positivity) (mul_le_mul ht hq1 (Nat.cast_nonneg _) hx.le) 3)
    hm1 (by positivity) (by positivity)) hx.le).trans_eq (by ring)

theorem length_bound (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ {H u s l m : ℝ} {S : Finset ℕ} {R : ℕ → Finset ℕ}
      {t : Triple} {Z : Physical}, Z.x = X → Linked X H u s l m t S R →
      Minimum Z t S R → m ≤ 1 →
      ∀ n ∈ ExtH.freqBox (C*commonHb Z m t), tau n.natAbs ≤ (X:ℝ)^(eps/16) := by
  filter_upwards [tau_cap 11 (eps/16) (div_pos eps_pos (by norm_num)),
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C))] with X ht hc
  intro H u s l m S R t Z hx F hZ hm n hn
  obtain ⟨v,hv,r,hr,hq⟩ := hZ.occurs
  subst X
  have hb := volume_cap Z t hc (hq.le.trans (F.home _ hv _ hr)) hm
  apply ht
  have h := (ExtH.mem_freqBox.mp hn).2.trans hb
  rw [← Int.natCast_natAbs,Int.cast_natCast] at h
  exact_mod_cast h

#print axioms volume_cap
#print axioms length_bound

end PrimeGap37.PreDiv
end

import Target168PreHighCauchy
import Target168PreRowsSquare
/-! 182 §Fourier divisors (reduction) and (square). The modulus
coefficient stays inside the absolute value. Cauchy is over s and ℓ,
never over the short labels. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT PreCenter
variable {X : ℕ} {H u s l m : ℝ} {t : Triple} {S : Finset ℕ} {R : ℕ → Finset ℕ}

open PreSecond
def tauThree (n : ℕ) := ∑ d ∈ n.divisors, tau d

theorem tauThree_le (n : ℕ) : tauThree n ≤ tau n ^ 2 := by
  refine le_trans (b:=∑ _d ∈ n.divisors, tau n) ?_ ?_
  · refine sum_le_sum fun d hd => Nat.cast_le.mpr (card_le_card ?_)
    intro p hp
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hp).1.trans (Nat.mem_divisors.mp hd).1,
      (Nat.mem_divisors.mp hd).2⟩
  rw [sum_const,nsmul_eq_mul,sq]
  exact le_rfl

def Tsum (t : Triple) (a : ℕ) (S : Finset ℕ) (R : ℕ → Finset ℕ)
    (I : Finset ℕ) (α : ℕ → ℂ) (β : ℕ → ℕ → ℂ) (L : ℝ) : ℝ :=
  ∑ k ∈ ExtH.freqBox L, tauThree k.natAbs *
    ‖∑ v ∈ S, ∑ r ∈ R v, β r v * line t a I α r v k‖

theorem Tsum_sq (F : Linked X H u s l m t S R) (a : ℕ)
    (I : Finset ℕ) (α : ℕ → ℂ) (β : ℕ → ℕ → ℂ) (ψ : ℤ → ℝ)
    {L U : ℝ} (hL : 0 ≤ L) (hU : ∀ n ∈ ExtH.freqBox L, tau n.natAbs ≤ U)
    (hc : (Function.support ψ).Finite) (hp : ∀ n, 0 ≤ ψ n)
    (hψ : ∀ n ∈ ExtH.freqBox L, 1 ≤ ψ n) :
    Tsum t a S R I α β L ^ 2 ≤ 4*L*U^4*T2 t a S R I α β ψ := by
  let A := fun k v => ∑ r ∈ R v, β r v * line t a I α r v k
  let W := ExtH.freqBox L
  have hu : 0 ≤ Tsum t a S R I α β L :=
    sum_nonneg fun _ _ => mul_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (norm_nonneg _)
  have hτ : Tsum t a S R I α β L ≤ ∑ k ∈ W, tau k.natAbs ^ 2 * ‖∑ v ∈ S, A k v‖ :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (tauThree_le _) (norm_nonneg _)
  have hs : (∑ k ∈ W, ‖∑ v ∈ S, A k v‖^2) ≤ 2*T2 t a S R I α β ψ := by
    refine (sum_le_sum fun k _ => shared_cauchy F (A k)).trans ?_
    rw [← mul_sum,sum_comm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine sum_le_sum fun v _ => ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hsub : W ⊆ hc.toFinset := by
      intro k hk
      exact hc.mem_toFinset.mpr (show ψ k ≠ 0 from (zero_lt_one.trans_le (hψ k hk)).ne')
    have hc' : (∑' k : ℤ, ψ k * ‖A k v‖^2) =
        ∑ k ∈ hc.toFinset, ψ k * ‖A k v‖^2 := by
      refine tsum_eq_sum fun k hk => ?_
      have h0 : ψ k = 0 := by simpa [Function.mem_support] using hk
      simp [h0]
    change (∑ k ∈ W, ‖A k v‖^2) ≤ ∑' k : ℤ, ψ k * ‖A k v‖^2
    rw [hc']
    exact (sum_le_sum (fun k hk => le_mul_of_one_le_left (sq_nonneg _) (hψ k hk))).trans
      (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => mul_nonneg (hp k) (sq_nonneg _))
  refine (pow_le_pow_left₀ hu hτ 2).trans ((sum_mul_sq_le_sq_mul_sq W
    (fun k => tau k.natAbs ^ 2) (fun k => ‖∑ v ∈ S, A k v‖)).trans ?_)
  exact (mul_le_mul (box_weight hL hU) hs
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by ring)

#print axioms tauThree_le
#print axioms Tsum_sq

end PrimeGap37.PreDiv
end


import Target168PreZeroPaid
import Target168PreHighLoss
/-! Central payment on PreTV's actual selection and actual full
prime-power triple. The result is dominated by the common retained fee. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreCenter
open RoughInitial ExtW6 PreW
set_option maxHeartbeats 1800000

open ExtV ExtVRows RoughContinuous SixthRows SwitchSixthAudit PreTV ExtT MissingMacro
variable {X : Physical} {H u s l m V K L : ℝ}
theorem zero_physical
    (S : SixthSelection X H u s l m (lossD H l)) (h : Fourier) (r₂ : ℕ+)
    (hg : MicroGap H l) (hq : X.q ≤ l+0.000004) (hm : m ≤ u+micro)
    (hw : Shape H u s) (hS : V ≤ (X.x:ℝ)^s) (hk : 1 ≤ K)
    (A : Band ((X.x:ℝ)^X.q/(X.x:ℝ)^X.index (h.b X)) V ((X.x:ℝ)^m) K)
    (a : ℕ) (η : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (ψ0 : ℂ) (hl : 0 ≤ L)
    (hψ : ‖ψ0‖ ≤ L*Hb X.x X.q m (X.index (h.P X)) truncEps)
    (he : ∀ v ∈ A.S, ∀ r ∈ A.R v, ‖η r v‖ ≤ L)
    (ha : ∀ n ∈ A.I, ‖α n‖ ≤ L)
    (hω : ∀ v ∈ A.S, ∀ r ∈ A.R v, ∀ g : ℕ, g ∣ r → (4:ℝ)^(v*g).primeFactors.card ≤ L) :
    rowContribution X.x X.q m (X.index (h.A X)) (X.index (h.b X)) (X.index (h.P X))
      truncEps ‖A.raw a (h.P X) (h.b X) η α ψ0‖ ≤
      L^3 * (2 * Real.sqrt (262144*K) *
        ((X.x:ℝ)^(-saving) * PreDiv.fee (PreDiv.triple X h))) := by
  have hx := (base_gt_one X).le
  have hs := zero_paid hx hw (Leg.actual_box h S hg hq hm)
    (Leg.peeled S h r₂ 0 1) (Leg.peeled_ok S h r₂ 0 1 (lossD_nonneg _ _ hg)) hS hk A
    a (h.P X) (h.b X) η α ψ0 hl hψ he ha hω
  rw [← PreDiv.fee_eq]
  refine hs.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx ?_) (by positivity))
    (by positivity))
  simp only [Leg.peeled,retained]
  linarith only [(h.A_index X).2,index_nonneg X (h.b_pos X)]
#print axioms zero_physical

end PrimeGap37.PreCenter
end


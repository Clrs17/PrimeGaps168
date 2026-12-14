import Target168PreZeroBand
import Target168PreZeroWeighted
/-! The whole c=0 contribution, before opening g. The same s-index
and the same ordered labels are retained, including the diagonal. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreCenter
open RoughInitial ExtW6 PreW
set_option maxHeartbeats 1800000

namespace Band
variable {Q V M K : ℝ} (A : Band Q V M K)
def raw (a P b : ℕ) (η : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (ψ0 : ℂ) :=
  ∑ s ∈ A.S, ∑ r ∈ A.R s ×ˢ A.R s, ∑ p ∈ A.I ×ˢ A.I,
    origin a P b (common r) (reduce r).1 (reduce r).2 s p.1 p.2 η α ψ0

theorem raw_eq (a P b : ℕ) (η : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (ψ0 : ℂ) :
    A.raw a P b η α ψ0 = ∑ g : commonSet A.S A.R,
      originSum (A.physical g.property) a P b η α ψ0 := by
  unfold raw
  rw [partition_g A.S A.R (fun r s => ∑ p ∈ A.I ×ˢ A.I,
    origin a P b (common r) (reduce r).1 (reduce r).2 s p.1 p.2 η α ψ0)]
  refine sum_congr rfl fun g _ => ?_
  rw [originSum]
  refine sum_congr rfl fun l hl => ?_
  change l ∈ legSet A.S A.R g.val at hl
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hl
  have hh : expand g.val (reduce r) = r := by rw [← (mem_filter.mp hr).2,recover]
  rw [sum_comm]
  simp only [hh,(mem_filter.mp hr).2]
  rfl

theorem raw_bound (a P b : ℕ) (η : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (ψ0 : ℂ)
    {L Hb : ℝ} (hl : 0 ≤ L) (hh : 0 ≤ Hb) (hψ : ‖ψ0‖ ≤ L*Hb)
    (he : ∀ s ∈ A.S, ∀ r ∈ A.R s, ‖η r s‖ ≤ L)
    (ha : ∀ m ∈ A.I, ‖α m‖ ≤ L)
    (hω : ∀ s ∈ A.S, ∀ r ∈ A.R s, ∀ g : ℕ, g ∣ r → (4:ℝ)^(s*g).primeFactors.card ≤ L) :
    ‖A.raw a P b η α ψ0‖ ≤
      L^6 * ∑ g : commonSet A.S A.R, sliceCost (A.physical g.property) Hb := by
  rw [raw_eq,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun g _ =>
    zero_weight _ _ _ _ _ _ _ hl hh hψ ?_)
  constructor
  · intro l _ p hp
    change p ∈ A.I ×ˢ A.I at hp
    exact ⟨ha _ (mem_product.mp hp).1,ha _ (mem_product.mp hp).2⟩
  · intro l _ p _ s hs
    change s ∈ sSet A.S A.R g.val l at hs
    obtain ⟨hs,hr⟩ := mem_filter.mp hs
    obtain ⟨hu,hv⟩ := mem_product.mp hr
    exact ⟨he _ hs _ hu,he _ hs _ hv,hω _ hs _ hu _ (dvd_mul_right _ _)⟩
#print axioms raw_eq
#print axioms raw_bound
end Band

end PrimeGap37.PreCenter
end

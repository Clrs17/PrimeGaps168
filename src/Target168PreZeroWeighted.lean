import Target168PreZeroEntry
/-! c=0 over all actual s and labels at fixed g. Holds also for
arbitrary restrictions from the original factorization. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreCenter
open RoughInitial ExtW6 PreW
set_option maxHeartbeats 1800000

variable {g : ℕ} {M V K : ℝ}
def originSum (A : Slice g M V K) (a P b : ℕ) (η : ℕ → ℕ → ℂ)
    (α : ℕ → ℂ) (ψ0 : ℂ) :=
  ∑ l ∈ A.legs, ∑ p ∈ A.short l, ∑ s ∈ A.shared l p,
    origin a P b g l.1 l.2 s p.1 p.2 η α ψ0

structure Caps (A : Slice g M V K) (η : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (L : ℝ) : Prop where
  label : ∀ l ∈ A.legs, ∀ p ∈ A.short l, ‖α p.1‖ ≤ L ∧ ‖α p.2‖ ≤ L
  row : ∀ l ∈ A.legs, ∀ p ∈ A.short l, ∀ s ∈ A.shared l p,
    ‖η (g*l.1) s‖ ≤ L ∧ ‖η (g*l.2) s‖ ≤ L ∧ (4:ℝ)^(s*g).primeFactors.card ≤ L

theorem zero_weight (A : Slice g M V K) (a P b : ℕ) (η : ℕ → ℕ → ℂ) (α : ℕ → ℂ)
    (ψ0 : ℂ) {L Hb : ℝ} (hl : 0 ≤ L) (hh : 0 ≤ Hb)
    (hψ : ‖ψ0‖ ≤ L*Hb) (h : Caps A η α L) :
    ‖originSum A a P b η α ψ0‖ ≤ L^6*sliceCost A Hb := by
  rw [originSum,sliceCost,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l h' => ?_)
  have hU : 0 < A.U := lt_of_lt_of_le (by norm_num) A.lower
  obtain ⟨hu,_,hv,_,_⟩ := A.range l h'
  rw [← mul_assoc,mass,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
  obtain ⟨hm,hn⟩ := h.label _ h' _ hp
  obtain ⟨he,hf,hω⟩ := h.row _ h' _ hp _ hs
  exact origin_bound a P b g l.1 l.2 s p.1 p.2 η α ψ0 hl hh A.pos
    (Nat.cast_pos.mp (hU.trans_le hu)) (Nat.cast_pos.mp (hU.trans_le hv))
    (A.samples _ h' _ hp _ hs).1 he hf hm hn hψ hω
#print axioms zero_weight

end PrimeGap37.PreCenter
end


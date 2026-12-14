import Target168ExtNTable

/-! Package Z4.  Frozen high_6 single-sided integral receipts, for the actual
inner diagonal only.  See target168_gateaudit_price.md §§5, 11, 13-16, 20.
The pair (k,j) denotes schedule row k and N = j+2 prime factors.
The 60 inequalities below are external numerical input, not axioms.
The remaining 110 comparisons come from the original N and spectrum proofs. -/
open Finset
namespace PrimeGap37.PreKN
open GateAuditSpectrum

def highCells : Finset (ℕ × ℕ) :=
  ((Icc 6 17) ×ˢ (Icc 1 7)).filter fun p =>
    ¬ ((p.2 = 5 ∧ p.1 < 11) ∨ (p.2 = 6 ∧ p.1 < 15) ∨ (p.2 = 7 ∧ p.1 < 16))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem highCells_card : highCells.card = 60 := by decide +kernel

/-- Exact external input.  In particular the six zero prices require the
same original integral inequality as any other entry. -/
def HighIntegrals : Prop :=
  ∀ p ∈ highCells,
    value (p.2+1) (.inner p.1 p.1) ≤ (rate p.1 p.2 : ℝ) / 10^14

/-- The unchanged 17-row, 170-cell statement of the spectrum module. -/
theorem itemPrice (h : HighIntegrals) : ItemPrice := by
  intro k hk hk18 j hj
  rw [mem_range] at hj
  by_cases hlow : k ≤ 5
  · exact ExtN.price_low k j hk hlow
  have hk6 : 6 ≤ k := by omega
  by_cases hpair : j = 0
  · subst j
    exact ExtN.price_pair k hk6 hk18
  by_cases hten : 8 ≤ j
  · exact ExtN.price_ten k j hk18 hten
  by_cases hmiss : (j = 5 ∧ k < 11) ∨ (j = 6 ∧ k < 15) ∨ (j = 7 ∧ k < 16)
  · rcases hmiss with ⟨rfl, hu⟩ | ⟨rfl, hu⟩ | ⟨rfl, hu⟩
    · exact ExtN.price_j5 k hk6 hu
    · exact ExtN.price_j6 k hk6 hu
    · exact ExtN.price_j7 k hk6 hu
  exact h (k,j) (mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨hk6,by omega⟩, mem_Icc.mpr ⟨by omega,by omega⟩⟩, hmiss⟩)

theorem scalarBounds (h : HighIntegrals) : RoughChoice.ScalarBounds :=
  scalar_from_items (itemPrice h)

#print axioms highCells_card
#print axioms itemPrice
#print axioms scalarBounds
end PrimeGap37.PreKN

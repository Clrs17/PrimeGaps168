import Target168ExtQWindow

open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtQ

open RoughLabel (A full)

/-- One-row export for hr: exact full expansion and middle deduction on every
integer of a fixed residue class, followed by the same finite class sum and
unit average. -/
theorem single_row {k x h q : ℕ} (r : ZMod q) (c₀ : ℕ → ℝ)
    (c : (ZMod q)ˣ → ℕ → ℝ) [NeZero q]
    (hk₁ : 1 ≤ k) (hk : k < 18) (hx : 32768 ≤ x) (hh : h ≤ 168) :
    (∀ m ∈ classWindow x h q r, A k x m = expanded k x m) ∧
    weighted (classWindow x h q r) c₀ (A k x) =
      weighted (classWindow x h q r) c₀ (inversionNet k x) +
      weighted (classWindow x h q r) c₀ (markNet k x) +
      weighted (classWindow x h q r) c₀ (threeNet k x) ∧
    unitAverage x h q c (A k x) = unitAverage x h q c (inversionNet k x) +
      unitAverage x h q c (markNet k x) + unitAverage x h q c (threeNet k x) := by
  refine ⟨?_, class_net c₀ r hk₁ hk hx hh, unitAverage_net c hk₁ hk hx hh⟩
  intro m hm
  obtain ⟨h₁, h₂⟩ := originalWindow_bounds hx hh (classWindow_subset r hm)
  exact label_expansion hk₁ hk hx h₁ h₂

theorem single_row_factor_columns {k x m : ℕ} (hs : Squarefree m) (hr : rough k x m) :
    full k x m.primeFactors =
      (∑ D ∈ m.primeFactors.powerset, inversionFactorTerm k x m D) +
      (∑ D ∈ m.primeFactors.powerset, markFactorTerm k x m D) +
      ∑ U ∈ m.primeFactors.powerset, ∑ V ∈ (m.primeFactors \ U).powerset,
        colourFactorTerm k x m.primeFactors U V := by
  exact full_factor_columns hs hr

#print axioms single_row
#print axioms single_row_factor_columns

end PrimeGap37.ExtQ
end

import Target168GateAuditFacet
import Target168GateAuditPairRows
import Target168GateAuditFiveRows

/-! Package N, part 1: the price table and the cells that need no cross-package input.

Natural-language source: `research/dhl37/target168_gateaudit_price.md` §§2, 10, 20 and
`research/dhl37/target168_rough_physical.md` §7; the pause record
`research/dhl37/target168_gateaudit_pause.md`.

`ItemPrice` (formal/Target168GateAuditSpectrumReceipt.lean:50) asks, for every row
`k = 1,…,17` and every column `j = 0,…,9`,
`value (j+1) (.inner k k) ≤ rate k j / 10^14`.  Here `n = j+1` and the number of
primes is `N = n+1 = j+2`, so column `j` is `N-2`, exactly as in the task book.

This module closes the cells that need no D/E/M input:

* rows `k = 1,…,5`, all ten columns        (50 cells) via `certified_low`;
* rows `k = 6,…,17`, column `j = 0` (N=2)  (12 cells) via `certified_high_pairs`;
* rows `k = 6,…,17`, columns `j = 8, 9`    (24 cells) via `no_ten`;
* rows `k = 6,…,17`, the 24 cells with `N·lam k > 1` via `too_many`.

and it classifies the remaining 84 high cells of `N = 3,…,9`.

All numeric facts are re-derived inside the kernel from the real table
(`RoughSchedule.grid`, `RoughLabel.a`, `RoughLabel.lam`) and the real price table
(`GateAuditSpectrum.rates`); no external script or receipt is trusted. -/

open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtN
open PrimeGap37
open Finset
open GateAuditSpectrum

noncomputable section

/-! ### The 110 cells that carry no premise -/

/-- Rows `k = 1,…,5`, every column.  `certified_low` is `GateAuditSpectrum`'s own
theorem for the low five rows (target168_gateaudit_price.md §10). -/
theorem price_low (k j : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 5) :
    value (j+1) (GateAuditCenter.Test.inner k k) ≤ (rate k j : ℝ) / 10^14 :=
  certified_low hk hk' j

/-- Rows `k = 6,…,17`, column `j = 0` (two primes).  `certified_high_pairs` is
`GateAuditSpectrum`'s own theorem (target168_gateaudit_price.md §20). -/
theorem price_pair (k : ℕ) (hk : 6 ≤ k) (hk' : k < 18) :
    value 1 (GateAuditCenter.Test.inner k k) ≤ (rate k 0 : ℝ) / 10^14 :=
  certified_high_pairs hk hk'

/-- Rows `k = 6,…,17`, columns `j = 8, 9` (ten and eleven primes).  `no_ten` is
`GateAuditSpectrum`'s own elimination (target168_gateaudit_price.md §2). -/
theorem price_ten (k j : ℕ) (hk' : k < 18) (hj : 8 ≤ j) :
    value (j+1) (GateAuditCenter.Test.inner k k) ≤ (rate k j : ℝ) / 10^14 := by
  have h : value (j+1) (GateAuditCenter.Test.inner k k) = 0 := no_ten hk' (by omega)
  rw [h]
  positivity

/-! ### The 24 missing rows: `N·lam k > 1` -/

/-- Column `j = 5` (seven primes), rows `k = 6,…,10`. -/
theorem lam7 (k : ℕ) (hk : 6 ≤ k) (hk' : k < 11) :
    1 < ((7:ℕ):ℝ) * RoughLabel.lam k := by
  interval_cases k <;>
    norm_num [RoughLabel.lam, RoughLabel.a, RoughSchedule.read, RoughSchedule.grid]

/-- Column `j = 6` (eight primes), rows `k = 6,…,14`. -/
theorem lam8 (k : ℕ) (hk : 6 ≤ k) (hk' : k < 15) :
    1 < ((8:ℕ):ℝ) * RoughLabel.lam k := by
  interval_cases k <;>
    norm_num [RoughLabel.lam, RoughLabel.a, RoughSchedule.read, RoughSchedule.grid]

/-- Column `j = 7` (nine primes), rows `k = 6,…,15`. -/
theorem lam9 (k : ℕ) (hk : 6 ≤ k) (hk' : k < 16) :
    1 < ((9:ℕ):ℝ) * RoughLabel.lam k := by
  interval_cases k <;>
    norm_num [RoughLabel.lam, RoughLabel.a, RoughSchedule.read, RoughSchedule.grid]

/-- The smallest strict margin of the 24 cells is `.014080`, attained at `(k,N) = (14,8)`. -/
theorem lam8_margin (k : ℕ) (hk : 6 ≤ k) (hk' : k < 15) :
    0.014080 ≤ ((8:ℕ):ℝ) * RoughLabel.lam k - 1 := by
  interval_cases k <;>
    norm_num [RoughLabel.lam, RoughLabel.a, RoughSchedule.read, RoughSchedule.grid]

theorem lam7_margin (k : ℕ) (hk : 6 ≤ k) (hk' : k < 11) :
    0.026900 ≤ ((7:ℕ):ℝ) * RoughLabel.lam k - 1 := by
  interval_cases k <;>
    norm_num [RoughLabel.lam, RoughLabel.a, RoughSchedule.read, RoughSchedule.grid]

theorem lam9_margin (k : ℕ) (hk : 6 ≤ k) (hk' : k < 16) :
    0.068840 ≤ ((9:ℕ):ℝ) * RoughLabel.lam k - 1 := by
  interval_cases k <;>
    norm_num [RoughLabel.lam, RoughLabel.a, RoughSchedule.read, RoughSchedule.grid]

/-- Column `j = 5`, rows `k = 6,…,10`: `too_many` gives `value = 0`. -/
theorem price_j5 (k : ℕ) (hk : 6 ≤ k) (hk' : k < 11) :
    value 6 (GateAuditCenter.Test.inner k k) ≤ (rate k 5 : ℝ) / 10^14 := by
  have h : value 6 (GateAuditCenter.Test.inner k k) = 0 := too_many k 6 (lam7 k hk hk')
  rw [h]
  positivity

/-- Column `j = 6`, rows `k = 6,…,14`: `too_many` gives `value = 0`. -/
theorem price_j6 (k : ℕ) (hk : 6 ≤ k) (hk' : k < 15) :
    value 7 (GateAuditCenter.Test.inner k k) ≤ (rate k 6 : ℝ) / 10^14 := by
  have h : value 7 (GateAuditCenter.Test.inner k k) = 0 := too_many k 7 (lam8 k hk hk')
  rw [h]
  positivity

/-- Column `j = 7`, rows `k = 6,…,15`: `too_many` gives `value = 0`. -/
theorem price_j7 (k : ℕ) (hk : 6 ≤ k) (hk' : k < 16) :
    value 8 (GateAuditCenter.Test.inner k k) ≤ (rate k 7 : ℝ) / 10^14 := by
  have h : value 8 (GateAuditCenter.Test.inner k k) = 0 := too_many k 8 (lam9 k hk hk')
  rw [h]
  positivity

/-! ### Classification of the 84 high cells with `N = 3,…,9` -/

/-- Exactly which of the 84 high cells have a zero entry in the price table. -/
theorem rate_zero_iff (k j : ℕ) (hk : 6 ≤ k) (hk' : k < 18) (hj : 1 ≤ j) (hj' : j < 8) :
    rate k j = 0 ↔
      (j = 4 ∧ k < 11) ∨ (j = 5 ∧ k < 11) ∨ (j = 6 ∧ k < 16) ∨ (j = 7 ∧ k < 16) := by
  interval_cases k <;> interval_cases j <;> decide

/-- The 54 non-empty cells: the complement of the zero entries. -/
theorem nonzero_cells (k j : ℕ) (hk : 6 ≤ k) (hk' : k < 18) (hj : 1 ≤ j) (hj' : j < 8)
    (h0 : rate k j ≠ 0) :
    j < 4 ∨ (j = 4 ∧ 11 ≤ k) ∨ (j = 5 ∧ 11 ≤ k) ∨ (j = 6 ∧ 16 ≤ k) ∨ (j = 7 ∧ 16 ≤ k) := by
  have hz : ¬ ((j = 4 ∧ k < 11) ∨ (j = 5 ∧ k < 11) ∨ (j = 6 ∧ k < 16) ∨ (j = 7 ∧ k < 16)) :=
    fun h => h0 ((rate_zero_iff k j hk hk' hj hj').mpr h)
  push Not at hz
  interval_cases j <;> omega

/-- Outside the three `too_many` families, `N·lam k ≤ 1`. -/
theorem not_too_many (k j : ℕ) (hk : 6 ≤ k) (hk' : k < 18) (hj : 1 ≤ j) (hj' : j < 8)
    (h1 : ¬ ((j = 5 ∧ k < 11) ∨ (j = 6 ∧ k < 15) ∨ (j = 7 ∧ k < 16))) :
    ((j+2:ℕ):ℝ) * RoughLabel.lam k ≤ 1 := by
  interval_cases k <;> interval_cases j <;>
    first
    | (exfalso; exact h1 (by omega))
    | norm_num [RoughLabel.lam, RoughLabel.a, RoughSchedule.read, RoughSchedule.grid]

/-- The 24 cells eliminated by `too_many` are exactly the three families above. -/
theorem too_many_cells (k j : ℕ) (hk : 6 ≤ k) (hk' : k < 18) (hj : 1 ≤ j) (hj' : j < 8)
    (h : 1 < ((j+2:ℕ):ℝ) * RoughLabel.lam k) :
    (j = 5 ∧ k < 11) ∨ (j = 6 ∧ k < 15) ∨ (j = 7 ∧ k < 16) := by
  by_contra h1
  exact not_lt_of_ge (not_too_many k j hk hk' hj hj' h1) h

/-- The six cells that are zero in the price table but are not eliminated by
`too_many`: `(6,6),(7,6),(8,6),(9,6),(10,6)` and `(15,8)`.  These are the cells that
need E's strict chamber emptiness. -/
theorem zero_chamber_cells (k j : ℕ) (hk : 6 ≤ k) (hk' : k < 18) (hj : 1 ≤ j) (hj' : j < 8)
    (h0 : rate k j = 0) (h1 : ¬ (1 < ((j+2:ℕ):ℝ) * RoughLabel.lam k)) :
    (j = 4 ∧ k < 11) ∨ (k = 15 ∧ j = 6) := by
  rcases (rate_zero_iff k j hk hk' hj hj').mp h0 with ⟨hj4,hk11⟩ | ⟨hj5,hk11⟩ |
      ⟨hj6,hk16⟩ | ⟨hj7,hk16⟩
  · exact Or.inl ⟨hj4, hk11⟩
  · subst hj5; exact absurd (lam7 k hk hk11) h1
  · subst hj6
    by_cases hk15 : k < 15
    · exact absurd (lam8 k hk hk15) h1
    · exact Or.inr ⟨by omega, rfl⟩
  · subst hj7; exact absurd (lam9 k hk hk16) h1

#print axioms price_low
#print axioms price_pair
#print axioms price_ten
#print axioms lam7
#print axioms lam8
#print axioms lam9
#print axioms lam7_margin
#print axioms lam8_margin
#print axioms lam9_margin
#print axioms price_j5
#print axioms price_j6
#print axioms price_j7
#print axioms rate_zero_iff
#print axioms nonzero_cells
#print axioms not_too_many
#print axioms too_many_cells
#print axioms zero_chamber_cells

end
end PrimeGap37.ExtN

import Target168ExtEBridge

/-! Private certificate of package E for the high row k=10 (T=531500), N=6.
Data generated with the conventions of research/dhl37/target168_gateaudit_high_closed.py;
every statement below is checked by the Lean kernel. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtE
open PrimeGap37.GateAuditSpectrum
noncomputable section
open Finset

set_option maxHeartbeats 16000000

/-- The retained chambers of this (k,N) branch, with their exact integer walls. -/
def K10N6Chambers : List ChamberData := []

theorem K10N6_ok : chambersOK 6 K10N6Chambers = true := by decide

theorem K10N6_cell (c : Fin K10N6Chambers.length) :
    chamberB 6 (K10N6Chambers.getD c.val ⟨[], []⟩) = true :=
  chambersOK_cell K10N6_ok c

/-- Every retained chamber of this (k,N) branch is covered almost everywhere by its
own top simplices, on the actual walls of that chamber. -/
theorem K10N6_cover (c : Fin K10N6Chambers.length)
    (a : Fin (K10N6Chambers.getD c.val ⟨[], []⟩).cells.length) :
    ∀ᵐ z : cube 5, openRoom (wallsOf (rowsOf 6 (K10N6Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K10N6Chambers.getD c.val ⟨[], []⟩) (K10N6_cell c) b).v) :=
  chambers_cover K10N6Chambers K10N6_ok c a

/-- The missing partial-rank branches of this (k,N) branch. -/
def K10N6RejH : List (List (List Int)) := [[[853300, -146700, -146700, -146700, -146700, -146700], [-1, 1, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, 0, -1, 1, 0], [0, 0, 0, 0, -1, 1], [426650, -573350, -573350, -573350, -573350, 426650], [426650, 426650, 426650, 426650, 426650, -573350]], [[853300, -146700, -146700, -146700, -146700, -146700], [-1, 1, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, 0, -1, 1, 0], [0, 0, 0, 0, -1, 1], [-573350, -573350, -573350, -573350, 426650, 426650], [426650, 426650, -573350, -573350, -573350, 426650], [426650, 426650, 426650, -573350, 426650, -573350]], [[853300, -146700, -146700, -146700, -146700, -146700], [-1, 1, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, 0, -1, 1, 0], [0, 0, 0, 0, -1, 1], [426650, 426650, -573350, -573350, -573350, 426650], [426650, 426650, 426650, 426650, -573350, -573350]], [[853300, -146700, -146700, -146700, -146700, -146700], [-1, 1, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, 0, -1, 1, 0], [0, 0, 0, 0, -1, 1], [426650, -573350, -573350, 426650, 426650, -573350], [426650, 426650, 426650, 426650, -573350, -573350]]]
def K10N6RejP : List (List Int) := [[7467, 6826400000, 5119800000, 3413200000, 1706600000, 0, 1066, 0], [25599, 20000000000, 14401000000, 8802000000, 0, 0, 5599, 0, 3203], [8533, 8802000000, 8802000000, 5868000000, 2934000000, 0, 2934, 0], [14401, 17066000000, 8533000000, 0, 2665000000, 5330000000, 11198, 0]]

theorem K10N6_rej_ok : allFin 4 (fun r =>
    dualB 6 (K10N6RejH.getD r.val []) (K10N6RejP.getD r.val [])) = true := by decide

/-- Every missing partial-rank branch of this (k,N) is empty. -/
theorem K10N6_rejected (r : Fin 4) (z : cube 6) (hz : ∀ j, 0 ≤ z j) :
    ¬ openRoom (wallsOf (rowsOf 6 (K10N6RejH.getD r.val []))) z :=
  rejected_empty (allFin_true K10N6_rej_ok r) z hz

#print axioms K10N6_ok
#print axioms K10N6_cover
#print axioms K10N6_rej_ok
#print axioms K10N6_rejected
end
end PrimeGap37.ExtE

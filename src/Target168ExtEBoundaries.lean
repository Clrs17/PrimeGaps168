import Target168ExtESmall
import Target168ExtEK10N6

/-! Package E, downstream interface `ZeroCells`.

target168_gateaudit_price.md §15: a missing partial-rank branch is empty on the
simplex, and the walls that carry the remaining points are null.  The first
statement is `rejected_empty` (Bridge), already instantiated per branch.  This
module adds the boundary half: each wall row cuts `finish` in a null set
(`plane_null` of the drafted geometry), so the weak room of a leaf has no
simplex point left almost everywhere.

The label tree that covers the root room by the leaves is not part of this
package; what is delivered here is the per-leaf statement. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtE
open PrimeGap37.GateAuditSpectrum
noncomputable section
open Finset

/-- A nonzero linear form cuts the `finish` image in a null set. -/
theorem row_null {n : ℕ} (u : cube (n+1)) (hu : ∃ j, u j ≠ 0) :
    ∀ᵐ y : cube n, plane u (finish y) ≠ 0 := by
  obtain ⟨j,hj⟩ := hu
  exact plane_null (v := Pi.single j 1) (by simp [plane, Pi.single_apply, hj])

/-- §15, boundary half: all the walls of one branch are null on `finish`. -/
theorem walls_null {n m : ℕ} (H : Fin m → digs (n+1)) (hnz : ∀ q, ∃ j, H q j ≠ 0) :
    ∀ᵐ y : cube n, ∀ q, plane (fun j => (H q j : ℝ)) (finish y) ≠ 0 := by
  refine eventually_all.mpr fun q => row_null _ ?_
  obtain ⟨j,hj⟩ := hnz q
  exact ⟨j, by exact_mod_cast hj⟩

/-- If the strict room of a branch is empty on the simplex, then every point of
its weak room lies on one of its walls. -/
theorem leaf_on_wall {n m : ℕ} (H : Fin m → digs (n+1))
    (hempty : ∀ z : cube (n+1), (∀ j, 0 ≤ z j) → ¬ openRoom (wallsOf H) z)
    {z : cube (n+1)} (hz : ∀ j, 0 ≤ z j) (hw : weakRoom (wallsOf H) z) :
    ∃ q, plane (fun j => (H q j : ℝ)) z = 0 := by
  by_contra h
  push Not at h
  refine hempty z hz (fun u hu => ?_)
  obtain ⟨q,rfl⟩ := hu
  exact lt_of_le_of_ne (hw _ ⟨q,rfl⟩) (h q).symm

/-- §15, both halves together: for almost every point of the simplex, no point
of the branch is left, not even on the closed side of its walls. -/
theorem leaf_ae_strict {n m : ℕ} (H : Fin m → digs (n+1))
    (hnz : ∀ q, ∃ j, H q j ≠ 0)
    (hempty : ∀ z : cube (n+1), (∀ j, 0 ≤ z j) → ¬ openRoom (wallsOf H) z) :
    ∀ᵐ y : cube n, (∀ j, 0 ≤ finish y j) → ¬ weakRoom (wallsOf H) (finish y) := by
  filter_upwards [walls_null H hnz] with y hy hz hw
  obtain ⟨q,hq⟩ := leaf_on_wall H hempty hz hw
  exact hy q hq

#print axioms row_null
#print axioms walls_null
#print axioms leaf_on_wall
#print axioms leaf_ae_strict

/-! ### (k,N) = (6,6) -/

theorem K6N6_rows_nonzero : allFin 4 (fun r => allFin (K6N6RejH.getD r.val []).length
    (fun q => decide (∃ j : Fin 6, mat (K6N6RejH.getD r.val []) q.val j.val ≠ 0))) = true := by
  decide

theorem K6N6_no_chamber : K6N6Chambers.length = 0 := rfl

theorem K6N6_zerocells (r : Fin 4) :
    ∀ᵐ y : cube 5, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 6 (K6N6RejH.getD r.val []))) (finish y) := by
  refine leaf_ae_strict _ ?_ (fun z hz => K6N6_rejected r z hz)
  intro q
  have hq := allFin_true (allFin_true K6N6_rows_nonzero r) q
  simp only [decide_eq_true_eq] at hq
  exact hq

#print axioms K6N6_rows_nonzero
#print axioms K6N6_no_chamber
#print axioms K6N6_zerocells

/-! ### (k,N) = (7,6) -/

theorem K7N6_rows_nonzero : allFin 4 (fun r => allFin (K7N6RejH.getD r.val []).length
    (fun q => decide (∃ j : Fin 6, mat (K7N6RejH.getD r.val []) q.val j.val ≠ 0))) = true := by
  decide

theorem K7N6_no_chamber : K7N6Chambers.length = 0 := rfl

theorem K7N6_zerocells (r : Fin 4) :
    ∀ᵐ y : cube 5, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 6 (K7N6RejH.getD r.val []))) (finish y) := by
  refine leaf_ae_strict _ ?_ (fun z hz => K7N6_rejected r z hz)
  intro q
  have hq := allFin_true (allFin_true K7N6_rows_nonzero r) q
  simp only [decide_eq_true_eq] at hq
  exact hq

#print axioms K7N6_rows_nonzero
#print axioms K7N6_no_chamber
#print axioms K7N6_zerocells

/-! ### (k,N) = (8,6) -/

theorem K8N6_rows_nonzero : allFin 4 (fun r => allFin (K8N6RejH.getD r.val []).length
    (fun q => decide (∃ j : Fin 6, mat (K8N6RejH.getD r.val []) q.val j.val ≠ 0))) = true := by
  decide

theorem K8N6_no_chamber : K8N6Chambers.length = 0 := rfl

theorem K8N6_zerocells (r : Fin 4) :
    ∀ᵐ y : cube 5, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 6 (K8N6RejH.getD r.val []))) (finish y) := by
  refine leaf_ae_strict _ ?_ (fun z hz => K8N6_rejected r z hz)
  intro q
  have hq := allFin_true (allFin_true K8N6_rows_nonzero r) q
  simp only [decide_eq_true_eq] at hq
  exact hq

#print axioms K8N6_rows_nonzero
#print axioms K8N6_no_chamber
#print axioms K8N6_zerocells

/-! ### (k,N) = (9,6) -/

theorem K9N6_rows_nonzero : allFin 4 (fun r => allFin (K9N6RejH.getD r.val []).length
    (fun q => decide (∃ j : Fin 6, mat (K9N6RejH.getD r.val []) q.val j.val ≠ 0))) = true := by
  decide

theorem K9N6_no_chamber : K9N6Chambers.length = 0 := rfl

theorem K9N6_zerocells (r : Fin 4) :
    ∀ᵐ y : cube 5, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 6 (K9N6RejH.getD r.val []))) (finish y) := by
  refine leaf_ae_strict _ ?_ (fun z hz => K9N6_rejected r z hz)
  intro q
  have hq := allFin_true (allFin_true K9N6_rows_nonzero r) q
  simp only [decide_eq_true_eq] at hq
  exact hq

#print axioms K9N6_rows_nonzero
#print axioms K9N6_no_chamber
#print axioms K9N6_zerocells

/-! ### (k,N) = (10,6) -/

theorem K10N6_rows_nonzero : allFin 4 (fun r => allFin (K10N6RejH.getD r.val []).length
    (fun q => decide (∃ j : Fin 6, mat (K10N6RejH.getD r.val []) q.val j.val ≠ 0))) = true := by
  decide

theorem K10N6_no_chamber : K10N6Chambers.length = 0 := rfl

theorem K10N6_zerocells (r : Fin 4) :
    ∀ᵐ y : cube 5, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 6 (K10N6RejH.getD r.val []))) (finish y) := by
  refine leaf_ae_strict _ ?_ (fun z hz => K10N6_rejected r z hz)
  intro q
  have hq := allFin_true (allFin_true K10N6_rows_nonzero r) q
  simp only [decide_eq_true_eq] at hq
  exact hq

#print axioms K10N6_rows_nonzero
#print axioms K10N6_no_chamber
#print axioms K10N6_zerocells

/-! ### (k,N) = (15,8) -/

theorem K15N8_rows_nonzero : allFin 1 (fun r => allFin (K15N8RejH.getD r.val []).length
    (fun q => decide (∃ j : Fin 8, mat (K15N8RejH.getD r.val []) q.val j.val ≠ 0))) = true := by
  decide

theorem K15N8_no_chamber : K15N8Chambers.length = 0 := rfl

theorem K15N8_zerocells (r : Fin 1) :
    ∀ᵐ y : cube 7, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 8 (K15N8RejH.getD r.val []))) (finish y) := by
  refine leaf_ae_strict _ ?_ (fun z hz => K15N8_rejected r z hz)
  intro q
  have hq := allFin_true (allFin_true K15N8_rows_nonzero r) q
  simp only [decide_eq_true_eq] at hq
  exact hq

#print axioms K15N8_rows_nonzero
#print axioms K15N8_no_chamber
#print axioms K15N8_zerocells
end
end PrimeGap37.ExtE

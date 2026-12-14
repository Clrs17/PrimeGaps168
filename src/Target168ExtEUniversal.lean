import Target168ExtEPrices
import Target168ExtEBoundaries

/-! Wall exceptions for retained and rejected real rooms, all 60 cases of §15. -/
open MeasureTheory Filter
open scoped Classical
namespace PrimeGap37.ExtE
open PrimeGap37.GateAuditSpectrum
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 10000
set_option Elab.async false

def rowsNZ (N : ℕ) (H : List (List ℤ)) :=
  allFin H.length (fun q => (List.finRange N).any (fun j => decide (mat H q.val j.val ≠ 0)))

theorem rowsNZ_true {N : ℕ} {H : List (List ℤ)} (h : rowsNZ N H = true) :
    ∀ q, ∃ j, rowsOf N H q j ≠ 0 := by
  intro q
  obtain ⟨j, _, hj⟩ := List.any_eq_true.mp (allFin_true h q)
  exact ⟨j, of_decide_eq_true hj⟩

theorem atIndex {α : Type} {D : List α} {f : α → Bool} (h : D.all f = true)
    (i : ℕ) (hi : i < D.length) (d : α) : f (D.getD i d) = true := by
  induction D generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ j => exact ih h.2 j (Nat.lt_of_succ_lt_succ hi)

#print axioms rowsNZ_true
#print axioms atIndex

theorem K10N3_exceptions :
    K10N3RejH.length = 15 ∧ K10N3RejH.all (rowsNZ 3) = true ∧
    K10N3Chambers.all (fun c => rowsNZ 3 c.H) = true := by decide +kernel

theorem K10N3_rejected_ae (i : Fin 15) :
    ∀ᵐ y : cube 2, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 3 (K10N3RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K10N3_exceptions.2.1 i.val
    (by rw [K10N3_exceptions.1]; exact i.isLt) [])) (K10N3_rejected i)

theorem K10N3_walls_ae (c : Fin K10N3Chambers.length) :
    ∀ᵐ y : cube 2, ∀ q, plane (fun j =>
      (rowsOf 3 (K10N3Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K10N3_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K10N3_cell
#print axioms K10N3_exceptions
#print axioms K10N3_rejected_ae
#print axioms K10N3_walls_ae

theorem K10N4_exceptions :
    K10N4RejH.length = 51 ∧ K10N4RejH.all (rowsNZ 4) = true ∧
    K10N4Chambers.all (fun c => rowsNZ 4 c.H) = true := by decide +kernel

theorem K10N4_rejected_ae (i : Fin 51) :
    ∀ᵐ y : cube 3, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 4 (K10N4RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K10N4_exceptions.2.1 i.val
    (by rw [K10N4_exceptions.1]; exact i.isLt) [])) (K10N4_rejected i)

theorem K10N4_walls_ae (c : Fin K10N4Chambers.length) :
    ∀ᵐ y : cube 3, ∀ q, plane (fun j =>
      (rowsOf 4 (K10N4Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K10N4_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K10N4_cell
#print axioms K10N4_exceptions
#print axioms K10N4_rejected_ae
#print axioms K10N4_walls_ae

theorem K10N5_exceptions :
    K10N5RejH.length = 94 ∧ K10N5RejH.all (rowsNZ 5) = true ∧
    K10N5Chambers.all (fun c => rowsNZ 5 c.H) = true := by decide +kernel

theorem K10N5_rejected_ae (i : Fin 94) :
    ∀ᵐ y : cube 4, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 5 (K10N5RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K10N5_exceptions.2.1 i.val
    (by rw [K10N5_exceptions.1]; exact i.isLt) [])) (K10N5_rejected i)

theorem K10N5_walls_ae (c : Fin K10N5Chambers.length) :
    ∀ᵐ y : cube 4, ∀ q, plane (fun j =>
      (rowsOf 5 (K10N5Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K10N5_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K10N5_cell
#print axioms K10N5_exceptions
#print axioms K10N5_rejected_ae
#print axioms K10N5_walls_ae

theorem K10N6_exceptions :
    K10N6RejH.length = 4 ∧ K10N6RejH.all (rowsNZ 6) = true ∧
    K10N6Chambers.all (fun c => rowsNZ 6 c.H) = true := by decide +kernel

theorem K10N6_rejected_ae (i : Fin 4) :
    ∀ᵐ y : cube 5, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 6 (K10N6RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K10N6_exceptions.2.1 i.val
    (by rw [K10N6_exceptions.1]; exact i.isLt) [])) (K10N6_rejected i)

theorem K10N6_walls_ae (c : Fin K10N6Chambers.length) :
    ∀ᵐ y : cube 5, ∀ q, plane (fun j =>
      (rowsOf 6 (K10N6Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K10N6_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K10N6_cell
#print axioms K10N6_exceptions
#print axioms K10N6_rejected_ae
#print axioms K10N6_walls_ae

theorem K11N3_exceptions :
    K11N3RejH.length = 15 ∧ K11N3RejH.all (rowsNZ 3) = true ∧
    K11N3Chambers.all (fun c => rowsNZ 3 c.H) = true := by decide +kernel

theorem K11N3_rejected_ae (i : Fin 15) :
    ∀ᵐ y : cube 2, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 3 (K11N3RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K11N3_exceptions.2.1 i.val
    (by rw [K11N3_exceptions.1]; exact i.isLt) [])) (K11N3_rejected i)

theorem K11N3_walls_ae (c : Fin K11N3Chambers.length) :
    ∀ᵐ y : cube 2, ∀ q, plane (fun j =>
      (rowsOf 3 (K11N3Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K11N3_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K11N3_cell
#print axioms K11N3_exceptions
#print axioms K11N3_rejected_ae
#print axioms K11N3_walls_ae

theorem K11N4_exceptions :
    K11N4RejH.length = 62 ∧ K11N4RejH.all (rowsNZ 4) = true ∧
    K11N4Chambers.all (fun c => rowsNZ 4 c.H) = true := by decide +kernel

theorem K11N4_rejected_ae (i : Fin 62) :
    ∀ᵐ y : cube 3, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 4 (K11N4RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K11N4_exceptions.2.1 i.val
    (by rw [K11N4_exceptions.1]; exact i.isLt) [])) (K11N4_rejected i)

theorem K11N4_walls_ae (c : Fin K11N4Chambers.length) :
    ∀ᵐ y : cube 3, ∀ q, plane (fun j =>
      (rowsOf 4 (K11N4Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K11N4_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K11N4_cell
#print axioms K11N4_exceptions
#print axioms K11N4_rejected_ae
#print axioms K11N4_walls_ae

theorem K11N5_exceptions :
    K11N5RejH.length = 122 ∧ K11N5RejH.all (rowsNZ 5) = true ∧
    K11N5Chambers.all (fun c => rowsNZ 5 c.H) = true := by decide +kernel

theorem K11N5_rejected_ae (i : Fin 122) :
    ∀ᵐ y : cube 4, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 5 (K11N5RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K11N5_exceptions.2.1 i.val
    (by rw [K11N5_exceptions.1]; exact i.isLt) [])) (K11N5_rejected i)

theorem K11N5_walls_ae (c : Fin K11N5Chambers.length) :
    ∀ᵐ y : cube 4, ∀ q, plane (fun j =>
      (rowsOf 5 (K11N5Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K11N5_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K11N5_cell
#print axioms K11N5_exceptions
#print axioms K11N5_rejected_ae
#print axioms K11N5_walls_ae

theorem K11N6_exceptions :
    K11N6RejH.length = 21 ∧ K11N6RejH.all (rowsNZ 6) = true ∧
    K11N6Chambers.all (fun c => rowsNZ 6 c.H) = true := by decide +kernel

theorem K11N6_rejected_ae (i : Fin 21) :
    ∀ᵐ y : cube 5, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 6 (K11N6RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K11N6_exceptions.2.1 i.val
    (by rw [K11N6_exceptions.1]; exact i.isLt) [])) (K11N6_rejected i)

theorem K11N6_walls_ae (c : Fin K11N6Chambers.length) :
    ∀ᵐ y : cube 5, ∀ q, plane (fun j =>
      (rowsOf 6 (K11N6Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K11N6_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K11N6_cell
#print axioms K11N6_exceptions
#print axioms K11N6_rejected_ae
#print axioms K11N6_walls_ae

theorem K11N7_exceptions :
    K11N7RejH.length = 23 ∧ K11N7RejH.all (rowsNZ 7) = true ∧
    K11N7Chambers.all (fun c => rowsNZ 7 c.H) = true := by decide +kernel

theorem K11N7_rejected_ae (i : Fin 23) :
    ∀ᵐ y : cube 6, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 7 (K11N7RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K11N7_exceptions.2.1 i.val
    (by rw [K11N7_exceptions.1]; exact i.isLt) [])) (K11N7_rejected i)

theorem K11N7_walls_ae (c : Fin K11N7Chambers.length) :
    ∀ᵐ y : cube 6, ∀ q, plane (fun j =>
      (rowsOf 7 (K11N7Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K11N7_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K11N7_cell
#print axioms K11N7_exceptions
#print axioms K11N7_rejected_ae
#print axioms K11N7_walls_ae

theorem K12N3_exceptions :
    K12N3RejH.length = 15 ∧ K12N3RejH.all (rowsNZ 3) = true ∧
    K12N3Chambers.all (fun c => rowsNZ 3 c.H) = true := by decide +kernel

theorem K12N3_rejected_ae (i : Fin 15) :
    ∀ᵐ y : cube 2, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 3 (K12N3RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K12N3_exceptions.2.1 i.val
    (by rw [K12N3_exceptions.1]; exact i.isLt) [])) (K12N3_rejected i)

theorem K12N3_walls_ae (c : Fin K12N3Chambers.length) :
    ∀ᵐ y : cube 2, ∀ q, plane (fun j =>
      (rowsOf 3 (K12N3Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K12N3_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K12N3_cell
#print axioms K12N3_exceptions
#print axioms K12N3_rejected_ae
#print axioms K12N3_walls_ae

theorem K12N4_exceptions :
    K12N4RejH.length = 62 ∧ K12N4RejH.all (rowsNZ 4) = true ∧
    K12N4Chambers.all (fun c => rowsNZ 4 c.H) = true := by decide +kernel

theorem K12N4_rejected_ae (i : Fin 62) :
    ∀ᵐ y : cube 3, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 4 (K12N4RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K12N4_exceptions.2.1 i.val
    (by rw [K12N4_exceptions.1]; exact i.isLt) [])) (K12N4_rejected i)

theorem K12N4_walls_ae (c : Fin K12N4Chambers.length) :
    ∀ᵐ y : cube 3, ∀ q, plane (fun j =>
      (rowsOf 4 (K12N4Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K12N4_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K12N4_cell
#print axioms K12N4_exceptions
#print axioms K12N4_rejected_ae
#print axioms K12N4_walls_ae

theorem K12N5_exceptions :
    K12N5RejH.length = 122 ∧ K12N5RejH.all (rowsNZ 5) = true ∧
    K12N5Chambers.all (fun c => rowsNZ 5 c.H) = true := by decide +kernel

theorem K12N5_rejected_ae (i : Fin 122) :
    ∀ᵐ y : cube 4, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 5 (K12N5RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K12N5_exceptions.2.1 i.val
    (by rw [K12N5_exceptions.1]; exact i.isLt) [])) (K12N5_rejected i)

theorem K12N5_walls_ae (c : Fin K12N5Chambers.length) :
    ∀ᵐ y : cube 4, ∀ q, plane (fun j =>
      (rowsOf 5 (K12N5Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K12N5_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K12N5_cell
#print axioms K12N5_exceptions
#print axioms K12N5_rejected_ae
#print axioms K12N5_walls_ae

theorem K12N6_exceptions :
    K12N6RejH.length = 21 ∧ K12N6RejH.all (rowsNZ 6) = true ∧
    K12N6Chambers.all (fun c => rowsNZ 6 c.H) = true := by decide +kernel

theorem K12N6_rejected_ae (i : Fin 21) :
    ∀ᵐ y : cube 5, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 6 (K12N6RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K12N6_exceptions.2.1 i.val
    (by rw [K12N6_exceptions.1]; exact i.isLt) [])) (K12N6_rejected i)

theorem K12N6_walls_ae (c : Fin K12N6Chambers.length) :
    ∀ᵐ y : cube 5, ∀ q, plane (fun j =>
      (rowsOf 6 (K12N6Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K12N6_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K12N6_cell
#print axioms K12N6_exceptions
#print axioms K12N6_rejected_ae
#print axioms K12N6_walls_ae

theorem K12N7_exceptions :
    K12N7RejH.length = 23 ∧ K12N7RejH.all (rowsNZ 7) = true ∧
    K12N7Chambers.all (fun c => rowsNZ 7 c.H) = true := by decide +kernel

theorem K12N7_rejected_ae (i : Fin 23) :
    ∀ᵐ y : cube 6, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 7 (K12N7RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K12N7_exceptions.2.1 i.val
    (by rw [K12N7_exceptions.1]; exact i.isLt) [])) (K12N7_rejected i)

theorem K12N7_walls_ae (c : Fin K12N7Chambers.length) :
    ∀ᵐ y : cube 6, ∀ q, plane (fun j =>
      (rowsOf 7 (K12N7Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K12N7_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K12N7_cell
#print axioms K12N7_exceptions
#print axioms K12N7_rejected_ae
#print axioms K12N7_walls_ae

theorem K13N3_exceptions :
    K13N3RejH.length = 15 ∧ K13N3RejH.all (rowsNZ 3) = true ∧
    K13N3Chambers.all (fun c => rowsNZ 3 c.H) = true := by decide +kernel

theorem K13N3_rejected_ae (i : Fin 15) :
    ∀ᵐ y : cube 2, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 3 (K13N3RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K13N3_exceptions.2.1 i.val
    (by rw [K13N3_exceptions.1]; exact i.isLt) [])) (K13N3_rejected i)

theorem K13N3_walls_ae (c : Fin K13N3Chambers.length) :
    ∀ᵐ y : cube 2, ∀ q, plane (fun j =>
      (rowsOf 3 (K13N3Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K13N3_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K13N3_cell
#print axioms K13N3_exceptions
#print axioms K13N3_rejected_ae
#print axioms K13N3_walls_ae

theorem K13N4_exceptions :
    K13N4RejH.length = 62 ∧ K13N4RejH.all (rowsNZ 4) = true ∧
    K13N4Chambers.all (fun c => rowsNZ 4 c.H) = true := by decide +kernel

theorem K13N4_rejected_ae (i : Fin 62) :
    ∀ᵐ y : cube 3, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 4 (K13N4RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K13N4_exceptions.2.1 i.val
    (by rw [K13N4_exceptions.1]; exact i.isLt) [])) (K13N4_rejected i)

theorem K13N4_walls_ae (c : Fin K13N4Chambers.length) :
    ∀ᵐ y : cube 3, ∀ q, plane (fun j =>
      (rowsOf 4 (K13N4Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K13N4_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K13N4_cell
#print axioms K13N4_exceptions
#print axioms K13N4_rejected_ae
#print axioms K13N4_walls_ae

theorem K13N5_exceptions :
    K13N5RejH.length = 122 ∧ K13N5RejH.all (rowsNZ 5) = true ∧
    K13N5Chambers.all (fun c => rowsNZ 5 c.H) = true := by decide +kernel

theorem K13N5_rejected_ae (i : Fin 122) :
    ∀ᵐ y : cube 4, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 5 (K13N5RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K13N5_exceptions.2.1 i.val
    (by rw [K13N5_exceptions.1]; exact i.isLt) [])) (K13N5_rejected i)

theorem K13N5_walls_ae (c : Fin K13N5Chambers.length) :
    ∀ᵐ y : cube 4, ∀ q, plane (fun j =>
      (rowsOf 5 (K13N5Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K13N5_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K13N5_cell
#print axioms K13N5_exceptions
#print axioms K13N5_rejected_ae
#print axioms K13N5_walls_ae

theorem K13N6_exceptions :
    K13N6RejH.length = 21 ∧ K13N6RejH.all (rowsNZ 6) = true ∧
    K13N6Chambers.all (fun c => rowsNZ 6 c.H) = true := by decide +kernel

theorem K13N6_rejected_ae (i : Fin 21) :
    ∀ᵐ y : cube 5, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 6 (K13N6RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K13N6_exceptions.2.1 i.val
    (by rw [K13N6_exceptions.1]; exact i.isLt) [])) (K13N6_rejected i)

theorem K13N6_walls_ae (c : Fin K13N6Chambers.length) :
    ∀ᵐ y : cube 5, ∀ q, plane (fun j =>
      (rowsOf 6 (K13N6Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K13N6_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K13N6_cell
#print axioms K13N6_exceptions
#print axioms K13N6_rejected_ae
#print axioms K13N6_walls_ae

theorem K13N7_exceptions :
    K13N7RejH.length = 23 ∧ K13N7RejH.all (rowsNZ 7) = true ∧
    K13N7Chambers.all (fun c => rowsNZ 7 c.H) = true := by decide +kernel

theorem K13N7_rejected_ae (i : Fin 23) :
    ∀ᵐ y : cube 6, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 7 (K13N7RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K13N7_exceptions.2.1 i.val
    (by rw [K13N7_exceptions.1]; exact i.isLt) [])) (K13N7_rejected i)

theorem K13N7_walls_ae (c : Fin K13N7Chambers.length) :
    ∀ᵐ y : cube 6, ∀ q, plane (fun j =>
      (rowsOf 7 (K13N7Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K13N7_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K13N7_cell
#print axioms K13N7_exceptions
#print axioms K13N7_rejected_ae
#print axioms K13N7_walls_ae

theorem K14N3_exceptions :
    K14N3RejH.length = 15 ∧ K14N3RejH.all (rowsNZ 3) = true ∧
    K14N3Chambers.all (fun c => rowsNZ 3 c.H) = true := by decide +kernel

theorem K14N3_rejected_ae (i : Fin 15) :
    ∀ᵐ y : cube 2, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 3 (K14N3RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K14N3_exceptions.2.1 i.val
    (by rw [K14N3_exceptions.1]; exact i.isLt) [])) (K14N3_rejected i)

theorem K14N3_walls_ae (c : Fin K14N3Chambers.length) :
    ∀ᵐ y : cube 2, ∀ q, plane (fun j =>
      (rowsOf 3 (K14N3Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K14N3_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K14N3_cell
#print axioms K14N3_exceptions
#print axioms K14N3_rejected_ae
#print axioms K14N3_walls_ae

theorem K14N4_exceptions :
    K14N4RejH.length = 62 ∧ K14N4RejH.all (rowsNZ 4) = true ∧
    K14N4Chambers.all (fun c => rowsNZ 4 c.H) = true := by decide +kernel

theorem K14N4_rejected_ae (i : Fin 62) :
    ∀ᵐ y : cube 3, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 4 (K14N4RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K14N4_exceptions.2.1 i.val
    (by rw [K14N4_exceptions.1]; exact i.isLt) [])) (K14N4_rejected i)

theorem K14N4_walls_ae (c : Fin K14N4Chambers.length) :
    ∀ᵐ y : cube 3, ∀ q, plane (fun j =>
      (rowsOf 4 (K14N4Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K14N4_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K14N4_cell
#print axioms K14N4_exceptions
#print axioms K14N4_rejected_ae
#print axioms K14N4_walls_ae

theorem K14N5_exceptions :
    K14N5RejH.length = 121 ∧ K14N5RejH.all (rowsNZ 5) = true ∧
    K14N5Chambers.all (fun c => rowsNZ 5 c.H) = true := by decide +kernel

theorem K14N5_rejected_ae (i : Fin 121) :
    ∀ᵐ y : cube 4, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 5 (K14N5RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K14N5_exceptions.2.1 i.val
    (by rw [K14N5_exceptions.1]; exact i.isLt) [])) (K14N5_rejected i)

theorem K14N5_walls_ae (c : Fin K14N5Chambers.length) :
    ∀ᵐ y : cube 4, ∀ q, plane (fun j =>
      (rowsOf 5 (K14N5Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K14N5_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K14N5_cell
#print axioms K14N5_exceptions
#print axioms K14N5_rejected_ae
#print axioms K14N5_walls_ae

theorem K14N6_exceptions :
    K14N6RejH.length = 21 ∧ K14N6RejH.all (rowsNZ 6) = true ∧
    K14N6Chambers.all (fun c => rowsNZ 6 c.H) = true := by decide +kernel

theorem K14N6_rejected_ae (i : Fin 21) :
    ∀ᵐ y : cube 5, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 6 (K14N6RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K14N6_exceptions.2.1 i.val
    (by rw [K14N6_exceptions.1]; exact i.isLt) [])) (K14N6_rejected i)

theorem K14N6_walls_ae (c : Fin K14N6Chambers.length) :
    ∀ᵐ y : cube 5, ∀ q, plane (fun j =>
      (rowsOf 6 (K14N6Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K14N6_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K14N6_cell
#print axioms K14N6_exceptions
#print axioms K14N6_rejected_ae
#print axioms K14N6_walls_ae

theorem K14N7_exceptions :
    K14N7RejH.length = 23 ∧ K14N7RejH.all (rowsNZ 7) = true ∧
    K14N7Chambers.all (fun c => rowsNZ 7 c.H) = true := by decide +kernel

theorem K14N7_rejected_ae (i : Fin 23) :
    ∀ᵐ y : cube 6, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 7 (K14N7RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K14N7_exceptions.2.1 i.val
    (by rw [K14N7_exceptions.1]; exact i.isLt) [])) (K14N7_rejected i)

theorem K14N7_walls_ae (c : Fin K14N7Chambers.length) :
    ∀ᵐ y : cube 6, ∀ q, plane (fun j =>
      (rowsOf 7 (K14N7Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K14N7_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K14N7_cell
#print axioms K14N7_exceptions
#print axioms K14N7_rejected_ae
#print axioms K14N7_walls_ae

theorem K15N3_exceptions :
    K15N3RejH.length = 7 ∧ K15N3RejH.all (rowsNZ 3) = true ∧
    K15N3Chambers.all (fun c => rowsNZ 3 c.H) = true := by decide +kernel

theorem K15N3_rejected_ae (i : Fin 7) :
    ∀ᵐ y : cube 2, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 3 (K15N3RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K15N3_exceptions.2.1 i.val
    (by rw [K15N3_exceptions.1]; exact i.isLt) [])) (K15N3_rejected i)

theorem K15N3_walls_ae (c : Fin K15N3Chambers.length) :
    ∀ᵐ y : cube 2, ∀ q, plane (fun j =>
      (rowsOf 3 (K15N3Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K15N3_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K15N3_cell
#print axioms K15N3_exceptions
#print axioms K15N3_rejected_ae
#print axioms K15N3_walls_ae

theorem K15N4_exceptions :
    K15N4RejH.length = 16 ∧ K15N4RejH.all (rowsNZ 4) = true ∧
    K15N4Chambers.all (fun c => rowsNZ 4 c.H) = true := by decide +kernel

theorem K15N4_rejected_ae (i : Fin 16) :
    ∀ᵐ y : cube 3, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 4 (K15N4RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K15N4_exceptions.2.1 i.val
    (by rw [K15N4_exceptions.1]; exact i.isLt) [])) (K15N4_rejected i)

theorem K15N4_walls_ae (c : Fin K15N4Chambers.length) :
    ∀ᵐ y : cube 3, ∀ q, plane (fun j =>
      (rowsOf 4 (K15N4Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K15N4_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K15N4_cell
#print axioms K15N4_exceptions
#print axioms K15N4_rejected_ae
#print axioms K15N4_walls_ae

theorem K15N5_exceptions :
    K15N5RejH.length = 34 ∧ K15N5RejH.all (rowsNZ 5) = true ∧
    K15N5Chambers.all (fun c => rowsNZ 5 c.H) = true := by decide +kernel

theorem K15N5_rejected_ae (i : Fin 34) :
    ∀ᵐ y : cube 4, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 5 (K15N5RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K15N5_exceptions.2.1 i.val
    (by rw [K15N5_exceptions.1]; exact i.isLt) [])) (K15N5_rejected i)

theorem K15N5_walls_ae (c : Fin K15N5Chambers.length) :
    ∀ᵐ y : cube 4, ∀ q, plane (fun j =>
      (rowsOf 5 (K15N5Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K15N5_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K15N5_cell
#print axioms K15N5_exceptions
#print axioms K15N5_rejected_ae
#print axioms K15N5_walls_ae

theorem K15N6_exceptions :
    K15N6RejH.length = 15 ∧ K15N6RejH.all (rowsNZ 6) = true ∧
    K15N6Chambers.all (fun c => rowsNZ 6 c.H) = true := by decide +kernel

theorem K15N6_rejected_ae (i : Fin 15) :
    ∀ᵐ y : cube 5, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 6 (K15N6RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K15N6_exceptions.2.1 i.val
    (by rw [K15N6_exceptions.1]; exact i.isLt) [])) (K15N6_rejected i)

theorem K15N6_walls_ae (c : Fin K15N6Chambers.length) :
    ∀ᵐ y : cube 5, ∀ q, plane (fun j =>
      (rowsOf 6 (K15N6Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K15N6_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K15N6_cell
#print axioms K15N6_exceptions
#print axioms K15N6_rejected_ae
#print axioms K15N6_walls_ae

theorem K15N7_exceptions :
    K15N7RejH.length = 16 ∧ K15N7RejH.all (rowsNZ 7) = true ∧
    K15N7Chambers.all (fun c => rowsNZ 7 c.H) = true := by decide +kernel

theorem K15N7_rejected_ae (i : Fin 16) :
    ∀ᵐ y : cube 6, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 7 (K15N7RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K15N7_exceptions.2.1 i.val
    (by rw [K15N7_exceptions.1]; exact i.isLt) [])) (K15N7_rejected i)

theorem K15N7_walls_ae (c : Fin K15N7Chambers.length) :
    ∀ᵐ y : cube 6, ∀ q, plane (fun j =>
      (rowsOf 7 (K15N7Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K15N7_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K15N7_cell
#print axioms K15N7_exceptions
#print axioms K15N7_rejected_ae
#print axioms K15N7_walls_ae

theorem K15N8_exceptions :
    K15N8RejH.length = 1 ∧ K15N8RejH.all (rowsNZ 8) = true ∧
    K15N8Chambers.all (fun c => rowsNZ 8 c.H) = true := by decide +kernel

theorem K15N8_rejected_ae (i : Fin 1) :
    ∀ᵐ y : cube 7, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 8 (K15N8RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K15N8_exceptions.2.1 i.val
    (by rw [K15N8_exceptions.1]; exact i.isLt) [])) (K15N8_rejected i)

theorem K15N8_walls_ae (c : Fin K15N8Chambers.length) :
    ∀ᵐ y : cube 7, ∀ q, plane (fun j =>
      (rowsOf 8 (K15N8Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K15N8_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K15N8_cell
#print axioms K15N8_exceptions
#print axioms K15N8_rejected_ae
#print axioms K15N8_walls_ae

theorem K16N3_exceptions :
    K16N3RejH.length = 7 ∧ K16N3RejH.all (rowsNZ 3) = true ∧
    K16N3Chambers.all (fun c => rowsNZ 3 c.H) = true := by decide +kernel

theorem K16N3_rejected_ae (i : Fin 7) :
    ∀ᵐ y : cube 2, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 3 (K16N3RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K16N3_exceptions.2.1 i.val
    (by rw [K16N3_exceptions.1]; exact i.isLt) [])) (K16N3_rejected i)

theorem K16N3_walls_ae (c : Fin K16N3Chambers.length) :
    ∀ᵐ y : cube 2, ∀ q, plane (fun j =>
      (rowsOf 3 (K16N3Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K16N3_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K16N3_cell
#print axioms K16N3_exceptions
#print axioms K16N3_rejected_ae
#print axioms K16N3_walls_ae

theorem K16N4_exceptions :
    K16N4RejH.length = 16 ∧ K16N4RejH.all (rowsNZ 4) = true ∧
    K16N4Chambers.all (fun c => rowsNZ 4 c.H) = true := by decide +kernel

theorem K16N4_rejected_ae (i : Fin 16) :
    ∀ᵐ y : cube 3, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 4 (K16N4RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K16N4_exceptions.2.1 i.val
    (by rw [K16N4_exceptions.1]; exact i.isLt) [])) (K16N4_rejected i)

theorem K16N4_walls_ae (c : Fin K16N4Chambers.length) :
    ∀ᵐ y : cube 3, ∀ q, plane (fun j =>
      (rowsOf 4 (K16N4Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K16N4_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K16N4_cell
#print axioms K16N4_exceptions
#print axioms K16N4_rejected_ae
#print axioms K16N4_walls_ae

theorem K16N5_exceptions :
    K16N5RejH.length = 42 ∧ K16N5RejH.all (rowsNZ 5) = true ∧
    K16N5Chambers.all (fun c => rowsNZ 5 c.H) = true := by decide +kernel

theorem K16N5_rejected_ae (i : Fin 42) :
    ∀ᵐ y : cube 4, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 5 (K16N5RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K16N5_exceptions.2.1 i.val
    (by rw [K16N5_exceptions.1]; exact i.isLt) [])) (K16N5_rejected i)

theorem K16N5_walls_ae (c : Fin K16N5Chambers.length) :
    ∀ᵐ y : cube 4, ∀ q, plane (fun j =>
      (rowsOf 5 (K16N5Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K16N5_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K16N5_cell
#print axioms K16N5_exceptions
#print axioms K16N5_rejected_ae
#print axioms K16N5_walls_ae

theorem K16N6_exceptions :
    K16N6RejH.length = 48 ∧ K16N6RejH.all (rowsNZ 6) = true ∧
    K16N6Chambers.all (fun c => rowsNZ 6 c.H) = true := by decide +kernel

theorem K16N6_rejected_ae (i : Fin 48) :
    ∀ᵐ y : cube 5, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 6 (K16N6RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K16N6_exceptions.2.1 i.val
    (by rw [K16N6_exceptions.1]; exact i.isLt) [])) (K16N6_rejected i)

theorem K16N6_walls_ae (c : Fin K16N6Chambers.length) :
    ∀ᵐ y : cube 5, ∀ q, plane (fun j =>
      (rowsOf 6 (K16N6Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K16N6_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K16N6_cell
#print axioms K16N6_exceptions
#print axioms K16N6_rejected_ae
#print axioms K16N6_walls_ae

theorem K16N7_exceptions :
    K16N7RejH.length = 42 ∧ K16N7RejH.all (rowsNZ 7) = true ∧
    K16N7Chambers.all (fun c => rowsNZ 7 c.H) = true := by decide +kernel

theorem K16N7_rejected_ae (i : Fin 42) :
    ∀ᵐ y : cube 6, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 7 (K16N7RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K16N7_exceptions.2.1 i.val
    (by rw [K16N7_exceptions.1]; exact i.isLt) [])) (K16N7_rejected i)

theorem K16N7_walls_ae (c : Fin K16N7Chambers.length) :
    ∀ᵐ y : cube 6, ∀ q, plane (fun j =>
      (rowsOf 7 (K16N7Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K16N7_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K16N7_cell
#print axioms K16N7_exceptions
#print axioms K16N7_rejected_ae
#print axioms K16N7_walls_ae

theorem K16N8_exceptions :
    K16N8RejH.length = 16 ∧ K16N8RejH.all (rowsNZ 8) = true ∧
    K16N8Chambers.all (fun c => rowsNZ 8 c.H) = true := by decide +kernel

theorem K16N8_rejected_ae (i : Fin 16) :
    ∀ᵐ y : cube 7, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 8 (K16N8RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K16N8_exceptions.2.1 i.val
    (by rw [K16N8_exceptions.1]; exact i.isLt) [])) (K16N8_rejected i)

theorem K16N8_walls_ae (c : Fin K16N8Chambers.length) :
    ∀ᵐ y : cube 7, ∀ q, plane (fun j =>
      (rowsOf 8 (K16N8Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K16N8_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K16N8_cell
#print axioms K16N8_exceptions
#print axioms K16N8_rejected_ae
#print axioms K16N8_walls_ae

theorem K16N9_exceptions :
    K16N9RejH.length = 18 ∧ K16N9RejH.all (rowsNZ 9) = true ∧
    K16N9Chambers.all (fun c => rowsNZ 9 c.H) = true := by decide +kernel

theorem K16N9_rejected_ae (i : Fin 18) :
    ∀ᵐ y : cube 8, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 9 (K16N9RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K16N9_exceptions.2.1 i.val
    (by rw [K16N9_exceptions.1]; exact i.isLt) [])) (K16N9_rejected i)

theorem K16N9_walls_ae (c : Fin K16N9Chambers.length) :
    ∀ᵐ y : cube 8, ∀ q, plane (fun j =>
      (rowsOf 9 (K16N9Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K16N9_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K16N9_cell
#print axioms K16N9_exceptions
#print axioms K16N9_rejected_ae
#print axioms K16N9_walls_ae

theorem K17N3_exceptions :
    K17N3RejH.length = 7 ∧ K17N3RejH.all (rowsNZ 3) = true ∧
    K17N3Chambers.all (fun c => rowsNZ 3 c.H) = true := by decide +kernel

theorem K17N3_rejected_ae (i : Fin 7) :
    ∀ᵐ y : cube 2, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 3 (K17N3RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K17N3_exceptions.2.1 i.val
    (by rw [K17N3_exceptions.1]; exact i.isLt) [])) (K17N3_rejected i)

theorem K17N3_walls_ae (c : Fin K17N3Chambers.length) :
    ∀ᵐ y : cube 2, ∀ q, plane (fun j =>
      (rowsOf 3 (K17N3Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K17N3_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K17N3_cell
#print axioms K17N3_exceptions
#print axioms K17N3_rejected_ae
#print axioms K17N3_walls_ae

theorem K17N4_exceptions :
    K17N4RejH.length = 19 ∧ K17N4RejH.all (rowsNZ 4) = true ∧
    K17N4Chambers.all (fun c => rowsNZ 4 c.H) = true := by decide +kernel

theorem K17N4_rejected_ae (i : Fin 19) :
    ∀ᵐ y : cube 3, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 4 (K17N4RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K17N4_exceptions.2.1 i.val
    (by rw [K17N4_exceptions.1]; exact i.isLt) [])) (K17N4_rejected i)

theorem K17N4_walls_ae (c : Fin K17N4Chambers.length) :
    ∀ᵐ y : cube 3, ∀ q, plane (fun j =>
      (rowsOf 4 (K17N4Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K17N4_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K17N4_cell
#print axioms K17N4_exceptions
#print axioms K17N4_rejected_ae
#print axioms K17N4_walls_ae

theorem K17N5_exceptions :
    K17N5RejH.length = 55 ∧ K17N5RejH.all (rowsNZ 5) = true ∧
    K17N5Chambers.all (fun c => rowsNZ 5 c.H) = true := by decide +kernel

theorem K17N5_rejected_ae (i : Fin 55) :
    ∀ᵐ y : cube 4, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 5 (K17N5RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K17N5_exceptions.2.1 i.val
    (by rw [K17N5_exceptions.1]; exact i.isLt) [])) (K17N5_rejected i)

theorem K17N5_walls_ae (c : Fin K17N5Chambers.length) :
    ∀ᵐ y : cube 4, ∀ q, plane (fun j =>
      (rowsOf 5 (K17N5Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K17N5_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K17N5_cell
#print axioms K17N5_exceptions
#print axioms K17N5_rejected_ae
#print axioms K17N5_walls_ae

theorem K17N6_exceptions :
    K17N6RejH.length = 53 ∧ K17N6RejH.all (rowsNZ 6) = true ∧
    K17N6Chambers.all (fun c => rowsNZ 6 c.H) = true := by decide +kernel

theorem K17N6_rejected_ae (i : Fin 53) :
    ∀ᵐ y : cube 5, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 6 (K17N6RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K17N6_exceptions.2.1 i.val
    (by rw [K17N6_exceptions.1]; exact i.isLt) [])) (K17N6_rejected i)

theorem K17N6_walls_ae (c : Fin K17N6Chambers.length) :
    ∀ᵐ y : cube 5, ∀ q, plane (fun j =>
      (rowsOf 6 (K17N6Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K17N6_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K17N6_cell
#print axioms K17N6_exceptions
#print axioms K17N6_rejected_ae
#print axioms K17N6_walls_ae

theorem K17N7_exceptions :
    K17N7RejH.length = 48 ∧ K17N7RejH.all (rowsNZ 7) = true ∧
    K17N7Chambers.all (fun c => rowsNZ 7 c.H) = true := by decide +kernel

theorem K17N7_rejected_ae (i : Fin 48) :
    ∀ᵐ y : cube 6, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 7 (K17N7RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K17N7_exceptions.2.1 i.val
    (by rw [K17N7_exceptions.1]; exact i.isLt) [])) (K17N7_rejected i)

theorem K17N7_walls_ae (c : Fin K17N7Chambers.length) :
    ∀ᵐ y : cube 6, ∀ q, plane (fun j =>
      (rowsOf 7 (K17N7Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K17N7_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K17N7_cell
#print axioms K17N7_exceptions
#print axioms K17N7_rejected_ae
#print axioms K17N7_walls_ae

theorem K17N8_exceptions :
    K17N8RejH.length = 16 ∧ K17N8RejH.all (rowsNZ 8) = true ∧
    K17N8Chambers.all (fun c => rowsNZ 8 c.H) = true := by decide +kernel

theorem K17N8_rejected_ae (i : Fin 16) :
    ∀ᵐ y : cube 7, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 8 (K17N8RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K17N8_exceptions.2.1 i.val
    (by rw [K17N8_exceptions.1]; exact i.isLt) [])) (K17N8_rejected i)

theorem K17N8_walls_ae (c : Fin K17N8Chambers.length) :
    ∀ᵐ y : cube 7, ∀ q, plane (fun j =>
      (rowsOf 8 (K17N8Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K17N8_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K17N8_cell
#print axioms K17N8_exceptions
#print axioms K17N8_rejected_ae
#print axioms K17N8_walls_ae

theorem K17N9_exceptions :
    K17N9RejH.length = 18 ∧ K17N9RejH.all (rowsNZ 9) = true ∧
    K17N9Chambers.all (fun c => rowsNZ 9 c.H) = true := by decide +kernel

theorem K17N9_rejected_ae (i : Fin 18) :
    ∀ᵐ y : cube 8, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 9 (K17N9RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K17N9_exceptions.2.1 i.val
    (by rw [K17N9_exceptions.1]; exact i.isLt) [])) (K17N9_rejected i)

theorem K17N9_walls_ae (c : Fin K17N9Chambers.length) :
    ∀ᵐ y : cube 8, ∀ q, plane (fun j =>
      (rowsOf 9 (K17N9Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K17N9_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K17N9_cell
#print axioms K17N9_exceptions
#print axioms K17N9_rejected_ae
#print axioms K17N9_walls_ae

theorem K6N3_exceptions :
    K6N3RejH.length = 15 ∧ K6N3RejH.all (rowsNZ 3) = true ∧
    K6N3Chambers.all (fun c => rowsNZ 3 c.H) = true := by decide +kernel

theorem K6N3_rejected_ae (i : Fin 15) :
    ∀ᵐ y : cube 2, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 3 (K6N3RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K6N3_exceptions.2.1 i.val
    (by rw [K6N3_exceptions.1]; exact i.isLt) [])) (K6N3_rejected i)

theorem K6N3_walls_ae (c : Fin K6N3Chambers.length) :
    ∀ᵐ y : cube 2, ∀ q, plane (fun j =>
      (rowsOf 3 (K6N3Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K6N3_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K6N3_cell
#print axioms K6N3_exceptions
#print axioms K6N3_rejected_ae
#print axioms K6N3_walls_ae

theorem K6N4_exceptions :
    K6N4RejH.length = 29 ∧ K6N4RejH.all (rowsNZ 4) = true ∧
    K6N4Chambers.all (fun c => rowsNZ 4 c.H) = true := by decide +kernel

theorem K6N4_rejected_ae (i : Fin 29) :
    ∀ᵐ y : cube 3, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 4 (K6N4RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K6N4_exceptions.2.1 i.val
    (by rw [K6N4_exceptions.1]; exact i.isLt) [])) (K6N4_rejected i)

theorem K6N4_walls_ae (c : Fin K6N4Chambers.length) :
    ∀ᵐ y : cube 3, ∀ q, plane (fun j =>
      (rowsOf 4 (K6N4Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K6N4_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K6N4_cell
#print axioms K6N4_exceptions
#print axioms K6N4_rejected_ae
#print axioms K6N4_walls_ae

theorem K6N5_exceptions :
    K6N5RejH.length = 43 ∧ K6N5RejH.all (rowsNZ 5) = true ∧
    K6N5Chambers.all (fun c => rowsNZ 5 c.H) = true := by decide +kernel

theorem K6N5_rejected_ae (i : Fin 43) :
    ∀ᵐ y : cube 4, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 5 (K6N5RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K6N5_exceptions.2.1 i.val
    (by rw [K6N5_exceptions.1]; exact i.isLt) [])) (K6N5_rejected i)

theorem K6N5_walls_ae (c : Fin K6N5Chambers.length) :
    ∀ᵐ y : cube 4, ∀ q, plane (fun j =>
      (rowsOf 5 (K6N5Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K6N5_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K6N5_cell
#print axioms K6N5_exceptions
#print axioms K6N5_rejected_ae
#print axioms K6N5_walls_ae

theorem K6N6_exceptions :
    K6N6RejH.length = 4 ∧ K6N6RejH.all (rowsNZ 6) = true ∧
    K6N6Chambers.all (fun c => rowsNZ 6 c.H) = true := by decide +kernel

theorem K6N6_rejected_ae (i : Fin 4) :
    ∀ᵐ y : cube 5, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 6 (K6N6RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K6N6_exceptions.2.1 i.val
    (by rw [K6N6_exceptions.1]; exact i.isLt) [])) (K6N6_rejected i)

theorem K6N6_walls_ae (c : Fin K6N6Chambers.length) :
    ∀ᵐ y : cube 5, ∀ q, plane (fun j =>
      (rowsOf 6 (K6N6Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K6N6_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K6N6_cell
#print axioms K6N6_exceptions
#print axioms K6N6_rejected_ae
#print axioms K6N6_walls_ae

theorem K7N3_exceptions :
    K7N3RejH.length = 15 ∧ K7N3RejH.all (rowsNZ 3) = true ∧
    K7N3Chambers.all (fun c => rowsNZ 3 c.H) = true := by decide +kernel

theorem K7N3_rejected_ae (i : Fin 15) :
    ∀ᵐ y : cube 2, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 3 (K7N3RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K7N3_exceptions.2.1 i.val
    (by rw [K7N3_exceptions.1]; exact i.isLt) [])) (K7N3_rejected i)

theorem K7N3_walls_ae (c : Fin K7N3Chambers.length) :
    ∀ᵐ y : cube 2, ∀ q, plane (fun j =>
      (rowsOf 3 (K7N3Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K7N3_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K7N3_cell
#print axioms K7N3_exceptions
#print axioms K7N3_rejected_ae
#print axioms K7N3_walls_ae

theorem K7N4_exceptions :
    K7N4RejH.length = 29 ∧ K7N4RejH.all (rowsNZ 4) = true ∧
    K7N4Chambers.all (fun c => rowsNZ 4 c.H) = true := by decide +kernel

theorem K7N4_rejected_ae (i : Fin 29) :
    ∀ᵐ y : cube 3, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 4 (K7N4RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K7N4_exceptions.2.1 i.val
    (by rw [K7N4_exceptions.1]; exact i.isLt) [])) (K7N4_rejected i)

theorem K7N4_walls_ae (c : Fin K7N4Chambers.length) :
    ∀ᵐ y : cube 3, ∀ q, plane (fun j =>
      (rowsOf 4 (K7N4Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K7N4_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K7N4_cell
#print axioms K7N4_exceptions
#print axioms K7N4_rejected_ae
#print axioms K7N4_walls_ae

theorem K7N5_exceptions :
    K7N5RejH.length = 43 ∧ K7N5RejH.all (rowsNZ 5) = true ∧
    K7N5Chambers.all (fun c => rowsNZ 5 c.H) = true := by decide +kernel

theorem K7N5_rejected_ae (i : Fin 43) :
    ∀ᵐ y : cube 4, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 5 (K7N5RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K7N5_exceptions.2.1 i.val
    (by rw [K7N5_exceptions.1]; exact i.isLt) [])) (K7N5_rejected i)

theorem K7N5_walls_ae (c : Fin K7N5Chambers.length) :
    ∀ᵐ y : cube 4, ∀ q, plane (fun j =>
      (rowsOf 5 (K7N5Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K7N5_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K7N5_cell
#print axioms K7N5_exceptions
#print axioms K7N5_rejected_ae
#print axioms K7N5_walls_ae

theorem K7N6_exceptions :
    K7N6RejH.length = 4 ∧ K7N6RejH.all (rowsNZ 6) = true ∧
    K7N6Chambers.all (fun c => rowsNZ 6 c.H) = true := by decide +kernel

theorem K7N6_rejected_ae (i : Fin 4) :
    ∀ᵐ y : cube 5, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 6 (K7N6RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K7N6_exceptions.2.1 i.val
    (by rw [K7N6_exceptions.1]; exact i.isLt) [])) (K7N6_rejected i)

theorem K7N6_walls_ae (c : Fin K7N6Chambers.length) :
    ∀ᵐ y : cube 5, ∀ q, plane (fun j =>
      (rowsOf 6 (K7N6Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K7N6_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K7N6_cell
#print axioms K7N6_exceptions
#print axioms K7N6_rejected_ae
#print axioms K7N6_walls_ae

theorem K8N3_exceptions :
    K8N3RejH.length = 15 ∧ K8N3RejH.all (rowsNZ 3) = true ∧
    K8N3Chambers.all (fun c => rowsNZ 3 c.H) = true := by decide +kernel

theorem K8N3_rejected_ae (i : Fin 15) :
    ∀ᵐ y : cube 2, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 3 (K8N3RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K8N3_exceptions.2.1 i.val
    (by rw [K8N3_exceptions.1]; exact i.isLt) [])) (K8N3_rejected i)

theorem K8N3_walls_ae (c : Fin K8N3Chambers.length) :
    ∀ᵐ y : cube 2, ∀ q, plane (fun j =>
      (rowsOf 3 (K8N3Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K8N3_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K8N3_cell
#print axioms K8N3_exceptions
#print axioms K8N3_rejected_ae
#print axioms K8N3_walls_ae

theorem K8N4_exceptions :
    K8N4RejH.length = 29 ∧ K8N4RejH.all (rowsNZ 4) = true ∧
    K8N4Chambers.all (fun c => rowsNZ 4 c.H) = true := by decide +kernel

theorem K8N4_rejected_ae (i : Fin 29) :
    ∀ᵐ y : cube 3, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 4 (K8N4RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K8N4_exceptions.2.1 i.val
    (by rw [K8N4_exceptions.1]; exact i.isLt) [])) (K8N4_rejected i)

theorem K8N4_walls_ae (c : Fin K8N4Chambers.length) :
    ∀ᵐ y : cube 3, ∀ q, plane (fun j =>
      (rowsOf 4 (K8N4Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K8N4_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K8N4_cell
#print axioms K8N4_exceptions
#print axioms K8N4_rejected_ae
#print axioms K8N4_walls_ae

theorem K8N5_exceptions :
    K8N5RejH.length = 43 ∧ K8N5RejH.all (rowsNZ 5) = true ∧
    K8N5Chambers.all (fun c => rowsNZ 5 c.H) = true := by decide +kernel

theorem K8N5_rejected_ae (i : Fin 43) :
    ∀ᵐ y : cube 4, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 5 (K8N5RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K8N5_exceptions.2.1 i.val
    (by rw [K8N5_exceptions.1]; exact i.isLt) [])) (K8N5_rejected i)

theorem K8N5_walls_ae (c : Fin K8N5Chambers.length) :
    ∀ᵐ y : cube 4, ∀ q, plane (fun j =>
      (rowsOf 5 (K8N5Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K8N5_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K8N5_cell
#print axioms K8N5_exceptions
#print axioms K8N5_rejected_ae
#print axioms K8N5_walls_ae

theorem K8N6_exceptions :
    K8N6RejH.length = 4 ∧ K8N6RejH.all (rowsNZ 6) = true ∧
    K8N6Chambers.all (fun c => rowsNZ 6 c.H) = true := by decide +kernel

theorem K8N6_rejected_ae (i : Fin 4) :
    ∀ᵐ y : cube 5, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 6 (K8N6RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K8N6_exceptions.2.1 i.val
    (by rw [K8N6_exceptions.1]; exact i.isLt) [])) (K8N6_rejected i)

theorem K8N6_walls_ae (c : Fin K8N6Chambers.length) :
    ∀ᵐ y : cube 5, ∀ q, plane (fun j =>
      (rowsOf 6 (K8N6Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K8N6_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K8N6_cell
#print axioms K8N6_exceptions
#print axioms K8N6_rejected_ae
#print axioms K8N6_walls_ae

theorem K9N3_exceptions :
    K9N3RejH.length = 15 ∧ K9N3RejH.all (rowsNZ 3) = true ∧
    K9N3Chambers.all (fun c => rowsNZ 3 c.H) = true := by decide +kernel

theorem K9N3_rejected_ae (i : Fin 15) :
    ∀ᵐ y : cube 2, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 3 (K9N3RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K9N3_exceptions.2.1 i.val
    (by rw [K9N3_exceptions.1]; exact i.isLt) [])) (K9N3_rejected i)

theorem K9N3_walls_ae (c : Fin K9N3Chambers.length) :
    ∀ᵐ y : cube 2, ∀ q, plane (fun j =>
      (rowsOf 3 (K9N3Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K9N3_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K9N3_cell
#print axioms K9N3_exceptions
#print axioms K9N3_rejected_ae
#print axioms K9N3_walls_ae

theorem K9N4_exceptions :
    K9N4RejH.length = 29 ∧ K9N4RejH.all (rowsNZ 4) = true ∧
    K9N4Chambers.all (fun c => rowsNZ 4 c.H) = true := by decide +kernel

theorem K9N4_rejected_ae (i : Fin 29) :
    ∀ᵐ y : cube 3, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 4 (K9N4RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K9N4_exceptions.2.1 i.val
    (by rw [K9N4_exceptions.1]; exact i.isLt) [])) (K9N4_rejected i)

theorem K9N4_walls_ae (c : Fin K9N4Chambers.length) :
    ∀ᵐ y : cube 3, ∀ q, plane (fun j =>
      (rowsOf 4 (K9N4Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K9N4_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K9N4_cell
#print axioms K9N4_exceptions
#print axioms K9N4_rejected_ae
#print axioms K9N4_walls_ae

theorem K9N5_exceptions :
    K9N5RejH.length = 43 ∧ K9N5RejH.all (rowsNZ 5) = true ∧
    K9N5Chambers.all (fun c => rowsNZ 5 c.H) = true := by decide +kernel

theorem K9N5_rejected_ae (i : Fin 43) :
    ∀ᵐ y : cube 4, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 5 (K9N5RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K9N5_exceptions.2.1 i.val
    (by rw [K9N5_exceptions.1]; exact i.isLt) [])) (K9N5_rejected i)

theorem K9N5_walls_ae (c : Fin K9N5Chambers.length) :
    ∀ᵐ y : cube 4, ∀ q, plane (fun j =>
      (rowsOf 5 (K9N5Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K9N5_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K9N5_cell
#print axioms K9N5_exceptions
#print axioms K9N5_rejected_ae
#print axioms K9N5_walls_ae

theorem K9N6_exceptions :
    K9N6RejH.length = 4 ∧ K9N6RejH.all (rowsNZ 6) = true ∧
    K9N6Chambers.all (fun c => rowsNZ 6 c.H) = true := by decide +kernel

theorem K9N6_rejected_ae (i : Fin 4) :
    ∀ᵐ y : cube 5, (∀ j, 0 ≤ finish y j) →
      ¬ weakRoom (wallsOf (rowsOf 6 (K9N6RejH.getD i.val []))) (finish y) :=
  leaf_ae_strict _ (rowsNZ_true (atIndex K9N6_exceptions.2.1 i.val
    (by rw [K9N6_exceptions.1]; exact i.isLt) [])) (K9N6_rejected i)

theorem K9N6_walls_ae (c : Fin K9N6Chambers.length) :
    ∀ᵐ y : cube 5, ∀ q, plane (fun j =>
      (rowsOf 6 (K9N6Chambers.getD c.val ⟨[], []⟩).H q j : ℝ)) (finish y) ≠ 0 :=
  walls_null _ (rowsNZ_true (atIndex K9N6_exceptions.2.2 c.val c.isLt ⟨[], []⟩))

#print axioms K9N6_cell
#print axioms K9N6_exceptions
#print axioms K9N6_rejected_ae
#print axioms K9N6_walls_ae
end
end PrimeGap37.ExtE

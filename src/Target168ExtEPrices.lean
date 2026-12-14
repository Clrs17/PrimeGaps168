import Target168ExtESmall
import Target168ExtEMedium
import Target168ExtEUpper
import Target168ExtEEdge
import Target168ExtEHefty
import Target168ExtENorth
import Target168ExtESouth
import Target168ExtEWest
import Target168ExtEK10N3
import Target168ExtEK10N4
import Target168ExtEK10N5
import Target168ExtEK10N6
import Target168ExtEK11N3
import Target168ExtEK11N4

/-! Package E, downstream interface `GlueCells`.

target168_gateaudit_price.md §15-16 for the 54 (k,N) groups that keep at least
one chamber.  For every chamber the certificate module already proves the
almost-everywhere strict-room coverage by the top simplices of that chamber
(`<tag>_cover`).  This module adds the price side of the same statement, with
the original analytic inputs of §5 kept as explicit hypotheses: the tracking
set D of the chamber, the `tracks` data of every top simplex of that chamber,
and the `Chopped` cost B of every top simplex of that chamber.  The right hand
side is the original sum `∑ b, jac v_b * (normVol n * B b)`; nothing is
replaced by a surrogate.

`glue_total` is the group level form: if the measurable pieces E c cover D
almost everywhere and each piece lies in the strict room of chamber c, then
the sheet of D is bounded by the sum over all chambers and all their top
simplices.  The partition of D into the pieces E is the label tree, which is
not part of this package. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtE
open PrimeGap37.GateAuditSpectrum
noncomputable section
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

/-! ### (k,N) = (6,3), 4 chambers -/

theorem K6N3_starts : allFin K6N3Chambers.length
    (fun c => decide (0 < (K6N3Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K6N3_start (c : Fin K6N3Chambers.length) : Fin (K6N3Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K6N3_starts c)⟩

theorem K6N3_covered (c : Fin K6N3Chambers.length) :
    ∀ᵐ z : cube 2, openRoom (wallsOf (rowsOf 3 (K6N3Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K6N3Chambers.getD c.val ⟨[], []⟩) (K6N3_cell c) b).v) :=
  K6N3_cover c (K6N3_start c)

#print axioms K6N3_starts
#print axioms K6N3_covered
#print axioms K6N3_cell

theorem K6N3_glue (c : Fin K6N3Chambers.length)
    (a : Fin (K6N3Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 2)} (hD : MeasurableSet D) (hi : FiniteKK 6 2)
    (hc : ∀ᵐ y : cube 2, y ∈ D → densityKK 6 y ≠ 0 →
      openRoom (wallsOf (rowsOf 3 (K6N3Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K6N3Chambers.getD c.val ⟨[], []⟩).cells.length → cube 3)
    (B : Fin (K6N3Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 6 D (cellOf (K6N3Chambers.getD c.val ⟨[], []⟩) (K6N3_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K6N3Chambers.getD c.val ⟨[], []⟩) (K6N3_cell c) b).v (hh b) (B b)) :
    sheet 6 D ≤ ∑ b, jac (cellOf (K6N3Chambers.getD c.val ⟨[], []⟩) (K6N3_cell c) b).v *
      (normVol 2 * B b) :=
  chamber_sheet (k := 6) (n := 2) (by decide) (K6N3Chambers.getD c.val ⟨[], []⟩) (K6N3_cell c) a hD hi hc hh B htr hp

#print axioms K6N3_glue

theorem K6N3_glue_total {D : Set (cube 2)} (hD : MeasurableSet D)
    (hi : FiniteKK 6 2)
    (E : Fin K6N3Chambers.length → Set (cube 2)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 2, y ∈ D → densityKK 6 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 2, y ∈ E c → densityKK 6 y ≠ 0 →
      openRoom (wallsOf (rowsOf 3 (K6N3Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K6N3Chambers.getD c.val ⟨[], []⟩).cells.length → cube 3)
    (B : ∀ c, Fin (K6N3Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 6 (E c) (cellOf (K6N3Chambers.getD c.val ⟨[], []⟩) (K6N3_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K6N3Chambers.getD c.val ⟨[], []⟩) (K6N3_cell c) b).v (hh c b) (B c b)) :
    sheet 6 D ≤ ∑ c, ∑ b, jac (cellOf (K6N3Chambers.getD c.val ⟨[], []⟩) (K6N3_cell c) b).v *
      (normVol 2 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 6) (n := 2) (by decide) (K6N3Chambers.getD c.val ⟨[], []⟩) (K6N3_cell c) (K6N3_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K6N3_glue_total

/-! ### (k,N) = (6,4), 5 chambers -/

theorem K6N4_starts : allFin K6N4Chambers.length
    (fun c => decide (0 < (K6N4Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K6N4_start (c : Fin K6N4Chambers.length) : Fin (K6N4Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K6N4_starts c)⟩

theorem K6N4_covered (c : Fin K6N4Chambers.length) :
    ∀ᵐ z : cube 3, openRoom (wallsOf (rowsOf 4 (K6N4Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K6N4Chambers.getD c.val ⟨[], []⟩) (K6N4_cell c) b).v) :=
  K6N4_cover c (K6N4_start c)

#print axioms K6N4_starts
#print axioms K6N4_covered
#print axioms K6N4_cell

theorem K6N4_glue (c : Fin K6N4Chambers.length)
    (a : Fin (K6N4Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 3)} (hD : MeasurableSet D) (hi : FiniteKK 6 3)
    (hc : ∀ᵐ y : cube 3, y ∈ D → densityKK 6 y ≠ 0 →
      openRoom (wallsOf (rowsOf 4 (K6N4Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K6N4Chambers.getD c.val ⟨[], []⟩).cells.length → cube 4)
    (B : Fin (K6N4Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 6 D (cellOf (K6N4Chambers.getD c.val ⟨[], []⟩) (K6N4_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K6N4Chambers.getD c.val ⟨[], []⟩) (K6N4_cell c) b).v (hh b) (B b)) :
    sheet 6 D ≤ ∑ b, jac (cellOf (K6N4Chambers.getD c.val ⟨[], []⟩) (K6N4_cell c) b).v *
      (normVol 3 * B b) :=
  chamber_sheet (k := 6) (n := 3) (by decide) (K6N4Chambers.getD c.val ⟨[], []⟩) (K6N4_cell c) a hD hi hc hh B htr hp

#print axioms K6N4_glue

theorem K6N4_glue_total {D : Set (cube 3)} (hD : MeasurableSet D)
    (hi : FiniteKK 6 3)
    (E : Fin K6N4Chambers.length → Set (cube 3)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 3, y ∈ D → densityKK 6 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 3, y ∈ E c → densityKK 6 y ≠ 0 →
      openRoom (wallsOf (rowsOf 4 (K6N4Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K6N4Chambers.getD c.val ⟨[], []⟩).cells.length → cube 4)
    (B : ∀ c, Fin (K6N4Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 6 (E c) (cellOf (K6N4Chambers.getD c.val ⟨[], []⟩) (K6N4_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K6N4Chambers.getD c.val ⟨[], []⟩) (K6N4_cell c) b).v (hh c b) (B c b)) :
    sheet 6 D ≤ ∑ c, ∑ b, jac (cellOf (K6N4Chambers.getD c.val ⟨[], []⟩) (K6N4_cell c) b).v *
      (normVol 3 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 6) (n := 3) (by decide) (K6N4Chambers.getD c.val ⟨[], []⟩) (K6N4_cell c) (K6N4_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K6N4_glue_total

/-! ### (k,N) = (6,5), 6 chambers -/

theorem K6N5_starts : allFin K6N5Chambers.length
    (fun c => decide (0 < (K6N5Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K6N5_start (c : Fin K6N5Chambers.length) : Fin (K6N5Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K6N5_starts c)⟩

theorem K6N5_covered (c : Fin K6N5Chambers.length) :
    ∀ᵐ z : cube 4, openRoom (wallsOf (rowsOf 5 (K6N5Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K6N5Chambers.getD c.val ⟨[], []⟩) (K6N5_cell c) b).v) :=
  K6N5_cover c (K6N5_start c)

#print axioms K6N5_starts
#print axioms K6N5_covered
#print axioms K6N5_cell

theorem K6N5_glue (c : Fin K6N5Chambers.length)
    (a : Fin (K6N5Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 4)} (hD : MeasurableSet D) (hi : FiniteKK 6 4)
    (hc : ∀ᵐ y : cube 4, y ∈ D → densityKK 6 y ≠ 0 →
      openRoom (wallsOf (rowsOf 5 (K6N5Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K6N5Chambers.getD c.val ⟨[], []⟩).cells.length → cube 5)
    (B : Fin (K6N5Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 6 D (cellOf (K6N5Chambers.getD c.val ⟨[], []⟩) (K6N5_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K6N5Chambers.getD c.val ⟨[], []⟩) (K6N5_cell c) b).v (hh b) (B b)) :
    sheet 6 D ≤ ∑ b, jac (cellOf (K6N5Chambers.getD c.val ⟨[], []⟩) (K6N5_cell c) b).v *
      (normVol 4 * B b) :=
  chamber_sheet (k := 6) (n := 4) (by decide) (K6N5Chambers.getD c.val ⟨[], []⟩) (K6N5_cell c) a hD hi hc hh B htr hp

#print axioms K6N5_glue

theorem K6N5_glue_total {D : Set (cube 4)} (hD : MeasurableSet D)
    (hi : FiniteKK 6 4)
    (E : Fin K6N5Chambers.length → Set (cube 4)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 4, y ∈ D → densityKK 6 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 4, y ∈ E c → densityKK 6 y ≠ 0 →
      openRoom (wallsOf (rowsOf 5 (K6N5Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K6N5Chambers.getD c.val ⟨[], []⟩).cells.length → cube 5)
    (B : ∀ c, Fin (K6N5Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 6 (E c) (cellOf (K6N5Chambers.getD c.val ⟨[], []⟩) (K6N5_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K6N5Chambers.getD c.val ⟨[], []⟩) (K6N5_cell c) b).v (hh c b) (B c b)) :
    sheet 6 D ≤ ∑ c, ∑ b, jac (cellOf (K6N5Chambers.getD c.val ⟨[], []⟩) (K6N5_cell c) b).v *
      (normVol 4 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 6) (n := 4) (by decide) (K6N5Chambers.getD c.val ⟨[], []⟩) (K6N5_cell c) (K6N5_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K6N5_glue_total

/-! ### (k,N) = (7,3), 4 chambers -/

theorem K7N3_starts : allFin K7N3Chambers.length
    (fun c => decide (0 < (K7N3Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K7N3_start (c : Fin K7N3Chambers.length) : Fin (K7N3Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K7N3_starts c)⟩

theorem K7N3_covered (c : Fin K7N3Chambers.length) :
    ∀ᵐ z : cube 2, openRoom (wallsOf (rowsOf 3 (K7N3Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K7N3Chambers.getD c.val ⟨[], []⟩) (K7N3_cell c) b).v) :=
  K7N3_cover c (K7N3_start c)

#print axioms K7N3_starts
#print axioms K7N3_covered
#print axioms K7N3_cell

theorem K7N3_glue (c : Fin K7N3Chambers.length)
    (a : Fin (K7N3Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 2)} (hD : MeasurableSet D) (hi : FiniteKK 7 2)
    (hc : ∀ᵐ y : cube 2, y ∈ D → densityKK 7 y ≠ 0 →
      openRoom (wallsOf (rowsOf 3 (K7N3Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K7N3Chambers.getD c.val ⟨[], []⟩).cells.length → cube 3)
    (B : Fin (K7N3Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 7 D (cellOf (K7N3Chambers.getD c.val ⟨[], []⟩) (K7N3_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K7N3Chambers.getD c.val ⟨[], []⟩) (K7N3_cell c) b).v (hh b) (B b)) :
    sheet 7 D ≤ ∑ b, jac (cellOf (K7N3Chambers.getD c.val ⟨[], []⟩) (K7N3_cell c) b).v *
      (normVol 2 * B b) :=
  chamber_sheet (k := 7) (n := 2) (by decide) (K7N3Chambers.getD c.val ⟨[], []⟩) (K7N3_cell c) a hD hi hc hh B htr hp

#print axioms K7N3_glue

theorem K7N3_glue_total {D : Set (cube 2)} (hD : MeasurableSet D)
    (hi : FiniteKK 7 2)
    (E : Fin K7N3Chambers.length → Set (cube 2)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 2, y ∈ D → densityKK 7 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 2, y ∈ E c → densityKK 7 y ≠ 0 →
      openRoom (wallsOf (rowsOf 3 (K7N3Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K7N3Chambers.getD c.val ⟨[], []⟩).cells.length → cube 3)
    (B : ∀ c, Fin (K7N3Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 7 (E c) (cellOf (K7N3Chambers.getD c.val ⟨[], []⟩) (K7N3_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K7N3Chambers.getD c.val ⟨[], []⟩) (K7N3_cell c) b).v (hh c b) (B c b)) :
    sheet 7 D ≤ ∑ c, ∑ b, jac (cellOf (K7N3Chambers.getD c.val ⟨[], []⟩) (K7N3_cell c) b).v *
      (normVol 2 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 7) (n := 2) (by decide) (K7N3Chambers.getD c.val ⟨[], []⟩) (K7N3_cell c) (K7N3_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K7N3_glue_total

/-! ### (k,N) = (7,4), 5 chambers -/

theorem K7N4_starts : allFin K7N4Chambers.length
    (fun c => decide (0 < (K7N4Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K7N4_start (c : Fin K7N4Chambers.length) : Fin (K7N4Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K7N4_starts c)⟩

theorem K7N4_covered (c : Fin K7N4Chambers.length) :
    ∀ᵐ z : cube 3, openRoom (wallsOf (rowsOf 4 (K7N4Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K7N4Chambers.getD c.val ⟨[], []⟩) (K7N4_cell c) b).v) :=
  K7N4_cover c (K7N4_start c)

#print axioms K7N4_starts
#print axioms K7N4_covered
#print axioms K7N4_cell

theorem K7N4_glue (c : Fin K7N4Chambers.length)
    (a : Fin (K7N4Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 3)} (hD : MeasurableSet D) (hi : FiniteKK 7 3)
    (hc : ∀ᵐ y : cube 3, y ∈ D → densityKK 7 y ≠ 0 →
      openRoom (wallsOf (rowsOf 4 (K7N4Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K7N4Chambers.getD c.val ⟨[], []⟩).cells.length → cube 4)
    (B : Fin (K7N4Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 7 D (cellOf (K7N4Chambers.getD c.val ⟨[], []⟩) (K7N4_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K7N4Chambers.getD c.val ⟨[], []⟩) (K7N4_cell c) b).v (hh b) (B b)) :
    sheet 7 D ≤ ∑ b, jac (cellOf (K7N4Chambers.getD c.val ⟨[], []⟩) (K7N4_cell c) b).v *
      (normVol 3 * B b) :=
  chamber_sheet (k := 7) (n := 3) (by decide) (K7N4Chambers.getD c.val ⟨[], []⟩) (K7N4_cell c) a hD hi hc hh B htr hp

#print axioms K7N4_glue

theorem K7N4_glue_total {D : Set (cube 3)} (hD : MeasurableSet D)
    (hi : FiniteKK 7 3)
    (E : Fin K7N4Chambers.length → Set (cube 3)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 3, y ∈ D → densityKK 7 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 3, y ∈ E c → densityKK 7 y ≠ 0 →
      openRoom (wallsOf (rowsOf 4 (K7N4Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K7N4Chambers.getD c.val ⟨[], []⟩).cells.length → cube 4)
    (B : ∀ c, Fin (K7N4Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 7 (E c) (cellOf (K7N4Chambers.getD c.val ⟨[], []⟩) (K7N4_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K7N4Chambers.getD c.val ⟨[], []⟩) (K7N4_cell c) b).v (hh c b) (B c b)) :
    sheet 7 D ≤ ∑ c, ∑ b, jac (cellOf (K7N4Chambers.getD c.val ⟨[], []⟩) (K7N4_cell c) b).v *
      (normVol 3 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 7) (n := 3) (by decide) (K7N4Chambers.getD c.val ⟨[], []⟩) (K7N4_cell c) (K7N4_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K7N4_glue_total

/-! ### (k,N) = (7,5), 6 chambers -/

theorem K7N5_starts : allFin K7N5Chambers.length
    (fun c => decide (0 < (K7N5Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K7N5_start (c : Fin K7N5Chambers.length) : Fin (K7N5Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K7N5_starts c)⟩

theorem K7N5_covered (c : Fin K7N5Chambers.length) :
    ∀ᵐ z : cube 4, openRoom (wallsOf (rowsOf 5 (K7N5Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K7N5Chambers.getD c.val ⟨[], []⟩) (K7N5_cell c) b).v) :=
  K7N5_cover c (K7N5_start c)

#print axioms K7N5_starts
#print axioms K7N5_covered
#print axioms K7N5_cell

theorem K7N5_glue (c : Fin K7N5Chambers.length)
    (a : Fin (K7N5Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 4)} (hD : MeasurableSet D) (hi : FiniteKK 7 4)
    (hc : ∀ᵐ y : cube 4, y ∈ D → densityKK 7 y ≠ 0 →
      openRoom (wallsOf (rowsOf 5 (K7N5Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K7N5Chambers.getD c.val ⟨[], []⟩).cells.length → cube 5)
    (B : Fin (K7N5Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 7 D (cellOf (K7N5Chambers.getD c.val ⟨[], []⟩) (K7N5_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K7N5Chambers.getD c.val ⟨[], []⟩) (K7N5_cell c) b).v (hh b) (B b)) :
    sheet 7 D ≤ ∑ b, jac (cellOf (K7N5Chambers.getD c.val ⟨[], []⟩) (K7N5_cell c) b).v *
      (normVol 4 * B b) :=
  chamber_sheet (k := 7) (n := 4) (by decide) (K7N5Chambers.getD c.val ⟨[], []⟩) (K7N5_cell c) a hD hi hc hh B htr hp

#print axioms K7N5_glue

theorem K7N5_glue_total {D : Set (cube 4)} (hD : MeasurableSet D)
    (hi : FiniteKK 7 4)
    (E : Fin K7N5Chambers.length → Set (cube 4)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 4, y ∈ D → densityKK 7 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 4, y ∈ E c → densityKK 7 y ≠ 0 →
      openRoom (wallsOf (rowsOf 5 (K7N5Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K7N5Chambers.getD c.val ⟨[], []⟩).cells.length → cube 5)
    (B : ∀ c, Fin (K7N5Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 7 (E c) (cellOf (K7N5Chambers.getD c.val ⟨[], []⟩) (K7N5_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K7N5Chambers.getD c.val ⟨[], []⟩) (K7N5_cell c) b).v (hh c b) (B c b)) :
    sheet 7 D ≤ ∑ c, ∑ b, jac (cellOf (K7N5Chambers.getD c.val ⟨[], []⟩) (K7N5_cell c) b).v *
      (normVol 4 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 7) (n := 4) (by decide) (K7N5Chambers.getD c.val ⟨[], []⟩) (K7N5_cell c) (K7N5_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K7N5_glue_total

/-! ### (k,N) = (8,3), 4 chambers -/

theorem K8N3_starts : allFin K8N3Chambers.length
    (fun c => decide (0 < (K8N3Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K8N3_start (c : Fin K8N3Chambers.length) : Fin (K8N3Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K8N3_starts c)⟩

theorem K8N3_covered (c : Fin K8N3Chambers.length) :
    ∀ᵐ z : cube 2, openRoom (wallsOf (rowsOf 3 (K8N3Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K8N3Chambers.getD c.val ⟨[], []⟩) (K8N3_cell c) b).v) :=
  K8N3_cover c (K8N3_start c)

#print axioms K8N3_starts
#print axioms K8N3_covered
#print axioms K8N3_cell

theorem K8N3_glue (c : Fin K8N3Chambers.length)
    (a : Fin (K8N3Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 2)} (hD : MeasurableSet D) (hi : FiniteKK 8 2)
    (hc : ∀ᵐ y : cube 2, y ∈ D → densityKK 8 y ≠ 0 →
      openRoom (wallsOf (rowsOf 3 (K8N3Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K8N3Chambers.getD c.val ⟨[], []⟩).cells.length → cube 3)
    (B : Fin (K8N3Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 8 D (cellOf (K8N3Chambers.getD c.val ⟨[], []⟩) (K8N3_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K8N3Chambers.getD c.val ⟨[], []⟩) (K8N3_cell c) b).v (hh b) (B b)) :
    sheet 8 D ≤ ∑ b, jac (cellOf (K8N3Chambers.getD c.val ⟨[], []⟩) (K8N3_cell c) b).v *
      (normVol 2 * B b) :=
  chamber_sheet (k := 8) (n := 2) (by decide) (K8N3Chambers.getD c.val ⟨[], []⟩) (K8N3_cell c) a hD hi hc hh B htr hp

#print axioms K8N3_glue

theorem K8N3_glue_total {D : Set (cube 2)} (hD : MeasurableSet D)
    (hi : FiniteKK 8 2)
    (E : Fin K8N3Chambers.length → Set (cube 2)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 2, y ∈ D → densityKK 8 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 2, y ∈ E c → densityKK 8 y ≠ 0 →
      openRoom (wallsOf (rowsOf 3 (K8N3Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K8N3Chambers.getD c.val ⟨[], []⟩).cells.length → cube 3)
    (B : ∀ c, Fin (K8N3Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 8 (E c) (cellOf (K8N3Chambers.getD c.val ⟨[], []⟩) (K8N3_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K8N3Chambers.getD c.val ⟨[], []⟩) (K8N3_cell c) b).v (hh c b) (B c b)) :
    sheet 8 D ≤ ∑ c, ∑ b, jac (cellOf (K8N3Chambers.getD c.val ⟨[], []⟩) (K8N3_cell c) b).v *
      (normVol 2 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 8) (n := 2) (by decide) (K8N3Chambers.getD c.val ⟨[], []⟩) (K8N3_cell c) (K8N3_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K8N3_glue_total

/-! ### (k,N) = (8,4), 5 chambers -/

theorem K8N4_starts : allFin K8N4Chambers.length
    (fun c => decide (0 < (K8N4Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K8N4_start (c : Fin K8N4Chambers.length) : Fin (K8N4Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K8N4_starts c)⟩

theorem K8N4_covered (c : Fin K8N4Chambers.length) :
    ∀ᵐ z : cube 3, openRoom (wallsOf (rowsOf 4 (K8N4Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K8N4Chambers.getD c.val ⟨[], []⟩) (K8N4_cell c) b).v) :=
  K8N4_cover c (K8N4_start c)

#print axioms K8N4_starts
#print axioms K8N4_covered
#print axioms K8N4_cell

theorem K8N4_glue (c : Fin K8N4Chambers.length)
    (a : Fin (K8N4Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 3)} (hD : MeasurableSet D) (hi : FiniteKK 8 3)
    (hc : ∀ᵐ y : cube 3, y ∈ D → densityKK 8 y ≠ 0 →
      openRoom (wallsOf (rowsOf 4 (K8N4Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K8N4Chambers.getD c.val ⟨[], []⟩).cells.length → cube 4)
    (B : Fin (K8N4Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 8 D (cellOf (K8N4Chambers.getD c.val ⟨[], []⟩) (K8N4_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K8N4Chambers.getD c.val ⟨[], []⟩) (K8N4_cell c) b).v (hh b) (B b)) :
    sheet 8 D ≤ ∑ b, jac (cellOf (K8N4Chambers.getD c.val ⟨[], []⟩) (K8N4_cell c) b).v *
      (normVol 3 * B b) :=
  chamber_sheet (k := 8) (n := 3) (by decide) (K8N4Chambers.getD c.val ⟨[], []⟩) (K8N4_cell c) a hD hi hc hh B htr hp

#print axioms K8N4_glue

theorem K8N4_glue_total {D : Set (cube 3)} (hD : MeasurableSet D)
    (hi : FiniteKK 8 3)
    (E : Fin K8N4Chambers.length → Set (cube 3)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 3, y ∈ D → densityKK 8 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 3, y ∈ E c → densityKK 8 y ≠ 0 →
      openRoom (wallsOf (rowsOf 4 (K8N4Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K8N4Chambers.getD c.val ⟨[], []⟩).cells.length → cube 4)
    (B : ∀ c, Fin (K8N4Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 8 (E c) (cellOf (K8N4Chambers.getD c.val ⟨[], []⟩) (K8N4_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K8N4Chambers.getD c.val ⟨[], []⟩) (K8N4_cell c) b).v (hh c b) (B c b)) :
    sheet 8 D ≤ ∑ c, ∑ b, jac (cellOf (K8N4Chambers.getD c.val ⟨[], []⟩) (K8N4_cell c) b).v *
      (normVol 3 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 8) (n := 3) (by decide) (K8N4Chambers.getD c.val ⟨[], []⟩) (K8N4_cell c) (K8N4_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K8N4_glue_total

/-! ### (k,N) = (8,5), 6 chambers -/

theorem K8N5_starts : allFin K8N5Chambers.length
    (fun c => decide (0 < (K8N5Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K8N5_start (c : Fin K8N5Chambers.length) : Fin (K8N5Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K8N5_starts c)⟩

theorem K8N5_covered (c : Fin K8N5Chambers.length) :
    ∀ᵐ z : cube 4, openRoom (wallsOf (rowsOf 5 (K8N5Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K8N5Chambers.getD c.val ⟨[], []⟩) (K8N5_cell c) b).v) :=
  K8N5_cover c (K8N5_start c)

#print axioms K8N5_starts
#print axioms K8N5_covered
#print axioms K8N5_cell

theorem K8N5_glue (c : Fin K8N5Chambers.length)
    (a : Fin (K8N5Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 4)} (hD : MeasurableSet D) (hi : FiniteKK 8 4)
    (hc : ∀ᵐ y : cube 4, y ∈ D → densityKK 8 y ≠ 0 →
      openRoom (wallsOf (rowsOf 5 (K8N5Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K8N5Chambers.getD c.val ⟨[], []⟩).cells.length → cube 5)
    (B : Fin (K8N5Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 8 D (cellOf (K8N5Chambers.getD c.val ⟨[], []⟩) (K8N5_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K8N5Chambers.getD c.val ⟨[], []⟩) (K8N5_cell c) b).v (hh b) (B b)) :
    sheet 8 D ≤ ∑ b, jac (cellOf (K8N5Chambers.getD c.val ⟨[], []⟩) (K8N5_cell c) b).v *
      (normVol 4 * B b) :=
  chamber_sheet (k := 8) (n := 4) (by decide) (K8N5Chambers.getD c.val ⟨[], []⟩) (K8N5_cell c) a hD hi hc hh B htr hp

#print axioms K8N5_glue

theorem K8N5_glue_total {D : Set (cube 4)} (hD : MeasurableSet D)
    (hi : FiniteKK 8 4)
    (E : Fin K8N5Chambers.length → Set (cube 4)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 4, y ∈ D → densityKK 8 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 4, y ∈ E c → densityKK 8 y ≠ 0 →
      openRoom (wallsOf (rowsOf 5 (K8N5Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K8N5Chambers.getD c.val ⟨[], []⟩).cells.length → cube 5)
    (B : ∀ c, Fin (K8N5Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 8 (E c) (cellOf (K8N5Chambers.getD c.val ⟨[], []⟩) (K8N5_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K8N5Chambers.getD c.val ⟨[], []⟩) (K8N5_cell c) b).v (hh c b) (B c b)) :
    sheet 8 D ≤ ∑ c, ∑ b, jac (cellOf (K8N5Chambers.getD c.val ⟨[], []⟩) (K8N5_cell c) b).v *
      (normVol 4 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 8) (n := 4) (by decide) (K8N5Chambers.getD c.val ⟨[], []⟩) (K8N5_cell c) (K8N5_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K8N5_glue_total

/-! ### (k,N) = (9,3), 4 chambers -/

theorem K9N3_starts : allFin K9N3Chambers.length
    (fun c => decide (0 < (K9N3Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K9N3_start (c : Fin K9N3Chambers.length) : Fin (K9N3Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K9N3_starts c)⟩

theorem K9N3_covered (c : Fin K9N3Chambers.length) :
    ∀ᵐ z : cube 2, openRoom (wallsOf (rowsOf 3 (K9N3Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K9N3Chambers.getD c.val ⟨[], []⟩) (K9N3_cell c) b).v) :=
  K9N3_cover c (K9N3_start c)

#print axioms K9N3_starts
#print axioms K9N3_covered
#print axioms K9N3_cell

theorem K9N3_glue (c : Fin K9N3Chambers.length)
    (a : Fin (K9N3Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 2)} (hD : MeasurableSet D) (hi : FiniteKK 9 2)
    (hc : ∀ᵐ y : cube 2, y ∈ D → densityKK 9 y ≠ 0 →
      openRoom (wallsOf (rowsOf 3 (K9N3Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K9N3Chambers.getD c.val ⟨[], []⟩).cells.length → cube 3)
    (B : Fin (K9N3Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 9 D (cellOf (K9N3Chambers.getD c.val ⟨[], []⟩) (K9N3_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K9N3Chambers.getD c.val ⟨[], []⟩) (K9N3_cell c) b).v (hh b) (B b)) :
    sheet 9 D ≤ ∑ b, jac (cellOf (K9N3Chambers.getD c.val ⟨[], []⟩) (K9N3_cell c) b).v *
      (normVol 2 * B b) :=
  chamber_sheet (k := 9) (n := 2) (by decide) (K9N3Chambers.getD c.val ⟨[], []⟩) (K9N3_cell c) a hD hi hc hh B htr hp

#print axioms K9N3_glue

theorem K9N3_glue_total {D : Set (cube 2)} (hD : MeasurableSet D)
    (hi : FiniteKK 9 2)
    (E : Fin K9N3Chambers.length → Set (cube 2)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 2, y ∈ D → densityKK 9 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 2, y ∈ E c → densityKK 9 y ≠ 0 →
      openRoom (wallsOf (rowsOf 3 (K9N3Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K9N3Chambers.getD c.val ⟨[], []⟩).cells.length → cube 3)
    (B : ∀ c, Fin (K9N3Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 9 (E c) (cellOf (K9N3Chambers.getD c.val ⟨[], []⟩) (K9N3_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K9N3Chambers.getD c.val ⟨[], []⟩) (K9N3_cell c) b).v (hh c b) (B c b)) :
    sheet 9 D ≤ ∑ c, ∑ b, jac (cellOf (K9N3Chambers.getD c.val ⟨[], []⟩) (K9N3_cell c) b).v *
      (normVol 2 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 9) (n := 2) (by decide) (K9N3Chambers.getD c.val ⟨[], []⟩) (K9N3_cell c) (K9N3_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K9N3_glue_total

/-! ### (k,N) = (9,4), 5 chambers -/

theorem K9N4_starts : allFin K9N4Chambers.length
    (fun c => decide (0 < (K9N4Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K9N4_start (c : Fin K9N4Chambers.length) : Fin (K9N4Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K9N4_starts c)⟩

theorem K9N4_covered (c : Fin K9N4Chambers.length) :
    ∀ᵐ z : cube 3, openRoom (wallsOf (rowsOf 4 (K9N4Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K9N4Chambers.getD c.val ⟨[], []⟩) (K9N4_cell c) b).v) :=
  K9N4_cover c (K9N4_start c)

#print axioms K9N4_starts
#print axioms K9N4_covered
#print axioms K9N4_cell

theorem K9N4_glue (c : Fin K9N4Chambers.length)
    (a : Fin (K9N4Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 3)} (hD : MeasurableSet D) (hi : FiniteKK 9 3)
    (hc : ∀ᵐ y : cube 3, y ∈ D → densityKK 9 y ≠ 0 →
      openRoom (wallsOf (rowsOf 4 (K9N4Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K9N4Chambers.getD c.val ⟨[], []⟩).cells.length → cube 4)
    (B : Fin (K9N4Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 9 D (cellOf (K9N4Chambers.getD c.val ⟨[], []⟩) (K9N4_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K9N4Chambers.getD c.val ⟨[], []⟩) (K9N4_cell c) b).v (hh b) (B b)) :
    sheet 9 D ≤ ∑ b, jac (cellOf (K9N4Chambers.getD c.val ⟨[], []⟩) (K9N4_cell c) b).v *
      (normVol 3 * B b) :=
  chamber_sheet (k := 9) (n := 3) (by decide) (K9N4Chambers.getD c.val ⟨[], []⟩) (K9N4_cell c) a hD hi hc hh B htr hp

#print axioms K9N4_glue

theorem K9N4_glue_total {D : Set (cube 3)} (hD : MeasurableSet D)
    (hi : FiniteKK 9 3)
    (E : Fin K9N4Chambers.length → Set (cube 3)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 3, y ∈ D → densityKK 9 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 3, y ∈ E c → densityKK 9 y ≠ 0 →
      openRoom (wallsOf (rowsOf 4 (K9N4Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K9N4Chambers.getD c.val ⟨[], []⟩).cells.length → cube 4)
    (B : ∀ c, Fin (K9N4Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 9 (E c) (cellOf (K9N4Chambers.getD c.val ⟨[], []⟩) (K9N4_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K9N4Chambers.getD c.val ⟨[], []⟩) (K9N4_cell c) b).v (hh c b) (B c b)) :
    sheet 9 D ≤ ∑ c, ∑ b, jac (cellOf (K9N4Chambers.getD c.val ⟨[], []⟩) (K9N4_cell c) b).v *
      (normVol 3 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 9) (n := 3) (by decide) (K9N4Chambers.getD c.val ⟨[], []⟩) (K9N4_cell c) (K9N4_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K9N4_glue_total

/-! ### (k,N) = (9,5), 6 chambers -/

theorem K9N5_starts : allFin K9N5Chambers.length
    (fun c => decide (0 < (K9N5Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K9N5_start (c : Fin K9N5Chambers.length) : Fin (K9N5Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K9N5_starts c)⟩

theorem K9N5_covered (c : Fin K9N5Chambers.length) :
    ∀ᵐ z : cube 4, openRoom (wallsOf (rowsOf 5 (K9N5Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K9N5Chambers.getD c.val ⟨[], []⟩) (K9N5_cell c) b).v) :=
  K9N5_cover c (K9N5_start c)

#print axioms K9N5_starts
#print axioms K9N5_covered
#print axioms K9N5_cell

theorem K9N5_glue (c : Fin K9N5Chambers.length)
    (a : Fin (K9N5Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 4)} (hD : MeasurableSet D) (hi : FiniteKK 9 4)
    (hc : ∀ᵐ y : cube 4, y ∈ D → densityKK 9 y ≠ 0 →
      openRoom (wallsOf (rowsOf 5 (K9N5Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K9N5Chambers.getD c.val ⟨[], []⟩).cells.length → cube 5)
    (B : Fin (K9N5Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 9 D (cellOf (K9N5Chambers.getD c.val ⟨[], []⟩) (K9N5_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K9N5Chambers.getD c.val ⟨[], []⟩) (K9N5_cell c) b).v (hh b) (B b)) :
    sheet 9 D ≤ ∑ b, jac (cellOf (K9N5Chambers.getD c.val ⟨[], []⟩) (K9N5_cell c) b).v *
      (normVol 4 * B b) :=
  chamber_sheet (k := 9) (n := 4) (by decide) (K9N5Chambers.getD c.val ⟨[], []⟩) (K9N5_cell c) a hD hi hc hh B htr hp

#print axioms K9N5_glue

theorem K9N5_glue_total {D : Set (cube 4)} (hD : MeasurableSet D)
    (hi : FiniteKK 9 4)
    (E : Fin K9N5Chambers.length → Set (cube 4)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 4, y ∈ D → densityKK 9 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 4, y ∈ E c → densityKK 9 y ≠ 0 →
      openRoom (wallsOf (rowsOf 5 (K9N5Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K9N5Chambers.getD c.val ⟨[], []⟩).cells.length → cube 5)
    (B : ∀ c, Fin (K9N5Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 9 (E c) (cellOf (K9N5Chambers.getD c.val ⟨[], []⟩) (K9N5_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K9N5Chambers.getD c.val ⟨[], []⟩) (K9N5_cell c) b).v (hh c b) (B c b)) :
    sheet 9 D ≤ ∑ c, ∑ b, jac (cellOf (K9N5Chambers.getD c.val ⟨[], []⟩) (K9N5_cell c) b).v *
      (normVol 4 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 9) (n := 4) (by decide) (K9N5Chambers.getD c.val ⟨[], []⟩) (K9N5_cell c) (K9N5_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K9N5_glue_total

/-! ### (k,N) = (10,3), 4 chambers -/

theorem K10N3_starts : allFin K10N3Chambers.length
    (fun c => decide (0 < (K10N3Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K10N3_start (c : Fin K10N3Chambers.length) : Fin (K10N3Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K10N3_starts c)⟩

theorem K10N3_covered (c : Fin K10N3Chambers.length) :
    ∀ᵐ z : cube 2, openRoom (wallsOf (rowsOf 3 (K10N3Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K10N3Chambers.getD c.val ⟨[], []⟩) (K10N3_cell c) b).v) :=
  K10N3_cover c (K10N3_start c)

#print axioms K10N3_starts
#print axioms K10N3_covered
#print axioms K10N3_cell

theorem K10N3_glue (c : Fin K10N3Chambers.length)
    (a : Fin (K10N3Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 2)} (hD : MeasurableSet D) (hi : FiniteKK 10 2)
    (hc : ∀ᵐ y : cube 2, y ∈ D → densityKK 10 y ≠ 0 →
      openRoom (wallsOf (rowsOf 3 (K10N3Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K10N3Chambers.getD c.val ⟨[], []⟩).cells.length → cube 3)
    (B : Fin (K10N3Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 10 D (cellOf (K10N3Chambers.getD c.val ⟨[], []⟩) (K10N3_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K10N3Chambers.getD c.val ⟨[], []⟩) (K10N3_cell c) b).v (hh b) (B b)) :
    sheet 10 D ≤ ∑ b, jac (cellOf (K10N3Chambers.getD c.val ⟨[], []⟩) (K10N3_cell c) b).v *
      (normVol 2 * B b) :=
  chamber_sheet (k := 10) (n := 2) (by decide) (K10N3Chambers.getD c.val ⟨[], []⟩) (K10N3_cell c) a hD hi hc hh B htr hp

#print axioms K10N3_glue

theorem K10N3_glue_total {D : Set (cube 2)} (hD : MeasurableSet D)
    (hi : FiniteKK 10 2)
    (E : Fin K10N3Chambers.length → Set (cube 2)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 2, y ∈ D → densityKK 10 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 2, y ∈ E c → densityKK 10 y ≠ 0 →
      openRoom (wallsOf (rowsOf 3 (K10N3Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K10N3Chambers.getD c.val ⟨[], []⟩).cells.length → cube 3)
    (B : ∀ c, Fin (K10N3Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 10 (E c) (cellOf (K10N3Chambers.getD c.val ⟨[], []⟩) (K10N3_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K10N3Chambers.getD c.val ⟨[], []⟩) (K10N3_cell c) b).v (hh c b) (B c b)) :
    sheet 10 D ≤ ∑ c, ∑ b, jac (cellOf (K10N3Chambers.getD c.val ⟨[], []⟩) (K10N3_cell c) b).v *
      (normVol 2 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 10) (n := 2) (by decide) (K10N3Chambers.getD c.val ⟨[], []⟩) (K10N3_cell c) (K10N3_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K10N3_glue_total

/-! ### (k,N) = (10,4), 11 chambers -/

theorem K10N4_starts : allFin K10N4Chambers.length
    (fun c => decide (0 < (K10N4Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K10N4_start (c : Fin K10N4Chambers.length) : Fin (K10N4Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K10N4_starts c)⟩

theorem K10N4_covered (c : Fin K10N4Chambers.length) :
    ∀ᵐ z : cube 3, openRoom (wallsOf (rowsOf 4 (K10N4Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K10N4Chambers.getD c.val ⟨[], []⟩) (K10N4_cell c) b).v) :=
  K10N4_cover c (K10N4_start c)

#print axioms K10N4_starts
#print axioms K10N4_covered
#print axioms K10N4_cell

theorem K10N4_glue (c : Fin K10N4Chambers.length)
    (a : Fin (K10N4Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 3)} (hD : MeasurableSet D) (hi : FiniteKK 10 3)
    (hc : ∀ᵐ y : cube 3, y ∈ D → densityKK 10 y ≠ 0 →
      openRoom (wallsOf (rowsOf 4 (K10N4Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K10N4Chambers.getD c.val ⟨[], []⟩).cells.length → cube 4)
    (B : Fin (K10N4Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 10 D (cellOf (K10N4Chambers.getD c.val ⟨[], []⟩) (K10N4_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K10N4Chambers.getD c.val ⟨[], []⟩) (K10N4_cell c) b).v (hh b) (B b)) :
    sheet 10 D ≤ ∑ b, jac (cellOf (K10N4Chambers.getD c.val ⟨[], []⟩) (K10N4_cell c) b).v *
      (normVol 3 * B b) :=
  chamber_sheet (k := 10) (n := 3) (by decide) (K10N4Chambers.getD c.val ⟨[], []⟩) (K10N4_cell c) a hD hi hc hh B htr hp

#print axioms K10N4_glue

theorem K10N4_glue_total {D : Set (cube 3)} (hD : MeasurableSet D)
    (hi : FiniteKK 10 3)
    (E : Fin K10N4Chambers.length → Set (cube 3)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 3, y ∈ D → densityKK 10 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 3, y ∈ E c → densityKK 10 y ≠ 0 →
      openRoom (wallsOf (rowsOf 4 (K10N4Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K10N4Chambers.getD c.val ⟨[], []⟩).cells.length → cube 4)
    (B : ∀ c, Fin (K10N4Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 10 (E c) (cellOf (K10N4Chambers.getD c.val ⟨[], []⟩) (K10N4_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K10N4Chambers.getD c.val ⟨[], []⟩) (K10N4_cell c) b).v (hh c b) (B c b)) :
    sheet 10 D ≤ ∑ c, ∑ b, jac (cellOf (K10N4Chambers.getD c.val ⟨[], []⟩) (K10N4_cell c) b).v *
      (normVol 3 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 10) (n := 3) (by decide) (K10N4Chambers.getD c.val ⟨[], []⟩) (K10N4_cell c) (K10N4_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K10N4_glue_total

/-! ### (k,N) = (10,5), 15 chambers -/

theorem K10N5_starts : allFin K10N5Chambers.length
    (fun c => decide (0 < (K10N5Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K10N5_start (c : Fin K10N5Chambers.length) : Fin (K10N5Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K10N5_starts c)⟩

theorem K10N5_covered (c : Fin K10N5Chambers.length) :
    ∀ᵐ z : cube 4, openRoom (wallsOf (rowsOf 5 (K10N5Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K10N5Chambers.getD c.val ⟨[], []⟩) (K10N5_cell c) b).v) :=
  K10N5_cover c (K10N5_start c)

#print axioms K10N5_starts
#print axioms K10N5_covered
#print axioms K10N5_cell

theorem K10N5_glue (c : Fin K10N5Chambers.length)
    (a : Fin (K10N5Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 4)} (hD : MeasurableSet D) (hi : FiniteKK 10 4)
    (hc : ∀ᵐ y : cube 4, y ∈ D → densityKK 10 y ≠ 0 →
      openRoom (wallsOf (rowsOf 5 (K10N5Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K10N5Chambers.getD c.val ⟨[], []⟩).cells.length → cube 5)
    (B : Fin (K10N5Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 10 D (cellOf (K10N5Chambers.getD c.val ⟨[], []⟩) (K10N5_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K10N5Chambers.getD c.val ⟨[], []⟩) (K10N5_cell c) b).v (hh b) (B b)) :
    sheet 10 D ≤ ∑ b, jac (cellOf (K10N5Chambers.getD c.val ⟨[], []⟩) (K10N5_cell c) b).v *
      (normVol 4 * B b) :=
  chamber_sheet (k := 10) (n := 4) (by decide) (K10N5Chambers.getD c.val ⟨[], []⟩) (K10N5_cell c) a hD hi hc hh B htr hp

#print axioms K10N5_glue

theorem K10N5_glue_total {D : Set (cube 4)} (hD : MeasurableSet D)
    (hi : FiniteKK 10 4)
    (E : Fin K10N5Chambers.length → Set (cube 4)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 4, y ∈ D → densityKK 10 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 4, y ∈ E c → densityKK 10 y ≠ 0 →
      openRoom (wallsOf (rowsOf 5 (K10N5Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K10N5Chambers.getD c.val ⟨[], []⟩).cells.length → cube 5)
    (B : ∀ c, Fin (K10N5Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 10 (E c) (cellOf (K10N5Chambers.getD c.val ⟨[], []⟩) (K10N5_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K10N5Chambers.getD c.val ⟨[], []⟩) (K10N5_cell c) b).v (hh c b) (B c b)) :
    sheet 10 D ≤ ∑ c, ∑ b, jac (cellOf (K10N5Chambers.getD c.val ⟨[], []⟩) (K10N5_cell c) b).v *
      (normVol 4 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 10) (n := 4) (by decide) (K10N5Chambers.getD c.val ⟨[], []⟩) (K10N5_cell c) (K10N5_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K10N5_glue_total

/-! ### (k,N) = (11,3), 4 chambers -/

theorem K11N3_starts : allFin K11N3Chambers.length
    (fun c => decide (0 < (K11N3Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K11N3_start (c : Fin K11N3Chambers.length) : Fin (K11N3Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K11N3_starts c)⟩

theorem K11N3_covered (c : Fin K11N3Chambers.length) :
    ∀ᵐ z : cube 2, openRoom (wallsOf (rowsOf 3 (K11N3Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K11N3Chambers.getD c.val ⟨[], []⟩) (K11N3_cell c) b).v) :=
  K11N3_cover c (K11N3_start c)

#print axioms K11N3_starts
#print axioms K11N3_covered
#print axioms K11N3_cell

theorem K11N3_glue (c : Fin K11N3Chambers.length)
    (a : Fin (K11N3Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 2)} (hD : MeasurableSet D) (hi : FiniteKK 11 2)
    (hc : ∀ᵐ y : cube 2, y ∈ D → densityKK 11 y ≠ 0 →
      openRoom (wallsOf (rowsOf 3 (K11N3Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K11N3Chambers.getD c.val ⟨[], []⟩).cells.length → cube 3)
    (B : Fin (K11N3Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 11 D (cellOf (K11N3Chambers.getD c.val ⟨[], []⟩) (K11N3_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K11N3Chambers.getD c.val ⟨[], []⟩) (K11N3_cell c) b).v (hh b) (B b)) :
    sheet 11 D ≤ ∑ b, jac (cellOf (K11N3Chambers.getD c.val ⟨[], []⟩) (K11N3_cell c) b).v *
      (normVol 2 * B b) :=
  chamber_sheet (k := 11) (n := 2) (by decide) (K11N3Chambers.getD c.val ⟨[], []⟩) (K11N3_cell c) a hD hi hc hh B htr hp

#print axioms K11N3_glue

theorem K11N3_glue_total {D : Set (cube 2)} (hD : MeasurableSet D)
    (hi : FiniteKK 11 2)
    (E : Fin K11N3Chambers.length → Set (cube 2)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 2, y ∈ D → densityKK 11 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 2, y ∈ E c → densityKK 11 y ≠ 0 →
      openRoom (wallsOf (rowsOf 3 (K11N3Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K11N3Chambers.getD c.val ⟨[], []⟩).cells.length → cube 3)
    (B : ∀ c, Fin (K11N3Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 11 (E c) (cellOf (K11N3Chambers.getD c.val ⟨[], []⟩) (K11N3_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K11N3Chambers.getD c.val ⟨[], []⟩) (K11N3_cell c) b).v (hh c b) (B c b)) :
    sheet 11 D ≤ ∑ c, ∑ b, jac (cellOf (K11N3Chambers.getD c.val ⟨[], []⟩) (K11N3_cell c) b).v *
      (normVol 2 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 11) (n := 2) (by decide) (K11N3Chambers.getD c.val ⟨[], []⟩) (K11N3_cell c) (K11N3_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K11N3_glue_total

/-! ### (k,N) = (11,4), 12 chambers -/

theorem K11N4_starts : allFin K11N4Chambers.length
    (fun c => decide (0 < (K11N4Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K11N4_start (c : Fin K11N4Chambers.length) : Fin (K11N4Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K11N4_starts c)⟩

theorem K11N4_covered (c : Fin K11N4Chambers.length) :
    ∀ᵐ z : cube 3, openRoom (wallsOf (rowsOf 4 (K11N4Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K11N4Chambers.getD c.val ⟨[], []⟩) (K11N4_cell c) b).v) :=
  K11N4_cover c (K11N4_start c)

#print axioms K11N4_starts
#print axioms K11N4_covered
#print axioms K11N4_cell

theorem K11N4_glue (c : Fin K11N4Chambers.length)
    (a : Fin (K11N4Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 3)} (hD : MeasurableSet D) (hi : FiniteKK 11 3)
    (hc : ∀ᵐ y : cube 3, y ∈ D → densityKK 11 y ≠ 0 →
      openRoom (wallsOf (rowsOf 4 (K11N4Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K11N4Chambers.getD c.val ⟨[], []⟩).cells.length → cube 4)
    (B : Fin (K11N4Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 11 D (cellOf (K11N4Chambers.getD c.val ⟨[], []⟩) (K11N4_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K11N4Chambers.getD c.val ⟨[], []⟩) (K11N4_cell c) b).v (hh b) (B b)) :
    sheet 11 D ≤ ∑ b, jac (cellOf (K11N4Chambers.getD c.val ⟨[], []⟩) (K11N4_cell c) b).v *
      (normVol 3 * B b) :=
  chamber_sheet (k := 11) (n := 3) (by decide) (K11N4Chambers.getD c.val ⟨[], []⟩) (K11N4_cell c) a hD hi hc hh B htr hp

#print axioms K11N4_glue

theorem K11N4_glue_total {D : Set (cube 3)} (hD : MeasurableSet D)
    (hi : FiniteKK 11 3)
    (E : Fin K11N4Chambers.length → Set (cube 3)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 3, y ∈ D → densityKK 11 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 3, y ∈ E c → densityKK 11 y ≠ 0 →
      openRoom (wallsOf (rowsOf 4 (K11N4Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K11N4Chambers.getD c.val ⟨[], []⟩).cells.length → cube 4)
    (B : ∀ c, Fin (K11N4Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 11 (E c) (cellOf (K11N4Chambers.getD c.val ⟨[], []⟩) (K11N4_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K11N4Chambers.getD c.val ⟨[], []⟩) (K11N4_cell c) b).v (hh c b) (B c b)) :
    sheet 11 D ≤ ∑ c, ∑ b, jac (cellOf (K11N4Chambers.getD c.val ⟨[], []⟩) (K11N4_cell c) b).v *
      (normVol 3 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 11) (n := 3) (by decide) (K11N4Chambers.getD c.val ⟨[], []⟩) (K11N4_cell c) (K11N4_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K11N4_glue_total

/-! ### (k,N) = (11,5), 17 chambers -/

theorem K11N5_starts : allFin K11N5Chambers.length
    (fun c => decide (0 < (K11N5Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K11N5_start (c : Fin K11N5Chambers.length) : Fin (K11N5Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K11N5_starts c)⟩

theorem K11N5_covered (c : Fin K11N5Chambers.length) :
    ∀ᵐ z : cube 4, openRoom (wallsOf (rowsOf 5 (K11N5Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K11N5Chambers.getD c.val ⟨[], []⟩) (K11N5_cell c) b).v) :=
  K11N5_cover c (K11N5_start c)

#print axioms K11N5_starts
#print axioms K11N5_covered
#print axioms K11N5_cell

theorem K11N5_glue (c : Fin K11N5Chambers.length)
    (a : Fin (K11N5Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 4)} (hD : MeasurableSet D) (hi : FiniteKK 11 4)
    (hc : ∀ᵐ y : cube 4, y ∈ D → densityKK 11 y ≠ 0 →
      openRoom (wallsOf (rowsOf 5 (K11N5Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K11N5Chambers.getD c.val ⟨[], []⟩).cells.length → cube 5)
    (B : Fin (K11N5Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 11 D (cellOf (K11N5Chambers.getD c.val ⟨[], []⟩) (K11N5_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K11N5Chambers.getD c.val ⟨[], []⟩) (K11N5_cell c) b).v (hh b) (B b)) :
    sheet 11 D ≤ ∑ b, jac (cellOf (K11N5Chambers.getD c.val ⟨[], []⟩) (K11N5_cell c) b).v *
      (normVol 4 * B b) :=
  chamber_sheet (k := 11) (n := 4) (by decide) (K11N5Chambers.getD c.val ⟨[], []⟩) (K11N5_cell c) a hD hi hc hh B htr hp

#print axioms K11N5_glue

theorem K11N5_glue_total {D : Set (cube 4)} (hD : MeasurableSet D)
    (hi : FiniteKK 11 4)
    (E : Fin K11N5Chambers.length → Set (cube 4)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 4, y ∈ D → densityKK 11 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 4, y ∈ E c → densityKK 11 y ≠ 0 →
      openRoom (wallsOf (rowsOf 5 (K11N5Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K11N5Chambers.getD c.val ⟨[], []⟩).cells.length → cube 5)
    (B : ∀ c, Fin (K11N5Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 11 (E c) (cellOf (K11N5Chambers.getD c.val ⟨[], []⟩) (K11N5_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K11N5Chambers.getD c.val ⟨[], []⟩) (K11N5_cell c) b).v (hh c b) (B c b)) :
    sheet 11 D ≤ ∑ c, ∑ b, jac (cellOf (K11N5Chambers.getD c.val ⟨[], []⟩) (K11N5_cell c) b).v *
      (normVol 4 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 11) (n := 4) (by decide) (K11N5Chambers.getD c.val ⟨[], []⟩) (K11N5_cell c) (K11N5_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K11N5_glue_total

/-! ### (k,N) = (11,6), 1 chambers -/

theorem K11N6_starts : allFin K11N6Chambers.length
    (fun c => decide (0 < (K11N6Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K11N6_start (c : Fin K11N6Chambers.length) : Fin (K11N6Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K11N6_starts c)⟩

theorem K11N6_covered (c : Fin K11N6Chambers.length) :
    ∀ᵐ z : cube 5, openRoom (wallsOf (rowsOf 6 (K11N6Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K11N6Chambers.getD c.val ⟨[], []⟩) (K11N6_cell c) b).v) :=
  K11N6_cover c (K11N6_start c)

#print axioms K11N6_starts
#print axioms K11N6_covered
#print axioms K11N6_cell

theorem K11N6_glue (c : Fin K11N6Chambers.length)
    (a : Fin (K11N6Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 5)} (hD : MeasurableSet D) (hi : FiniteKK 11 5)
    (hc : ∀ᵐ y : cube 5, y ∈ D → densityKK 11 y ≠ 0 →
      openRoom (wallsOf (rowsOf 6 (K11N6Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K11N6Chambers.getD c.val ⟨[], []⟩).cells.length → cube 6)
    (B : Fin (K11N6Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 11 D (cellOf (K11N6Chambers.getD c.val ⟨[], []⟩) (K11N6_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K11N6Chambers.getD c.val ⟨[], []⟩) (K11N6_cell c) b).v (hh b) (B b)) :
    sheet 11 D ≤ ∑ b, jac (cellOf (K11N6Chambers.getD c.val ⟨[], []⟩) (K11N6_cell c) b).v *
      (normVol 5 * B b) :=
  chamber_sheet (k := 11) (n := 5) (by decide) (K11N6Chambers.getD c.val ⟨[], []⟩) (K11N6_cell c) a hD hi hc hh B htr hp

#print axioms K11N6_glue

theorem K11N6_glue_total {D : Set (cube 5)} (hD : MeasurableSet D)
    (hi : FiniteKK 11 5)
    (E : Fin K11N6Chambers.length → Set (cube 5)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 5, y ∈ D → densityKK 11 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 5, y ∈ E c → densityKK 11 y ≠ 0 →
      openRoom (wallsOf (rowsOf 6 (K11N6Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K11N6Chambers.getD c.val ⟨[], []⟩).cells.length → cube 6)
    (B : ∀ c, Fin (K11N6Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 11 (E c) (cellOf (K11N6Chambers.getD c.val ⟨[], []⟩) (K11N6_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K11N6Chambers.getD c.val ⟨[], []⟩) (K11N6_cell c) b).v (hh c b) (B c b)) :
    sheet 11 D ≤ ∑ c, ∑ b, jac (cellOf (K11N6Chambers.getD c.val ⟨[], []⟩) (K11N6_cell c) b).v *
      (normVol 5 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 11) (n := 5) (by decide) (K11N6Chambers.getD c.val ⟨[], []⟩) (K11N6_cell c) (K11N6_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K11N6_glue_total

/-! ### (k,N) = (11,7), 1 chambers -/

theorem K11N7_starts : allFin K11N7Chambers.length
    (fun c => decide (0 < (K11N7Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K11N7_start (c : Fin K11N7Chambers.length) : Fin (K11N7Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K11N7_starts c)⟩

theorem K11N7_covered (c : Fin K11N7Chambers.length) :
    ∀ᵐ z : cube 6, openRoom (wallsOf (rowsOf 7 (K11N7Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K11N7Chambers.getD c.val ⟨[], []⟩) (K11N7_cell c) b).v) :=
  K11N7_cover c (K11N7_start c)

#print axioms K11N7_starts
#print axioms K11N7_covered
#print axioms K11N7_cell

theorem K11N7_glue (c : Fin K11N7Chambers.length)
    (a : Fin (K11N7Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 6)} (hD : MeasurableSet D) (hi : FiniteKK 11 6)
    (hc : ∀ᵐ y : cube 6, y ∈ D → densityKK 11 y ≠ 0 →
      openRoom (wallsOf (rowsOf 7 (K11N7Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K11N7Chambers.getD c.val ⟨[], []⟩).cells.length → cube 7)
    (B : Fin (K11N7Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 11 D (cellOf (K11N7Chambers.getD c.val ⟨[], []⟩) (K11N7_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K11N7Chambers.getD c.val ⟨[], []⟩) (K11N7_cell c) b).v (hh b) (B b)) :
    sheet 11 D ≤ ∑ b, jac (cellOf (K11N7Chambers.getD c.val ⟨[], []⟩) (K11N7_cell c) b).v *
      (normVol 6 * B b) :=
  chamber_sheet (k := 11) (n := 6) (by decide) (K11N7Chambers.getD c.val ⟨[], []⟩) (K11N7_cell c) a hD hi hc hh B htr hp

#print axioms K11N7_glue

theorem K11N7_glue_total {D : Set (cube 6)} (hD : MeasurableSet D)
    (hi : FiniteKK 11 6)
    (E : Fin K11N7Chambers.length → Set (cube 6)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 6, y ∈ D → densityKK 11 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 6, y ∈ E c → densityKK 11 y ≠ 0 →
      openRoom (wallsOf (rowsOf 7 (K11N7Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K11N7Chambers.getD c.val ⟨[], []⟩).cells.length → cube 7)
    (B : ∀ c, Fin (K11N7Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 11 (E c) (cellOf (K11N7Chambers.getD c.val ⟨[], []⟩) (K11N7_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K11N7Chambers.getD c.val ⟨[], []⟩) (K11N7_cell c) b).v (hh c b) (B c b)) :
    sheet 11 D ≤ ∑ c, ∑ b, jac (cellOf (K11N7Chambers.getD c.val ⟨[], []⟩) (K11N7_cell c) b).v *
      (normVol 6 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 11) (n := 6) (by decide) (K11N7Chambers.getD c.val ⟨[], []⟩) (K11N7_cell c) (K11N7_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K11N7_glue_total

/-! ### (k,N) = (12,3), 4 chambers -/

theorem K12N3_starts : allFin K12N3Chambers.length
    (fun c => decide (0 < (K12N3Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K12N3_start (c : Fin K12N3Chambers.length) : Fin (K12N3Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K12N3_starts c)⟩

theorem K12N3_covered (c : Fin K12N3Chambers.length) :
    ∀ᵐ z : cube 2, openRoom (wallsOf (rowsOf 3 (K12N3Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K12N3Chambers.getD c.val ⟨[], []⟩) (K12N3_cell c) b).v) :=
  K12N3_cover c (K12N3_start c)

#print axioms K12N3_starts
#print axioms K12N3_covered
#print axioms K12N3_cell

theorem K12N3_glue (c : Fin K12N3Chambers.length)
    (a : Fin (K12N3Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 2)} (hD : MeasurableSet D) (hi : FiniteKK 12 2)
    (hc : ∀ᵐ y : cube 2, y ∈ D → densityKK 12 y ≠ 0 →
      openRoom (wallsOf (rowsOf 3 (K12N3Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K12N3Chambers.getD c.val ⟨[], []⟩).cells.length → cube 3)
    (B : Fin (K12N3Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 12 D (cellOf (K12N3Chambers.getD c.val ⟨[], []⟩) (K12N3_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K12N3Chambers.getD c.val ⟨[], []⟩) (K12N3_cell c) b).v (hh b) (B b)) :
    sheet 12 D ≤ ∑ b, jac (cellOf (K12N3Chambers.getD c.val ⟨[], []⟩) (K12N3_cell c) b).v *
      (normVol 2 * B b) :=
  chamber_sheet (k := 12) (n := 2) (by decide) (K12N3Chambers.getD c.val ⟨[], []⟩) (K12N3_cell c) a hD hi hc hh B htr hp

#print axioms K12N3_glue

theorem K12N3_glue_total {D : Set (cube 2)} (hD : MeasurableSet D)
    (hi : FiniteKK 12 2)
    (E : Fin K12N3Chambers.length → Set (cube 2)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 2, y ∈ D → densityKK 12 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 2, y ∈ E c → densityKK 12 y ≠ 0 →
      openRoom (wallsOf (rowsOf 3 (K12N3Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K12N3Chambers.getD c.val ⟨[], []⟩).cells.length → cube 3)
    (B : ∀ c, Fin (K12N3Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 12 (E c) (cellOf (K12N3Chambers.getD c.val ⟨[], []⟩) (K12N3_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K12N3Chambers.getD c.val ⟨[], []⟩) (K12N3_cell c) b).v (hh c b) (B c b)) :
    sheet 12 D ≤ ∑ c, ∑ b, jac (cellOf (K12N3Chambers.getD c.val ⟨[], []⟩) (K12N3_cell c) b).v *
      (normVol 2 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 12) (n := 2) (by decide) (K12N3Chambers.getD c.val ⟨[], []⟩) (K12N3_cell c) (K12N3_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K12N3_glue_total

/-! ### (k,N) = (12,4), 12 chambers -/

theorem K12N4_starts : allFin K12N4Chambers.length
    (fun c => decide (0 < (K12N4Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K12N4_start (c : Fin K12N4Chambers.length) : Fin (K12N4Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K12N4_starts c)⟩

theorem K12N4_covered (c : Fin K12N4Chambers.length) :
    ∀ᵐ z : cube 3, openRoom (wallsOf (rowsOf 4 (K12N4Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K12N4Chambers.getD c.val ⟨[], []⟩) (K12N4_cell c) b).v) :=
  K12N4_cover c (K12N4_start c)

#print axioms K12N4_starts
#print axioms K12N4_covered
#print axioms K12N4_cell

theorem K12N4_glue (c : Fin K12N4Chambers.length)
    (a : Fin (K12N4Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 3)} (hD : MeasurableSet D) (hi : FiniteKK 12 3)
    (hc : ∀ᵐ y : cube 3, y ∈ D → densityKK 12 y ≠ 0 →
      openRoom (wallsOf (rowsOf 4 (K12N4Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K12N4Chambers.getD c.val ⟨[], []⟩).cells.length → cube 4)
    (B : Fin (K12N4Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 12 D (cellOf (K12N4Chambers.getD c.val ⟨[], []⟩) (K12N4_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K12N4Chambers.getD c.val ⟨[], []⟩) (K12N4_cell c) b).v (hh b) (B b)) :
    sheet 12 D ≤ ∑ b, jac (cellOf (K12N4Chambers.getD c.val ⟨[], []⟩) (K12N4_cell c) b).v *
      (normVol 3 * B b) :=
  chamber_sheet (k := 12) (n := 3) (by decide) (K12N4Chambers.getD c.val ⟨[], []⟩) (K12N4_cell c) a hD hi hc hh B htr hp

#print axioms K12N4_glue

theorem K12N4_glue_total {D : Set (cube 3)} (hD : MeasurableSet D)
    (hi : FiniteKK 12 3)
    (E : Fin K12N4Chambers.length → Set (cube 3)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 3, y ∈ D → densityKK 12 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 3, y ∈ E c → densityKK 12 y ≠ 0 →
      openRoom (wallsOf (rowsOf 4 (K12N4Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K12N4Chambers.getD c.val ⟨[], []⟩).cells.length → cube 4)
    (B : ∀ c, Fin (K12N4Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 12 (E c) (cellOf (K12N4Chambers.getD c.val ⟨[], []⟩) (K12N4_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K12N4Chambers.getD c.val ⟨[], []⟩) (K12N4_cell c) b).v (hh c b) (B c b)) :
    sheet 12 D ≤ ∑ c, ∑ b, jac (cellOf (K12N4Chambers.getD c.val ⟨[], []⟩) (K12N4_cell c) b).v *
      (normVol 3 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 12) (n := 3) (by decide) (K12N4Chambers.getD c.val ⟨[], []⟩) (K12N4_cell c) (K12N4_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K12N4_glue_total

/-! ### (k,N) = (12,5), 17 chambers -/

theorem K12N5_starts : allFin K12N5Chambers.length
    (fun c => decide (0 < (K12N5Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K12N5_start (c : Fin K12N5Chambers.length) : Fin (K12N5Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K12N5_starts c)⟩

theorem K12N5_covered (c : Fin K12N5Chambers.length) :
    ∀ᵐ z : cube 4, openRoom (wallsOf (rowsOf 5 (K12N5Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K12N5Chambers.getD c.val ⟨[], []⟩) (K12N5_cell c) b).v) :=
  K12N5_cover c (K12N5_start c)

#print axioms K12N5_starts
#print axioms K12N5_covered
#print axioms K12N5_cell

theorem K12N5_glue (c : Fin K12N5Chambers.length)
    (a : Fin (K12N5Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 4)} (hD : MeasurableSet D) (hi : FiniteKK 12 4)
    (hc : ∀ᵐ y : cube 4, y ∈ D → densityKK 12 y ≠ 0 →
      openRoom (wallsOf (rowsOf 5 (K12N5Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K12N5Chambers.getD c.val ⟨[], []⟩).cells.length → cube 5)
    (B : Fin (K12N5Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 12 D (cellOf (K12N5Chambers.getD c.val ⟨[], []⟩) (K12N5_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K12N5Chambers.getD c.val ⟨[], []⟩) (K12N5_cell c) b).v (hh b) (B b)) :
    sheet 12 D ≤ ∑ b, jac (cellOf (K12N5Chambers.getD c.val ⟨[], []⟩) (K12N5_cell c) b).v *
      (normVol 4 * B b) :=
  chamber_sheet (k := 12) (n := 4) (by decide) (K12N5Chambers.getD c.val ⟨[], []⟩) (K12N5_cell c) a hD hi hc hh B htr hp

#print axioms K12N5_glue

theorem K12N5_glue_total {D : Set (cube 4)} (hD : MeasurableSet D)
    (hi : FiniteKK 12 4)
    (E : Fin K12N5Chambers.length → Set (cube 4)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 4, y ∈ D → densityKK 12 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 4, y ∈ E c → densityKK 12 y ≠ 0 →
      openRoom (wallsOf (rowsOf 5 (K12N5Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K12N5Chambers.getD c.val ⟨[], []⟩).cells.length → cube 5)
    (B : ∀ c, Fin (K12N5Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 12 (E c) (cellOf (K12N5Chambers.getD c.val ⟨[], []⟩) (K12N5_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K12N5Chambers.getD c.val ⟨[], []⟩) (K12N5_cell c) b).v (hh c b) (B c b)) :
    sheet 12 D ≤ ∑ c, ∑ b, jac (cellOf (K12N5Chambers.getD c.val ⟨[], []⟩) (K12N5_cell c) b).v *
      (normVol 4 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 12) (n := 4) (by decide) (K12N5Chambers.getD c.val ⟨[], []⟩) (K12N5_cell c) (K12N5_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K12N5_glue_total

/-! ### (k,N) = (12,6), 1 chambers -/

theorem K12N6_starts : allFin K12N6Chambers.length
    (fun c => decide (0 < (K12N6Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K12N6_start (c : Fin K12N6Chambers.length) : Fin (K12N6Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K12N6_starts c)⟩

theorem K12N6_covered (c : Fin K12N6Chambers.length) :
    ∀ᵐ z : cube 5, openRoom (wallsOf (rowsOf 6 (K12N6Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K12N6Chambers.getD c.val ⟨[], []⟩) (K12N6_cell c) b).v) :=
  K12N6_cover c (K12N6_start c)

#print axioms K12N6_starts
#print axioms K12N6_covered
#print axioms K12N6_cell

theorem K12N6_glue (c : Fin K12N6Chambers.length)
    (a : Fin (K12N6Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 5)} (hD : MeasurableSet D) (hi : FiniteKK 12 5)
    (hc : ∀ᵐ y : cube 5, y ∈ D → densityKK 12 y ≠ 0 →
      openRoom (wallsOf (rowsOf 6 (K12N6Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K12N6Chambers.getD c.val ⟨[], []⟩).cells.length → cube 6)
    (B : Fin (K12N6Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 12 D (cellOf (K12N6Chambers.getD c.val ⟨[], []⟩) (K12N6_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K12N6Chambers.getD c.val ⟨[], []⟩) (K12N6_cell c) b).v (hh b) (B b)) :
    sheet 12 D ≤ ∑ b, jac (cellOf (K12N6Chambers.getD c.val ⟨[], []⟩) (K12N6_cell c) b).v *
      (normVol 5 * B b) :=
  chamber_sheet (k := 12) (n := 5) (by decide) (K12N6Chambers.getD c.val ⟨[], []⟩) (K12N6_cell c) a hD hi hc hh B htr hp

#print axioms K12N6_glue

theorem K12N6_glue_total {D : Set (cube 5)} (hD : MeasurableSet D)
    (hi : FiniteKK 12 5)
    (E : Fin K12N6Chambers.length → Set (cube 5)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 5, y ∈ D → densityKK 12 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 5, y ∈ E c → densityKK 12 y ≠ 0 →
      openRoom (wallsOf (rowsOf 6 (K12N6Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K12N6Chambers.getD c.val ⟨[], []⟩).cells.length → cube 6)
    (B : ∀ c, Fin (K12N6Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 12 (E c) (cellOf (K12N6Chambers.getD c.val ⟨[], []⟩) (K12N6_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K12N6Chambers.getD c.val ⟨[], []⟩) (K12N6_cell c) b).v (hh c b) (B c b)) :
    sheet 12 D ≤ ∑ c, ∑ b, jac (cellOf (K12N6Chambers.getD c.val ⟨[], []⟩) (K12N6_cell c) b).v *
      (normVol 5 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 12) (n := 5) (by decide) (K12N6Chambers.getD c.val ⟨[], []⟩) (K12N6_cell c) (K12N6_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K12N6_glue_total

/-! ### (k,N) = (12,7), 1 chambers -/

theorem K12N7_starts : allFin K12N7Chambers.length
    (fun c => decide (0 < (K12N7Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K12N7_start (c : Fin K12N7Chambers.length) : Fin (K12N7Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K12N7_starts c)⟩

theorem K12N7_covered (c : Fin K12N7Chambers.length) :
    ∀ᵐ z : cube 6, openRoom (wallsOf (rowsOf 7 (K12N7Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K12N7Chambers.getD c.val ⟨[], []⟩) (K12N7_cell c) b).v) :=
  K12N7_cover c (K12N7_start c)

#print axioms K12N7_starts
#print axioms K12N7_covered
#print axioms K12N7_cell

theorem K12N7_glue (c : Fin K12N7Chambers.length)
    (a : Fin (K12N7Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 6)} (hD : MeasurableSet D) (hi : FiniteKK 12 6)
    (hc : ∀ᵐ y : cube 6, y ∈ D → densityKK 12 y ≠ 0 →
      openRoom (wallsOf (rowsOf 7 (K12N7Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K12N7Chambers.getD c.val ⟨[], []⟩).cells.length → cube 7)
    (B : Fin (K12N7Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 12 D (cellOf (K12N7Chambers.getD c.val ⟨[], []⟩) (K12N7_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K12N7Chambers.getD c.val ⟨[], []⟩) (K12N7_cell c) b).v (hh b) (B b)) :
    sheet 12 D ≤ ∑ b, jac (cellOf (K12N7Chambers.getD c.val ⟨[], []⟩) (K12N7_cell c) b).v *
      (normVol 6 * B b) :=
  chamber_sheet (k := 12) (n := 6) (by decide) (K12N7Chambers.getD c.val ⟨[], []⟩) (K12N7_cell c) a hD hi hc hh B htr hp

#print axioms K12N7_glue

theorem K12N7_glue_total {D : Set (cube 6)} (hD : MeasurableSet D)
    (hi : FiniteKK 12 6)
    (E : Fin K12N7Chambers.length → Set (cube 6)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 6, y ∈ D → densityKK 12 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 6, y ∈ E c → densityKK 12 y ≠ 0 →
      openRoom (wallsOf (rowsOf 7 (K12N7Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K12N7Chambers.getD c.val ⟨[], []⟩).cells.length → cube 7)
    (B : ∀ c, Fin (K12N7Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 12 (E c) (cellOf (K12N7Chambers.getD c.val ⟨[], []⟩) (K12N7_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K12N7Chambers.getD c.val ⟨[], []⟩) (K12N7_cell c) b).v (hh c b) (B c b)) :
    sheet 12 D ≤ ∑ c, ∑ b, jac (cellOf (K12N7Chambers.getD c.val ⟨[], []⟩) (K12N7_cell c) b).v *
      (normVol 6 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 12) (n := 6) (by decide) (K12N7Chambers.getD c.val ⟨[], []⟩) (K12N7_cell c) (K12N7_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K12N7_glue_total

/-! ### (k,N) = (13,3), 4 chambers -/

theorem K13N3_starts : allFin K13N3Chambers.length
    (fun c => decide (0 < (K13N3Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K13N3_start (c : Fin K13N3Chambers.length) : Fin (K13N3Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K13N3_starts c)⟩

theorem K13N3_covered (c : Fin K13N3Chambers.length) :
    ∀ᵐ z : cube 2, openRoom (wallsOf (rowsOf 3 (K13N3Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K13N3Chambers.getD c.val ⟨[], []⟩) (K13N3_cell c) b).v) :=
  K13N3_cover c (K13N3_start c)

#print axioms K13N3_starts
#print axioms K13N3_covered
#print axioms K13N3_cell

theorem K13N3_glue (c : Fin K13N3Chambers.length)
    (a : Fin (K13N3Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 2)} (hD : MeasurableSet D) (hi : FiniteKK 13 2)
    (hc : ∀ᵐ y : cube 2, y ∈ D → densityKK 13 y ≠ 0 →
      openRoom (wallsOf (rowsOf 3 (K13N3Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K13N3Chambers.getD c.val ⟨[], []⟩).cells.length → cube 3)
    (B : Fin (K13N3Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 13 D (cellOf (K13N3Chambers.getD c.val ⟨[], []⟩) (K13N3_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K13N3Chambers.getD c.val ⟨[], []⟩) (K13N3_cell c) b).v (hh b) (B b)) :
    sheet 13 D ≤ ∑ b, jac (cellOf (K13N3Chambers.getD c.val ⟨[], []⟩) (K13N3_cell c) b).v *
      (normVol 2 * B b) :=
  chamber_sheet (k := 13) (n := 2) (by decide) (K13N3Chambers.getD c.val ⟨[], []⟩) (K13N3_cell c) a hD hi hc hh B htr hp

#print axioms K13N3_glue

theorem K13N3_glue_total {D : Set (cube 2)} (hD : MeasurableSet D)
    (hi : FiniteKK 13 2)
    (E : Fin K13N3Chambers.length → Set (cube 2)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 2, y ∈ D → densityKK 13 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 2, y ∈ E c → densityKK 13 y ≠ 0 →
      openRoom (wallsOf (rowsOf 3 (K13N3Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K13N3Chambers.getD c.val ⟨[], []⟩).cells.length → cube 3)
    (B : ∀ c, Fin (K13N3Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 13 (E c) (cellOf (K13N3Chambers.getD c.val ⟨[], []⟩) (K13N3_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K13N3Chambers.getD c.val ⟨[], []⟩) (K13N3_cell c) b).v (hh c b) (B c b)) :
    sheet 13 D ≤ ∑ c, ∑ b, jac (cellOf (K13N3Chambers.getD c.val ⟨[], []⟩) (K13N3_cell c) b).v *
      (normVol 2 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 13) (n := 2) (by decide) (K13N3Chambers.getD c.val ⟨[], []⟩) (K13N3_cell c) (K13N3_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K13N3_glue_total

/-! ### (k,N) = (13,4), 12 chambers -/

theorem K13N4_starts : allFin K13N4Chambers.length
    (fun c => decide (0 < (K13N4Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K13N4_start (c : Fin K13N4Chambers.length) : Fin (K13N4Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K13N4_starts c)⟩

theorem K13N4_covered (c : Fin K13N4Chambers.length) :
    ∀ᵐ z : cube 3, openRoom (wallsOf (rowsOf 4 (K13N4Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K13N4Chambers.getD c.val ⟨[], []⟩) (K13N4_cell c) b).v) :=
  K13N4_cover c (K13N4_start c)

#print axioms K13N4_starts
#print axioms K13N4_covered
#print axioms K13N4_cell

theorem K13N4_glue (c : Fin K13N4Chambers.length)
    (a : Fin (K13N4Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 3)} (hD : MeasurableSet D) (hi : FiniteKK 13 3)
    (hc : ∀ᵐ y : cube 3, y ∈ D → densityKK 13 y ≠ 0 →
      openRoom (wallsOf (rowsOf 4 (K13N4Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K13N4Chambers.getD c.val ⟨[], []⟩).cells.length → cube 4)
    (B : Fin (K13N4Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 13 D (cellOf (K13N4Chambers.getD c.val ⟨[], []⟩) (K13N4_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K13N4Chambers.getD c.val ⟨[], []⟩) (K13N4_cell c) b).v (hh b) (B b)) :
    sheet 13 D ≤ ∑ b, jac (cellOf (K13N4Chambers.getD c.val ⟨[], []⟩) (K13N4_cell c) b).v *
      (normVol 3 * B b) :=
  chamber_sheet (k := 13) (n := 3) (by decide) (K13N4Chambers.getD c.val ⟨[], []⟩) (K13N4_cell c) a hD hi hc hh B htr hp

#print axioms K13N4_glue

theorem K13N4_glue_total {D : Set (cube 3)} (hD : MeasurableSet D)
    (hi : FiniteKK 13 3)
    (E : Fin K13N4Chambers.length → Set (cube 3)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 3, y ∈ D → densityKK 13 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 3, y ∈ E c → densityKK 13 y ≠ 0 →
      openRoom (wallsOf (rowsOf 4 (K13N4Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K13N4Chambers.getD c.val ⟨[], []⟩).cells.length → cube 4)
    (B : ∀ c, Fin (K13N4Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 13 (E c) (cellOf (K13N4Chambers.getD c.val ⟨[], []⟩) (K13N4_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K13N4Chambers.getD c.val ⟨[], []⟩) (K13N4_cell c) b).v (hh c b) (B c b)) :
    sheet 13 D ≤ ∑ c, ∑ b, jac (cellOf (K13N4Chambers.getD c.val ⟨[], []⟩) (K13N4_cell c) b).v *
      (normVol 3 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 13) (n := 3) (by decide) (K13N4Chambers.getD c.val ⟨[], []⟩) (K13N4_cell c) (K13N4_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K13N4_glue_total

/-! ### (k,N) = (13,5), 17 chambers -/

theorem K13N5_starts : allFin K13N5Chambers.length
    (fun c => decide (0 < (K13N5Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K13N5_start (c : Fin K13N5Chambers.length) : Fin (K13N5Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K13N5_starts c)⟩

theorem K13N5_covered (c : Fin K13N5Chambers.length) :
    ∀ᵐ z : cube 4, openRoom (wallsOf (rowsOf 5 (K13N5Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K13N5Chambers.getD c.val ⟨[], []⟩) (K13N5_cell c) b).v) :=
  K13N5_cover c (K13N5_start c)

#print axioms K13N5_starts
#print axioms K13N5_covered
#print axioms K13N5_cell

theorem K13N5_glue (c : Fin K13N5Chambers.length)
    (a : Fin (K13N5Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 4)} (hD : MeasurableSet D) (hi : FiniteKK 13 4)
    (hc : ∀ᵐ y : cube 4, y ∈ D → densityKK 13 y ≠ 0 →
      openRoom (wallsOf (rowsOf 5 (K13N5Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K13N5Chambers.getD c.val ⟨[], []⟩).cells.length → cube 5)
    (B : Fin (K13N5Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 13 D (cellOf (K13N5Chambers.getD c.val ⟨[], []⟩) (K13N5_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K13N5Chambers.getD c.val ⟨[], []⟩) (K13N5_cell c) b).v (hh b) (B b)) :
    sheet 13 D ≤ ∑ b, jac (cellOf (K13N5Chambers.getD c.val ⟨[], []⟩) (K13N5_cell c) b).v *
      (normVol 4 * B b) :=
  chamber_sheet (k := 13) (n := 4) (by decide) (K13N5Chambers.getD c.val ⟨[], []⟩) (K13N5_cell c) a hD hi hc hh B htr hp

#print axioms K13N5_glue

theorem K13N5_glue_total {D : Set (cube 4)} (hD : MeasurableSet D)
    (hi : FiniteKK 13 4)
    (E : Fin K13N5Chambers.length → Set (cube 4)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 4, y ∈ D → densityKK 13 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 4, y ∈ E c → densityKK 13 y ≠ 0 →
      openRoom (wallsOf (rowsOf 5 (K13N5Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K13N5Chambers.getD c.val ⟨[], []⟩).cells.length → cube 5)
    (B : ∀ c, Fin (K13N5Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 13 (E c) (cellOf (K13N5Chambers.getD c.val ⟨[], []⟩) (K13N5_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K13N5Chambers.getD c.val ⟨[], []⟩) (K13N5_cell c) b).v (hh c b) (B c b)) :
    sheet 13 D ≤ ∑ c, ∑ b, jac (cellOf (K13N5Chambers.getD c.val ⟨[], []⟩) (K13N5_cell c) b).v *
      (normVol 4 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 13) (n := 4) (by decide) (K13N5Chambers.getD c.val ⟨[], []⟩) (K13N5_cell c) (K13N5_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K13N5_glue_total

/-! ### (k,N) = (13,6), 1 chambers -/

theorem K13N6_starts : allFin K13N6Chambers.length
    (fun c => decide (0 < (K13N6Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K13N6_start (c : Fin K13N6Chambers.length) : Fin (K13N6Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K13N6_starts c)⟩

theorem K13N6_covered (c : Fin K13N6Chambers.length) :
    ∀ᵐ z : cube 5, openRoom (wallsOf (rowsOf 6 (K13N6Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K13N6Chambers.getD c.val ⟨[], []⟩) (K13N6_cell c) b).v) :=
  K13N6_cover c (K13N6_start c)

#print axioms K13N6_starts
#print axioms K13N6_covered
#print axioms K13N6_cell

theorem K13N6_glue (c : Fin K13N6Chambers.length)
    (a : Fin (K13N6Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 5)} (hD : MeasurableSet D) (hi : FiniteKK 13 5)
    (hc : ∀ᵐ y : cube 5, y ∈ D → densityKK 13 y ≠ 0 →
      openRoom (wallsOf (rowsOf 6 (K13N6Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K13N6Chambers.getD c.val ⟨[], []⟩).cells.length → cube 6)
    (B : Fin (K13N6Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 13 D (cellOf (K13N6Chambers.getD c.val ⟨[], []⟩) (K13N6_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K13N6Chambers.getD c.val ⟨[], []⟩) (K13N6_cell c) b).v (hh b) (B b)) :
    sheet 13 D ≤ ∑ b, jac (cellOf (K13N6Chambers.getD c.val ⟨[], []⟩) (K13N6_cell c) b).v *
      (normVol 5 * B b) :=
  chamber_sheet (k := 13) (n := 5) (by decide) (K13N6Chambers.getD c.val ⟨[], []⟩) (K13N6_cell c) a hD hi hc hh B htr hp

#print axioms K13N6_glue

theorem K13N6_glue_total {D : Set (cube 5)} (hD : MeasurableSet D)
    (hi : FiniteKK 13 5)
    (E : Fin K13N6Chambers.length → Set (cube 5)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 5, y ∈ D → densityKK 13 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 5, y ∈ E c → densityKK 13 y ≠ 0 →
      openRoom (wallsOf (rowsOf 6 (K13N6Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K13N6Chambers.getD c.val ⟨[], []⟩).cells.length → cube 6)
    (B : ∀ c, Fin (K13N6Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 13 (E c) (cellOf (K13N6Chambers.getD c.val ⟨[], []⟩) (K13N6_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K13N6Chambers.getD c.val ⟨[], []⟩) (K13N6_cell c) b).v (hh c b) (B c b)) :
    sheet 13 D ≤ ∑ c, ∑ b, jac (cellOf (K13N6Chambers.getD c.val ⟨[], []⟩) (K13N6_cell c) b).v *
      (normVol 5 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 13) (n := 5) (by decide) (K13N6Chambers.getD c.val ⟨[], []⟩) (K13N6_cell c) (K13N6_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K13N6_glue_total

/-! ### (k,N) = (13,7), 1 chambers -/

theorem K13N7_starts : allFin K13N7Chambers.length
    (fun c => decide (0 < (K13N7Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K13N7_start (c : Fin K13N7Chambers.length) : Fin (K13N7Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K13N7_starts c)⟩

theorem K13N7_covered (c : Fin K13N7Chambers.length) :
    ∀ᵐ z : cube 6, openRoom (wallsOf (rowsOf 7 (K13N7Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K13N7Chambers.getD c.val ⟨[], []⟩) (K13N7_cell c) b).v) :=
  K13N7_cover c (K13N7_start c)

#print axioms K13N7_starts
#print axioms K13N7_covered
#print axioms K13N7_cell

theorem K13N7_glue (c : Fin K13N7Chambers.length)
    (a : Fin (K13N7Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 6)} (hD : MeasurableSet D) (hi : FiniteKK 13 6)
    (hc : ∀ᵐ y : cube 6, y ∈ D → densityKK 13 y ≠ 0 →
      openRoom (wallsOf (rowsOf 7 (K13N7Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K13N7Chambers.getD c.val ⟨[], []⟩).cells.length → cube 7)
    (B : Fin (K13N7Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 13 D (cellOf (K13N7Chambers.getD c.val ⟨[], []⟩) (K13N7_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K13N7Chambers.getD c.val ⟨[], []⟩) (K13N7_cell c) b).v (hh b) (B b)) :
    sheet 13 D ≤ ∑ b, jac (cellOf (K13N7Chambers.getD c.val ⟨[], []⟩) (K13N7_cell c) b).v *
      (normVol 6 * B b) :=
  chamber_sheet (k := 13) (n := 6) (by decide) (K13N7Chambers.getD c.val ⟨[], []⟩) (K13N7_cell c) a hD hi hc hh B htr hp

#print axioms K13N7_glue

theorem K13N7_glue_total {D : Set (cube 6)} (hD : MeasurableSet D)
    (hi : FiniteKK 13 6)
    (E : Fin K13N7Chambers.length → Set (cube 6)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 6, y ∈ D → densityKK 13 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 6, y ∈ E c → densityKK 13 y ≠ 0 →
      openRoom (wallsOf (rowsOf 7 (K13N7Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K13N7Chambers.getD c.val ⟨[], []⟩).cells.length → cube 7)
    (B : ∀ c, Fin (K13N7Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 13 (E c) (cellOf (K13N7Chambers.getD c.val ⟨[], []⟩) (K13N7_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K13N7Chambers.getD c.val ⟨[], []⟩) (K13N7_cell c) b).v (hh c b) (B c b)) :
    sheet 13 D ≤ ∑ c, ∑ b, jac (cellOf (K13N7Chambers.getD c.val ⟨[], []⟩) (K13N7_cell c) b).v *
      (normVol 6 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 13) (n := 6) (by decide) (K13N7Chambers.getD c.val ⟨[], []⟩) (K13N7_cell c) (K13N7_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K13N7_glue_total

/-! ### (k,N) = (14,3), 4 chambers -/

theorem K14N3_starts : allFin K14N3Chambers.length
    (fun c => decide (0 < (K14N3Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K14N3_start (c : Fin K14N3Chambers.length) : Fin (K14N3Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K14N3_starts c)⟩

theorem K14N3_covered (c : Fin K14N3Chambers.length) :
    ∀ᵐ z : cube 2, openRoom (wallsOf (rowsOf 3 (K14N3Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K14N3Chambers.getD c.val ⟨[], []⟩) (K14N3_cell c) b).v) :=
  K14N3_cover c (K14N3_start c)

#print axioms K14N3_starts
#print axioms K14N3_covered
#print axioms K14N3_cell

theorem K14N3_glue (c : Fin K14N3Chambers.length)
    (a : Fin (K14N3Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 2)} (hD : MeasurableSet D) (hi : FiniteKK 14 2)
    (hc : ∀ᵐ y : cube 2, y ∈ D → densityKK 14 y ≠ 0 →
      openRoom (wallsOf (rowsOf 3 (K14N3Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K14N3Chambers.getD c.val ⟨[], []⟩).cells.length → cube 3)
    (B : Fin (K14N3Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 14 D (cellOf (K14N3Chambers.getD c.val ⟨[], []⟩) (K14N3_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K14N3Chambers.getD c.val ⟨[], []⟩) (K14N3_cell c) b).v (hh b) (B b)) :
    sheet 14 D ≤ ∑ b, jac (cellOf (K14N3Chambers.getD c.val ⟨[], []⟩) (K14N3_cell c) b).v *
      (normVol 2 * B b) :=
  chamber_sheet (k := 14) (n := 2) (by decide) (K14N3Chambers.getD c.val ⟨[], []⟩) (K14N3_cell c) a hD hi hc hh B htr hp

#print axioms K14N3_glue

theorem K14N3_glue_total {D : Set (cube 2)} (hD : MeasurableSet D)
    (hi : FiniteKK 14 2)
    (E : Fin K14N3Chambers.length → Set (cube 2)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 2, y ∈ D → densityKK 14 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 2, y ∈ E c → densityKK 14 y ≠ 0 →
      openRoom (wallsOf (rowsOf 3 (K14N3Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K14N3Chambers.getD c.val ⟨[], []⟩).cells.length → cube 3)
    (B : ∀ c, Fin (K14N3Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 14 (E c) (cellOf (K14N3Chambers.getD c.val ⟨[], []⟩) (K14N3_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K14N3Chambers.getD c.val ⟨[], []⟩) (K14N3_cell c) b).v (hh c b) (B c b)) :
    sheet 14 D ≤ ∑ c, ∑ b, jac (cellOf (K14N3Chambers.getD c.val ⟨[], []⟩) (K14N3_cell c) b).v *
      (normVol 2 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 14) (n := 2) (by decide) (K14N3Chambers.getD c.val ⟨[], []⟩) (K14N3_cell c) (K14N3_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K14N3_glue_total

/-! ### (k,N) = (14,4), 12 chambers -/

theorem K14N4_starts : allFin K14N4Chambers.length
    (fun c => decide (0 < (K14N4Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K14N4_start (c : Fin K14N4Chambers.length) : Fin (K14N4Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K14N4_starts c)⟩

theorem K14N4_covered (c : Fin K14N4Chambers.length) :
    ∀ᵐ z : cube 3, openRoom (wallsOf (rowsOf 4 (K14N4Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K14N4Chambers.getD c.val ⟨[], []⟩) (K14N4_cell c) b).v) :=
  K14N4_cover c (K14N4_start c)

#print axioms K14N4_starts
#print axioms K14N4_covered
#print axioms K14N4_cell

theorem K14N4_glue (c : Fin K14N4Chambers.length)
    (a : Fin (K14N4Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 3)} (hD : MeasurableSet D) (hi : FiniteKK 14 3)
    (hc : ∀ᵐ y : cube 3, y ∈ D → densityKK 14 y ≠ 0 →
      openRoom (wallsOf (rowsOf 4 (K14N4Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K14N4Chambers.getD c.val ⟨[], []⟩).cells.length → cube 4)
    (B : Fin (K14N4Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 14 D (cellOf (K14N4Chambers.getD c.val ⟨[], []⟩) (K14N4_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K14N4Chambers.getD c.val ⟨[], []⟩) (K14N4_cell c) b).v (hh b) (B b)) :
    sheet 14 D ≤ ∑ b, jac (cellOf (K14N4Chambers.getD c.val ⟨[], []⟩) (K14N4_cell c) b).v *
      (normVol 3 * B b) :=
  chamber_sheet (k := 14) (n := 3) (by decide) (K14N4Chambers.getD c.val ⟨[], []⟩) (K14N4_cell c) a hD hi hc hh B htr hp

#print axioms K14N4_glue

theorem K14N4_glue_total {D : Set (cube 3)} (hD : MeasurableSet D)
    (hi : FiniteKK 14 3)
    (E : Fin K14N4Chambers.length → Set (cube 3)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 3, y ∈ D → densityKK 14 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 3, y ∈ E c → densityKK 14 y ≠ 0 →
      openRoom (wallsOf (rowsOf 4 (K14N4Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K14N4Chambers.getD c.val ⟨[], []⟩).cells.length → cube 4)
    (B : ∀ c, Fin (K14N4Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 14 (E c) (cellOf (K14N4Chambers.getD c.val ⟨[], []⟩) (K14N4_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K14N4Chambers.getD c.val ⟨[], []⟩) (K14N4_cell c) b).v (hh c b) (B c b)) :
    sheet 14 D ≤ ∑ c, ∑ b, jac (cellOf (K14N4Chambers.getD c.val ⟨[], []⟩) (K14N4_cell c) b).v *
      (normVol 3 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 14) (n := 3) (by decide) (K14N4Chambers.getD c.val ⟨[], []⟩) (K14N4_cell c) (K14N4_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K14N4_glue_total

/-! ### (k,N) = (14,5), 18 chambers -/

theorem K14N5_starts : allFin K14N5Chambers.length
    (fun c => decide (0 < (K14N5Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K14N5_start (c : Fin K14N5Chambers.length) : Fin (K14N5Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K14N5_starts c)⟩

theorem K14N5_covered (c : Fin K14N5Chambers.length) :
    ∀ᵐ z : cube 4, openRoom (wallsOf (rowsOf 5 (K14N5Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K14N5Chambers.getD c.val ⟨[], []⟩) (K14N5_cell c) b).v) :=
  K14N5_cover c (K14N5_start c)

#print axioms K14N5_starts
#print axioms K14N5_covered
#print axioms K14N5_cell

theorem K14N5_glue (c : Fin K14N5Chambers.length)
    (a : Fin (K14N5Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 4)} (hD : MeasurableSet D) (hi : FiniteKK 14 4)
    (hc : ∀ᵐ y : cube 4, y ∈ D → densityKK 14 y ≠ 0 →
      openRoom (wallsOf (rowsOf 5 (K14N5Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K14N5Chambers.getD c.val ⟨[], []⟩).cells.length → cube 5)
    (B : Fin (K14N5Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 14 D (cellOf (K14N5Chambers.getD c.val ⟨[], []⟩) (K14N5_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K14N5Chambers.getD c.val ⟨[], []⟩) (K14N5_cell c) b).v (hh b) (B b)) :
    sheet 14 D ≤ ∑ b, jac (cellOf (K14N5Chambers.getD c.val ⟨[], []⟩) (K14N5_cell c) b).v *
      (normVol 4 * B b) :=
  chamber_sheet (k := 14) (n := 4) (by decide) (K14N5Chambers.getD c.val ⟨[], []⟩) (K14N5_cell c) a hD hi hc hh B htr hp

#print axioms K14N5_glue

theorem K14N5_glue_total {D : Set (cube 4)} (hD : MeasurableSet D)
    (hi : FiniteKK 14 4)
    (E : Fin K14N5Chambers.length → Set (cube 4)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 4, y ∈ D → densityKK 14 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 4, y ∈ E c → densityKK 14 y ≠ 0 →
      openRoom (wallsOf (rowsOf 5 (K14N5Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K14N5Chambers.getD c.val ⟨[], []⟩).cells.length → cube 5)
    (B : ∀ c, Fin (K14N5Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 14 (E c) (cellOf (K14N5Chambers.getD c.val ⟨[], []⟩) (K14N5_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K14N5Chambers.getD c.val ⟨[], []⟩) (K14N5_cell c) b).v (hh c b) (B c b)) :
    sheet 14 D ≤ ∑ c, ∑ b, jac (cellOf (K14N5Chambers.getD c.val ⟨[], []⟩) (K14N5_cell c) b).v *
      (normVol 4 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 14) (n := 4) (by decide) (K14N5Chambers.getD c.val ⟨[], []⟩) (K14N5_cell c) (K14N5_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K14N5_glue_total

/-! ### (k,N) = (14,6), 1 chambers -/

theorem K14N6_starts : allFin K14N6Chambers.length
    (fun c => decide (0 < (K14N6Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K14N6_start (c : Fin K14N6Chambers.length) : Fin (K14N6Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K14N6_starts c)⟩

theorem K14N6_covered (c : Fin K14N6Chambers.length) :
    ∀ᵐ z : cube 5, openRoom (wallsOf (rowsOf 6 (K14N6Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K14N6Chambers.getD c.val ⟨[], []⟩) (K14N6_cell c) b).v) :=
  K14N6_cover c (K14N6_start c)

#print axioms K14N6_starts
#print axioms K14N6_covered
#print axioms K14N6_cell

theorem K14N6_glue (c : Fin K14N6Chambers.length)
    (a : Fin (K14N6Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 5)} (hD : MeasurableSet D) (hi : FiniteKK 14 5)
    (hc : ∀ᵐ y : cube 5, y ∈ D → densityKK 14 y ≠ 0 →
      openRoom (wallsOf (rowsOf 6 (K14N6Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K14N6Chambers.getD c.val ⟨[], []⟩).cells.length → cube 6)
    (B : Fin (K14N6Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 14 D (cellOf (K14N6Chambers.getD c.val ⟨[], []⟩) (K14N6_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K14N6Chambers.getD c.val ⟨[], []⟩) (K14N6_cell c) b).v (hh b) (B b)) :
    sheet 14 D ≤ ∑ b, jac (cellOf (K14N6Chambers.getD c.val ⟨[], []⟩) (K14N6_cell c) b).v *
      (normVol 5 * B b) :=
  chamber_sheet (k := 14) (n := 5) (by decide) (K14N6Chambers.getD c.val ⟨[], []⟩) (K14N6_cell c) a hD hi hc hh B htr hp

#print axioms K14N6_glue

theorem K14N6_glue_total {D : Set (cube 5)} (hD : MeasurableSet D)
    (hi : FiniteKK 14 5)
    (E : Fin K14N6Chambers.length → Set (cube 5)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 5, y ∈ D → densityKK 14 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 5, y ∈ E c → densityKK 14 y ≠ 0 →
      openRoom (wallsOf (rowsOf 6 (K14N6Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K14N6Chambers.getD c.val ⟨[], []⟩).cells.length → cube 6)
    (B : ∀ c, Fin (K14N6Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 14 (E c) (cellOf (K14N6Chambers.getD c.val ⟨[], []⟩) (K14N6_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K14N6Chambers.getD c.val ⟨[], []⟩) (K14N6_cell c) b).v (hh c b) (B c b)) :
    sheet 14 D ≤ ∑ c, ∑ b, jac (cellOf (K14N6Chambers.getD c.val ⟨[], []⟩) (K14N6_cell c) b).v *
      (normVol 5 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 14) (n := 5) (by decide) (K14N6Chambers.getD c.val ⟨[], []⟩) (K14N6_cell c) (K14N6_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K14N6_glue_total

/-! ### (k,N) = (14,7), 1 chambers -/

theorem K14N7_starts : allFin K14N7Chambers.length
    (fun c => decide (0 < (K14N7Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K14N7_start (c : Fin K14N7Chambers.length) : Fin (K14N7Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K14N7_starts c)⟩

theorem K14N7_covered (c : Fin K14N7Chambers.length) :
    ∀ᵐ z : cube 6, openRoom (wallsOf (rowsOf 7 (K14N7Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K14N7Chambers.getD c.val ⟨[], []⟩) (K14N7_cell c) b).v) :=
  K14N7_cover c (K14N7_start c)

#print axioms K14N7_starts
#print axioms K14N7_covered
#print axioms K14N7_cell

theorem K14N7_glue (c : Fin K14N7Chambers.length)
    (a : Fin (K14N7Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 6)} (hD : MeasurableSet D) (hi : FiniteKK 14 6)
    (hc : ∀ᵐ y : cube 6, y ∈ D → densityKK 14 y ≠ 0 →
      openRoom (wallsOf (rowsOf 7 (K14N7Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K14N7Chambers.getD c.val ⟨[], []⟩).cells.length → cube 7)
    (B : Fin (K14N7Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 14 D (cellOf (K14N7Chambers.getD c.val ⟨[], []⟩) (K14N7_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K14N7Chambers.getD c.val ⟨[], []⟩) (K14N7_cell c) b).v (hh b) (B b)) :
    sheet 14 D ≤ ∑ b, jac (cellOf (K14N7Chambers.getD c.val ⟨[], []⟩) (K14N7_cell c) b).v *
      (normVol 6 * B b) :=
  chamber_sheet (k := 14) (n := 6) (by decide) (K14N7Chambers.getD c.val ⟨[], []⟩) (K14N7_cell c) a hD hi hc hh B htr hp

#print axioms K14N7_glue

theorem K14N7_glue_total {D : Set (cube 6)} (hD : MeasurableSet D)
    (hi : FiniteKK 14 6)
    (E : Fin K14N7Chambers.length → Set (cube 6)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 6, y ∈ D → densityKK 14 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 6, y ∈ E c → densityKK 14 y ≠ 0 →
      openRoom (wallsOf (rowsOf 7 (K14N7Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K14N7Chambers.getD c.val ⟨[], []⟩).cells.length → cube 7)
    (B : ∀ c, Fin (K14N7Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 14 (E c) (cellOf (K14N7Chambers.getD c.val ⟨[], []⟩) (K14N7_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K14N7Chambers.getD c.val ⟨[], []⟩) (K14N7_cell c) b).v (hh c b) (B c b)) :
    sheet 14 D ≤ ∑ c, ∑ b, jac (cellOf (K14N7Chambers.getD c.val ⟨[], []⟩) (K14N7_cell c) b).v *
      (normVol 6 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 14) (n := 6) (by decide) (K14N7Chambers.getD c.val ⟨[], []⟩) (K14N7_cell c) (K14N7_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K14N7_glue_total

/-! ### (k,N) = (15,3), 3 chambers -/

theorem K15N3_starts : allFin K15N3Chambers.length
    (fun c => decide (0 < (K15N3Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K15N3_start (c : Fin K15N3Chambers.length) : Fin (K15N3Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K15N3_starts c)⟩

theorem K15N3_covered (c : Fin K15N3Chambers.length) :
    ∀ᵐ z : cube 2, openRoom (wallsOf (rowsOf 3 (K15N3Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K15N3Chambers.getD c.val ⟨[], []⟩) (K15N3_cell c) b).v) :=
  K15N3_cover c (K15N3_start c)

#print axioms K15N3_starts
#print axioms K15N3_covered
#print axioms K15N3_cell

theorem K15N3_glue (c : Fin K15N3Chambers.length)
    (a : Fin (K15N3Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 2)} (hD : MeasurableSet D) (hi : FiniteKK 15 2)
    (hc : ∀ᵐ y : cube 2, y ∈ D → densityKK 15 y ≠ 0 →
      openRoom (wallsOf (rowsOf 3 (K15N3Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K15N3Chambers.getD c.val ⟨[], []⟩).cells.length → cube 3)
    (B : Fin (K15N3Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 15 D (cellOf (K15N3Chambers.getD c.val ⟨[], []⟩) (K15N3_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K15N3Chambers.getD c.val ⟨[], []⟩) (K15N3_cell c) b).v (hh b) (B b)) :
    sheet 15 D ≤ ∑ b, jac (cellOf (K15N3Chambers.getD c.val ⟨[], []⟩) (K15N3_cell c) b).v *
      (normVol 2 * B b) :=
  chamber_sheet (k := 15) (n := 2) (by decide) (K15N3Chambers.getD c.val ⟨[], []⟩) (K15N3_cell c) a hD hi hc hh B htr hp

#print axioms K15N3_glue

theorem K15N3_glue_total {D : Set (cube 2)} (hD : MeasurableSet D)
    (hi : FiniteKK 15 2)
    (E : Fin K15N3Chambers.length → Set (cube 2)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 2, y ∈ D → densityKK 15 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 2, y ∈ E c → densityKK 15 y ≠ 0 →
      openRoom (wallsOf (rowsOf 3 (K15N3Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K15N3Chambers.getD c.val ⟨[], []⟩).cells.length → cube 3)
    (B : ∀ c, Fin (K15N3Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 15 (E c) (cellOf (K15N3Chambers.getD c.val ⟨[], []⟩) (K15N3_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K15N3Chambers.getD c.val ⟨[], []⟩) (K15N3_cell c) b).v (hh c b) (B c b)) :
    sheet 15 D ≤ ∑ c, ∑ b, jac (cellOf (K15N3Chambers.getD c.val ⟨[], []⟩) (K15N3_cell c) b).v *
      (normVol 2 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 15) (n := 2) (by decide) (K15N3Chambers.getD c.val ⟨[], []⟩) (K15N3_cell c) (K15N3_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K15N3_glue_total

/-! ### (k,N) = (15,4), 10 chambers -/

theorem K15N4_starts : allFin K15N4Chambers.length
    (fun c => decide (0 < (K15N4Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K15N4_start (c : Fin K15N4Chambers.length) : Fin (K15N4Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K15N4_starts c)⟩

theorem K15N4_covered (c : Fin K15N4Chambers.length) :
    ∀ᵐ z : cube 3, openRoom (wallsOf (rowsOf 4 (K15N4Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K15N4Chambers.getD c.val ⟨[], []⟩) (K15N4_cell c) b).v) :=
  K15N4_cover c (K15N4_start c)

#print axioms K15N4_starts
#print axioms K15N4_covered
#print axioms K15N4_cell

theorem K15N4_glue (c : Fin K15N4Chambers.length)
    (a : Fin (K15N4Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 3)} (hD : MeasurableSet D) (hi : FiniteKK 15 3)
    (hc : ∀ᵐ y : cube 3, y ∈ D → densityKK 15 y ≠ 0 →
      openRoom (wallsOf (rowsOf 4 (K15N4Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K15N4Chambers.getD c.val ⟨[], []⟩).cells.length → cube 4)
    (B : Fin (K15N4Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 15 D (cellOf (K15N4Chambers.getD c.val ⟨[], []⟩) (K15N4_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K15N4Chambers.getD c.val ⟨[], []⟩) (K15N4_cell c) b).v (hh b) (B b)) :
    sheet 15 D ≤ ∑ b, jac (cellOf (K15N4Chambers.getD c.val ⟨[], []⟩) (K15N4_cell c) b).v *
      (normVol 3 * B b) :=
  chamber_sheet (k := 15) (n := 3) (by decide) (K15N4Chambers.getD c.val ⟨[], []⟩) (K15N4_cell c) a hD hi hc hh B htr hp

#print axioms K15N4_glue

theorem K15N4_glue_total {D : Set (cube 3)} (hD : MeasurableSet D)
    (hi : FiniteKK 15 3)
    (E : Fin K15N4Chambers.length → Set (cube 3)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 3, y ∈ D → densityKK 15 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 3, y ∈ E c → densityKK 15 y ≠ 0 →
      openRoom (wallsOf (rowsOf 4 (K15N4Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K15N4Chambers.getD c.val ⟨[], []⟩).cells.length → cube 4)
    (B : ∀ c, Fin (K15N4Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 15 (E c) (cellOf (K15N4Chambers.getD c.val ⟨[], []⟩) (K15N4_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K15N4Chambers.getD c.val ⟨[], []⟩) (K15N4_cell c) b).v (hh c b) (B c b)) :
    sheet 15 D ≤ ∑ c, ∑ b, jac (cellOf (K15N4Chambers.getD c.val ⟨[], []⟩) (K15N4_cell c) b).v *
      (normVol 3 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 15) (n := 3) (by decide) (K15N4Chambers.getD c.val ⟨[], []⟩) (K15N4_cell c) (K15N4_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K15N4_glue_total

/-! ### (k,N) = (15,5), 15 chambers -/

theorem K15N5_starts : allFin K15N5Chambers.length
    (fun c => decide (0 < (K15N5Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K15N5_start (c : Fin K15N5Chambers.length) : Fin (K15N5Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K15N5_starts c)⟩

theorem K15N5_covered (c : Fin K15N5Chambers.length) :
    ∀ᵐ z : cube 4, openRoom (wallsOf (rowsOf 5 (K15N5Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K15N5Chambers.getD c.val ⟨[], []⟩) (K15N5_cell c) b).v) :=
  K15N5_cover c (K15N5_start c)

#print axioms K15N5_starts
#print axioms K15N5_covered
#print axioms K15N5_cell

theorem K15N5_glue (c : Fin K15N5Chambers.length)
    (a : Fin (K15N5Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 4)} (hD : MeasurableSet D) (hi : FiniteKK 15 4)
    (hc : ∀ᵐ y : cube 4, y ∈ D → densityKK 15 y ≠ 0 →
      openRoom (wallsOf (rowsOf 5 (K15N5Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K15N5Chambers.getD c.val ⟨[], []⟩).cells.length → cube 5)
    (B : Fin (K15N5Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 15 D (cellOf (K15N5Chambers.getD c.val ⟨[], []⟩) (K15N5_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K15N5Chambers.getD c.val ⟨[], []⟩) (K15N5_cell c) b).v (hh b) (B b)) :
    sheet 15 D ≤ ∑ b, jac (cellOf (K15N5Chambers.getD c.val ⟨[], []⟩) (K15N5_cell c) b).v *
      (normVol 4 * B b) :=
  chamber_sheet (k := 15) (n := 4) (by decide) (K15N5Chambers.getD c.val ⟨[], []⟩) (K15N5_cell c) a hD hi hc hh B htr hp

#print axioms K15N5_glue

theorem K15N5_glue_total {D : Set (cube 4)} (hD : MeasurableSet D)
    (hi : FiniteKK 15 4)
    (E : Fin K15N5Chambers.length → Set (cube 4)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 4, y ∈ D → densityKK 15 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 4, y ∈ E c → densityKK 15 y ≠ 0 →
      openRoom (wallsOf (rowsOf 5 (K15N5Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K15N5Chambers.getD c.val ⟨[], []⟩).cells.length → cube 5)
    (B : ∀ c, Fin (K15N5Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 15 (E c) (cellOf (K15N5Chambers.getD c.val ⟨[], []⟩) (K15N5_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K15N5Chambers.getD c.val ⟨[], []⟩) (K15N5_cell c) b).v (hh c b) (B c b)) :
    sheet 15 D ≤ ∑ c, ∑ b, jac (cellOf (K15N5Chambers.getD c.val ⟨[], []⟩) (K15N5_cell c) b).v *
      (normVol 4 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 15) (n := 4) (by decide) (K15N5Chambers.getD c.val ⟨[], []⟩) (K15N5_cell c) (K15N5_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K15N5_glue_total

/-! ### (k,N) = (15,6), 1 chambers -/

theorem K15N6_starts : allFin K15N6Chambers.length
    (fun c => decide (0 < (K15N6Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K15N6_start (c : Fin K15N6Chambers.length) : Fin (K15N6Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K15N6_starts c)⟩

theorem K15N6_covered (c : Fin K15N6Chambers.length) :
    ∀ᵐ z : cube 5, openRoom (wallsOf (rowsOf 6 (K15N6Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K15N6Chambers.getD c.val ⟨[], []⟩) (K15N6_cell c) b).v) :=
  K15N6_cover c (K15N6_start c)

#print axioms K15N6_starts
#print axioms K15N6_covered
#print axioms K15N6_cell

theorem K15N6_glue (c : Fin K15N6Chambers.length)
    (a : Fin (K15N6Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 5)} (hD : MeasurableSet D) (hi : FiniteKK 15 5)
    (hc : ∀ᵐ y : cube 5, y ∈ D → densityKK 15 y ≠ 0 →
      openRoom (wallsOf (rowsOf 6 (K15N6Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K15N6Chambers.getD c.val ⟨[], []⟩).cells.length → cube 6)
    (B : Fin (K15N6Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 15 D (cellOf (K15N6Chambers.getD c.val ⟨[], []⟩) (K15N6_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K15N6Chambers.getD c.val ⟨[], []⟩) (K15N6_cell c) b).v (hh b) (B b)) :
    sheet 15 D ≤ ∑ b, jac (cellOf (K15N6Chambers.getD c.val ⟨[], []⟩) (K15N6_cell c) b).v *
      (normVol 5 * B b) :=
  chamber_sheet (k := 15) (n := 5) (by decide) (K15N6Chambers.getD c.val ⟨[], []⟩) (K15N6_cell c) a hD hi hc hh B htr hp

#print axioms K15N6_glue

theorem K15N6_glue_total {D : Set (cube 5)} (hD : MeasurableSet D)
    (hi : FiniteKK 15 5)
    (E : Fin K15N6Chambers.length → Set (cube 5)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 5, y ∈ D → densityKK 15 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 5, y ∈ E c → densityKK 15 y ≠ 0 →
      openRoom (wallsOf (rowsOf 6 (K15N6Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K15N6Chambers.getD c.val ⟨[], []⟩).cells.length → cube 6)
    (B : ∀ c, Fin (K15N6Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 15 (E c) (cellOf (K15N6Chambers.getD c.val ⟨[], []⟩) (K15N6_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K15N6Chambers.getD c.val ⟨[], []⟩) (K15N6_cell c) b).v (hh c b) (B c b)) :
    sheet 15 D ≤ ∑ c, ∑ b, jac (cellOf (K15N6Chambers.getD c.val ⟨[], []⟩) (K15N6_cell c) b).v *
      (normVol 5 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 15) (n := 5) (by decide) (K15N6Chambers.getD c.val ⟨[], []⟩) (K15N6_cell c) (K15N6_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K15N6_glue_total

/-! ### (k,N) = (15,7), 1 chambers -/

theorem K15N7_starts : allFin K15N7Chambers.length
    (fun c => decide (0 < (K15N7Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K15N7_start (c : Fin K15N7Chambers.length) : Fin (K15N7Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K15N7_starts c)⟩

theorem K15N7_covered (c : Fin K15N7Chambers.length) :
    ∀ᵐ z : cube 6, openRoom (wallsOf (rowsOf 7 (K15N7Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K15N7Chambers.getD c.val ⟨[], []⟩) (K15N7_cell c) b).v) :=
  K15N7_cover c (K15N7_start c)

#print axioms K15N7_starts
#print axioms K15N7_covered
#print axioms K15N7_cell

theorem K15N7_glue (c : Fin K15N7Chambers.length)
    (a : Fin (K15N7Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 6)} (hD : MeasurableSet D) (hi : FiniteKK 15 6)
    (hc : ∀ᵐ y : cube 6, y ∈ D → densityKK 15 y ≠ 0 →
      openRoom (wallsOf (rowsOf 7 (K15N7Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K15N7Chambers.getD c.val ⟨[], []⟩).cells.length → cube 7)
    (B : Fin (K15N7Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 15 D (cellOf (K15N7Chambers.getD c.val ⟨[], []⟩) (K15N7_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K15N7Chambers.getD c.val ⟨[], []⟩) (K15N7_cell c) b).v (hh b) (B b)) :
    sheet 15 D ≤ ∑ b, jac (cellOf (K15N7Chambers.getD c.val ⟨[], []⟩) (K15N7_cell c) b).v *
      (normVol 6 * B b) :=
  chamber_sheet (k := 15) (n := 6) (by decide) (K15N7Chambers.getD c.val ⟨[], []⟩) (K15N7_cell c) a hD hi hc hh B htr hp

#print axioms K15N7_glue

theorem K15N7_glue_total {D : Set (cube 6)} (hD : MeasurableSet D)
    (hi : FiniteKK 15 6)
    (E : Fin K15N7Chambers.length → Set (cube 6)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 6, y ∈ D → densityKK 15 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 6, y ∈ E c → densityKK 15 y ≠ 0 →
      openRoom (wallsOf (rowsOf 7 (K15N7Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K15N7Chambers.getD c.val ⟨[], []⟩).cells.length → cube 7)
    (B : ∀ c, Fin (K15N7Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 15 (E c) (cellOf (K15N7Chambers.getD c.val ⟨[], []⟩) (K15N7_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K15N7Chambers.getD c.val ⟨[], []⟩) (K15N7_cell c) b).v (hh c b) (B c b)) :
    sheet 15 D ≤ ∑ c, ∑ b, jac (cellOf (K15N7Chambers.getD c.val ⟨[], []⟩) (K15N7_cell c) b).v *
      (normVol 6 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 15) (n := 6) (by decide) (K15N7Chambers.getD c.val ⟨[], []⟩) (K15N7_cell c) (K15N7_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K15N7_glue_total

/-! ### (k,N) = (16,3), 3 chambers -/

theorem K16N3_starts : allFin K16N3Chambers.length
    (fun c => decide (0 < (K16N3Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K16N3_start (c : Fin K16N3Chambers.length) : Fin (K16N3Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K16N3_starts c)⟩

theorem K16N3_covered (c : Fin K16N3Chambers.length) :
    ∀ᵐ z : cube 2, openRoom (wallsOf (rowsOf 3 (K16N3Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K16N3Chambers.getD c.val ⟨[], []⟩) (K16N3_cell c) b).v) :=
  K16N3_cover c (K16N3_start c)

#print axioms K16N3_starts
#print axioms K16N3_covered
#print axioms K16N3_cell

theorem K16N3_glue (c : Fin K16N3Chambers.length)
    (a : Fin (K16N3Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 2)} (hD : MeasurableSet D) (hi : FiniteKK 16 2)
    (hc : ∀ᵐ y : cube 2, y ∈ D → densityKK 16 y ≠ 0 →
      openRoom (wallsOf (rowsOf 3 (K16N3Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K16N3Chambers.getD c.val ⟨[], []⟩).cells.length → cube 3)
    (B : Fin (K16N3Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 16 D (cellOf (K16N3Chambers.getD c.val ⟨[], []⟩) (K16N3_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K16N3Chambers.getD c.val ⟨[], []⟩) (K16N3_cell c) b).v (hh b) (B b)) :
    sheet 16 D ≤ ∑ b, jac (cellOf (K16N3Chambers.getD c.val ⟨[], []⟩) (K16N3_cell c) b).v *
      (normVol 2 * B b) :=
  chamber_sheet (k := 16) (n := 2) (by decide) (K16N3Chambers.getD c.val ⟨[], []⟩) (K16N3_cell c) a hD hi hc hh B htr hp

#print axioms K16N3_glue

theorem K16N3_glue_total {D : Set (cube 2)} (hD : MeasurableSet D)
    (hi : FiniteKK 16 2)
    (E : Fin K16N3Chambers.length → Set (cube 2)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 2, y ∈ D → densityKK 16 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 2, y ∈ E c → densityKK 16 y ≠ 0 →
      openRoom (wallsOf (rowsOf 3 (K16N3Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K16N3Chambers.getD c.val ⟨[], []⟩).cells.length → cube 3)
    (B : ∀ c, Fin (K16N3Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 16 (E c) (cellOf (K16N3Chambers.getD c.val ⟨[], []⟩) (K16N3_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K16N3Chambers.getD c.val ⟨[], []⟩) (K16N3_cell c) b).v (hh c b) (B c b)) :
    sheet 16 D ≤ ∑ c, ∑ b, jac (cellOf (K16N3Chambers.getD c.val ⟨[], []⟩) (K16N3_cell c) b).v *
      (normVol 2 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 16) (n := 2) (by decide) (K16N3Chambers.getD c.val ⟨[], []⟩) (K16N3_cell c) (K16N3_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K16N3_glue_total

/-! ### (k,N) = (16,4), 10 chambers -/

theorem K16N4_starts : allFin K16N4Chambers.length
    (fun c => decide (0 < (K16N4Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K16N4_start (c : Fin K16N4Chambers.length) : Fin (K16N4Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K16N4_starts c)⟩

theorem K16N4_covered (c : Fin K16N4Chambers.length) :
    ∀ᵐ z : cube 3, openRoom (wallsOf (rowsOf 4 (K16N4Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K16N4Chambers.getD c.val ⟨[], []⟩) (K16N4_cell c) b).v) :=
  K16N4_cover c (K16N4_start c)

#print axioms K16N4_starts
#print axioms K16N4_covered
#print axioms K16N4_cell

theorem K16N4_glue (c : Fin K16N4Chambers.length)
    (a : Fin (K16N4Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 3)} (hD : MeasurableSet D) (hi : FiniteKK 16 3)
    (hc : ∀ᵐ y : cube 3, y ∈ D → densityKK 16 y ≠ 0 →
      openRoom (wallsOf (rowsOf 4 (K16N4Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K16N4Chambers.getD c.val ⟨[], []⟩).cells.length → cube 4)
    (B : Fin (K16N4Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 16 D (cellOf (K16N4Chambers.getD c.val ⟨[], []⟩) (K16N4_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K16N4Chambers.getD c.val ⟨[], []⟩) (K16N4_cell c) b).v (hh b) (B b)) :
    sheet 16 D ≤ ∑ b, jac (cellOf (K16N4Chambers.getD c.val ⟨[], []⟩) (K16N4_cell c) b).v *
      (normVol 3 * B b) :=
  chamber_sheet (k := 16) (n := 3) (by decide) (K16N4Chambers.getD c.val ⟨[], []⟩) (K16N4_cell c) a hD hi hc hh B htr hp

#print axioms K16N4_glue

theorem K16N4_glue_total {D : Set (cube 3)} (hD : MeasurableSet D)
    (hi : FiniteKK 16 3)
    (E : Fin K16N4Chambers.length → Set (cube 3)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 3, y ∈ D → densityKK 16 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 3, y ∈ E c → densityKK 16 y ≠ 0 →
      openRoom (wallsOf (rowsOf 4 (K16N4Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K16N4Chambers.getD c.val ⟨[], []⟩).cells.length → cube 4)
    (B : ∀ c, Fin (K16N4Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 16 (E c) (cellOf (K16N4Chambers.getD c.val ⟨[], []⟩) (K16N4_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K16N4Chambers.getD c.val ⟨[], []⟩) (K16N4_cell c) b).v (hh c b) (B c b)) :
    sheet 16 D ≤ ∑ c, ∑ b, jac (cellOf (K16N4Chambers.getD c.val ⟨[], []⟩) (K16N4_cell c) b).v *
      (normVol 3 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 16) (n := 3) (by decide) (K16N4Chambers.getD c.val ⟨[], []⟩) (K16N4_cell c) (K16N4_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K16N4_glue_total

/-! ### (k,N) = (16,5), 17 chambers -/

theorem K16N5_starts : allFin K16N5Chambers.length
    (fun c => decide (0 < (K16N5Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K16N5_start (c : Fin K16N5Chambers.length) : Fin (K16N5Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K16N5_starts c)⟩

theorem K16N5_covered (c : Fin K16N5Chambers.length) :
    ∀ᵐ z : cube 4, openRoom (wallsOf (rowsOf 5 (K16N5Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K16N5Chambers.getD c.val ⟨[], []⟩) (K16N5_cell c) b).v) :=
  K16N5_cover c (K16N5_start c)

#print axioms K16N5_starts
#print axioms K16N5_covered
#print axioms K16N5_cell

theorem K16N5_glue (c : Fin K16N5Chambers.length)
    (a : Fin (K16N5Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 4)} (hD : MeasurableSet D) (hi : FiniteKK 16 4)
    (hc : ∀ᵐ y : cube 4, y ∈ D → densityKK 16 y ≠ 0 →
      openRoom (wallsOf (rowsOf 5 (K16N5Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K16N5Chambers.getD c.val ⟨[], []⟩).cells.length → cube 5)
    (B : Fin (K16N5Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 16 D (cellOf (K16N5Chambers.getD c.val ⟨[], []⟩) (K16N5_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K16N5Chambers.getD c.val ⟨[], []⟩) (K16N5_cell c) b).v (hh b) (B b)) :
    sheet 16 D ≤ ∑ b, jac (cellOf (K16N5Chambers.getD c.val ⟨[], []⟩) (K16N5_cell c) b).v *
      (normVol 4 * B b) :=
  chamber_sheet (k := 16) (n := 4) (by decide) (K16N5Chambers.getD c.val ⟨[], []⟩) (K16N5_cell c) a hD hi hc hh B htr hp

#print axioms K16N5_glue

theorem K16N5_glue_total {D : Set (cube 4)} (hD : MeasurableSet D)
    (hi : FiniteKK 16 4)
    (E : Fin K16N5Chambers.length → Set (cube 4)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 4, y ∈ D → densityKK 16 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 4, y ∈ E c → densityKK 16 y ≠ 0 →
      openRoom (wallsOf (rowsOf 5 (K16N5Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K16N5Chambers.getD c.val ⟨[], []⟩).cells.length → cube 5)
    (B : ∀ c, Fin (K16N5Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 16 (E c) (cellOf (K16N5Chambers.getD c.val ⟨[], []⟩) (K16N5_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K16N5Chambers.getD c.val ⟨[], []⟩) (K16N5_cell c) b).v (hh c b) (B c b)) :
    sheet 16 D ≤ ∑ c, ∑ b, jac (cellOf (K16N5Chambers.getD c.val ⟨[], []⟩) (K16N5_cell c) b).v *
      (normVol 4 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 16) (n := 4) (by decide) (K16N5Chambers.getD c.val ⟨[], []⟩) (K16N5_cell c) (K16N5_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K16N5_glue_total

/-! ### (k,N) = (16,6), 4 chambers -/

theorem K16N6_starts : allFin K16N6Chambers.length
    (fun c => decide (0 < (K16N6Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K16N6_start (c : Fin K16N6Chambers.length) : Fin (K16N6Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K16N6_starts c)⟩

theorem K16N6_covered (c : Fin K16N6Chambers.length) :
    ∀ᵐ z : cube 5, openRoom (wallsOf (rowsOf 6 (K16N6Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K16N6Chambers.getD c.val ⟨[], []⟩) (K16N6_cell c) b).v) :=
  K16N6_cover c (K16N6_start c)

#print axioms K16N6_starts
#print axioms K16N6_covered
#print axioms K16N6_cell

theorem K16N6_glue (c : Fin K16N6Chambers.length)
    (a : Fin (K16N6Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 5)} (hD : MeasurableSet D) (hi : FiniteKK 16 5)
    (hc : ∀ᵐ y : cube 5, y ∈ D → densityKK 16 y ≠ 0 →
      openRoom (wallsOf (rowsOf 6 (K16N6Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K16N6Chambers.getD c.val ⟨[], []⟩).cells.length → cube 6)
    (B : Fin (K16N6Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 16 D (cellOf (K16N6Chambers.getD c.val ⟨[], []⟩) (K16N6_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K16N6Chambers.getD c.val ⟨[], []⟩) (K16N6_cell c) b).v (hh b) (B b)) :
    sheet 16 D ≤ ∑ b, jac (cellOf (K16N6Chambers.getD c.val ⟨[], []⟩) (K16N6_cell c) b).v *
      (normVol 5 * B b) :=
  chamber_sheet (k := 16) (n := 5) (by decide) (K16N6Chambers.getD c.val ⟨[], []⟩) (K16N6_cell c) a hD hi hc hh B htr hp

#print axioms K16N6_glue

theorem K16N6_glue_total {D : Set (cube 5)} (hD : MeasurableSet D)
    (hi : FiniteKK 16 5)
    (E : Fin K16N6Chambers.length → Set (cube 5)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 5, y ∈ D → densityKK 16 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 5, y ∈ E c → densityKK 16 y ≠ 0 →
      openRoom (wallsOf (rowsOf 6 (K16N6Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K16N6Chambers.getD c.val ⟨[], []⟩).cells.length → cube 6)
    (B : ∀ c, Fin (K16N6Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 16 (E c) (cellOf (K16N6Chambers.getD c.val ⟨[], []⟩) (K16N6_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K16N6Chambers.getD c.val ⟨[], []⟩) (K16N6_cell c) b).v (hh c b) (B c b)) :
    sheet 16 D ≤ ∑ c, ∑ b, jac (cellOf (K16N6Chambers.getD c.val ⟨[], []⟩) (K16N6_cell c) b).v *
      (normVol 5 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 16) (n := 5) (by decide) (K16N6Chambers.getD c.val ⟨[], []⟩) (K16N6_cell c) (K16N6_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K16N6_glue_total

/-! ### (k,N) = (16,7), 3 chambers -/

theorem K16N7_starts : allFin K16N7Chambers.length
    (fun c => decide (0 < (K16N7Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K16N7_start (c : Fin K16N7Chambers.length) : Fin (K16N7Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K16N7_starts c)⟩

theorem K16N7_covered (c : Fin K16N7Chambers.length) :
    ∀ᵐ z : cube 6, openRoom (wallsOf (rowsOf 7 (K16N7Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K16N7Chambers.getD c.val ⟨[], []⟩) (K16N7_cell c) b).v) :=
  K16N7_cover c (K16N7_start c)

#print axioms K16N7_starts
#print axioms K16N7_covered
#print axioms K16N7_cell

theorem K16N7_glue (c : Fin K16N7Chambers.length)
    (a : Fin (K16N7Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 6)} (hD : MeasurableSet D) (hi : FiniteKK 16 6)
    (hc : ∀ᵐ y : cube 6, y ∈ D → densityKK 16 y ≠ 0 →
      openRoom (wallsOf (rowsOf 7 (K16N7Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K16N7Chambers.getD c.val ⟨[], []⟩).cells.length → cube 7)
    (B : Fin (K16N7Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 16 D (cellOf (K16N7Chambers.getD c.val ⟨[], []⟩) (K16N7_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K16N7Chambers.getD c.val ⟨[], []⟩) (K16N7_cell c) b).v (hh b) (B b)) :
    sheet 16 D ≤ ∑ b, jac (cellOf (K16N7Chambers.getD c.val ⟨[], []⟩) (K16N7_cell c) b).v *
      (normVol 6 * B b) :=
  chamber_sheet (k := 16) (n := 6) (by decide) (K16N7Chambers.getD c.val ⟨[], []⟩) (K16N7_cell c) a hD hi hc hh B htr hp

#print axioms K16N7_glue

theorem K16N7_glue_total {D : Set (cube 6)} (hD : MeasurableSet D)
    (hi : FiniteKK 16 6)
    (E : Fin K16N7Chambers.length → Set (cube 6)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 6, y ∈ D → densityKK 16 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 6, y ∈ E c → densityKK 16 y ≠ 0 →
      openRoom (wallsOf (rowsOf 7 (K16N7Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K16N7Chambers.getD c.val ⟨[], []⟩).cells.length → cube 7)
    (B : ∀ c, Fin (K16N7Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 16 (E c) (cellOf (K16N7Chambers.getD c.val ⟨[], []⟩) (K16N7_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K16N7Chambers.getD c.val ⟨[], []⟩) (K16N7_cell c) b).v (hh c b) (B c b)) :
    sheet 16 D ≤ ∑ c, ∑ b, jac (cellOf (K16N7Chambers.getD c.val ⟨[], []⟩) (K16N7_cell c) b).v *
      (normVol 6 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 16) (n := 6) (by decide) (K16N7Chambers.getD c.val ⟨[], []⟩) (K16N7_cell c) (K16N7_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K16N7_glue_total

/-! ### (k,N) = (16,8), 1 chambers -/

theorem K16N8_starts : allFin K16N8Chambers.length
    (fun c => decide (0 < (K16N8Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K16N8_start (c : Fin K16N8Chambers.length) : Fin (K16N8Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K16N8_starts c)⟩

theorem K16N8_covered (c : Fin K16N8Chambers.length) :
    ∀ᵐ z : cube 7, openRoom (wallsOf (rowsOf 8 (K16N8Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K16N8Chambers.getD c.val ⟨[], []⟩) (K16N8_cell c) b).v) :=
  K16N8_cover c (K16N8_start c)

#print axioms K16N8_starts
#print axioms K16N8_covered
#print axioms K16N8_cell

theorem K16N8_glue (c : Fin K16N8Chambers.length)
    (a : Fin (K16N8Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 7)} (hD : MeasurableSet D) (hi : FiniteKK 16 7)
    (hc : ∀ᵐ y : cube 7, y ∈ D → densityKK 16 y ≠ 0 →
      openRoom (wallsOf (rowsOf 8 (K16N8Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K16N8Chambers.getD c.val ⟨[], []⟩).cells.length → cube 8)
    (B : Fin (K16N8Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 16 D (cellOf (K16N8Chambers.getD c.val ⟨[], []⟩) (K16N8_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K16N8Chambers.getD c.val ⟨[], []⟩) (K16N8_cell c) b).v (hh b) (B b)) :
    sheet 16 D ≤ ∑ b, jac (cellOf (K16N8Chambers.getD c.val ⟨[], []⟩) (K16N8_cell c) b).v *
      (normVol 7 * B b) :=
  chamber_sheet (k := 16) (n := 7) (by decide) (K16N8Chambers.getD c.val ⟨[], []⟩) (K16N8_cell c) a hD hi hc hh B htr hp

#print axioms K16N8_glue

theorem K16N8_glue_total {D : Set (cube 7)} (hD : MeasurableSet D)
    (hi : FiniteKK 16 7)
    (E : Fin K16N8Chambers.length → Set (cube 7)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 7, y ∈ D → densityKK 16 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 7, y ∈ E c → densityKK 16 y ≠ 0 →
      openRoom (wallsOf (rowsOf 8 (K16N8Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K16N8Chambers.getD c.val ⟨[], []⟩).cells.length → cube 8)
    (B : ∀ c, Fin (K16N8Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 16 (E c) (cellOf (K16N8Chambers.getD c.val ⟨[], []⟩) (K16N8_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K16N8Chambers.getD c.val ⟨[], []⟩) (K16N8_cell c) b).v (hh c b) (B c b)) :
    sheet 16 D ≤ ∑ c, ∑ b, jac (cellOf (K16N8Chambers.getD c.val ⟨[], []⟩) (K16N8_cell c) b).v *
      (normVol 7 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 16) (n := 7) (by decide) (K16N8Chambers.getD c.val ⟨[], []⟩) (K16N8_cell c) (K16N8_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K16N8_glue_total

/-! ### (k,N) = (16,9), 1 chambers -/

theorem K16N9_starts : allFin K16N9Chambers.length
    (fun c => decide (0 < (K16N9Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K16N9_start (c : Fin K16N9Chambers.length) : Fin (K16N9Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K16N9_starts c)⟩

theorem K16N9_covered (c : Fin K16N9Chambers.length) :
    ∀ᵐ z : cube 8, openRoom (wallsOf (rowsOf 9 (K16N9Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K16N9Chambers.getD c.val ⟨[], []⟩) (K16N9_cell c) b).v) :=
  K16N9_cover c (K16N9_start c)

#print axioms K16N9_starts
#print axioms K16N9_covered
#print axioms K16N9_cell

theorem K16N9_glue (c : Fin K16N9Chambers.length)
    (a : Fin (K16N9Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 8)} (hD : MeasurableSet D) (hi : FiniteKK 16 8)
    (hc : ∀ᵐ y : cube 8, y ∈ D → densityKK 16 y ≠ 0 →
      openRoom (wallsOf (rowsOf 9 (K16N9Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K16N9Chambers.getD c.val ⟨[], []⟩).cells.length → cube 9)
    (B : Fin (K16N9Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 16 D (cellOf (K16N9Chambers.getD c.val ⟨[], []⟩) (K16N9_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K16N9Chambers.getD c.val ⟨[], []⟩) (K16N9_cell c) b).v (hh b) (B b)) :
    sheet 16 D ≤ ∑ b, jac (cellOf (K16N9Chambers.getD c.val ⟨[], []⟩) (K16N9_cell c) b).v *
      (normVol 8 * B b) :=
  chamber_sheet (k := 16) (n := 8) (by decide) (K16N9Chambers.getD c.val ⟨[], []⟩) (K16N9_cell c) a hD hi hc hh B htr hp

#print axioms K16N9_glue

theorem K16N9_glue_total {D : Set (cube 8)} (hD : MeasurableSet D)
    (hi : FiniteKK 16 8)
    (E : Fin K16N9Chambers.length → Set (cube 8)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 8, y ∈ D → densityKK 16 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 8, y ∈ E c → densityKK 16 y ≠ 0 →
      openRoom (wallsOf (rowsOf 9 (K16N9Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K16N9Chambers.getD c.val ⟨[], []⟩).cells.length → cube 9)
    (B : ∀ c, Fin (K16N9Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 16 (E c) (cellOf (K16N9Chambers.getD c.val ⟨[], []⟩) (K16N9_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K16N9Chambers.getD c.val ⟨[], []⟩) (K16N9_cell c) b).v (hh c b) (B c b)) :
    sheet 16 D ≤ ∑ c, ∑ b, jac (cellOf (K16N9Chambers.getD c.val ⟨[], []⟩) (K16N9_cell c) b).v *
      (normVol 8 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 16) (n := 8) (by decide) (K16N9Chambers.getD c.val ⟨[], []⟩) (K16N9_cell c) (K16N9_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K16N9_glue_total

/-! ### (k,N) = (17,3), 3 chambers -/

theorem K17N3_starts : allFin K17N3Chambers.length
    (fun c => decide (0 < (K17N3Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K17N3_start (c : Fin K17N3Chambers.length) : Fin (K17N3Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K17N3_starts c)⟩

theorem K17N3_covered (c : Fin K17N3Chambers.length) :
    ∀ᵐ z : cube 2, openRoom (wallsOf (rowsOf 3 (K17N3Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K17N3Chambers.getD c.val ⟨[], []⟩) (K17N3_cell c) b).v) :=
  K17N3_cover c (K17N3_start c)

#print axioms K17N3_starts
#print axioms K17N3_covered
#print axioms K17N3_cell

theorem K17N3_glue (c : Fin K17N3Chambers.length)
    (a : Fin (K17N3Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 2)} (hD : MeasurableSet D) (hi : FiniteKK 17 2)
    (hc : ∀ᵐ y : cube 2, y ∈ D → densityKK 17 y ≠ 0 →
      openRoom (wallsOf (rowsOf 3 (K17N3Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K17N3Chambers.getD c.val ⟨[], []⟩).cells.length → cube 3)
    (B : Fin (K17N3Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 17 D (cellOf (K17N3Chambers.getD c.val ⟨[], []⟩) (K17N3_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K17N3Chambers.getD c.val ⟨[], []⟩) (K17N3_cell c) b).v (hh b) (B b)) :
    sheet 17 D ≤ ∑ b, jac (cellOf (K17N3Chambers.getD c.val ⟨[], []⟩) (K17N3_cell c) b).v *
      (normVol 2 * B b) :=
  chamber_sheet (k := 17) (n := 2) (by decide) (K17N3Chambers.getD c.val ⟨[], []⟩) (K17N3_cell c) a hD hi hc hh B htr hp

#print axioms K17N3_glue

theorem K17N3_glue_total {D : Set (cube 2)} (hD : MeasurableSet D)
    (hi : FiniteKK 17 2)
    (E : Fin K17N3Chambers.length → Set (cube 2)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 2, y ∈ D → densityKK 17 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 2, y ∈ E c → densityKK 17 y ≠ 0 →
      openRoom (wallsOf (rowsOf 3 (K17N3Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K17N3Chambers.getD c.val ⟨[], []⟩).cells.length → cube 3)
    (B : ∀ c, Fin (K17N3Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 17 (E c) (cellOf (K17N3Chambers.getD c.val ⟨[], []⟩) (K17N3_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K17N3Chambers.getD c.val ⟨[], []⟩) (K17N3_cell c) b).v (hh c b) (B c b)) :
    sheet 17 D ≤ ∑ c, ∑ b, jac (cellOf (K17N3Chambers.getD c.val ⟨[], []⟩) (K17N3_cell c) b).v *
      (normVol 2 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 17) (n := 2) (by decide) (K17N3Chambers.getD c.val ⟨[], []⟩) (K17N3_cell c) (K17N3_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K17N3_glue_total

/-! ### (k,N) = (17,4), 11 chambers -/

theorem K17N4_starts : allFin K17N4Chambers.length
    (fun c => decide (0 < (K17N4Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K17N4_start (c : Fin K17N4Chambers.length) : Fin (K17N4Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K17N4_starts c)⟩

theorem K17N4_covered (c : Fin K17N4Chambers.length) :
    ∀ᵐ z : cube 3, openRoom (wallsOf (rowsOf 4 (K17N4Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K17N4Chambers.getD c.val ⟨[], []⟩) (K17N4_cell c) b).v) :=
  K17N4_cover c (K17N4_start c)

#print axioms K17N4_starts
#print axioms K17N4_covered
#print axioms K17N4_cell

theorem K17N4_glue (c : Fin K17N4Chambers.length)
    (a : Fin (K17N4Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 3)} (hD : MeasurableSet D) (hi : FiniteKK 17 3)
    (hc : ∀ᵐ y : cube 3, y ∈ D → densityKK 17 y ≠ 0 →
      openRoom (wallsOf (rowsOf 4 (K17N4Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K17N4Chambers.getD c.val ⟨[], []⟩).cells.length → cube 4)
    (B : Fin (K17N4Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 17 D (cellOf (K17N4Chambers.getD c.val ⟨[], []⟩) (K17N4_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K17N4Chambers.getD c.val ⟨[], []⟩) (K17N4_cell c) b).v (hh b) (B b)) :
    sheet 17 D ≤ ∑ b, jac (cellOf (K17N4Chambers.getD c.val ⟨[], []⟩) (K17N4_cell c) b).v *
      (normVol 3 * B b) :=
  chamber_sheet (k := 17) (n := 3) (by decide) (K17N4Chambers.getD c.val ⟨[], []⟩) (K17N4_cell c) a hD hi hc hh B htr hp

#print axioms K17N4_glue

theorem K17N4_glue_total {D : Set (cube 3)} (hD : MeasurableSet D)
    (hi : FiniteKK 17 3)
    (E : Fin K17N4Chambers.length → Set (cube 3)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 3, y ∈ D → densityKK 17 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 3, y ∈ E c → densityKK 17 y ≠ 0 →
      openRoom (wallsOf (rowsOf 4 (K17N4Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K17N4Chambers.getD c.val ⟨[], []⟩).cells.length → cube 4)
    (B : ∀ c, Fin (K17N4Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 17 (E c) (cellOf (K17N4Chambers.getD c.val ⟨[], []⟩) (K17N4_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K17N4Chambers.getD c.val ⟨[], []⟩) (K17N4_cell c) b).v (hh c b) (B c b)) :
    sheet 17 D ≤ ∑ c, ∑ b, jac (cellOf (K17N4Chambers.getD c.val ⟨[], []⟩) (K17N4_cell c) b).v *
      (normVol 3 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 17) (n := 3) (by decide) (K17N4Chambers.getD c.val ⟨[], []⟩) (K17N4_cell c) (K17N4_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K17N4_glue_total

/-! ### (k,N) = (17,5), 19 chambers -/

theorem K17N5_starts : allFin K17N5Chambers.length
    (fun c => decide (0 < (K17N5Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K17N5_start (c : Fin K17N5Chambers.length) : Fin (K17N5Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K17N5_starts c)⟩

theorem K17N5_covered (c : Fin K17N5Chambers.length) :
    ∀ᵐ z : cube 4, openRoom (wallsOf (rowsOf 5 (K17N5Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K17N5Chambers.getD c.val ⟨[], []⟩) (K17N5_cell c) b).v) :=
  K17N5_cover c (K17N5_start c)

#print axioms K17N5_starts
#print axioms K17N5_covered
#print axioms K17N5_cell

theorem K17N5_glue (c : Fin K17N5Chambers.length)
    (a : Fin (K17N5Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 4)} (hD : MeasurableSet D) (hi : FiniteKK 17 4)
    (hc : ∀ᵐ y : cube 4, y ∈ D → densityKK 17 y ≠ 0 →
      openRoom (wallsOf (rowsOf 5 (K17N5Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K17N5Chambers.getD c.val ⟨[], []⟩).cells.length → cube 5)
    (B : Fin (K17N5Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 17 D (cellOf (K17N5Chambers.getD c.val ⟨[], []⟩) (K17N5_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K17N5Chambers.getD c.val ⟨[], []⟩) (K17N5_cell c) b).v (hh b) (B b)) :
    sheet 17 D ≤ ∑ b, jac (cellOf (K17N5Chambers.getD c.val ⟨[], []⟩) (K17N5_cell c) b).v *
      (normVol 4 * B b) :=
  chamber_sheet (k := 17) (n := 4) (by decide) (K17N5Chambers.getD c.val ⟨[], []⟩) (K17N5_cell c) a hD hi hc hh B htr hp

#print axioms K17N5_glue

theorem K17N5_glue_total {D : Set (cube 4)} (hD : MeasurableSet D)
    (hi : FiniteKK 17 4)
    (E : Fin K17N5Chambers.length → Set (cube 4)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 4, y ∈ D → densityKK 17 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 4, y ∈ E c → densityKK 17 y ≠ 0 →
      openRoom (wallsOf (rowsOf 5 (K17N5Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K17N5Chambers.getD c.val ⟨[], []⟩).cells.length → cube 5)
    (B : ∀ c, Fin (K17N5Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 17 (E c) (cellOf (K17N5Chambers.getD c.val ⟨[], []⟩) (K17N5_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K17N5Chambers.getD c.val ⟨[], []⟩) (K17N5_cell c) b).v (hh c b) (B c b)) :
    sheet 17 D ≤ ∑ c, ∑ b, jac (cellOf (K17N5Chambers.getD c.val ⟨[], []⟩) (K17N5_cell c) b).v *
      (normVol 4 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 17) (n := 4) (by decide) (K17N5Chambers.getD c.val ⟨[], []⟩) (K17N5_cell c) (K17N5_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K17N5_glue_total

/-! ### (k,N) = (17,6), 5 chambers -/

theorem K17N6_starts : allFin K17N6Chambers.length
    (fun c => decide (0 < (K17N6Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K17N6_start (c : Fin K17N6Chambers.length) : Fin (K17N6Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K17N6_starts c)⟩

theorem K17N6_covered (c : Fin K17N6Chambers.length) :
    ∀ᵐ z : cube 5, openRoom (wallsOf (rowsOf 6 (K17N6Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K17N6Chambers.getD c.val ⟨[], []⟩) (K17N6_cell c) b).v) :=
  K17N6_cover c (K17N6_start c)

#print axioms K17N6_starts
#print axioms K17N6_covered
#print axioms K17N6_cell

theorem K17N6_glue (c : Fin K17N6Chambers.length)
    (a : Fin (K17N6Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 5)} (hD : MeasurableSet D) (hi : FiniteKK 17 5)
    (hc : ∀ᵐ y : cube 5, y ∈ D → densityKK 17 y ≠ 0 →
      openRoom (wallsOf (rowsOf 6 (K17N6Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K17N6Chambers.getD c.val ⟨[], []⟩).cells.length → cube 6)
    (B : Fin (K17N6Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 17 D (cellOf (K17N6Chambers.getD c.val ⟨[], []⟩) (K17N6_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K17N6Chambers.getD c.val ⟨[], []⟩) (K17N6_cell c) b).v (hh b) (B b)) :
    sheet 17 D ≤ ∑ b, jac (cellOf (K17N6Chambers.getD c.val ⟨[], []⟩) (K17N6_cell c) b).v *
      (normVol 5 * B b) :=
  chamber_sheet (k := 17) (n := 5) (by decide) (K17N6Chambers.getD c.val ⟨[], []⟩) (K17N6_cell c) a hD hi hc hh B htr hp

#print axioms K17N6_glue

theorem K17N6_glue_total {D : Set (cube 5)} (hD : MeasurableSet D)
    (hi : FiniteKK 17 5)
    (E : Fin K17N6Chambers.length → Set (cube 5)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 5, y ∈ D → densityKK 17 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 5, y ∈ E c → densityKK 17 y ≠ 0 →
      openRoom (wallsOf (rowsOf 6 (K17N6Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K17N6Chambers.getD c.val ⟨[], []⟩).cells.length → cube 6)
    (B : ∀ c, Fin (K17N6Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 17 (E c) (cellOf (K17N6Chambers.getD c.val ⟨[], []⟩) (K17N6_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K17N6Chambers.getD c.val ⟨[], []⟩) (K17N6_cell c) b).v (hh c b) (B c b)) :
    sheet 17 D ≤ ∑ c, ∑ b, jac (cellOf (K17N6Chambers.getD c.val ⟨[], []⟩) (K17N6_cell c) b).v *
      (normVol 5 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 17) (n := 5) (by decide) (K17N6Chambers.getD c.val ⟨[], []⟩) (K17N6_cell c) (K17N6_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K17N6_glue_total

/-! ### (k,N) = (17,7), 4 chambers -/

theorem K17N7_starts : allFin K17N7Chambers.length
    (fun c => decide (0 < (K17N7Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K17N7_start (c : Fin K17N7Chambers.length) : Fin (K17N7Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K17N7_starts c)⟩

theorem K17N7_covered (c : Fin K17N7Chambers.length) :
    ∀ᵐ z : cube 6, openRoom (wallsOf (rowsOf 7 (K17N7Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K17N7Chambers.getD c.val ⟨[], []⟩) (K17N7_cell c) b).v) :=
  K17N7_cover c (K17N7_start c)

#print axioms K17N7_starts
#print axioms K17N7_covered
#print axioms K17N7_cell

theorem K17N7_glue (c : Fin K17N7Chambers.length)
    (a : Fin (K17N7Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 6)} (hD : MeasurableSet D) (hi : FiniteKK 17 6)
    (hc : ∀ᵐ y : cube 6, y ∈ D → densityKK 17 y ≠ 0 →
      openRoom (wallsOf (rowsOf 7 (K17N7Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K17N7Chambers.getD c.val ⟨[], []⟩).cells.length → cube 7)
    (B : Fin (K17N7Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 17 D (cellOf (K17N7Chambers.getD c.val ⟨[], []⟩) (K17N7_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K17N7Chambers.getD c.val ⟨[], []⟩) (K17N7_cell c) b).v (hh b) (B b)) :
    sheet 17 D ≤ ∑ b, jac (cellOf (K17N7Chambers.getD c.val ⟨[], []⟩) (K17N7_cell c) b).v *
      (normVol 6 * B b) :=
  chamber_sheet (k := 17) (n := 6) (by decide) (K17N7Chambers.getD c.val ⟨[], []⟩) (K17N7_cell c) a hD hi hc hh B htr hp

#print axioms K17N7_glue

theorem K17N7_glue_total {D : Set (cube 6)} (hD : MeasurableSet D)
    (hi : FiniteKK 17 6)
    (E : Fin K17N7Chambers.length → Set (cube 6)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 6, y ∈ D → densityKK 17 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 6, y ∈ E c → densityKK 17 y ≠ 0 →
      openRoom (wallsOf (rowsOf 7 (K17N7Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K17N7Chambers.getD c.val ⟨[], []⟩).cells.length → cube 7)
    (B : ∀ c, Fin (K17N7Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 17 (E c) (cellOf (K17N7Chambers.getD c.val ⟨[], []⟩) (K17N7_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K17N7Chambers.getD c.val ⟨[], []⟩) (K17N7_cell c) b).v (hh c b) (B c b)) :
    sheet 17 D ≤ ∑ c, ∑ b, jac (cellOf (K17N7Chambers.getD c.val ⟨[], []⟩) (K17N7_cell c) b).v *
      (normVol 6 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 17) (n := 6) (by decide) (K17N7Chambers.getD c.val ⟨[], []⟩) (K17N7_cell c) (K17N7_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K17N7_glue_total

/-! ### (k,N) = (17,8), 1 chambers -/

theorem K17N8_starts : allFin K17N8Chambers.length
    (fun c => decide (0 < (K17N8Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K17N8_start (c : Fin K17N8Chambers.length) : Fin (K17N8Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K17N8_starts c)⟩

theorem K17N8_covered (c : Fin K17N8Chambers.length) :
    ∀ᵐ z : cube 7, openRoom (wallsOf (rowsOf 8 (K17N8Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K17N8Chambers.getD c.val ⟨[], []⟩) (K17N8_cell c) b).v) :=
  K17N8_cover c (K17N8_start c)

#print axioms K17N8_starts
#print axioms K17N8_covered
#print axioms K17N8_cell

theorem K17N8_glue (c : Fin K17N8Chambers.length)
    (a : Fin (K17N8Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 7)} (hD : MeasurableSet D) (hi : FiniteKK 17 7)
    (hc : ∀ᵐ y : cube 7, y ∈ D → densityKK 17 y ≠ 0 →
      openRoom (wallsOf (rowsOf 8 (K17N8Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K17N8Chambers.getD c.val ⟨[], []⟩).cells.length → cube 8)
    (B : Fin (K17N8Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 17 D (cellOf (K17N8Chambers.getD c.val ⟨[], []⟩) (K17N8_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K17N8Chambers.getD c.val ⟨[], []⟩) (K17N8_cell c) b).v (hh b) (B b)) :
    sheet 17 D ≤ ∑ b, jac (cellOf (K17N8Chambers.getD c.val ⟨[], []⟩) (K17N8_cell c) b).v *
      (normVol 7 * B b) :=
  chamber_sheet (k := 17) (n := 7) (by decide) (K17N8Chambers.getD c.val ⟨[], []⟩) (K17N8_cell c) a hD hi hc hh B htr hp

#print axioms K17N8_glue

theorem K17N8_glue_total {D : Set (cube 7)} (hD : MeasurableSet D)
    (hi : FiniteKK 17 7)
    (E : Fin K17N8Chambers.length → Set (cube 7)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 7, y ∈ D → densityKK 17 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 7, y ∈ E c → densityKK 17 y ≠ 0 →
      openRoom (wallsOf (rowsOf 8 (K17N8Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K17N8Chambers.getD c.val ⟨[], []⟩).cells.length → cube 8)
    (B : ∀ c, Fin (K17N8Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 17 (E c) (cellOf (K17N8Chambers.getD c.val ⟨[], []⟩) (K17N8_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K17N8Chambers.getD c.val ⟨[], []⟩) (K17N8_cell c) b).v (hh c b) (B c b)) :
    sheet 17 D ≤ ∑ c, ∑ b, jac (cellOf (K17N8Chambers.getD c.val ⟨[], []⟩) (K17N8_cell c) b).v *
      (normVol 7 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 17) (n := 7) (by decide) (K17N8Chambers.getD c.val ⟨[], []⟩) (K17N8_cell c) (K17N8_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K17N8_glue_total

/-! ### (k,N) = (17,9), 1 chambers -/

theorem K17N9_starts : allFin K17N9Chambers.length
    (fun c => decide (0 < (K17N9Chambers.getD c.val ⟨[], []⟩).cells.length)) = true := by decide +kernel

def K17N9_start (c : Fin K17N9Chambers.length) : Fin (K17N9Chambers.getD c.val ⟨[], []⟩).cells.length :=
  ⟨0, of_decide_eq_true (allFin_true K17N9_starts c)⟩

theorem K17N9_covered (c : Fin K17N9Chambers.length) :
    ∀ᵐ z : cube 8, openRoom (wallsOf (rowsOf 9 (K17N9Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K17N9Chambers.getD c.val ⟨[], []⟩) (K17N9_cell c) b).v) :=
  K17N9_cover c (K17N9_start c)

#print axioms K17N9_starts
#print axioms K17N9_covered
#print axioms K17N9_cell

theorem K17N9_glue (c : Fin K17N9Chambers.length)
    (a : Fin (K17N9Chambers.getD c.val ⟨[], []⟩).cells.length)
    {D : Set (cube 8)} (hD : MeasurableSet D) (hi : FiniteKK 17 8)
    (hc : ∀ᵐ y : cube 8, y ∈ D → densityKK 17 y ≠ 0 →
      openRoom (wallsOf (rowsOf 9 (K17N9Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : Fin (K17N9Chambers.getD c.val ⟨[], []⟩).cells.length → cube 9)
    (B : Fin (K17N9Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ b, tracks 17 D (cellOf (K17N9Chambers.getD c.val ⟨[], []⟩) (K17N9_cell c) b).v (hh b))
    (hp : ∀ b, Chopped (cellOf (K17N9Chambers.getD c.val ⟨[], []⟩) (K17N9_cell c) b).v (hh b) (B b)) :
    sheet 17 D ≤ ∑ b, jac (cellOf (K17N9Chambers.getD c.val ⟨[], []⟩) (K17N9_cell c) b).v *
      (normVol 8 * B b) :=
  chamber_sheet (k := 17) (n := 8) (by decide) (K17N9Chambers.getD c.val ⟨[], []⟩) (K17N9_cell c) a hD hi hc hh B htr hp

#print axioms K17N9_glue

theorem K17N9_glue_total {D : Set (cube 8)} (hD : MeasurableSet D)
    (hi : FiniteKK 17 8)
    (E : Fin K17N9Chambers.length → Set (cube 8)) (hE : ∀ c, MeasurableSet (E c))
    (hcv : ∀ᵐ y : cube 8, y ∈ D → densityKK 17 y ≠ 0 → ∃ c, y ∈ E c)
    (hc : ∀ c, ∀ᵐ y : cube 8, y ∈ E c → densityKK 17 y ≠ 0 →
      openRoom (wallsOf (rowsOf 9 (K17N9Chambers.getD c.val ⟨[], []⟩).H)) (finish y))
    (hh : ∀ c, Fin (K17N9Chambers.getD c.val ⟨[], []⟩).cells.length → cube 9)
    (B : ∀ c, Fin (K17N9Chambers.getD c.val ⟨[], []⟩).cells.length → ℝ)
    (htr : ∀ c b, tracks 17 (E c) (cellOf (K17N9Chambers.getD c.val ⟨[], []⟩) (K17N9_cell c) b).v (hh c b))
    (hp : ∀ c b, Chopped (cellOf (K17N9Chambers.getD c.val ⟨[], []⟩) (K17N9_cell c) b).v (hh c b) (B c b)) :
    sheet 17 D ≤ ∑ c, ∑ b, jac (cellOf (K17N9Chambers.getD c.val ⟨[], []⟩) (K17N9_cell c) b).v *
      (normVol 8 * B c b) := by
  refine le_trans (finite_cover_ae hD hi E hE hcv) (sum_le_sum fun c _ => ?_)
  exact chamber_sheet (k := 17) (n := 8) (by decide) (K17N9Chambers.getD c.val ⟨[], []⟩) (K17N9_cell c) (K17N9_start c)
    (hE c) hi (hc c) (hh c) (B c) (htr c) (hp c)

#print axioms K17N9_glue_total

end
end PrimeGap37.ExtE

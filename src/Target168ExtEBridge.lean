import Target168ExtEFacetInt

/-! Private bridge of package E: computable integer certificates over lists,
and their soundness for the real-domain geometry of
target168_gateaudit_price.md §§15-16. All real objects are the original ones
(FacetCell, wallsOf, glued, weakRoom, openRoom, shell); the lists only carry
the exact integer data. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtE
open PrimeGap37.GateAuditSpectrum
noncomputable section
open Finset

abbrev mat (L : List (List Int)) (i j : ℕ) : Int := (L.getD i []).getD j 0

def allFin (N : ℕ) (P : Fin N → Bool) : Bool := (List.finRange N).all P

theorem allFin_true {N : ℕ} {P : Fin N → Bool} (h : allFin N P = true) :
    ∀ i : Fin N, P i = true :=
  fun i => (List.all_eq_true.mp h) i (List.mem_finRange i)

def sumFin (N : ℕ) (f : Fin N → Int) : Int := ((List.finRange N).map f).sum

theorem sumFin_eq (N : ℕ) (f : Fin N → Int) : sumFin N f = ∑ i : Fin N, f i := by
  rw [sumFin, Fin.sum_univ_def]

/-- §16: the two integer products that certify the barycentric coordinates. -/
def facetB (N : ℕ) (d e : Int) (Z L : List (List Int)) : Bool :=
  decide (0 < d) && decide (0 < e) &&
  allFin N (fun i => decide (sumFin N (fun j => mat Z i.val j.val) = d)) &&
  allFin N (fun i => allFin N (fun j =>
    decide (sumFin N (fun r => mat L i.val r.val * mat Z j.val r.val) =
      if j = i then e * d else 0))) &&
  allFin N (fun i => allFin N (fun j =>
    decide (sumFin N (fun r => mat L r.val i.val * mat Z r.val j.val) =
      if i = j then e * d else 0)))

theorem facetB_sound {n : ℕ} {d e : Int} {Z L : List (List Int)}
    (h : facetB (n+1) d e Z L = true) :
    FacetCheck d e (fun (i j : Fin (n+1)) => mat Z i.val j.val)
      (fun (i j : Fin (n+1)) => mat L i.val j.val) := by
  simp only [facetB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · intro i
    have hi := allFin_true h3 i
    simp only [decide_eq_true_eq] at hi
    rwa [sumFin_eq] at hi
  · intro i j
    have hi := allFin_true (allFin_true h4 i) j
    simp only [decide_eq_true_eq] at hi
    rwa [sumFin_eq] at hi
  · intro i j
    have hi := allFin_true (allFin_true h5 i) j
    simp only [decide_eq_true_eq] at hi
    rwa [sumFin_eq] at hi

/-- One face of one top simplex: either on a chamber wall, or glued to a face
of another simplex with the opposite vertex strictly on the other side. -/
structure FaceData where
  isWall : Bool
  q : Nat
  b : Nat
  j : Nat
  m1 : List Nat
  m2 : List Nat

structure CellData where
  d : Int
  e : Int
  Z : List (List Int)
  L : List (List Int)
  faces : List FaceData

structure ChamberData where
  H : List (List Int)
  cells : List CellData

def defFace : FaceData := ⟨true, 0, 0, 0, [], []⟩
def defCell : CellData := ⟨0, 0, [], [], []⟩

def cellAt (cd : ChamberData) (s : Fin cd.cells.length) : CellData :=
  cd.cells.getD s.val defCell

def faceAt (N : ℕ) (cd : ChamberData) (s : Fin cd.cells.length) (i : Fin N) : FaceData :=
  (cellAt cd s).faces.getD i.val defFace

def rowsOf (N : ℕ) (H : List (List Int)) : Fin H.length → digs N :=
  fun q j => mat H q.val j.val

def faceB (N : ℕ) (H : List (List Int)) (cells : List CellData) (cs : CellData)
    (i : ℕ) (f : FaceData) : Bool :=
  if f.isWall then
    decide (f.q < H.length) &&
    allFin N (fun r => decide (r.val ≠ i →
      sumFin N (fun jj => mat H f.q jj.val * mat cs.Z r.val jj.val) = 0))
  else
    decide (f.b < cells.length) && decide (f.j < N) && decide (i < N) &&
    allFin N (fun r => decide (r.val ≠ i →
      decide (f.m1.getD r.val 0 < N) && decide (f.m1.getD r.val 0 ≠ f.j) &&
      allFin N (fun jj => decide (mat cs.Z r.val jj.val * (cells.getD f.b defCell).d =
        mat (cells.getD f.b defCell).Z (f.m1.getD r.val 0) jj.val * cs.d)))) &&
    allFin N (fun r => decide (r.val ≠ f.j →
      decide (f.m2.getD r.val 0 < N) && decide (f.m2.getD r.val 0 ≠ i) &&
      allFin N (fun jj => decide (mat (cells.getD f.b defCell).Z r.val jj.val * cs.d =
        mat cs.Z (f.m2.getD r.val 0) jj.val * (cells.getD f.b defCell).d)))) &&
    decide (sumFin N (fun jj => mat (cells.getD f.b defCell).L f.j jj.val * mat cs.Z i jj.val) < 0)

def cellB (N : ℕ) (H : List (List Int)) (c : CellData) : Bool :=
  facetB N c.d c.e c.Z c.L &&
  allFin H.length (fun q => allFin N (fun i =>
    decide (0 ≤ sumFin N (fun jj => mat H q.val jj.val * mat c.Z i.val jj.val))))

def facesB (N : ℕ) (cd : ChamberData) (s : Fin cd.cells.length) : Bool :=
  allFin N (fun i => faceB N cd.H cd.cells (cellAt cd s) i.val (faceAt N cd s i))

def chamberB (N : ℕ) (cd : ChamberData) : Bool :=
  allFin cd.cells.length (fun s => cellB N cd.H (cellAt cd s) && facesB N cd s)

theorem chamberB_cell {N : ℕ} {cd : ChamberData} (h : chamberB N cd = true)
    (s : Fin cd.cells.length) : cellB N cd.H (cellAt cd s) = true := by
  have hs := allFin_true h s
  simp only [Bool.and_eq_true] at hs
  exact hs.1

theorem chamberB_faces {N : ℕ} {cd : ChamberData} (h : chamberB N cd = true)
    (s : Fin cd.cells.length) : facesB N cd s = true := by
  have hs := allFin_true h s
  simp only [Bool.and_eq_true] at hs
  exact hs.2

theorem chamberB_face {N : ℕ} {cd : ChamberData} (h : chamberB N cd = true)
    (s : Fin cd.cells.length) (i : Fin N) :
    faceB N cd.H cd.cells (cellAt cd s) i.val (faceAt N cd s i) = true :=
  allFin_true (show allFin N (fun i => faceB N cd.H cd.cells (cellAt cd s) i.val
    (faceAt N cd s i)) = true from chamberB_faces h s) i

theorem chamberB_facet {N : ℕ} {cd : ChamberData} (h : chamberB N cd = true)
    (s : Fin cd.cells.length) :
    facetB N (cellAt cd s).d (cellAt cd s).e (cellAt cd s).Z (cellAt cd s).L = true := by
  have hs := chamberB_cell h s
  simp only [cellB, Bool.and_eq_true] at hs
  exact hs.1

theorem chamberB_weak {N : ℕ} {cd : ChamberData} (h : chamberB N cd = true)
    (s : Fin cd.cells.length) :
    allFin cd.H.length (fun q => allFin N (fun i =>
      decide (0 ≤ sumFin N (fun jj => mat cd.H q.val jj.val * mat (cellAt cd s).Z i.val jj.val)))) = true := by
  have hs := chamberB_cell h s
  simp only [cellB, Bool.and_eq_true] at hs
  exact hs.2

def cellOf {n : ℕ} (cd : ChamberData) (h : chamberB (n+1) cd = true)
    (s : Fin cd.cells.length) : FacetCell n :=
  asFacetCell (facetB_sound (chamberB_facet h s))

/-- An integer wall row that vanishes on an integer vertex. -/
theorem wall_zero {n : ℕ} (H : List (List Int)) (q : Fin H.length) (d : Int)
    (Z : digs (n+1)) (h : (∑ j, mat H q.val j.val * Z j) = 0) :
    plane (fun j => ((mat H q.val j.val : ℤ):ℝ)) (scaleVec d Z) = 0 := by
  have hw := wall_eval (H := rowsOf (n+1) H) d Z q
  have hq : (∑ j, (rowsOf (n+1) H) q j * Z j) = 0 := h
  have heq : plane (fun j => ((mat H q.val j.val : ℤ):ℝ)) (scaleVec d Z) =
      plane (fun j => ((rowsOf (n+1) H) q j : ℝ)) (scaleVec d Z) := by
    congr 1
  rw [heq, hw, hq]
  simp

theorem chamber_weak {n : ℕ} (cd : ChamberData) (h : chamberB (n+1) cd = true)
    (s : Fin cd.cells.length) (i : Fin (n+1)) :
    weakRoom (wallsOf (rowsOf (n+1) cd.H)) ((cellOf cd h s).v i) := by
  have hw := chamberB_weak h s
  have hd := (facetB_sound (chamberB_facet h s)).1
  refine weak_room_int (H := rowsOf (n+1) cd.H) hd (fun j => mat (cellAt cd s).Z i.val j.val) ?_
  intro q
  have hq := allFin_true hw q
  have hi := allFin_true hq i
  simp only [decide_eq_true_eq] at hi
  rwa [sumFin_eq] at hi

theorem chamber_glued {n : ℕ} (cd : ChamberData) (h : chamberB (n+1) cd = true) :
    glued (wallsOf (rowsOf (n+1) cd.H)) (cellOf cd h) := by
  intro s i
  have hf := chamberB_face h s i
  by_cases hw : (faceAt (n+1) cd s i).isWall = true
  · left
    simp only [faceB, hw, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨hq, hall⟩ := hf
    refine ⟨fun j => ((mat cd.H (faceAt (n+1) cd s i).q j.val : ℤ):ℝ),
      ⟨⟨(faceAt (n+1) cd s i).q, hq⟩, rfl⟩, ?_⟩
    intro r hr
    have hr' := allFin_true hall r
    simp only [decide_eq_true_eq] at hr'
    have hr'' := hr' (Fin.val_ne_of_ne hr)
    rw [sumFin_eq] at hr''
    exact wall_zero cd.H ⟨(faceAt (n+1) cd s i).q, hq⟩ (cellAt cd s).d
      (fun j => mat (cellAt cd s).Z r.val j.val) hr''
  · right
    have hw' : (faceAt (n+1) cd s i).isWall = false := Bool.eq_false_iff.mpr hw
    simp only [faceB, hw', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq] at hf
    obtain ⟨⟨⟨⟨⟨hb, hj⟩, hi⟩, hm1⟩, hm2⟩, hneg⟩ := hf
    refine ⟨⟨(faceAt (n+1) cd s i).b, hb⟩, ⟨(faceAt (n+1) cd s i).j, hj⟩, ?_, ?_, ?_⟩
    · intro r hr
      have hr' := allFin_true hm1 r
      simp only [decide_eq_true_eq] at hr'
      obtain ⟨⟨h1, h2⟩, h3⟩ := hr' (Fin.val_ne_of_ne hr)
      refine ⟨⟨(faceAt (n+1) cd s i).m1.getD r.val 0, h1⟩,
        fun he => h2 (congrArg Fin.val he), ?_⟩
      funext jj
      have hjj := allFin_true h3 jj
      simp only [decide_eq_true_eq] at hjj
      have hd1 := (facetB_sound (chamberB_facet h s)).1
      have hd2 := (facetB_sound (chamberB_facet h ⟨(faceAt (n+1) cd s i).b, hb⟩)).1
      show ((mat (cellAt cd s).Z r.val jj.val : ℤ):ℝ) / (cellAt cd s).d =
        ((mat (cellAt cd ⟨(faceAt (n+1) cd s i).b, hb⟩).Z
          ((faceAt (n+1) cd s i).m1.getD r.val 0) jj.val : ℤ):ℝ) /
        (cellAt cd ⟨(faceAt (n+1) cd s i).b, hb⟩).d
      rw [div_eq_div_iff (by exact_mod_cast hd1.ne') (by exact_mod_cast hd2.ne')]
      exact_mod_cast hjj
    · intro s2 hs2
      have hr' := allFin_true hm2 s2
      simp only [decide_eq_true_eq] at hr'
      obtain ⟨⟨h1, h2⟩, h3⟩ := hr' (Fin.val_ne_of_ne hs2)
      refine ⟨⟨(faceAt (n+1) cd s i).m2.getD s2.val 0, h1⟩,
        fun he => h2 (congrArg Fin.val he), ?_⟩
      funext jj
      have hjj := allFin_true h3 jj
      simp only [decide_eq_true_eq] at hjj
      have hd1 := (facetB_sound (chamberB_facet h s)).1
      have hd2 := (facetB_sound (chamberB_facet h ⟨(faceAt (n+1) cd s i).b, hb⟩)).1
      show ((mat (cellAt cd ⟨(faceAt (n+1) cd s i).b, hb⟩).Z s2.val jj.val : ℤ):ℝ) /
          (cellAt cd ⟨(faceAt (n+1) cd s i).b, hb⟩).d =
        ((mat (cellAt cd s).Z ((faceAt (n+1) cd s i).m2.getD s2.val 0) jj.val : ℤ):ℝ) /
          (cellAt cd s).d
      rw [div_eq_div_iff (by exact_mod_cast hd2.ne') (by exact_mod_cast hd1.ne')]
      exact_mod_cast hjj
    · have hd1 := (facetB_sound (chamberB_facet h s)).1
      have hcert := facetB_sound (chamberB_facet h ⟨(faceAt (n+1) cd s i).b, hb⟩)
      have hsign : loc (cellOf cd h ⟨(faceAt (n+1) cd s i).b, hb⟩) ((cellOf cd h s).v i)
          ⟨(faceAt (n+1) cd s i).j, hj⟩ < 0 ↔
          (∑ r : Fin (n+1), mat (cellAt cd ⟨(faceAt (n+1) cd s i).b, hb⟩).L
              (faceAt (n+1) cd s i).j r.val * mat (cellAt cd s).Z i.val r.val) < 0 :=
        facet_sign hd1 hcert ⟨(faceAt (n+1) cd s i).j, hj⟩
      refine hsign.mpr ?_
      rwa [sumFin_eq] at hneg

/-- §15: one chamber of one branch is covered almost everywhere by its top
simplices, on the actual walls of that chamber. -/
theorem chamber_cover {n : ℕ} (cd : ChamberData) (h : chamberB (n+1) cd = true)
    (a : Fin cd.cells.length) :
    ∀ᵐ z : cube n, openRoom (wallsOf (rowsOf (n+1) cd.H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf cd h b).v) :=
  glue_ae (chamber_glued cd h) a (chamber_weak cd h a)

/-- The one-sided price on the same chamber, with the original tracks and
Chopped inputs kept as hypotheses. -/
theorem chamber_sheet {n k : ℕ} (hk : k < 18) (cd : ChamberData)
    (h : chamberB (n+1) cd = true) (a : Fin cd.cells.length) {D : Set (cube n)}
    (hD : MeasurableSet D) (hi : FiniteKK k n)
    (hc : ∀ᵐ y : cube n, y ∈ D → densityKK k y ≠ 0 →
      openRoom (wallsOf (rowsOf (n+1) cd.H)) (finish y))
    (hh : Fin cd.cells.length → cube (n+1)) (B : Fin cd.cells.length → ℝ)
    (htr : ∀ b, tracks k D (cellOf cd h b).v (hh b))
    (hp : ∀ b, Chopped (cellOf cd h b).v (hh b) (B b)) :
    sheet k D ≤ ∑ b, jac (cellOf cd h b).v * (normVol n * B b) :=
  sheet_glue_price hk hD hi (chamber_glued cd h) a (chamber_weak cd h a) hc hh B htr hp

/-- Several chambers of one branch, each with its own walls. -/
def chambersOK (N : ℕ) (cds : List ChamberData) : Bool :=
  allFin cds.length (fun c => chamberB N (cds.getD c.val ⟨[], []⟩))

theorem chambersOK_cell {N : ℕ} {cds : List ChamberData} (h : chambersOK N cds = true)
    (c : Fin cds.length) : chamberB N (cds.getD c.val ⟨[], []⟩) = true :=
  allFin_true h c

theorem chambers_cover {n : ℕ} (cds : List ChamberData) (h : chambersOK (n+1) cds = true)
    (c : Fin cds.length) (a : Fin (cds.getD c.val ⟨[], []⟩).cells.length) :
    ∀ᵐ z : cube n, openRoom (wallsOf (rowsOf (n+1) (cds.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (cds.getD c.val ⟨[], []⟩) (chambersOK_cell h c) b).v) :=
  chamber_cover (cds.getD c.val ⟨[], []⟩) (chambersOK_cell h c) a

/-- §15: a nonnegative integer combination of the walls that is not positive in
any coordinate. -/
def dualB (N : ℕ) (H : List (List Int)) (p : List Int) : Bool :=
  allFin H.length (fun q => decide (0 ≤ p.getD q.val 0)) &&
  decide (∃ q : Fin H.length, 0 < p.getD q.val 0) &&
  allFin N (fun j => decide (sumFin H.length (fun q => p.getD q.val 0 * mat H q.val j.val) ≤ 0))

theorem dualB_sound {n : ℕ} {H : List (List Int)} {p : List Int}
    (h : dualB (n+1) H p = true) :
    DualCheck (rowsOf (n+1) H) (fun (q : Fin H.length) => p.getD q.val 0) := by
  simp only [dualB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun q => ?_, h2, fun j => ?_⟩
  · have hq := allFin_true h1 q
    simpa only [decide_eq_true_eq] using hq
  · have hj := allFin_true h3 j
    simp only [decide_eq_true_eq] at hj
    rwa [sumFin_eq] at hj

theorem rejected_empty {n : ℕ} {H : List (List Int)} {p : List Int}
    (h : dualB (n+1) H p = true) (z : cube (n+1)) (hz : ∀ j, 0 ≤ z j) :
    ¬ openRoom (wallsOf (rowsOf (n+1) H)) z :=
  dual_empty (dualB_sound h) hz

#print axioms facetB_sound
#print axioms wall_zero
#print axioms chamber_weak
#print axioms chamber_glued
#print axioms chamber_cover
#print axioms chamber_sheet
#print axioms chambers_cover
#print axioms dualB_sound
#print axioms rejected_empty
end
end PrimeGap37.ExtE

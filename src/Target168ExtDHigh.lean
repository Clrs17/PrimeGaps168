import Target168ExtDLarger
import Target168ExtDBitLine

/-! Package D, own additions (namespace PrimeGap37.ExtD). Sources:
    research/dhl37/target168_gateaudit_price.md §§13, 18, 19 and
    research/dhl37/target168_rough_physical.md §7.

    The integer height read from the bit word is the real RoughLabel height
    divided by 6000000000*d (bit_height_real, bit_height_div). For each of the
    seven small-set families of N = 3, ..., 9 coins, familyN_fits turns the
    label classification of a chamber into `fits` for the downward closure of
    the family member, and familyN_tracks is the public `tracks` statement a
    chamber can be instantiated against. Label classification only: no chamber
    walls, face gluing, simplex tree or price table is claimed here. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtD
noncomputable section
open PrimeGap37.GateAuditSpectrum
export PrimeGap37.GateAuditSpectrum (Flag)
open Finset
open RoughLabel (a u lam zeta edge coeff alphaBeta A)
open GateAuditOrdinary (Arm radius)
open GateAuditCenter (Test label)
open GateAuditSel (kernels model)

variable {k T q r : ℕ} {n : ℕ} {M : Mask (n+1)}

theorem bit_height_real (hl : 6 ≤ k) (hh : linked M T) (hn : 2 ≤ n)
    {y : cube n} (hy : densityKK k y ≠ 0)
    (hm : fits k (finish y) M) (hc : readsCut k (finish y) (rankFlag (n+1) r))
    (d : ℤ) (hd : 0 < d) (Z : intRows (n+1)) :
    scaleVec (6000000000*d) (fun i => bitHeight k T q r d (Z i)) =
      fun i => highLine k M (rankFlag (n+1) q) (rankFlag (n+1) r) (scaleRows d Z i) := by
  have he (i : Fin (n+1)) := bit_row hl hh hn hy hm hc q d (Z i)
  simp_rw [←he]
  exact intHigh_rows k d hd M (rankFlag (n+1) q) (rankFlag (n+1) r) Z

theorem bit_height_div (hl : 6 ≤ k) (hh : linked M T) (hn : 2 ≤ n)
    {y : cube n} (hy : densityKK k y ≠ 0)
    (hm : fits k (finish y) M) (hc : readsCut k (finish y) (rankFlag (n+1) r))
    (d : ℤ) (hd : 0 < d) (Z : intRows (n+1)) (i : Fin (n+1)) :
    (bitHeight k T q r d (Z i) : ℝ) / ((6000000000 * d : ℤ) : ℝ) =
      highLine k M (rankFlag (n+1) q) (rankFlag (n+1) r) (scaleRows d Z i) :=
  congrFun (bit_height_real hl hh hn hy hm hc d hd Z) i

theorem family3_fits (hk : k < 18) {P : Maxima 3} (hP : P ∈ family3)
    {D : Set (cube 2)} (hD : D ⊆ ascending 2)
    (hh : ∀ x ∈ D, densityKK k x ≠ 0 → holds k (finish x) P) :
    ∀ x ∈ D, densityKK k x ≠ 0 → fits k (finish x) (down P) := by
  intro x hx hnz
  exact total_down hk (hD hx) (finish_sum x) (kk_actual hnz).2.2 (hh x hx hnz)
    (family3_exhaustive P hP)

theorem family3_tracks (hl : 6 ≤ k) (hk : k < 18) {P : Maxima 3} (hP : P ∈ family3)
    (hh : linked (down P) T) {d : ℤ} (hd : 0 < d) {Z : intRows 3}
    (hz : normalized (scaleRows d Z)) {D : Set (cube 2)} (hD : D ⊆ ascending 2)
    (hg : ∀ x ∈ D, densityKK k x ≠ 0 → holds k (finish x) P ∧
      rankAt (zeta k) (finish x) q ∧ readsCut k (finish x) (rankFlag 3 r)) :
    tracks k D (scaleRows d Z)
      (scaleVec (6000000000*d) (fun i => bitHeight k T q r d (Z i))) := by
  refine bit_tracks (n := 2) (M := down P) hl hk hh (by decide) hd hz ?_
  intro x hx hnz
  obtain ⟨h1,hr,hc⟩ := hg x hx hnz
  exact ⟨family3_fits hk hP hD (fun y hy hn => (hg y hy hn).1) x hx hnz, hr, hc⟩

theorem family4_fits (hk : k < 18) {P : Maxima 4} (hP : P ∈ family4)
    {D : Set (cube 3)} (hD : D ⊆ ascending 3)
    (hh : ∀ x ∈ D, densityKK k x ≠ 0 → holds k (finish x) P) :
    ∀ x ∈ D, densityKK k x ≠ 0 → fits k (finish x) (down P) := by
  intro x hx hnz
  exact total_down hk (hD hx) (finish_sum x) (kk_actual hnz).2.2 (hh x hx hnz)
    (family4_exhaustive P hP)

theorem family4_tracks (hl : 6 ≤ k) (hk : k < 18) {P : Maxima 4} (hP : P ∈ family4)
    (hh : linked (down P) T) {d : ℤ} (hd : 0 < d) {Z : intRows 4}
    (hz : normalized (scaleRows d Z)) {D : Set (cube 3)} (hD : D ⊆ ascending 3)
    (hg : ∀ x ∈ D, densityKK k x ≠ 0 → holds k (finish x) P ∧
      rankAt (zeta k) (finish x) q ∧ readsCut k (finish x) (rankFlag 4 r)) :
    tracks k D (scaleRows d Z)
      (scaleVec (6000000000*d) (fun i => bitHeight k T q r d (Z i))) := by
  refine bit_tracks (n := 3) (M := down P) hl hk hh (by decide) hd hz ?_
  intro x hx hnz
  obtain ⟨h1,hr,hc⟩ := hg x hx hnz
  exact ⟨family4_fits hk hP hD (fun y hy hn => (hg y hy hn).1) x hx hnz, hr, hc⟩

theorem family5_fits (hk : k < 18) {P : Maxima 5} (hP : P ∈ family5)
    {D : Set (cube 4)} (hD : D ⊆ ascending 4)
    (hh : ∀ x ∈ D, densityKK k x ≠ 0 → holds k (finish x) P) :
    ∀ x ∈ D, densityKK k x ≠ 0 → fits k (finish x) (down P) := by
  intro x hx hnz
  exact total_down hk (hD hx) (finish_sum x) (kk_actual hnz).2.2 (hh x hx hnz)
    (family5_exhaustive P hP)

theorem family5_tracks (hl : 6 ≤ k) (hk : k < 18) {P : Maxima 5} (hP : P ∈ family5)
    (hh : linked (down P) T) {d : ℤ} (hd : 0 < d) {Z : intRows 5}
    (hz : normalized (scaleRows d Z)) {D : Set (cube 4)} (hD : D ⊆ ascending 4)
    (hg : ∀ x ∈ D, densityKK k x ≠ 0 → holds k (finish x) P ∧
      rankAt (zeta k) (finish x) q ∧ readsCut k (finish x) (rankFlag 5 r)) :
    tracks k D (scaleRows d Z)
      (scaleVec (6000000000*d) (fun i => bitHeight k T q r d (Z i))) := by
  refine bit_tracks (n := 4) (M := down P) hl hk hh (by decide) hd hz ?_
  intro x hx hnz
  obtain ⟨h1,hr,hc⟩ := hg x hx hnz
  exact ⟨family5_fits hk hP hD (fun y hy hn => (hg y hy hn).1) x hx hnz, hr, hc⟩

theorem family6_fits (hk : k < 18) {P : Maxima 6} (hP : P ∈ family6)
    {D : Set (cube 5)} (hD : D ⊆ ascending 5)
    (hh : ∀ x ∈ D, densityKK k x ≠ 0 → holds k (finish x) P) :
    ∀ x ∈ D, densityKK k x ≠ 0 → fits k (finish x) (down P) := by
  intro x hx hnz
  exact total_down hk (hD hx) (finish_sum x) (kk_actual hnz).2.2 (hh x hx hnz)
    (family6_exhaustive P hP)

theorem family6_tracks (hl : 6 ≤ k) (hk : k < 18) {P : Maxima 6} (hP : P ∈ family6)
    (hh : linked (down P) T) {d : ℤ} (hd : 0 < d) {Z : intRows 6}
    (hz : normalized (scaleRows d Z)) {D : Set (cube 5)} (hD : D ⊆ ascending 5)
    (hg : ∀ x ∈ D, densityKK k x ≠ 0 → holds k (finish x) P ∧
      rankAt (zeta k) (finish x) q ∧ readsCut k (finish x) (rankFlag 6 r)) :
    tracks k D (scaleRows d Z)
      (scaleVec (6000000000*d) (fun i => bitHeight k T q r d (Z i))) := by
  refine bit_tracks (n := 5) (M := down P) hl hk hh (by decide) hd hz ?_
  intro x hx hnz
  obtain ⟨h1,hr,hc⟩ := hg x hx hnz
  exact ⟨family6_fits hk hP hD (fun y hy hn => (hg y hy hn).1) x hx hnz, hr, hc⟩

theorem family7_fits (hk : k < 18) {P : Maxima 7} (hP : P ∈ family7)
    {D : Set (cube 6)} (hD : D ⊆ ascending 6)
    (hh : ∀ x ∈ D, densityKK k x ≠ 0 → holds k (finish x) P) :
    ∀ x ∈ D, densityKK k x ≠ 0 → fits k (finish x) (down P) := by
  intro x hx hnz
  exact total_down hk (hD hx) (finish_sum x) (kk_actual hnz).2.2 (hh x hx hnz)
    (family7_exhaustive P hP)

theorem family7_tracks (hl : 6 ≤ k) (hk : k < 18) {P : Maxima 7} (hP : P ∈ family7)
    (hh : linked (down P) T) {d : ℤ} (hd : 0 < d) {Z : intRows 7}
    (hz : normalized (scaleRows d Z)) {D : Set (cube 6)} (hD : D ⊆ ascending 6)
    (hg : ∀ x ∈ D, densityKK k x ≠ 0 → holds k (finish x) P ∧
      rankAt (zeta k) (finish x) q ∧ readsCut k (finish x) (rankFlag 7 r)) :
    tracks k D (scaleRows d Z)
      (scaleVec (6000000000*d) (fun i => bitHeight k T q r d (Z i))) := by
  refine bit_tracks (n := 6) (M := down P) hl hk hh (by decide) hd hz ?_
  intro x hx hnz
  obtain ⟨h1,hr,hc⟩ := hg x hx hnz
  exact ⟨family7_fits hk hP hD (fun y hy hn => (hg y hy hn).1) x hx hnz, hr, hc⟩

theorem family8_fits (hk : k < 18) {P : Maxima 8} (hP : P ∈ family8)
    {D : Set (cube 7)} (hD : D ⊆ ascending 7)
    (hh : ∀ x ∈ D, densityKK k x ≠ 0 → holds k (finish x) P) :
    ∀ x ∈ D, densityKK k x ≠ 0 → fits k (finish x) (down P) := by
  intro x hx hnz
  exact total_down hk (hD hx) (finish_sum x) (kk_actual hnz).2.2 (hh x hx hnz)
    (family8_exhaustive P hP)

theorem family8_tracks (hl : 6 ≤ k) (hk : k < 18) {P : Maxima 8} (hP : P ∈ family8)
    (hh : linked (down P) T) {d : ℤ} (hd : 0 < d) {Z : intRows 8}
    (hz : normalized (scaleRows d Z)) {D : Set (cube 7)} (hD : D ⊆ ascending 7)
    (hg : ∀ x ∈ D, densityKK k x ≠ 0 → holds k (finish x) P ∧
      rankAt (zeta k) (finish x) q ∧ readsCut k (finish x) (rankFlag 8 r)) :
    tracks k D (scaleRows d Z)
      (scaleVec (6000000000*d) (fun i => bitHeight k T q r d (Z i))) := by
  refine bit_tracks (n := 7) (M := down P) hl hk hh (by decide) hd hz ?_
  intro x hx hnz
  obtain ⟨h1,hr,hc⟩ := hg x hx hnz
  exact ⟨family8_fits hk hP hD (fun y hy hn => (hg y hy hn).1) x hx hnz, hr, hc⟩

theorem family9_fits (hk : k < 18) {P : Maxima 9} (hP : P ∈ family9)
    {D : Set (cube 8)} (hD : D ⊆ ascending 8)
    (hh : ∀ x ∈ D, densityKK k x ≠ 0 → holds k (finish x) P) :
    ∀ x ∈ D, densityKK k x ≠ 0 → fits k (finish x) (down P) := by
  intro x hx hnz
  exact total_down hk (hD hx) (finish_sum x) (kk_actual hnz).2.2 (hh x hx hnz)
    (family9_exhaustive P hP)

theorem family9_tracks (hl : 6 ≤ k) (hk : k < 18) {P : Maxima 9} (hP : P ∈ family9)
    (hh : linked (down P) T) {d : ℤ} (hd : 0 < d) {Z : intRows 9}
    (hz : normalized (scaleRows d Z)) {D : Set (cube 8)} (hD : D ⊆ ascending 8)
    (hg : ∀ x ∈ D, densityKK k x ≠ 0 → holds k (finish x) P ∧
      rankAt (zeta k) (finish x) q ∧ readsCut k (finish x) (rankFlag 9 r)) :
    tracks k D (scaleRows d Z)
      (scaleVec (6000000000*d) (fun i => bitHeight k T q r d (Z i))) := by
  refine bit_tracks (n := 8) (M := down P) hl hk hh (by decide) hd hz ?_
  intro x hx hnz
  obtain ⟨h1,hr,hc⟩ := hg x hx hnz
  exact ⟨family9_fits hk hP hD (fun y hy hn => (hg y hy hn).1) x hx hnz, hr, hc⟩

#print axioms bit_height_real
#print axioms bit_height_div
#print axioms family3_fits
#print axioms family3_tracks
#print axioms family4_fits
#print axioms family4_tracks
#print axioms family5_fits
#print axioms family5_tracks
#print axioms family6_fits
#print axioms family6_tracks
#print axioms family7_fits
#print axioms family7_tracks
#print axioms family8_fits
#print axioms family8_tracks
#print axioms family9_fits
#print axioms family9_tracks
end
end PrimeGap37.ExtD

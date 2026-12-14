import Target168PreUXResolution
import Target168PreUXHead
import Target168PreUXSW
import Target168PreULayer

/-! A label carries an actual witness y*z in the shifted window.
Both orientations keep the frozen quotient as the provider of SW.
Only one orientation is used for a key when estimating it. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open Helmert ExtY PreU
open Helmert.Box (Owner)
open GateAuditCenter (Test)
open PeriodFront.Outer (supported shortSW convolve_comm)

structure Witness where
  key : ℕ
  y : ℕ
  z : ℕ

def active (T : Test) (i : Owner) (e : ℕ) (l : Bool) (x : ℕ) (w : Witness) : Prop :=
  w.key ∈ allKeys T i x (resolution e x) ∧
  w.y ∈ slab (resolution e x) x (decode w.key).2.1 ∧
  w.z ∈ slab (resolution e x) x (decode w.key).2.2 ∧
  w.y*w.z ∈ interval i x ∧
  frozenHead (head T x) (cutoff T x) (target T x) (resolution e x) (decode w.key).1 w.y ≠ 0 ∧
  (if l then w.z ≤ w.y else w.y < w.z)

def markedSide (T : Test) (e x : ℕ) (w : Witness) :=
  side (frozenHead (head T x) (cutoff T x) (target T x) (resolution e x) (decode w.key).1)
    (resolution e x) x (decode w.key).2.1
def rest (T : Test) (e x : ℕ) (w : Witness) :=
  residue x (resolution e x) (decode w.key).1 (decode w.key).2.2 (cutoff T x)
def M (_x : ℕ) (w : Witness) := long w.y w.z
def N (x : ℕ) (w : Witness) := short x w.y w.z
def left (T : Test) (e : ℕ) (l : Bool) := if l then markedSide T e else rest T e
def right (T : Test) (e : ℕ) (l : Bool) := if l then rest T e else markedSide T e
def markScale (l : Bool) := if l then M else N
def restScale (l : Bool) := if l then N else M

variable {T : Test} {i : Owner} {e x b j k : ℕ} {l : Bool} {w : Witness}

theorem witness_of_key (h : b ∈ allKeys T i x (resolution e x)) :
    ∃ (l : Bool) (w : Witness), active T i e l x w ∧ w.key=b := by
  obtain ⟨y,hy,z,hz,hm,hf⟩ := (mem_filter.mp (decoded h).2).2
  rcases le_or_gt z y with hh|hh
  · exact ⟨true,⟨b,y,z⟩,⟨h,hy,hz,hm,hf,hh⟩,rfl⟩
  exact ⟨false,⟨b,y,z⟩,⟨h,hy,hz,hm,hf,hh⟩,rfl⟩

theorem cell_conv (hR : 12 ≤ resolution e x) (hx : 168 ≤ x) (h : active T i e l x w)
    (n : ℕ) :
    finiteConvolution (left T e l x w) (right T e l x w) n =
      if n ∈ Icc 1 (3*x) then (vals T x (resolution e x) w.key n:ℂ) else 0 := by
  have hc := box_window (G:=frozenAfter (cutoff T x) (resolution e x) (decode w.key).1)
    hR hx (decoded h.1).2 n
  cases l
  · rw [convolve_comm]; exact hc
  exact hc

theorem cell_range (hl : Legal T j k) (hx : 168 ≤ x) (h : active T i e l x w) :
    (x:ℝ)/4 ≤ M x w*N x w ∧ M x w*N x w ≤ 4*x ∧
    (x:ℝ)^(height T) ≤ M x w ∧ (x:ℝ)^(height T) ≤ N x w ∧ N x w ≤ (x:ℝ)^(1/2:ℝ) ∧
    markScale l x w ≤ w.y ∧ (w.y:ℝ) ≤ 2*markScale l x w ∧
    restScale l x w ≤ w.z ∧ (w.z:ℝ) ≤ 2*restScale l x w := by
  obtain ⟨_,_,_,hm,hf,ho⟩ := h
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := scales (a:=height T) hx hm
    (by linarith [(height_range hl).2]) hf
  refine ⟨by unfold M N; linarith,by unfold M N; linarith,h3,h1,h2,?_⟩
  have h7 : short x w.y w.z ≤ min (w.y:ℝ) w.z := min_le_left _ _
  cases l
  · have h8 : (w.y:ℝ) ≤ w.z := by exact_mod_cast (show w.y < w.z from ho).le
    simp only [markScale,restScale,Bool.false_eq_true,↓reduceIte,M,N,long,max_eq_right h8]
    rw [min_eq_left h8] at h6 h7
    exact ⟨h7,h6,le_rfl,by linarith [Nat.cast_nonneg (α:=ℝ) w.z]⟩
  have h8 : (w.z:ℝ) ≤ w.y := by exact_mod_cast (show w.z ≤ w.y from ho)
  simp only [markScale,restScale,↓reduceIte,M,N,long,max_eq_left h8]
  rw [min_eq_right h8] at h6 h7
  exact ⟨le_rfl,by linarith [Nat.cast_nonneg (α:=ℝ) w.y],h7,h6⟩

#print axioms witness_of_key
#print axioms cell_conv
#print axioms cell_range
end PrimeGap37.PreUX

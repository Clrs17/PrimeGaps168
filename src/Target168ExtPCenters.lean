import Target168ExtPColours

/-!
target168_rough_inverse.md §2 (2). Both sums use the exact same
decomposition, before any expansion or separation. This file contains
only finite identities. The arithmetic inputs to the estimates are
the original stamped divisors, ordered colours and middle term.
-/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtP
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (shift)
open GateAuditWindow (short)
open GateAuditCenter (Test Word Hits label uses share window discrepancy modulus)

variable {i : Owner} {x w m n : ℕ}

/-- These are the four summands on the right of (2), in that order. -/
inductive Part
  | first
  | second
  | triple
  | correction

def markedU1 (q : Test) (x m : ℕ) : ℝ :=
  ∑ S ∈ oneMarks x m, weight q x S

def markedU2 (q : Test) (x m : ℕ) : ℝ :=
  ∑ z ∈ twoMarks x m, (weight q x (insert z.2 z.1) - weight q x z.1)

/-- Keep the actual label, in particular both signed subtractions
inside the middle term, at the same integer m. -/
def piece (c : Part) (q : Test) (x m : ℕ) : ℝ :=
  if admissible x m then
    match c with
    | .first => markedU1 q x m
    | .second => markedU2 q x m
    | .triple => orderedR3 q x m
    | .correction => if middle x m then label q x m - markedU1 q x m - markedU2 q x m else 0
  else 0

theorem marked_identity (q : Test) (hq : SupportedTest q) (hx : 32768 ≤ x)
    (hl : x ≤ m) (hu : m ≤ 2*x) :
    label q x m = piece .first q x m + piece .second q x m +
      piece .triple q x m + piece .correction q x m := by
  have hx' : 1 < x := by omega
  by_cases h : admissible x m
  · have h1 : u1 q x m = markedU1 q x m := u1_marked q hx' h
    have h2 : u2 q x m = markedU2 q x m := u2_marked q hx' h
    have h3 := r3_ordered q hx' h
    simpa only [piece,ite_eq_left h,middleTerm,h1,h2,h3] using
      pointwise_identity q hq hx h.1 hl (by exact_mod_cast hu)
  · simpa only [piece,ite_eq_right h,add_zero,zR] using restrict_label q hx' hl

theorem shifted_marked (q : Test) (hq : SupportedTest q) (i : Owner) {r : ℕ}
    (hx : 32768 ≤ x) (hn : n ∈ short x w r) :
    label q x (n+shift i) = piece .first q x (n+shift i) + piece .second q x (n+shift i) +
      piece .triple q x (n+shift i) + piece .correction q x (n+shift i) := by
  obtain ⟨hl,_,_,hu⟩ := GateAuditCenter.short_bounds i (by omega) hn
  exact marked_identity q hq hx (hl.trans (Nat.le_add_right _ _)) hu

theorem shifted_range (i : Owner) (hx : 32768 ≤ x)
    (hm : m ∈ Icc (x+shift i) (2*x-168+shift i)) :
    x ≤ m ∧ m ≤ 2*x := by
  have hs := Local.shift_bound i
  have hb := mem_Icc.mp hm
  omega

/-- First centre. Keep the wheel, owner shift and hit mask. -/
def hitSum (c : Part) (q : Test) (i : Owner) (r : ℕ)
    (a b : Word x w i) (e : Hits x w) : ℝ :=
  ∑ n ∈ short x w r, if uses n a b e then piece c q x (n+shift i) else 0

/-- Unit centre, including compatibility and the entire original modulus. -/
def unitSum (c : Part) (q : Test) (i : Owner) (a b : Word x w i) (e : Hits x w) : ℝ :=
  ∑ m ∈ window i x, share m a b e * piece c q x m

def partDelta (c : Part) (q : Test) (i : Owner) (r : ℕ)
    (a b : Word x w i) (e : Hits x w) : ℝ :=
  hitSum c q i r a b e - unitSum c q i a b e

theorem hit_identity (q : Test) (hq : SupportedTest q) (hx : 32768 ≤ x)
    (i : Owner) (r : ℕ) (a b : Word x w i) (e : Hits x w) :
    (∑ n ∈ short x w r, if uses n a b e then label q x (n+shift i) else 0) =
      hitSum .first q i r a b e + hitSum .second q i r a b e +
      hitSum .triple q i r a b e + hitSum .correction q i r a b e := by
  simp only [hitSum, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  split_ifs
  · exact shifted_marked q hq i hx hn
  · simp

theorem unit_identity (q : Test) (hq : SupportedTest q) (hx : 32768 ≤ x)
    (i : Owner) (a b : Word x w i) (e : Hits x w) :
    (∑ m ∈ window i x, share m a b e * label q x m) =
      unitSum .first q i a b e + unitSum .second q i a b e +
      unitSum .triple q i a b e + unitSum .correction q i a b e := by
  simp only [unitSum, ← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨hl,hu⟩ := shifted_range i hx (mem_filter.mp hm).1
  rw [marked_identity q hq hx hl hu, mul_add, mul_add, mul_add]

/-- The actual centre from Target168GateAuditCenterLimit, with the same
r, a, b, e in all four summands. There is no compatibility assumption. -/
theorem discrepancy_identity (q : Test) (hq : SupportedTest q) (hx : 32768 ≤ x)
    (i : Owner) (r : ℕ) (a b : Word x w i) (e : Hits x w) :
    discrepancy q i r a b e =
      partDelta .first q i r a b e + partDelta .second q i r a b e +
      partDelta .triple q i r a b e + partDelta .correction q i r a b e := by
  rw [discrepancy, hit_identity q hq hx, unit_identity q hq hx]
  unfold partDelta
  abel

theorem inner {j k : ℕ} (hj : j < 18) (hk : k < 18) (hx : 32768 ≤ x)
    (i : Owner) (r : ℕ) (a b : Word x w i) (e : Hits x w) :
    discrepancy (.inner j k) i r a b e =
      partDelta .first (.inner j k) i r a b e + partDelta .second (.inner j k) i r a b e +
      partDelta .triple (.inner j k) i r a b e + partDelta .correction (.inner j k) i r a b e :=
  discrepancy_identity (.inner j k) ⟨hj,hk⟩ hx i r a b e

theorem last {j : ℕ} (hj : j < 18) (hx : 32768 ≤ x)
    (i : Owner) (r : ℕ) (a b : Word x w i) (e : Hits x w) :
    discrepancy (.last j) i r a b e =
      partDelta .first (.last j) i r a b e + partDelta .second (.last j) i r a b e +
      partDelta .triple (.last j) i r a b e + partDelta .correction (.last j) i r a b e :=
  discrepancy_identity (.last j) hj hx i r a b e

theorem single_zero (hx : 32768 ≤ x)
    (i : Owner) (r : ℕ) (a b : Word x w i) (e : Hits x w) :
    discrepancy (.single 0) i r a b e =
      partDelta .first (.single 0) i r a b e + partDelta .second (.single 0) i r a b e +
      partDelta .triple (.single 0) i r a b e + partDelta .correction (.single 0) i r a b e :=
  discrepancy_identity (.single 0) rfl hx i r a b e

/-- The corresponding expression in an original progression, on the
whole shifted interval. A residue and its unit centre are never changed
between pieces. In particular Q may be modulus e for the actual hits. -/
def classPart (c : Part) (q : Test) (i : Owner) (x Q u : ℕ) : ℝ :=
  ∑ m ∈ Icc (x+shift i) (2*x-168+shift i),
    ((if Nat.ModEq Q m u then (1:ℝ) else 0) -
      (if m.Coprime Q then 1 / (Q.totient:ℝ) else 0)) * piece c q x m

theorem progression_identity (q : Test) (hq : SupportedTest q) (hx : 32768 ≤ x)
    (i : Owner) (Q u : ℕ) :
    (∑ m ∈ Icc (x+shift i) (2*x-168+shift i),
      ((if Nat.ModEq Q m u then (1:ℝ) else 0) -
        (if m.Coprime Q then 1 / (Q.totient:ℝ) else 0)) * label q x m) =
      classPart .first q i x Q u + classPart .second q i x Q u +
      classPart .triple q i x Q u + classPart .correction q i x Q u := by
  simp only [classPart, ← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨hl,hu⟩ := shifted_range i hx hm
  rw [marked_identity q hq hx hl hu, mul_add, mul_add, mul_add]

end PrimeGap37.ExtP
end

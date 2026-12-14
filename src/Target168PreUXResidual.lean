import Target168PreUXBands
import Target168PreUXColumns

/-! Add the three paid pieces to the signed residual on the full window.
The free quotient and unsplit marked/colour terms are displayed explicitly. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open Helmert ExtY
open Helmert.Box (Owner)
open Harmonic (shift)
open GateAuditCenter (Test)
variable {x R n j k : ℕ} {i : Owner} {T : Test}

def allKeys (T : Test) (i : Owner) (x R : ℕ) := keys i x R (head T x) (cutoff T x) (target T x)
def vals (T : Test) (x R : ℕ) := value x R (head T x) (cutoff T x) (target T x)
def free (T : Test) (x : ℕ) :=
  conv (freeCoeff (head T x) (cutoff T x) (target T x)) (fun _ => 1)
def groupedDiff (T : Test) (x R n : ℕ) :=
  singleSum T x n - frozen (head T x) (cutoff T x) (target T x) R n
def edge (T : Test) (i : Owner) (x R : ℕ) := spill i x R (head T x) (cutoff T x) (target T x)

theorem residual_split (hl : Legal T j k) (hx : 32768 ≤ x) (hR : 4 ≤ R)
    (hn : n ∈ Icc 1 (3*x)) :
    PreX.residual T i x (allKeys T i x R) (vals T x R) n =
      (if n ∈ interval i x then
        others T x n + free T x n - repeated T x n + groupedDiff T x R n else 0) +
      (if n ∈ band i x R false then edge T i x R n else 0) +
      (if n ∈ band i x R true then edge T i x R n else 0) := by
  have ha : 168 ≤ x := by omega
  have hlo : n ∈ band i x R false → n < x + shift i :=
    fun h => ((mem_filter.mp h).2 : n < x + shift i ∧ _).1
  have hhi : n ∈ band i x R true → 2*x-168 + shift i < n :=
    fun h => ((mem_filter.mp h).2 : 2*x-168 + shift i < n ∧ _).1
  have hd : n ∈ band i x R false → n ∉ band i x R true := by
    intro h g
    have h1 := hlo h
    have h2 := hhi g
    omega
  rw [PreX.residual]
  by_cases h : n ∈ interval i x
  · have hm := window_bounds h ha
    have hl' : n ∉ band i x R false := fun hh => (hlo hh).not_ge (mem_Icc.mp h).1
    have hu' : n ∉ band i x R true := fun hh => (hhi hh).not_ge (mem_Icc.mp h).2
    simp only [ite_eq_left h,ite_eq_right hl',ite_eq_right hu',add_zero]
    rw [columns_restore hl hx hm.1 hm.2,groupedDiff,← key_inside _ _ _ _ ha h]
    unfold free allKeys vals
    ring
  simp only [ite_eq_right h,sum_const_zero,zero_sub,zero_add]
  change edge T i x R n = _
  by_cases h' : n ∈ band i x R false
  · rw [ite_eq_left h',ite_eq_right (hd h'),add_zero]
  by_cases h'' : n ∈ band i x R true
  · rw [ite_eq_right h',ite_eq_left h'',zero_add]
  rw [ite_eq_right h',ite_eq_right h'',zero_add]
  by_contra he
  exact (spill_support ha hR hn h he).elim h' h''

#print axioms residual_split
end PrimeGap37.PreUX

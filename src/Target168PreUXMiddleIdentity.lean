import Target168PreUXMiddleEdges

/-! The signed identity for both actual middle rows on the common
master window. All summands retain their physical sign. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open GateAuditCenter (Test)
open Helmert.Box (Owner)
open Helmert.Harmonic (shift)
variable {x R m : ℕ} {i : Owner}

def middleCore (T : Test) (x m : ℕ) :=
  if Squarefree m then midSource T x m else 0

theorem middle_core (T : Test) (i : Owner) (x R m : ℕ) :
    middleCore T x m = midGroup T i x R m +
      (midHard T i x R false m + midHard T i x R true m + midSoft T i x R m + midBad T i x R m) := by
  rw [←mid_split,middleCore,midError,midBad]
  split <;> ring

theorem middle_identity (T : Test) (hx : 168 ≤ x) (hR : 4 ≤ R) (hm : m ∈ Icc 1 (3*x)) :
    (if m ∈ ExtY.interval i x then middleCore T x m else 0) = midGroup T i x R m +
      (if m ∈ ExtY.interval i x then midHard T i x R false m + midHard T i x R true m +
        midSoft T i x R m + midBad T i x R m else 0) +
      (if m ∈ band i x R false then -midGroup T i x R m else 0) +
      (if m ∈ band i x R true then -midGroup T i x R m else 0) := by
  have hlo : m ∈ band i x R false → m < x + shift i :=
    fun h => ((mem_filter.mp h).2 : m < x + shift i ∧ _).1
  have hhi : m ∈ band i x R true → 2*x-168 + shift i < m :=
    fun h => ((mem_filter.mp h).2 : 2*x-168 + shift i < m ∧ _).1
  by_cases h : m ∈ ExtY.interval i x
  · have hl' : m ∉ band i x R false := fun hh => (hlo hh).not_ge (mem_Icc.mp h).1
    have hu' : m ∉ band i x R true := fun hh => (hhi hh).not_ge (mem_Icc.mp h).2
    simp only [ite_eq_left h,ite_eq_right hl',ite_eq_right hu',add_zero]
    exact middle_core T i x R m
  have hb : m ∈ band i x R false → m ∉ band i x R true := by
    intro h g
    have h1 := hlo h
    have h2 := hhi g
    omega
  simp only [ite_eq_right h,add_zero]
  by_cases h' : m ∈ band i x R false
  · rw [ite_eq_left h',ite_eq_right (hb h')]; ring
  rw [ite_eq_right h']
  by_cases h'' : m ∈ band i x R true
  · rw [ite_eq_left h'']; ring
  rw [ite_eq_right h'',add_zero,add_zero]
  exact Eq.symm (Classical.byContradiction
    fun he => (middle_overhang hx hR hm h he).elim h' h'')

theorem middle_actual (T : Test) (x m : ℕ) :
    midSource T x m =
      match T with
      | .single (k+1) => middleSum x (RoughLabel.a (k+1)) (qMiddleWeight (k+1) x) m
      | _ => middleSum x 0.4 (pMiddleWeight T x) m := by
  cases T with
  | inner | last => rfl
  | single k => cases k <;> rfl

#print axioms middle_core
#print axioms middle_identity
#print axioms middle_actual
end PrimeGap37.PreUX

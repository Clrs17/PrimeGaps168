import Target168GateAuditPrice
import Target168RoughHilbert
import Target168RoughSchedule

/-! target168_rough_label.md. All labels act on m=n+h_i, with the same
    actual prime set, the original powerset and fixed cutoffs. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughLabel
open RoughInner (wt mass)
open RoughSchedule (grid read valid valid_grid)
open GateAuditOrdinary (cut radius cut_bounds)

def alphaBeta : List (ℕ × ℕ) := [(36,183),(61,319),(80,429),(95,521),(106,591)]
def high : List (List ℤ) :=
  [[414,-46,-470,-418,1576,-4,-4222,0,0],
   [425,-42,-424,-424,1528,-19,-4080,0,0],
   [430,-36,-374,-424,1478,-34,-3931,0,0],
   [431,-28,-327,-419,1429,-44,-3798,0,0],
   [426,-5,-253,-396,1334,-60,-3535,0,0],
   [419,50,-205,-352,1213,-55,-3204,0,0],
   [412,141,-187,-286,1060,-21,-2829,-2558,0],
   [408,298,-200,-173,811,30,-2150,-1769,0],
   [430,522,-256,-18,427,114,-1160,-678,0],
   [370,434,0,0,0,214,-464,394,0],
   [384,423,0,0,0,179,-405,464,0],
   [398,419,0,0,0,145,-367,548,-1415]]
def coeff (k n : ℕ) : ℝ := ((high[k-6]!)[n]! : ℤ) / (1000:ℝ)
def a (k : ℕ) := read (grid[k]!).2.1
def u (k : ℕ) := read (grid[k]!).2.2.1
def I (k : ℕ) := read (grid[k]!).2.2.2.1
def lam (k : ℕ) := 1-2*a k
def zeta (k : ℕ) := 1-a k-I k-0.00002
def edge (k : ℕ) := lam k+u k

def single (k : ℕ) (z : ℝ) : ℝ := if k ≤ 5 then 0 else
  coeff k 0 + 5*coeff k 1*(z-0.3) + 5*coeff k 2*max (z-edge k) 0 +
    if z < edge k then coeff k 3 else 0
def small (k x : ℕ) (D : Finset ℕ) : Prop := mass x D < a k
def inversion (k x : ℕ) (D : Finset ℕ) : ℝ :=
  (-1:ℝ)^D.card * (1-∑ p ∈ D, single k (wt x p))
def removable (k x : ℕ) (D : Finset ℕ) : Prop :=
  ∃ p ∈ D, wt x p < zeta k ∧ small k x (D.erase p)
def minimalThree (k x : ℕ) (D : Finset ℕ) : Prop :=
  D.card = 3 ∧ ∀ p ∈ D, small k x (D.erase p)
def lowCharge (k x : ℕ) (D : Finset ℕ) : ℝ :=
  (alphaBeta[k-1]!).1 / (100:ℝ) +
    (alphaBeta[k-1]!).2 / (100:ℝ) / (5*a k-2)*(mass x D-3/5) - 6
def mark (k x : ℕ) (D : Finset ℕ) : ℝ :=
  if k ≤ 5 then if minimalThree k x D then lowCharge k x D else 0
  else if 2 ≤ D.card ∧ D.card ≤ 5 ∧ removable k x D then coeff k (D.card+3) else 0

def admissible (k x : ℕ) (U V Z : Finset ℕ) : Prop :=
  U.Nonempty ∧ V.Nonempty ∧ Z.Nonempty ∧ small k x U ∧ small k x V ∧ small k x Z ∧
  (k ≤ 5 ∨ min (mass x U) (min (mass x V) (mass x Z)) < edge k)
def colour (k x : ℕ) (U V Z : Finset ℕ) : ℝ :=
  if admissible k x U V Z then (if k ≤ 5 then 2 else coeff k 4)/6 else 0
def three (k x : ℕ) (F : Finset ℕ) : ℝ :=
  ∑ U ∈ F.powerset, ∑ V ∈ (F \ U).powerset, colour k x U V ((F \ U) \ V)
def full (k x : ℕ) (F : Finset ℕ) : ℝ :=
  (∑ D ∈ F.powerset, if small k x D then inversion k x D else mark k x D) + three k x F

def support (k x m : ℕ) : Prop :=
  Squarefree m ∧ (∀ p ∈ m.primeFactors, lam k ≤ wt x p) ∧
  (∀ D ⊆ m.primeFactors, small k x D ∨ 1-a k < mass x D)
def A (k x m : ℕ) : ℝ :=
  if m.Prime then 1 else
  if 1 ≤ k ∧ k < 18 ∧ support k x m then full k x m.primeFactors else 0

variable {k x m : ℕ}

theorem index_valid (hk : k < 18) : valid (grid[k]!) := by
  have he : k < grid.length := by rw [show grid.length = 18 by rfl]; exact hk
  rw [getElem!_pos grid k he]
  exact valid_grid _ (List.getElem_mem he)

theorem lambda_large (hk : k < 18) : 0.089 < lam k := by
  have h := index_valid hk
  unfold valid at h
  exact (RoughSchedule.filters h).1

theorem prime_value (k x : ℕ) (hm : m.Prime) : A k x m = 1 := by rw [A,ite_eq_left hm]
theorem atom (x m : ℕ) : A 0 x m = if m.Prime then 1 else 0 := by simp [A]

theorem composite (hn : ¬m.Prime) (ha : A k x m ≠ 0) :
    1 ≤ k ∧ k < 18 ∧ support k x m := by
  by_contra h
  exact ha (by rw [A,ite_eq_right hn,ite_eq_right h])

theorem squarefree (ha : A k x m ≠ 0) : Squarefree m := by
  by_cases h : m.Prime
  · exact h.squarefree
  exact (composite h ha).2.2.1

theorem small_rough (hx : 1 < x) (hm : x ≤ m) (ha : A k x m ≠ 0) :
    RoughHilbert.rough (cut x .small) m := by
  by_cases hn : m.Prime
  · exact RoughHilbert.prime_rough hn ((cut_bounds hx .small).2.trans_le hm)
  obtain ⟨_,hk,_,hp,_⟩ := composite hn ha
  intro p h
  have hx' : (1:ℝ) < x := by exact_mod_cast hx
  have hp' : (0:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).pos
  have hb := (lambda_large hk).trans_le (hp p h)
  rw [wt,lt_div_iff₀ (Real.log_pos hx')] at hb
  rw [cut,Nat.floor_lt (by positivity),← Real.log_lt_log_iff (by positivity) hp',
    Real.log_rpow (zero_lt_one.trans hx')]
  exact hb

theorem low_inv (hk : k ≤ 5) (x : ℕ) (D : Finset ℕ) :
    inversion k x D = (-1:ℝ)^D.card := by simp [inversion,single,hk]

theorem ordered_symm (k x : ℕ) (U V Z : Finset ℕ) :
    colour k x U V Z = colour k x V U Z := by
  have he : admissible k x U V Z ↔ admissible k x V U Z := by
    unfold admissible
    rw [min_left_comm]
    tauto
  simp only [colour,he]

theorem no_three (hk : 15 ≤ k) (hk' : k < 18) (x : ℕ) (F : Finset ℕ) :
    three k x F = 0 := by
  have he : coeff k 4 = 0 := by
    interval_cases k <;> norm_num [coeff,high]
  simp [three,colour,show ¬k ≤ 5 by omega,he]

#print axioms index_valid
#print axioms lambda_large
#print axioms prime_value
#print axioms atom
#print axioms composite
#print axioms squarefree
#print axioms small_rough
#print axioms low_inv
#print axioms ordered_symm
#print axioms no_three
end PrimeGap37.RoughLabel
end

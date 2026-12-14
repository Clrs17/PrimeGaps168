import Target168PreUXRegular
import Target168FrozenStopping

/-! target168_last_solution.md §1. Concrete representatives from
the original four integer cells and an ordered stopping expansion.
The threshold can vary with all these cells, never with a modulus. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open SwitchStopping
open RoughInner (wt)
variable {x R P u v w n : ℕ} {a l J : ℝ}

def rep (R x n : ℕ) := lo (slab R x (bin R n))
def anchor (R x P v w : ℕ) : ℝ := (rep R x P:ℝ) * max (rep R x v:ℝ) (rep R x w)
def finePhi (x : ℕ) (l : ℝ) (w : ℕ) : ℝ :=
  if ∀ p ∈ w.primeFactors, l ≤ wt x p then 1 else 0
def crossed (x : ℕ) (a l J : ℝ) (w : ℕ) : ℝ :=
  crossSum ((x:ℝ)^a/J) 1 w (smallPrimes ((x:ℝ)^l))
def unhit (x : ℕ) (a l J : ℝ) (w : ℕ) : ℝ :=
  freeSum ((x:ℝ)^a/J) 1 w (smallPrimes ((x:ℝ)^l))

def opened (x R P : ℕ) (a l : ℝ) (u v w : ℕ) : ℝ :=
  let J₁ := anchor R x P v w
  let J₂ := anchor R x P u w
  let J₃ := anchor R x P u v
  crossed x a l J₁ u * finePhi x l v * finePhi x l w +
  unhit x a l J₁ u * crossed x a l J₂ v * finePhi x l w +
  unhit x a l J₁ u * unhit x a l J₂ v * crossed x a l J₃ w +
  unhit x a l J₁ u * unhit x a l J₂ v * unhit x a l J₃ w

theorem rep_bounds (R : ℕ) (hn : n ∈ Icc 1 (2*x)) :
    0 < rep R x n ∧ rep R x n ≤ n ∧ bin R (rep R x n) = bin R n := by
  have h : n ∈ slab R x (bin R n) := mem_filter.mpr ⟨hn,rfl⟩
  have hh : (slab R x (bin R n)).Nonempty := ⟨n,h⟩
  rw [rep,lo,dite_eq_left hh]
  have hm := mem_filter.mp (min'_mem _ hh)
  exact ⟨(mem_Icc.mp hm.1).1,min'_le _ _ h,hm.2⟩

theorem anchor_range (R : ℕ) (hp : P ∈ Icc 1 (2*x))
    (hv : v ∈ Icc 1 (2*x)) (hw : w ∈ Icc 1 (2*x))
    (hv' : (P:ℝ)*v < (x:ℝ)^a) (hw' : (P:ℝ)*w < (x:ℝ)^a) :
    0 < anchor R x P v w ∧ anchor R x P v w < (x:ℝ)^a := by
  obtain ⟨h1,h2,_⟩ := rep_bounds R hp
  obtain ⟨h3,h4,_⟩ := rep_bounds R hv
  obtain ⟨h5,h6,_⟩ := rep_bounds R hw
  rw [anchor]
  refine ⟨by positivity,?_⟩
  rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]
  exact max_lt (lt_of_le_of_lt (by gcongr) hv') (lt_of_le_of_lt (by gcongr) hw')

theorem frozen_phi (hx : 1 < x) (hn : 0 < n) (hJ : 0 < J) (hj : J < (x:ℝ)^a) :
    finePhi x l n = crossed x a l J n + unhit x a l J n := by
  have h1 : (1:ℝ) < x := by exact_mod_cast hx
  have he : (∀ p ∈ n.primeFactors, l ≤ wt x p) ↔
      (∀ p ∈ n.primeFactors, (x:ℝ)^l ≤ p) := by
    apply forall_congr'
    intro p
    apply forall_congr'
    intro hp
    have hpt : (0:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    exact Real.le_logb_iff_rpow_le h1 hpt
  have h0 : finePhi x l n = roughQ ((x:ℝ)^l) n := by
    rw [finePhi,rough_quotient _ _ hn]
    simp only [he]
  rw [h0,crossed,unhit,←Int.cast_add,←frozen_stopping_identity _ _ _ _ hJ hj]
  rfl

theorem opened_exact (hx : 1 < x) (R : ℕ) (hp : P ∈ Icc 1 (2*x))
    (hu : u ∈ Icc 1 (2*x)) (hv : v ∈ Icc 1 (2*x)) (hw : w ∈ Icc 1 (2*x))
    (hu' : (P:ℝ)*u < (x:ℝ)^a) (hv' : (P:ℝ)*v < (x:ℝ)^a) (hw' : (P:ℝ)*w < (x:ℝ)^a) :
    finePhi x l u * finePhi x l v * finePhi x l w = opened x R P a l u v w := by
  have h₁ := anchor_range R hp hv hw hv' hw'
  have h₂ := anchor_range R hp hu hw hu' hw'
  have h₃ := anchor_range R hp hu hv hu' hv'
  unfold opened
  rw [frozen_phi hx (mem_Icc.mp hu).1 h₁.1 h₁.2,
    frozen_phi hx (mem_Icc.mp hv).1 h₂.1 h₂.2,
    frozen_phi hx (mem_Icc.mp hw).1 h₃.1 h₃.2]
  ring

#print axioms rep_bounds
#print axioms anchor_range
#print axioms frozen_phi
#print axioms opened_exact
end PrimeGap37.PreUX

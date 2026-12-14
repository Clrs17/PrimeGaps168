import Target168PreClass
import Target168PreLattice

/-! rough_initial §1: actual sums of the ordered factors, with precisely
the residue detector and the coprime average from ExtY.boxProgression. -/
open Finset
open scoped Classical FourierTransform ContDiff
noncomputable section
namespace PrimeGap37.PrePoisson
open RoughInitial ExtV
variable {q : ℕ} [NeZero q]

theorem raw_sum0 (A : Root q) (S : Finset ℕ) (f : ℕ → Root q → ℂ) (Y Z : Root q → ℂ) :
    raw A (fun u => ∑ n ∈ S, f n u) Y Z = ∑ n ∈ S, raw A (f n) Y Z := by
  unfold raw
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext u
    rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [sum_mul]

theorem dev_sum0 (A : Root q) (S : Finset ℕ) (f : ℕ → Root q → ℂ) (Y Z : Root q → ℂ) :
    dev A (fun u => ∑ n ∈ S, f n u) Y Z = ∑ n ∈ S, dev A (f n) Y Z := by
  unfold dev
  simp_rw [raw_sum0]
  conv_lhs => rhs; lhs; rw [sum_comm]
  rw [sum_div,sum_sub_distrib]

theorem raw_sum1 (A : Root q) (S : Finset ℕ) (f : ℕ → Root q → ℂ) (X Z : Root q → ℂ) :
    raw A X (fun u => ∑ n ∈ S, f n u) Z = ∑ n ∈ S, raw A X (f n) Z := by
  unfold raw
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext u
    rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [mul_sum,sum_mul]

theorem dev_sum1 (A : Root q) (S : Finset ℕ) (f : ℕ → Root q → ℂ) (X Z : Root q → ℂ) :
    dev A X (fun u => ∑ n ∈ S, f n u) Z = ∑ n ∈ S, dev A X (f n) Z := by
  unfold dev
  simp_rw [raw_sum1]
  conv_lhs => rhs; lhs; rw [sum_comm]
  rw [sum_div,sum_sub_distrib]

theorem raw_sum2 (A : Root q) (S : Finset ℕ) (f : ℕ → Root q → ℂ) (X Y : Root q → ℂ) :
    raw A X Y (fun u => ∑ n ∈ S, f n u) = ∑ n ∈ S, raw A X Y (f n) := by
  unfold raw
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext u
    rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [mul_sum]

theorem dev_sum2 (A : Root q) (S : Finset ℕ) (f : ℕ → Root q → ℂ) (X Y : Root q → ℂ) :
    dev A X Y (fun u => ∑ n ∈ S, f n u) = ∑ n ∈ S, dev A X Y (f n) := by
  unfold dev
  simp_rw [raw_sum2]
  conv_lhs => rhs; lhs; rw [sum_comm]
  rw [sum_div,sum_sub_distrib]

def detect (q a n : ℕ) : ℂ :=
  (if Nat.ModEq q n a then (1:ℂ) else 0) -
  (if n.Coprime q then 1/(q.totient:ℂ) else 0)

def integerSum (q a m : ℕ) (f g h : ℝ → ℂ) (X Y Z : ℝ)
    (S T U : Finset ℕ) : ℂ :=
  ∑ r ∈ S, ∑ s ∈ T, ∑ t ∈ U,
    detect q a (m*(r*s*t)) * (f ((r:ℝ)/X) * g ((s:ℝ)/Y) * h ((t:ℝ)/Z))

theorem integer_unit (a m : ℕ) (ha : a.Coprime q) (hm : m.Coprime q)
    (f g h : ℝ → ℂ) (X Y Z : ℝ) (S T U : Finset ℕ) :
    integerSum q a m f g h X Y Z S T U =
    dev (ZMod.unitOfCoprime a ha / ZMod.unitOfCoprime m hm)
      (axisSum f X S) (axisSum g Y T) (axisSum h Z U) := by
  have axis (F : ℝ → ℂ) (N : ℝ) (I : Finset ℕ) :
      (axisSum F N I : Root q → ℂ) = fun u => ∑ n ∈ I, atom n (F ((n:ℝ)/N)) u := rfl
  rw [axis,axis,axis,dev_sum0]
  simp_rw [dev_sum1,dev_sum2,dev_atom]
  rfl

omit [NeZero q] in
theorem integer_nonunit (a m : ℕ) (ha : a.Coprime q) (hm : ¬m.Coprime q)
    (f g h : ℝ → ℂ) (X Y Z : ℝ) (S T U : Finset ℕ) :
    integerSum q a m f g h X Y Z S T U = 0 := by
  refine sum_eq_zero fun r _ => sum_eq_zero fun s _ => sum_eq_zero fun t _ => ?_
  have h1 : ¬ (m*(r*s*t)).Coprime q := fun H => hm (Nat.coprime_mul_iff_left.mp H).1
  have h2 : ¬ Nat.ModEq q (m*(r*s*t)) a := by
    intro he
    apply h1
    rw [Nat.coprime_iff_gcd_eq_one,he.gcd_eq]
    exact ha.gcd_eq_one
  simp [detect,h1,h2]

theorem integer_lattice (a m : ℕ) (ha : a.Coprime q) (hm : m.Coprime q)
    (f g h : ℝ → ℂ) (X Y Z : ℝ) (S T U : Finset ℕ)
    (hf : supported f X S) (hg : supported g Y T) (hh : supported h Z U) :
    integerSum q a m f g h X Y Z S T U =
    dev (ZMod.unitOfCoprime a ha / ZMod.unitOfCoprime m hm)
      (lattice f X) (lattice g Y) (lattice h Z) := by
  rw [integer_unit a m ha hm, funext (axis_lattice f X S hf : ∀ u : Root q, _),
    funext (axis_lattice g Y T hg : ∀ u : Root q, _),
    funext (axis_lattice h Z U hh : ∀ u : Root q, _)]

#print axioms integer_unit
#print axioms integer_nonunit
#print axioms integer_lattice
end PrimeGap37.PrePoisson
end

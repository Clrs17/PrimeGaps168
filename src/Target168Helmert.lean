import Mathlib

/-!
  target168_helmert.md §1. Cell indices use zero-based labels.
  h^(-37/2) is absorbed by using counting norm on the rescaled table.
  Each actual owner occupies one of 37 slots.
-/
open Finset
namespace PrimeGap37.Helmert

noncomputable section
variable {N : ℕ}

def raw (j a : ℕ) : ℝ := if a < j then 1 else if a = j then -(j : ℝ) else 0

private lemma split_at_label (f : ℕ → ℝ) {j : ℕ} (h : j < N)
    (h₀ : ∀ a, j < a → f a = 0) :
    (∑ a : Fin N, f a.val) = (∑ a ∈ range j, f a) + f j := by
  rw [Fin.sum_univ_eq_sum_range f, ← sum_range_succ, ← sum_range_add_sum_Ico f h]
  suffices (∑ a ∈ Ico (j+1) N, f a) = 0 by rw [this, add_zero]
  exact sum_eq_zero fun i hi => h₀ i (mem_Ico.mp hi).1

def D (j : ℕ) (a : Fin N) : ℝ := raw j a.val / Real.sqrt ((j : ℝ) * (j + 1))

theorem cell_sum {j : ℕ} (h : j < N) : (∑ a : Fin N, D j a) = 0 := by
  unfold D
  rw [← sum_div, split_at_label (raw j) h]
  · have h1 : ∑ a ∈ range j, raw j a = ∑ _a ∈ range j, (1 : ℝ) :=
      sum_congr rfl fun i hi => by simp [raw, mem_range.mp hi]
    rw [h1]
    simp [raw]
  · intro i hi
    simp [raw, hi.ne', hi.not_gt]

theorem cell_norm {j : ℕ} (h₁ : 0 < j) (h : j < N) :
    (∑ a : Fin N, D j a * D j a) = 1 := by
  simp only [D, div_mul_div_comm]
  rw [← sum_div, split_at_label (fun a => raw j a * raw j a) h]
  · have h2 : ∑ a ∈ range j, raw j a * raw j a = ∑ _a ∈ range j, (1 : ℝ) :=
      sum_congr rfl fun i hi => by simp [raw, mem_range.mp hi]
    rw [h2, ← sq (Real.sqrt _), Real.sq_sqrt (by positivity), div_eq_iff (by positivity)]
    simp [raw]
    ring
  · intro i hi
    simp [raw, hi.ne', hi.not_gt]

private lemma cell_lower {j k : ℕ} (h : j < N) (lt : j < k) :
    (∑ a : Fin N, D j a * D k a) = 0 := by
  calc
    _ = (∑ a : Fin N, D j a) * (1 / Real.sqrt ((k : ℝ) * (k+1))) := by
      rw [sum_mul]
      refine sum_congr rfl ?_
      intro i _
      by_cases h2 : i.val < k
      · simp [D, raw, h2]
      have h3 := lt.trans_le (le_of_not_gt h2)
      simp [D, raw, h3.ne', h3.not_gt]
    _ = _ := by rw [cell_sum h, zero_mul]

theorem cell_pair {j k : ℕ} (pj : 0 < j) (h : j < N) (h' : k < N) :
    (∑ a : Fin N, D j a * D k a) = if j = k then 1 else 0 := by
  rcases lt_trichotomy j k with hj|hj|hj
  · rw [ite_eq_right hj.ne, cell_lower h hj]
  · subst k
    rw [ite_eq_left rfl, cell_norm pj h]
  · rw [ite_eq_right hj.ne']
    simp_rw [mul_comm (D j _) (D k _)]
    exact cell_lower h' hj

abbrev Tag := Fin 37 → ℕ
abbrev Point (N : ℕ) := Fin 37 → Fin N

def valid (N L : ℕ) (j : Tag) : Prop :=
  (∀ i, 0 < j i ∧ j i < N) ∧ ∑ i, j i ≤ L

def tensor (j : Tag) (x : Point N) : ℝ := ∏ i, D (j i) (x i)

theorem physical_support {L : ℕ} {j : Tag} (hj : valid N L j)
    {x : Point N} (hx : tensor j x ≠ 0) :
    (∑ i, ((x i).val + 1)) ≤ L + 37 := by
  have le : ∀ i, (x i).val ≤ j i := by
    intro i
    by_contra! hn
    apply hx
    exact prod_eq_zero (mem_univ i) (by simp [D, raw, hn.ne', hn.not_gt])
  rw [sum_add_distrib]
  simpa using Nat.add_le_add_right ((sum_le_sum (fun i _ => le i)).trans hj.2) 37

theorem tensor_pair {L : ℕ} {j k : Tag} (hj : valid N L j) (hk : valid N L k) :
    (∑ x : Point N, tensor j x * tensor k x) = if j = k then 1 else 0 := by
  simp only [tensor, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (a : Fin N) => D (j i) a * D (k i) a)]
  have he : ∀ i, (∑ a : Fin N, D (j i) a * D (k i) a) =
      if j i = k i then 1 else 0 :=
    fun i => cell_pair (hj.1 i).1 (hj.1 i).2 (hk.1 i).2
  simp_rw [he]
  split_ifs with h
  · subst k
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem erase_tensor {L : ℕ} {j : Tag} (hj : valid N L j) (i : Fin 37) (x : Point N) :
    (∑ a : Fin N, tensor j (Function.update x i a)) = 0 := by
  let C := ∏ l ∈ univ.erase i, D (j l) (x l)
  have h : ∀ a, tensor j (Function.update x i a) = C * D (j i) a := by
    intro a
    unfold tensor
    rw [← prod_erase_mul _ _ (mem_univ i), Function.update_self]
    refine congrArg (· * D (j i) a) ?_
    exact prod_congr rfl fun u hu => by rw [Function.update_of_ne (mem_erase.mp hu).1]
  simp_rw [h]
  rw [← mul_sum, cell_sum (hj.1 i).2, mul_zero]

def projection (A : Finset Tag) (F : Point N → ℝ) (x : Point N) : ℝ :=
  ∑ j ∈ A, (∑ y, F y * tensor j y) * tensor j x

theorem erase_projection {L : ℕ} (A : Finset Tag) (h : ∀ j ∈ A, valid N L j)
    (F : Point N → ℝ) (i : Fin 37) (x : Point N) :
    (∑ a : Fin N, projection A F (Function.update x i a)) = 0 := by
  unfold projection
  rw [sum_comm]
  refine sum_eq_zero fun j hj => ?_
  rw [← mul_sum, erase_tensor (h j hj), mul_zero]

theorem restrict_projection {L : ℕ} (A : Finset Tag) (h : ∀ j ∈ A, valid N L j)
    (F : Point N → ℝ) (x : Point N) (hx : L+37 < ∑ i, ((x i).val+1)) :
    projection A F x = 0 := by
  refine sum_eq_zero fun j hj => ?_
  rw [show tensor j x = 0 from by
    by_contra h'
    exact hx.not_ge (physical_support (h j hj) h'), mul_zero]

private theorem covariance (A : Finset Tag) (F G : Point N → ℝ) :
    (∑ x, G x * projection A F x) =
      ∑ j ∈ A, (∑ y, F y * tensor j y) * ∑ x, G x * tensor j x := by
  simp only [projection, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem coefficient {L : ℕ} (A : Finset Tag) (h : ∀ j ∈ A, valid N L j)
    (F : Point N → ℝ) {k : Tag} (hk : k ∈ A) :
    (∑ x, projection A F x * tensor k x) = ∑ x, F x * tensor k x := by
  simp only [projection, Finset.sum_mul A, mul_assoc]
  rw [sum_comm]
  calc
    _ = ∑ j ∈ A, (∑ y, F y * tensor j y) * (if j = k then (1 : ℝ) else 0) := by
      refine sum_congr rfl fun j hj => ?_
      rw [← mul_sum, tensor_pair (h j hj) (h k hk)]
    _ = _ := by simp [hk]

theorem denominator {L : ℕ} (A : Finset Tag) (h : ∀ j ∈ A, valid N L j)
    (F : Point N → ℝ) :
    (∑ x, (F x - projection A F x)^2) =
       (∑ x, F x ^ 2) - ∑ j ∈ A, (∑ x, F x * tensor j x)^2 := by
  have e₁ : (∑ x, F x * projection A F x) = ∑ j ∈ A, (∑ x, F x * tensor j x)^2 := by
    simp only [covariance, sq]
  have e₂ : (∑ x, projection A F x * projection A F x) =
      ∑ j ∈ A, (∑ x, F x * tensor j x)^2 := by
    rw [covariance]
    refine sum_congr rfl fun k hk => ?_
    rw [coefficient A h F hk, sq]
  have exp (a b : ℝ) : (a - b)^2 = a^2 - 2 * (a*b) + b*b := by ring
  simp only [exp, sum_add_distrib, sum_sub_distrib]
  rw [← mul_sum, e₁, e₂]
  ring

#print axioms erase_projection
#print axioms restrict_projection
#print axioms coefficient
#print axioms denominator
#print axioms cell_sum
#print axioms cell_norm
#print axioms cell_pair
#print axioms physical_support
#print axioms tensor_pair
#print axioms erase_tensor

end
end PrimeGap37.Helmert

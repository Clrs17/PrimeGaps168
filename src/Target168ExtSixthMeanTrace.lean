import Mathlib

 

open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtSixthMean

section Trace
variable {m n : Type*} [Fintype m] [Fintype n]

 
def sixthTrace (A : Matrix m n ℂ) : ℝ :=
  ∑ i, ∑ j, ‖((A.conjTranspose * A * A.conjTranspose) i j)‖ ^ 2

 
theorem sixthTrace_nonneg (A : Matrix m n ℂ) : 0 ≤ sixthTrace A := by
  unfold sixthTrace
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  positivity

 
theorem sixthTrace_eq_trace (A : Matrix m n ℂ) :
    sixthTrace A =
      (Matrix.trace (A * A.conjTranspose * (A * A.conjTranspose) *
        (A * A.conjTranspose))).re := by
  have hX : Matrix.trace (A * A.conjTranspose * (A * A.conjTranspose) *
      (A * A.conjTranspose)) =
      Matrix.trace ((A.conjTranspose * A * A.conjTranspose) *
        (A.conjTranspose * A * A.conjTranspose).conjTranspose) := by
    have h1 : A * A.conjTranspose * (A * A.conjTranspose) * (A * A.conjTranspose) =
        (A * A.conjTranspose * (A * A.conjTranspose) * A) * A.conjTranspose := by
      simp only [Matrix.mul_assoc]
    have h2 : (A.conjTranspose * A * A.conjTranspose).conjTranspose =
        A * A.conjTranspose * A := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm, h2]
    simp only [Matrix.mul_assoc]
  rw [hX]
  unfold sixthTrace
  have htr : Matrix.trace ((A.conjTranspose * A * A.conjTranspose) *
      (A.conjTranspose * A * A.conjTranspose).conjTranspose) =
      ∑ i, ∑ j, (A.conjTranspose * A * A.conjTranspose) i j *
        star ((A.conjTranspose * A * A.conjTranspose) i j) := by
    have h0 : Matrix.trace ((A.conjTranspose * A * A.conjTranspose) *
        (A.conjTranspose * A * A.conjTranspose).conjTranspose) =
        ∑ i, ((A.conjTranspose * A * A.conjTranspose) *
          (A.conjTranspose * A * A.conjTranspose).conjTranspose) i i := rfl
    rw [h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [htr]
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

 
private theorem sum_mul_sum_mul_sum {ι : Type*} [Fintype ι] (f g h : ι → ℂ) :
    (∑ a, f a) * (∑ b, g b) * (∑ c, h c) = ∑ a, ∑ b, ∑ c, (f a * g b) * h c := by
  have h1 : (∑ a, f a) * (∑ b, g b) = ∑ a, ∑ b, f a * g b := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  rw [h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]

 
theorem trace_three_expand (A : Matrix m n ℂ) :
    Matrix.trace (A * A.conjTranspose * (A * A.conjTranspose) * (A * A.conjTranspose)) =
      ∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c,
        A i a * star (A j a) * A j b * star (A k b) * A k c * star (A i c) := by
  have hB : ∀ i j, (A * A.conjTranspose) i j = ∑ a, A i a * star (A j a) := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have htr : Matrix.trace (A * A.conjTranspose * (A * A.conjTranspose) *
      (A * A.conjTranspose)) =
      ∑ i, ∑ j, ∑ k, (A * A.conjTranspose) i j * (A * A.conjTranspose) j k *
        (A * A.conjTranspose) k i := by
    have h0 : Matrix.trace (A * A.conjTranspose * (A * A.conjTranspose) *
        (A * A.conjTranspose)) =
        ∑ i, (A * A.conjTranspose * (A * A.conjTranspose) *
          (A * A.conjTranspose)) i i := rfl
    rw [h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
  rw [htr]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simp_rw [hB]
  rw [sum_mul_sum_mul_sum (fun a : n => A i a * star (A j a))
    (fun b : n => A j b * star (A k b)) (fun c : n => A k c * star (A i c))]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  ring

 
def block (A : Matrix m n ℂ) (S : Finset m) (T : Finset n) : Matrix m n ℂ :=
  fun i j => if i ∈ S ∧ j ∈ T then A i j else 0

 

 
def Pinching {α β : Type*} [Fintype α] [Fintype β] (ρ : m → α) (σ : n → β)
    (A : Matrix m n ℂ) : Prop :=
  ∑ x : α × β, sixthTrace (block A (univ.filter (fun i => ρ i = x.1))
      (univ.filter (fun j => σ j = x.2))) ≤ sixthTrace A

 
theorem sixthTrace_retained_le {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix m n ℂ) (ρ : m → α) (σ : n → β) (τ : α → β)
    (hP : Pinching ρ σ A) :
    (∑ a : α, sixthTrace (block A (univ.filter (fun i => ρ i = a))
      (univ.filter (fun j => σ j = τ a)))) ≤ sixthTrace A := by
  have h1 : (∑ a : α, sixthTrace (block A (univ.filter (fun i => ρ i = a))
      (univ.filter (fun j => σ j = τ a)))) =
      ∑ x ∈ univ.image (fun a : α => (a, τ a)),
        sixthTrace (block A (univ.filter (fun i => ρ i = x.1))
          (univ.filter (fun j => σ j = x.2))) := by
    refine Finset.sum_bij (fun a _ => (a, τ a)) ?_ ?_ ?_ ?_
    · intro a _
      exact mem_image_of_mem _ (mem_univ a)
    · intro a₁ _ a₂ _ h
      exact congrArg Prod.fst h
    · intro x hx
      obtain ⟨a, _, hax⟩ := mem_image.mp hx
      exact ⟨a, mem_univ a, hax⟩
    · intro a _
      rfl
  rw [h1]
  have h2 : (∑ x ∈ univ.image (fun a : α => (a, τ a)),
      sixthTrace (block A (univ.filter (fun i => ρ i = x.1))
        (univ.filter (fun j => σ j = x.2)))) ≤
      ∑ x : α × β, sixthTrace (block A (univ.filter (fun i => ρ i = x.1))
        (univ.filter (fun j => σ j = x.2))) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => sixthTrace_nonneg _)
  exact h2.trans hP

end Trace

#print axioms sixthTrace_nonneg
#print axioms sixthTrace_eq_trace
#print axioms sum_mul_sum_mul_sum
#print axioms trace_three_expand
#print axioms sixthTrace_retained_le

end PrimeGap37.ExtSixthMean
end

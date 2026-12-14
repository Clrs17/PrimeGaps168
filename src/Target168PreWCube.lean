import Target168ExtSixthMeanTrace
/-! 80:1668. Pinching on one side reduces to superadditivity of the
trace of a cube on positive semidefinite matrices. No external Schatten
inequality is needed here. -/
open Finset Matrix
open scoped Classical ComplexOrder
noncomputable section
namespace PrimeGap37.PreW
open ExtSixthMean
variable {n m : Type*} [Fintype n] [Fintype m]
set_option maxHeartbeats 1800000

def cube (A : Matrix n n ℂ) : ℝ := (A * A * A).trace.re

theorem cube_add {A B : Matrix n n ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    cube A + cube B ≤ cube (A+B) := by
  have h1 := (Complex.nonneg_iff.mp (ha.mul_mul_conjTranspose_same B).trace_nonneg).1
  have h2 := (Complex.nonneg_iff.mp (hb.mul_mul_conjTranspose_same A).trace_nonneg).1
  rw [hb.isHermitian.eq] at h1
  rw [ha.isHermitian.eq] at h2
  have h3 := trace_mul_cycle A A B
  have h4 := trace_mul_cycle A B A
  have h5 := trace_mul_cycle B B A
  have h6 := trace_mul_cycle B A B
  simp only [cube,Matrix.add_mul,Matrix.mul_add,trace_add,Complex.add_re]
  linarith only [h1,h2,congrArg Complex.re h3,congrArg Complex.re h4,
    congrArg Complex.re h5,congrArg Complex.re h6]

theorem cube_sum {α : Type*} (S : Finset α) (A : α → Matrix n n ℂ)
    (ha : ∀ a, (A a).PosSemidef) :
    (∑ a ∈ S, A a).PosSemidef ∧ ∑ a ∈ S, cube (A a) ≤ cube (∑ a ∈ S, A a) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    exact ⟨PosSemidef.zero,by simp [cube]⟩
  | @insert a S h ih =>
    rw [sum_insert h,sum_insert h]
    exact ⟨(ha a).add ih.1,(add_le_add_right ih.2 _).trans (cube_add (ha a) ih.1)⟩

theorem cube_left (A : Matrix m n ℂ) : sixthTrace A = cube (A*Aᴴ) :=
  sixthTrace_eq_trace A

theorem cube_right (A : Matrix m n ℂ) : sixthTrace A = cube (Aᴴ*A) := by
  rw [cube_left,cube,cube]
  congr 1
  rw [← Matrix.mul_assoc _ A Aᴴ,trace_mul_comm _ Aᴴ]
  simp only [Matrix.mul_assoc]

def rows {α : Type*} (A : Matrix m n ℂ) (ρ : m → α) (a : α) : Matrix m n ℂ :=
  fun i j => if ρ i = a then A i j else 0
def cols {β : Type*} (A : Matrix m n ℂ) (σ : n → β) (b : β) : Matrix m n ℂ :=
  fun i j => if σ j = b then A i j else 0

theorem row_cube {α : Type*} [Fintype α] (A : Matrix m n ℂ) (ρ : m → α) :
    ∑ a, sixthTrace (rows A ρ a) ≤ sixthTrace A := by
  have h : ∑ a, (rows A ρ a)ᴴ * rows A ρ a = Aᴴ * A := by
    ext i j
    rw [Matrix.sum_apply,Matrix.mul_apply]
    simp only [Matrix.mul_apply,conjTranspose_apply,rows]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_eq_single (ρ k)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  simp_rw [cube_right]
  exact (cube_sum univ _ (fun a => posSemidef_conjTranspose_mul_self (rows A ρ a))).2.trans_eq
    (congrArg cube h)

theorem col_cube {β : Type*} [Fintype β] (A : Matrix m n ℂ) (σ : n → β) :
    ∑ b, sixthTrace (cols A σ b) ≤ sixthTrace A := by
  have h : ∑ b, cols A σ b * (cols A σ b)ᴴ = A * Aᴴ := by
    ext i j
    rw [Matrix.sum_apply,Matrix.mul_apply]
    simp only [Matrix.mul_apply,conjTranspose_apply,cols]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_eq_single (σ k)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  simp_rw [cube_left]
  exact (cube_sum univ _ (fun b => posSemidef_self_mul_conjTranspose (cols A σ b))).2.trans_eq
    (congrArg cube h)

theorem pinching {α β : Type*} [Fintype α] [Fintype β] (ρ : m → α) (σ : n → β)
    (A : Matrix m n ℂ) : Pinching ρ σ A := by
  unfold Pinching
  rw [Fintype.sum_prod_type]
  refine le_trans (sum_le_sum fun a _ => ?_) (row_cube A ρ)
  refine le_trans (le_of_eq (sum_congr rfl fun b _ => ?_)) (col_cube (rows A ρ a) σ)
  congr 1
  ext i j
  simp only [block,rows,cols,mem_filter,mem_univ,true_and]
  split_ifs <;> simp_all

#print axioms cube_add
#print axioms cube_right
#print axioms row_cube
#print axioms col_cube
#print axioms pinching
end PrimeGap37.PreW
end

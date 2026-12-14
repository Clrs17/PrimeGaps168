import Target168SwitchLocal

/-!
Finite operator estimate from target168_switch_operator.md §§1,3,4.
We use the original kernel including its zero Kloosterman parameter.
The geometric column estimate in §2 is kept separate.
-/
noncomputable section
open Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace PrimeGap37.SwitchLocal

/-- Cauchy on each row, with the Euclidean operator norm. -/
theorem op_sq_of_columns {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    ‖A‖^2 ≤ ∑ j, ∑ i, ‖A i j‖^2 := by
  let B := ∑ i, ∑ j, ‖A i j‖^2
  have hb : 0 ≤ B := by unfold B; positivity
  rw [sum_comm, ← Matrix.l2_opNorm_toEuclideanCLM]
  change _ ≤ B
  refine (Real.le_sqrt (by positivity) hb).mp ?_
  refine (Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=ι) A).opNorm_le_bound (by positivity) fun x => ?_
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow,Real.sq_sqrt hb, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq x]
  simp only [Matrix.ofLp_toEuclideanCLM]
  unfold B
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Matrix.mulVec, dotProduct]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le _ _) 2) ?_
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq univ (fun j => ‖A i j‖) (fun j => ‖x j‖)

variable {p : ℕ} [Fact p.Prime]

def offAxis (A : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.of fun x y => if x=0 ∨ y=0 then 0 else kernel A x y

def normalized (A : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  (Real.sqrt p)⁻¹ • offAxis A

theorem normalized_selfAdjoint (A : ZMod p) : IsSelfAdjoint (normalized A) := by
  have h : (offAxis A).IsHermitian := by
    ext x y
    by_cases h0 : x=0 ∨ y=0
    · have hr := Or.symm h0
      simp [offAxis,h0,hr]
    · have hr : ¬ (y=0 ∨ x=0) := mt Or.symm h0
      simp only [Matrix.conjTranspose_apply,offAxis,Matrix.of_apply,ite_eq_right h0,
        ite_eq_right hr]
      exact Matrix.ext_iff.mpr (hermitian A) x y
  unfold normalized IsSelfAdjoint
  rw [star_smul, star_trivial]
  exact congrArg ((Real.sqrt p)⁻¹ • ·) (show star (offAxis A) = _ from h)

theorem trivial_raw (a : ZMod p) : ‖raw a‖ ≤ (p:ℝ) := by
  rw [raw]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : ZMod p, (1:ℝ) := sum_le_sum fun x _ => by
      by_cases h : x=0 <;> simp [h]
    _ = _ := by simp [ZMod.card]

theorem axis_product (a : ZMod p) : ‖kl (p:=p) 0 * kl a‖ ≤ 1 := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [kl,raw_zero,norm_mul,norm_div,norm_neg,norm_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg (p:ℝ))]
  rw [div_mul_div_comm,Real.mul_self_sqrt hp.le,one_mul,div_le_iff₀ hp,one_mul]
  exact trivial_raw a

set_option maxHeartbeats 300000 in
theorem axis_loss (A : ZMod p) : ‖kernel A - offAxis A‖ ≤ Real.sqrt (2*p) := by
  refine (Real.le_sqrt (by positivity) (by positivity)).mpr
    ((op_sq_of_columns _).trans ?_)
  let d (x : ZMod p) : ℝ := if x=0 then 1 else 0
  calc
    _ ≤ ∑ y : ZMod p, ∑ x : ZMod p, (d x + d y) := by
      refine sum_le_sum fun y _ => sum_le_sum fun x _ => ?_
      by_cases h : x=0
      · subst x
        by_cases hy : y=0
        · simp [d,offAxis,kernel,hy]
        simp only [Matrix.sub_apply,offAxis,Matrix.of_apply,true_or,ite_true,sub_zero]
        rw [kernel,Matrix.of_apply,ite_eq_right (Ne.symm hy),mul_zero,zero_div]
        simp only [d,ite_eq_right hy,ite_true,add_zero]
        exact (pow_le_pow_left₀ (norm_nonneg _) (axis_product (A*y/(0-y)^2)) 2).trans_eq
          (one_pow 2)
      by_cases hy : y=0
      · subst y
        simp only [Matrix.sub_apply,offAxis,Matrix.of_apply,or_true,ite_true,sub_zero]
        rw [kernel,Matrix.of_apply,ite_eq_right h,mul_zero,zero_div,sub_zero,mul_comm (kl _)]
        simp only [d,ite_eq_right h,ite_true,zero_add]
        exact (pow_le_pow_left₀ (norm_nonneg _) (axis_product (A*x/x^2)) 2).trans_eq
          (one_pow 2)
      simp [offAxis,d,h,hy]
    _ = _ := by
      simp [d,sum_add_distrib,ZMod.card]
      ring

/-- The exact per-column content of §2, after dividing out the starting √p. -/
def ControlledColumns (A : ZMod p) (n K : ℕ) (C D : ℝ) : Prop :=
  ∀ j, ∃ E : Finset (ZMod p), E.card ≤ K ∧
    (∀ i ∈ E, ‖(normalized A ^ n) i j‖ ≤ D) ∧
    (∀ i ∉ E, ‖(normalized A ^ n) i j‖ ≤ C / Real.sqrt p)

theorem iterated_column {A : ZMod p} {n K : ℕ} {C D : ℝ}
    (h : ControlledColumns A n K C D) (j : ZMod p) :
    ∑ i, ‖(normalized A ^ n) i j‖^2 ≤ C^2 + K * D^2 := by
  obtain ⟨E,hK,hE,hc⟩ := h j
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  calc
    _ ≤ ∑ i, ((C / Real.sqrt p)^2 + if i ∈ E then D^2 else 0) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ E
      · rw [ite_eq_left hi]
        exact (pow_le_pow_left₀ (norm_nonneg _) (hE i hi) 2).trans
          (le_add_of_nonneg_left (sq_nonneg _))
      · rw [ite_eq_right hi,add_zero]
        exact pow_le_pow_left₀ (norm_nonneg _) (hc i hi) 2
    _ = C^2 + E.card * D^2 := by
      rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter]
      simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,div_pow,Real.sq_sqrt hp.le]
      rw [mul_div_cancel₀ _ hp.ne']
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (sq_nonneg D))

theorem dyadic_op_bound {A : ZMod p} {j K : ℕ} {C D : ℝ}
    (h : ControlledColumns A (2^j) K C D) :
    (‖normalized A‖^(2^j))^2 ≤ p * (C^2 + K * D^2) := by
  rw [← (normalized_selfAdjoint A).norm_pow_two_pow j]
  refine (op_sq_of_columns _).trans ?_
  calc
    _ ≤ ∑ _ : ZMod p, (C^2 + K * D^2) := sum_le_sum fun i _ => iterated_column h i
    _ = _ := by simp [ZMod.card,mul_add]

theorem return_axis (A : ZMod p) :
    ‖kernel A‖ ≤ Real.sqrt p * ‖normalized A‖ + Real.sqrt (2*p) := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have e : Real.sqrt p • normalized A = offAxis A := by
    rw [normalized, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hp).ne', one_smul]
  calc
    _ ≤ ‖offAxis A‖ + ‖kernel A - offAxis A‖ := by
      have h := norm_add_le (offAxis A) (kernel A - offAxis A)
      rw [show offAxis A + (kernel A - offAxis A) = kernel A from by abel] at h
      exact h
    _ ≤ _ := by
      have eu := congrArg norm e
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] at eu
      rw [eu]
      exact add_le_add le_rfl (axis_loss A)

/-- Choose a power before the modulus and the local parameter are known. -/
theorem pick_power {ε : ℝ} (hε : 0 < ε) :
    ∃ j : ℕ, (1:ℝ)/2 ≤ ε * ↑(2^j : ℕ) := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt ((1/2)/ε) (show (1:ℝ) < 2 by norm_num)
  refine ⟨j,?_⟩
  push_cast
  rw [mul_comm]
  exact ((div_lt_iff₀ hε).mp hj).le

theorem op_bound {A : ZMod p} {ε : ℝ} {j K : ℕ} {C D : ℝ}
    (hj : (1:ℝ)/2 ≤ ε * ↑(2^j : ℕ))
    (h : ControlledColumns A (2^j) K C D) :
    ‖kernel A‖ ≤ (1 + Real.sqrt (C^2 + K*D^2) + Real.sqrt 2) *
      (p:ℝ) ^ ((1:ℝ)/2 + ε) := by
  let B := 1 + Real.sqrt (C^2 + K*D^2)
  have hB : 1 ≤ B := by unfold B; exact le_add_of_nonneg_right (by positivity)
  have hP : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp : (0:ℝ) < p := by linarith
  have he : 0 ≤ ε := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ ε * ↑(2^j : ℕ))
    (by positivity)
  have h1 : Real.sqrt (C^2 + K*D^2) ≤ B ^ (2^j) := calc
    _ ≤ B := le_add_of_nonneg_left zero_le_one
    _ = B^1 := (pow_one B).symm
    _ ≤ _ := pow_le_pow_right₀ hB (one_le_pow₀ (by norm_num))
  have h2 : Real.sqrt p ≤ ((p:ℝ)^ε)^(2^j) := by
    rw [← Real.rpow_mul_natCast hp.le,Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hP hj
  have hB0 : 0 < B := by linarith
  have h3 : ‖normalized A‖ ≤ B * (p:ℝ)^ε := by
    refine le_of_pow_le_pow_left₀ (by positivity : 2^j ≠ (0:ℕ)) (by positivity) ?_
    rw [mul_pow]
    have h4 := Real.sqrt_le_sqrt (dyadic_op_bound h)
    rw [Real.sqrt_sq (by positivity),Real.sqrt_mul hp.le,mul_comm (Real.sqrt p)] at h4
    exact h4.trans (mul_le_mul h1 h2 (by positivity) (by positivity))
  have h5 := Real.one_le_rpow hP he
  rw [Real.rpow_add hp, ← Real.sqrt_eq_rpow]
  refine (return_axis A).trans ?_
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ Real.sqrt p * (B * (p:ℝ)^ε) + Real.sqrt 2 * Real.sqrt p * (p:ℝ)^ε :=
      add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity))
        (le_mul_of_one_le_right (by positivity) h5)
    _ = _ := by unfold B; ring

#print axioms pick_power
#print axioms op_bound

#print axioms iterated_column
#print axioms dyadic_op_bound
#print axioms return_axis
#print axioms op_sq_of_columns
#print axioms normalized_selfAdjoint
#print axioms trivial_raw
#print axioms axis_product
#print axioms axis_loss
end PrimeGap37.SwitchLocal

import Target168ExtVRowsMoving

/-! Scalar Hölder over all groups from Song--Yue 80:1672--1676 and
target168_periodfront_rows.md §5. -/
open Finset
noncomputable section
namespace PrimeGap37.PreRows

theorem cauchy_roots {ι : Type*} (I : Finset ι) (A B : ι → ℝ)
    (ha : ∀ i ∈ I, 0 ≤ A i) (hb : ∀ i ∈ I, 0 ≤ B i) :
    ∑ i ∈ I, Real.sqrt (A i) * Real.sqrt (B i) ≤
      Real.sqrt ((∑ i ∈ I, A i) * ∑ i ∈ I, B i) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq I (fun i => Real.sqrt (A i))
    (fun i => Real.sqrt (B i))
  rw [sum_congr rfl (fun i hi => Real.sq_sqrt (ha i hi)),
      sum_congr rfl (fun i hi => Real.sq_sqrt (hb i hi))] at h
  have hn : 0 ≤ ∑ i ∈ I, Real.sqrt (A i) * Real.sqrt (B i) :=
    sum_nonneg (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  exact (Real.sqrt_sq hn).symm.le.trans (Real.sqrt_le_sqrt h)

theorem holder_groups {ι : Type*} (I : Finset ι) (A B D : ι → ℝ)
    (ha : ∀ i ∈ I, 0 ≤ A i) (hb : ∀ i ∈ I, 0 ≤ B i) (hd : ∀ i ∈ I, 0 ≤ D i) :
    ∑ i ∈ I, (A i * B i * D i) ^ (1/3 : ℝ) ≤
      ((∑ i ∈ I, A i) * (∑ i ∈ I, B i) * ∑ i ∈ I, D i) ^ (1/3 : ℝ) := by
  have hp : Real.HolderConjugate 3 (3/2) := by rw [Real.holderConjugate_iff]; norm_num
  let F := fun i => (A i) ^ (1/3 : ℝ)
  let G := fun i => (B i * D i) ^ (1/3 : ℝ)
  have hf : ∀ i ∈ I, 0 ≤ F i := fun i hi => Real.rpow_nonneg (ha i hi) _
  have hg : ∀ i ∈ I, 0 ≤ G i := fun i hi =>
    Real.rpow_nonneg (mul_nonneg (hb i hi) (hd i hi)) _
  have hf₃ : ∑ i ∈ I, F i ^ (3 : ℝ) = ∑ i ∈ I, A i := by
    apply sum_congr rfl
    intro i hi
    dsimp only [F]
    rw [← Real.rpow_mul (ha i hi)]
    norm_num
  have hg₃ : ∑ i ∈ I, G i ^ (3/2 : ℝ) ≤
      Real.sqrt ((∑ i ∈ I, B i) * ∑ i ∈ I, D i) := by
    apply le_trans _ (cauchy_roots I B D hb hd)
    apply le_of_eq
    apply sum_congr rfl
    intro i hi
    dsimp only [G]
    rw [← Real.rpow_mul (mul_nonneg (hb i hi) (hd i hi)), ← Real.sqrt_mul (hb i hi),
      Real.sqrt_eq_rpow]
    norm_num
  have hn : 0 ≤ ∑ i ∈ I, G i ^ (3/2 : ℝ) :=
    sum_nonneg fun i hi => Real.rpow_nonneg (hg i hi) _
  have hA := sum_nonneg ha
  have hBD := mul_nonneg (sum_nonneg hb) (sum_nonneg hd)
  calc
    _ = ∑ i ∈ I, F i * G i := by
      apply sum_congr rfl
      intro i hi
      rw [mul_assoc, Real.mul_rpow (ha i hi) (mul_nonneg (hb i hi) (hd i hi))]
    _ ≤ (∑ i ∈ I, F i ^ (3 : ℝ)) ^ (1/3 : ℝ) * (∑ i ∈ I, G i ^ (3/2 : ℝ)) ^ (1/(3/2) : ℝ) :=
      Real.inner_le_Lp_mul_Lq_of_nonneg I hp hf hg
    _ ≤ (∑ i ∈ I, A i) ^ (1/3 : ℝ) *
          (Real.sqrt ((∑ i ∈ I, B i) * ∑ i ∈ I, D i)) ^ (1/(3/2) : ℝ) := by
      rw [hf₃]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hn hg₃ (by norm_num)) (Real.rpow_nonneg hA _)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hBD, mul_assoc,
        Real.mul_rpow hA hBD]
      norm_num

end PrimeGap37.PreRows
end

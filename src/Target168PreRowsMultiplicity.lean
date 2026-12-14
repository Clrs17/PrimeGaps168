import Target168PreRowsSix

/-! 80:1638--1643. This file proves the refinement of the 3/2 norm and the
passage from the first and second collision counts to the norm. The lattice
estimate for the number of directions is separate. -/
open Finset
noncomputable section
namespace PrimeGap37.PreRows
variable {ι α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def mult (I : Finset ι) (z : ι → α) (a : α) : ℝ := (I.filter (fun i => z i = a)).card
def norm32 (I : Finset ι) (z : ι → α) := (∑ a, mult I z a ^ (3/2 : ℝ)) ^ (2/3 : ℝ)
def collisions (I : Finset ι) (z : ι → α) := ∑ a, mult I z a ^ 2

omit [Fintype α] in
theorem mult_nonneg (I : Finset ι) (z : ι → α) (a : α) : 0 ≤ mult I z a :=
  Nat.cast_nonneg _

theorem mult_weight (I : Finset ι) (z : ι → α) (F : α → ℝ) :
    ∑ a, mult I z a * F a = ∑ i ∈ I, F (z i) := by
  rw [← sum_fiberwise_of_maps_to (g := z) (t := univ) (fun i _ => mem_univ (z i))]
  apply sum_congr rfl
  intro a _
  change ((I.filter (fun i => z i = a)).card : ℝ) * F a = _
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl (fun i hi => congrArg F (mem_filter.mp hi).2.symm)

theorem norm32_eq (I : Finset ι) (z : ι → α) :
    norm32 I z = (∑ i ∈ I, Real.sqrt (mult I z (z i))) ^ (2/3 : ℝ) := by
  rw [norm32, ← mult_weight I z (fun a => Real.sqrt (mult I z a))]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [show (3/2:ℝ) = 1+1/2 by norm_num, Real.rpow_add_of_nonneg (mult_nonneg _ _ _)
    (by norm_num) (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]

theorem norm32_refine (I : Finset ι) (z : ι → α) (r : ι → β)
    (href : ∀ i ∈ I, ∀ j ∈ I, z i = z j → r i = r j) :
    norm32 I z ≤ norm32 I r := by
  rw [norm32_eq, norm32_eq]
  apply Real.rpow_le_rpow (sum_nonneg (fun _ _ => Real.sqrt_nonneg _)) _ (by norm_num)
  apply sum_le_sum
  intro i hi
  apply Real.sqrt_le_sqrt
  apply Nat.cast_le.mpr
  apply card_le_card
  intro j hj
  have h := mem_filter.mp hj
  exact mem_filter.mpr ⟨h.1, href _ h.1 _ hi h.2⟩

theorem norm32_first_second (I : Finset ι) (z : ι → α) :
    norm32 I z ≤ ((I.card : ℝ) * collisions I z) ^ (1/3 : ℝ) := by
  have h₂ : ∑ i ∈ I, mult I z (z i) = collisions I z := by
    rw [← mult_weight I z (mult I z), collisions]
    simp only [sq]
  have h := ExtVRows.sum_sqrt_le I (fun i => mult I z (z i)) (fun _ _ => mult_nonneg _ _ _)
  rw [h₂, ← Real.sqrt_mul (Nat.cast_nonneg _)] at h
  have hc : 0 ≤ collisions I z := sum_nonneg (fun _ _ => sq_nonneg _)
  rw [norm32_eq]
  apply (Real.rpow_le_rpow (sum_nonneg (fun _ _ => Real.sqrt_nonneg _)) h
    (show (0:ℝ) ≤ 2/3 by norm_num)).trans_eq
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg (Nat.cast_nonneg _) hc)]
  norm_num

/-- The two factors from 80:1640 after interpolation. T stands for D₀²Z,
R for 1+D₀³eUff'/W² and γ for the lift size. All constants are explicit. -/
theorem direction_norm (I : Finset ι) (z : ι → α) (r : ι → β)
    (href : ∀ i ∈ I, ∀ j ∈ I, z i = z j → r i = r j)
    {T γ R K₁ K₂ : ℝ} (hk : 0 ≤ K₁*K₂) (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hR : 0 ≤ R)
    (h₁ : (I.card : ℝ) ≤ K₁*T) (h₂ : collisions I r ≤ K₂*T*γ*R) :
    norm32 I z ≤ (K₁*K₂)^(1/3 : ℝ) * T^(2/3 : ℝ) * γ^(1/3 : ℝ) * R^(1/3 : ℝ) := by
  have hc : 0 ≤ collisions I r := sum_nonneg (fun _ _ => sq_nonneg _)
  have hb := mul_le_mul h₁ h₂ hc ((Nat.cast_nonneg _).trans h₁)
  apply (norm32_refine I z r href).trans
  apply (norm32_first_second I r).trans
  apply (Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) hc) hb
    (show (0:ℝ) ≤ 1/3 by norm_num)).trans_eq
  rw [show K₁*T*(K₂*T*γ*R) = K₁*K₂*(T^2*γ*R) by ring]
  rw [Real.mul_rpow hk (by positivity), Real.mul_rpow (by positivity) hR,
    Real.mul_rpow (by positivity) hγ, ← Real.rpow_natCast_mul hT]
  norm_num
  ring

end PrimeGap37.PreRows
end

import Target168PreRowsMultiplicity

/-! The two Hölder steps of target168_periodfront_rows.md:64--70 and SY
80:1655--1659. Here a = (u/f,u'/f') ranges over the complete product.
The input per-pair index sets retain *all* witnesses from the original pair
count, including the possible gamma lifts. -/
open Finset
noncomputable section
namespace PrimeGap37.PreRows

variable {ι : Type*}

theorem residue_holder (I : Finset ℕ) (a : ℕ+ × ℕ+) (J : Finset ι) (z : ι → Both a) :
    ∑ i ∈ J, ‖innerPair I a (z i)‖^2 ≤ norm32 J z * (completeSix I a)^(1/3 : ℝ) := by
  have h : Real.HolderConjugate (3/2) 3 := by rw [Real.holderConjugate_iff]; norm_num
  rw [← mult_weight J z (fun r => ‖innerPair I a r‖^2)]
  apply (Real.inner_le_Lp_mul_Lq_of_nonneg univ h
    (fun r _ => mult_nonneg J z r) (fun r _ => sq_nonneg ‖innerPair I a r‖)).trans_eq
  rw [norm32, show (1:ℝ)/(3/2) = 2/3 by norm_num, completeSix]
  congr 2
  apply sum_congr rfl
  intro r _
  rw [← Real.rpow_natCast_mul (norm_nonneg _)]
  norm_num

def gamma (f f' : ℕ) (a : ℕ+ × ℕ+) : ℕ := (f*a.1.val).gcd (f'*a.2.val)

theorem outer_holder (D : Finset (ℕ+ × ℕ+)) (I : Finset ℕ) (f f' : ℕ) :
    ∑ a ∈ D, (gamma f f' a : ℝ)^(1/3 : ℝ) * (completeSix I a)^(1/3 : ℝ) ≤
      (∑ a ∈ D, Real.sqrt (gamma f f' a))^(2/3 : ℝ) *
      (∑ a ∈ D, completeSix I a)^(1/3 : ℝ) := by
  have h : Real.HolderConjugate (3/2) 3 := by rw [Real.holderConjugate_iff]; norm_num
  have hn : ∀ a, 0 ≤ completeSix I a := fun _ => sum_nonneg fun _ _ => by positivity
  apply (Real.inner_le_Lp_mul_Lq_of_nonneg D h
    (fun a _ => Real.rpow_nonneg (Nat.cast_nonneg (gamma f f' a)) (1/3 : ℝ))
    (fun a _ => Real.rpow_nonneg (hn a) (1/3 : ℝ))).trans_eq
  rw [show (1:ℝ)/(3/2) = 2/3 by norm_num]
  congr 2
  · apply sum_congr rfl
    intro a _
    rw [← Real.rpow_mul (Nat.cast_nonneg _), Real.sqrt_eq_rpow]
    norm_num
  · apply sum_congr rfl
    intro a _
    rw [← Real.rpow_mul (hn a)]
    norm_num

def paired (I : Finset ℕ) (f f' : ℕ) (A B : Finset ℕ+)
    (J : ℕ+ × ℕ+ → Finset ι) (z : ∀ a, ι → Both a) :=
  ∑ a ∈ A ×ˢ B, ∑ i ∈ J a, ‖innerPair (labels I f f') a (z a i)‖^2

theorem ordered_pairs (I : Finset ℕ) (f f' : ℕ) (A B : Finset ℕ+)
    (J : ℕ+ × ℕ+ → Finset ι) (z : ∀ a, ι → Both a) {R : ℝ} (hr : 0 ≤ R)
    (hn : ∀ a ∈ A ×ˢ B, norm32 (J a) (z a) ≤ R * (gamma f f' a : ℝ)^(1/3 : ℝ)) :
    paired I f f' A B J z ≤ R *
      (∑ a ∈ A ×ˢ B, Real.sqrt (gamma f f' a))^(2/3 : ℝ) *
      (Real.sqrt (selectedMoment I A * selectedMoment I B))^(1/3 : ℝ) := by
  let I' := labels I f f'
  have hp : ∀ a, 0 ≤ completeSix I' a := fun _ => sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ ∑ a ∈ A ×ˢ B, R * ((gamma f f' a : ℝ)^(1/3 : ℝ) * (completeSix I' a)^(1/3 : ℝ)) := by
      apply sum_le_sum
      intro a ha
      rw [← mul_assoc]
      exact (residue_holder I' a (J a) (z a)).trans
        (mul_le_mul_of_nonneg_right (hn a ha) (Real.rpow_nonneg (hp a) _))
    _ ≤ R * ((∑ a ∈ A ×ˢ B, Real.sqrt (gamma f f' a))^(2/3 : ℝ) *
        (∑ a ∈ A ×ˢ B, completeSix I' a)^(1/3 : ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (outer_holder _ I' f f') hr
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sum_nonneg (fun a _ => hp a))
          (completed_mask I f f' A B) (by norm_num)) (by positivity)

/-- The actual first and second residue counts suffice. The two selected
moments have the same six coordinates as SY 80:1598. -/
theorem direction_to_moments {β : Type*} [Fintype β] [DecidableEq β]
    (I : Finset ℕ) (f f' : ℕ) (A B : Finset ℕ+)
    (J : ℕ+ × ℕ+ → Finset ι) (z : ∀ a, ι → Both a) (dir : ℕ+ × ℕ+ → ι → β)
    {T R K₁ K₂ : ℝ} (hk : 0 ≤ K₁*K₂) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (href : ∀ a ∈ A ×ˢ B, ∀ i ∈ J a, ∀ j ∈ J a, z a i = z a j → dir a i = dir a j)
    (h₁ : ∀ a ∈ A ×ˢ B, ((J a).card : ℝ) ≤ K₁*T)
    (h₂ : ∀ a ∈ A ×ˢ B, collisions (J a) (dir a) ≤ K₂*T*gamma f f' a*R) :
    paired I f f' A B J z ≤
      (K₁*K₂)^(1/3 : ℝ) * T^(2/3 : ℝ) * R^(1/3 : ℝ) *
      (∑ a ∈ A ×ˢ B, Real.sqrt (gamma f f' a))^(2/3 : ℝ) *
      (Real.sqrt (selectedMoment I A * selectedMoment I B))^(1/3 : ℝ) := by
  apply ordered_pairs I f f' A B J z (by positivity)
  intro a ha
  apply (direction_norm (J a) (z a) (dir a) (href a ha) hk hT (Nat.cast_nonneg _)
    hR (h₁ a ha) (h₂ a ha)).trans_eq
  ring

end PrimeGap37.PreRows
end

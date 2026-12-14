import Target168PreRowsSlices

/-! The gcd average over the enclosing product of the two actual reduced
families (SY 80:1659). Unlike a bound with a divisor-power loss, the finite
estimate below gives a fixed convergent series. -/
open Finset
noncomputable section
namespace PrimeGap37.PreRows

abbrev GammaLabel := Σ _ : ℕ, ℕ × ℕ
def gammaCode (f f' : ℕ) (a : ℕ+ × ℕ+) : GammaLabel :=
  let d := gamma f f' a
  ⟨d, f*a.1.val/d, f'*a.2.val/d⟩

theorem gammaCode_injective {f f' : ℕ} (hf : 0 < f) (hf' : 0 < f') :
    Function.Injective (gammaCode f f') := by
  let decode (y : GammaLabel) := (y.1*y.2.1, y.1*y.2.2)
  have hd (a : ℕ+ × ℕ+) :
      decode (gammaCode f f' a) = (f*a.1.val, f'*a.2.val) := by
    dsimp only [decode, gammaCode, gamma]
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  intro a b hab
  have he := congrArg decode hab
  rw [hd,hd, Prod.mk.injEq] at he
  exact Prod.ext (Subtype.ext (Nat.eq_of_mul_eq_mul_left hf he.1))
    (Subtype.ext (Nat.eq_of_mul_eq_mul_left hf' he.2))

def gammaBox (N : ℕ) : Finset GammaLabel :=
  (Icc 1 N).sigma (fun d => Icc 1 (N/d) ×ˢ Icc 1 (N/d))

theorem gammaCode_mem {N f f' : ℕ} {a : ℕ+ × ℕ+} (hf : 0 < f) (hf' : 0 < f')
    (h₁ : f*a.1.val ≤ N) (h₂ : f'*a.2.val ≤ N) : gammaCode f f' a ∈ gammaBox N := by
  have h₁p := Nat.mul_pos hf a.1.property
  have h₂p := Nat.mul_pos hf' a.2.property
  have hd : 0 < gamma f f' a := Nat.gcd_pos_of_pos_left _ h₁p
  have hu : gamma f f' a ≤ f*a.1.val := Nat.le_of_dvd h₁p (Nat.gcd_dvd_left _ _)
  have hv : gamma f f' a ≤ f'*a.2.val := Nat.le_of_dvd h₂p (Nat.gcd_dvd_right _ _)
  simp only [gammaCode, gammaBox, mem_sigma, mem_product, mem_Icc]
  exact ⟨⟨hd, hu.trans h₁⟩, ⟨Nat.div_pos hu hd, Nat.div_le_div_right h₁⟩,
    ⟨Nat.div_pos hv hd, Nat.div_le_div_right h₂⟩⟩

def pSum (p : ℝ) : ℝ := ∑' n : ℕ, (n : ℝ)^(-p)

theorem pSum_bound {p : ℝ} (hp : 1 < p) (I : Finset ℕ) :
    ∑ i ∈ I, (i:ℝ)^(-p) ≤ pSum p := by
  have hs := Real.summable_nat_rpow.mpr (show -p < -1 by linarith)
  exact hs.sum_le_tsum I (fun i _ => by positivity)

theorem gamma_box_bound (N : ℕ) :
    ∑ y ∈ gammaBox N, Real.sqrt y.1 ≤ (N:ℝ)^2 * pSum (3/2) := by
  rw [gammaBox, sum_sigma]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pSum_bound (show (1:ℝ) < 3/2 by norm_num) (Icc 1 N)) (sq_nonneg (N:ℝ)))
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from (mem_Icc.mp hd).1)
  simp only [sum_const, card_product, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    Nat.cast_mul]
  have he : Real.sqrt d / (d:ℝ)^2 = (d:ℝ)^(-(3/2:ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (d:ℝ) 2, ← Real.rpow_sub hd']
    norm_num
  rw [← he, ← sq]
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_div_le (α := ℝ) (m := N) (n := d)) 2)
    (Real.sqrt_nonneg _))
  exact le_of_eq (by ring)

theorem gamma_sum {N f f' : ℕ} (hf : 0 < f) (hf' : 0 < f') (A B : Finset ℕ+)
    (hA : ∀ a ∈ A, f*a.val ≤ N) (hB : ∀ b ∈ B, f'*b.val ≤ N) :
    ∑ a ∈ A ×ˢ B, Real.sqrt (gamma f f' a) ≤ (N:ℝ)^2 * pSum (3/2) := by
  have hs : (A ×ˢ B).image (gammaCode f f') ⊆ gammaBox N := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact gammaCode_mem hf hf' (hA _ (mem_product.mp ha).1) (hB _ (mem_product.mp ha).2)
  apply le_trans _ (gamma_box_bound N)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun y : GammaLabel => Real.sqrt y.1)
    hs (fun _ _ _ => Real.sqrt_nonneg _))
  rw [sum_image (gammaCode_injective hf hf').injOn]
  exact le_rfl

end PrimeGap37.PreRows
end

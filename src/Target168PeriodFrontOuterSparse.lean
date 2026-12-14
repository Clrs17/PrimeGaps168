import Target168PeriodFrontOuterChoice

/-! target168_periodfront_outer.md §15. Actual positions in each row,
with the gcd loss for the signed displacement. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PeriodFront.Outer
open Opening

variable {G i j T : ℕ} {S : Finset Member} {V : Member → ℕ}
    {χ : Palette G} {dual : Bool} {d y : Label} {β : ℕ →₀ ℂ} {B : ℝ}

theorem visible_count (h : Held V S G) (hi : i.Coprime G)
    (hy : y ∈ rows S χ dual V d) (ht : ∀ n ∈ β.support, n≤T)
    (j : ℕ) (ℓ : ℤ) :
    (β.support.filter fun n => visible d y i j n ℓ).card ≤
      Int.gcd d.1 ℓ * (T/d.1+1) := by
  obtain ⟨hc,hu⟩ := row_units h hi hy
  let f (n : ℕ) := (n % d.1,n / d.1)
  let U := lines d.1 y.1 i j ℓ ×ˢ range (T/d.1+1)
  refine le_trans (b:=U.card) (card_le_card_of_injOn f ?_ ?_) ?_
  · intro n hn
    obtain ⟨hs,hv⟩ := mem_filter.mp hn
    exact mem_product.mpr ⟨hv,mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (ht n hs)))⟩
  · intro n _ m _ he
    have h₁ : n%d.1=m%d.1 := congrArg Prod.fst he
    have h₂ : n/d.1=m/d.1 := congrArg Prod.snd he
    calc
      _ = n%d.1 + d.1*(n/d.1) := (Nat.mod_add_div _ _).symm
      _ = m := by rw [h₁,h₂,Nat.mod_add_div]
  · unfold U
    rw [card_product,card_range]
    exact Nat.mul_le_mul_right _ (line_count hc hu j ℓ)

theorem pair_max (hb : 0≤B) (hβ : ∀ n ∈ β.support, ‖β n‖≤B)
    (n r : ℕ) (ℓ : ℤ) : ‖pair β n r ℓ‖^2 ≤ B^4 := by
  have h (m : ℕ) : ‖β m‖≤B := by
    by_cases hm : m ∈ β.support
    · exact hβ m hm
    rw [Finsupp.notMem_support_iff.mp hm,norm_zero]
    exact hb
  unfold pair
  split
  · rw [norm_mul,norm_star,show B^4=(B*B)^2 by ring]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul (h n) (h _) (norm_nonneg _) hb) _
  · rw [norm_zero,zero_pow (by decide : 2≠0)]
    positivity

theorem left_price (h : Held V S G) (hi : i.Coprime G)
    (ht : ∀ n ∈ β.support, n≤T) (hb : 0≤B) (hβ : ∀ n ∈ β.support, ‖β n‖≤B)
    (χ : Palette G) (dual : Bool) (d : Label) (j : ℕ) (ℓ : ℤ) :
    leftEnergy S χ dual V d β i j ℓ ≤
      ((rows S χ dual V d).card:ℝ) * ((Int.gcd d.1 ℓ * (T/d.1+1):ℕ):ℝ) * B^4 := by
  rw [mul_assoc,← nsmul_eq_mul,← sum_const,leftEnergy]
  refine sum_le_sum fun y hy => ?_
  let L := β.support.filter fun n => visible d y i j n ℓ
  have hx : ∑ n ∈ β.support, ‖vector β d y i j n ℓ‖^2 =
      ∑ n ∈ L, ‖pair β n y.1 ℓ‖^2 := by
    unfold L
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    unfold vector
    split <;> simp
  rw [hx]
  refine le_trans (sum_le_card_nsmul _ _ _ (fun n _ => pair_max hb hβ n y.1 ℓ)) ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (visible_count h hi hy ht j ℓ)) (by positivity)

#print axioms visible_count
#print axioms pair_max
#print axioms left_price
end PrimeGap37.PeriodFront.Outer


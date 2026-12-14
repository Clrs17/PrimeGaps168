import Target168PreHighOuter
/-! Every ordered signed triple can be recovered from its first two
signed coordinates and its product. This bound uniform in k does
not rechoose the modulus signs at k. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT PrePoisson
variable {X : ℕ} {H u s l m : ℝ} {Q : Finset ℕ+}

def signedDivs (n : ℕ) : Finset ℤ :=
  n.divisors.image Nat.cast ∪ n.divisors.image (fun d : ℕ => -(d:ℤ))

theorem signed_mem {n : ℕ} {k : ℤ} (hn : n ≠ 0) (hd : k.natAbs ∣ n) : k ∈ signedDivs n := by
  have hk := Nat.mem_divisors.mpr ⟨hd,hn⟩
  apply mem_union.mpr
  by_cases h : k < 0
  · exact Or.inr (mem_image.mpr ⟨_,hk,by rw [Int.natCast_natAbs,abs_of_neg h,neg_neg]⟩)
  exact Or.inl (mem_image.mpr ⟨_,hk,by rw [Int.natCast_natAbs,abs_of_nonneg (not_lt.mp h)]⟩)

theorem triple_count {t : Triple} {D : Finset Fourier} (hd : ∀ h ∈ D, divides t h)
    {k : ℤ} (hk : k ≠ 0) :
    (((D.filter (fun h => ell t h = k)).card):ℝ) ≤ (2*tau (P t*k.natAbs))^2 := by
  let E := D.filter (fun h => ell t h = k)
  let n := P t*k.natAbs
  have hn : n ≠ 0 := mul_ne_zero (P_pos t).ne' (by simpa using hk)
  have hp (h : Fourier) (hh : h ∈ E) : (P t:ℤ)*k = h.h₁*h.h₂*h.h₃ := by
    obtain ⟨hu,he⟩ := mem_filter.mp hh
    exact he ▸ ell_mul (hd _ hu)
  let f := fun h : Fourier => (h.h₁,h.h₂)
  have hi : Set.InjOn f E := by
    intro i h j g he
    have h₁ : i.h₁ = j.h₁ := congrArg Prod.fst he
    have h₂ : i.h₂ = j.h₂ := congrArg Prod.snd he
    have eq := (hp _ h).symm.trans (hp _ g)
    rw [h₁,h₂] at eq
    have h₃ := mul_left_cancel₀ (mul_ne_zero j.nz₁ j.nz₂) eq
    cases i
    cases j
    simp_all only
  have hsub : E.image f ⊆ signedDivs n ×ˢ signedDivs n := by
    intro p h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have he := congrArg Int.natAbs (hp _ hi)
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at he
    apply mem_product.mpr
    refine ⟨signed_mem hn ?_, signed_mem hn ?_⟩
    · change i.h₁.natAbs ∣ P t*k.natAbs
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · change i.h₂.natAbs ∣ P t*k.natAbs
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hc : ((signedDivs n).card:ℝ) ≤ 2*tau n := by
    unfold signedDivs tau
    rw [two_mul,← Nat.cast_add]
    exact Nat.cast_le.mpr ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have ht := card_le_card hsub
  rw [card_image_of_injOn hi,card_product] at ht
  refine (Nat.cast_le.mpr ht).trans ?_
  rw [Nat.cast_mul,← sq]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2

#print axioms signed_mem
#print axioms triple_count

end PrimeGap37.PreDiv
end

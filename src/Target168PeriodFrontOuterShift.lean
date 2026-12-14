import Target168PeriodFrontOuterBand
import Target168PeriodFrontLines

/-! target168_periodfront_outer.md §12. Reindex the off-diagonal finite
sum by the signed integer shift in its genuine r-congruence. -/
noncomputable section
open Finset PrimeGap186
open scoped SchwartzMap
namespace PrimeGap37.PeriodFront.Outer
open Opening

def offsets (Z : ℝ) : Finset ℤ := (Icc (-⌊Z⌋) ⌊Z⌋).erase 0

theorem mem_offsets {ℓ : ℤ} {Z : ℝ} :
    ℓ ∈ offsets Z ↔ ℓ ≠ 0 ∧ |(ℓ:ℝ)| ≤ Z := by
  rw [offsets,mem_erase,mem_Icc,←abs_le,Int.le_floor,Int.cast_abs]

variable {n m r u v i j a : ℕ} {R U A M : ℝ} {ψ : 𝓢(ℝ,ℂ)} {ℓ : ℤ}

theorem offset_mem (hr : R≤(r:ℝ)) (hR : 0<R) (hn : (n:ℝ)≤U) (hm : (m:ℝ)≤U)
    (hne : n≠m) (he : (m:ℤ)=(n:ℤ)+ℓ*r) : ℓ ∈ offsets (U/R) := by
  apply mem_offsets.mpr
  refine ⟨fun h => hne (by rw [h,zero_mul,add_zero] at he; exact_mod_cast he.symm),?_⟩
  have ht : (m:ℝ)=(n:ℝ)+ℓ*r := by exact_mod_cast he
  rw [le_div_iff₀ hR]
  refine (mul_le_mul_of_nonneg_left hr (abs_nonneg (ℓ:ℝ))).trans ?_
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) r),← abs_mul,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) m]

theorem band_good [NeZero u] [NeZero v] [NeZero r]
    (h : band A M ψ a i j u v r n m ≠ 0) : good u v r i j n m := by
  by_contra hf
  apply h
  have hp := Nat.mul_ne_zero (NeZero.ne r) (Nat.lcm_ne_zero (NeZero.ne u) (NeZero.ne v))
  unfold band
  refine sum_eq_zero fun h _ => ?_
  rw [firstWave,dite_eq_left hp,ite_eq_right hf]

theorem insert_offset [NeZero u] [NeZero v] [NeZero r] (hr : R≤(r:ℝ)) (hR : 0<R)
    (hn : (n:ℝ)≤U) (hm : (m:ℝ)≤U) (hne : n≠m)
    (A M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a i j : ℕ) :
    band A M ψ a i j u v r n m =
      ∑ ℓ ∈ offsets (U/R),
        if (m:ℤ)=(n:ℤ)+ℓ*r ∧ n%(u.gcd v) ∈ lines (u.gcd v) r i j ℓ then
          band A M ψ a i j u v r n m else 0 := by
  by_cases h : band A M ψ a i j u v r n m=0
  · simp [h]
  obtain ⟨ℓ,he,hl⟩ := good_shift (band_good h) rfl (Nat.gcd_pos_of_pos_left _ (NeZero.pos u))
  have hℓ := offset_mem hr hR hn hm hne he
  rw [sum_eq_single_of_mem ℓ hℓ,ite_eq_left (And.intro he hl)]
  intro k _ hk
  rw [ite_eq_right]
  rintro ⟨ht,_⟩
  have h₀ : (r:ℤ) ≠0 := Int.natCast_ne_zero.mpr (NeZero.ne r)
  exact hk (mul_right_cancel₀ h₀ (add_left_cancel (ht.symm.trans he)))

def shifted (n r : ℕ) (ℓ : ℤ) := ((n:ℤ)+ℓ*r).toNat

def pair (β : ℕ →₀ ℂ) (n r : ℕ) (ℓ : ℤ) :=
  if 0≤(n:ℤ)+ℓ*r then β n * star (β (shifted n r ℓ)) else 0

theorem collapse_offset (β : ℕ →₀ ℂ) (hr : 0<r) (hℓ : ℓ ≠ 0)
    (n c i j : ℕ) (f : ℕ → ℂ) :
    (∑ m ∈ β.support.filter (fun m => n ≠ m),
      β n * star (β m) *
        (if (m:ℤ)=(n:ℤ)+ℓ*r ∧ n%c ∈ lines c r i j ℓ then f m else 0)) =
      if n%c ∈ lines c r i j ℓ then pair β n r ℓ * f (shifted n r ℓ) else 0 := by
  by_cases hl : n%c ∈ lines c r i j ℓ
  · rw [ite_eq_left hl]
    by_cases he : 0≤(n:ℤ)+ℓ*r
    · have he' : (shifted n r ℓ:ℤ)=(n:ℤ)+ℓ*r := Int.toNat_of_nonneg he
      have hn : n ≠ shifted n r ℓ := by
        intro hn
        have hne : ℓ*(r:ℤ) ≠ 0 := mul_ne_zero hℓ (Int.natCast_ne_zero.mpr hr.ne')
        apply hne
        have hh : (n:ℤ)=(shifted n r ℓ:ℤ) := by exact_mod_cast hn
        linarith
      rw [pair,ite_eq_left he,sum_eq_single (shifted n r ℓ)]
      · rw [ite_eq_left (And.intro he' hl)]
      · intro m _ hm
        rw [ite_eq_right,mul_zero]
        exact fun h => hm (by exact_mod_cast h.1.trans he'.symm)
      · intro hm
        have h0 := Finsupp.notMem_support_iff.mp
          (show shifted n r ℓ ∉ β.support from fun h => hm (mem_filter.mpr ⟨h,hn⟩))
        rw [h0,star_zero,mul_zero,zero_mul]
    · rw [pair,ite_eq_right he,zero_mul]
      apply sum_eq_zero
      intro m _
      rw [ite_eq_right,mul_zero]
      exact fun h => he (h.1 ▸ Int.natCast_nonneg m)
  · simp [hl]

theorem shift_sum [NeZero u] [NeZero v] [NeZero r] {β : ℕ →₀ ℂ}
    (hr : R≤(r:ℝ)) (hR : 0<R) (hβ : ∀ n ∈ β.support, (n:ℝ)≤U)
    (hn : n ∈ β.support) (A M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a i j : ℕ) :
    (∑ m ∈ β.support.filter (fun m => n ≠ m),
      β n * star (β m) * band A M ψ a i j u v r n m) =
    ∑ ℓ ∈ offsets (U/R),
      if n%(u.gcd v) ∈ lines (u.gcd v) r i j ℓ then
        pair β n r ℓ * band A M ψ a i j u v r n (shifted n r ℓ) else 0 := by
  let f (m : ℕ) := band A M ψ a i j u v r n m
  calc
    _ = ∑ m ∈ β.support.filter (fun m => n ≠ m), ∑ ℓ ∈ offsets (U/R),
        β n * star (β m) *
          (if (m:ℤ)=(n:ℤ)+ℓ*r ∧ n%(u.gcd v) ∈ lines (u.gcd v) r i j ℓ then
            f m else 0) := by
      refine sum_congr rfl fun m hm => ?_
      rw [←mul_sum]
      exact congrArg (β n * star (β m) * ·)
        (insert_offset hr hR (hβ n hn) (hβ m (mem_filter.mp hm).1)
          (mem_filter.mp hm).2 A M ψ a i j)
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun ℓ hℓ =>
        collapse_offset β (NeZero.pos r) (mem_offsets.mp hℓ).1 n _ _ _ f

#print axioms mem_offsets
#print axioms offset_mem
#print axioms band_good
#print axioms insert_offset
#print axioms collapse_offset
#print axioms shift_sum
end PrimeGap37.PeriodFront.Outer

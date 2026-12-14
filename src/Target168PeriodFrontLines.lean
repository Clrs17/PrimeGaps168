import Target168PeriodFrontProgression

/-! target168_periodfront_opening.md §3, bilinear §3 (4).
Signed shifts in the actual mixed congruences, including c = 1. -/
noncomputable section
open Finset
namespace PrimeGap37.PeriodFront.Opening

def lines (c r b₁ b₂ : ℕ) (ℓ : ℤ) : Finset ℕ :=
  (range c).filter (fun j =>
    Int.ModEq c (((b₂:ℤ)-b₁)*j) (((b₁*r:ℕ):ℤ)*ℓ))

variable {c r s b₁ b₂ n₁ n₂ q₁ q₂ : ℕ} {ℓ : ℤ}

theorem lines_congr (hr : Nat.ModEq c r s) (b₁ b₂ : ℕ) (ℓ : ℤ) :
    lines c r b₁ b₂ ℓ = lines c s b₁ b₂ ℓ := by
  have h := (Int.natCast_modEq_iff.mpr (hr.mul_left b₁)).mul_right ℓ
  ext j
  simp only [lines,mem_filter]
  exact and_congr_right' ⟨fun hj => hj.trans h,fun hj => hj.trans h.symm⟩

theorem good_shift (hg : good q₁ q₂ r b₁ b₂ n₁ n₂)
    (hc : c=q₁.gcd q₂) (hp : 0<c) :
    ∃ ℓ : ℤ, (n₂:ℤ)=(n₁:ℤ)+ℓ*r ∧ n₁%c ∈ lines c r b₁ b₂ ℓ := by
  obtain ⟨ℓ,hℓ⟩ := Nat.modEq_iff_dvd.mp hg.2.2.1
  have he : (n₂:ℤ)=(n₁:ℤ)+ℓ*r := by linarith
  refine ⟨ℓ,he,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),?_⟩⟩
  have h := Int.natCast_modEq_iff.mpr (show Nat.ModEq c (b₁*n₂) (b₂*n₁) by
    rw [hc]
    exact hg.2.2.2)
  refine ((Int.natCast_modEq_iff.mpr (Nat.mod_modEq n₁ c)).mul_left
    ((b₂:ℤ)-b₁)).trans ?_
  rw [Int.modEq_iff_dvd] at h ⊢
  convert dvd_neg.mpr h using 1
  push_cast
  rw [he]
  ring

theorem line_divisor (hu : (b₁*r).Coprime c) {j : ℕ}
    (hj : j ∈ lines c r b₁ b₂ ℓ) :
    Int.gcd c ((b₂:ℤ)-b₁) ∣ Int.gcd c ℓ := by
  let d := Int.gcd c ((b₂:ℤ)-b₁)
  have hd : (d:ℤ) ∣ c := Int.gcd_dvd_left _ _
  have hdn : d ∣ c := by exact_mod_cast hd
  have hd' : (d:ℤ) ∣ (b₂:ℤ)-b₁ := Int.gcd_dvd_right _ _
  have h := ((mem_filter.mp hj).2.of_dvd hd).symm.trans
      (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd' (j:ℤ)))
  refine Int.dvd_gcd hd (Int.dvd_of_dvd_mul_right_of_gcd_one
    (Int.modEq_zero_iff_dvd.mp h) ?_)
  rw [Int.gcd_natCast_natCast]
  exact (hu.of_dvd_right hdn).symm

theorem line_congruence (hc : 0<c) {j k : ℕ}
    (hj : j ∈ lines c r b₁ b₂ ℓ) (hk : k ∈ lines c r b₁ b₂ ℓ) :
    Nat.ModEq (c / Int.gcd c ((b₂:ℤ)-b₁)) j k := by
  have h := (mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm
  apply Int.natCast_modEq_iff.mp
  rw [Int.natCast_ediv]
  exact h.cancel_left_div_gcd (by exact_mod_cast hc)

theorem line_count (hc : 0<c) (hu : (b₁*r).Coprime c) (b₂ : ℕ) (ℓ : ℤ) :
    (lines c r b₁ b₂ ℓ).card ≤ Int.gcd c ℓ := by
  let d := Int.gcd c ((b₂:ℤ)-b₁)
  let f (j : ℕ) := j / (c/d)
  have hd : d ∣ c := by
    exact_mod_cast (show (d:ℤ) ∣ (c:ℤ) from Int.gcd_dvd_left _ _)
  have hd' : 0 < d := Int.gcd_pos_of_ne_zero_left _ (by exact_mod_cast hc.ne')
  have hpos : 0 < c/d := Nat.div_pos (Nat.le_of_dvd hc hd) hd'
  rcases (lines c r b₁ b₂ ℓ).eq_empty_or_nonempty with he|⟨u,hu'⟩
  · rw [he,card_empty]
    exact Nat.zero_le _
  have hbound : d ≤ Int.gcd c ℓ := Nat.le_of_dvd
    (Int.gcd_pos_of_ne_zero_left _ (by exact_mod_cast hc.ne')) (line_divisor hu hu')
  suffices (lines c r b₁ b₂ ℓ).card ≤ (range d).card by
    exact this.trans (by rw [card_range]; exact hbound)
  refine card_le_card_of_injOn f (fun j hj => ?_) (fun j hj k hk hjk => ?_)
  · apply mem_range.mpr
    change j/(c/d) < d
    rw [Nat.div_lt_iff_lt_mul hpos,Nat.mul_div_cancel' hd]
    exact mem_range.mp (mem_filter.mp hj).1
  · have ht : j%(c/d)=k%(c/d) := line_congruence hc hj hk
    change j/(c/d)=k/(c/d) at hjk
    calc
      j = j%(c/d) + (c/d)*(j/(c/d)) := (Nat.mod_add_div _ _).symm
      _ = k := by rw [ht,hjk,Nat.mod_add_div]

theorem physical_lines (hq : q₁.Coprime r) (hp : 0<q₁) (hb : b₁.Coprime q₁)
    (hg : good q₁ q₂ r b₁ b₂ n₁ n₂) :
    ∃ ℓ : ℤ, (n₂:ℤ)=(n₁:ℤ)+ℓ*r ∧
      n₁%(q₁.gcd q₂) ∈ lines (q₁.gcd q₂) r b₁ b₂ ℓ ∧
      (lines (q₁.gcd q₂) r b₁ b₂ ℓ).card ≤ Int.gcd (q₁.gcd q₂) ℓ := by
  have hp' := Nat.gcd_pos_of_pos_left q₂ hp
  obtain ⟨ℓ,he,hm⟩ := good_shift hg rfl hp'
  exact ⟨ℓ,he,hm,line_count hp'
    ((hb.mul_left hq.symm).of_dvd_right (Nat.gcd_dvd_left q₁ q₂)) _ _⟩

theorem line_weight (C : Finset ℕ) (Q L : ℕ) (r b₁ b₂ : ℕ → ℤ → ℕ)
    (hc : ∀ c ∈ C, 0<c ∧ c≤Q)
    (hu : ∀ c ∈ C, ∀ ℓ ∈ (Icc (-(L:ℤ)) (L:ℤ)).erase 0,
      (b₁ c ℓ * r c ℓ).Coprime c) :
    (∑ c ∈ C, ∑ ℓ ∈ (Icc (-(L:ℤ)) (L:ℤ)).erase 0,
       ((lines c (r c ℓ) (b₁ c ℓ) (b₂ c ℓ) ℓ).card:ℝ) / c) ≤
      2 * (L:ℝ) * (harmonic Q:ℝ)^2 := by
  refine le_trans ?_ (PrimeGap186.opening_gcd_average C Q L hc)
  refine sum_le_sum fun c h => sum_le_sum fun ℓ hℓ => ?_
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (line_count (hc c h).1
    (hu c h ℓ hℓ) _ _)) (Nat.cast_nonneg _)

#print axioms line_weight
#print axioms PrimeGap186.opening_gcd_average
#print axioms lines_congr
#print axioms good_shift
#print axioms line_divisor
#print axioms line_congruence
#print axioms line_count
#print axioms physical_lines
end PrimeGap37.PeriodFront.Opening



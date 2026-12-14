import Target168PreUXBoxes

/-! Overhang of a whole cell meeting the actual shifted interval is
charged at the two window endpoints, never once per cell. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open Helmert ExtY
open Helmert.Box (Owner)
variable {R x m n y z b c : ℕ} {i : Owner} {F G : ℕ → ℝ}

theorem bin_dist (hR : 4 ≤ R) (he : bin R n = bin R y) :
    |(n:ℝ)-y| ≤ (2/(R:ℝ))*y := by
  rcases lt_trichotomy y n with h|h|h
  · exact bin_close hR h he.symm
  · subst y
    simp only [sub_self,abs_zero]
    positivity
  rw [abs_sub_comm]
  exact (bin_close hR h he).trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast h.le) (by positivity))

theorem bin_rel (hR : 4 ≤ R) (he : bin R n = bin R y) :
    (1-2/(R:ℝ))*y ≤ (n:ℝ) ∧ (n:ℝ) ≤ (1+2/(R:ℝ))*y := by
  obtain ⟨hl,hu⟩ := abs_le.mp (bin_dist hR he)
  constructor <;> linarith

theorem product_rel {a d : ℕ} (hR : 4 ≤ R) (he : bin R a = bin R y)
    (hf : bin R d = bin R z) (h : y*z ≤ 2*x) :
    |((a*d:ℕ):ℝ) - ((y*z:ℕ):ℝ)| ≤ 12/(R:ℝ)*x := by
  have hr : (4:ℝ) ≤ R := by exact_mod_cast hR
  have hr0 : (0:ℝ) < R := by linarith
  let t := 2/(R:ℝ)
  have ht : 0 ≤ t := by unfold t; positivity
  have hu : t ≤ 1/2 := (div_le_iff₀ hr0).mpr (by linarith)
  obtain ⟨ha,hA⟩ := bin_rel hR he
  obtain ⟨hd,hD⟩ := bin_rel hR hf
  have hi : (y:ℝ)*z ≤ 2*x := by exact_mod_cast h
  have hb : 0 ≤ (y:ℝ)*z := by positivity
  have hlow : (1-3*t)*((y:ℝ)*z) ≤ (a:ℝ)*d := calc
    _ ≤ ((1-t)^2)*((y:ℝ)*z) := mul_le_mul_of_nonneg_right (by nlinarith) hb
    _ = ((1-t)*y)*((1-t)*z) := by ring
    _ ≤ _ := mul_le_mul ha hd (by exact mul_nonneg (by change 0 ≤ 1-t; linarith) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  have htop : (a:ℝ)*d ≤ (1+3*t)*((y:ℝ)*z) := calc
    _ ≤ ((1+t)*y)*((1+t)*z) := mul_le_mul hA hD (Nat.cast_nonneg _) (by positivity)
    _ = ((1+t)^2)*((y:ℝ)*z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) hb
  rw [Nat.cast_mul,Nat.cast_mul,show 12/(R:ℝ) = 6*t by unfold t; ring]
  have hm := mul_le_mul_of_nonneg_left hi ht
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem box_overhang {u : ℕ × ℕ} (hR : 4 ≤ R) (hx : 168 ≤ x)
    (hu : u ∈ boxes i R x F) (hn : box R x F G u n ≠ 0) :
    ∃ m ∈ interval i x, |(n:ℝ)-m| ≤ 12/(R:ℝ)*x := by
  obtain ⟨y,hy,z,hz,hm,_⟩ := (mem_filter.mp hu).2
  unfold box conv at hn
  obtain ⟨d,hd,h⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hy' : d ∈ slab R x u.1 := by
    by_contra hh
    exact h (by simp [axis,hh])
  have hz' : n/d ∈ slab R x u.2 := by
    by_contra hh
    exact h (by simp [axis,hh])
  have hdiff := product_rel hR ((mem_filter.mp hy').2.trans (mem_filter.mp hy).2.symm)
    ((mem_filter.mp hz').2.trans (mem_filter.mp hz).2.symm) (window_bounds hm hx).2
  rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1] at hdiff
  exact ⟨y*z,hm,hdiff⟩

theorem box_window {u : ℕ × ℕ} (hR : 12 ≤ R) (hx : 168 ≤ x)
    (hu : u ∈ boxes i R x F) (n : ℕ) :
    finiteConvolution (side F R x u.1) (side G R x u.2) n =
      if n ∈ Icc 1 (3*x) then (box R x F G u n:ℂ) else 0 := by
  by_cases hn : n = 0
  · subst n
    rw [ite_eq_right (by simp),←point_sum _ 0,finiteConvolution_pairing]
    refine sum_eq_zero fun a ha => sum_eq_zero fun d hd => ?_
    have h1 : 0 < a := (mem_Icc.mp (mem_filter.mp (side_support ha)).1).1
    have h2 : 0 < d := (mem_Icc.mp (mem_filter.mp (side_support hd)).1).1
    rw [ite_eq_right (Nat.mul_pos h1 h2).ne',mul_zero]
  have hpos := Nat.pos_of_ne_zero hn
  rw [box_conv _ _ _ _ _ hpos]
  split
  · rfl
  next hh =>
    have he : box R x F G u n = 0 := by
      by_contra h
      obtain ⟨m,hm,hb⟩ := box_overhang (by omega : 4 ≤ R) hx hu h
      have h1 : (m:ℝ) ≤ 2*x := by exact_mod_cast (window_bounds hm hx).2
      have hr : (12:ℝ) ≤ R := by exact_mod_cast hR
      have ht := mul_le_mul_of_nonneg_right
        (div_le_one_of_le₀ hr (Nat.cast_nonneg _)) (Nat.cast_nonneg (α:=ℝ) x)
      have h3 : (n:ℝ) ≤ 3*x := by linarith [(abs_le.mp hb).2]
      exact hh (mem_Icc.mpr ⟨hpos,by exact_mod_cast h3⟩)
    rw [he,Complex.ofReal_zero]

#print axioms bin_rel
#print axioms product_rel
#print axioms box_overhang
#print axioms box_window
end PrimeGap37.PreUX

import Target168PreThreeAxis
/-! Product support of the three genuine smooth axes. Even at the
endpoint the same physical 3X window contains every represented
product. No extension of the original discrepancy is taken for free. -/
noncomputable section
open Finset Filter
open scoped Classical ContDiff SchwartzMap
namespace PrimeGap37.PreThree
set_option maxHeartbeats 1800000
variable {X R j n : ℕ}

open PrePoisson
open scoped FourierTransform

variable {i k u v w : ℕ}

def liveLabel (X R i j k n : ℕ) : Prop :=
  ∃ u v w, sample R i u ≠ 0 ∧ sample R j v ≠ 0 ∧ sample R k w ≠ 0 ∧
    X ≤ n*(u*v*w) ∧ n*(u*v*w) ≤ 2*X

theorem sample_pos (hR : 1 ≤ R) (h : sample R j n ≠ 0) : 0 < n :=
  Nat.cast_pos.mp ((div_pos (pow_pos (zero_lt_one.trans (theta_range hR).1) _)
    (zero_lt_one.trans (theta_range hR).1)).trans (present hR h).1)

theorem axis_ratio (hR : 32 ≤ R) (ha : sample R i u ≠ 0)
    (hb : sample R i v ≠ 0) : (u:ℝ) ≤ (9/8:ℝ)*v := by
  have hr : 1 ≤ R := by omega
  have h := theta_range hr
  have ht := zero_lt_one.trans h.1
  have hr' : (32:ℝ) ≤ R := by exact_mod_cast hR
  have hf : theta R ≤ 33/32 := by
    unfold theta
    linarith [one_div_le_one_div_of_le (show (0:ℝ)<32 by norm_num) hr']
  have h1 := (present hr ha).2.le
  have h2 := (div_lt_iff₀ ht).mp (present hr hb).1
  refine (h1.trans (mul_le_mul_of_nonneg_left h2.le ht.le)).trans ?_
  rw [mul_left_comm,← sq,mul_comm (v:ℝ)]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ ht.le hf 2).trans (by norm_num))
    (Nat.cast_nonneg _)

theorem slab_support (hR : 32 ≤ R) (hn : 0 < n) (h : liveLabel X R i j k n)
    (hu : u ∈ axisSet R i) (hv : v ∈ axisSet R j) (hw : w ∈ axisSet R k) :
    n*(u*v*w) ∈ Icc 1 (3*X) := by
  obtain ⟨U,V,W,hU,hV,hW,_,hN⟩ := h
  have hp (m d : ℕ) (hd : m ∈ axisSet R d) : 0 < m :=
    (mem_Icc.mp (mem_filter.mp hd).1).1
  refine mem_Icc.mpr ⟨Nat.mul_pos hn (Nat.mul_pos
    (Nat.mul_pos (hp _ _ hu) (hp _ _ hv)) (hp _ _ hw)),?_⟩
  have h₁ := axis_ratio hR (mem_filter.mp hu).2 hU
  have h₂ := axis_ratio hR (mem_filter.mp hv).2 hV
  have h₃ := axis_ratio hR (mem_filter.mp hw).2 hW
  have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul h₁ h₂ (by positivity) (by positivity)) h₃ (by positivity) (by positivity))
    (Nat.cast_nonneg (α:=ℝ) n)
  have hu' : (n:ℝ)*(U*V*W) ≤ 2*X := by exact_mod_cast hN
  have hh : (n:ℝ)*(u*v*w) ≤ 3*X := by linarith [Nat.cast_nonneg (α:=ℝ) X]
  exact_mod_cast hh

#print axioms sample_pos
#print axioms axis_ratio
#print axioms slab_support
end PrimeGap37.PreThree
end

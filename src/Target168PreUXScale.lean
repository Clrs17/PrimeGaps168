import Target168PreUXFamily
import Target168PreUXEdges

/-! Bilinear geometry for first crossings. Both axes are large, with
the actual short scale chosen independently of which side supplies SW. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open Helmert ExtY SwitchStopping
open Helmert.Box (Owner)
open ExtQ (factorProduct)
variable {R x y z p b : ℕ} {i : Owner} {Z B a : ℝ} {A : ℕ → ℝ}

theorem cross_range (hb : 0 < B) (hp : p ∈ smallPrimes Z)
    (h : crossCoeff A Z B p y ≠ 0) :
    B ≤ (y:ℝ) ∧ (y:ℝ) < B*Z := by
  unfold crossCoeff at h
  obtain ⟨S,hS,hs⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hp,hpZ⟩ := mem_smallPrimes.mp hp
  split at hs
  next ht =>
    unfold crossHead at hs
    split at hs
    next he =>
      have hmul := Nat.div_mul_cancel ht
      rw [←mul_assoc] at hmul
      refine ⟨by rw [←hmul]; exact he.2,?_⟩
      have hh := (mul_lt_mul_of_pos_right he.1
        (show (0:ℝ) < p by exact_mod_cast hp.pos)).trans (mul_lt_mul_of_pos_left hpZ hb)
      rwa [←Nat.cast_mul,hmul] at hh
    exact (hs rfl).elim
  exact (hs rfl).elim

theorem frozen_range (hb : 0 < B) (h : frozenHead A Z B R b y ≠ 0) :
    B ≤ (y:ℝ) ∧ (y:ℝ) < B*Z := by
  unfold frozenHead at h
  obtain ⟨p,hp,hh⟩ := exists_ne_zero_of_sum_ne_zero h
  exact cross_range hb (mem_filter.mp hp).1 hh

theorem lengths (hx : 168 ≤ x) (hm : y*z ∈ interval i x)
    (hf : frozenHead A ((x:ℝ)^(1-2*a)) ((x:ℝ)^a) R p y ≠ 0) :
    (x:ℝ)^a ≤ y ∧ (x:ℝ)^a ≤ z := by
  have hx0 : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  obtain ⟨hl,hu⟩ := frozen_range (Real.rpow_pos_of_pos hx0 _) hf
  refine ⟨hl,le_of_not_gt fun hz => ?_⟩
  have hy0 : (0:ℝ) < y := (Real.rpow_pos_of_pos hx0 _).trans_le hl
  have h := (mul_lt_mul_of_pos_left hz hy0).trans
    (mul_lt_mul_of_pos_right hu (Real.rpow_pos_of_pos hx0 _))
  rw [←Real.rpow_add hx0,←Real.rpow_add hx0,
    show a+(1-2*a)+a=1 by ring,Real.rpow_one] at h
  exact h.not_ge (by exact_mod_cast (window_bounds hm hx).1)

def short (x y z : ℕ) : ℝ := min (min (y:ℝ) z) (Real.sqrt x)
def long (y z : ℕ) : ℝ := max (y:ℝ) z

theorem scales (hx : 168 ≤ x) (hm : y*z ∈ interval i x) (ha : a ≤ 1/2)
    (hf : frozenHead A ((x:ℝ)^(1-2*a)) ((x:ℝ)^a) R p y ≠ 0) :
    (x:ℝ)^a ≤ short x y z ∧ short x y z ≤ (x:ℝ)^(1/2:ℝ) ∧
    (x:ℝ)^a ≤ long y z ∧ (x:ℝ)/2 ≤ long y z * short x y z ∧
    long y z * short x y z ≤ 2*(x:ℝ) ∧
    min (y:ℝ) z ≤ 2*short x y z := by
  obtain ⟨hy,hz⟩ := lengths hx hm hf
  obtain ⟨h1,h2⟩ := window_bounds hm hx
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hprod : long y z * min (y:ℝ) z = (y:ℝ)*z := by
    unfold long
    rcases le_total (y:ℝ) z with h|h
    · rw [max_eq_right h,min_eq_left h,mul_comm]
    rw [max_eq_left h,min_eq_right h]
  have hlow : (x:ℝ) ≤ (y:ℝ)*z := by exact_mod_cast h1
  have hhi : (y:ℝ)*z ≤ 2*x := by exact_mod_cast h2
  have hl : 0 ≤ long y z := (Nat.cast_nonneg y).trans (le_max_left _ _)
  have hmn : 0 ≤ min (y:ℝ) z := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsl : min (y:ℝ) z ≤ 2*short x y z := by
    unfold short
    rcases min_choice (min (y:ℝ) z) (Real.sqrt x) with H|H
    · rw [H]; linarith
    rw [H]
    have hb : min (y:ℝ) z ≤ long y z := (min_le_left _ _).trans (le_max_left _ _)
    have hs := (mul_le_mul_of_nonneg_right hb hmn).trans (hprod.le.trans hhi)
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) x),Real.sqrt_nonneg (x:ℝ)]
  have hmul := mul_le_mul_of_nonneg_left hsl hl
  refine ⟨le_min (le_min hy hz) ?_,?_,hy.trans (le_max_left _ _),by linarith,?_,hsl⟩
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 ha
  · rw [←Real.sqrt_eq_rpow]
    exact min_le_right _ _
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hl).trans (hprod.le.trans hhi)

#print axioms cross_range
#print axioms frozen_range
#print axioms lengths
#print axioms scales
end PrimeGap37.PreUX

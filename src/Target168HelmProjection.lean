import Target168Helmert

/-!
research/dhl38/target168_helm_projection.md §§1–3.
Owner coordinates are in physical units. The final finite sum uses the
original first 2952 cells of each of the 37 axes. Coefficients of F and Z
include the square root of the common cell volume. The directed original
low and rank estimates and the positive polynomial upper bounds are
checked in separate receipts.
-/
open Finset
noncomputable section

namespace PrimeGap37.HelmProjection
open PrimeGap37.Helmert
def delta : ℝ := 1379373467 / 1966080000000000
def H : ℝ := 48 * delta
def S : ℝ := 8192 * H
def bin (v : ℝ) : ℕ := ⌈2000 * v⌉₊

theorem physical_cap :
    2000 * S < 552 ∧ 1103 < 4000 * S ∧
    2000 * (2952 * H) ≤ 199 ∧ 78 < 2000 * (56000 * delta) := by
  norm_num [S,H,delta]

theorem owner_capacity {t : ℝ} (hl : 78 < 2000*t) (hu : t ≤ 2952*H) :
    79 ≤ bin t ∧ bin t ≤ 199 := by
  have h₁ : (78:ℕ) < ⌈2000*t⌉₊ := Nat.lt_ceil.mpr (by norm_num; exact hl)
  have h₂ : ⌈2000*t⌉₊ ≤ 199 := Nat.ceil_le.mpr (by
    norm_num
    linarith [physical_cap.2.2.1])
  exact ⟨h₁,h₂⟩

theorem owners (a : Finset (Fin 37)) (t : Fin 37 → ℝ)
    (ht : ∀ i ∈ a, 78 < 2000*t i) (hs : ∑ i ∈ a, t i ≤ S) :
    a.card ≤ 7 ∧ ∑ i ∈ a, bin (t i) ≤ 551 + a.card := by
  have h0 : (a.card:ℝ) * 78 ≤ 2000 * ∑ i ∈ a, t i := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun i hi => (ht i hi).le)
  have h1 : (∑ i ∈ a, (bin (t i) : ℝ)) ≤ ∑ i ∈ a, (2000*t i + 1) := by
    refine sum_le_sum (fun i hi => ?_)
    exact (Nat.ceil_lt_add_one (by linarith [ht i hi] : 0 ≤ 2000*t i)).le
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at h1
  constructor
  · have h2 : (a.card:ℝ) < 8 := by linarith [physical_cap.1]
    exact Nat.le_of_lt_succ (by exact_mod_cast h2)
  · have h2 : (↑(∑ i ∈ a, bin (t i)) : ℝ) < 552 + (a.card:ℝ) := by
      rw [Nat.cast_sum]
      linarith [physical_cap.1]
    have h3 : ∑ i ∈ a, bin (t i) < 552 + a.card := by exact_mod_cast h2
    omega

theorem no_three {p q r t : ℝ} (hp : 56000 * delta < p)
    (hq : 56000 * delta < q) (hr : 56000 * delta < r)
    (hc : t ≤ 2952*H) : t < p+q+r := by
  linarith [physical_cap.2.2.1, physical_cap.2.2.2]

theorem two_marks {p q t : ℝ} (hp : 56000 * delta < p)
    (hq : 56000 * delta < q) (ht : p+q ≤ t) : bin p + bin q ≤ bin t + 1 := by
  have h₁ := Nat.ceil_lt_add_one (by linarith [physical_cap.2.2.2] : 0 ≤ 2000*p)
  have h₂ := Nat.ceil_lt_add_one (by linarith [physical_cap.2.2.2] : 0 ≤ 2000*q)
  have h₃ := Nat.le_ceil (2000*t)
  have h : (bin p:ℝ) + (bin q:ℝ) < (bin t:ℝ) + 2 := by
    unfold bin
    linarith
  have h' : bin p + bin q < bin t + 2 := by exact_mod_cast h
  omega

/-- The distinguished size may equal the smallest selected occurrence. -/
theorem hit {ι : Type} (a : Finset ι) (p : ι → ℝ) {m : ℝ}
    (hl : 56000 * delta < m) (hm : ∀ j ∈ a, m ≤ p j)
    (hf : S < (∑ j ∈ a, p j) + 3*m/2) :
    79 ≤ bin m ∧ (∀ j ∈ a, bin m ≤ bin (p j)) ∧
    1104 ≤ 2 * (∑ j ∈ a, bin (p j)) + 3 * bin m := by
  have h₁ : (78:ℕ) < bin m := Nat.lt_ceil.mpr (by
    norm_num
    linarith [physical_cap.2.2.2])
  refine ⟨h₁,fun j hj => Nat.ceil_mono (by linarith [hm j hj]),?_⟩
  have h₂ : 2000 * ∑ j ∈ a, p j ≤ (↑(∑ j ∈ a, bin (p j)) : ℝ) := by
    rw [mul_sum, Nat.cast_sum]
    exact sum_le_sum fun i _ => Nat.le_ceil _
  have h₃ : 2000*m ≤ (bin m:ℝ) := Nat.le_ceil _
  have h₄ : (1103:ℝ) < 2 * (↑(∑ j ∈ a, bin (p j)) : ℝ) + 3 * (bin m:ℝ) := by
    linarith [physical_cap.2.1]
  have h₅ : 1103 < 2 * (∑ j ∈ a, bin (p j)) + 3 * bin m := by exact_mod_cast h₄
  exact h₅

/-- The strip assigned to any given admissible set of occurrences in (3). -/
theorem first_bin {s m : ℕ} (hm : 79 ≤ m) (h : 1104 ≤ 2*s + 3*m) :
    ∃! j : ℕ, 79 ≤ j ∧ j ≤ m ∧ 1104 ≤ 2*s+3*j ∧
      (j = 79 ∨ 2*s+3*(j-1) < 1104) := by
  refine ⟨max 79 ((1106-2*s)/3), ?_, ?_⟩
  · omega
  · intro j hj
    omega

theorem effective_cell {r a : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hr' : r ≤ 1) (hh : r-a ≤ 0.35) :
    r^2 ≤ a + 0.35*r := by
  have h1 := mul_le_mul_of_nonneg_left hh hr
  have h2 := mul_le_mul_of_nonneg_right hr' ha
  nlinarith only [h1,h2]

/-- The exact two-condition price on the same owner cells, §3. -/
theorem mixed (F Z r a : Point 2952 → ℝ)
    (hs : ∀ x, 0 ≤ a x ∧ 0 ≤ r x ∧ r x ≤ 1 ∧ r x - a x ≤ 0.35)
    (hA : (∑ x, a x * (F x)^2) ≤ 0.000000679725572)
    (hD : (∑ x, r x * (F x)^2) ≤ 0.000022786516948) :
    |∑ x, (r x * F x) * Z x| ≤
      Real.sqrt 0.000008655007 * Real.sqrt (∑ x, (Z x)^2) := by
  have hU : (∑ x, (r x * F x)^2) ≤ (0.000008655007 : ℝ) := by
    calc
      _ ≤ ∑ x, (a x * F x ^ 2 + 0.35 * (r x * F x ^ 2)) := by
        apply sum_le_sum
        intro x _
        obtain ⟨hl,hr,hu,hw⟩ := hs x
        have h := mul_le_mul_of_nonneg_right (effective_cell hl hr hu hw) (sq_nonneg (F x))
        linear_combination h
      _ ≤ _ := by rw [sum_add_distrib, ← mul_sum]; linarith
  have h := sum_mul_sq_le_sq_mul_sq univ (fun x => r x * F x) Z
  have h' := h.trans (mul_le_mul_of_nonneg_right hU
    (sum_nonneg (fun i _ => sq_nonneg (Z i))))
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 0.000008655007)]
    using Real.sqrt_le_sqrt h'

#print axioms physical_cap
#print axioms owner_capacity
#print axioms owners
#print axioms no_three
#print axioms two_marks
#print axioms hit
#print axioms first_bin
#print axioms effective_cell
#print axioms mixed
end PrimeGap37.HelmProjection

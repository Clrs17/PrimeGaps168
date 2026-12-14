import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Restoring the erased owner on the 8192-cell Song--Yue candidate.
See target168_outer_fibre.md for the actual 98 row checks. -/

namespace PrimeGap174.OuterFibre
noncomputable section

def tail (p : ℝ) (s : List ℝ) : ℝ := (s.filter (fun t => p ≤ t)).sum

theorem tail_append (p : ℝ) (s z : List ℝ) :
    tail p (s ++ z) = tail p s + tail p z := by simp [tail]

theorem tail_le_sum (p : ℝ) (z : List ℝ) (h : ∀ t ∈ z, 0 ≤ t) :
    tail p z ≤ z.sum := by
  induction z with
  | nil => simp [tail]
  | cons a z ih =>
    have ha := h a (by simp)
    have hz := ih (fun t ht => h t (by simp [ht]))
    by_cases hp : p ≤ a
    · simpa [tail, hp] using add_le_add_left hz a
    · simpa [tail, hp] using (show tail p z ≤ a + z.sum by linarith)

theorem tail_single_dominates (p zmax : ℝ) (z : List ℝ)
    (hn : ∀ t ∈ z, 0 ≤ t) (hz : z.sum ≤ zmax) :
    tail p z ≤ tail p [zmax] := by
  by_cases hp : p ≤ zmax
  · simpa [tail, hp] using (tail_le_sum p z hn).trans hz
  · have empty : z.filter (fun t => p ≤ t) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro t ht
      have hm : t ≤ z.sum := by
        have h := List.single_le_sum hn t ht
        simpa using h
      simp [show ¬ p ≤ t by linarith]
    simp [tail,empty,hp]

/-- The upper edge for the erased coordinate, with 36 actual remainders. -/
theorem grid_slack (w kept frac y : ℝ) (hw : 0 < w)
    (hf : frac < 36) (hy : y = (kept + frac) * w) :
    w < 8192*w - y - (8192-37-kept)*w := by nlinarith [mul_pos hw (sub_pos.mpr hf)]

/-- Upper branch of the retained parent. The witness occurs before insertion. -/
theorem high_mark (p y total : ℝ) (hy : 0.252 ≤ y) (hy' : y ≤ 0.26248)
    (hp : 0.2758746934 - y < p)
    (h : max (8*(0.2758746934/393216)) (1.5*(0.26248-y)) < p →
      total + 1.5*p ≤ 0.26248+(0.26248-y)/2) :
    total + 1.5*p < 0.2758746934 := by
  have hact : max (8*(0.2758746934/393216)) (1.5*(0.26248-y)) < p :=
    max_lt (by linarith) (by linarith)
  linarith [h hact]

/-- The low branch, including all the mass of the restored owner. -/
theorem low_mark (p y t w z : ℝ)
    (hc : 1.5*p - (0.2758746934 - y - w) ≤ y-t) (hz : z ≤ w) :
    t+z+1.5*p ≤ 0.2758746934 := by linarith

theorem opposite_guard (p L C : ℝ) (hp : p ≤ 0.1)
    (hL : 0.1446 ≤ L) (hC : 0.2491 ≤ C) :
    3*p - min (1.5*p) L ≤ C := by
  cases le_total (1.5*p) L with
  | inl h => rw [min_eq_left h]; linarith
  | inr h => rw [min_eq_right h]; linarith

#print axioms tail_append
#print axioms tail_le_sum
#print axioms tail_single_dominates
#print axioms grid_slack
#print axioms high_mark
#print axioms low_mark
#print axioms opposite_guard
end
end PrimeGap174.OuterFibre

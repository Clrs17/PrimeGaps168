import Target168ExtQFactors

open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtQ

open RoughInner (wt mass)
open RoughLabel (a u I lam zeta edge single small lowCharge mark admissible colour three A)

/-- The actual shifted detection interval from target168_rough_inverse.md §1. -/
def originalWindow (x h : ℕ) : Finset ℕ := Icc (x+h) (2*x-168+h)

def classWindow (x h q : ℕ) (r : ZMod q) : Finset ℕ :=
  (originalWindow x h).filter (fun m => (m : ZMod q) = r)

def weighted (W : Finset ℕ) (c f : ℕ → ℝ) : ℝ := ∑ m ∈ W, c m * f m

def unitSum (x h q : ℕ) [NeZero q] (c : (ZMod q)ˣ → ℕ → ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ r : (ZMod q)ˣ, weighted (classWindow x h q r) (c r) f

def unitAverage (x h q : ℕ) [NeZero q] (c : (ZMod q)ˣ → ℕ → ℝ) (f : ℕ → ℝ) : ℝ :=
  unitSum x h q c f / (q.totient : ℝ)

variable {k x h q m : ℕ}

theorem originalWindow_bounds (hx : 32768 ≤ x) (hh : h ≤ 168) (hm : m ∈ originalWindow x h) :
    x ≤ m ∧ (m : ℝ) ≤ 2*x := by
  obtain ⟨hl, hu⟩ := mem_Icc.mp hm
  have hn : m ≤ 2*x := by omega
  exact ⟨by omega, by exact_mod_cast hn⟩

theorem classWindow_subset (r : ZMod q) : classWindow x h q r ⊆ originalWindow x h :=
  filter_subset _ _

theorem weighted_net (W : Finset ℕ) (c : ℕ → ℝ) (hk₁ : 1 ≤ k) (hk : k < 18)
    (hx : 32768 ≤ x) (hW : ∀ m ∈ W, x ≤ m ∧ (m : ℝ) ≤ 2*x) :
    weighted W c (A k x) = weighted W c (inversionNet k x) + weighted W c (markNet k x) +
      weighted W c (threeNet k x) := by
  rw [weighted, weighted, weighted, weighted, ←sum_add_distrib, ←sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  obtain ⟨h₁, h₂⟩ := hW m hm
  rw [label_net_columns hk₁ hk hx h₁ h₂]
  ring

theorem originalWindow_net (c : ℕ → ℝ) (hk₁ : 1 ≤ k) (hk : k < 18)
    (hx : 32768 ≤ x) (hh : h ≤ 168) :
    weighted (originalWindow x h) c (A k x) =
      weighted (originalWindow x h) c (inversionNet k x) +
      weighted (originalWindow x h) c (markNet k x) +
      weighted (originalWindow x h) c (threeNet k x) := by
  exact weighted_net _ c hk₁ hk hx fun _ hm => originalWindow_bounds hx hh hm

theorem class_net (c : ℕ → ℝ) (r : ZMod q) (hk₁ : 1 ≤ k) (hk : k < 18)
    (hx : 32768 ≤ x) (hh : h ≤ 168) :
    weighted (classWindow x h q r) c (A k x) =
      weighted (classWindow x h q r) c (inversionNet k x) +
      weighted (classWindow x h q r) c (markNet k x) +
      weighted (classWindow x h q r) c (threeNet k x) := by
  exact weighted_net _ c hk₁ hk hx fun _ hm =>
    originalWindow_bounds hx hh (classWindow_subset r hm)

theorem unitSum_net (c : (ZMod q)ˣ → ℕ → ℝ) [NeZero q]
    (hk₁ : 1 ≤ k) (hk : k < 18) (hx : 32768 ≤ x) (hh : h ≤ 168) :
    unitSum x h q c (A k x) = unitSum x h q c (inversionNet k x) +
      unitSum x h q c (markNet k x) + unitSum x h q c (threeNet k x) := by
  rw [unitSum, unitSum, unitSum, unitSum, ←sum_add_distrib, ←sum_add_distrib]
  apply sum_congr rfl
  intro r _
  exact class_net (c r) (r : ZMod q) hk₁ hk hx hh

theorem unitAverage_net (c : (ZMod q)ˣ → ℕ → ℝ) [NeZero q]
    (hk₁ : 1 ≤ k) (hk : k < 18) (hx : 32768 ≤ x) (hh : h ≤ 168) :
    unitAverage x h q c (A k x) = unitAverage x h q c (inversionNet k x) +
      unitAverage x h q c (markNet k x) + unitAverage x h q c (threeNet k x) := by
  rw [unitAverage, unitAverage, unitAverage, unitAverage, ←add_div, ←add_div, unitSum_net c hk₁ hk hx hh]

theorem unit_denominator (q : ℕ) [NeZero q] :
    (Finset.univ : Finset (ZMod q)ˣ).card = q.totient := by
  exact ZMod.card_units_eq_totient q

theorem threeNet_zero (hk : 15 ≤ k) (hk' : k < 18) (m : ℕ) : threeNet k x m = 0 := by
  by_cases hp : m.Prime
  · simp [threeNet, hp]
  by_cases hs : Squarefree m ∧ rough k x m
  · simp [threeNet, hp, hs, threeRemainder, RoughLabel.no_three hk hk']
  · simp [threeNet, hp, hs]

theorem weighted_three_zero (W : Finset ℕ) (c : ℕ → ℝ) (hk : 15 ≤ k) (hk' : k < 18) :
    weighted W c (threeNet k x) = 0 := by
  apply sum_eq_zero
  intro m _
  rw [threeNet_zero hk hk']
  ring

theorem unitSum_three_zero (c : (ZMod q)ˣ → ℕ → ℝ) [NeZero q]
    (hk : 15 ≤ k) (hk' : k < 18) : unitSum x h q c (threeNet k x) = 0 := by
  apply sum_eq_zero
  intro r _
  exact weighted_three_zero _ (c r) hk hk'

/-- Unified finite theorem for one single row, its middle deduction, and the
three columns on the original window, one residue class and the unit average. -/
theorem single_finite (c : (ZMod q)ˣ → ℕ → ℝ) [NeZero q]
    (hk₁ : 1 ≤ k) (hk : k < 18) (hx : 32768 ≤ x) (hh : h ≤ 168) :
    weighted (originalWindow x h) (c (1 : (ZMod q)ˣ)) (A k x) =
        weighted (originalWindow x h) (c (1 : (ZMod q)ˣ)) (inversionNet k x) +
        weighted (originalWindow x h) (c (1 : (ZMod q)ˣ)) (markNet k x) +
        weighted (originalWindow x h) (c (1 : (ZMod q)ˣ)) (threeNet k x) ∧
    unitAverage x h q c (A k x) = unitAverage x h q c (inversionNet k x) +
      unitAverage x h q c (markNet k x) + unitAverage x h q c (threeNet k x) := by
  exact ⟨originalWindow_net _ hk₁ hk hx hh, unitAverage_net c hk₁ hk hx hh⟩

theorem low_single_class (c : ℕ → ℝ) (r : ZMod q) (hk₁ : 1 ≤ k) (hk₅ : k ≤ 5)
    (hx : 32768 ≤ x) (hh : h ≤ 168) :
    weighted (classWindow x h q r) c (A k x) =
      weighted (classWindow x h q r) c (inversionNet k x) +
      weighted (classWindow x h q r) c (markNet k x) +
      weighted (classWindow x h q r) c (threeNet k x) := by
  exact class_net c r hk₁ (by omega) hx hh

theorem high_single_class (c : ℕ → ℝ) (r : ZMod q) (hk₆ : 6 ≤ k) (hk₁₄ : k ≤ 14)
    (hx : 32768 ≤ x) (hh : h ≤ 168) :
    weighted (classWindow x h q r) c (A k x) =
      weighted (classWindow x h q r) c (inversionNet k x) +
      weighted (classWindow x h q r) c (markNet k x) +
      weighted (classWindow x h q r) c (threeNet k x) := by
  exact class_net c r (by omega) (by omega) hx hh

theorem last_single_class (c : ℕ → ℝ) (r : ZMod q) (hk : 15 ≤ k) (hk' : k < 18)
    (hx : 32768 ≤ x) (hh : h ≤ 168) :
    weighted (classWindow x h q r) c (A k x) =
      weighted (classWindow x h q r) c (inversionNet k x) +
      weighted (classWindow x h q r) c (markNet k x) := by
  rw [class_net c r (by omega) hk' hx hh, weighted_three_zero _ c hk hk', add_zero]

theorem low_single_average (c : (ZMod q)ˣ → ℕ → ℝ) [NeZero q]
    (hk₁ : 1 ≤ k) (hk₅ : k ≤ 5) (hx : 32768 ≤ x) (hh : h ≤ 168) :
    unitAverage x h q c (A k x) = unitAverage x h q c (inversionNet k x) +
      unitAverage x h q c (markNet k x) + unitAverage x h q c (threeNet k x) := by
  exact unitAverage_net c hk₁ (by omega) hx hh

theorem high_single_average (c : (ZMod q)ˣ → ℕ → ℝ) [NeZero q]
    (hk₆ : 6 ≤ k) (hk₁₄ : k ≤ 14) (hx : 32768 ≤ x) (hh : h ≤ 168) :
    unitAverage x h q c (A k x) = unitAverage x h q c (inversionNet k x) +
      unitAverage x h q c (markNet k x) + unitAverage x h q c (threeNet k x) := by
  exact unitAverage_net c (by omega) (by omega) hx hh

theorem last_single_average (c : (ZMod q)ˣ → ℕ → ℝ) [NeZero q]
    (hk : 15 ≤ k) (hk' : k < 18) (hx : 32768 ≤ x) (hh : h ≤ 168) :
    unitAverage x h q c (A k x) = unitAverage x h q c (inversionNet k x) +
      unitAverage x h q c (markNet k x) := by
  rw [unitAverage, unitAverage, unitAverage, ←add_div, unitSum_net c (by omega) hk' hx hh,
    unitSum_three_zero c hk hk', add_zero]

theorem low_colour_value (hk₅ : k ≤ 5) {U V Z : Finset ℕ}
    (ha : admissible k x U V Z) : colour k x U V Z = 2/6 := by
  rw [colour, ite_eq_left ha, ite_eq_left hk₅]

theorem high_colour_value (hk₆ : 6 ≤ k) {U V Z : Finset ℕ}
    (ha : admissible k x U V Z) : colour k x U V Z = RoughLabel.coeff k 4/6 := by
  rw [colour, ite_eq_left ha, ite_eq_right (by omega : ¬k ≤ 5)]

theorem high_colour_gate (hk₆ : 6 ≤ k) {U V Z : Finset ℕ}
    (ha : admissible k x U V Z) : min (mass x U) (min (mass x V) (mass x Z)) < edge k := by
  rcases ha with ⟨_, _, _, _, _, _, hg⟩
  exact hg.resolve_left (by omega)

theorem low_single_zero (z : ℝ) (hk₅ : k ≤ 5) : single k z = 0 := by
  rw [single, ite_eq_left hk₅]

theorem single_below_edge (z : ℝ) (hk₆ : 6 ≤ k) (hz : z < edge k) :
    single k z = RoughLabel.coeff k 0 + 5*RoughLabel.coeff k 1*(z-0.3) +
      5*RoughLabel.coeff k 2*max (z-edge k) 0 + RoughLabel.coeff k 3 := by
  rw [single, ite_eq_right (by omega : ¬k ≤ 5), ite_eq_left hz]

theorem single_at_edge (hk₆ : 6 ≤ k) :
    single k (edge k) = RoughLabel.coeff k 0 + 5*RoughLabel.coeff k 1*(edge k-0.3) := by
  rw [single, ite_eq_right (by omega : ¬k ≤ 5), sub_self, max_self,
    ite_eq_right (lt_irrefl (edge k))]
  ring

theorem single_above_edge (z : ℝ) (hk₆ : 6 ≤ k) (hz : edge k ≤ z) :
    single k z = RoughLabel.coeff k 0 + 5*RoughLabel.coeff k 1*(z-0.3) +
      5*RoughLabel.coeff k 2*(z-edge k) := by
  rw [single, ite_eq_right (by omega : ¬k ≤ 5), max_eq_left (sub_nonneg.mpr hz),
    ite_eq_right (not_lt.mpr hz)]
  ring

theorem low_beta_positive (hk₁ : 1 ≤ k) (hk₅ : k ≤ 5) :
    0 < (RoughLabel.alphaBeta[k-1]!).2 := by
  interval_cases k <;> norm_num [RoughLabel.alphaBeta]

theorem lowCharge_slope_positive (hk₁ : 1 ≤ k) (hk₅ : k ≤ 5) :
    0 < ((RoughLabel.alphaBeta[k-1]!).2 : ℝ) / (100:ℝ) / (5*a k-2) := by
  have hb : (0 : ℝ) < (RoughLabel.alphaBeta[k-1]!).2 := by
    exact_mod_cast low_beta_positive hk₁ hk₅
  exact div_pos (div_pos hb (by norm_num)) (low_denominator hk₁ hk₅)

#print axioms originalWindow_bounds
#print axioms classWindow_subset
#print axioms weighted_net
#print axioms originalWindow_net
#print axioms class_net
#print axioms unitSum_net
#print axioms unitAverage_net
#print axioms unit_denominator
#print axioms threeNet_zero
#print axioms weighted_three_zero
#print axioms unitSum_three_zero
#print axioms single_finite
#print axioms low_single_class
#print axioms high_single_class
#print axioms last_single_class
#print axioms low_single_average
#print axioms high_single_average
#print axioms last_single_average
#print axioms low_colour_value
#print axioms high_colour_value
#print axioms high_colour_gate
#print axioms low_single_zero
#print axioms single_below_edge
#print axioms single_at_edge
#print axioms single_above_edge
#print axioms low_beta_positive
#print axioms lowCharge_slope_positive

end PrimeGap37.ExtQ
end

import Target168GateAuditPrice

/-! target168_rough_threshold.md §1. Select the first free test pointwise
    in t. Every ordinate has a common weight 2^(-28). No Gram inverse. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughThreshold
open RoughPrice
open RoughFlag (side out first first_le cutoff_dec finite_length outer_price)

attribute [local irreducible] units sectionT boundB
def width : ℝ := 2^28
def column (j : ℕ) := (j-26249)/2
def active := range (units 0)
def weight (j t : ℕ) := width * out (units (column j)) t
def stops (i t k : ℕ) : Prop := k = 18 ∨ k < 18 ∧ ticks k (10*i) ≤ t
theorem terminal (i t : ℕ) : ∃ k, stops i t k := ⟨18, Or.inl rfl⟩
def select (i t : ℕ) := Nat.find (terminal i t)

variable {i j t l : ℕ}

theorem width_pos : 0 < width := by unfold width; positivity
theorem column_lt (hj : j ≤ 29140) : column j < 1446 := by unfold column; omega
theorem column_top (hj : 26249 ≤ j) : 10*j ≤ 262480+(column j+1)*20 := by
  unfold column
  omega
theorem selected (i t : ℕ) : stops i t (select i t) := Nat.find_spec (terminal i t)
theorem select_le (i t : ℕ) : select i t ≤ 18 :=
  Nat.find_min' (terminal i t) (Or.inl rfl)
theorem indexed (hl : l < 18) : l < select i t ↔ t < ticks l (10*i) := by
  constructor
  · intro h
    exact lt_of_not_ge fun he => Nat.find_min (terminal i t) h (Or.inr ⟨hl,he⟩)
  intro h
  by_contra! hle
  obtain h' | ⟨_,hs⟩ := selected i t
  · omega
  exact h.not_ge ((cutoff_dec antitone_units (monoT hle)).trans hs)

theorem cut_ok (h : weight j t ≠ 0) (hs : select i t < 18) (hj : 26249 ≤ j) :
    10*i + 10*j ≤ sectionT (select i t) := by
  have h₁ : t < units (column j) := by
    by_contra! he
    exact h (by rw [weight,out,side,ite_eq_right (not_lt.mpr he),zero_div,mul_zero])
  by_contra! he
  have h₂ : sectionT (select i t) < 10*i + RoughFlag.outerZ 262480 20 (column j) := by
    unfold RoughFlag.outerZ
    exact he.trans_le (Nat.add_le_add_left (column_top hj) _)
  have hz : RoughFlag.first 262480 (sectionT (select i t)) (10*i) 20 ≤ column j :=
    first_le (by decide) h₂
  have ht : t < ticks (select i t) (10*i) := by
    rw [ticks,RoughFlag.cutoff]
    exact h₁.trans_le (antitone_units hz)
  exact lt_irrefl _ ((indexed (i:=i) (t:=t) hs).mpr ht)

theorem selected_price (i t : ℕ) :
    boundB (select i t) = ∑ l ∈ range 18,
      side (ticks l (10*i)) t * (boundB (l+1)-boundB l) := by
  have he : (range 18).filter (fun l => t < ticks l (10*i)) = range (select i t) := by
    ext l
    simp only [mem_filter, mem_range]
    exact ⟨fun h => (indexed h.1).mpr h.2,
      fun h => ⟨h.trans_le (select_le i t),(indexed (h.trans_le (select_le i t))).mp h⟩⟩
  simp only [side,ite_mul,one_mul,zero_mul,←sum_filter,he,sum_range_sub,firstBound,sub_zero]

theorem average_price (i : ℕ) :
    (∑ t ∈ active, boundB (select i t)) / width = fee (10*i) := by
  simp_rw [selected_price]
  rw [sum_comm,sum_div,fee]
  refine sum_congr rfl fun l _ => ?_
  have ht : ticks l (10*i) ≤ units 0 := by
    rw [ticks,RoughFlag.cutoff]
    exact antitone_units (Nat.zero_le _)
  rw [←sum_mul,active,finite_length ht,opening,width]
  ring

theorem weight_sum (hj : j ≤ 29140) : (∑ t ∈ active, weight j t) / width = 1 := by
  have hu : units (column j) ≤ units 0 := antitone_units (Nat.zero_le _)
  have hp := units_pos (column j) (column_lt hj)
  simp only [weight, active,out,←mul_sum,←sum_div,finite_length hu]
  have hw := width_pos
  field_simp

theorem weight_sq (hj : j ≤ 29140) :
    (∑ t ∈ active, (weight j t)^2) / width = width / units (column j) := by
  have hu : units (column j) ≤ units 0 := antitone_units (Nat.zero_le _)
  have hp := units_pos (column j) (column_lt hj)
  simp only [weight,active,mul_pow,←mul_sum,outer_price hu hp]
  have hw := width_pos
  field_simp

theorem priced_sq (hj : j ≤ 29140) :
    (∑ t ∈ active, auxCost * (weight j t)^2) / width = -outer (column j) := by
  rw [←mul_sum,mul_div_assoc,weight_sq hj,outer,width]
  ring

#print axioms width_pos
#print axioms column_lt
#print axioms column_top
#print axioms selected
#print axioms select_le
#print axioms indexed
#print axioms cut_ok
#print axioms selected_price
#print axioms average_price
#print axioms weight_sum
#print axioms weight_sq
#print axioms priced_sq
end PrimeGap37.RoughThreshold
end

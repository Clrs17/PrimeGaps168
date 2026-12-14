import Target168PreThreeMesh
import Target168PreHighReceipt
/-! The original real 186 geometric partition, as a Schwartz
profile at the prescribed scale, including all signed Poisson samples. -/
noncomputable section
open Finset Filter
open scoped Classical ContDiff SchwartzMap
namespace PrimeGap37.PreThree
set_option maxHeartbeats 1800000
variable {X R j n : ℕ}

open PrePoisson
open scoped FourierTransform

def curve (R : ℕ) (u : ℝ) : ℂ := (bump R u:ℂ)

theorem curve_smooth (hR : 1 ≤ R) : ContDiff ℝ ∞ (curve R) ∧
    Function.support (curve R) = Set.Ioo (theta R)⁻¹ (theta R) := by
  obtain ⟨_,_,h⟩ := PrimeGap186.sifted_short_geometric_profiles
  obtain ⟨h₁,h₂,_,_⟩ := h _ (theta_range hR).1 (theta_range hR).2
  exact ⟨h₁,h₂⟩

theorem curve_compact (hR : 1 ≤ R) : HasCompactSupport (curve R) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (by rw [(curve_smooth hR).2]; exact Set.Ioo_subset_Icc_self)

def shaped (hR : 1 ≤ R) := (curve_compact hR).toSchwartzMap (curve_smooth hR).1

def axisSet (R j : ℕ) := (Icc 1 ⌊theta R*center R j⌋₊).filter (fun n => sample R j n ≠ 0)

theorem support_axis (hR : 1 ≤ R) (j : ℕ) : supported (curve R) (center R j) (axisSet R j) := by
  have ht := zero_lt_one.trans (theta_range hR).1
  have hs : supported (curve R) (center R j) (Icc 1 ⌊theta R*center R j⌋₊) := by
    refine positive_support (pow_pos ht _) (inv_pos.mpr ht) fun t h => ?_
    have h' : t ∈ Function.support (curve R) := h
    rw [(curve_smooth hR).2] at h'
    exact ⟨h'.1.le,h'.2.le⟩
  intro k hk
  obtain ⟨n,hn,rfl⟩ := hs k hk
  rw [Int.cast_natCast] at hk
  exact ⟨n,mem_filter.mpr ⟨hn,Complex.ofReal_ne_zero.mp hk⟩,rfl⟩

def realAxis (hR : 1 ≤ R) (j : ℕ) : FreeAxis where
  F := shaped hR
  hc := curve_compact hR
  N := center R j
  hn := pow_pos (zero_lt_one.trans (theta_range hR).1) j
  I := axisSet R j
  hs := support_axis hR j

theorem on_axis (hR : 1 ≤ R) (j n : ℕ) :
    (realAxis hR j).F ((n:ℝ)/(realAxis hR j).N) = (sample R j n:ℂ) := rfl

theorem axis_sup (hR : 1 ≤ R) (j : ℕ) :
    (realAxis hR j).sup ≤ 2*center R j := by
  let D := axisSet R j
  have ht := theta_range hR
  have hc : 0 < center R j := pow_pos (zero_lt_one.trans ht.1) _
  refine le_trans (b:=∑ _ ∈ D, (1:ℝ)) (sum_le_sum fun n _ => ?_) ?_
  · rw [on_axis,Complex.norm_real,sample,Real.norm_of_nonneg (bump_bound hR _).1]
    exact (bump_bound hR _).2
  rw [sum_const,nsmul_eq_mul,mul_one]
  have h : D.card ≤ ⌊theta R*center R j⌋₊ := by
    exact (card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Icc];omega)
  exact (Nat.cast_le.mpr h).trans ((Nat.floor_le (mul_nonneg
    (zero_le_one.trans ht.1.le) hc.le)).trans (mul_le_mul_of_nonneg_right ht.2 hc.le))

#print axioms curve_smooth
#print axioms curve_compact
#print axioms support_axis
#print axioms on_axis
#print axioms axis_sup
end PrimeGap37.PreThree
end

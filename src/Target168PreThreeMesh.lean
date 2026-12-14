import Target168PreThreeSource
/-! Specialise the 186 geometric smooth partition to resolution R.
This is SY 10_preli.tex, definition at lines 25–32. -/
noncomputable section
open Finset Filter
open scoped Classical ContDiff SchwartzMap
namespace PrimeGap37.PreThree
set_option maxHeartbeats 1800000
variable {X R j n : ℕ}

def theta (R : ℕ) : ℝ := 1+1/(R:ℝ)
def center (R j : ℕ) : ℝ := theta R ^ j
def mesh (X R : ℕ) := range (⌈Real.log (2*X:ℝ)/Real.log (theta R)⌉₊+1)
def bump (R : ℕ) (t : ℝ) : ℝ :=
  if 0 < t then Real.smoothTransition (Real.log t / Real.log (theta R) + 1) -
    Real.smoothTransition (Real.log t / Real.log (theta R)) else 0
def sample (R j n : ℕ) := bump R ((n:ℝ)/center R j)

theorem theta_range (hR : 1 ≤ R) : 1 < theta R ∧ theta R ≤ 2 := by
  have h : (1:ℝ) ≤ R := by exact_mod_cast hR
  exact ⟨lt_add_of_pos_right _ (by positivity),
    (add_le_add_right (one_div_le_one_div_of_le zero_lt_one h) _).trans (by norm_num)⟩

theorem partition (hX : 1 ≤ X) (hR : 1 ≤ R) :
    ((mesh X R).card:ℝ) ≤ 2*Real.log (2*X:ℝ)*R+2 ∧
    (∀ n : ℕ, 1 ≤ n → ∑ j ∈ mesh X R, sample R j n ≤ 1) ∧
    ∀ n ∈ Icc 1 (2*X), ∑ j ∈ mesh X R, sample R j n = 1 := by
  obtain ⟨_,_,hb⟩ := PrimeGap186.heathBrown_geometric_profiles_uniform
  have hr := theta_range hR
  obtain ⟨_,_,_,_,h⟩ := hb _ hr.1 hr.2
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  obtain ⟨hc,hle,he⟩ := h (2*X) (by linarith)
  refine ⟨?_,fun n hn => (hle n (by exact_mod_cast hn)).2,fun n hn =>
    he n (by exact_mod_cast (mem_Icc.mp hn).1) (by exact_mod_cast (mem_Icc.mp hn).2)⟩
  rw [mesh,card_range]
  refine hc.trans_eq ?_
  rw [theta,add_sub_cancel_left,one_div,div_inv_eq_mul]

theorem bump_bound (hR : 1 ≤ R) (u : ℝ) : 0 ≤ bump R u ∧ bump R u ≤ 1 := by
  obtain ⟨_,_,hb⟩ := PrimeGap186.sifted_short_geometric_profiles
  exact (hb _ (theta_range hR).1 (theta_range hR).2).2.2.1 u

theorem present (hR : 1 ≤ R) (h : sample R j n ≠ 0) :
    center R j / theta R < n ∧ (n:ℝ) < theta R * center R j := by
  obtain ⟨_,_,hb⟩ := PrimeGap186.heathBrown_geometric_profiles_uniform
  have ht := theta_range hR
  have hp := zero_lt_one.trans ht.1
  have he : Function.support (bump R) = Set.Ioo (theta R)⁻¹ (theta R) :=
    (hb _ ht.1 ht.2).2.1
  have hz : (n:ℝ)/center R j ∈ Function.support (bump R) := h
  rw [he,Set.mem_Ioo] at hz
  have hc : 0 < center R j := pow_pos hp _
  rw [div_eq_inv_mul]
  exact ⟨(lt_div_iff₀ hc).mp hz.1,(div_lt_iff₀ hc).mp hz.2⟩

#print axioms theta_range
#print axioms partition
#print axioms bump_bound
#print axioms present
end PrimeGap37.PreThree
end

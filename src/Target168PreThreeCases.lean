import Target168PreThreeShort
/-! No sorting of the Möbius labels. Check the three possible
positions of the minimum among the original integer colours. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreThree
open PreUX SwitchStopping
open ExtQ (factorProduct)
set_option maxHeartbeats 1500000
variable {x w d : ℕ} {a l J : ℝ}

variable {P u v n e f : ℕ}

open RoughInner (wt)
open PreX (power_log)
variable {R : ℕ} {m : ℝ}


theorem short_actual (hx : 1 < x) (hR : 4 ≤ R) (hp : P ∈ Icc 1 (2*x))
    (hu : u ∈ Icc 1 (2*x)) (hv : v ∈ Icc 1 (2*x)) (hw : w ∈ Icc 1 (2*x))
    (hd : d ∈ parts x a l (anchor R x P v w) u)
    (he : e ∈ parts x a l (anchor R x P u w) v)
    (hf : f ∈ parts x a l (anchor R x P u v) w)
    (h4 : (4:ℝ) ≤ (x:ℝ)^epsilon)
    (hs : P*(u*v*w) ≤ 2*x)
    (h₁₂ : 1-a-3*epsilon < wt x (u/d) + wt x (v/e))
    (h₁₃ : 1-a-3*epsilon < wt x (u/d) + wt x (w/f))
    (h₂₃ : 1-a-3*epsilon < wt x (v/e) + wt x (w/f))
    (hg : (3*a-1)/2+0.000008 ≤ m ∨
      min (wt x u) (min (wt x v) (wt x w)) < (1-2*a)+m) :
    wt x (P*d*e*f) < m+0.0000001 := by
  have h₁ := (mem_filter.mp hd).2
  have h₂ := (mem_filter.mp he).2
  have h₃ := (mem_filter.mp hf).2
  rcases hg with h|h
  · refine short_small hx hR hp hu hv hw h₁ he h₃ h4 h₁₃ (.inl ⟨h,?_,h₁₂,h₂₃⟩)
    have hpos : (0:ℝ) < (P*(u*v*w):ℕ) := by
      exact_mod_cast Nat.mul_pos (mem_Icc.mp hp).1
        (Nat.mul_pos (Nat.mul_pos (mem_Icc.mp hu).1 (mem_Icc.mp hv).1) (mem_Icc.mp hw).1)
    have hx' : (1:ℝ) < x := by exact_mod_cast hx
    apply (Real.logb_le_iff_le_rpow hx' hpos).mpr
    rw [Real.rpow_add (by positivity), Real.rpow_one]
    refine (Nat.cast_le.mpr hs).trans ?_
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  simp only [min_lt_iff] at h
  rcases h with h|h|h
  · exact short_small hx hR hp hu hv hw h₁ he h₃ h4 h₁₃ (.inr h)
  · rw [show P*d*e*f = P*e*d*f by ring]
    exact short_small hx hR hp hv hu hw h₂ hd h₃ h4 h₂₃ (.inr h)
  rw [show P*d*e*f = P*f*d*e by ring]
  rw [show anchor R x P v w = anchor R x P w v by rw [anchor,max_comm,← anchor]] at hd
  exact short_small hx hR hp hw hu hv h₃ hd h₂ h4
    (by rw [add_comm]; exact h₂₃) (.inr h)

#print axioms short_actual
end PrimeGap37.PreThree
end

import Target168PreThreeLengths
/-! target168_last_solution §4 on the actual three ordered free quotients.
The short label is P d e f including the distinguished factor P. -/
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


theorem short_small (hx : 1 < x) (hR : 4 ≤ R) (hp : P ∈ Icc 1 (2*x))
    (hu : u ∈ Icc 1 (2*x)) (hv : v ∈ Icc 1 (2*x)) (hw : w ∈ Icc 1 (2*x))
    (hd : d ∣ u) (he : e ∈ parts x a l (anchor R x P u w) v) (hf : f ∣ w)
    (h4 : (4:ℝ) ≤ (x:ℝ)^epsilon)
    (h₁₃ : 1-a-3*epsilon < wt x (u/d) + wt x (w/f))
    (hcases : ((3*a-1)/2+0.000008 ≤ m ∧ wt x (P*(u*v*w)) ≤ 1+epsilon ∧
      1-a-3*epsilon < wt x (u/d) + wt x (v/e) ∧
      1-a-3*epsilon < wt x (v/e) + wt x (w/f)) ∨ wt x u < (1-2*a)+m) :
    wt x (P*d*e*f) < m+0.0000001 := by
  have hu' : 0 < u := (mem_Icc.mp hu).1
  have hv' : 0 < v := (mem_Icc.mp hv).1
  have hw' : 0 < w := (mem_Icc.mp hw).1
  have hp' : 0 < P := (mem_Icc.mp hp).1
  have hd' := (mem_filter.mp he).2
  have h := rem_mass x hp' hu' hv' hw' hd hd' hf
  rcases hcases with ⟨h0,h1,h12,h23⟩|hs
  · have hL := three_smooth_short_bound h h12 h₁₃ h23
    unfold epsilon at h1 hL
    linarith
  have ht : wt x u + wt x v + wt x w = wt x (P*(u*v*w))-wt x P := by
    rw [wt_mul x hp' (by positivity),wt_mul x (mul_pos hu' hv') hw',wt_mul x hu' hv']
    ring
  have hU := high_row_short_bound ht h (wt_quot x hv' hd') h₁₃
    (anchor_mass hx hR hp hu hw he h4) hs rfl
  unfold epsilon at hU
  linarith

#print axioms short_small
end PrimeGap37.PreThree
end

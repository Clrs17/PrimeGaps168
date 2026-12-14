import Target168PreUXRegular
import Target168PreUXSide

/-! Full coprime-mask SW of the actual frozen quotient; one constant
for every choice of R, b, c, Z and every polynomial length. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open PeriodFront.Outer (supported shortSW)
variable {x R b c n y : ℕ} {Z N : ℝ}

theorem slab_ub (hR : 4 ≤ R) (hy : y ∈ slab R x c) (hu : (y:ℝ) ≤ 2*N)
    (hn : n ∈ slab R x c) : (n:ℝ) ≤ 4*N := by
  have hs := (bin_rel hR ((mem_filter.mp hn).2.trans (mem_filter.mp hy).2.symm)).2
  have h4 : (4:ℝ) ≤ R := by exact_mod_cast hR
  have h2 : 2/(R:ℝ) ≤ 1/2 := (div_le_iff₀ (by linarith : (0:ℝ) < R)).mpr (by linarith)
  have h := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α:=ℝ) y)
  linarith [Nat.cast_nonneg (α:=ℝ) y]

theorem residue_sw (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℕ in atTop,
    ∀ (N : ℝ), (x:ℝ)^((1:ℝ)/8) ≤ N → N ≤ (x:ℝ)^2 →
    ∀ (R b c : ℕ) (Z : ℝ), supported x N (1/2) 4 1 3 (residue x R b c Z) →
    (∀ n ∈ slab R x c, (n:ℝ) ≤ 4*N) →
    shortSW x N A K 1 (residue x R b c Z) := by
  obtain ⟨K,hK,hf⟩ := PreU.all_windows (ℕ × Bool) (1/2) 4 1 1 6 A 3
    (by norm_num) (by norm_num) (by norm_num) hA
  refine ⟨K+2,by positivity,?_⟩
  filter_upwards [hf,smooth_sw A,(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 1)]
    with x hr he hx
  intro N hl hu R b c Z hs hub q r a hq hrr ha
  have hreg := hr _ (regular x R b c Z) hl hu (support_valid hs)
    (regular_windows hx hub) q r a hq hrr ha
  have hsm := he N hl hu R b c Z hs q r a hq hrr ha
  rw [residue_split,ExtU.filter_add,ExtU.fullDiscrepancy_add]
  refine (norm_add_le _ _).trans ((add_le_add hreg hsm).trans_eq ?_)
  ring

#print axioms residue_sw
end PrimeGap37.PreUX

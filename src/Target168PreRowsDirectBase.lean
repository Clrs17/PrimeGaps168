import Target168PreSMidPrice
import Target168PreThreeSW
import Target168PreRowsConv
/-! Actual support and coefficient bounds for direct and signed backfill
cells of the three-axis stopping expansion. The SW factor remains on
the right regardless of the orientation of the short length. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDirect
open PeriodFront.Outer
open Helmert GateAuditFrozen RoughChoice PreU PreUX ExtY
open GateAuditCenter (Test)
open UnifiedError (discrepancy)
open Helmert.Box (Owner)
open PreThree (sample center)
set_option maxHeartbeats 1200000
variable {j l x R b c n m k e t : ℕ} {T : Test} {f g : ℕ → ℝ}

def bounded (x k : ℕ) (f : ℕ → ℝ) := ∀ d, 0 < d → |f d| ≤ tau d^k*(Real.log x)^k

theorem bounded.raise (hl : 1 ≤ Real.log x) (h : bounded x k f) : bounded x (k+1) f := by
  intro d hd
  have ht : 1 ≤ tau d := PreX.tau_one hd
  exact (h d hd).trans (mul_le_mul (pow_le_pow_right₀ ht (Nat.le_succ _))
    (pow_le_pow_right₀ hl (Nat.le_succ _)) (pow_nonneg (zero_le_one.trans hl) _)
    (pow_nonneg (zero_le_one.trans ht) _))

theorem bounded.axis (hl : 1 ≤ Real.log x) (hR : 1 ≤ R) (h : bounded x k f) (t : ℕ) :
    bounded x (k+1) (conv f (sample R t)) := by
  intro n hn
  have ht : 0 ≤ tau n := Nat.cast_nonneg _
  have h0 := zero_le_one.trans hl
  refine (bound_by_card n.divisors (fun d => f d * sample R t (n/d))
    (M:=tau n^k*Real.log x^k) ?_).trans ?_
  swap
  · change tau n*(tau n^k*Real.log x^k) ≤ _
    rw [←mul_assoc,←pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (Nat.le_succ _)) (by positivity)
  intro d hd
  have hh := PreThree.bump_bound hR (((n/d:ℕ):ℝ)/center R t)
  rw [abs_mul,show |sample R t (n/d)| = sample R t (n/d) from abs_of_nonneg hh.1]
  refine (mul_le_of_le_one_right (abs_nonneg _) hh.2).trans ?_
  exact (h d (Nat.pos_of_mem_divisors hd)).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (tau_mono hn (Nat.mem_divisors.mp hd).1) _)
    (by positivity))

theorem support {Y : ℝ} (hR : 4 ≤ R) (hn : n ∈ slab R x b)
    (hl : Y ≤ n) (hu : (n:ℝ) ≤ 2*Y) (hf : bounded x k f) :
    supported x Y (1/2) 4 1 k (side f R x b) := by
  intro d hd
  have hh := side_support hd
  have hs := bin_rel hR ((mem_filter.mp hh).2.trans (mem_filter.mp hn).2.symm)
  have h4 : (4:ℝ) ≤ R := by exact_mod_cast hR
  have h2 : 2/(R:ℝ) ≤ 1/2 := (div_le_iff₀ (by linarith : (0:ℝ) < R)).mpr (by linarith)
  have h := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α:=ℝ) n)
  refine ⟨by linarith [hs.1],slab_ub hR hn hu hh,?_⟩
  rw [side_val,axis,ite_eq_left hh,Complex.norm_real,Real.norm_eq_abs,one_mul]
  exact hf d (mem_Icc.mp (mem_filter.mp hh).1).1

theorem window (hR : 12 ≤ R) (hn : n ∈ slab R x b) (hm : m ∈ slab R x c)
    (hu : n*m ≤ 2*x) (f g : ℕ → ℝ) (d : ℕ) :
    finiteConvolution (side f R x b) (side g R x c) d =
      if d ∈ Icc 1 (3*x) then (box R x f g (b,c) d:ℂ) else 0 := by
  by_cases hd : d = 0
  · subst d
    rw [ite_eq_right (by simp),←point_sum _ 0,finiteConvolution_pairing]
    refine sum_eq_zero fun a ha => sum_eq_zero fun v hv => ?_
    have h1 : 0 < a := (mem_Icc.mp (mem_filter.mp (side_support ha)).1).1
    have h2 : 0 < v := (mem_Icc.mp (mem_filter.mp (side_support hv)).1).1
    rw [ite_eq_right (Nat.mul_pos h1 h2).ne',mul_zero]
  have hp := Nat.pos_of_ne_zero hd
  rw [box_conv f g R x (b,c) hp]
  split
  · rfl
  next hh =>
    have he : box R x f g (b,c) d = 0 := by
      by_contra h
      unfold PreUX.box conv at h
      obtain ⟨a,ha,h⟩ := exists_ne_zero_of_sum_ne_zero h
      have ha' : a ∈ slab R x b := by
        by_contra h'
        exact h (by simp [axis,h'])
      have hv' : d/a ∈ slab R x c := by
        by_contra h'
        exact h (by simp [axis,h'])
      have hb := product_rel (by omega : 4 ≤ R)
        ((mem_filter.mp ha').2.trans (mem_filter.mp hn).2.symm)
        ((mem_filter.mp hv').2.trans (mem_filter.mp hm).2.symm) hu
      rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1] at hb
      have h1 : ((n*m:ℕ):ℝ) ≤ 2*x := by exact_mod_cast hu
      have hr : (12:ℝ) ≤ R := by exact_mod_cast hR
      have ht := mul_le_mul_of_nonneg_right
        (div_le_one_of_le₀ hr (Nat.cast_nonneg _)) (Nat.cast_nonneg (α:=ℝ) x)
      have h3 : (d:ℝ) ≤ 3*x := by linarith [(abs_le.mp hb).2]
      exact hh (mem_Icc.mpr ⟨hp,by exact_mod_cast h3⟩)
    rw [he,Complex.ofReal_zero]

#print axioms bounded.raise
#print axioms bounded.axis
#print axioms support
#print axioms window
end PrimeGap37.PreDirect
end

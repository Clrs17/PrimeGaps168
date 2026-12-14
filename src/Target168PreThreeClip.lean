import Target168PreThreeScale
import Target168PreRowsDirectBase
/-! Original tricolour smooth window. Peel the last smooth axis only
for the low-modulus BV bound, before taking any absolute values. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreThree
open PreUX ExtU PreDirect PreU
open PeriodFront.Outer (shortSW supported)
set_option maxHeartbeats 2100000
variable {X R u v w n i j k : ℕ}

def clipped (X : ℕ) (f : ℕ → ℝ) : ℕ →₀ ℂ :=
  Finsupp.onFinset (Icc 1 (3*X))
    (fun n => if n ∈ Icc 1 (3*X) then (f n:ℂ) else 0)
    (fun _ hn => Classical.byContradiction fun h => hn (ite_eq_right h))

theorem clip_mem {f : ℕ → ℝ} (h : n ∈ (clipped X f).support) :
    n ∈ Icc 1 (3*X) ∧ f n ≠ 0 := by
  have hh := Finsupp.mem_support_iff.mp h
  change (if n ∈ Icc 1 (3*X) then (f n:ℂ) else 0) ≠ 0 at hh
  split at hh
  next hn => exact ⟨hn,fun hf => hh (by rw [hf,Complex.ofReal_zero])⟩
  exact (hh rfl).elim

theorem clip_conv (f g : ℕ → ℝ)
    (hs : ∀ d, 0 < d → f d ≠ 0 → ∀ t, 0 < t → g t ≠ 0 → d*t ≤ 3*X) (n : ℕ) :
    finiteConvolution (clipped X f) (clipped X g) n =
      if n ∈ Icc 1 (3*X) then (conv f g n:ℂ) else 0 := by
  by_cases hn : n = 0
  · subst n
    rw [ite_eq_right (by simp),←point_sum _ 0,finiteConvolution_pairing]
    refine sum_eq_zero fun d hd => sum_eq_zero fun t ht => ?_
    have hp := Nat.mul_pos (mem_Icc.mp (clip_mem hd).1).1 (mem_Icc.mp (clip_mem ht).1).1
    rw [ite_eq_right hp.ne',mul_zero]
  have hp := Nat.pos_of_ne_zero hn
  rw [finite_apply _ _ hp]
  split
  next h =>
    rw [conv,Complex.ofReal_sum]
    refine sum_congr rfl fun d hd => ?_
    have hu := (mem_Icc.mp h).2
    have h₁ := Nat.pos_of_mem_divisors hd
    have h₂ := Nat.le_of_dvd hp (Nat.mem_divisors.mp hd).1
    have h₃ : d ∈ Icc 1 (3*X) := mem_Icc.mpr ⟨h₁,h₂.trans hu⟩
    have h₄ : n/d ∈ Icc 1 (3*X) := mem_Icc.mpr
      ⟨Nat.div_pos h₂ h₁,(Nat.div_le_self _ _).trans hu⟩
    simp only [clipped,Finsupp.onFinset_apply,h₃,h₄,ite_true,Complex.ofReal_mul]
  next h =>
    refine sum_eq_zero fun d hd => ?_
    by_contra he
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp he
    obtain ⟨ha,hf⟩ := clip_mem (Finsupp.mem_support_iff.mpr h₁)
    obtain ⟨hb,hg⟩ := clip_mem (Finsupp.mem_support_iff.mpr h₂)
    have ht := hs d (mem_Icc.mp ha).1 hf (n/d) (mem_Icc.mp hb).1 hg
    rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1] at ht
    exact h (mem_Icc.mpr ⟨hp,ht⟩)

theorem clip_axis (hR : 1 ≤ R) (w X : ℕ) :
    clipped X (sample R w) =
      ∑ n ∈ Icc 1 (min (3*X) ⌊2*center R w⌋₊), Finsupp.single n (sample R w n:ℂ) := by
  ext n
  rw [Finsupp.finsetSum_apply]
  by_cases h : n ∈ Icc 1 (min (3*X) ⌊2*center R w⌋₊)
  · have ht := mem_Icc.mp h
    have hh : n ∈ Icc 1 (3*X) := mem_Icc.mpr ⟨ht.1,(le_min_iff.mp ht.2).1⟩
    rw [sum_eq_single_of_mem _ h,Finsupp.single_eq_same]
    · exact ite_eq_left hh
    exact fun _ _ he => Finsupp.single_eq_of_ne (Ne.symm he)
  rw [sum_eq_zero (fun m hm => Finsupp.single_eq_of_ne
    (show n ≠ m from fun e => h (e.symm ▸ hm)))]
  change (if n ∈ Icc 1 (3*X) then _ else (0:ℂ)) = _
  split
  next hn =>
    have hs : sample R w n = 0 := Classical.byContradiction fun he => h
      (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,le_min (mem_Icc.mp hn).2 (Nat.le_floor (sample_size hR he).2)⟩)
    rw [hs,Complex.ofReal_zero]
  rfl

#print axioms clip_mem
#print axioms clip_conv
#print axioms clip_axis
end PrimeGap37.PreThree
end

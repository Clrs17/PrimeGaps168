import Target168PeriodFrontOuterSplit
import Target168PeriodFrontLongProfile

/-! research/dhl37/target168_periodfront_outer.md §22. Physical progression sums
on the actual short interval equal the left hand side consumed by
Window.physical_hasSum before the second Poisson transformation. -/
noncomputable section
open Finset PrimeGap182Audit
open scoped SchwartzMap Classical
namespace PrimeGap37.PeriodFront.Outer
open Opening Window

variable {N C l : ℝ} {ψ : 𝓢(ℝ,ℂ)} {φ : ℝ → ℝ}

theorem real_progression {q : ℕ} [NeZero q]
    (hn : 0<N) (hl : 0<l) (hs : Function.support φ ⊆ Set.Icc l (C+1))
    (he : ∀ t, ψ t=(φ t:ℂ)) (r : ZMod q) :
    progression q N ψ r =
      ∑ n ∈ Icc 1 (top C N), if (n:ZMod q)=r then (φ (n/N):ℂ) else 0 := by
  rw [sampled_progression (long_sample hn hl hs he),sum_filter]
  refine sum_congr rfl fun n _ => ?_
  have hx : Nat.ModEq q n r.val ↔ (n:ZMod q)=r := by
    rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
  simp only [hx,longWeight]

theorem residue_sum (q : ℕ) [NeZero q] (f : ZMod q → ℂ)
    (hn : 0<N) (hl : 0<l) (hs : Function.support φ ⊆ Set.Icc l (C+1))
    (he : ∀ t, ψ t=(φ t:ℂ)) :
    (∑ r : ZMod q, f r * progression q N ψ r) =
      ∑ n ∈ Icc 1 (top C N), (φ (n/N):ℂ) * f (n:ZMod q) := by
  simp only [real_progression hn hl hs he,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_ite_eq,ite_eq_left (mem_univ _),mul_comm]

theorem reduced_class {T L : ℕ} [NeZero T] [NeZero L]
    (hn : 0<N) (hl : 0<l) (hs : Function.support φ ⊆ Set.Icc l (C+1))
    (he : ∀ t, ψ t=(φ t:ℂ)) (f : PrimeData) (n₀ : ZMod T) :
    (∑ r : ZMod (T*L), if reduced T r=n₀ then
       mask L f r*progression (T*L) N ψ r else 0) =
      ∑ n ∈ Icc 1 (top C N), (φ (n/N):ℂ) *
        (if (n:ZMod T)=n₀ then ∏ p ∈ L.primeFactors, f p (n:ZMod p) else 0) := by
  let g (r : ZMod (T*L)) := if reduced T r=n₀ then mask L f r else 0
  have h : (∑ r : ZMod (T*L), if reduced T r=n₀ then
        mask L f r*progression (T*L) N ψ r else 0) =
      ∑ r : ZMod (T*L), g r*progression (T*L) N ψ r := by
    exact sum_congr rfl fun r _ => by simp only [g,ite_mul,zero_mul]
  rw [h,residue_sum (T*L) g hn hl hs he]
  refine sum_congr rfl fun n _ => ?_
  have hm : mask L f (n:ZMod (T*L)) = ∏ p ∈ L.primeFactors, f p (n:ZMod p) := by
    unfold mask
    exact prod_congr rfl fun p hp =>
      congrArg (f p) (red_nat (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) T) n)
  simp only [g,hm,red_nat (dvd_mul_right T L)]

#print axioms real_progression
#print axioms residue_sum
#print axioms reduced_class
#print axioms PrimeGap37.PeriodFront.Opening.sampled_progression
end PrimeGap37.PeriodFront.Outer



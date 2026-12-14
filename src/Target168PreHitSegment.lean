import Target168PreThreeSW
import Target168PreThreeFree
/-! last_solution §1. Keep the whole non-crossed anchor in one
factor. For the SW test only, pull its selected divisor into the
cofactor of the interval. The old and new slab constraints are both
retained on the unmarked quotient. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreHit
open PreUX PreThree ExtU
open PeriodFront.Outer (shortSW)
variable {x R A j b d k t q r a : ℕ} {V : Finset ℕ} {h l J : ℝ}
set_option maxHeartbeats 2000000

def remain (V : Finset ℕ) (x : ℕ) (h l J : ℝ) (w : ℕ) :=
  if w ∈ V then unhit x h l J w else 0

theorem remain_conv (V : Finset ℕ) (x : ℕ) (h l J : ℝ) (g : ℕ → ℝ) (w : ℕ) :
    conv g (remain V x h l J) w =
      ∑ d ∈ w.divisors, ∑ k ∈ parts x h l J d,
        if k*(w/d) ∈ V then g (d/k) * mob k else 0 := by
  let f (k d n : ℕ) := if k*n ∈ V then g d * mob k else 0
  rw [conv]
  trans ∑ d ∈ w.divisors, ∑ k ∈ shortSet x h l J,
    if k ∣ w/d then f k d (w/d/k) else 0
  · refine sum_congr rfl fun d _ => ?_
    rw [remain,unhit_divisors,parts,← sum_filter]
    split
    next ht =>
      rw [mul_sum]
      exact sum_congr rfl fun k hk => by
        dsimp only [f]
        rw [Nat.mul_div_cancel' (mem_filter.mp hk).2,ite_eq_left ht]
    next ht =>
      rw [mul_zero]
      exact (sum_eq_zero fun k hk => by
        dsimp only [f]
        rw [Nat.mul_div_cancel' (mem_filter.mp hk).2,ite_eq_right ht]).symm
  rw [sum_comm]
  simp_rw [parts,sum_filter]
  rw [sum_comm (s:=w.divisors)]
  exact sum_congr rfl fun k hk => lift_index (short_pos hk) (f k) w

def rest (x : ℕ) (V : Finset ℕ) (k : ℕ) :=
  (Icc 1 (2*x)).filter fun n => k*n ∈ V

theorem connected_rest (hc : Set.OrdConnected (V : Set ℕ)) :
    Set.OrdConnected (rest x V k : Set ℕ) := by
  constructor
  intro u hu v hv n hn
  have hu' := mem_filter.mp hu
  have hv' := mem_filter.mp hv
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hu'.1).1.trans hn.1,
    hn.2.trans (mem_Icc.mp hv'.1).2⟩,hc.out hu'.2 hv'.2
    ⟨Nat.mul_le_mul_left k hn.1,Nat.mul_le_mul_left k hn.2⟩⟩

def segment (x R b : ℕ) (V : Finset ℕ) (d k : ℕ) (g : ℕ → ℝ) : ℕ →₀ ℂ :=
  ∑ n ∈ portion (rest x V k) x R b d,
    Finsupp.single (d*n) (((g (d/k) * mob k:ℝ):ℂ) * (1:ℂ))

theorem segment_apply (g : ℕ → ℝ) (hd : d ∈ Icc 1 (2*x)) (z : ℕ) :
    segment x R b V d k g z =
      if z ∈ slab R x b ∧ d ∣ z ∧ k*(z/d) ∈ V then ((g (d/k)*mob k:ℝ):ℂ) else 0 := by
  rw [segment,Finsupp.finsetSum_apply]
  have hd' := (mem_Icc.mp hd).1
  split
  next h =>
    have hz := mem_Icc.mp (mem_filter.mp h.1).1
    have hv : z/d ∈ portion (rest x V k) x R b d := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hz.1 h.2.1) hd',
        (Nat.div_le_self _ _).trans hz.2⟩,h.2.2⟩,by rw [Nat.mul_div_cancel' h.2.1];exact h.1⟩
    rw [sum_eq_single_of_mem _ hv]
    · rw [Nat.mul_div_cancel' h.2.1,Finsupp.single_eq_same,mul_one]
    exact fun n _ hn => Finsupp.single_eq_of_ne fun he =>
      hn (by rw [he,Nat.mul_div_cancel_left _ hd'])
  next h =>
    refine sum_eq_zero fun n hn => Finsupp.single_eq_of_ne ?_
    rintro rfl
    exact h ⟨(mem_filter.mp hn).2,dvd_mul_right _ _,by
      rw [Nat.mul_div_cancel_left _ hd'];exact (mem_filter.mp (mem_filter.mp hn).1).2⟩

#print axioms remain_conv
#print axioms connected_rest
#print axioms segment_apply
end PrimeGap37.PreHit
end

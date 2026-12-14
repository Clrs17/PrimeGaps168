import Target168RoughChoice

/-! target168_rough_threshold.md §4. One fixed detection position and one
    integer in the short window. The coefficients are the actual masked rows. -/
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace PrimeGap37.RoughChoice
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (shift Pscale)
open RoughHilbert (pair)
open RoughPrice (boundB)
open RoughThreshold (weight width active)
open GateAuditSel (U V terminal row)
open GateAuditCRT (layers retainedJ)
open GateAuditFrozen (fixed H)
open GateAuditWindow (short)
open RoughWitness (trial)
open RoughCompare (test passed)
variable {x w n b j k : ℕ} {i : Owner}

def B (i : Owner) (j x w n : ℕ) := row trial i j x w n
def combined (i : Owner) (t x w n : ℕ) :=
  ∑ j ∈ layers, B i j x w n • leg j t x w (n+shift i)

theorem passed_all (i : Owner) (x w n : ℕ) :
    (∑ j ∈ layers, B i j x w n) = passed x w (i,n) :=
  GateAuditWindow.passed_decomp i x w n

theorem under (j : ℕ) : j ∈ layers ↔ j ≤ 29140 :=
  mem_range.trans Nat.lt_succ_iff

theorem gain_low (hj : j ≤ 26248) : gain j = RoughPrice.inner (10*j) := ite_eq_left hj
theorem gain_high (hj : 26248 < j) : gain j = 0 := ite_eq_right hj.not_ge
theorem gain_range (j : ℕ) : 0 ≤ gain j ∧ gain j ≤ 1 := by
  by_cases h : j ≤ 26248
  · rw [gain_low h]
    exact ⟨(RoughPrice.inner_range _).1.le,(RoughPrice.inner_range _).2⟩
  rw [gain_high (not_le.mp h)]
  exact ⟨le_rfl,zero_le_one⟩

theorem test_all (i : Owner) (x w n : ℕ) :
    (∑ j ∈ layers, gain j * B i j x w n) = test x w (i,n) := by
  rw [GateAuditWindow.test_decomp]
  suffices he : (∑ j ∈ range 26249, gain j * B i j x w n) =
      ∑ j ∈ layers, gain j * B i j x w n by
    rw [←he]
    exact sum_congr rfl fun j hj => by rw [gain_low (Nat.le_of_lt_succ (mem_range.mp hj))]; rfl
  refine sum_subset (range_mono (by decide : 26249 ≤ 29141)) fun j _ hn => ?_
  have hj : 26248 < j := not_le.mp fun h => hn (mem_range.mpr (Nat.lt_succ_of_le h))
  rw [gain_high hj,zero_mul]

theorem atom_score (i : Owner) (x w n : ℕ) :
    (∑ j ∈ layers, ∑ k ∈ layers, B i j x w n * B i k x w n *
      (pi (n+shift i) * (gain j + gain k - gain j * gain k))) =
    pi (n+shift i) * (2*test x w (i,n) * passed x w (i,n) - (test x w (i,n))^2) := by
  rw [←test_all,←passed_all]
  let f := fun j => B i j x w n
  have he (j k : ℕ) : f j * f k *
      (pi (n+shift i) * (gain j + gain k - gain j * gain k)) =
      pi (n+shift i) * ((gain j*f j)*f k + f j*(gain k*f k) - (gain j*f j)*(gain k*f k)) :=
    by ring
  change (∑ j ∈ layers, ∑ k ∈ layers, f j * f k *
    (pi (n+shift i) * (gain j + gain k - gain j * gain k))) = _
  simp only [he,←mul_sum,sum_sub_distrib,sum_add_distrib,←sum_mul]
  unfold f
  ring

theorem control_score (i : Owner) (x w n : ℕ) :
    (∑ j ∈ layers, ∑ k ∈ layers, B i j x w n * B i k x w n *
        (gain j * gain k * pi (n+shift i))) =
      pi (n+shift i) * (test x w (i,n))^2 := by
  rw [←test_all,sq]
  have he (j k : ℕ) : B i j x w n * B i k x w n *
      (gain j * gain k * pi (n+shift i)) = pi (n+shift i) *
        ((gain j*B i j x w n)*(gain k*B i k x w n)) := by ring
  simp only [he,←mul_sum,←sum_mul]

theorem pair_sum (s : Finset ℕ) (f g : ℕ → ℝ × ℝ) :
    pair (∑ j ∈ s, f j) (∑ k ∈ s, g k) =
      ∑ j ∈ s, ∑ k ∈ s, pair (f j) (g k) := by
  unfold pair
  rw [Prod.fst_sum,Prod.fst_sum,Prod.snd_sum,Prod.snd_sum,sum_mul,sum_mul]
  simp only [mul_sum,sum_add_distrib]

theorem energy (i : Owner) (t x w n : ℕ) :
    0 ≤ ∑ j ∈ layers, ∑ k ∈ layers, B i j x w n * B i k x w n *
      pair (leg j t x w (n+shift i)) (leg k t x w (n+shift i)) := by
  have hh : 0 ≤ pair (combined i t x w n) (combined i t x w n) :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  simp only [combined,pair_sum,pair_smul] at hh
  exact hh

theorem single_lower (i : Owner) (x w n : ℕ) :
    (∑ j ∈ layers, ∑ k ∈ layers,
      B i j x w n * B i k x w n * benefit j k x w (n+shift i)) ≤
    pi (n+shift i) * (2*test x w (i,n) * passed x w (i,n) - (test x w (i,n))^2) := by
  unfold benefit
  simp only [mul_sub (_:ℝ) (pi _ * _) (_ / width),sum_sub_distrib]
  rw [←atom_score]
  apply sub_le_self
  simp only [←mul_div_assoc,←sum_div]
  apply div_nonneg _ RoughThreshold.width_pos.le
  simp only [mul_sum]
  simp_rw [sum_comm (s:=layers) (t:=active)]
  exact sum_nonneg fun t _ => energy i t x w n

#print axioms passed_all
#print axioms under
#print axioms gain_low
#print axioms gain_high
#print axioms gain_range
#print axioms test_all
#print axioms atom_score
#print axioms control_score
#print axioms pair_sum
#print axioms energy
#print axioms single_lower
end PrimeGap37.RoughChoice
end

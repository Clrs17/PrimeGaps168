import Target168PreThreeFree
import Target168PreUXScale
/-! Tricolour first crossings, last_solution §§1,5. The scalar
coefficient at 1 selects the unmodified stopping identity of UX.
The whole remaining colour is retained on its original side. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreHit
open PreUX PreThree SwitchStopping
open ExtQ (factorProduct)
set_option maxHeartbeats 1600000
variable {x w d p m R : ℕ} {a l J B Z : ℝ}

def start (n : ℕ) : ℝ := if n = 1 then 1 else 0

theorem start_bound (d : ℕ) : |start d| ≤ 1 := by
  unfold start
  split <;> norm_num

theorem start_conv (A : ℕ → ℝ) (hw : 0 < w) : conv start A w = A w := by
  rw [conv,sum_eq_single_of_mem 1 (Nat.mem_divisors.mpr ⟨one_dvd _, hw.ne'⟩)]
  · simp [start]
  exact fun d _ hd => by simp [start,hd]

theorem start_free (hw : 0 < w) (x : ℕ) (a l J : ℝ) :
    conv (freeCoeff start ((x:ℝ)^l) ((x:ℝ)^a/J)) (fun _ => 1) w =
      unhit x a l J w := by
  let Z := (x:ℝ)^l
  let B := (x:ℝ)^a/J
  have h := reassemble (smallPrimes Z).powerset factorProduct (freeHead start B)
    (fun _ => 1) (fun _ hs => free_pos hs) w
  refine h.symm.trans ?_
  rw [sum_eq_single_of_mem 1 (Nat.mem_divisors.mpr ⟨one_dvd _, hw.ne'⟩)]
  · rw [unhit,freeSum,Int.cast_sum,Nat.div_one]
    refine sum_congr rfl fun D hD => ?_
    have hp : ∀ p ∈ D, p.Prime :=
      fun p hp => (mem_smallPrimes.mp (mem_powerset.mp hD hp)).1
    rw [freeTerm_eq_moebius _ _ _ _ hp]
    simp only [freeHead,start,one_mul,ite_true,mul_one,factorProduct,Int.cast_ite,Int.cast_zero,B]
    split_ifs <;> first | rfl | tauto
  intro d _ hd
  exact sum_eq_zero fun D _ => by simp [freeHead,start,hd]

theorem start_all (hw : 0 < w) (hx : 1 < x) (hj : 0 < J) (hj' : J < (x:ℝ)^a) :
    stopped start ((x:ℝ)^l) ((x:ℝ)^a/J) w =
      crossed x a l J w + unhit x a l J w := by
  have hb : ∀ d, start d ≠ 0 → (d:ℝ) < (x:ℝ)^a/J := by
    intro d hd
    have h : d = 1 := Classical.byContradiction fun h => hd (ite_eq_right h)
    rw [h,Nat.cast_one]
    exact (one_lt_div hj).mpr hj'
  rw [← frozen_phi hx hw hj hj',stopped,← collect start hb w,← quotient_conv start x hx l w]
  exact start_conv _ hw

def hit (x R : ℕ) (a l J : ℝ) (w : ℕ) : ℝ :=
  ∑ b ∈ cells ((x:ℝ)^l) R, conv (frozenHead start ((x:ℝ)^l) ((x:ℝ)^a/J) R b)
    (frozenAfter ((x:ℝ)^l) R b) w

theorem hit_error (hw : 0 < w) (hx : 1 < x) (hj : 0 < J) (hj' : J < (x:ℝ)^a) :
    |crossed x a l J w - hit x R a l J w| ≤ tau w^3 *
      PreX.exceptional (pairMarks R ((x:ℝ)^l)) w := by
  have h := freeze_cost_point zero_le_one hw (A:=start) (fun d _ => start_bound d)
    ((x:ℝ)^l) ((x:ℝ)^a/J) R
  rw [start_all hw hx hj hj',frozen,start_free hw,add_sub_add_right_eq_sub,mul_one] at h
  exact h

#print axioms start_bound
#print axioms start_conv
#print axioms start_free
#print axioms start_all
#print axioms hit_error
end PrimeGap37.PreHit
end

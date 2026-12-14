import Target168PreUXLetters

/-! Every ordered prime factor run has multiplicity at most s!.
This includes possible repetitions on the extended boxes. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
variable {x R m : ℕ} {l : List ℕ}

theorem run_live (h : rundown x R l m ≠ 0) :
    0 < m ∧ allRough x m ∧ m.primeFactors.card ≤ l.length := by
  induction l generalizing m with
  | nil =>
    have he : m = 1 := Classical.byContradiction fun he => h (by simp [rundown,he])
    simp [he,allRough]
  | cons b bs ih =>
    rw [rundown,attachP,←sum_filter] at h
    obtain ⟨p,hp,hp'⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hn,hr,hl⟩ := ih hp'
    obtain ⟨hp,hp1⟩ := mem_filter.mp hp
    have hmul := Nat.div_mul_cancel hd
    have he : m.primeFactors = insert p (m/p).primeFactors := by
      calc
        _ = (m/p*p).primeFactors := congrArg Nat.primeFactors hmul.symm
        _ = _ := by rw [Nat.primeFactors_mul hn.ne' hp1.ne_zero,hp1.primeFactors,union_singleton]
    refine ⟨hmul ▸ Nat.mul_pos hn hp1.pos,?_,?_⟩
    · intro q hq
      rw [he,mem_insert] at hq
      rcases hq with rfl|hq
      · exact (mem_filter.mp hp).2
      exact hr q hq
    rw [he,List.length_cons]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ hl)

theorem run_bound (x R : ℕ) (l : List ℕ) (m : ℕ) :
    |rundown x R l m| ≤ (Nat.factorial l.length:ℝ) := by
  induction l generalizing m with
  | nil => simp only [rundown]; split <;> norm_num
  | cons b bs ih =>
    by_cases h : rundown x R (b::bs) m = 0
    · rw [h,abs_zero]; positivity
    obtain ⟨hm,_,hc⟩ := run_live h
    have hsub : ((letters x R b).filter fun p => p ∣ m) ⊆ m.primeFactors := by
      intro p hp
      obtain ⟨hp,hd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2,hd,hm.ne'⟩
    rw [rundown,attachP,←sum_filter,List.length_cons,Nat.factorial_succ,Nat.cast_mul]
    refine (bound_by_card _ _ (fun p _ => ih (m/p))).trans ?_
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hsub).trans hc))
      (Nat.cast_nonneg _)

def normRun (x R : ℕ) (l : List ℕ) (n : ℕ) :=
  rundown x R l n / (Nat.factorial l.length:ℝ)
def normTail (x R : ℕ) (l : List ℕ) (n : ℕ) :=
  rundown x R l n / (Nat.factorial (l.length+1):ℝ)

theorem norm_split (x R b : ℕ) (l : List ℕ) :
    normRun x R (b::l) = attachP (letters x R b) (normTail x R l) := by
  funext m
  rw [normRun,rundown,List.length_cons,attachP,attachP,Finset.sum_div]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p ∣ m <;> simp [hp,normTail]

theorem norm_run (x R : ℕ) (l : List ℕ) (n : ℕ) : |normRun x R l n| ≤ 1 := by
  rw [normRun,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) l.length.factorial),div_le_one
    (by exact_mod_cast Nat.factorial_pos _ : (0:ℝ) < Nat.factorial l.length)]
  exact run_bound _ _ _ _

theorem norm_tail (x R : ℕ) (l : List ℕ) (n : ℕ) : |normTail x R l n| ≤ 1 := by
  rw [normTail,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (l.length+1).factorial),div_le_one
    (by exact_mod_cast Nat.factorial_pos _ : (0:ℝ) < Nat.factorial (l.length+1))]
  exact (run_bound x R l n).trans (Nat.cast_le.mpr
    (by rw [Nat.factorial_succ]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

#print axioms run_live
#print axioms run_bound
#print axioms norm_split
#print axioms norm_run
#print axioms norm_tail
end PrimeGap37.PreUX

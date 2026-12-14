import Target168PreUXMiddleKeys
import Target168PreUXMiddleGuard

/-! Uniform bound for the mass of ALL middle keys together.
It applies on the full product extension, before removing the
end bands and repeated large primes. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open GateAuditCenter (Test)
open Helmert.Box (Owner)
variable {x R m n d j k : ℕ} {T : Test} {i : Owner}

theorem run_pos (x R : ℕ) (l : List ℕ) (m : ℕ) : 0 ≤ rundown x R l m := by
  induction l generalizing m with
  | nil => simp only [rundown]; split <;> norm_num
  | cons b bs ih =>
    rw [rundown,attachP,←sum_filter]
    exact sum_nonneg fun _ _ => ih _

theorem slot_pos (x R : ℕ) (s : Slot) (m : ℕ) : 0 ≤ slotValue x R s m := by
  rw [slotValue,axis]
  split
  · exact div_nonneg (run_pos _ _ _ _) (Nat.cast_nonneg _)
  exact le_rfl

theorem words_total (R r : ℕ) (hu : m ≤ 2*x) :
    wordSum x R r m (fun _ => 1) ≤ (Nat.factorial r:ℝ) := by
  induction r generalizing m with
  | zero => by_cases h : m=1 <;> simp [wordSum,words,rundown,h]
  | succ r ih =>
    by_cases hz : wordSum x R (r+1) m (fun _ => 1) = 0
    · rw [hz]; positivity
    obtain ⟨l,hl,hh⟩ := exists_ne_zero_of_sum_ne_zero hz
    rw [mul_one] at hh
    obtain ⟨hm,hr,hc⟩ := run_live hh
    rw [words_len hl] at hc
    rw [word_step R r _ hm hu hr]
    calc
      _ ≤ ∑ _p ∈ m.primeFactors, (Nat.factorial r:ℝ) :=
        sum_le_sum fun p _ => ih ((Nat.div_le_self m p).trans hu)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,Nat.factorial_succ,Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg _)

theorem total_bound (R : ℕ) (hu : m ≤ 2*x) : wordMass x R m ≤ 12 := by
  calc
    _ ≤ ∑ _r ∈ range 12, (1:ℝ) := sum_le_sum fun r _ => by
      rw [div_le_one (by exact_mod_cast Nat.factorial_pos r : (0:ℝ) < Nat.factorial r)]
      exact words_total R r hu
    _ = _ := by simp

def kernelWeight (x R m d : ℕ) (s : MiddleKey) :=
  slotValue x R s.1 d * slotValue x R s.2 (m/d)

theorem kw_pos (x R m d : ℕ) (s : MiddleKey) : 0 ≤ kernelWeight x R m d s :=
  mul_nonneg (slot_pos _ _ _ _) (slot_pos _ _ _ _)

theorem kw_total (R : ℕ) (hu : m ≤ 2*x) (hd : d ∈ m.divisors) :
    ∑ s ∈ wholeKeys x R, kernelWeight x R m d s ≤ 144 := by
  have hm := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
  have h1 := (Nat.le_of_dvd hm (Nat.mem_divisors.mp hd).1).trans hu
  have h2 := (Nat.div_le_self m d).trans hu
  have he : m/d ∈ Icc 1 (2*x) := mem_Icc.mpr
    ⟨Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1) hm,h2⟩
  have h0 : 0 ≤ wordMass x R (m/d) := by
    rw [←slots_mass R he]
    exact sum_nonneg fun s _ => slot_pos _ _ _ _
  unfold kernelWeight
  rw [whole_mass R hm hu hd]
  exact (mul_le_mul (total_bound R h1) (total_bound R h2) h0 (by norm_num)).trans_eq
    (by norm_num)

theorem kw_rough {s : MiddleKey} (hd : d ∈ m.divisors) (h : kernelWeight x R m d s ≠ 0) :
    allRough x m := by
  have h' (s : Slot) (n : ℕ) (hn : slotValue x R s n ≠ 0) : allRough x n :=
    (run_live (m:=n) (l:=s.1.2) (x:=x) (R:=R)
      (fun hh => (slot_mem hn).2 (by rw [normRun,hh,zero_div]))).2.1
  unfold kernelWeight at h
  intro p hp
  rw [←complement_set hd,mem_union] at hp
  exact hp.elim (fun h1 => h' _ _ (left_ne_zero_of_mul h) _ h1)
    (fun h1 => h' _ _ (right_ne_zero_of_mul h) _ h1)

theorem midCoeff_bound (hl : ExtY.Legal T j k) (i : Owner) :
    ∀ᶠ x : ℕ in atTop, ∀ R s, |midCoeff T i x R s| ≤ 2*middleCap T := by
  filter_upwards [entry_cap hl,eventually_ge_atTop 168] with x he hx
  intro R s
  rw [midCoeff]
  split
  next h =>
    obtain ⟨hm,hs,hd,_⟩ := h.choose_spec.choose_spec
    exact he _ hs (window_bounds hm hx).2 _ hd
  have h : SameFaces x 0 (Function.Embedding.refl ℕ) ∅ := by
    refine ⟨le_rfl,by simp,by simp,?_,?_⟩ <;> intro D hD y hy <;> simp
  rw [abs_zero]
  exact mul_nonneg (by norm_num) (h.middle_near hl).nonneg

#print axioms words_total
#print axioms total_bound
#print axioms kw_total
#print axioms kw_rough
#print axioms midCoeff_bound
end PrimeGap37.PreUX

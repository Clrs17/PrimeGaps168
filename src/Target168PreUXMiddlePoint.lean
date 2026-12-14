import Target168PreUXMiddleMass

/-! Control a whole family before paying any exceptional set.
No multiplication by the number of ordered label boxes. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open GateAuditCenter (Test)
open Helmert.Box (Owner)
variable {x R m n d j k : ℕ} {T : Test} {i : Owner}

theorem slots_cap (x R n : ℕ) : ∑ s ∈ slots x R, slotValue x R s n ≤ 12 := by
  by_cases hn : n ∈ Icc 1 (2*x)
  · rw [slots_mass R hn]
    exact total_bound R (mem_Icc.mp hn).2
  simp [slotValue,axis,slab,hn]

theorem kw_all (x R m d : ℕ) :
    ∑ s ∈ wholeKeys x R, kernelWeight x R m d s ≤ 144 := by
  rw [wholeKeys,sum_product]
  simp only [kernelWeight,←mul_sum,←sum_mul]
  exact (mul_le_mul (slots_cap _ _ _) (slots_cap _ _ _)
    (sum_nonneg fun _ _ => slot_pos _ _ _ _) (by norm_num)).trans_eq (by norm_num)

theorem mid_flat (T : Test) (i : Owner) (x R m : ℕ) :
    midGroup T i x R m =
      ∑ d ∈ m.divisors, ∑ s ∈ wholeKeys x R, kernelWeight x R m d s * midCoeff T i x R s := by
  rw [midGroup]
  simp only [cellValue,conv,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [liveKeys,sum_filter]
  refine sum_congr rfl fun s hs => ?_
  split
  · exact mul_comm _ _
  next hn => simp [midCoeff,hn]

theorem mid_weighted (T : Test) (i : Owner) (x R m : ℕ) (hx : m ≤ 2*x) (F : ℕ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (hC : ∀ d ∈ m.divisors, ∀ s ∈ wholeKeys x R, kernelWeight x R m d s ≠ 0 →
       |F d - midCoeff T i x R s| ≤ C) :
    |(∑ d ∈ m.divisors, wordMass x R d * wordMass x R (m/d) * F d) - midGroup T i x R m|
      ≤ tau m * (144*C) := by
  by_cases hm : m=0
  · simp [hm,mid_flat,tau]
  have hu : ∀ d ∈ m.divisors,
      wordMass x R d * wordMass x R (m/d) * F d =
        ∑ s ∈ wholeKeys x R, kernelWeight x R m d s * F d := by
    intro d hd
    rw [←whole_mass R (Nat.pos_of_ne_zero hm) hx hd,sum_mul]
    rfl
  rw [sum_congr rfl hu,mid_flat,←sum_sub_distrib]
  refine bound_by_card _ _ fun d hd => ?_
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (kw_all x R m d) hc)
  rw [sum_mul]
  refine sum_le_sum fun s hs => ?_
  rw [←mul_sub,abs_mul,abs_of_nonneg (kw_pos _ _ _ _ _)]
  by_cases he : kernelWeight x R m d s = 0
  · rw [he,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (hC d hd s hs he) (kw_pos _ _ _ _ _)

theorem mid_group_bound (hl : ExtY.Legal T j k) (i : Owner) :
    ∀ᶠ x : ℕ in atTop, ∀ R m, |midGroup T i x R m| ≤ tau m*(144*(2*middleCap T)) := by
  filter_upwards [midCoeff_bound hl i] with x hh
  intro R m
  have hc : 0 ≤ 2*middleCap T :=
    (abs_nonneg _).trans (hh R ((⟨0,[]⟩,0),(⟨0,[]⟩,0)))
  rw [mid_flat]
  refine bound_by_card _ _ fun d hd => ?_
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (kw_all x R m d) hc)
  rw [sum_mul]
  refine sum_le_sum fun s hs => ?_
  rw [abs_mul,abs_of_nonneg (kw_pos _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (hh R s) (kw_pos _ _ _ _ _)

def midSource (T : Test) (x m : ℕ) :=
  ∑ d ∈ m.divisors, middleEntry T x d (m/d)

def midError (T : Test) (i : Owner) (x R m : ℕ) :=
  if Squarefree m then midSource T x m - midGroup T i x R m else 0

theorem mid_diff (hl : ExtY.Legal T j k) (i : Owner) :
    ∀ᶠ x : ℕ in atTop, ∀ R : ℕ, 44 ≤ R → ∀ m ∈ ExtY.interval i x,
      |midError T i x R m| ≤ tau m*(144*(2*middleCap T*
        (if onGate x R m then 2 else 2/(R:ℝ)))) := by
  filter_upwards [middle_multiplicity hl i,compare_middle hl,entry_cap hl,midCoeff_bound hl i,
    eventually_ge_atTop 168] with x hmu hcmp hcap hcoeff hx
  intro R hR m hm
  have hM : 0 ≤ 2*middleCap T :=
    (abs_nonneg _).trans (hcoeff R ((⟨0,[]⟩,0),(⟨0,[]⟩,0)))
  have hu := (window_bounds hm hx).2
  have hC : 0 ≤ 2*middleCap T*(if onGate x R m then 2 else 2/(R:ℝ)) := by
    exact mul_nonneg hM (by split <;> positivity)
  rw [midError]
  split
  next hs =>
    have he : midSource T x m =
        ∑ d ∈ m.divisors, wordMass x R d * wordMass x R (m/d) * middleEntry T x d (m/d) :=
      (sum_congr rfl (hmu m hm hs R)).symm
    rw [he]
    refine mid_weighted T i x R m hu (fun d => middleEntry T x d (m/d)) _ hC ?_
    intro d hd s hs' hw
    by_cases hg : onGate x R m
    · rw [ite_eq_left hg,mul_two]
      exact (abs_sub _ _).trans (add_le_add (hcap _ hs hu _ hd) (hcoeff _ _))
    rw [ite_eq_right hg]
    have h1 := left_ne_zero_of_mul (show slotValue x R s.1 d * slotValue x R s.2 (m/d) ≠ 0 from hw)
    have h2 := right_ne_zero_of_mul (show slotValue x R s.1 d * slotValue x R s.2 (m/d) ≠ 0 from hw)
    by_cases hwit : ∃ n g, LiveMiddle T i x R s n g
    · obtain ⟨n,g,⟨hn,ht,hg',h3,h4,_⟩,he'⟩ := live_witness (mem_filter.mpr
        ⟨hs',hwit⟩ : s ∈ liveKeys T i x R)
      rw [he']
      exact (hcmp R hR _ _ m n d g hs ht hu (window_bounds hn hx).2 hd hg'
        (slot_mem h1).2 (slot_mem h3).2 (slot_mem h2).2 (slot_mem h4).2 hg).diff
    have hz : middleEntry T x d (m/d) = 0 := Classical.byContradiction
      fun hh => hwit ⟨m,d,hm,hs,hd,h1,h2,hh⟩
    rw [hz,midCoeff,dite_eq_right hwit,sub_zero,abs_zero]
    exact mul_nonneg hM (by positivity)
  rw [abs_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hC)

#print axioms kw_all
#print axioms mid_flat
#print axioms mid_weighted
#print axioms mid_group_bound
#print axioms mid_diff
end PrimeGap37.PreUX

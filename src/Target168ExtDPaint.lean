-- Package D private aggregate `Target168ExtDPaint`. Assembled from formal/ drafts by assemble.ps1;
-- aggregation order and dependencies follow .tools/target168-gateaudit-band/replayPaint.ps1.
import Target168ExtDDown
section


/-! research/dhl37/target168_gateaudit_price.md §18. The high_6
ordered three-colour count on the literal nested powersets is invariant
under the two coordinate transpositions. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtD
open PrimeGap37.GateAuditSpectrum
export PrimeGap37.GateAuditSpectrum (Flag)
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open RoughLabel (a u lam zeta edge coeff alphaBeta A)
open GateAuditOrdinary (Arm radius)
open GateAuditCenter (Test label)
open GateAuditSel (kernels model)


abbrev Paint (n : ℕ) := SetN n → SetN n → SetN n → ℤ
def painted (f : Paint n) :=
  ∑ U ∈ (univ : SetN n).powerset, ∑ V ∈ (univ \ U).powerset, f U V ((univ \ U) \ V)

theorem paint_extension (f : Paint n) :
    painted f = ∑ U ∈ (univ : SetN n).powerset, ∑ V ∈ (univ : SetN n).powerset,
      if Disjoint U V then f U V ((univ \ U) \ V) else 0 := by
  unfold painted
  apply sum_congr rfl
  intro U _
  have he : (univ \ U).powerset =
      (univ : SetN n).powerset.filter (fun V => Disjoint U V) := by
    ext V
    simp only [mem_powerset,mem_filter,subset_univ,true_and,Finset.disjoint_left]
    constructor
    · intro h i hi hv
      exact (mem_sdiff.mp (h hv)).2 hi
    intro h i hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun hu => h hu hi⟩
  rw [he,sum_filter]

theorem paint_swap (f : Paint n) : painted f = painted (fun U V W => f V U W) := by
  rw [paint_extension,paint_extension,sum_comm]
  apply sum_congr rfl
  intro U _
  apply sum_congr rfl
  intro V _
  have he : (univ \ U) \ V = (univ \ V) \ U := by
    ext i
    simp [and_comm]
  rw [he]
  by_cases h : Disjoint U V
  · rw [ite_eq_left h,ite_eq_left (disjoint_comm.mp h)]
  · rw [ite_eq_right h,ite_eq_right (mt disjoint_comm.mp h)]

theorem paint_flip (f : Paint n) : painted f = painted (fun U V W => f U W V) := by
  unfold painted
  refine sum_congr rfl fun U _ => ?_
  set D := univ \ U
  apply sum_bij (fun V _ => D \ V)
  · exact fun _ _ => mem_powerset.mpr sdiff_subset
  · intro V hV W hW he
    calc
      V = D \ (D \ V) := (Finset.sdiff_sdiff_eq_self (mem_powerset.mp hV)).symm
      _ = D \ (D \ W) := by rw [he]
      _ = W := Finset.sdiff_sdiff_eq_self (mem_powerset.mp hW)
  · intro V hV
    exact ⟨D \ V,mem_powerset.mpr sdiff_subset,Finset.sdiff_sdiff_eq_self (mem_powerset.mp hV)⟩
  intro V hV
  rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hV)]

theorem paint_cycle (f : Paint n) : painted f = painted (fun U V W => f W U V) :=
  (paint_swap f).trans (paint_flip (fun U V W => f V U W))

theorem paint_sum_three (f : Paint n) :
    painted (fun U V W => f U V W + f V U W + f W U V) = 3 * painted f := by
  have he : painted (fun U V W => f U V W + f V U W + f W U V) =
      painted f + painted (fun U V W => f V U W) + painted (fun U V W => f W U V) := by
    simp only [painted,sum_add_distrib]
  rw [he,←paint_swap f,←paint_cycle f]
  ring

theorem partition_total {z : cube n} (ht : ∑ i, z i = 1)
    {U V : SetN n} (hv : V ⊆ univ \ U) :
    total z U + total z V + total z ((univ \ U) \ V) = 1 := by
  have hu : total z U + total z (univ \ U) = 1 := total_compl ht U
  have he : total z ((univ \ U) \ V) + total z V = total z (univ \ U) :=
    sum_sdiff hv
  linarith

#print axioms paint_extension
#print axioms paint_swap
#print axioms paint_flip
#print axioms paint_cycle
#print axioms paint_sum_three
#print axioms partition_total
end
end PrimeGap37.ExtD
end
section


/-! research/dhl37/target168_gateaudit_price.md §18. The original
cut has a strict two-singleton gap in all nine nonzero R rows. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtD
open PrimeGap37.GateAuditSpectrum
export PrimeGap37.GateAuditSpectrum (Flag)
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open RoughLabel (a u lam zeta edge coeff alphaBeta A)
open GateAuditOrdinary (Arm radius)
open GateAuditCenter (Test label)
open GateAuditSel (kernels model)


variable {k : ℕ} {z : cube n} {M : Mask n} {K : Flag n}

def fullTag (M : Mask n) (D : SetN n) := D.Nonempty ∧ M D = true
def taggedColour (M : Mask n) (K : Flag n) (U V W : SetN n) : ℤ :=
  if flagged K U then
    if fullTag M U ∧ fullTag M V ∧ fullTag M W then 1 else 0
  else 0

set_option maxHeartbeats 1200000 in
theorem cut_gap (hl : 6 ≤ k) (hk : k ≤ 14) :
    2*edge k + a k ≤ 1-0.003750 := by
  interval_cases k <;> norm_num [edge,lam,a,u,RoughSchedule.read,RoughSchedule.grid]

theorem one_tagged (hl : 6 ≤ k) (hk : k ≤ 14)
    (hm : fits k z M) (hs : support k z) (hc : readsCut k z K)
    {U V W : SetN n} (hu : fullTag M U) (hv : fullTag M V) (hw : fullTag M W)
    (ht : total z U + total z V + total z W = 1) :
    flagged K U = true → flagged K V ≠ true := by
  intro hU hV
  have h₁ := (cut_singleton hl hk hs hc hu.1).mpr hU
  have h₂ := (cut_singleton hl hk hs hc hv.1).mpr hV
  have h₃ := (hm W).mpr hw.2
  unfold small at h₃
  linarith only [ht,h₁,h₂,h₃,cut_gap hl hk]

theorem tag_unit (hk : k ≤ 14) (U V W : SetN n) :
    unitR k M K U V W =
      if fullTag M U ∧ fullTag M V ∧ fullTag M W then
        (if flagged K U = true ∨ flagged K V = true ∨ flagged K W = true then 1 else 0)
      else 0 := by
  rw [unitR,ite_eq_left hk]
  have he : (U.Nonempty ∧ V.Nonempty ∧ W.Nonempty ∧ M U = true ∧ M V = true ∧ M W = true ∧
      (flagged K U = true ∨ flagged K V = true ∨ flagged K W = true)) ↔
    (fullTag M U ∧ fullTag M V ∧ fullTag M W) ∧
      (flagged K U = true ∨ flagged K V = true ∨ flagged K W = true) := by
    unfold fullTag
    tauto
  simp only [he]
  by_cases h : fullTag M U ∧ fullTag M V ∧ fullTag M W <;> simp [h]

theorem tagged_sum (hl : 6 ≤ k) (hk : k ≤ 14) (hm : fits k z M)
    (hs : support k z) (hc : readsCut k z K)
    (U V W : SetN n) (ht : total z U + total z V + total z W = 1) :
    unitR k M K U V W =
      taggedColour M K U V W + taggedColour M K V U W + taggedColour M K W U V := by
  rw [tag_unit hk]
  by_cases hu : fullTag M U
  · by_cases hv : fullTag M V
    · by_cases hw : fullTag M W
      · have h₁ := one_tagged hl hk hm hs hc hu hv hw ht
        have h₂ := one_tagged hl hk hm hs hc hu hw hv (by linarith only [ht])
        have h₃ := one_tagged hl hk hm hs hc hv hw hu (by linarith only [ht])
        by_cases hU : flagged K U = true
        · simp [taggedColour,hu,hv,hw,hU,h₁ hU,h₂ hU]
        by_cases hV : flagged K V = true
        · simp [taggedColour,hu,hv,hw,hU,hV,h₃ hV]
        simp [taggedColour,hu,hv,hw,hU,hV]
      simp [taggedColour,hw]
    simp [taggedColour,hv]
  simp [taggedColour,hu]

theorem highR_first (hl : 6 ≤ k) (hk : k ≤ 14) (hm : fits k z M)
    (hs : support k z) (hc : readsCut k z K) (ht : ∑ i, z i = 1) :
    highR k M K = 3 * painted (taggedColour M K) := by
  rw [←paint_sum_three]
  exact sum_congr rfl (fun U _ => sum_congr rfl fun V hv =>
    tagged_sum hl hk hm hs hc U V _ (partition_total ht (mem_powerset.mp hv)))

#print axioms cut_gap
#print axioms one_tagged
#print axioms tag_unit
#print axioms tagged_sum
#print axioms highR_first
end
end PrimeGap37.ExtD
end
section


/-! research/dhl37/target168_gateaudit_price.md §18. Summation on
the complementary pair uses the fact that every singleton is small and
the small family is downward closed under deletion. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtD
open PrimeGap37.GateAuditSpectrum
export PrimeGap37.GateAuditSpectrum (Flag)
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open RoughLabel (a u lam zeta edge coeff alphaBeta A)
open GateAuditOrdinary (Arm radius)
open GateAuditCenter (Test label)
open GateAuditSel (kernels model)


variable {k : ℕ} {z : cube n} {M : Mask n} {K : Flag n}
def countM (M : Mask n) (D : SetN n) : ℤ := if M D then 1 else 0
def scoreM (M : Mask n) (i : Fin n) (D : SetN n) : ℤ :=
  if i ∈ D then -countM M D else countM M D
def balance (M : Mask n) (i : Fin n) := ∑ D ∈ (univ : SetN n).powerset, scoreM M i D

theorem mask_compl (hk : k < 18) (hm : fits k z M) (hs : support k z)
    (ht : ∑ i, z i = 1) (D : SetN n) : M Dᶜ = true ↔ M D ≠ true := by
  constructor
  · intro h1 h2
    exact ((small_compl hk ht hs D).mp ((hm D).mpr h2)) ((hm Dᶜ).mpr h1)
  · intro h1
    by_contra h2
    exact absurd ((hm D).mp ((small_compl hk ht hs D).mpr (fun h => h2 ((hm Dᶜ).mp h)))) h1

theorem mask_mono (hk : k < 18) (hm : fits k z M) (hs : support k z)
    {D E : SetN n} (hd : D ⊆ E) (he : M E = true) : M D = true :=
  (hm D).mp (lt_of_le_of_lt (total_mono hk hs hd) ((hm E).mpr he))

theorem basic_tag (hk : k < 18) (hm : fits k z M) (hs : support k z)
    (ht : ∑ i, z i = 1) (i : Fin n) (hi : M {i} = true)
    {D : SetN n} (hd : D ⊆ univ \ {i}) :
    fullTag M {i} ∧ fullTag M D ∧ fullTag M ((univ \ {i}) \ D) ↔
      M D = true ∧ M (insert i D) ≠ true := by
  have he : ((univ \ {i}) \ D) = (insert i D)ᶜ := by
    ext j
    simp
  rw [he]
  constructor
  · exact fun h => ⟨h.2.1.2,(mask_compl hk hm hs ht _).mp h.2.2.2⟩
  rintro ⟨hD,hI⟩
  have hne : D.Nonempty := by
    by_contra he'
    rw [not_nonempty_iff_eq_empty.mp he'] at hI
    exact hI hi
  refine ⟨⟨singleton_nonempty _,hi⟩,⟨hne,hD⟩,?_,(mask_compl hk hm hs ht _).mpr hI⟩
  by_contra hf
  have he' : ({i} : SetN n)ᶜ = D := by
    ext j
    rw [mem_compl,mem_singleton]
    constructor
    · intro hj
      have h : j ∈ insert i D := by
        by_contra h'
        exact hf ⟨j,mem_compl.mpr h'⟩
      exact (mem_insert.mp h).resolve_left hj
    exact fun hj => (mem_singleton.not.mp (mem_sdiff.mp (hd hj)).2)
  have hnot := (mask_compl hk hm hs ht {i}).mp (by rw [he']; exact hD)
  exact hnot hi

theorem basic_count (hk : k < 18) (hm : fits k z M) (hs : support k z)
    (ht : ∑ i, z i = 1) (i : Fin n) (hi : M {i} = true)
    (hK : K i = true) {D : SetN n} (hd : D ⊆ univ \ {i}) :
    taggedColour M K {i} D ((univ \ {i}) \ D) = scoreM M i D + scoreM M i (insert i D) := by
  have hflag : flagged K {i} = true := by simp [flagged,hK]
  have hn : i ∉ D := fun h => (mem_sdiff.mp (hd h)).2 (mem_singleton_self _)
  rw [taggedColour,ite_eq_left hflag]
  simp only [basic_tag hk hm hs ht i hi hd]
  rw [scoreM,scoreM,ite_eq_right hn,ite_eq_left (mem_insert_self _ _)]
  by_cases hI : M (insert i D) = true
  · have hD : M D = true := mask_mono hk hm hs (subset_insert _ _) hI
    simp [countM,hI,hD]
  simp [countM,hI]

theorem basic_sum (hk : k < 18) (hm : fits k z M) (hs : support k z)
    (ht : ∑ i, z i = 1) (i : Fin n) (hi : M {i} = true)
    (hK : K i = true) :
    (∑ D ∈ (univ \ {i}).powerset, taggedColour M K {i} D ((univ \ {i}) \ D)) =
      balance M i := by
  let E : SetN n := univ \ {i}
  have he : insert i E = univ := by
    ext j
    by_cases h : j = i <;> simp [E,h]
  have hn : i ∉ E := by simp [E]
  have ht' : balance M i = ∑ D ∈ E.powerset, (scoreM M i D + scoreM M i (insert i D)) := by
    unfold balance
    rw [←he,sum_powerset_insert hn,←sum_add_distrib]
  rw [ht']
  exact sum_congr rfl fun D hd => basic_count hk hm hs ht i hi hK (mem_powerset.mp hd)

#print axioms mask_compl
#print axioms mask_mono
#print axioms basic_tag
#print axioms basic_count
#print axioms basic_sum
end
end PrimeGap37.ExtD
end
section


/-! research/dhl37/target168_gateaudit_price.md §18. The complete
three-colour count is three times the summed singleton imbalances.
This is the ordered count, before the original division by six. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtD
open PrimeGap37.GateAuditSpectrum
export PrimeGap37.GateAuditSpectrum (Flag)
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open RoughLabel (a u lam zeta edge coeff alphaBeta A)
open GateAuditOrdinary (Arm radius)
open GateAuditCenter (Test label)
open GateAuditSel (kernels model)


variable {k : ℕ} {z : cube n} {M : Mask n} {K : Flag n}

def markedBalance (M : Mask n) (K : Flag n) : ℤ :=
  ∑ i, if K i then balance M i else 0

theorem flagged_mem (K : Flag n) (D : SetN n) :
    flagged K D = true ↔ ∃ i, K i = true ∧ D = {i} := by
  simp only [flagged,decide_eq_true_eq]
  constructor
  · rintro ⟨h,h'⟩
    obtain ⟨i,rfl⟩ := card_eq_one.mp h
    exact ⟨i,by simpa using h',rfl⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨card_singleton _,i,mem_singleton_self _,hi⟩

theorem paint_first_balance (hk : k < 18) (hm : fits k z M) (hs : support k z)
    (ht : ∑ i, z i = 1) (ha : ∀ i, M {i} = true) (K : Flag n) :
    painted (taggedColour M K) = markedBalance M K := by
  let F := fun U : SetN n =>
    ∑ V ∈ (univ \ U).powerset, taggedColour M K U V ((univ \ U) \ V)
  let B := (univ : SetN n).powerset.filter (fun D => flagged K D = true)
  have he : painted (taggedColour M K) = ∑ D ∈ B, F D := by
    symm
    apply sum_subset (filter_subset _ _)
    intro U hu hn
    have h : flagged K U ≠ true := fun h' => hn (mem_filter.mpr ⟨hu,h'⟩)
    simp [F,taggedColour,h]
  rw [he,markedBalance,←sum_filter]
  symm
  apply sum_bij (fun i _ => ({i} : SetN n))
  · intro i hi
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
      (flagged_mem _ _).mpr ⟨i,(mem_filter.mp hi).2,rfl⟩⟩
  · intro i _ j _ hij
    simpa using hij
  · intro U hU
    obtain ⟨i,hi,h⟩ := (flagged_mem _ _).mp (mem_filter.mp hU).2
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,h.symm⟩
  intro i hi
  exact (basic_sum hk hm hs ht i (ha i) (mem_filter.mp hi).2).symm

theorem highR_balance (hl : 6 ≤ k) (hk : k ≤ 14) (hm : fits k z M)
    (hs : support k z) (hc : readsCut k z K) (ht : ∑ i, z i = 1)
    (ha : ∀ i, M {i} = true) :
    highR k M K = 3 * markedBalance M K := by
  rw [highR_first hl hk hm hs hc ht,paint_first_balance (by omega) hm hs ht ha]

theorem highR_actual (hl : 6 ≤ k) (hk : k ≤ 14) (hn : 2 ≤ n)
    {M : Mask (n+1)} {K : Flag (n+1)} {y : cube n} (hy : densityKK k y ≠ 0)
    (hm : fits k (finish y) M) (hc : readsCut k (finish y) K) :
    highR k M K = 3 * markedBalance M K :=
  highR_balance hl hk hm (kk_actual hy).2.2 hc (finish_sum y)
    (fun i => (hm {i}).mp (by rw [small,total,sum_singleton]; exact all_small hy hn i))

#print axioms flagged_mem
#print axioms paint_first_balance
#print axioms highR_balance
#print axioms highR_actual
end
end PrimeGap37.ExtD
end

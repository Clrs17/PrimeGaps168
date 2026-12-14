import Target168RoughValues
import Target168RoughLarge
import Target168GateAuditLabels

/-! target168_rough_inverse.md §2, (2), and target168_rough_colouring.md §3.
Retains the draft's signed decomposition, using the genuine label and both
kernels in the project build. Middle is a two-sided event. -/

open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtP

open RoughInner RoughLabel GateAuditCenter GateAuditLabels

/-- The residual reading after deleting the unique prime above `.6`.
For the prime row this is `remaining 0`, hence one exactly on the empty set. -/
def weight (q : Test) (x : ℕ) (S : Finset ℕ) : ℝ :=
  match q with
  | .single k => RoughLarge.remaining k x S
  | .inner a d => RoughLarge.remaining a x S * RoughLarge.remaining d x S *
      (RoughLarge.residual x S).1
  | .last a => RoughLarge.remaining a x S * (RoughLarge.residual x S).2

/-- Existence of two complementary groups of mass at least `.4`. -/
def middle (x : ℕ) (m : ℕ) : Prop :=
  ∃ U ⊆ m.primeFactors, (0.4:ℝ) ≤ mass x U ∧ 0.4 ≤ mass x (m.primeFactors \ U)

def u1 (q : Test) (x m : ℕ) : ℝ :=
  if mass x (fine x m) < 0.4 then weight q x (fine x m) else 0

def u2 (q : Test) (x m : ℕ) : ℝ :=
  ∑ p ∈ innerMarks x m, (weight q x (insert p (fine x m)) - weight q x (fine x m))

def r3 (q : Test) (x m : ℕ) : ℝ :=
  if (coarse x m).card = 3 ∧
      ∀ p ∈ coarse x m, wt x p + mass x (fine x m) < 0.4 then
    label q x m + 2 * weight q x (fine x m) -
      ∑ p ∈ coarse x m, weight q x (insert p (fine x m))
  else 0

def middleTerm (q : Test) (x m : ℕ) : ℝ :=
  if middle x m then label q x m - u1 q x m - u2 q x m else 0

def SupportedTest : Test → Prop
  | .single k => k = 0
  | .inner a d => a < 18 ∧ d < 18
  | .last a => a < 18

/-- The original squarefree and strict `.089`-rough support. -/
def admissible (x m : ℕ) : Prop :=
  Squarefree m ∧ RoughHilbert.rough (GateAuditOrdinary.cut x .small) m

def zR (q : Test) (x m : ℕ) : ℝ := if admissible x m then label q x m else 0
def u1R (q : Test) (x m : ℕ) : ℝ := if admissible x m then u1 q x m else 0
def u2R (q : Test) (x m : ℕ) : ℝ := if admissible x m then u2 q x m else 0
def r3R (q : Test) (x m : ℕ) : ℝ := if admissible x m then r3 q x m else 0
def middleR (q : Test) (x m : ℕ) : ℝ := if admissible x m then middleTerm q x m else 0

variable {x m p : ℕ}

lemma fine_union_coarse (x : ℕ) (m : ℕ) : fine x m ∪ coarse x m = m.primeFactors := by
  ext q
  simp only [fine,coarse,mem_union,mem_filter,mem_sdiff]
  tauto

lemma coarse_subset (x : ℕ) (m : ℕ) : coarse x m ⊆ m.primeFactors := by
  rw [←fine_union_coarse x m]
  exact subset_union_right

lemma fine_subset (x : ℕ) (m : ℕ) : fine x m ⊆ m.primeFactors := filter_subset _ _

lemma gap_iff_not_middle (hx : 32768 ≤ x) (hs : Squarefree m)
    (hl : x ≤ m) (hu : (m:ℝ) ≤ 2*x) : gap x m ↔ ¬middle x m := by
  have hw := GateAuditLabels.true_window (x:=x) (m:=m) (a:=0.4)
    (by exact_mod_cast hx) hs (by exact_mod_cast hl) hu (by norm_num)
  constructor
  · intro hg hm
    obtain ⟨U,hU,hU4,hU6⟩ := (GateAuditLabels.middle_iff hw.1 hw.2.2).mpr hm
    rcases hg U hU with h | h
    · exact (not_lt.mpr hU4) h
    · linarith
  · intro hn U hU
    by_contra! h
    exact hn ((GateAuditLabels.middle_iff hw.1 hw.2.2).mp ⟨U,hU,h.1,by linarith [h.2]⟩)

lemma two_coarse_of_large (hx : 1 < (x:ℝ)) (hK : (coarse x m).card = 3)
    (hmarks : ∀ p ∈ coarse x m, wt x p + mass x (fine x m) < 0.4)
    {U : Finset ℕ} (hU : U ⊆ m.primeFactors) (hlarge : 0.4 ≤ mass x U) :
    2 ≤ (U ∩ coarse x m).card := by
  by_contra! hc
  have hpos : (coarse x m).Nonempty := card_pos.mp (by omega)
  have hnonneg : ∀ q ∈ m.primeFactors, 0 ≤ wt x q := fun q hq => (wt_pos hx hq).le
  have hsmallT : mass x (fine x m) < 0.4 := by
    obtain ⟨p,hp⟩ := hpos
    have hpF := coarse_subset x m hp
    linarith [hmarks p hp,hnonneg p hpF]
  have hcap : (U ∩ coarse x m).card ≤ 1 := by omega
  cases (U ∩ coarse x m).eq_empty_or_nonempty with
  | inl he =>
      have hsub : U ⊆ fine x m := by
        intro q hq
        have hqF := hU hq
        by_contra hqT
        have hqK : q ∈ coarse x m := by
          exact mem_sdiff.mpr ⟨hqF,hqT⟩
        have : q ∈ U ∩ coarse x m := mem_inter.mpr ⟨hq,hqK⟩
        rw [he] at this
        simp at this
      have hle := sum_le_sum_of_subset_of_nonneg hsub
        (fun q hq _ => hnonneg q (fine_subset x m hq))
      change mass x U ≤ mass x (fine x m) at hle
      linarith
  | inr hn =>
      obtain ⟨p,hp⟩ := hn
      have hpK : p ∈ coarse x m := (mem_inter.mp hp).2
      have hsub : U ⊆ insert p (fine x m) := by
        intro q hq
        by_cases hqK : q ∈ coarse x m
        · have hqcap : q ∈ U ∩ coarse x m := mem_inter.mpr ⟨hq,hqK⟩
          have hqp : q = p := Finset.card_le_one.mp hcap q hqcap p hp
          simp [hqp]
        · have hqF := hU hq
          have hqT : q ∈ fine x m := by
            by_contra hqT
            exact hqK (mem_sdiff.mpr ⟨hqF,hqT⟩)
          exact mem_insert_of_mem hqT
      have hpT : p ∉ fine x m := (mem_sdiff.mp hpK).2
      have hle := sum_le_sum_of_subset_of_nonneg hsub
        (fun q hq _ => hnonneg q ((insert_subset (coarse_subset x m hpK) (fine_subset x m)) hq))
      rw [sum_insert hpT] at hle
      change mass x U ≤ wt x p + mass x (fine x m) at hle
      linarith [hmarks p hpK]

lemma not_middle_of_triple (hx : 1 < (x:ℝ)) (hK : (coarse x m).card = 3)
    (hmarks : ∀ p ∈ coarse x m, wt x p + mass x (fine x m) < 0.4) : ¬middle x m := by
  rintro ⟨U,hU,hU4,hC4⟩
  have h1 := two_coarse_of_large hx hK hmarks hU hU4
  have h2 := two_coarse_of_large hx hK hmarks sdiff_subset hC4
  have hd : Disjoint (U ∩ coarse x m) ((m.primeFactors \ U) ∩ coarse x m) := by
    rw [disjoint_left]
    intro p hpU hpC
    exact (mem_sdiff.mp (mem_inter.mp hpC).1).2 (mem_inter.mp hpU).1
  have hs := card_union_of_disjoint hd
  have hsub : (U ∩ coarse x m) ∪ ((m.primeFactors \ U) ∩ coarse x m) ⊆ coarse x m := by
    exact union_subset inter_subset_right inter_subset_right
  have hc := card_le_card hsub
  omega

lemma r3_eq_zero_of_middle (hx : 1 < (x:ℝ)) (hm : middle x m) (q : Test) : r3 q x m = 0 := by
  rw [r3,ite_eq_right]
  rintro ⟨hK,hmarks⟩
  exact not_middle_of_triple hx hK hmarks hm

lemma label_eq_weight_large (q : Test) (hq : SupportedTest q) (hx : 1 < (x:ℝ))
    (hs : Squarefree m) (hg : gap x m) (hu : mass x m.primeFactors < 1.2)
    (hp : p ∈ m.primeFactors) (hb : 0.6 < wt x p) :
    label q x m = weight q x (m.primeFactors.erase p) := by
  have hsmall := (RoughInner.one_large hx hg hu hp hb).1
  cases q with
  | single k =>
      change k = 0 at hq
      subst k
      simpa [label,weight] using RoughLarge.delete_A (x:=x) (m:=m) (p:=p) (k:=0)
        (by decide) hx hs hp hb hsmall
  | inner a d =>
      exact (RoughLarge.actual_labels hq.1 hq.2 hx hs hg hu hp hb).1
  | last a =>
      exact (RoughLarge.actual_labels hq hq hx hs hg hu hp hb).2

lemma fine_subset_erase_large (hp : p ∈ m.primeFactors) (hb : 0.6 < wt x p) :
    fine x m ⊆ m.primeFactors.erase p := by
  intro q hq
  obtain ⟨hqF,hq⟩ := mem_filter.mp hq
  exact mem_erase.mpr ⟨by rintro rfl; linarith,hqF⟩

lemma coarse_mem_of_large (hp : p ∈ m.primeFactors) (hb : 0.6 < wt x p) : p ∈ coarse x m := by
  exact mem_sdiff.mpr ⟨hp,fun hf => by have := (mem_filter.mp hf).2; linarith⟩

lemma erase_decompose (hp : p ∈ m.primeFactors) (hb : 0.6 < wt x p) :
    m.primeFactors.erase p = fine x m ∪ (coarse x m).erase p := by
  ext q
  by_cases hqp : q = p
  · subst q
    have hpK := coarse_mem_of_large hp hb
    simp [(mem_sdiff.mp hpK).2]
  · simp only [mem_erase,mem_union,fine,coarse,mem_filter,mem_sdiff]
    tauto

/-- Pointwise identity (2), on the actual squarefree short-window integers. -/
theorem pointwise_identity (q : Test) (hq : SupportedTest q) (hx : 32768 ≤ x)
    (hs : Squarefree m) (hl : x ≤ m) (hu : (m:ℝ) ≤ 2*x) :
    label q x m = u1 q x m + u2 q x m + r3 q x m + middleTerm q x m := by
  have hx1 : 1 < (x:ℝ) := by exact_mod_cast (show 1 < x by omega)
  have hw := RoughInner.window (x:=x) (m:=m) (by exact_mod_cast (show 1024 ≤ x by omega))
    hs (by exact_mod_cast hl) hu
  by_cases hm : middle x m
  · rw [middleTerm,ite_eq_left hm,r3_eq_zero_of_middle hx1 hm]
    ring
  have hg : gap x m := (gap_iff_not_middle hx hs hl hu).mpr hm
  rw [middleTerm,ite_eq_right hm,add_zero]
  rcases RoughInner.classification (x:=x) (m:=m) (by exact_mod_cast (show 1024 ≤ x by omega))
    hs (by exact_mod_cast hl) hu hg with ht | hl
  · obtain ⟨hK,hT,hmarks⟩ := ht
    have hmt : mass x (fine x m) < 0.4 := by linarith
    rw [u1,ite_eq_left hmt,u2,GateAuditLabels.triple_marks hmarks,r3,ite_eq_left ⟨hK,hmarks⟩,
      sum_sub_distrib,sum_const,nsmul_eq_mul,hK]
    norm_num
    ring
  · obtain ⟨p,hp,hb,hsmall,hcard⟩ := hl
    have hpK := coarse_mem_of_large hp hb
    have hTs : mass x (fine x m) < 0.4 := by
      have hle := sum_le_sum_of_subset_of_nonneg (fine_subset_erase_large hp hb)
        (fun q hq _ => (wt_pos hx1 (mem_erase.mp hq).2).le)
      exact hle.trans_lt hsmall
    have hKr : (coarse x m).card ≠ 3 := by
      have hc := card_erase_of_mem hpK
      omega
    have hR : r3 q x m = 0 := by simp [r3,hKr]
    rw [u1,ite_eq_left hTs,hR,add_zero]
    have him : innerMarks x m = (coarse x m).erase p :=
      (GateAuditLabels.large_marks hx1 hg hp hb hw.2).1
    rw [u2,him]
    have hlabel := label_eq_weight_large q hq hx1 hs hg hw.2 hp hb
    cases ((coarse x m).erase p).eq_empty_or_nonempty with
    | inl he =>
        rw [he]
        simp only [sum_empty,add_zero]
        have hS : m.primeFactors.erase p = fine x m := by
          rw [erase_decompose hp hb,he,union_empty]
        rw [hS] at hlabel
        exact hlabel
    | inr hn =>
        have hc1 : ((coarse x m).erase p).card = 1 := by
          have hc0 := card_pos.mpr hn
          omega
        obtain ⟨r,hr⟩ := Finset.card_eq_one.mp hc1
        rw [hr]
        simp only [sum_singleton]
        have hS : m.primeFactors.erase p = insert r (fine x m) := by
          rw [erase_decompose hp hb,hr,union_singleton]
        rw [hS] at hlabel
        rw [hlabel]
        ring


/-- In particular the deletion at k=0 reads one exactly when the erased
set is empty. Its value is independent of the size of the erased prime. -/
theorem delete_single_zero (hs : Squarefree m) (hp : p ∈ m.primeFactors) :
    label (.single 0) x m = weight (.single 0) x (m.primeFactors.erase p) := by
  simp [label, weight, A, RoughLarge.remaining, RoughLarge.empty_iff hs hp]

theorem prime_single_zero (x : ℕ) (hp : m.Prime) :
    label (.single 0) x m = 1 ∧ weight (.single 0) x ∅ = 1 := by
  simp [label,weight,A,hp,RoughLarge.remaining]

/-- Equality at .2 is on the coarse side. -/
theorem mem_coarse_iff :
    p ∈ coarse x m ↔ p ∈ m.primeFactors ∧ (0.2:ℝ) ≤ wt x p := by
  simp only [coarse,fine,mem_sdiff,mem_filter,not_and,not_lt]
  tauto

/-- At .4 the marked summand is excluded, even if p itself is coarse. -/
theorem not_mark_at_boundary (h : wt x p + mass x (fine x m) = 0.4) :
    p ∉ innerMarks x m := fun hp => (lt_irrefl _) (h ▸ (mem_filter.mp hp).2)

/-- A group at either closed endpoint .4 or .6 already forces M. -/
theorem middle_closed (hx : 32768 ≤ x) (hs : Squarefree m)
    (hl : x ≤ m) (hu : (m:ℝ) ≤ 2*x)
    {U : Finset ℕ} (hU : U ⊆ m.primeFactors) (ha : 0.4 ≤ mass x U)
    (hb : mass x U ≤ 0.6) : middle x m := by
  by_contra hm
  exact ((gap_iff_not_middle hx hs hl hu).mpr hm U hU).elim
    (not_lt.mpr ha) (not_lt.mpr hb)

/-- The original label itself vanishes off the physical support. -/
theorem restrict_label (q : Test) (hx : 1 < x) (hl : x ≤ m) :
    label q x m = zR q x m := by
  unfold zR admissible
  by_cases hs : Squarefree m
  · by_cases hr : RoughHilbert.rough (GateAuditOrdinary.cut x .small) m
    · rw [ite_eq_left ⟨hs,hr⟩]
    · rw [ite_eq_right (fun h => hr h.2)]
      exact (GateAuditCenter.off_rough q 1 hx hl hr).2
  · rw [ite_eq_right (fun h => hs h.1)]
    exact (GateAuditCenter.off_sf q 1 hs).2

/-- The actual integer identity, now valid throughout the window, with
the same strict roughness and squarefree restrictions on every piece. -/
theorem label_identity (q : Test) (hq : SupportedTest q) (hx : 32768 ≤ x)
    (hl : x ≤ m) (hu : m ≤ 2*x) :
    label q x m = u1R q x m + u2R q x m + r3R q x m + middleR q x m := by
  rw [restrict_label q (by omega) hl]
  unfold zR u1R u2R r3R middleR
  by_cases h : admissible x m
  · simp only [ite_eq_left h]
    exact pointwise_identity q hq hx h.1 hl (by exact_mod_cast hu)
  · simp only [ite_eq_right h, add_zero]

open PrimeGap37.Helmert
open GateAuditWindow (short)
open Harmonic (shift)
open Box (Owner)

/-- Actual detector shift, including both endpoints and any wheel class. -/
theorem shifted_identity (q : Test) (hq : SupportedTest q) (i : Owner)
    {w r n : ℕ} (hx : 32768 ≤ x) (hn : n ∈ short x w r) :
    label q x (n + shift i) =
      u1R q x (n + shift i) + u2R q x (n + shift i) +
      r3R q x (n + shift i) + middleR q x (n + shift i) := by
  obtain ⟨hl,_,_,hu⟩ := GateAuditCenter.short_bounds i (by omega) hn
  exact label_identity q hq hx (hl.trans (Nat.le_add_right _ _)) hu

end PrimeGap37.ExtP
end

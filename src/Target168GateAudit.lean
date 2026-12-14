import Target168TwoSelections

/-!
target168_gateaudit.md §§1–4.  Physical logarithms of distinct prime factors
of the two retained parents, the hit LCM and the wheel, as in
Target168MissingMacroTransfer.  The new test is local to the actual targets.
It does not assert recursive dense divisibility of order three.
-/
noncomputable section
open Finset
namespace PrimeGap37.MissingMacro.GateAudit

/-- Equation (1) on the pair before the two divisor transforms. -/
def Parents (D E : Root) (H A d : ℝ) : Prop :=
  ∀ p ∈ D ∪ E, d < p → p ≤ 0.15 ∧
    (3*p + (tail D p + tail E p) ≤ H ∨
     p + (tail D p + tail E p) ≤ A ∨ tail D p + tail E p ≤ 0.30)

/-- Transferred gate on the whole modulus, including the wheel. -/
def Gate (Q : Root) (H A d : ℝ) : Prop :=
  ∀ p ∈ Q, d < p → p ≤ 0.15 ∧
    (3*p + tail Q p ≤ H ∨ p + tail Q p ≤ A ∨ tail Q p ≤ 0.30)

theorem transfer {D E Q W : Root} {H A d : ℝ}
    (hd : 0 ≤ d) (h : Parents D E H A d)
    (hQ : Q ⊆ D ∪ E) (hw : ∀ p ∈ W, p ≤ d) :
    Gate (Q ∪ W) H A d := by
  intro p hp hpd
  have hq : p ∈ Q := (mem_union.mp hp).resolve_right (fun h' => (not_le.mpr hpd) (hw p h'))
  have ht : tail (Q ∪ W) p = tail Q p := by
    have he : (Q ∪ W).filter (p ≤ ·) = Q.filter (p ≤ ·) := by
      rw [filter_union, filter_false_of_mem (s := W)
        (fun w hwm => not_le.mpr ((hw w hwm).trans_lt hpd)), union_empty]
    exact congrArg mass he
  rw [ht]
  obtain ⟨hc,htest⟩ := h p (hQ hq) hpd
  have hsum := tail_price (hd.trans hpd.le) hQ
  refine ⟨hc, ?_⟩
  rcases htest with h1 | h2 | h3
  · left
    linarith
  · right; left
    linarith
  · right; right
    exact hsum.trans h3

/-- One pass with true upper target and the full rejected-mark condition (2). -/
def Pass (Q V : Root) (s d : ℝ) : Prop :=
  V ⊆ Q ∧ s-d ≤ mass V ∧ mass V ≤ s ∧
  ∀ p ∈ Q \ V, s-mass V + below V p < p

lemma tail_mono {R Q : Root} {p : ℝ} (hp : 0 ≤ p) (h : R ⊆ Q) :
    tail R p ≤ tail Q p :=
  mass_le (filter_subset_filter _ h) (fun _ hr => hp.trans (mem_filter.mp hr).2)

lemma tail_after {Q V : Root} {s d p : ℝ} (h : Pass Q V s d)
    (hp : p ∈ Q \ V) :
    tail (Q \ V) p < tail Q p-s+p := by
  have hm : mass (Q \ V) + mass V = mass Q := sum_sdiff h.1
  linarith [h.2.2.2 p hp, below_sdiff h.1 p, below_tail (Q \ V) p, below_tail Q p]

lemma tail_ge {Q : Root} {p : ℝ} (hp : p ∈ Q) (hp0 : 0 ≤ p) :
    p ≤ tail Q p := by
  have h : {p} ⊆ Q.filter (p ≤ ·) :=
    singleton_subset_iff.mpr (mem_filter.mpr ⟨hp, le_rfl⟩)
  have hf := mass_le h (fun _ hr => hp0.trans (mem_filter.mp hr).2)
  simpa [mass, tail] using hf

/-- Equation (3). At the smallest rejected mark we may use either side
of the target or the ordinary lower-prefix test. -/
theorem select {Q : Root} {s d : ℝ}
    (hQ : ∀ p ∈ Q, 0 ≤ p) (hs : 0 ≤ s) (hbound : s ≤ mass Q) (hd : 0 ≤ d)
    (h : ∀ p ∈ Q, p ≤ d + below Q p ∨ tail Q p ≤ s ∨ tail Q p ≤ mass Q-s+d) :
    ∃ V, Pass Q V s d := by
  obtain ⟨V,hv,hm,hp⟩ := descending Q hs
  refine ⟨V,hv,?_,hm,hp⟩
  have he : mass (Q \ V) + mass V = mass Q := sum_sdiff hv
  by_cases hh : (Q \ V).Nonempty
  · let p := (Q \ V).min' hh
    have hmem : p ∈ Q \ V := min'_mem _ hh
    have hin : p ∈ Q := (mem_sdiff.mp hmem).1
    have hp0 := hQ p hin
    have hf : (Q \ V).filter (· < p) = ∅ := by
      apply filter_false_of_mem
      exact fun _ h' => not_lt.mpr (min'_le _ _ h')
    have hb : below (Q \ V) p = 0 := by simp [below,hf,mass]
    have hh1 := hp p hmem
    have hh2 := below_sdiff hv p
    rcases h p hin with h1 | h2 | h3
    · linarith
    · linarith [below_tail Q p,below_tail (Q \ V) p,tail_ge hmem hp0]
    · linarith [below_tail (Q \ V) p,tail_mono hp0 (sdiff_subset (s := Q) (t := V))]
  · have heq : Q = V := Subset.antisymm
      (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hh)) hv
    rw [heq] at hbound
    linarith

/-- Width constraints with physical units and the actual row envelope. -/
structure Window (Q : Root) (H A d e : ℝ) : Prop where
  data : Gate Q H A d
  nonneg : ∀ p ∈ Q, 0 ≤ p
  low : 0.499986 ≤ mass Q
  level : 0.524960 ≤ H
  cut : A ≤ 0.423
  first : H ≤ mass Q + 3*d
  second : H ≤ mass Q + 2*e
  d0 : 0 ≤ d
  de : d ≤ e

variable {Q V B : Root} {H A d e f s t u : ℝ}

theorem first_thin (h : Window Q H A d e) : Thin Q d := by
  intro p hp
  by_cases hpd : d < p
  · have hmass := below_tail Q p
    obtain ⟨hc,hg⟩ := h.data p hp hpd
    rcases hg with h1 | h2 | h3
    · linarith [h.first]
    · linarith [h.low,h.cut,h.d0]
    · linarith [h.low,h.d0]
  · have h0 : 0 ≤ below Q p := sum_nonneg (fun _ hv => h.nonneg _ (mem_filter.mp hv).1)
    linarith

theorem first_pass (h : Window Q H A d e) (hs : 0 ≤ s) (hs' : s ≤ mass Q) :
    ∃ V, Pass Q V s d :=
  select h.nonneg hs hs' h.d0 (fun p hp => Or.inl (first_thin h p hp))

lemma small_after {V : Root} {p : ℝ} (h : Window Q H A d e)
    (ha : Pass Q V s d) (hp : p ∈ Q \ V) (hpe : e < p)
    (hmark : 3*p + tail Q p ≤ H) : p ≤ e + below (Q \ V) p := by
  linarith [h.second,ha.2.2.2 p hp,ha.2.2.1,below_sdiff ha.1 p,below_tail Q p]

/-- Type-II second pass. Its target may depend on the attained first mass. -/
theorem second_pass (h : Window Q H A d e) (ha : Pass Q V s d)
    (ht : 0 ≤ t) (hr : 0.4299 ≤ mass (Q \ V)) (hrest : 0.38 ≤ mass (Q \ V)-t) :
    ∃ B, Pass (Q \ V) B t e := by
  have hQ : ∀ p ∈ Q \ V, 0 ≤ p := fun p hp => h.nonneg p (mem_sdiff.mp hp).1
  have he : 0 ≤ e := h.d0.trans h.de
  apply select hQ ht (by linarith) he
  intro p hp
  by_cases hpe : e < p
  · have htail := tail_mono (hQ p hp) (sdiff_subset (s := Q) (t := V))
    rcases (h.data p (mem_sdiff.mp hp).1 (h.de.trans_lt hpe)).2 with h1 | h2 | h3
    · exact Or.inl (small_after h ha hp hpe h1)
    · left
      linarith [h.cut,below_tail (Q \ V) p]
    · right; right
      linarith
  · left
    have h0 : 0 ≤ below (Q \ V) p := sum_nonneg (fun _ hv => hQ _ (mem_filter.mp hv).1)
    linarith

/-- Type-II third pass with the desired target on r, after the first two
real selections. Only here do we need the .30 lower bound. -/
theorem third_pass (h : Window Q H A d e) (ha : Pass Q V s d)
    (hb : Pass (Q \ V) B t e) (hf : e ≤ f) (hw : H ≤ mass Q + f)
    (hthird : A ≤ mass ((Q \ V) \ B) + f)
    (hu : 0.30 ≤ u) (hur : u ≤ mass ((Q \ V) \ B)) :
    ∃ C, Pass ((Q \ V) \ B) C u f := by
  have hsub : (Q \ V) \ B ⊆ Q := sdiff_subset.trans sdiff_subset
  have hQ : ∀ p ∈ (Q \ V) \ B, 0 ≤ p := fun p hp => h.nonneg p (hsub hp)
  apply select hQ (by linarith) hur (h.d0.trans (h.de.trans hf))
  intro p hp
  by_cases hpf : f < p
  · have ht := tail_mono (hQ p hp) hsub
    rcases (h.data p (hsub hp) ((h.de.trans hf).trans_lt hpf)).2 with h1 | h2 | h3
    · left
      have ha' := ha.2.2.2 p (mem_sdiff.mp hp).1
      have hb' := hb.2.2.2 p hp
      linarith [ha.2.2.1,hb.2.2.1,below_sdiff ha.1 p,below_sdiff hb.1 p,below_tail Q p]
    · left
      linarith [below_tail ((Q \ V) \ B) p]
    · exact Or.inr (Or.inl (ht.trans (h3.trans hu)))
  · left
    have h0 : 0 ≤ below ((Q \ V) \ B) p :=
      sum_nonneg (fun _ hv => hQ _ (mem_filter.mp hv).1)
    linarith

/-- A tail of length below twice its first mark contains only that mark. -/
lemma single_tail {R : Root} {p : ℝ} (hp : p ∈ R) (hp0 : 0 ≤ p)
    (h : tail R p < 2*p) : tail R p = p := by
  have he : R.filter (p ≤ ·) = {p} := by
    ext r
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hr,hpr⟩
      by_contra hne
      have hs : insert r {p} ⊆ R.filter (p ≤ ·) :=
        insert_subset (mem_filter.mpr ⟨hr,hpr⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hp,le_rfl⟩))
      have hm := mass_le hs (fun _ hv => hp0.trans (mem_filter.mp hv).2)
      have hv : mass (insert r {p}) = r + p := by simp [mass,hne]
      rw [hv] at hm
      change r+p ≤ tail R p at hm
      linarith
    · rintro rfl
      exact ⟨hp,le_rfl⟩
  unfold tail
  rw [he]
  simp [mass]

/-- Exact second target 6m/7 of the sixth-moment branch, not the
Type-II target. E has an extra low-level term; see §4. -/
theorem sixth_second {E m : ℝ} (h : Window Q H A d e) (ha : Pass Q V s d)
    (hs : 0.2608 ≤ s) (hA : A ≤ s + 0.14999)
    (hm : 0 ≤ m) (hy : 6*m/7 ≤ mass Q-s)
    (hE : e ≤ E) (hex : s+6*m/7+0.15 ≤ mass Q+E) :
    ∃ B, Pass (Q \ V) B (6*m/7) E := by
  have hr : mass (Q \ V) + mass V = mass Q := sum_sdiff ha.1
  have hQ : ∀ p ∈ Q \ V, 0 ≤ p := fun p hp => h.nonneg p (mem_sdiff.mp hp).1
  apply select hQ (by linarith) (by linarith [ha.2.2.1]) (h.d0.trans (h.de.trans hE))
  intro p hp
  by_cases hpe : e < p
  · have hafter := tail_after ha hp
    obtain ⟨hc,hg⟩ := h.data p (mem_sdiff.mp hp).1 (h.de.trans_lt hpe)
    by_cases hsmall : 3*p + tail Q p ≤ H
    · left
      linarith [small_after h ha hp hpe hsmall]
    right; right
    rcases hg with h1 | h2 | h3
    · exact (hsmall h1).elim
    · linarith [ha.2.2.1]
    · have htwo : tail (Q \ V) p < 2*p := by linarith [h.level]
      linarith [single_tail hp (hQ p hp) htwo,ha.2.2.1]
  · left
    have h0 : 0 ≤ below (Q \ V) p := sum_nonneg (fun _ hv => hQ _ (mem_filter.mp hv).1)
    linarith

/-- The Fourier removals are done on the original choices, so the losses
of b and of the union bgf remain present in the two intervals. -/
theorem sixth_peeled {E m : ℝ} (h : Window Q H A d e)
    (hs : 0.2608 ≤ s) (hA : A ≤ s + 0.14999)
    (hm : 0 ≤ m) (hy : 6*m/7 ≤ mass Q-s)
    (hE : e ≤ E) (hex : s+6*m/7+0.15 ≤ mass Q+E)
    (P P' : Root) (hp : ∀ p ∈ P, 0 ≤ p) (hp' : ∀ p ∈ P', 0 ≤ p) :
    ∃ V ⊆ Q, s-d-mass P ≤ mass (V \ P) ∧ mass (V \ P) ≤ s ∧
    ∃ B ⊆ Q \ V, 6*m/7-E-mass P' ≤ mass (B \ P') ∧ mass (B \ P') ≤ 6*m/7 := by
  obtain ⟨V,hv⟩ := first_pass (s := s) h (by linarith) (by linarith)
  obtain ⟨B,hb⟩ := sixth_second h hv hs hA hm hy hE hex
  have hv' := remove_divisors (fun p h' => h.nonneg p (hv.1 h')) hp hv.2.1 hv.2.2.1
  have hb' := remove_divisors (fun p h' => h.nonneg p (mem_sdiff.mp (hb.1 h')).1)
    hp' hb.2.1 hb.2.2.1
  exact ⟨V,hv.1,hv'.1,hv'.2,B,hb.1,hb'.1,hb'.2⟩

#print axioms transfer
#print axioms tail_after
#print axioms select
#print axioms first_thin
#print axioms first_pass
#print axioms second_pass
#print axioms third_pass
#print axioms single_tail
#print axioms sixth_second
#print axioms sixth_peeled
end PrimeGap37.MissingMacro.GateAudit

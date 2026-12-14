import Target168MissingMacroTransfer

/-! Two consecutive divisor selections at different widths, with the
Fourier divisors removed afterwards.  See target168_sixth_frontier.md,
10_preli.tex 1005 and 80_proof.tex 1655. Root is the finite set of the
log_x of distinct prime divisors, with the same mass as in the root tests. -/
noncomputable section
open Finset
namespace PrimeGap37.MissingMacro

def below (Q : Root) (p : ℝ) : ℝ := mass (Q.filter (· < p))
def Thin (Q : Root) (d : ℝ) : Prop := ∀ p ∈ Q, p ≤ d + below Q p
def PairTest (Q : Root) (e : ℝ) : Prop :=
  ∀ p ∈ Q, e < p → 2*p ≤ e + below Q p

lemma below_tail (Q : Root) (p : ℝ) : below Q p + tail Q p = mass Q := by
  simpa [below, mass, tail, not_lt] using
    (sum_filter_add_sum_filter_not Q (fun v => v < p) (fun v => v))

lemma below_sdiff {V Q : Root} (hv : V ⊆ Q) (p : ℝ) :
    below (Q \ V) p + below V p = below Q p := by
  unfold below mass
  have h : (Q \ V).filter (· < p) = Q.filter (· < p) \ V.filter (· < p) := by
    ext
    simp only [mem_filter, mem_sdiff]
    tauto
  rw [h]
  exact sum_sdiff (filter_subset_filter _ hv)

lemma descending (Q : Root) {s : ℝ} (hs : 0 ≤ s) :
    ∃ V ⊆ Q, mass V ≤ s ∧ ∀ p ∈ Q \ V, s - mass V + below V p < p := by
  induction Q using induction_on_max generalizing s with
  | empty => exact ⟨∅, Subset.rfl, by simpa [mass] using hs, by simp⟩
  | insert a Q ha ih =>
    by_cases h : a ≤ s
    · obtain ⟨V,hv,hm,hp⟩ := ih (sub_nonneg.mpr h)
      have he : mass (insert a V) = a + mass V :=
        sum_insert (fun h' => (ha a (hv h')).false)
      refine ⟨insert a V, insert_subset_insert a hv, by linarith, ?_⟩
      intro p hpp
      obtain ⟨hi,hn⟩ := mem_sdiff.mp hpp
      have hne : p ≠ a := fun hpa => hn (mem_insert.mpr (.inl hpa))
      have hpq := (mem_insert.mp hi).resolve_left hne
      have hb : below (insert a V) p = below V p := by
        simp [below, filter_insert, not_lt.mpr (ha p hpq).le]
      have ho := hp p (mem_sdiff.mpr ⟨hpq, fun h' => hn (mem_insert_of_mem h')⟩)
      linarith
    · obtain ⟨V,hv,hm,hp⟩ := ih hs
      refine ⟨V, hv.trans (subset_insert _ _), hm, ?_⟩
      intro p hpp
      obtain ⟨hi,hn⟩ := mem_sdiff.mp hpp
      rcases mem_insert.mp hi with rfl | hq
      · have hb : below V p = mass V := by
          unfold below
          rw [filter_true_of_mem (fun v hv' => ha v (hv hv'))]
        linarith
      · exact hp p (mem_sdiff.mpr ⟨hq,hn⟩)

theorem take_once {Q : Root} {s d : ℝ} (hs : 0 ≤ s) (hmax : s ≤ mass Q)
    (hd : 0 ≤ d) (ht : Thin Q d) :
    ∃ V ⊆ Q, s-d ≤ mass V ∧ mass V ≤ s ∧ ∀ p ∈ Q \ V, below V p < p := by
  obtain ⟨V,hv,hm,hp⟩ := descending Q hs
  refine ⟨V,hv,?_,hm,fun p hh => by linarith [hp p hh]⟩
  by_cases hh : (Q \ V).Nonempty
  · let p := (Q \ V).min' hh
    have hmem : p ∈ Q \ V := min'_mem _ hh
    have he : (Q \ V).filter (· < p) = ∅ := by
      apply filter_false_of_mem
      exact fun _ h => not_lt.mpr (min'_le _ _ h)
    have hb : below (Q \ V) p = 0 := by simp [below,he,mass]
    linarith [hp p hmem,ht p (mem_sdiff.mp hmem).1,below_sdiff hv p]
  · have : Q = V := Subset.antisymm
      (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hh)) hv
    rw [this] at hmax
    linarith

theorem take_twice {Q : Root} {s t d e : ℝ}
    (hQ : ∀ v ∈ Q, 0 ≤ v)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hmax : s + t ≤ mass Q)
    (hd : 0 ≤ d) (he : 0 ≤ e) (h1 : Thin Q d) (h2 : PairTest Q e) :
    ∃ V ⊆ Q, s-d ≤ mass V ∧ mass V ≤ s ∧
    ∃ B ⊆ Q \ V, t-e ≤ mass B ∧ mass B ≤ t := by
  obtain ⟨V,hv,hl,hu,hp⟩ := take_once hs (by linarith) hd h1
  have hthin : Thin (Q \ V) e := by
    intro p hh
    by_cases h : e < p
    · linarith [h2 p (mem_sdiff.mp hh).1 h,hp p hh,below_sdiff hv p]
    · have h0 : 0 ≤ below (Q \ V) p :=
        sum_nonneg (fun v h' => hQ v (mem_sdiff.mp (mem_filter.mp h').1).1)
      linarith
  have hm : mass (Q \ V) + mass V = mass Q := sum_sdiff hv
  obtain ⟨B,hb,hb1,hb2,_⟩ := take_once ht (by linarith) he hthin
  exact ⟨V,hv,hl,hu,B,hb,hb1,hb2⟩

theorem remove_divisors {V A : Root} {s d : ℝ}
    (hv : ∀ v ∈ V, 0 ≤ v) (ha : ∀ a ∈ A, 0 ≤ a)
    (hl : s-d ≤ mass V) (hu : mass V ≤ s) :
    s-d-mass A ≤ mass (V \ A) ∧ mass (V \ A) ≤ s := by
  have he : mass (V \ A) + mass (V ∩ A) = mass V := by
    rw [← sdiff_inter_self_left V A]
    exact sum_sdiff (inter_subset_left (s₁ := V) (s₂ := A))
  exact ⟨by linarith [mass_le (inter_subset_right (s₁ := V)) ha],
    (mass_le sdiff_subset hv).trans hu⟩

theorem add_wheel {Q W : Root} {d e : ℝ}
    (h1 : Thin Q d) (h2 : PairTest Q e) (hde : d ≤ e)
    (hsm : ∀ w ∈ W, w ≤ d) (h0 : ∀ w ∈ Q ∪ W, 0 ≤ w) :
    Thin (Q ∪ W) d ∧ PairTest (Q ∪ W) e := by
  have hb (p : ℝ) : below Q p ≤ below (Q ∪ W) p :=
    mass_le (filter_subset_filter _ subset_union_left)
      (fun v hv => h0 v (mem_filter.mp hv).1)
  constructor
  · intro p hp
    rcases mem_union.mp hp with h | h
    · linarith [h1 p h,hb p]
    · have h' : 0 ≤ below (Q ∪ W) p :=
        sum_nonneg (fun v hv => h0 v (mem_filter.mp hv).1)
      linarith [hsm p h]
  · intro p hp he
    rcases mem_union.mp hp with h | h
    · linarith [h2 p h he,hb p]
    · linarith [hsm p h]

#print axioms descending
#print axioms take_once
#print axioms take_twice
#print axioms remove_divisors
#print axioms add_wheel
end PrimeGap37.MissingMacro

import Target168GateAudit

/-! target168_gateaudit.md §5. The extra branch keeps one mark in the
complement of the third divisor when necessary.  The second selection in
the sixth-moment proof is split at Y=.366-s before paying its extra width. -/
noncomputable section
open Finset
namespace PrimeGap37.MissingMacro.GateAudit.Reserved

def Extra (p t : ℝ) : Prop := p ≤ 0.09150 ∧ t ≤ 0.366 ∧ t ≤ 0.30+p

def Test (p t H A : ℝ) : Prop :=
  p ≤ 0.15 ∧ (3*p+t ≤ H ∨ p+t ≤ A ∨ t ≤ 0.30 ∨ Extra p t)

def Parents (D E : Root) (H A d : ℝ) : Prop :=
  ∀ p ∈ D ∪ E, d < p → Test p (tail D p + tail E p) H A

def Gate (Q : Root) (H A d : ℝ) : Prop :=
  ∀ p ∈ Q, d < p → Test p (tail Q p) H A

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
  obtain ⟨hc,hg⟩ := h p (hQ hq) hpd
  have hsum := tail_price (hd.trans hpd.le) hQ
  refine ⟨hc, ?_⟩
  rcases hg with h1 | h2 | h3 | h4
  · left
    linarith
  · right; left
    linarith
  · exact Or.inr (Or.inr (Or.inl (hsum.trans h3)))
  · exact Or.inr (Or.inr (Or.inr ⟨h4.1,hsum.trans h4.2.1,hsum.trans h4.2.2⟩))

/-- Any leg with tail <= .183 has at most one mark above .0915. -/
lemma leg {D : Root} {p : ℝ} (hp : 0.09150 < p)
    (hc : ∀ w ∈ D, p ≤ w → w ≤ 0.15) (ht : tail D p ≤ 0.183) :
    tail D p ≤ 0.15 := by
  by_cases hm : (D.filter (p ≤ ·)).Nonempty
  · let t := (D.filter (p ≤ ·)).min' hm
    obtain ⟨htd,hpt⟩ := mem_filter.mp (min'_mem _ hm)
    have he : D.filter (p ≤ ·) = D.filter (t ≤ ·) := by
      ext w
      constructor
      · exact fun hw => mem_filter.mpr ⟨(mem_filter.mp hw).1,min'_le _ _ hw⟩
      · exact fun hw => mem_filter.mpr ⟨(mem_filter.mp hw).1,hpt.trans (mem_filter.mp hw).2⟩
    have hsame : tail D p = tail D t := congrArg mass he
    have hsingle := single_tail htd (by linarith) (by linarith)
    exact hsame.trans_le (hsingle.trans_le (hc t htd hpt))
  · have hem := not_nonempty_iff_eq_empty.mp hm
    norm_num [tail,hem,mass]

theorem symmetric_gate {D E : Root} {p H A : ℝ}
    (_hH : 0.524960 ≤ H) (hcap : p ≤ 0.15)
    (hd : ∀ w ∈ D, p ≤ w → w ≤ 0.15) (he : ∀ w ∈ E, p ≤ w → w ≤ 0.15)
    (hD : tail D p ≤ 0.183) (hE : tail E p ≤ 0.183)
    (ht : tail D p + tail E p ≤ max (H-3*p) (0.30+p)) :
    Test p (tail D p + tail E p) H A := by
  refine ⟨hcap, ?_⟩
  by_cases hp : 0.09150 < p
  · right; right; left
    linarith [leg hp hd hD,leg hp he hE]
  · rcases le_max_iff.mp ht with h1 | h2
    · left
      linarith
    · right; right; right
      exact ⟨le_of_not_gt hp,by linarith only [hD,hE],h2⟩

/-- The .178 cap is an immediate common sufficient cap. -/
theorem uniform_gate {D E : Root} {p H A : ℝ}
    (hH : 0.524960 ≤ H) (hcap : p ≤ 0.15)
    (hd : ∀ w ∈ D, p ≤ w → w ≤ 0.15) (he : ∀ w ∈ E, p ≤ w → w ≤ 0.15)
    (hD : tail D p ≤ 0.178) (hE : tail E p ≤ 0.178) :
    Test p (tail D p + tail E p) H A := by
  apply symmetric_gate hH hcap hd he (by linarith) (by linarith)
  rcases le_total p 0.056 with h | h
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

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
    rcases hg with h1 | h2 | h3 | h4
    · linarith [h.first]
    · linarith [h.low,h.cut,h.d0]
    · linarith [h.low,h.d0]
    · linarith [h.low,h.d0,h4.1,h4.2.1]
  · have h0 : 0 ≤ below Q p := sum_nonneg (fun _ hv => h.nonneg _ (mem_filter.mp hv).1)
    linarith

theorem first_pass (h : Window Q H A d e) (hs : 0 ≤ s) (hs' : s ≤ mass Q) :
    ∃ V, Pass Q V s d :=
  select h.nonneg hs hs' h.d0 (fun p hp => Or.inl (first_thin h p hp))

lemma small_after {V : Root} {p : ℝ} (h : Window Q H A d e)
    (ha : Pass Q V s d) (hp : p ∈ Q \ V) (hpe : e < p)
    (hmark : 3*p + tail Q p ≤ H) : p ≤ e + below (Q \ V) p := by
  linarith [h.second,ha.2.2.2 p hp,ha.2.2.1,below_sdiff ha.1 p,below_tail Q p]

theorem second_pass (h : Window Q H A d e) (ha : Pass Q V s d)
    (ht : 0 ≤ t) (hr : 0.4299 ≤ mass (Q \ V)) (hrest : 0.38 ≤ mass (Q \ V)-t) :
    ∃ B, Pass (Q \ V) B t e := by
  have hQ : ∀ p ∈ Q \ V, 0 ≤ p := fun p hp => h.nonneg p (mem_sdiff.mp hp).1
  have he : 0 ≤ e := h.d0.trans h.de
  apply select hQ ht (by linarith) he
  intro p hp
  by_cases hpe : e < p
  · have htail := tail_mono (hQ p hp) (sdiff_subset (s := Q) (t := V))
    rcases (h.data p (mem_sdiff.mp hp).1 (h.de.trans_lt hpe)).2 with h1 | h2 | h3 | h4
    · exact Or.inl (small_after h ha hp hpe h1)
    · left
      linarith [h.cut,below_tail (Q \ V) p]
    · right; right
      linarith
    · right; right
      linarith [h4.2.1]
  · left
    have h0 : 0 ≤ below (Q \ V) p := sum_nonneg (fun _ hv => hQ _ (mem_filter.mp hv).1)
    linarith

/-- Mark-specific third selection. Only existence of the third divisor is
needed. No marker is turned into an extra summation variable. -/
theorem reserve {R : Root}
    (hR : ∀ p ∈ R, 0 ≤ p) (hf : 0 ≤ f)
    (hu : 0.30 ≤ u) (hur : u + 0.09150 ≤ mass R)
    (hw : ∀ p ∈ R, p ≤ f + below R p ∨ tail R p ≤ 0.30 ∨ Extra p (tail R p)) :
    ∃ C ⊆ R, u-f ≤ mass C ∧ mass C ≤ u := by
  by_cases h0 : ∀ p ∈ R, p ≤ f+below R p ∨ tail R p ≤ 0.30
  · obtain ⟨C,hc⟩ := select hR (s := u) (by linarith) (by linarith) hf (by
      intro p hp
      exact (h0 p hp).imp_right (fun ht => Or.inl (ht.trans hu)))
    exact ⟨C,hc.1,hc.2.1,hc.2.2.1⟩
  push Not at h0
  obtain ⟨r,hr,hr1,hr2⟩ := h0
  have hx : Extra r (tail R r) := ((hw r hr).resolve_left (not_le.mpr hr1)).resolve_left
    (not_le.mpr hr2)
  have hsum : mass (R.erase r)+r = mass R := sum_erase_add R (fun w => w) hr
  have hR0 : ∀ p ∈ R.erase r, 0 ≤ p := fun p hp => hR p (mem_erase.mp hp).2
  have htest : ∀ p ∈ R.erase r, p ≤ f + below (R.erase r) p ∨
      tail (R.erase r) p ≤ u ∨ tail (R.erase r) p ≤ mass (R.erase r)-u+f := by
    intro p hp
    obtain ⟨hne,hpr⟩ := mem_erase.mp hp
    have hpm := tail_mono (hR p hpr) (erase_subset r R)
    rcases lt_or_gt_of_ne hne with h | h
    · have hbelow : below (R.erase r) p = below R p := by
        have he : (R.erase r).filter (· < p) = R.filter (· < p) := by
          ext w
          simp only [mem_filter,mem_erase]
          constructor
          · rintro ⟨⟨_,hw⟩,hwp⟩
            exact ⟨hw,hwp⟩
          · rintro ⟨hw,hwp⟩
            exact ⟨⟨(hwp.trans h).ne,hw⟩,hwp⟩
        exact congrArg mass he
      rcases hw p hpr with hs | hs | hs
      · left
        linarith
      · exact Or.inr (Or.inl (hpm.trans (hs.trans hu)))
      · right; left
        linarith [below_tail R p,below_tail (R.erase r) p,hs.2.2]
    · right; left
      have hrr : 0 < r := (lt_of_le_of_lt hf (by
        have hn : 0 ≤ below R r := sum_nonneg (fun _ hv => hR _ (mem_filter.mp hv).1)
        linarith))
      linarith [after_mark hrr hr h,hx.2.2]
  obtain ⟨C,hc⟩ := select hR0 (s := u) (by linarith) (by linarith [hx.1]) hf htest
  exact ⟨C,hc.1.trans (erase_subset r R),hc.2.1,hc.2.2.1⟩

theorem third_divisor (h : Window Q H A d e) (ha : Pass Q V s d)
    (hb : Pass (Q \ V) B t e) (hf : e ≤ f) (hw : H ≤ mass Q + f)
    (hthird : A ≤ mass ((Q \ V) \ B) + f)
    (hu : 0.30 ≤ u) (hur : u + 0.09150 ≤ mass ((Q \ V) \ B)) :
    ∃ C ⊆ (Q \ V) \ B, u-f ≤ mass C ∧ mass C ≤ u := by
  have hsub : (Q \ V) \ B ⊆ Q := sdiff_subset.trans sdiff_subset
  have hQ : ∀ p ∈ (Q \ V) \ B, 0 ≤ p := fun p hp => h.nonneg p (hsub hp)
  apply reserve hQ (h.d0.trans (h.de.trans hf)) hu hur
  intro p hp
  by_cases hpf : f < p
  · have ht := tail_mono (hQ p hp) hsub
    rcases (h.data p (hsub hp) ((h.de.trans hf).trans_lt hpf)).2 with h1 | h2 | h3 | h4
    · left
      have ha' := ha.2.2.2 p (mem_sdiff.mp hp).1
      have hb' := hb.2.2.2 p hp
      linarith [ha.2.2.1,hb.2.2.1,below_sdiff ha.1 p,below_sdiff hb.1 p,below_tail Q p]
    · left
      linarith [below_tail ((Q \ V) \ B) p]
    · exact Or.inr (Or.inl (ht.trans h3))
    · exact Or.inr (Or.inr ⟨h4.1,ht.trans h4.2.1,ht.trans h4.2.2⟩)
  · left
    have h0 : 0 ≤ below ((Q \ V) \ B) p :=
      sum_nonneg (fun _ hv => hQ _ (mem_filter.mp hv).1)
    linarith

/-- Both candidates for (5) must pay the true-period exponent. -/
def thirdTarget (γ σ h v : ℝ) : ℝ :=
  min (γ-h-v-0.000002) (γ-σ-0.09160-0.000002)

theorem target_bound {γ σ h v q b : ℝ}
    (h0 : 0.30 ≤ γ-h-v-0.000002) (h1 : 0.30 ≤ γ-σ-0.09160-0.000002)
    (h2 : 6*q+3*σ+10*v+7*h+3*(f+0.000003) < 10*γ)
    (h3 : 6*q+6*σ+7*v+4*h+3*(f+0.09160+0.000003) < 10*γ)
    (hb : thirdTarget γ σ h v - f ≤ b) (hb' : b ≤ thirdTarget γ σ h v) :
    0.30 ≤ thirdTarget γ σ h v ∧ thirdTarget γ σ h v + 0.09150 ≤ γ-σ ∧
    0.000002 ≤ γ-h-v-b ∧ 6*q + 3*σ+10*v+7*h+3*(γ-h-v-b) < 10*γ := by
  unfold thirdTarget at *
  refine ⟨le_min h0 h1, ?_, ?_, ?_⟩
  · linarith [min_le_right (γ-h-v-0.000002) (γ-σ-0.09160-0.000002)]
  · linarith [(le_min_iff.mp hb').1]
  · rcases le_total (γ-h-v-0.000002) (γ-σ-0.09160-0.000002) with hl | hl
    · rw [min_eq_left hl] at hb
      linarith
    · rw [min_eq_right hl] at hb
      linarith

/-- The upper cap for the second selection in the sixth moment receives
its extra term only if Y < .366-s. -/
theorem sixth_second {E m : ℝ} (h : Window Q H A d e) (ha : Pass Q V s d)
    (hs : 0.2608 ≤ s) (hA : A ≤ s + 0.14999)
    (hm : 0 ≤ m) (_hy : 6*m/7 ≤ mass Q-s)
    (hE : e ≤ E) (hex : s+6*m/7+0.15 ≤ mass Q+E)
    (hex' : 6*m/7 < 0.366-s → 0.45750+6*m/7 ≤ mass Q+E) :
    ∃ B, Pass (Q \ V) B (6*m/7) E := by
  have hr : mass (Q \ V) + mass V = mass Q := sum_sdiff ha.1
  have hQ : ∀ p ∈ Q \ V, 0 ≤ p := fun p hp => h.nonneg p (mem_sdiff.mp hp).1
  obtain ⟨B,hb,hbu,hbp⟩ := descending (Q \ V) (s := 6*m/7) (by linarith)
  refine ⟨B,hb,?_,hbu,hbp⟩
  have hsum : mass ((Q \ V) \ B) + mass B = mass (Q \ V) := sum_sdiff hb
  by_cases hh : ((Q \ V) \ B).Nonempty
  · let p := ((Q \ V) \ B).min' hh
    have hmem : p ∈ (Q \ V) \ B := min'_mem _ hh
    have hp : p ∈ Q \ V := (mem_sdiff.mp hmem).1
    have hf : ((Q \ V) \ B).filter (· < p) = ∅ := by
      apply filter_false_of_mem
      exact fun _ h' => not_lt.mpr (min'_le _ _ h')
    have hzero : below ((Q \ V) \ B) p = 0 := by simp [below,hf,mass]
    have htail := below_tail ((Q \ V) \ B) p
    have hsplit := below_sdiff hb p
    have hbm := hbp p hmem
    have hu := ha.2.2.1
    have hpm := tail_mono (hQ p hp) (sdiff_subset (s := Q \ V) (t := B))
    by_cases hpe : e < p
    · have hafter := tail_after ha hp
      obtain ⟨hc,hg⟩ := h.data p (mem_sdiff.mp hp).1 (h.de.trans_lt hpe)
      by_cases hsmall : 3*p + tail Q p ≤ H
      · linarith [small_after h ha hp hpe hsmall]
      rcases hg with h1 | h2 | h3 | h4
      · exact (hsmall h1).elim
      · linarith
      · have htwo : tail (Q \ V) p < 2*p := by linarith [h.level]
        linarith [single_tail hp (hQ p hp) htwo]
      · rcases lt_or_ge (6*m/7) (0.366-s) with hl | hl
        · linarith [hex' hl,h4.1,h4.2.1]
        · have htwo : tail ((Q \ V) \ B) p < 2*p := by
            linarith [below_tail (Q \ V) p,h4.2.1]
          linarith [single_tail hmem (hQ p hp) htwo,h4.1]
    · have h0 : 0 ≤ below B p :=
        sum_nonneg (fun _ hv => hQ _ (hb (mem_filter.mp hv).1))
      linarith
  · have heq : Q \ V = B := Subset.antisymm
      (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hh)) hb
    linarith [h.d0,h.de,ha.2.2.1,congrArg mass heq]

theorem sixth_peeled {E m : ℝ} (h : Window Q H A d e)
    (hs : 0.2608 ≤ s) (hA : A ≤ s + 0.14999)
    (hm : 0 ≤ m) (hy : 6*m/7 ≤ mass Q-s)
    (hE : e ≤ E) (hex : s+6*m/7+0.15 ≤ mass Q+E)
    (hex' : 6*m/7 < 0.366-s → 0.45750+6*m/7 ≤ mass Q+E)
    (P P' : Root) (hp : ∀ p ∈ P, 0 ≤ p) (hp' : ∀ p ∈ P', 0 ≤ p) :
    ∃ V ⊆ Q, s-d-mass P ≤ mass (V \ P) ∧ mass (V \ P) ≤ s ∧
    ∃ B ⊆ Q \ V, 6*m/7-E-mass P' ≤ mass (B \ P') ∧ mass (B \ P') ≤ 6*m/7 := by
  obtain ⟨V,hv⟩ := first_pass (s := s) h (by linarith) (by linarith)
  obtain ⟨B,hb⟩ := sixth_second h hv hs hA hm hy hE hex hex'
  have hv' := remove_divisors (fun p h' => h.nonneg p (hv.1 h')) hp hv.2.1 hv.2.2.1
  have hb' := remove_divisors (fun p h' => h.nonneg p (mem_sdiff.mp (hb.1 h')).1)
    hp' hb.2.1 hb.2.2.1
  exact ⟨V,hv.1,hv'.1,hv'.2,B,hb.1,hb'.1,hb'.2⟩

#print axioms transfer
#print axioms leg
#print axioms symmetric_gate
#print axioms uniform_gate
#print axioms first_thin
#print axioms first_pass
#print axioms second_pass
#print axioms reserve
#print axioms third_divisor
#print axioms target_bound
#print axioms sixth_second
#print axioms sixth_peeled
end PrimeGap37.MissingMacro.GateAudit.Reserved

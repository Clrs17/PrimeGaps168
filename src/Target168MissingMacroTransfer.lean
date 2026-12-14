import Mathlib.Tactic

/-! Logarithms of the distinct prime divisors, at the physical scale log_x.
Source 93 hereditary-inner-region and its eighteenth test, source 94 J_X,
the actual F3 rows 24 and 67, and source 10 prime-factor test, order 3.
See research/dhl38/target168_missing_macro_transfer.md for the change of units.
-/

noncomputable section
open Finset
namespace PrimeGap37.MissingMacro

abbrev Root := Finset ℝ
def mass (D : Root) : ℝ := ∑ v ∈ D, v
def tail (D : Root) (u : ℝ) : ℝ := mass (D.filter (u ≤ ·))
def stepSize : ℝ := 1379373467 / 1966080000000000

/-- Physical parent tests used below. Negative H gives the low prefix for
every real threshold, while K is required only at actual retained marks. -/
structure Inner (D : Root) : Prop where
  low : 359898 * stepSize ≤ mass D
  high : mass D ≤ 0.26248
  cap : ∀ v ∈ D, v ≤ 141720 * stepSize
  lowPrefix : ∀ u, 2 * stepSize < u → u ≤ 393216 * stepSize - mass D →
    1.5 * u ≤ mass (D.filter (· < u))
  ktest : ∀ v ∈ D, 8 * stepSize < v → 1.2 * (0.26248 - mass D) < v →
    tail D v + 3*v - min 0.145 (max (1.16*v) (3*v-0.1543)) ≤
      0.26248 + (0.26248 - mass D)/5
  k18 : mass (D.filter (26000 * stepSize < ·)) ≤ 0.26248 - 65000 * stepSize

/-- Row bounds descend to the retained root by monotonicity. Upper and
lower roundings of the two actual rows are checked by the source script. -/
structure Outer (E : Root) : Prop where
  low : 0.26590 < mass E
  high : mass E ≤ 0.27540
  cap : ∀ v ∈ E, v ≤ 0.130673
  row67 : ∀ v ∈ E, 0.264139 < mass E → 0.011737 < v →
    tail E v + min (1.5*v) 0.145201 ≤ 0.275875
  row24 : ∀ v ∈ E, 0.267538 < mass E → 0.008338 < v →
    tail E v + min (1.5*v) 0.144625 ≤ 0.275875

/-- A skipped prime, or one copy of a prime shared by the two parents. -/
def Lost (D E Q : Root) (h : ℝ) : Prop :=
  (h ∈ D ∧ Q ⊆ D.erase h ∪ E) ∨ (h ∈ E ∧ Q ⊆ E.erase h ∪ D)

lemma mass_le {A B : Root} (hab : A ⊆ B) (pos : ∀ v ∈ B, 0 ≤ v) : mass A ≤ mass B :=
  sum_le_sum_of_subset_of_nonneg hab (fun v hv _ => pos v hv)

lemma union_price {A B Q : Root} (sub : Q ⊆ A ∪ B)
    (ha : ∀ v ∈ A, 0 ≤ v) (hb : ∀ v ∈ B, 0 ≤ v) :
    mass Q ≤ mass A + mass B := by
  have h := mass_le sub (by
    intro v hv
    exact (mem_union.mp hv).elim (ha v) (hb v))
  have hp : 0 ≤ mass (A ∩ B) := sum_nonneg (fun v hv => ha v (mem_inter.mp hv).1)
  have he : mass (A ∪ B) + mass (A ∩ B) = mass A + mass B :=
    sum_union_inter
  linarith

lemma erase_price {A B Q : Root} {h : ℝ} (hh : h ∈ A) (sub : Q ⊆ A.erase h ∪ B)
    (ha : ∀ v ∈ A, 0 ≤ v) (hb : ∀ v ∈ B, 0 ≤ v) :
    mass Q + h ≤ mass A + mass B := by
  have hu := union_price sub (fun v hv => ha v (mem_erase.mp hv).2) hb
  have he : mass (A.erase h) + h = mass A := sum_erase_add _ (fun v => v) hh
  linarith

lemma tail_price {D E Q : Root} {u : ℝ} (hu : 0 ≤ u) (sub : Q ⊆ D ∪ E) :
    tail Q u ≤ tail D u + tail E u := by
  unfold tail
  apply union_price
  · rw [← filter_union]
    exact filter_subset_filter _ sub
  · exact fun _ hv => hu.trans (mem_filter.mp hv).2
  · exact fun _ hv => hu.trans (mem_filter.mp hv).2

lemma lost_tail {D E Q : Root} {h u : ℝ} (hu : 0 ≤ u) (hlt : u ≤ h)
    (hd : h ∈ D) (hq : Q ⊆ D.erase h ∪ E) :
    tail Q u + h ≤ tail D u + tail E u := by
  unfold tail
  apply erase_price (mem_filter.mpr ⟨hd, hlt⟩)
  · intro v hv
    obtain ⟨hvq,hvu⟩ := mem_filter.mp hv
    rcases mem_union.mp (hq hvq) with ha | hb
    · obtain ⟨hne,hva⟩ := mem_erase.mp ha
      exact mem_union_left _ (mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hva,hvu⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hb,hvu⟩)
  · exact fun _ hv => hu.trans (mem_filter.mp hv).2
  · exact fun _ hv => hu.trans (mem_filter.mp hv).2

lemma after_mark {D : Root} {h u : ℝ} (hh : 0 < h) (hd : h ∈ D) (hlt : h < u) :
    tail D u + h ≤ tail D h := by
  have hm : h ∈ D.filter (h ≤ ·) := mem_filter.mpr ⟨hd, le_rfl⟩
  have he : mass ((D.filter (h ≤ ·)).erase h) + h = tail D h :=
    sum_erase_add _ (fun v => v) hm
  rw [← he]
  apply add_le_add_left
  apply mass_le
  · intro v hv
    obtain ⟨hv', hvu⟩ := mem_filter.mp hv
    exact mem_erase.mpr ⟨(hlt.trans_le hvu).ne', mem_filter.mpr ⟨hv', hlt.le.trans hvu⟩⟩
  · exact fun _ hv => hh.le.trans (mem_filter.mp (mem_erase.mp hv).2).2

lemma first_above (D : Root) (u : ℝ) :
    tail D u = 0 ∨ ∃ v ∈ D, u ≤ v ∧ tail D v = tail D u := by
  by_cases hs : (D.filter (u ≤ ·)).Nonempty
  · right
    let v := (D.filter (u ≤ ·)).min' hs
    have hvm : v ∈ D.filter (u ≤ ·) := min'_mem _ hs
    obtain ⟨hvd,hvu⟩ := mem_filter.mp hvm
    refine ⟨v,hvd,hvu,?_⟩
    have he : D.filter (v ≤ ·) = D.filter (u ≤ ·) := by
      ext w
      constructor
      · intro hw
        exact mem_filter.mpr ⟨(mem_filter.mp hw).1,hvu.trans (mem_filter.mp hw).2⟩
      · intro hw
        exact mem_filter.mpr ⟨(mem_filter.mp hw).1,min'_le _ _ hw⟩
    unfold tail
    rw [he]
  · left
    simp [tail, mass, not_nonempty_iff_eq_empty.mp hs]

lemma cap_tail {D : Root} {C u : ℝ} (hc : ∀ v ∈ D, v ≤ C) (hc0 : 0 ≤ C)
    (hu : 0.084 ≤ u) (ht : tail D 0.084 < 0.168) : tail D u ≤ C := by
  let F := D.filter (0.084 ≤ ·)
  have hsum : (F.card : ℝ) * 0.084 ≤ tail D 0.084 := by
    simpa [tail, mass, F] using
      (sum_le_sum (s := F) (f := fun _ => (0.084:ℝ)) (g := fun v => v)
        (fun _ hv => (mem_filter.mp hv).2))
  have hcard : F.card ≤ 1 := by
    by_contra! hn
    have hf : (2:ℝ) ≤ F.card := by exact_mod_cast hn
    linarith
  have hsub : D.filter (u ≤ ·) ⊆ F :=
    fun _ hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, hu.trans (mem_filter.mp hv).2⟩
  have hm : tail D u ≤ mass F := mass_le hsub
    (fun _ hv => le_trans (by norm_num : (0:ℝ) ≤ 0.084) (mem_filter.mp hv).2)
  have hub : mass F ≤ (F.card : ℝ) * C := by
    simpa [mass] using
      (sum_le_sum (s := F) (f := fun v => v) (g := fun _ => C)
        (fun v hv => hc v (mem_filter.mp hv).1))
  have hr : (F.card : ℝ) ≤ 1 := by exact_mod_cast hcard
  exact hm.trans (hub.trans (mul_le_of_le_one_left hc0 hr))

lemma Inner.gap {D : Root} (hi : Inner D) :
    0 ≤ 0.26248 - mass D ∧ 0.26248 - mass D < 0.009982 := by
  have hx := hi.low
  unfold stepSize at hx
  exact ⟨sub_nonneg.mpr hi.high, by linarith⟩

lemma Inner.strong {D : Root} (hi : Inner D) {u : ℝ}
    (hstep : 8 * stepSize < u) (hact : 1.2 * (0.26248 - mass D) < u) :
    tail D u ≤ 0.26248 + (0.26248 - mass D)/5 - min (1.84*u) 0.1543 := by
  rcases first_above D u with ht | ⟨v,hv,hvu,ht⟩
  · linarith [hi.gap.1, min_le_right (1.84*u) (0.1543:ℝ)]
  · have hk := hi.ktest v hv (hstep.trans_le hvu) (hact.trans_le hvu)
    have he := min_le_right (0.145:ℝ) (max (1.16*v) (3*v-0.1543))
    rcases max_choice (1.16*v) (3*v-0.1543) with h | h
    · linarith [min_le_left (1.84*u) (0.1543:ℝ)]
    · linarith [min_le_right (1.84*u) (0.1543:ℝ)]

lemma Inner.active {D : Root} (hi : Inner D) {u : ℝ} (hu : 0.0198 ≤ u) :
    tail D u ≤ 0.26248 + (0.26248 - mass D)/5 - min (1.84*u) 0.1543 := by
  apply hi.strong
  · unfold stepSize
    linarith
  · linarith [hi.gap.2]

lemma Inner.shortTail {D : Root} (hi : Inner D) {u : ℝ}
    (hu : 0.01030 < u) (hu' : u ≤ 0.03789) :
    tail D u ≤ 0.26248 - 1.5*u := by
  by_cases hs : u ≤ 393216 * stepSize - mass D
  · have hl := hi.lowPrefix u (by unfold stepSize; linarith) hs
    have he : mass (D.filter (· < u)) + tail D u = mass D := by
      simpa [mass,tail,not_lt] using
        (sum_filter_add_sum_filter_not D (fun v => v < u) (fun v => v))
    linarith [hi.high]
  · have he := hi.strong (u:=u) (by unfold stepSize; linarith)
      (by unfold stepSize at hs; linarith [hi.gap.2,hi.high])
    rw [min_eq_left (by linarith : 1.84*u ≤ 0.1543)] at he
    unfold stepSize at hs
    linarith [hi.high,hi.gap.2]

lemma Inner.eighteenth {D : Root} (hi : Inner D) {h : ℝ} (hh : 0.0198 < h) :
    tail D h ≤ 0.26248 - 0.04560 := by
  have hh' : 26000 * stepSize < h := by unfold stepSize; linarith
  have hk := hi.k18
  have ht : 0.26248 - 65000 * stepSize ≤ 0.26248 - 0.04560 := by
    unfold stepSize
    norm_num
  refine le_trans ?_ (hk.trans ht)
  apply mass_le
  · exact fun _ hv => mem_filter.mpr ⟨(mem_filter.mp hv).1,hh'.trans_le (mem_filter.mp hv).2⟩
  · intro v hv
    exact le_trans (by unfold stepSize; norm_num : (0:ℝ) ≤ 26000*stepSize)
      (mem_filter.mp hv).2.le

lemma Outer.row {E : Root} (ho : Outer E) {u : ℝ}
    (hu : 0.01030 < u) (ha : 0.011737 < u ∨ 0.267538 < mass E) :
    tail E u ≤ 0.275875 - min (1.5*u) 0.144625 := by
  rcases first_above E u with ht | ⟨v,hv,hvu,ht⟩
  · linarith [min_le_right (1.5*u) (0.144625:ℝ)]
  · rcases ha with h | h
    · have he := ho.row67 v hv (by linarith [ho.low]) (h.trans_le hvu)
      linarith [min_le_min (by linarith : 1.5*u ≤ 1.5*v)
        (by norm_num : (0.144625:ℝ) ≤ 0.145201)]
    · have he := ho.row24 v hv h (by linarith)
      linarith [min_le_min (by linarith : 1.5*u ≤ 1.5*v)
        (le_refl (0.144625:ℝ))]

lemma Outer.shortTail {E : Root} (ho : Outer E) {u : ℝ}
    (hu : 0.01030 < u) (ha : 0.011737 < u ∨ 0.267538 < mass E)
    (hu' : u ≤ 0.084) : tail E u ≤ 0.275875 - 1.5*u := by
  simpa [min_eq_left (by linarith : 1.5*u ≤ 0.144625)] using ho.row hu ha

lemma large {D E Q : Root} (hi : Inner D) (ho : Outer E) {u : ℝ}
    (hu : 0.084 < u) (huq : u ∈ Q) (hq : Q ⊆ D ∪ E) :
    3*u + tail Q u ≤ 0.528389 := by
  have hd : ∀ v ∈ D, v ≤ 0.099429 := by
    intro v hv
    have hx := hi.cap v hv
    unfold stepSize at hx
    linarith
  have hd' := hi.active (u:=0.084) (by norm_num)
  norm_num at hd'
  have he' := ho.shortTail (u:=0.084) (by norm_num) (.inl (by norm_num)) le_rfl
  have hd0 := cap_tail hd (by norm_num) hu.le (by linarith [hi.gap.2])
  have he0 := cap_tail ho.cap (by norm_num) hu.le (by linarith)
  have h := tail_price (by linarith : 0 ≤ u) hq
  by_cases hc : u ≤ 0.099429
  · linarith
  · have hz : tail D u = 0 := by
      rcases first_above D u with hz | ⟨v,hv,hvu,_⟩
      · exact hz
      · exact (hc (hvu.trans (hd v hv))).elim
    rcases mem_union.mp (hq huq) with hud | hue
    · exact (hc (hd u hud)).elim
    · linarith [ho.cap u hue]

lemma Lost.sub {D E Q : Root} {h : ℝ} (hl : Lost D E Q h) : Q ⊆ D ∪ E := by
  intro v hv
  rcases hl with ⟨_,hq⟩ | ⟨_,hq⟩
  · rcases mem_union.mp (hq hv) with ha | hb
    · exact mem_union_left _ (mem_erase.mp ha).2
    · exact mem_union_right _ hb
  · rcases mem_union.mp (hq hv) with ha | hb
    · exact mem_union_right _ (mem_erase.mp ha).2
    · exact mem_union_left _ hb

lemma Lost.total {D E Q : Root} {h : ℝ} (hl : Lost D E Q h)
    (hd : ∀ v ∈ D, 0 ≤ v) (he : ∀ v ∈ E, 0 ≤ v) :
    mass Q + h ≤ mass D + mass E := by
  rcases hl with ⟨hh,hs⟩ | ⟨hh,hs⟩
  · exact erase_price hh hs hd he
  · rw [add_comm (mass D)]
    exact erase_price hh hs he hd

lemma Lost.low {D E Q : Root} {h u : ℝ} (hl : Lost D E Q h) (hu : 0 ≤ u)
    (huh : u ≤ h) : tail Q u + h ≤ tail D u + tail E u := by
  rcases hl with ⟨hh,hs⟩ | ⟨hh,hs⟩
  · exact lost_tail hu huh hh hs
  · rw [add_comm (tail D u)]
    exact lost_tail hu huh hh hs

set_option maxHeartbeats 900000 in
theorem width_sum {D E Q : Root} {u h : ℝ}
    (hi : Inner D) (ho : Outer E) (hl : Lost D E Q h)
    (ht : mass Q + h ≤ mass D + mass E) (hh : 0.0198 < h)
    (hs : 0.49999 ≤ mass Q) (huq : u ∈ Q)
    (hu : 0.01030 < u) (ha : 0.011737 < u ∨ 0.267538 < mass E) :
    3*u + tail Q u + mass Q / 2 ≤ 0.787429 := by
  have hm : mass Q ≤ 0.51808 := by linarith [ho.high,hi.high]
  have hg : h ≤ 0.03789 := by linarith [ho.high,hi.high]
  have hp : 0 ≤ u := by linarith
  have hsum := tail_price hp hl.sub
  by_cases hlu : u ≤ h
  · have hda := hi.shortTail hu (hlu.trans hg)
    have hea := ho.shortTail hu ha (by linarith)
    linarith [hl.low hp hlu]
  by_cases hsml : u ≤ 0.032
  · have hea := ho.shortTail hu ha (by linarith)
    rcases hl with ⟨hd,_⟩ | ⟨he,_⟩
    · have hd' := after_mark (by linarith : 0 < h) hd (lt_of_not_ge hlu)
      linarith [hi.eighteenth hh]
    · have he' := after_mark (by linarith : 0 < h) he (lt_of_not_ge hlu)
      have hda := hi.active (by linarith : 0.0198 ≤ u)
      rw [min_eq_left (by linarith : 1.84*u ≤ 0.1543)] at hda
      have heb := ho.shortTail (by linarith : 0.01030 < h) (.inl (by linarith))
        (by linarith)
      linarith [ho.high]
  by_cases hmid : u ≤ 0.084
  · have hea := ho.shortTail hu ha hmid
    have hda := hi.active (by linarith : 0.0198 ≤ u)
    have hb : 1.5*u + 0.01088 ≤ min (1.84*u) 0.1543 := by
      exact le_min (by linarith) (by linarith)
    linarith [hi.high,ho.high]
  linarith [large hi ho (lt_of_not_ge hmid) huq hl.sub]

def width (l : ℝ) := 0.78744 - 1.5*l
def level (l : ℝ) := l + 0.00002
def omega (l : ℝ) := (level l - 0.5)/2

/-- Logarithmic form of the sufficient order-three divisor condition, with
one common width for the entire modulus cell, including the wheel retreat. -/
theorem transferred {D E Q : Root} {h l : ℝ}
    (hi : Inner D) (ho : Outer E) (hl : Lost D E Q h)
    (hd : ∀ v ∈ D, 0 ≤ v) (he : ∀ v ∈ E, 0 ≤ v)
    (hh : 0.0198 < h) (hs : 0.49999 ≤ mass Q)
    (ha : l ≤ mass Q) (hb : mass Q < l + 0.00001) :
    0 < omega l ∧ 0.01032 ≤ width l ∧
    240 * omega l + 80 * width l < 3 ∧
    mass Q + 0.000005 ≤ level l - 0.000004 ∧
    ∀ u ∈ Q, width l < u → 3*u ≤ width l + mass (Q.filter (· < u)) := by
  have ht := hl.total hd he
  have hm : mass Q ≤ 0.51808 := by linarith [hi.high,ho.high]
  have hw : 0.01032 ≤ width l := by unfold width; linarith
  refine ⟨?_,hw,?_,?_,?_⟩
  · unfold omega level
    linarith
  · unfold omega level width
    linarith
  · unfold level
    linarith
  · intro u huq hu
    have hact : 0.011737 < u ∨ 0.267538 < mass E := by
      by_cases hx : 0.267538 < mass E
      · exact .inr hx
      · left
        unfold width at hu
        linarith [hi.high]
    have ht' := width_sum hi ho hl ht hh hs huq (by linarith) hact
    have heq : mass (Q.filter (· < u)) + tail Q u = mass Q := by
      simpa [mass,tail,not_lt] using
        (sum_filter_add_sum_filter_not Q (fun v => v < u) (fun v => v))
    unfold width
    linarith

#print axioms first_above
#print axioms Inner.eighteenth
#print axioms large
#print axioms width_sum
#print axioms transferred

end PrimeGap37.MissingMacro

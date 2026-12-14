import Target168TwoSelections

/-! target168_determinant_f3.md §1, with the same distinct-prime root sets
as the actual K' and P tests. We can choose three disjoint divisors with
three separate shortfalls. The two dispersion splits are independent. -/
noncomputable section
open Finset
namespace PrimeGap37.MissingMacro

def ThirdTest (Q : Root) (f : ℝ) : Prop :=
  ∀ p ∈ Q, f < p → 3*p ≤ f + below Q p

theorem thirdTest_wheel {Q W : Root} {f : ℝ} (h : ThirdTest Q f)
    (hsm : ∀ w ∈ W, w ≤ f) (h0 : ∀ w ∈ Q ∪ W, 0 ≤ w) :
    ThirdTest (Q ∪ W) f := by
  intro p hp hl
  rcases mem_union.mp hp with hq | hw
  · have hle : below Q p ≤ below (Q ∪ W) p :=
      mass_le (filter_subset_filter _ subset_union_left)
        (fun v hv => h0 v (mem_filter.mp hv).1)
    linarith [h p hq hl]
  · linarith [hsm p hw]

theorem three_disjoint {Q : Root} {s t u d e f : ℝ}
    (hQ : ∀ v ∈ Q, 0 ≤ v) (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hmax : s+t+u ≤ mass Q) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (h1 : Thin Q d) (h2 : PairTest Q e) (h3 : ThirdTest Q f) :
    ∃ A ⊆ Q, s-d ≤ mass A ∧ mass A ≤ s ∧
    ∃ B ⊆ Q \ A, t-e ≤ mass B ∧ mass B ≤ t ∧
    ∃ C ⊆ (Q \ A) \ B, u-f ≤ mass C ∧ mass C ≤ u := by
  obtain ⟨A,ha,ha1,ha2,hp⟩ := take_once hs (by linarith) hd h1
  have hsub : ∀ p ∈ Q \ A, 0 ≤ p :=
    fun p h => hQ p (mem_sdiff.mp h).1
  have hthin : Thin (Q \ A) e := by
    intro p hh
    by_cases h : e < p
    · linarith [h2 p (mem_sdiff.mp hh).1 h,hp p hh,below_sdiff ha p]
    · have h0 : 0 ≤ below (Q \ A) p :=
        sum_nonneg (fun v h' => hsub v (mem_filter.mp h').1)
      linarith
  have hpair : PairTest (Q \ A) f := by
    intro p hh h
    linarith [h3 p (mem_sdiff.mp hh).1 h,hp p hh,below_sdiff ha p]
  have hm : mass (Q \ A) + mass A = mass Q := sum_sdiff ha
  exact ⟨A,ha,ha1,ha2,take_twice hsub ht hu (by linarith) he hf hthin hpair⟩

/-- The total unallocated mass is the maximum in (1) of the F3 note. -/
def unallocated (u v T c : ℝ) := max (max (16*c) v) (u-3*T+14*c)

theorem three_targets {u v T W c d e f : ℝ}
    (hc : 0 ≤ c) (hu : 16*c < u) (hv : v < u)
    (ht : 8*c < T) (hw : unallocated u v T c+d+e+f+0.000005 < W+T-8*c) :
    ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+y+z ≤ u-v ∧
      x+2*c < T ∧ y+4*c < T ∧ z+8*c < T ∧
      16*c < u-(x+y+z) ∧ u-(x+y+z)+d+e+f < W+T-8*c := by
  let b := unallocated u v T c
  have hb : b < u :=
    max_lt (max_lt hu hv) (by linarith)
  have h₁ : 16*c ≤ b := le_trans (le_max_left _ _) (le_max_left _ _)
  have h₂ : v ≤ b := le_trans (le_max_right _ _) (le_max_left _ _)
  have h₃ : u-3*T+14*c ≤ b := le_max_right _ _
  let m := b + min ((u-b)/2) 0.000001
  have h₄ : b < m := lt_add_of_pos_right b (lt_min (by linarith) (by norm_num))
  have h₅ : m < u := by
    have h := min_le_left ((u-b)/2) (0.000001 : ℝ)
    unfold m
    linarith
  have h₆ : m ≤ b+0.000001 := add_le_add_right (min_le_right _ _) _
  let r := (u-m)/(3*T-14*c)
  have hp : 0 < 3*T-14*c := by linarith
  have hr : 0 < r := div_pos (by linarith) hp
  have hr' : r < 1 := (div_lt_one hp).2 (by linarith)
  have hs : r*(3*T-14*c) = u-m := div_mul_cancel₀ _ hp.ne'
  have hsum : r*(T-2*c)+r*(T-4*c)+r*(T-8*c) = u-m := by linarith
  have hi (w : ℝ) (hl : 0 < w) : r*w < w := by
    simpa using mul_lt_mul_of_pos_right hr' hl
  refine ⟨r*(T-2*c),r*(T-4*c),r*(T-8*c),
    mul_nonneg hr.le (by linarith),mul_nonneg hr.le (by linarith),
    mul_nonneg hr.le (by linarith),by linarith,?_,?_,?_,by linarith,?_⟩
  · linarith [hi (T-2*c) (by linarith)]
  · linarith [hi (T-4*c) (by linarith)]
  · linarith [hi (T-8*c) (by linarith)]
  · change b+d+e+f+0.000005 < W+T-8*c at hw
    linarith

theorem determinant_witnesses {Q : Root} {u v T W c d e f : ℝ}
    (hQ : ∀ w ∈ Q, 0 ≤ w) (hm : mass Q = u-v)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (h1 : Thin Q d) (h2 : PairTest Q e) (h3 : ThirdTest Q f)
    (hc : 0 ≤ c) (hu : 16*c < u) (hv : v < u)
    (ht : 8*c < T) (hw : unallocated u v T c+d+e+f+0.000005 < W+T-8*c) :
    ∃ A ⊆ Q, ∃ B ⊆ Q \ A, ∃ D ⊆ (Q \ A) \ B,
      mass A+2*c < T ∧ mass B+4*c < T ∧ mass D+8*c < T ∧
      16*c < u-(mass A+mass B+mass D) ∧
      u-(mass A+mass B+mass D) < W+T-8*c := by
  obtain ⟨x,y,z,hx,hy,hz,hxyz,hx',hy',hz',hl,hh⟩ := three_targets hc hu hv ht hw
  rw [← hm] at hxyz
  obtain ⟨A,ha,ha1,ha2,B,hb,hb1,hb2,D,hd',hd1,hd2⟩ :=
    three_disjoint hQ hx hy hz hxyz hd he hf h1 h2 h3
  exact ⟨A,ha,B,hb,D,hd',by linarith,by linarith,by linarith,by linarith,by linarith⟩

#print axioms thirdTest_wheel
#print axioms three_disjoint
#print axioms three_targets
#print axioms determinant_witnesses
end PrimeGap37.MissingMacro

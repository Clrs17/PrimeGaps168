import Mathlib
import target168_outer_fibre

/-! Section 1 of target168_uppercost_price.md.  The retained and erased
lists are physical fragment masses, with repetitions.  The gate predicate
accounts only for its use in the exterior square, not in distribution.
The 98 source-row comparisons are checked in target168_uppercost_price.py. -/

noncomputable section
namespace PrimeGap37.UpperCostFibre
open PrimeGap174.OuterFibre

def gates : List ℕ :=
  [1,2,4,8,16,32,64,100,150,200,300,450,650,900,1200,1600,2000,2600,5200]

def linked (a : ℕ) : List ℕ → Bool
  | [] => decide (10400 ≤ 2*a)
  | b :: s => decide (b ≤ 2*a) && linked b s

private theorem coverAux (a : ℕ) (s : List ℕ) (p : ℝ) (hl : linked a s)
    (ha : a ≤ p) (hp : p ≤ 10400) :
    ∃ b ∈ a :: s, (b:ℝ) ≤ p ∧ p ≤ 2*b := by
  induction s generalizing a with
  | nil =>
    simp [linked] at hl
    refine ⟨a,by simp,ha,hp.trans ?_⟩
    exact_mod_cast hl
  | cons b s ih =>
    simp only [linked, Bool.and_eq_true,decide_eq_true_eq] at hl
    by_cases h : p ≤ 2*a
    · exact ⟨a,by simp,ha,h⟩
    · have hb : (b:ℝ) ≤ 2*a := by exact_mod_cast hl.1
      obtain ⟨c,hc,hu,hv⟩ := ih b hl.2 (hb.trans (le_of_not_ge h))
      exact ⟨c,List.mem_cons_of_mem _ hc,hu,hv⟩

theorem gate_cover (p : ℝ) (hp : 0.000001 ≤ p) (hq : p ≤ 0.0104) :
    ∃ b ∈ gates, (b:ℝ) / 1000000 ≤ p ∧ p ≤ 2 * (b / 1000000 : ℝ) := by
  obtain ⟨b,hb,hu,hv⟩ :=
    coverAux 1 gates.tail (1000000*p) (by decide) (by norm_num; linarith) (by linarith)
  exact ⟨b,hb,by linarith,by linarith⟩

theorem tail_anti (Y : List ℝ) (hn : ∀ t ∈ Y, 0 ≤ t) {p q : ℝ} (h : p ≤ q) :
    tail q Y ≤ tail p Y := by
  induction Y with
  | nil => simp [tail]
  | cons a Y ih =>
    have ha := hn a (by simp)
    have hu := ih (fun t ht => hn t (by simp [ht]))
    by_cases hq : q ≤ a
    · simpa [tail,hq,h.trans hq] using add_le_add_right hu a
    · by_cases hp : p ≤ a
      · simpa [tail,hp,hq] using (show tail q Y ≤ a + tail p Y by linarith)
      · simpa [tail,hp,hq] using hu

def good (Y : List ℝ) : Prop :=
  ∀ b ∈ gates, tail (b/1000000 : ℝ) Y + 3*(b/1000000 : ℝ) ≤ Y.sum

theorem low_tail (Y D : List ℝ) (hY : ∀ t ∈ Y, 0 ≤ t) (hD : ∀ t ∈ D, 0 ≤ t)
    (hg : good Y) (hz : Y.sum + D.sum ≤ 0.2758746934)
    (p : ℝ) (hp : 0.000001 ≤ p) (hq : p ≤ 0.0104) :
    tail p (Y ++ D) + 1.5*p ≤ 0.2758746934 := by
  obtain ⟨b,hb,hu,hv⟩ := gate_cover p hp hq
  rw [tail_append]
  linarith [hg b hb,tail_anti Y hY hu,tail_le_sum p D hD]

structure OuterRow where
  three : Bool
  a : ℝ
  xi : ℝ
  A : ℝ
  C : ℝ
  L : ℝ

def OuterRow.penalty (r : OuterRow) (p : ℝ) : ℝ :=
  if r.three then min (1.5*p) r.L else p

def OuterRow.passes (r : OuterRow) (s : List ℝ) : Prop :=
  r.a < s.sum → ∀ p ∈ s, r.xi < p →
    tail p s + r.penalty p ≤ r.A ∧ (r.three → 3*p - r.penalty p ≤ r.C)

def new25 : OuterRow where
  three := true
  a := 328151065974454387713721511190596220649 /
       1231389632444836607506059382800000000000
  xi := 11558294471119938018827764352929120871 /
        1231389632444836607506059382800000000000
  A := 181042110669379 / 656247500000000
  C := 40 / 23 * (20714867135137 / 142662500000000)
  L := 20714867135137 / 142662500000000

def OuterRow.checked (r : OuterRow) : Prop :=
  0.000001 < r.xi ∧ new25.A ≤ r.A ∧
    (r.three → 0.1446 ≤ r.L ∧ 0.2491 ≤ r.C ∧ r.L-new25.L ≤ r.A-new25.A)

theorem anchor_bounds :
    new25.a < 0.26720 ∧ new25.xi < 0.0104 ∧
    0.2758746934 < new25.A ∧ 0.130673 < new25.L := by
  norm_num [new25]

private theorem no_restored_mark (Y D : List ℝ)
    (hD : ∀ t ∈ D, 0 ≤ t) (hy : 0.26720 < Y.sum)
    (hz : Y.sum + D.sum ≤ 0.2758746934) (p : ℝ) (hp : 0.0104 < p) :
    (p ∈ Y ++ D → p ∈ Y) ∧ tail p (Y ++ D) = tail p Y := by
  have hs : ∀ t ∈ D, t < p := by
    intro t ht
    have h : t ≤ D.sum := by simpa using List.single_le_sum hD t ht
    linarith
  constructor
  · intro h
    exact (List.mem_append.mp h).resolve_right (fun h' => (lt_irrefl p) (hs p h'))
  · have he : D.filter (fun t => decide (p ≤ t)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro t ht
      simp [not_le.mpr (hs t ht)]
    rw [tail_append]
    simp [tail,he]

theorem high_penalty (r : OuterRow) (hr : r.checked)
    (p : ℝ) (hp : 0 < p) (hc : p ≤ 0.130673) :
    r.penalty p - new25.penalty p ≤ r.A - new25.A := by
  have hA := hr.2.1
  have hL := anchor_bounds.2.2.2
  have hn : new25.penalty p = min (1.5*p) new25.L := rfl
  rw [hn,OuterRow.penalty]
  by_cases ht : r.three
  · rw [ite_eq_left ht]
    have h := (hr.2.2 ht).2.2
    rcases le_total (1.5*p) new25.L with he|he
    · rw [min_eq_left he]
      linarith [min_le_left (1.5*p) r.L]
    · rw [min_eq_right he]
      linarith [min_le_right (1.5*p) r.L]
  · rw [ite_eq_right ht]
    have : p ≤ min (1.5*p) new25.L := le_min (by linarith) (by linarith)
    linarith

theorem whole_fibre (Y D E : List ℝ) (hg : good Y) (hY : ∀ t ∈ Y, 0 ≤ t)
    (hD : ∀ t ∈ D, 0 ≤ t) (hE : ∀ t ∈ E, 0 ≤ t)
    (hy : 0.26720 < Y.sum) (hz : Y.sum + D.sum ≤ 0.2758746934)
    (hz' : Y.sum + E.sum ≤ 0.2758746934)
    (hcap : ∀ p ∈ Y ++ D, p ≤ 0.130673)
    (he : new25.passes (Y ++ E)) (r : OuterRow) (hr : r.checked) :
    r.passes (Y ++ D) := by
  intro _ p hmem hmark
  obtain ⟨ha,hxi,hA,_⟩ := anchor_bounds
  have hc := hcap p hmem
  have hp := hr.1.trans hmark
  constructor
  · by_cases hq : p ≤ 0.0104
    · have hl := low_tail Y D hY hD hg hz p hp.le hq
      have hpen : r.penalty p ≤ 1.5*p := by
        unfold OuterRow.penalty
        split
        · exact min_le_left _ _
        · linarith
      linarith [hr.2.1]
    · have hhi := lt_of_not_ge hq
      obtain ⟨hmem',hD'⟩ := no_restored_mark Y D hD hy hz p hhi
      have hE' := (no_restored_mark Y E hE hy hz' p hhi).2
      have hactive : new25.a < (Y ++ E).sum := by
        rw [List.sum_append]
        linarith [show 0 ≤ E.sum from List.sum_nonneg hE]
      have hgood := (he hactive p (List.mem_append.mpr (Or.inl (hmem' hmem)))
        (hxi.trans hhi)).1
      rw [hE'] at hgood
      rw [hD']
      linarith [high_penalty r hr p (by linarith) hc]
  · intro ht
    obtain ⟨hL,hC,_⟩ := hr.2.2 ht
    rw [OuterRow.penalty,ite_eq_left ht]
    rcases le_total (1.5*p) r.L with hl|hl
    · rw [min_eq_left hl]
      linarith
    · rw [min_eq_right hl]
      linarith

#print axioms gate_cover
#print axioms tail_anti
#print axioms low_tail
#print axioms anchor_bounds
#print axioms high_penalty
#print axioms whole_fibre
end PrimeGap37.UpperCostFibre

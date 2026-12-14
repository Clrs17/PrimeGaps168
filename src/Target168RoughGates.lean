import Target168GateAuditReserved

/-! Actual projected mother, erasure and physical LCM tests for
    target168_rough_tail.md. All thresholds are in log_x units. -/
noncomputable section
open Finset
namespace PrimeGap37.MissingMacro.RoughGates
open GateAudit.Reserved

def big (D : Root) (a : ℝ) := mass (D.filter (a < ·))

def mother (D : Root) : Prop :=
  (∀ w ∈ D, w ≤ 0.1499) ∧
  big D 0.047 ≤ 0.178 ∧ big D 0.033 ≤ 0.1919 ∧
  big D 0.018 ≤ 0.2129 ∧ big D 0.009 ≤ 0.2354

def q (j : ℕ) : ℝ := 0.009 * (5/6:ℝ)^j

def smallOK (D : Root) : Prop :=
  ∀ j < 45, big D (q (j+1)) + 1.5*q j ≤ mass D

def usable (D : Root) : Prop := mother D ∧ smallOK D

theorem q_succ (j : ℕ) : q (j+1) = 5/6 * q j := by
  rw [q,q,pow_succ]
  ring

theorem q_base : q 0 = 0.009 := by norm_num [q]

theorem q_pos (j : ℕ) : 0 < q j := by unfold q; positivity

theorem q_end : q 45 < 0.000003 := by norm_num [q]

theorem band {p : ℝ} (hl : 0.000003 < p) (hu : p ≤ 0.009) :
    ∃ j < 45, q (j+1) < p ∧ p ≤ q j := by
  have ex : ∃ j : ℕ, q (j+1) < p := ⟨44,q_end.trans hl⟩
  let j := Nat.find ex
  have hj : j ≤ 44 := Nat.find_min' ex (show q (44+1) < p from q_end.trans hl)
  refine ⟨j,by omega,Nat.find_spec ex,?_⟩
  by_cases he : j=0
  · rwa [he,q_base]
  · have h : j-1 < j := by omega
    have hh : ¬q (j-1+1) < p := Nat.find_min ex h
    rw [Nat.sub_add_cancel (by omega)] at hh
    exact not_lt.mp hh

theorem tail_down (D : Root) {a p : ℝ} (ha : 0 ≤ a) (hp : a < p) :
    tail D p ≤ big D a := by
  unfold tail big mass
  apply sum_le_sum_of_subset_of_nonneg
  · intro w hw
    exact mem_filter.mpr ⟨(mem_filter.mp hw).1,hp.trans_le (mem_filter.mp hw).2⟩
  · intro v hv _
    exact ha.trans (mem_filter.mp hv).2.le

theorem big_mono {D E : Root} {p : ℝ} (hp : 0 ≤ p) (he : E ⊆ D) :
    big E p ≤ big D p := by
  unfold big mass
  apply sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ he)
  intro v hv _
  exact hp.trans (mem_filter.mp hv).2.le

theorem erasure {D E : Root} (h : mother D) (he : E ⊆ D) : mother E := by
  rcases h with ⟨cap,a,b,c,d⟩
  exact ⟨fun w hw => cap w (he hw),
    (big_mono (by norm_num : (0:ℝ) ≤ 0.047) he).trans a,
    (big_mono (by norm_num : (0:ℝ) ≤ 0.033) he).trans b,
    (big_mono (by norm_num : (0:ℝ) ≤ 0.018) he).trans c,
    (big_mono (by norm_num : (0:ℝ) ≤ 0.009) he).trans d⟩

theorem tiny {D : Root} (h : smallOK D) {p : ℝ} (hl : 0.000003 < p) (hu : p ≤ 0.009) :
    tail D p + 1.5*p ≤ mass D := by
  obtain ⟨j,hj,hp,hq⟩ := band hl hu
  linarith [h j hj,tail_down D (q_pos _).le hp]

theorem medium {D : Root} (h : mother D) {p : ℝ} (hl : 0.009 < p) (hu : p ≤ 0.047) :
    tail D p + 1.5*p ≤ 0.2624 := by
  rcases h with ⟨_,_,a,b,c⟩
  rcases le_or_gt p 0.018 with h1|h1
  · linarith [tail_down D (by norm_num) hl]
  rcases le_or_gt p 0.033 with h2|h2
  · linarith [tail_down D (by norm_num) h1]
  · linarith [tail_down D (by norm_num) h2]

theorem ready {D E : Root} (d : usable D) (e : usable E) {H A : ℝ}
    (hH : 0.52496 ≤ H) (hde : mass D + mass E ≤ H) :
    GateAudit.Reserved.Parents D E H A 0.000003 := by
  intro p hp hl
  have cap : p ≤ 0.15 := by
    rcases mem_union.mp hp with h|h
    · linarith [d.1.1 p h]
    · linarith [e.1.1 p h]
  rcases le_or_gt p 0.009 with h|h
  · exact ⟨cap,Or.inl (by linarith [tiny d.2 hl h,tiny e.2 hl h])⟩
  rcases le_or_gt p 0.047 with u|u
  · exact ⟨cap,Or.inl (by linarith [medium d.1 h u,medium e.1 h u])⟩
  · exact uniform_gate (by linarith) cap (fun w hw _ => by linarith [d.1.1 w hw])
      (fun w hw _ => by linarith [e.1.1 w hw])
      ((tail_down D (by norm_num) u).trans d.1.2.1)
      ((tail_down E (by norm_num) u).trans e.1.2.1)

theorem actual_gate {D E Q W : Root} (d : usable D) (e : usable E) {H A : ℝ}
    (hH : 0.52496 ≤ H) (hde : mass D + mass E ≤ H)
    (hq : Q ⊆ D ∪ E) (hw : ∀ w ∈ W, w ≤ 0.000003) :
    Gate (Q ∪ W) H A 0.000003 :=
  GateAudit.Reserved.transfer (by norm_num) (ready d e hH hde) hq hw

#print axioms q_succ
#print axioms q_base
#print axioms q_pos
#print axioms q_end
#print axioms band
#print axioms tail_down
#print axioms big_mono
#print axioms erasure
#print axioms tiny
#print axioms medium
#print axioms ready
#print axioms actual_gate
end PrimeGap37.MissingMacro.RoughGates

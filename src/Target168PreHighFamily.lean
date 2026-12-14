import Target168PreHighActual
/-! Uniform selection of one actual splitting per full modulus, before
all initial Fourier frequencies, on every nonempty bare micro-window. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT Helmert GateAuditFrozen RoughChoice PreU
open GateAuditCenter (Test)
open RoughSchedule (read)
open GateAuditOrdinary (physical)
variable {X j k q a : ℕ} {T : Test} {i : Box.Owner} {l m : ℝ}

open PrePoisson
theorem live_family (hl : ExtY.Legal T j k) (i : Box.Owner)
    (hr : (actualRow T).1 ≤ 534000) :
    ∀ᶠ X : ℕ in atTop, ∀ (ω : ExtY.Colour X (Mass.W H X) i) (a : ℕ),
    ExtY.Projects (root X) ω a →
    ∀ (l m : ℝ) (Q : Finset ℕ), Q.Nonempty → Q ⊆ middleModuli i j k X l →
    0.499986 ≤ l → 0 ≤ m → m ≤ read (actualRow T).2.2.1+micro →
    MicroGap (read (actualRow T).1) l ∧
    (∀ q ∈ positives Q, (q.val:ℝ) < (X:ℝ)^(0.539:ℝ) ∧ a.Coprime q.val) ∧
    Nonempty (Family X (read (actualRow T).1) (read (actualRow T).2.2.1)
      (read (actualRow T).2.2.2.2) l m (positives Q)) := by
  filter_upwards [PreFRO.live_facts_eventually,eventually_gt_atTop 1] with X h hx
  intro ω a ha l m Q hn hq hl' hm hu
  have Hq := (h T i j k hl ω a ha).2
  obtain ⟨q,hmem⟩ := hn
  have hq0 := mem_filter.mp (hq hmem)
  have hG := (at_live hx hl (Hq q hq0.1) hq0.2).1
  have hf (p : positives Q) := Hq p.val.val
    (mem_filter.mp (hq ((mem_positives Q _).mp p.property))).1
  have hfl (p : positives Q) : bareFloor X p.val.val = l :=
    (mem_filter.mp (hq ((mem_positives Q _).mp p.property))).2
  refine ⟨hG,fun p hp => ⟨(hf ⟨p,hp⟩).level_lt,(hf ⟨p,hp⟩).unit⟩,?_⟩
  exact ⟨⟨fun p => ⟨X,p.val.val,hx,(hf p).squarefree⟩,
    fun p => Classical.choice (original_selection hx hl (hf p) (hfl p) hl' hr hm hu),
    fun _ => rfl, fun _ => rfl, fun p => (hf p).le_sq,
    fun p => (at_live hx hl (hf p) (hfl p)).2.2.1⟩⟩

#print axioms live_family

end PrimeGap37.PreDiv
end


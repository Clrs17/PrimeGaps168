import Target168PreSMarkSettlement
import Target168PreUXTriBasic
/-! Match the actual qStoppedMark used by others_real to
the S settlement. The equality is only needed on the shifted
window for X ≥ 168, and squarefreeness is not dropped. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open PreUX PreTag Helmert GateAuditFrozen RoughChoice UnifiedError
open GateAuditCenter (Test)
open Helmert.Box (Owner)
set_option maxHeartbeats 1600000
variable {X j k : ℕ} {T : Test}

theorem mark_link (t : ℕ) (hx : 168 ≤ X) (i : Owner) (q a : ℕ) :
    discrepancy (ExtY.interval i X) (markCore (.single (t+1)) X) q a =
    discrepancy (ExtY.interval i X) (markSource (t+1) X) q a := by
  rw [discrepancy_eq,discrepancy_eq]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨h1,h2⟩ := window_bounds hm hx
  have he : markSource (t+1) X m = markCore (.single (t+1)) X m := by
    rw [markSource,mark_stop (Nat.succ_pos t) (by omega) (by omega) h2]
    rfl
  rw [he]

theorem mark_core_paid (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : ExtY.Legal T j k) (i : Owner) (e b : ℕ)
    (K : ℝ) (hk : 0 < K) (he : degree 4 b 39 ≤ e) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ProgressionMoment X 4 b K →
    ∀ (ω : ExtY.Colour X (Mass.W H X) i) (a : ℕ), ExtY.Projects (root X) ω a →
      (∑ q ∈ moduli i j k X, weight q *
        |discrepancy (ExtY.interval i X) (markCore T X) q a|) ≤ C*X/(Real.log X)^39 := by
  by_cases h : ∃ t : ℕ, T = .single (t+1)
  · obtain ⟨t,rfl⟩ := h
    obtain ⟨C,hC,hp⟩ := mark_source_paid hDK (Nat.succ_pos t) hl i e b K hk he
    refine ⟨C,hC,?_⟩
    filter_upwards [hp,eventually_ge_atTop 168] with X hy hx
    intro hM ω a ha
    simp_rw [mark_link t hx]
    exact hy hM ω a ha
  refine ⟨1,zero_lt_one,Eventually.of_forall ?_⟩
  intro X _ ω a _
  have hz : markCore T X = fun _ => 0 := by
    funext n
    cases T with
    | inner | last => simp [markCore]
    | single r =>
      cases r with
      | zero => simp [markCore]
      | succ t => exact (h ⟨t,rfl⟩).elim
  simp only [hz,discrepancy_eq,mul_zero,sum_const_zero,abs_zero]
  have hL := Real.log_natCast_nonneg X
  positivity

#print axioms mark_link
#print axioms mark_core_paid
end PrimeGap37.PreX
end

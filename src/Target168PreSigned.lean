import Target168PreFreePaid
import Target168PreRepeatPaid
import Target168PreUXResidual
/-! Original signed remainder after the single-quotient crossing. This
keeps the free quotient centred until after summing over the full window. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert ExtY UnifiedError GateAuditFrozen RoughChoice
open GateAuditCenter (Test)
open Helmert.Box (Owner)
open PreUX (allKeys vals edge band others free groupedDiff repeated)
variable {T : Test} {i : Owner} {x j k R : ℕ}
set_option maxHeartbeats 1800000

theorem restrict_disc {S U : Finset ℕ} (hs : U ⊆ S) (F : ℕ → ℝ) (q a : ℕ) :
    discrepancy S (fun n => if n ∈ U then F n else 0) q a = discrepancy U F q a := by
  rw [discrepancy_eq,discrepancy_eq]
  symm
  refine (sum_congr rfl (g:=fun n => ((if Nat.ModEq q n a then (1:ℝ) else 0) -
    (if n.Coprime q then 1 / (q.totient:ℝ) else 0)) * (if n ∈ U then F n else 0))
    (fun _ hn => by rw [ite_eq_left hn])).trans ?_
  exact sum_subset hs fun n _ hn => by simp [hn]

theorem in_outer (hx : 168 ≤ x) : interval i x ⊆ Icc 1 (3*x) := by
  intro n hn
  obtain ⟨h₁,h₂⟩ := PreUX.window_bounds hn hx
  exact mem_Icc.mpr ⟨by omega,by omega⟩

theorem signed_split (hl : Legal T j k) (hx : 32768 ≤ x) (hR : 4 ≤ R) (q a : ℕ) :
    discrepancy (Icc 1 (3*x)) (residual T i x (allKeys T i x R) (vals T x R)) q a =
     discrepancy (interval i x) (others T x) q a + discrepancy (interval i x) (free T x) q a -
     discrepancy (interval i x) (repeated T x) q a +
     discrepancy (interval i x) (groupedDiff T x R) q a +
     discrepancy (band i x R false) (edge T i x R) q a +
     discrepancy (band i x R true) (edge T i x R) q a := by
  have hs : interval i x ⊆ Icc 1 (3*x) := in_outer (by omega)
  have he (b : Bool) : band i x R b ⊆ Icc 1 (3*x) := filter_subset _ _
  rw [← restrict_disc hs,← restrict_disc hs,← restrict_disc hs,← restrict_disc hs,
    ← restrict_disc (he false),← restrict_disc (he true)]
  simp only [discrepancy_eq,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [PreUX.residual_split hl hx hR hn]
  by_cases h : n ∈ interval i x
  · simp only [ite_eq_left h]; ring
  · simp only [ite_eq_right h]; ring

theorem signed_price (hl : Legal T j k) (hx : 32768 ≤ x) (hR : 4 ≤ R) (q a : ℕ) :
    |discrepancy (Icc 1 (3*x)) (residual T i x (allKeys T i x R) (vals T x R)) q a| ≤
     |discrepancy (interval i x) (others T x) q a| + |discrepancy (interval i x) (free T x) q a| +
     absoluteError (interval i x) (repeated T x) q a +
     absoluteError (interval i x) (groupedDiff T x R) q a +
     absoluteError (band i x R false) (edge T i x R) q a +
     absoluteError (band i x R true) (edge T i x R) q a := by
  rw [signed_split hl hx hR]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_discrepancy_le_absoluteError ..))
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_discrepancy_le_absoluteError ..))
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_discrepancy_le_absoluteError ..))
  exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) (abs_discrepancy_le_absoluteError ..))

#print axioms restrict_disc
#print axioms in_outer
#print axioms signed_split
#print axioms signed_price

end PrimeGap37.PreX
end

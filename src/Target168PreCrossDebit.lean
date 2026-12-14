import Target168PreUXActual
import Target168PreSigned
/-! The complete family of the original single-quotient crossing boxes,
including the shifted window and τ^7. Retain only the bare high stretch.
No split into principal and nonprincipal remainders on that stretch. -/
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

open PreUX (resolution precision)
def aboveB1 (i : Owner) (j k x : ℕ) :=
  (moduli i j k x).filter fun q => 0.515 < PreU.bareFloor x q

def crossingCost (T : Test) (i : Owner) (x R a : ℕ) (S : Finset ℕ) :=
  ∑ b ∈ allKeys T i x R, ∑ q ∈ S, weight q *
    |discrepancy (Icc 1 (3*x)) (vals T x R b) q a|

theorem split_crossing (T : Test) (i : Owner) (x R a j k : ℕ) :
    crossingCost T i x R a (moduli i j k x) =
      crossingCost T i x R a (PreU.b1Moduli i j k x) +
      crossingCost T i x R a (aboveB1 i j k x) := by
  rw [crossingCost,crossingCost,crossingCost,← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  unfold PreU.b1Moduli aboveB1
  simp only [← not_le]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem crossing_low (hl : Legal T j k) (i : Owner) (e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
    ∀ (ω : Colour x (Mass.W H x) i) (a : ℕ), Projects (root x) ω a →
    crossingCost T i x (resolution e x) a (PreU.b1Moduli i j k x) ≤ C*x/(Real.log x)^39 := by
  obtain ⟨C,hC,hb⟩ := PreUX.crossing_b1 hl i e (precision e)
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,PreUX.panel_size hl i e,eventually_gt_atTop 1] with x h hs hx
  intro ω a ha
  have hp : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
  refine (sum_le_sum (h ω a ha)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hs.2 (by positivity)).trans_eq ?_
  rw [pow_add]
  field_simp

#print axioms split_crossing
#print axioms crossing_low

end PrimeGap37.PreX
end

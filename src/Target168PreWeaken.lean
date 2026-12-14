import Target168PreMoment
/-! One (larger) fixed SY divisor moment for all lower exponents.
No change to the common progression, residue class, or right side. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 2000000

theorem ProgressionMoment.weaken {X r s b : ℕ} {K : ℝ}
    (h : ProgressionMoment X r b K) (hle : s ≤ r) : ProgressionMoment X s b K := by
  intro q hq hh a
  refine le_trans ?_ (h q hq hh a)
  unfold residueSum
  refine sum_le_sum fun n hn => pow_le_pow_right₀ (tau_one ?_) (by omega)
  exact (mem_Icc.mp (mem_filter.mp hn).1).1

#print axioms ProgressionMoment.weaken
end PrimeGap37.PreX
end

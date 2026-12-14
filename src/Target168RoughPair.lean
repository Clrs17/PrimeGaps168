import Target168RoughRow

/-! target168_rough_threshold.md §4. Exact normalized score and control
    expanded on the same finite window of the 37 physical positions. -/
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace PrimeGap37.RoughChoice
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (shift Pscale)
open RoughHilbert (pair)
open RoughPrice (boundB)
open RoughThreshold (weight width active)
open GateAuditSel (U V terminal row)
open GateAuditCRT (layers retainedJ)
open GateAuditFrozen (fixed H)
open GateAuditWindow (short)
open RoughWitness (trial)
open RoughCompare (test passed)
variable {x w n b j k : ℕ} {i : Owner}

def atomSum (i : Owner) (j k x w b : ℕ) :=
  (∑ n ∈ short x w b, B i j x w n * B i k x w n * pi (n+shift i)) / Pscale x w
def entry (i : Owner) (j k x w b : ℕ) :=
  (∑ n ∈ short x w b, B i j x w n * B i k x w n * benefit j k x w (n+shift i)) /
    Pscale x w
def entrySum (x w b : ℕ) :=
  ∑ i : Owner, ∑ j ∈ layers, ∑ k ∈ layers, entry i j k x w b
def controlSum (x w b : ℕ) :=
  ∑ i : Owner, ∑ j ∈ layers, ∑ k ∈ layers,
    gain j * gain k * atomSum i j k x w b

theorem entry_symm (i : Owner) (j k x w b : ℕ) :
    entry i j k x w b = entry i k j x w b := by
  unfold entry
  refine congrArg (· / Pscale x w) (sum_congr rfl fun n _ => ?_)
  rw [mul_comm (B i j x w n),symm]

theorem core_bound (hx : 1 < x) (hw : 0 < w) (b : ℕ) :
    entrySum x w b ≤ RoughCompare.core x w b / Pscale x w := by
  rw [RoughCompare.core,RoughCompare.detected,sum_filter,RoughCompare.base,sum_product,sum_div]
  refine sum_le_sum fun i _ => ?_
  change (∑ j ∈ layers, ∑ k ∈ layers, entry i j k x w b) ≤
    (∑ n ∈ short x w b, if (n+shift i).Prime then
      2 * test x w (i,n) * passed x w (i,n) - (test x w (i,n))^2 else 0) / Pscale x w
  simp only [entry,←sum_div]
  apply div_le_div_of_nonneg_right _ (Harmonic.Pscale_pos hx hw).le
  simp_rw [sum_comm (s:=layers) (t:=short x w b)]
  apply sum_le_sum
  intro n _
  refine (single_lower i x w n).trans_eq ?_
  simp only [pi,ite_mul,one_mul,zero_mul]

theorem control_exact (x w b : ℕ) :
    controlSum x w b = RoughCompare.control x w b / Pscale x w := by
  rw [RoughCompare.control,RoughCompare.detected,sum_filter,RoughCompare.base,sum_product,sum_div]
  refine sum_congr rfl fun i _ => ?_
  change (∑ j ∈ layers, ∑ k ∈ layers, gain j * gain k * atomSum i j k x w b) =
    (∑ n ∈ short x w b, if (n+shift i).Prime then
      (test x w (i,n))^2 else 0) / Pscale x w
  simp only [atomSum,←mul_div_assoc,←sum_div]
  apply congrArg (· / Pscale x w)
  simp only [mul_sum]
  simp_rw [sum_comm (s:=layers) (t:=short x w b)]
  refine sum_congr rfl fun n _ => ?_
  have hp (j k : ℕ) :
      gain j * gain k * (B i j x w n * B i k x w n * pi (n+shift i)) =
        B i j x w n * B i k x w n * (gain j * gain k * pi (n+shift i)) := by ring
  simp only [hp,control_score]
  simp only [pi,ite_mul,one_mul,zero_mul]

theorem active_only (x w b : ℕ) :
    controlSum x w b =
      ∑ a : Owner, ∑ j ∈ range 26249, ∑ k ∈ range 26249,
        gain j * gain k * atomSum a j k x w b := by
  unfold controlSum
  refine sum_congr rfl fun a _ => ?_
  have hs : range 26249 ⊆ layers := range_mono (by decide : 26249 ≤ 29141)
  have lo {j : ℕ} (hj : j ∉ range 26249) : 26248 < j :=
    not_le.mp fun h => hj (mem_range.mpr (Nat.lt_succ_of_le h))
  let F (j : ℕ) := ∑ k ∈ layers, gain j * gain k * atomSum a j k x w b
  have he : (∑ j ∈ range 26249, F j) = ∑ j ∈ layers, F j :=
    sum_subset hs (fun j _ hj => by simp [F,gain_high (lo hj)])
  refine he.symm.trans ?_
  exact sum_congr rfl fun j _ =>
    (sum_subset hs (fun k _ hk => by rw [gain_high (lo hk),mul_zero,zero_mul])).symm

#print axioms entry_symm
#print axioms core_bound
#print axioms control_exact
#print axioms active_only
end PrimeGap37.RoughChoice
end

import Target168PreUXMiddle
import Target168PreUXOpened

/-! The residual columns of target168_rough_inverse.md §§2–4.
Every term on the actual original shifted interval is retained.
This is only a finite expansion, before the fine-grid separation. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open GateAuditCenter (Test)
open RoughLabel (a lam)
open Helmert.Box (Owner)
variable {T : Test} {i : Owner} {x m k : ℕ}

def qStoppedMark (k x m : ℕ) :=
  ∑ p ∈ marks k x, if p ∣ m then
    stopped (markJ k x p) ((x:ℝ)^lam k) ((x:ℝ)^a k) (m/p) else 0

def pOthers (T : Test) (x R m : ℕ) :=
  (if ExtP.admissible x m then pOpened T x R m else 0) +
    middleSum x 0.4 (pMiddleWeight T x) m

def separatedRest (T : Test) (x R m : ℕ) :=
  if Squarefree m then
    match T with
    | .single (k+1) =>
      qStoppedMark (k+1) x m + qOpened (k+1) x R m +
        middleSum x (a (k+1)) (qMiddleWeight (k+1) x) m
    | _ => pOthers T x R m
  else 0

theorem p_rest (T : Test) (R : ℕ) (hx : 1 < x) (hu : m ≤ 2*x) :
    ExtP.r3R T x m + ExtP.middleR T x m =
      if Squarefree m then pOthers T x R m else 0 := by
  by_cases hs : Squarefree m
  · rw [ite_eq_left hs,pOthers,p_middle T hx hs]
    by_cases ha : ExtP.admissible x m
    · rw [ite_eq_left ha,p_opened_eq T R hx hu ha]
    rw [ite_eq_right ha,ExtP.r3R,ite_eq_right ha]
  have hn : ¬ ExtP.admissible x m := fun h => hs h.1
  simp only [ExtP.r3R,ExtP.middleR,ite_eq_right hn,ite_eq_right hs,add_zero]

theorem others_expand (T : Test) (R : ℕ) (hx : 32768 ≤ x) (hm : m ∈ ExtY.interval i x) :
    others T x m = separatedRest T x R m := by
  have hx' : 1 < x := by omega
  obtain ⟨h1,h2⟩ := window_bounds hm (by omega)
  cases T with
  | inner j k => exact p_rest (.inner j k) R hx' h2
  | last j => exact p_rest (.last j) R hx' h2
  | single k =>
    cases k with
    | zero => exact p_rest (.single 0) R hx' h2
    | succ k =>
      by_cases hs : Squarefree m
      · rw [q_others k hx' (by omega) h2 hs,separatedRest,ite_eq_left hs]
        change qStoppedMark (k+1) x m + qThree (k+1) x m -
            ExtQ.middleAverage (k+1) x m * (qMain (k+1) x m + qThree (k+1) x m) =
          qStoppedMark (k+1) x m + qOpened (k+1) x R m +
            middleSum x (a (k+1)) (qMiddleWeight (k+1) x) m
        rw [←q_opened_eq _ _ hx' h2,q_middle _ _ hs,sub_eq_add_neg]
      rw [others,ite_eq_right hs,separatedRest,ite_eq_right hs]

theorem opened_top_zero (h15 : 15 ≤ k) (hk : k < 18) (R : ℕ) (hx : 1 < x)
    (hu : m ≤ 2*x) (hs : Squarefree m) : qOpened k x R m = 0 := by
  rw [←q_opened_eq k R hx hu,q_three hs,RoughLabel.no_three h15 hk,mul_zero]

theorem active_height (hk : k < 15) : a k ≤ 0.43662 := by
  interval_cases k <;> norm_num [a,RoughSchedule.read,RoughSchedule.grid]

#print axioms p_rest
#print axioms others_expand
#print axioms opened_top_zero
#print axioms active_height
end PrimeGap37.PreUX

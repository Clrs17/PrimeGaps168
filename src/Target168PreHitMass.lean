import Target168PreHitGrid
import Target168PreRowsCube
import Target168PreUXTriGrid
/-! Tricolour first crossings, last_solution §§1,5. The scalar
coefficient at 1 selects the unmodified stopping identity of UX.
The whole remaining colour is retained on its original side. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreHit
open PreUX PreThree SwitchStopping
open ExtQ (factorProduct)
set_option maxHeartbeats 1600000
variable {x w d p m R : ℕ} {a l J B Z : ℝ}

open PreX (exceptional)
open GateAuditCenter (Test)
open Helmert.Box (Owner)
variable {A u v : ℕ} {T : Test} {i : Owner} {s : TriKey}

variable {j k t y z : ℕ} {V : Finset ℕ}

def mag (f : ℕ → ℝ) (n : ℕ) := |f n|

def entries (x R : ℕ) (V : Finset ℕ) (Z : ℝ) := cells Z R ×ˢ pairs x R V

abbrev Idx := ℕ × ℕ × ℕ

def pick (x R : ℕ) (Z B : ℝ) (t : Idx) :=
  axis (frozenHead start Z B R t.1) R x t.2.1
def tail (x R : ℕ) (Z : ℝ) (t : Idx) :=
  axis (frozenAfter Z R t.1) R x t.2.2

theorem spread_eq (x R : ℕ) (Z B : ℝ) (V : Finset ℕ) :
    spread x R V Z B = fun n => ∑ t ∈ entries x R V Z,
      conv (pick x R Z B t) (tail x R Z t) n := by
  funext n
  rw [entries,sum_product]
  rfl

theorem abs_own (x R y z : ℕ) (V : Finset ℕ) (F G : ℕ → ℝ) (h : |G z| ≤ 1) :
    (∑ c ∈ pairs x R V, |axis F R x c.1 y| * |axis G R x c.2 z|) ≤ |F y| := by
  have he : ∀ (f : ℕ → ℝ) (b n : ℕ), |axis f R x b n| = axis (mag f) R x b n := by
    intro f b n
    unfold axis mag
    split <;> simp
  simp_rw [he]
  exact (le_abs_self _).trans ((own_bound (mag F) (mag G) _ R x y z (by simpa [mag] using h)).trans_eq
    (by simp [mag]))

theorem entry_mass (hm : 0 < m) (x R : ℕ) (V : Finset ℕ) (Z B : ℝ) :
    (∑ t ∈ entries x R V Z, conv (mag (pick x R Z B t)) (mag (tail x R Z t)) m) ≤
      tau m^3 := by
  unfold conv
  rw [sum_comm,show tau m^3 = tau m*(tau m*(tau m*1)) by ring]
  refine le_trans ?_ (le_of_eq (show (∑ _ ∈ m.divisors, tau m*(tau m*1)) =
    tau m*(tau m*(tau m*1)) by rw [sum_const,nsmul_eq_mul];rfl))
  refine sum_le_sum fun d hd => ?_
  rw [entries,sum_product]
  refine (sum_le_sum ?_).trans (head_sum_bound zero_le_one hm (A:=start)
    (fun d _ => start_bound d) (Nat.mem_divisors.mp hd).1 Z B R)
  intro p _
  exact abs_own x R d (m/d) V (frozenHead start Z B R p) (frozenAfter Z R p)
    (by unfold frozenAfter; split <;> norm_num)

theorem spread_bound (hm : 0 < m) (x R : ℕ) (V : Finset ℕ) (Z B : ℝ) :
    |spread x R V Z B m| ≤ tau m^3 := by
  rw [spread_eq]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (entry_mass hm x R V Z B))
  intro t _
  simp only [conv,mag,←abs_mul]
  exact abs_sum_le_sum_abs _ _

theorem hit_bound (hm : 0 < m) (x R : ℕ) (a l J : ℝ) :
    |hit x R a l J m| ≤ tau m^3 := by
  rw [hit]
  unfold conv
  rw [sum_comm,show tau m^3 = tau m*(tau m*(tau m*1)) by ring]
  refine bound_by_card _ _ fun d hd => ?_
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans
    (head_sum_bound zero_le_one hm (A:=start) (fun d _ => start_bound d)
      (Nat.mem_divisors.mp hd).1 ((x:ℝ)^l) ((x:ℝ)^a/J) R))
  intro p _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (by unfold frozenAfter;split <;> norm_num)

#print axioms spread_eq
#print axioms abs_own
#print axioms entry_mass
#print axioms spread_bound
#print axioms hit_bound
end PrimeGap37.PreHit
end

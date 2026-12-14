import Target168PreUXMarkBound
import Target168PreUXMass

/-! Attach the marked prime to the residual factor after crossing.
It remains on the short side of the single-free branch. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open RoughLabel (a lam)
open RoughInner (wt)
variable {x m k p d R b : ℕ} {Z B : ℝ}

def attachP (V : Finset ℕ) (F : ℕ → ℝ) (n : ℕ) :=
  ∑ p ∈ V, if p ∣ n then F (n/p) else 0

def tags (k x R : ℕ) := (marks k x).image (bin R)
def fibre (k x R b : ℕ) := (marks k x).filter fun p => bin R p = b
def tagHead (k x R b : ℕ) := slotMark k x (wt x (lo (slab R x b)))
def markBoth (k x R m : ℕ) :=
  ∑ p ∈ marks k x, if p ∣ m then
    frozen (tagHead k x R (bin R p)) ((x:ℝ)^lam k) ((x:ℝ)^a k) R (m/p) else 0

theorem prime_left (V : Finset ℕ) (hV : ∀ p ∈ V, 0 < p)
    (A G : ℕ → ℝ) (hm : 0 < m) :
    ∑ p ∈ V, (if p ∣ m then conv A G (m/p) else 0) = conv (attachP V A) G m := by
  unfold conv attachP
  simp_rw [sum_mul]
  rw [sum_comm (s:=m.divisors)]
  refine sum_congr rfl fun p hp => ?_
  rw [show (∑ d ∈ (m/p).divisors, A d * G (m/p/d)) = conv A G (m/p) by rfl,
    ←lifted_conv _ _ (hV p hp) hm]
  exact sum_congr rfl fun _ _ => by split <;> simp

theorem prime_right (V : Finset ℕ) (hV : ∀ p ∈ V, 0 < p)
    (A G : ℕ → ℝ) (hm : 0 < m) :
    ∑ p ∈ V, (if p ∣ m then conv A G (m/p) else 0) = conv A (attachP V G) m := by
  conv_rhs => unfold conv
  unfold attachP
  simp_rw [mul_sum]
  rw [sum_comm (s:=m.divisors)]
  refine sum_congr rfl fun p hp => ?_
  rw [←lifted_conv _ _ (hV p hp) hm,←lift_index (hV p hp) (fun d w => A d*G w)]
  exact sum_congr rfl fun _ _ => by split <;> simp

theorem fibre_bound (h : b ∈ tags k x R) : b ∈ range (cap R x) := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  exact mem_cap R (mem_filter.mp hp).1

theorem tag_count (k x R : ℕ) : (tags k x R).card ≤ cap R x := by
  rw [←card_range (cap R x)]
  exact card_le_card fun _ h => fibre_bound h

def jointColumn (k x R b : ℕ) (Z B : ℝ) (m : ℕ) :=
  (∑ c ∈ cells Z R, conv (frozenHead (tagHead k x R b) Z B R c)
      (attachP (fibre k x R b) (frozenAfter Z R c)) m) +
    conv (attachP (fibre k x R b) (freeCoeff (tagHead k x R b) Z B)) (fun _ => 1) m

theorem joint_identity (k x R b : ℕ) (Z B : ℝ) (hm : 0 < m) :
    ∑ p ∈ fibre k x R b, (if p ∣ m then frozen (tagHead k x R b) Z B R (m/p) else 0) =
      jointColumn k x R b Z B m := by
  have hp : ∀ p ∈ fibre k x R b, 0 < p :=
    fun _ h => (mem_filter.mp (mem_filter.mp h).1).2.1.pos
  unfold jointColumn
  simp_rw [←prime_left _ hp _ _ hm,←prime_right _ hp _ _ hm]
  rw [sum_comm (s:=cells Z R),←sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : p ∣ m
  · simp only [ite_eq_left h,frozen]
  simp [h]

theorem mark_joint (k x R : ℕ) (hm : 0 < m) :
    markBoth k x R m =
      ∑ b ∈ tags k x R, jointColumn k x R b ((x:ℝ)^lam k) ((x:ℝ)^a k) m := by
  have hmap : ∀ p ∈ marks k x, bin R p ∈ tags k x R := fun _ h => mem_image_of_mem _ h
  rw [markBoth,←sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun b _ => ?_
  rw [←joint_identity _ _ _ _ _ _ hm]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

#print axioms prime_left
#print axioms prime_right
#print axioms tag_count
#print axioms joint_identity
#print axioms mark_joint
end PrimeGap37.PreUX

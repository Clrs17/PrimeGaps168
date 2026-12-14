import Target168PreHitSeed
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

open ExtP (labelProd)
variable {b : ℕ} {f g h : ℕ → ℝ}

def hitArm (T : Test) (x A R : ℕ) (s : TriKey) (b c : Fin 3) :=
  hit x R (height T) (1-2*height T) (tagJoint A x s b c)
def freeArm (T : Test) (x A : ℕ) (s : TriKey) (b c : Fin 3) :=
  unhit x (height T) (1-2*height T) (tagJoint A x s b c)
def roughArm (T : Test) (x : ℕ) := finePhi x (1-2*height T)

def oneHit (T : Test) (i : Owner) (x A R : ℕ) (s : TriKey) (m : ℕ) :=
  onKey i x A s (hitArm T x A R s 1 2) (roughArm T x) (roughArm T x) m +
  onKey i x A s (freeArm T x A s 1 2) (hitArm T x A R s 0 2) (roughArm T x) m +
  onKey i x A s (freeArm T x A s 1 2) (freeArm T x A s 0 2) (hitArm T x A R s 0 1) m

theorem oneHit_exact (T : Test) (hx : 168 ≤ x) (hm : m ∈ ExtY.interval i x)
    (A R : ℕ) (s : TriKey) :
    triLine (ice R) T i x A s m = triCoeff T i x A s * oneHit T i x A R s m := by
  rw [oneHit,←onKey_exact hx hm,←onKey_exact hx hm,←onKey_exact hx hm,
    ←sum_add_distrib,←sum_add_distrib,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  simp only [hitArm,freeArm,tagJoint_eq hz,roughArm,ice]

theorem conv_order (S a b c : ℕ → ℝ) :
    conv (conv (conv S a) b) c = conv (conv S a) (conv b c) ∧
    conv (conv (conv S a) b) c = conv (conv S b) (conv a c) ∧
    conv (conv (conv S a) b) c = conv (conv S c) (conv a b) := by
  refine ⟨conv_assoc _ _ _,?_,?_⟩
  · rw [conv_assoc S a b,conv_comm a b,←conv_assoc S,conv_assoc (conv S b)]
  rw [conv_assoc S a b,conv_assoc S (conv a b),conv_comm (conv a b),conv_assoc S c]

theorem group_heads (S a b c d : ℕ → ℝ) :
    conv (conv S (conv a b)) (conv c d) = conv (conv (conv S a) c) (conv b d) := by
  rw [←conv_assoc S a]
  exact ((conv_assoc (conv (conv S a) b) c d).symm).trans (conv_order (conv S a) b c d).2.1

#print axioms oneHit_exact
#print axioms conv_order
#print axioms group_heads
end PrimeGap37.PreHit
end

import Target168PreHitTriple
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

def gateAxis (V : Finset ℕ) (f : ℕ → ℝ) (n : ℕ) := if n ∈ V then f n else 0
def seeds (i : Owner) (x A : ℕ) (s : TriKey) (n : ℕ) :=
  ∑ S ∈ seedPool i x A s, spike (labelProd S) 1 n

theorem gate_spikes (V : Finset ℕ) (f : ℕ → ℝ) :
    gateAxis V f = fun n => ∑ u ∈ V, spike u (f u) n := by
  funext n
  simp only [gateAxis,spike,sum_ite_eq]

theorem spike_gate (hd : 0 < d) (c : ℝ) (b : ℕ) (f : ℕ → ℝ) :
    conv (spike d c) (gateAxis (strongSlab A x b) f) =
      fun n => ∑ u ∈ strongSlab A x b, spike (d*u) (c*f u) n := by
  rw [conv_comm,gate_spikes,conv_sum_left]
  funext n
  refine sum_congr rfl fun u hu => ?_
  rw [conv_comm,spike_conv hd (zero_lt_one.trans (mem_filter.mp hu).2)]

theorem seed_pos {S : Finset ℕ} (h : S ∈ seedPool i x A s) : 0 < labelProd S :=
  prod_pos fun _ hp => ((seed_info h).1 _ hp).pos

theorem seed_bound (i : Owner) (x A : ℕ) (s : TriKey) (d : ℕ) :
    |seeds i x A s d| ≤ 1 := by
  have hi : Set.InjOn labelProd ↑(seedPool i x A s) := by
    intro S hS U hU he
    have h₁ : (labelProd S).primeFactors = S := Nat.primeFactors_prod (seed_info hS).1
    have h₂ : (labelProd U).primeFactors = U := Nat.primeFactors_prod (seed_info hU).1
    exact h₁.symm.trans ((congrArg Nat.primeFactors he).trans h₂)
  have he : seeds i x A s d =
      ∑ t ∈ (seedPool i x A s).image labelProd, spike t 1 d := by
    rw [sum_image hi]; rfl
  rw [he]
  simp only [spike,sum_ite_eq]
  split <;> norm_num

def onKey (i : Owner) (x A : ℕ) (s : TriKey) (f g h : ℕ → ℝ) :=
  conv (conv (conv (seeds i x A s) (gateAxis (strongSlab A x (s.2 0)) f))
    (gateAxis (strongSlab A x (s.2 1)) g)) (gateAxis (strongSlab A x (s.2 2)) h)

theorem onKey_exact (hx : 168 ≤ x) (hm : m ∈ ExtY.interval i x) (A : ℕ) (s : TriKey)
    (f g h : ℕ → ℝ) :
    (∑ z ∈ coreTags x A m s, f (z.2 0) * g (z.2 1) * h (z.2 2)) = onKey i x A s f g h m := by
  rw [core_sum s A hx hm,onKey]
  unfold seeds
  rw [conv_sum_left,conv_sum_left,conv_sum_left]
  refine sum_congr rfl fun S hS => ?_
  rw [spike_gate (seed_pos hS),conv_sum_left,conv_sum_left]
  refine sum_congr rfl fun u hu => ?_
  have hp := Nat.mul_pos (seed_pos hS) (zero_lt_one.trans (mem_filter.mp hu).2)
  rw [spike_gate hp,conv_sum_left]
  refine sum_congr rfl fun v hv => ?_
  have hp' := Nat.mul_pos hp (zero_lt_one.trans (mem_filter.mp hv).2)
  rw [spike_gate hp']
  refine sum_congr rfl fun w _ => ?_
  change (if labelProd S*(u*v*w) = m then f u*g v*h w else 0) =
    spike (labelProd S*u*v*w) (1*f u*g v*h w) m
  simp only [spike,mul_assoc,one_mul,eq_comm]

#print axioms gate_spikes
#print axioms spike_gate
#print axioms seed_pos
#print axioms seed_bound
#print axioms onKey_exact
end PrimeGap37.PreHit
end

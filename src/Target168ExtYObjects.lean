import Target168RoughValues

/-!
# Real support, real moduli and the two centres for Y

`target168_rough_colouring.md` §§1–2 and `target168_rough_inverse.md` §§1, 9.
Every definition below is the object of the handoff proposition between Y and R:
the family `live` of supports produced by the two actual nonzero coefficients,
the nonzero amplitude and `compatible`, the modulus `level S = W·∏_{p∈S} p`, the
coherent class of one global owner assignment, and the two centres
(the residue class and the unit average) on the original shifted interval.

The definitions `Colour`, `bare`, `level`, `live`, `fibreClass`, `interval`,
`delta`, `progression`, `Projects`, `weighted`, `Legal`, `Uniform39` and
`YInput` are textually identical to the ones of package R
(`.tools/target168-ext-R/src/Target168ExtRSums.lean` and
`.tools/target168-ext-R/src/Target168ExtRDistribution.lean`), so that the
transfer to R is definitional.
-/
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace PrimeGap37.ExtY
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (shift Others)
open Local (Index)
open GateAuditCenter (Test Item Hits support coeff amp key compatible label)
open GateAuditSel (smallSlot)
open RoughWitness (trial)
open GateAuditFrozen (H)
open RoughChoice (root)

abbrev Colour (x w : ℕ) (i : Owner) := Index x w → Others i

variable {x w : ℕ} {i : Owner}

def bare (S : Finset (Index x w)) : ℕ := ∏ p ∈ S, p.val

def level (S : Finset (Index x w)) : ℕ := w * bare S

/-- Keep the nonzero, compatible supports before any absolute enlargement
of the fibre.  A nonzero empty support still gives the wheel. -/
def live (i : Owner) (j k x w : ℕ) : Finset (Finset (Index x w)) :=
  univ.filter fun S =>
    ∃ (u v : Item i x w) (e : Hits x w),
      coeff trial (smallSlot j) u ≠ 0 ∧ coeff trial (smallSlot k) v ≠ 0 ∧
      amp (key u) (key v) e ≠ 0 ∧ compatible (key u) (key v) e ∧ support e = S

theorem level_hit (e : Hits x w) :
    level (support e) = GateAuditCenter.modulus e := rfl

def fibreClass (r : ℕ) (ω : Colour x w i) (S : Finset (Index x w)) (m : ℕ) : Prop :=
  Nat.ModEq w m (r + shift i) ∧
    ∀ p ∈ S, Nat.ModEq p.val m (shift i + p.val - shift (ω p).val)

/-- The original interval has no wheel restriction. -/
def interval (i : Owner) (x : ℕ) : Finset ℕ :=
  Icc (x + shift i) (2*x-168 + shift i)

def delta (T : Test) (r : ℕ) (ω : Colour x w i) (S : Finset (Index x w)) : ℝ :=
  (∑ m ∈ interval i x, if fibreClass r ω S m then label T x m else 0) -
    (∑ m ∈ interval i x, if m.Coprime (level S) then label T x m else 0) /
      ((level S).totient : ℝ)

def progression (T : Test) (i : Owner) (x Q a : ℕ) : ℝ :=
  ∑ m ∈ interval i x,
    ((if Nat.ModEq Q m a then (1:ℝ) else 0) -
      (if m.Coprime Q then 1 / (Q.totient : ℝ) else 0)) * label T x m

/-- This is the exact interface of the projection theorem in F, for one
common CRT representative on all primes, prior to choosing a support. -/
def Projects (r : ℕ) (ω : Colour x w i) (a : ℕ) : Prop :=
  ∀ (S : Finset (Index x w)) (m : ℕ),
    Nat.ModEq (level S) m a ↔ fibreClass r ω S m

def weighted (T : Test) (j k r : ℕ) (ω : Colour x w i) : ℝ :=
  ∑ S ∈ live i j k x w, ((level S).divisors.card : ℝ)^7 * |delta T r ω S|

/-- All and only the requested tests.  There is no terminal field. -/
def Legal (T : Test) (j k : ℕ) : Prop :=
  match T with
  | .inner a d => j ≤ 26248 ∧ k ≤ 26248 ∧ a < 18 ∧ d < 18 ∧ (j ≠ k ∨ a = d)
  | .last a => j ≤ 26248 ∧ k ≤ 26248 ∧ j ≠ k ∧ a < 18
  | .single a => j ≤ 26248 ∧ 26249 ≤ k ∧ k ≤ 29140 ∧ a < 18 ∧
      10*j + 10*k ≤ RoughPrice.sectionT a

/-- A fixed x threshold and constant work for the entire colouring space. -/
def Uniform39 (T : Test) (i : Owner) (j k : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ ω : Colour x (Mass.W H x) i,
    weighted T j k (root x) ω ≤ C * x / (Real.log x)^39

def YInput : Prop :=
  ∀ (T : Test) (i : Owner) (j k : ℕ), Legal T j k → Uniform39 T i j k

/-- The same two-centre expression for one column of the decomposition of the
label.  The sum is over the whole original shifted interval, so a smooth
support of a box that leaves the window is fully paid here. -/
def boxProgression (u : ℕ → ℝ) (i : Owner) (x Q a : ℕ) : ℝ :=
  ∑ m ∈ interval i x,
    ((if Nat.ModEq Q m a then (1:ℝ) else 0) -
      (if m.Coprime Q then 1 / (Q.totient : ℝ) else 0)) * u m

theorem progression_eq_boxProgression (T : Test) (i : Owner) (x Q a : ℕ) :
    progression T i x Q a = boxProgression (label T x) i x Q a := rfl

theorem boxProgression_add (u v : ℕ → ℝ) (i : Owner) (x Q a : ℕ) :
    boxProgression (fun m => u m + v m) i x Q a =
      boxProgression u i x Q a + boxProgression v i x Q a := by
  simp only [boxProgression, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

theorem boxProgression_smul (c : ℝ) (u : ℕ → ℝ) (i : Owner) (x Q a : ℕ) :
    boxProgression (fun m => c * u m) i x Q a = c * boxProgression u i x Q a := by
  simp only [boxProgression, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

theorem boxProgression_congr {u v : ℕ → ℝ} {i : Owner} {x Q a : ℕ}
    (h : ∀ m ∈ interval i x, u m = v m) :
    boxProgression u i x Q a = boxProgression v i x Q a := by
  simp only [boxProgression]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [h m hm]

theorem boxProgression_sum {ι : Type*} (B : Finset ι) (f : ι → ℕ → ℝ)
    (i : Owner) (x Q a : ℕ) :
    boxProgression (fun m => ∑ b ∈ B, f b m) i x Q a =
      ∑ b ∈ B, boxProgression (f b) i x Q a := by
  classical
  induction B using Finset.induction_on with
  | empty =>
      simp [boxProgression]
  | @insert b B hb ih =>
      have h : (fun m => ∑ b' ∈ insert b B, f b' m) =
          (fun m => f b m + ∑ b' ∈ B, f b' m) := by
        funext m
        exact Finset.sum_insert hb
      rw [h, boxProgression_add, ih, Finset.sum_insert hb]

end PrimeGap37.ExtY
end

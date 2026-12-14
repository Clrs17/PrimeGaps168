import Target168ExtRLimit

/-!
target168_rough_colouring.md §§1–2 and target168_rough_inverse.md §9.
Make every test and rectangle in RoughInput.Distribution explicit.  The
two premises are the finite contraction in F and the coherent sum in Y.
-/
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace PrimeGap37.ExtR
open PrimeGap37.Helmert
open Box (Owner)
open Local (Index)
open GateAuditCenter (Test window label)
open RoughChoice (root distributed Distribution)

variable {x w : ℕ} {i : Owner}

/-- The two finite sums as in the CRT formulation of F. The same a
projects on every support. This permits the strictly rough window on
the F side and the original shifted interval on the Y side. -/
theorem delta_eq_projected_window (hx : 1 < x) {r a : ℕ} {ω : Colour x w i}
    (hp : Projects r ω a) (T : Test) (S : Finset (Index x w)) :
    delta T r ω S =
      (∑ m ∈ window i x, if Nat.ModEq (w * ∏ p ∈ S, p.val) m a then label T x m else 0) -
      (∑ m ∈ window i x,
        (if Nat.Coprime m (w * ∏ p ∈ S, p.val)
          then 1 / (Nat.totient (w * ∏ p ∈ S, p.val) : ℝ) else 0) * label T x m) := by
  rw [delta_eq_window hx, Finset.sum_div]
  congr 1
  · refine sum_congr rfl fun m _ => ?_
    by_cases h : Nat.ModEq (w * ∏ p ∈ S, p.val) m a
    · rw [ite_eq_left ((hp S m).mp h), ite_eq_left h]
    · rw [ite_eq_right (fun hh => h ((hp S m).mpr hh)), ite_eq_right h]
  · refine sum_congr rfl fun m _ => ?_
    unfold level bare
    split_ifs <;> ring

/-- All and only the requested tests. There is no terminal field. -/
def Legal (T : Test) (j k : ℕ) : Prop :=
  match T with
  | .inner a d => j ≤ 26248 ∧ k ≤ 26248 ∧ a < 18 ∧ d < 18 ∧ (j ≠ k ∨ a = d)
  | .last a => j ≤ 26248 ∧ k ≤ 26248 ∧ j ≠ k ∧ a < 18
  | .single a => j ≤ 26248 ∧ 26249 ≤ k ∧ k ≤ 29140 ∧ a < 18 ∧
      10*j + 10*k ≤ RoughPrice.sectionT a

def FInput : Prop :=
  ∀ (T : Test) (i : Owner) (j k : ℕ), Legal T j k → FiniteBound T i j k

def YInput : Prop :=
  ∀ (T : Test) (i : Owner) (j k : ℕ), Legal T j k → Uniform39 T i j k

variable {j k a d : ℕ}

theorem of_legal (hF : FInput) (hY : YInput) (i : Owner) {T : Test}
    (hl : Legal T j k) : distributed root i j k T :=
  distributed_of_bounds (hF T i j k hl) (hY T i j k hl)

theorem inner (hF : FInput) (hY : YInput) (i : Owner)
    (hj : j ≤ 26248) (hk : k ≤ 26248) (ha : a < 18) (hd : d < 18)
    (h : j ≠ k ∨ a = d) : distributed root i j k (.inner a d) :=
  of_legal hF hY i ⟨hj,hk,ha,hd,h⟩

theorem last (hF : FInput) (hY : YInput) (i : Owner)
    (hj : j ≤ 26248) (hk : k ≤ 26248) (h : j ≠ k) (ha : a < 18) :
    distributed root i j k (.last a) :=
  of_legal hF hY i ⟨hj,hk,h,ha⟩

theorem single (hF : FInput) (hY : YInput) (i : Owner)
    (hj : j ≤ 26248) (hl : 26249 ≤ k) (hu : k ≤ 29140) (ha : a < 18)
    (h : 10*j + 10*k ≤ RoughPrice.sectionT a) : distributed root i j k (.single a) :=
  of_legal hF hY i ⟨hj,hl,hu,ha,h⟩

theorem distribution (hF : FInput) (hY : YInput) : Distribution root where
  inner i := inner hF hY i
  last i := last hF hY i
  single i := single hF hY i

theorem distribution_beforeScale
    (hF : ∀ (T : Test) (i : Owner) (j k : ℕ), Legal T j k → BeforeScale T i j k)
    (hY : YInput) : Distribution root :=
  distribution (fun T i j k hl => (hF T i j k hl).normalized) hY

#print axioms delta_eq_projected_window
#print axioms of_legal
#print axioms inner
#print axioms last
#print axioms single
#print axioms distribution
#print axioms distribution_beforeScale

end PrimeGap37.ExtR
end

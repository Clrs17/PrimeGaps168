import Target168ExtYCoherent

/-!
# From the per-box estimates to the original sum

`target168_rough_inverse.md` §§5, 9 and `target168_rough_colouring.md` §2.
The merge is the finite part that package Y owns: the label of a legal test is
the finite sum of its boxes on the original shifted interval, the boxes are
paid by a fixed power of `log x`, and every box carries the modulus-weighted
absolute discrepancy of its own term at the *original* two centres.

The two upstream inputs are kept as data:

* `sum_eq` is the finite identity of the columns of §§2–3 (packages P, Q and the
  three-colour separation of X).  It is a pointwise identity on the integers of
  the original interval, so it holds on any coherent class.
* `box_bound` is the per-box distribution estimate of the three types of §5
  (packages U, S and V): for every prescribed logarithmic precision, uniformly
  over the boxes, over all global owner assignments and over all real moduli of
  the family, with the original unit average and on the whole interval, so that
  the smooth support leaving the window is paid inside the estimate.

No bound on the main convolution sum is assumed, and the residue class is never
chosen per modulus.
-/
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace PrimeGap37.ExtY
open PrimeGap37.Helmert
open Box (Owner)
open Local (Index)
open GateAuditCenter (Test label)
open GateAuditFrozen (H)
open RoughChoice (root)

/-- The actual decomposition of one legal test at the original window, with
the distribution estimate of each of its boxes. -/
structure BoxFamily (T : Test) (i : Owner) (j k : ℕ) where
  /-- the boxes that are active at `x` -/
  boxes : ℕ → Finset ℕ
  /-- the actual contribution of box `b` to the label at `x` -/
  term : ℕ → ℕ → ℕ → ℝ
  /-- the fixed exponent of the box count -/
  κ : ℕ
  /-- the finite identity on the original shifted interval -/
  sum_eq : ∀ x m, m ∈ interval i x → label T x m = ∑ b ∈ boxes x, term x b m
  /-- the number of boxes costs a fixed power of `log x` -/
  card_le : ∀ᶠ x : ℕ in atTop, ((boxes x).card : ℝ) ≤ (Real.log x) ^ κ
  /-- the per-box estimate, at any prescribed logarithmic precision -/
  box_bound : ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ b ∈ boxes x,
    ∀ ω : Colour x (Mass.W H x) i, ∀ a : ℕ, Projects (root x) ω a →
      ∑ Q ∈ (live i j k x (Mass.W H x)).image level,
        (Q.divisors.card : ℝ)^7 * |boxProgression (term x b) i x Q a| ≤
          C * x / (Real.log x) ^ A

/-- The merge, at an arbitrary fixed logarithmic precision. -/
theorem image_bound_of_boxes_precision (T : Test) (i : Owner) (j k : ℕ)
    (B : BoxFamily T i j k) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ ω : Colour x (Mass.W H x) i,
      ∃ a : ℕ, Projects (root x) ω a ∧
        ∑ Q ∈ (live i j k x (Mass.W H x)).image level,
          (Q.divisors.card : ℝ)^7 * |progression T i x Q a| ≤ C * x / (Real.log x) ^ A := by
  obtain ⟨C, hC, hb⟩ := B.box_bound (A + B.κ)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, B.card_le, eventually_gt_atTop 1] with x hx hcard hx1
  intro ω
  obtain ⟨a, ha⟩ := exists_projects (root x) ω
  refine ⟨a, ha, ?_⟩
  have hlabel : ∀ Q : ℕ, progression T i x Q a =
      ∑ b ∈ B.boxes x, boxProgression (B.term x b) i x Q a := by
    intro Q
    rw [progression_eq_boxProgression]
    exact (boxProgression_congr (fun m hm => B.sum_eq x m hm)).trans
      (boxProgression_sum (B.boxes x) (B.term x) i x Q a)
  have hl : Real.log x ≠ 0 := (Real.log_pos (by exact_mod_cast hx1)).ne'
  calc
    ∑ Q ∈ (live i j k x (Mass.W H x)).image level,
        (Q.divisors.card : ℝ)^7 * |progression T i x Q a|
      = ∑ Q ∈ (live i j k x (Mass.W H x)).image level,
          (Q.divisors.card : ℝ)^7 *
            |∑ b ∈ B.boxes x, boxProgression (B.term x b) i x Q a| := by
        refine Finset.sum_congr rfl fun Q _ => by rw [hlabel Q]
    _ ≤ ∑ Q ∈ (live i j k x (Mass.W H x)).image level,
          (Q.divisors.card : ℝ)^7 *
            ∑ b ∈ B.boxes x, |boxProgression (B.term x b) i x Q a| := by
        refine Finset.sum_le_sum fun Q _ => ?_
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ b ∈ B.boxes x, ∑ Q ∈ (live i j k x (Mass.W H x)).image level,
          (Q.divisors.card : ℝ)^7 * |boxProgression (B.term x b) i x Q a| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ _b ∈ B.boxes x, C * x / (Real.log x) ^ (A + B.κ) :=
        Finset.sum_le_sum fun b hb' => hx b hb' ω a ha
    _ = ((B.boxes x).card : ℝ) * (C * x / (Real.log x) ^ (A + B.κ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.log x) ^ B.κ * (C * x / (Real.log x) ^ (A + B.κ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = C * x / (Real.log x) ^ A := by
        rw [pow_add]
        field_simp

/-- The handoff precision `A = 39`. -/
theorem image_bound_of_boxes (T : Test) (i : Owner) (j k : ℕ) (B : BoxFamily T i j k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ ω : Colour x (Mass.W H x) i,
      ∃ a : ℕ, Projects (root x) ω a ∧
        ∑ Q ∈ (live i j k x (Mass.W H x)).image level,
          (Q.divisors.card : ℝ)^7 * |progression T i x Q a| ≤ C * x / (Real.log x)^39 :=
  image_bound_of_boxes_precision T i j k B 39

/-- The same bound in the support form of the handoff, for every legal test. -/
theorem uniform39_of_boxes (T : Test) (i : Owner) (j k : ℕ) (B : BoxFamily T i j k) :
    Uniform39 T i j k := by
  obtain ⟨C, hC, h⟩ := image_bound_of_boxes T i j k B
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with x hx ω
  obtain ⟨a, ha, hb⟩ := hx ω
  exact (weighted_eq_image (Mass.W_positive H x) ha T j k).trans_le hb

end PrimeGap37.ExtY
end

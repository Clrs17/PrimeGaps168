import Target168BackfillStopping

/-! Finite-sum assembly for the unified separation error.  The actual weights
and cells are supplied by target168_last_solution.md; this file proves the
exact discrepancy algebra and the final summation over separated boxes. -/
noncomputable section
open Finset
namespace PrimeGap37.UnifiedError

variable (s : Finset ℕ)

/-- The raw sum in one residue class on the original shifted window. -/
def residueSum (f : ℕ → ℝ) (Q b : ℕ) : ℝ :=
  ∑ m ∈ s.filter (fun m => Nat.ModEq Q m b), f m

/-- The coprime mean on the same original window. -/
def unitMean (f : ℕ → ℝ) (Q : ℕ) : ℝ :=
  (∑ m ∈ s.filter (fun m => Nat.Coprime m Q), f m) / (Nat.totient Q : ℝ)

/-- The centered discrepancy used for each separated convolution. -/
def discrepancy (f : ℕ → ℝ) (Q b : ℕ) : ℝ :=
  residueSum s f Q b - unitMean s f Q

/-- The two absolute centers appearing in the last-question error. -/
def absoluteError (R : ℕ → ℝ) (Q b : ℕ) : ℝ :=
  residueSum s (fun m => |R m|) Q b + unitMean s (fun m => |R m|) Q

lemma sum_filter_decomposition {ι : Type*} [Fintype ι] {p : ℕ → Prop}
    [DecidablePred p] (Z : ℕ → ℝ) (f : ι → ℕ → ℝ) (R : ℕ → ℝ)
    (h : ∀ m, Z m = (∑ i, f i m) + R m) :
    (∑ m ∈ s.filter p, Z m) =
      (∑ i, ∑ m ∈ s.filter p, f i m) + ∑ m ∈ s.filter p, R m := by
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_comm]

lemma discrepancy_decomposition {ι : Type*} [Fintype ι]
    (Z : ℕ → ℝ) (f : ι → ℕ → ℝ) (R : ℕ → ℝ)
    (h : ∀ m, Z m = (∑ i, f i m) + R m) (Q b : ℕ) :
    discrepancy s Z Q b = (∑ i, discrepancy s (f i) Q b) + discrepancy s R Q b := by
  have hr := sum_filter_decomposition s Z f R h (p := fun m => Nat.ModEq Q m b)
  have hc := sum_filter_decomposition s Z f R h (p := fun m => Nat.Coprime m Q)
  simp only [discrepancy, residueSum, unitMean, hr, hc]
  rw [add_div, Finset.sum_div, Finset.sum_div]
  simp only [Finset.sum_sub_distrib]
  ring

lemma abs_discrepancy_le_absoluteError (R : ℕ → ℝ) (Q b : ℕ) :
    |discrepancy s R Q b| ≤ absoluteError s R Q b := by
  have hr : |residueSum s R Q b| ≤ residueSum s (fun m => |R m|) Q b := by
    exact Finset.abs_sum_le_sum_abs _ _
  have hc : |unitMean s R Q| ≤ unitMean s (fun m => |R m|) Q := by
    unfold unitMean
    calc
      |(∑ m ∈ s.filter (fun m => Nat.Coprime m Q), R m) / (Nat.totient Q : ℝ)| =
          |(∑ m ∈ s.filter (fun m => Nat.Coprime m Q), R m)| / (Nat.totient Q : ℝ) := by
            rw [abs_div]
            congr 1
            exact abs_of_nonneg (Nat.cast_nonneg (Nat.totient Q))
      _ ≤ (∑ m ∈ s.filter (fun m => Nat.Coprime m Q), |R m|) / (Nat.totient Q : ℝ) :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
          (Nat.cast_nonneg (Nat.totient Q))
  exact (abs_sub _ _).trans (add_le_add hr hc)

lemma weighted_discrepancy_le {ι : Type*} [Fintype ι]
    (Z : ℕ → ℝ) (f : ι → ℕ → ℝ) (R : ℕ → ℝ)
    (h : ∀ m, Z m = (∑ i, f i m) + R m) (w : ℝ) (hw : 0 ≤ w) (Q b : ℕ) :
    w * |discrepancy s Z Q b| ≤
      w * ((∑ i, |discrepancy s (f i) Q b|) + absoluteError s R Q b) := by
  rw [discrepancy_decomposition s Z f R h]
  apply mul_le_mul_of_nonneg_left _ hw
  exact (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _)
    (abs_discrepancy_le_absoluteError s R Q b))

/-- Sum first over moduli for each fixed separated box, then over boxes.  This
is the exact finite-sum form of choosing the logarithmic saving after the cell
count is fixed. -/
theorem weighted_separation_error {ι : Type*} [Fintype ι]
    (Z : ℕ → ℝ) (f : ι → ℕ → ℝ) (R : ℕ → ℝ)
    (h : ∀ m, Z m = (∑ i, f i m) + R m)
    (C : Finset ℕ) (b : ℕ → ℕ) (w : ℕ → ℝ)
    (δ : ι → ℝ) (ε : ℝ)
    (hw : ∀ Q ∈ C, 0 ≤ w Q)
    (hbox : ∀ i, (∑ Q ∈ C, w Q * |discrepancy s (f i) Q (b Q)|) ≤ δ i)
    (hR : (∑ Q ∈ C, w Q * absoluteError s R Q (b Q)) ≤ ε) :
    (∑ Q ∈ C, w Q * |discrepancy s Z Q (b Q)|) ≤ (∑ i, δ i) + ε := by
  calc
    (∑ Q ∈ C, w Q * |discrepancy s Z Q (b Q)|)
        ≤ ∑ Q ∈ C, w Q * ((∑ i, |discrepancy s (f i) Q (b Q)|) +
            absoluteError s R Q (b Q)) := by
          exact Finset.sum_le_sum fun Q hQ =>
            weighted_discrepancy_le s Z f R h (w Q) (hw Q hQ) Q (b Q)
    _ = (∑ i, ∑ Q ∈ C, w Q * |discrepancy s (f i) Q (b Q)|) +
          ∑ Q ∈ C, w Q * absoluteError s R Q (b Q) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          rw [Finset.sum_comm]
    _ ≤ (∑ i, δ i) + ε := add_le_add (Finset.sum_le_sum fun i _ => hbox i) hR

#print axioms discrepancy_decomposition
#print axioms abs_discrepancy_le_absoluteError
#print axioms weighted_discrepancy_le
#print axioms weighted_separation_error
end PrimeGap37.UnifiedError

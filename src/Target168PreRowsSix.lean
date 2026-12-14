import Target168PreRowsDominant
import Target168ExtW6MovingRows

/-! target168_periodfront_rows.md:28--44, Song--Yue 80:1553,1598--1607,
1655. Work on the actual product of the corrected rank-two columns. For fixed
f and f' the mask is imposed on the original short interval. The complete
sixth moment is expanded on the enclosing product before the two separate
squares are enlarged to all six-label tuples. -/
open Finset
noncomputable section
namespace PrimeGap37.PreRows
open ExtW6

abbrev UnitAt (q : ℕ+) := (ZMod q.val)ˣ
abbrev Both (a : ℕ+ × ℕ+) := UnitAt a.1 × UnitAt a.2

def column (q : ℕ+) (z : UnitAt q) (m : ℕ) : ℂ :=
  ∏ p ∈ q.val.primeFactors.attach,
    letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    let zp := Units.map (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property)
      (ZMod p.val)).toMonoidHom z
    correctedColumn ZMod.stdAddChar zp (m : ZMod p.val)

def labels (I : Finset ℕ) (f f' : ℕ) := I.filter (fun m => Nat.Coprime m (f*f'))
def triple (I : Finset ℕ) := I ×ˢ (I ×ˢ I)
abbrev Triple := ℕ × ℕ × ℕ
abbrev Six := Triple × Triple
def six (I : Finset ℕ) := triple I ×ˢ triple I

def third (T : ℕ → ℂ) (v : Triple) := T v.1 * T v.2.1 * T v.2.2
def cycle (T : ℕ → ℂ) (v : Six) := third T v.1 * star (third T v.2)
def kCorr (q : ℕ+) (v : Six) := ∑ z : UnitAt q, cycle (column q z) v
def innerPair (I : Finset ℕ) (a : ℕ+ × ℕ+) (z : Both a) :=
  ∑ m ∈ I, column a.1 z.1 m * star (column a.2 z.2 m)
def completeSix (I : Finset ℕ) (a : ℕ+ × ℕ+) :=
  ∑ z : Both a, ‖innerPair I a z‖^6

theorem triple_sum (I : Finset ℕ) (T : ℕ → ℂ) :
    ∑ v ∈ triple I, third T v = (∑ m ∈ I, T m)^3 := by
  simp only [triple, third, sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem cycle_sum (I : Finset ℕ) (T : ℕ → ℂ) :
    ∑ v ∈ six I, cycle T v = ((‖∑ m ∈ I, T m‖^6 : ℝ) : ℂ) := by
  rw [six, sum_product]
  simp only [cycle, ← Finset.mul_sum, ← Finset.sum_mul, ← star_sum, triple_sum]
  let z := ∑ m ∈ I, T m
  change z^3 * star (z^3) = ((‖z‖^6 : ℝ) : ℂ)
  rw [star_pow, ← mul_pow, mul_comm z, Complex.ofReal_pow]
  have h : star z * z = (‖z‖ : ℂ)^2 := Complex.conj_mul' z
  rw [h]
  ring

theorem cycle_pair (T U : ℕ → ℂ) (v : Six) :
    cycle (fun m => T m * star (U m)) v = cycle T v * star (cycle U v) := by
  simp only [cycle, third, star_mul, star_star]
  ring

theorem completeSix_eq (I : Finset ℕ) (a : ℕ+ × ℕ+) :
    (completeSix I a : ℂ) =
      ∑ v ∈ six I, kCorr a.1 v * star (kCorr a.2 v) := by
  rw [completeSix, Complex.ofReal_sum]
  simp only [innerPair, ← cycle_sum, cycle_pair]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [Fintype.sum_prod_type]
  simp only [kCorr, ← Finset.mul_sum, ← Finset.sum_mul, star_sum]

theorem families_eq (I : Finset ℕ) (A B : Finset ℕ+) :
    ((∑ a ∈ A ×ˢ B, completeSix I a : ℝ) : ℂ) =
      ∑ v ∈ six I, (∑ q ∈ A, kCorr q v) * star (∑ q ∈ B, kCorr q v) := by
  rw [Complex.ofReal_sum]
  simp only [completeSix_eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_product]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, star_sum]

theorem six_subset {I J : Finset ℕ} (h : I ⊆ J) : six I ⊆ six J := by
  have ht : triple I ⊆ triple J := product_subset_product h (product_subset_product h h)
  exact product_subset_product ht ht

def selectedMoment (I : Finset ℕ) (A : Finset ℕ+) : ℝ :=
  ∑ v ∈ six I, ‖∑ q ∈ A, kCorr q v‖^2

theorem completed_mask (I : Finset ℕ) (f f' : ℕ) (A B : Finset ℕ+) :
    ∑ a ∈ A ×ˢ B, completeSix (labels I f f') a ≤
      Real.sqrt (selectedMoment I A * selectedMoment I B) := by
  let J := labels I f f'
  let F := fun v => ∑ q ∈ A, kCorr q v
  let G := fun v => ∑ q ∈ B, kCorr q v
  have hi : six J ⊆ six I := six_subset (filter_subset _ _)
  calc
    _ = (∑ v ∈ six J, F v * star (G v)).re := by
      rw [← Complex.ofReal_re (∑ a ∈ A ×ˢ B, completeSix (labels I f f') a), families_eq]
    _ ≤ ‖∑ v ∈ six J, F v * star (G v)‖ := Complex.re_le_norm _
    _ ≤ ∑ v ∈ six J, ‖F v * star (G v)‖ := norm_sum_le _ _
    _ = ∑ v ∈ six J, Real.sqrt (‖F v‖^2) * Real.sqrt (‖G v‖^2) := by
      simp only [norm_mul, norm_star, Real.sqrt_sq (norm_nonneg _)]
    _ ≤ Real.sqrt ((∑ v ∈ six J, ‖F v‖^2) * ∑ v ∈ six J, ‖G v‖^2) :=
      cauchy_roots (six J) (fun v => ‖F v‖^2) (fun v => ‖G v‖^2)
        (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
    _ ≤ _ := by
      apply Real.sqrt_le_sqrt
      apply mul_le_mul
      · exact sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => sq_nonneg _)
      · exact sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => sq_nonneg _)
      · exact sum_nonneg (fun _ _ => sq_nonneg _)
      · exact sum_nonneg (fun _ _ => sq_nonneg _)

end PrimeGap37.PreRows
end

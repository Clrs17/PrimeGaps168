import Target168ExtGBand
import Target168PeriodFrontAxes

/-! research/dhl37/target168_periodfront_window.md §16 and
research/dhl37/target168_periodfront_bilinear.md §5.

The two axes B = 0 and k = 0 are kept separate from the window support.
The joint mask E = (|B|, E*M*d) is written as the original coprimality
restriction of d with B/E; no condition (k,M*d)=1 is ever imposed. -/

noncomputable section
open Finset PrimeGap182Audit
open scoped SchwartzMap FourierTransform ComplexConjugate
namespace PrimeGap37.ExtG
open PrimeGap37.PeriodFront PrimeGap37.PeriodFront.Window

/-! ### The joint mask, without any condition on k -/

/-- E = (|B|, E*M*d) is exactly the pair of original coprimality conditions.
The frequency k does not occur, so no (k,M*d)=1 hypothesis is added. -/
theorem band_mask_iff {E M d : ℕ} (hE : 0 < E) (B : ℤ) :
    B.natAbs.gcd (E*(M*d)) = E ↔
      (E:ℤ)∣B ∧ M.Coprime (B/(E:ℤ)).natAbs ∧ d.Coprime (B/(E:ℤ)).natAbs :=
  full_gcd hE M d B

/-! ### The window support already excludes both axes -/

theorem axes_separated {a b H K₀ : ℕ} {F : Finset Triple}
    (hF : ∀ t ∈ F, freq_box a b H K₀ t) :
    (∀ t ∈ F, t.2 ≠ 0) ∧ (∀ t ∈ F, det b a t ≠ 0) :=
  ⟨fun t ht => (hF t ht).2.2.1, fun t ht => (hF t ht).2.2.2.1⟩

/-! ### The k = 0 axis -/

/-- At k = 0 the completed sum has the exact size 1/sqrt(M d). -/
theorem band_k_zero_completed {M d c e E : ℕ} [NeZero (c*e)]
    (hL : Squarefree (M*d)) (hE : E.Coprime (M*d)) (hC : (c*e).Coprime (M*d))
    (n₀ : ZMod (c*e)) (A ρ : Points) (hA : ∀ p ∈ (M*d).primeFactors, IsUnit (A p))
    {B : ℤ} (hB : (E:ℤ)∣B) (hb : (M*d).Coprime (B/(E:ℤ)).natAbs) :
    ‖completed M d c e E n₀ A ρ B 0‖^2 = ((M*d:ℕ):ℝ)⁻¹ :=
  completed_zero hL hE hC n₀ A ρ hA hB hb

/-- The k = 0 term of the second Poisson sum, with the actual prefactor
N/(c e sqrt(M d)) of the expanded band, has modulus exactly N/(c e M d). -/
theorem band_k_zero_term {M d c e E : ℕ} [NeZero (c*e)]
    (hL : Squarefree (M*d)) (hE : E.Coprime (M*d)) (hC : (c*e).Coprime (M*d))
    (n₀ : ZMod (c*e)) (A ρ : Points) (hA : ∀ p ∈ (M*d).primeFactors, IsUnit (A p))
    {B : ℤ} (hB : (E:ℤ)∣B) (hb : (M*d).Coprime (B/(E:ℤ)).natAbs)
    {N : ℝ} (hN : 0 ≤ N) :
    ‖((N:ℂ)/(((c*e:ℕ):ℂ)*(Real.sqrt (M*d:ℕ):ℂ))) * completed M d c e E n₀ A ρ B 0‖ =
      N/(((c*e:ℕ):ℝ)*(M*d:ℕ)) := by
  have hcast : ((N/((c*e:ℕ)*Real.sqrt (M*d:ℕ)):ℝ):ℂ) =
      (N:ℂ)/(((c*e:ℕ):ℂ)*(Real.sqrt (M*d:ℕ):ℂ)) := by
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [← hcast]
  exact normalized_zero hL hE hC n₀ A ρ hA hB hb hN

/-! ### The B = 0 axis -/

/-- On the zero-determinant axis the two long frequencies are (h1,h2) = (b*nu,a*nu). -/
theorem det_zero_pair {w w' : ℕ} (hw : 0 < w) {t : Triple}
    (h : det (detB w w') (detA w w') t = 0) :
    ∃ ν : ℤ, t.1.1 = (detB w w':ℤ)*ν ∧ t.1.2 = (detA w w':ℤ)*ν := by
  have hab : (detA w w').Coprime (detB w w') := detA_coprime_detB hw
  have hp : (detB w w':ℤ) ≠ 0 := by exact_mod_cast (detB_pos hw).ne'
  have hy : Gram.y (detB w w') (detA w w') (0,t.1.1,t.1.2) = 0 := h
  exact (Gram.det_zero_iff (u:=(0,t.1.1,t.1.2)) hab.symm.isCoprime hp).mp hy

/-- The zero-determinant axis carries at most 2H/b frequency pairs. -/
theorem det_zero_count {w w' : ℕ} (hw : 0 < w) {H : ℝ} (hH : 0 < H)
    (S : Finset (ℤ × ℤ))
    (hS : ∀ t ∈ S, t.1 ≠ 0 ∧ |(t.1:ℝ)| ≤ H ∧
      t.1*(detA w w':ℤ) - t.2*(detB w w':ℤ) = 0) :
    (S.card:ℝ) ≤ 2*(H/detB w w') :=
  diagonal_count (detA_coprime_detB hw) (detB_pos hw) hH S hS

#print axioms band_mask_iff
#print axioms axes_separated
#print axioms band_k_zero_completed
#print axioms band_k_zero_term
#print axioms det_zero_pair
#print axioms det_zero_count
end PrimeGap37.ExtG

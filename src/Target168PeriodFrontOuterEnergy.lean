import Target168PeriodFrontOuterSignal

/-! research/dhl37/target168_periodfront_outer.md §21. Full expansion of the actual
short-axis positive energy. Only finite changes in the order of
summation occur here. No restriction on the sign of B is made. -/
noncomputable section
open Finset
open scoped ComplexConjugate SchwartzMap Classical
namespace PrimeGap37.PeriodFront.Outer

def shortSum (dual : Bool) (V : Member → ℕ) (o y : Label) (t t' : Entry)
    (N C : ℝ) (φ : ℝ → ℝ) (a i j : ℕ) (ℓ k k' : ℤ) :=
  ∑ n ∈ Icc 1 (top C N), (φ (n/N):ℂ)*physical dual V o y t t' a i j n ℓ k k'

def rowValue (S : Finset Member) {G : ℕ} (χ : Palette G) (dual : Bool)
    (V : Member → ℕ) (o y : Label) (z : Member → ℂ)
    (A M N C : ℝ) (ψ : 𝓢(ℝ,ℂ)) (φ : ℝ → ℝ) (a i j : ℕ) (ℓ : ℤ) :=
  ∑ t ∈ cells S χ dual V o y, ∑ t' ∈ cells S χ dual V o y,
    ∑ k ∈ frequencies A o, ∑ k' ∈ frequencies A o,
      pairCoef χ z t t' M ψ k k' * shortSum dual V o y t t' N C φ a i j ℓ k k'

variable {G a i j : ℕ} {S : Finset Member} {V : Member → ℕ}

theorem row_exact (h : Held V S G)
    (ha : a.Coprime G) (hi : i.Coprime G) (hj : j.Coprime G)
    (χ : Palette G) (dual : Bool) (o y : Label) (z : Member → ℂ)
    (A M N C : ℝ) (ψ : 𝓢(ℝ,ℂ)) (φ : ℝ → ℝ) (ℓ : ℤ) :
    ((∑ n ∈ Icc 1 (top C N),
       φ (n/N)*‖signal S χ dual V o y z A M ψ a i j n ℓ‖^2:ℝ):ℂ) =
      rowValue S χ dual V o y z A M N C ψ φ a i j ℓ := by
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
    signal_gram h ha hi hj,mul_sum]
  rw [rowValue,sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t' _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k' _ => ?_
  rw [shortSum,mul_sum]
  exact sum_congr rfl fun n _ => mul_left_comm _ _ _

theorem right_exact (h : Held V S G)
    (ha : a.Coprime G) (hi : i.Coprime G) (hj : j.Coprime G)
    (χ : Palette G) (dual : Bool) (o : Label) (z : Member → ℂ)
    (A M N C : ℝ) (ψ : 𝓢(ℝ,ℂ)) (φ : ℝ → ℝ) (ℓ : ℤ) :
    (rightEnergy S χ dual V o z A M N C ψ φ a i j ℓ:ℂ) =
      ∑ y ∈ rows S χ dual V o, rowValue S χ dual V o y z A M N C ψ φ a i j ℓ := by
  rw [rightEnergy,Complex.ofReal_sum]
  exact sum_congr rfl fun y _ => row_exact h ha hi hj χ dual o y z A M N C ψ φ ℓ

#print axioms row_exact
#print axioms right_exact
#print axioms signal_gram
#print axioms lifted_pair
end PrimeGap37.PeriodFront.Outer

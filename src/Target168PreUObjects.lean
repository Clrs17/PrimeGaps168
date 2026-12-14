import Target168PreUBV
/-! target168_periodfront_outer.md §§1–2. Natural-x labels with the
original uniform support, bound and coprime Siegel–Walfisz hypotheses.
Reuse 186:115179 with T = 1 and θ = .499999. -/
noncomputable section
open Finset Filter PrimeGap186 Classical
namespace PrimeGap37.PeriodFront.Outer
def supported (x M c C W : ℝ) (k : ℕ) (α : ℕ →₀ ℂ) : Prop :=
  ∀ n ∈ α.support, c*M ≤ (n:ℝ) ∧ (n:ℝ) ≤ C*M ∧
    ‖α n‖ ≤ W*(n.divisors.card:ℝ)^k*(Real.log x)^k

def shortSW (x N A K : ℝ) (s : ℕ) (β : ℕ →₀ ℂ) : Prop :=
  ∀ q r a : ℕ, 0 < q → 0 < r → a.Coprime q →
    ‖fullDiscrepancy (β.filter (fun n => n.Coprime r)) q a‖ ≤
      K*((q*r).divisors.card:ℝ)^s*N/(Real.log x)^A

variable {ι : Type*}

def atLabel (active : ℕ → ι → Prop) (x : ℝ) (i : ι) : Prop :=
  x=(⌊x⌋₊:ℝ) ∧ active ⌊x⌋₊ i

def scaleReal (active : ℕ → ι → Prop) (M : ℕ → ι → ℝ) (x : ℝ) (i : ι) : ℝ :=
  if atLabel active x i then M ⌊x⌋₊ i else Real.sqrt x

def coeffReal (active : ℕ → ι → Prop) (α : ℕ → ι → ℕ →₀ ℂ)
    (x : ℝ) (i : ι) : ℕ →₀ ℂ :=
  if atLabel active x i then α ⌊x⌋₊ i else 0

variable {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ} {α β : ℕ → ι → ℕ →₀ ℂ}
  {k s : ℕ} {c C W : ℝ}

theorem coeff_nat {x : ℕ} {i : ι} (hi : active x i) (α : ℕ → ι → ℕ →₀ ℂ) :
    coeffReal active α x i = α x i := by
  have ht : atLabel active x i := by
    rw [atLabel,Nat.floor_natCast]
    exact ⟨rfl,hi⟩
  rw [coeffReal,ite_eq_left ht,Nat.floor_natCast]

theorem global_bound {t U : ℝ} {f : ℕ →₀ ℂ} (hw : 0 ≤ W) (ht : 1 ≤ t)
    (h : supported t U c C W k f) (n : ℕ) :
    ‖f n‖ ≤ W * (n.divisors.card:ℝ)^k * (Real.log t)^k := by
  by_cases hn : n ∈ f.support
  · exact (h n hn).2.2
  rw [Finsupp.notMem_support_iff.mp hn,norm_zero]
  have hh := Real.log_nonneg ht
  positivity

def permitted (x : ℕ) (p : ℕ × ℕ) : Prop :=
  0 < p.1 ∧ p.1 ≤ ⌊(x:ℝ)^(1:ℝ)⌋₊ ∧
  0 < p.2 ∧ p.2 ≤ ⌊(x:ℝ)^(0.499999:ℝ)⌋₊ ∧ p.1.Coprime p.2

theorem convolve_comm (α β : ℕ →₀ ℂ) :
    finiteConvolution α β = finiteConvolution β α := by
  unfold finiteConvolution
  rw [mul_comm]
end PrimeGap37.PeriodFront.Outer

import Target168ExtVHWire
import Target168MovingPoisson

/-! target168_rough_initial §§1–3. Initial Poisson with the actual additive
character and the axisWeight of package V. -/
open Finset
open scoped FourierTransform ContDiff Classical
noncomputable section
namespace PrimeGap37.PrePoisson
open RoughInitial MovingFarey ExtV
variable {q : ℕ} [NeZero q]

theorem phase_eq (h : ℤ) (u : Root q) :
    wave ((h : ℝ) * (((u : ZMod q).val : ℝ) / q)) =
      phase ZMod.stdAddChar (h : ZMod q) u := by
  have he : ((h * ((u : ZMod q).val : ℤ) : ℤ) : ZMod q) = (h : ZMod q) * (u : ZMod q) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [phase, ← he, ZMod.stdAddChar_coe, wave, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

def lattice (F : ℝ → ℂ) (N : ℝ) (u : Root q) : ℂ :=
  ∑' k : ℤ, F ((((u : ZMod q).val : ℝ) + q * (k : ℝ)) / N)

theorem axis_poisson (F : ℝ → ℂ) (hc : HasCompactSupport F) (hs : ContDiff ℝ ∞ F)
    {N : ℝ} (hN : 0 < N) (u : Root q) :
    lattice F N u = ∑' h : ℤ,
      ((N : ℂ) / q * axisWeight (𝓕 F) N q h) * phase ZMod.stdAddChar (h : ZMod q) u := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have h := scaled_poisson F hc hs (div_pos hq hN) 0 (((u : ZMod q).val : ℝ) / q)
  refine Eq.trans ?_ (h.trans ?_)
  · refine tsum_congr fun k => ?_
    rw [zero_mul, show wave 0 = 1 by simp [wave], one_mul]
    congr 1
    field_simp
  · refine tsum_congr fun k => ?_
    rw [phase_eq, sub_zero, inv_div, Complex.real_smul, Complex.ofReal_div,Complex.ofReal_natCast,
      axisWeight, div_div_eq_mul_div]

def meanPiece (q : ℕ) [NeZero q] (ψ₁ ψ₂ ψ₃ : ℝ → ℂ)
    (N₁ N₂ N₃ L₁ L₂ L₃ N : ℝ) : ℂ :=
  ∑ h ∈ freqBox L₁, ∑ k ∈ freqBox L₂, ∑ l ∈ freqBox L₃,
    (axisWeight ψ₁ N₁ q h * axisWeight ψ₂ N₂ q k * axisWeight ψ₃ N₃ q l) *
    ((N : ℂ) / (q : ℂ)^3) *
    (ram ZMod.stdAddChar (h : ZMod q) * ram ZMod.stdAddChar (k : ZMod q) *
      ram ZMod.stdAddChar (l : ZMod q) / (q.totient : ℂ))

theorem meanPiece_le (ψ₁ ψ₂ ψ₃ : ℝ → ℂ) (N₁ N₂ N₃ L₁ L₂ L₃ N : ℝ) (hN : 0 ≤ N) :
    ‖meanPiece q ψ₁ ψ₂ ψ₃ N₁ N₂ N₃ L₁ L₂ L₃ N‖ ≤
      unitAverage q ZMod.stdAddChar ψ₁ ψ₂ ψ₃ N₁ N₂ N₃ L₁ L₂ L₃ N := by
  unfold meanPiece unitAverage
  refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => le_of_eq ?_)
  simp only [norm_mul,norm_div,norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hN,Complex.norm_natCast]
  ring

#print axioms phase_eq
#print axioms axis_poisson
#print axioms meanPiece_le
end PrimeGap37.PrePoisson
end

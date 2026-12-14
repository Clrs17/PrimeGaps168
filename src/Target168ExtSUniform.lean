import Target168ExtSBand

/-! research/dhl37/target168_periodfront_bilinear.md §6 (10).

The prefactor conversion that turns the single-window bound of
`PrimeGap37.ExtG.group_window` into the uniform form (10): under the lower half
of `Λ ≍ M D'` of §6 the window prefactor B₀ N/(ce sqrt(M D')) is at most
B₀ N sqrt K/(ce sqrt Λ), where N/(ce sqrt Λ) = sqrt Λ/T' is the prefactor of
(10). -/

noncomputable section
open Finset PrimeGap182Audit
open scoped SchwartzMap
namespace PrimeGap37.ExtS
open PrimeGap37.ExtG
open PrimeGap37.PeriodFront
open PrimeGap37.PeriodFront.Window
open PrimeGap37.PeriodFront.Bilinear

/-- The prefactor conversion of §6. -/
theorem prefactor_le {B₀ N ce M D' Λ K : ℝ} (hB₀ : 0 ≤ B₀) (hN : 0 ≤ N) (hce : 0 < ce)
    (hMD : 0 < M*D') (hK : 0 < K) (hΛ : 0 < Λ) (h : Λ/K ≤ M*D') :
    B₀*N/(ce*Real.sqrt (M*D')) ≤ B₀*N*Real.sqrt K/(ce*Real.sqrt Λ) := by
  have hsq : Real.sqrt Λ/Real.sqrt K ≤ Real.sqrt (M*D') := by
    have h1 : Real.sqrt (Λ/K) ≤ Real.sqrt (M*D') := Real.sqrt_le_sqrt h
    have h2 : Real.sqrt (Λ/K) = Real.sqrt Λ/Real.sqrt K :=
      Real.sqrt_div (x := Λ) (y := K) hΛ.le
    rwa [h2] at h1
  have hinv : 1/Real.sqrt (M*D') ≤ Real.sqrt K/Real.sqrt Λ := by
    have hp1 : 0 < Real.sqrt (M*D') := Real.sqrt_pos.mpr hMD
    have hp2 : 0 < Real.sqrt Λ := Real.sqrt_pos.mpr hΛ
    rw [div_le_div_iff₀ hp1 hp2]
    have h3 : Real.sqrt Λ ≤ Real.sqrt (M*D') * Real.sqrt K :=
      (div_le_iff₀ (by positivity : 0 < Real.sqrt K)).mp hsq
    have h4 : Real.sqrt K * Real.sqrt (M*D') = Real.sqrt (M*D') * Real.sqrt K := mul_comm _ _
    linarith
  have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ B₀*N/ce)
  calc B₀*N/(ce*Real.sqrt (M*D'))
      = B₀*N/ce*(1/Real.sqrt (M*D')) := by ring
    _ ≤ B₀*N/ce*(Real.sqrt K/Real.sqrt Λ) := hmul
    _ = B₀*N*Real.sqrt K/(ce*Real.sqrt Λ) := by ring

#print axioms prefactor_le
end PrimeGap37.ExtS

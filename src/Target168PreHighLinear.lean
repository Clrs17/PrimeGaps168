import Target168PreHighAxes
/-! Exact original coefficient. Its phase is chosen *before* either
the ordered triples or the common-frequency product are opened. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open PrePoisson RoughInitial ExtV
variable {q : ℕ+} {X : ℕ} {x y z : FreeAxis}

def fullMode (q : ℕ+) (a : ℕ) (ms : Finset ℕ+) (α : ℕ+ → ℂ)
    (x y z : FreeAxis) (h : Fourier) : ℂ :=
  if ha : a.Coprime q.val then
    ∑ m ∈ ms, if hm : m.val.Coprime q.val then α m *
      (mode q.val x.ft x.N h.h₁ * mode q.val y.ft y.N h.h₂ * mode q.val z.ft z.N h.h₃ *
        complete ZMod.stdAddChar (ZMod.unitOfCoprime a ha / ZMod.unitOfCoprime m hm)
          (h.h₁ : ZMod q.val) (h.h₂ : ZMod q.val) (h.h₃ : ZMod q.val)) else 0
  else 0

theorem actual_modes (q : ℕ+) (a : ℕ) (ms : Finset ℕ+) (α : ℕ+ → ℂ)
    (x y z : FreeAxis) (X : ℕ) :
    trueClass q a ms α x y z (trunc X) =
    ∑ h ∈ modes X q x y z, fullMode q a ms α x y z h := by
  by_cases ha : a.Coprime q.val
  · simp only [trueClass,fullMode,dite_eq_left ha,liveClass]
    rw [sum_comm (s:=modes X q x y z)]
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : m.val.Coprime q.val
    · simp only [dite_eq_left hm,fullClass,truePiece,← mul_sum]
      congr 1
      exact (mode_sum (X:=X) (q:=q) (x:=x) (y:=y) (z:=z) (fun r s t =>
        mode q.val x.ft x.N r * mode q.val y.ft y.N s * mode q.val z.ft z.N t *
        complete ZMod.stdAddChar (ZMod.unitOfCoprime a ha / ZMod.unitOfCoprime m hm)
          (r : ZMod q.val) (s : ZMod q.val) (t : ZMod q.val))).symm
    · simp [hm]
  · simp [trueClass,fullMode,ha]

def phaseWeight (q : ℕ+) (z : ℂ) : ℂ := (weight q.val : ℂ) * ((‖z‖:ℂ) / z)

theorem phase_cap (q : ℕ+) (z : ℂ) : ‖phaseWeight q z‖ ≤ weight q.val := by
  have hw : 0 ≤ weight q.val := by unfold weight; positivity
  by_cases hz : z = 0
  · simpa [hz,phaseWeight] using hw
  simp [phaseWeight,abs_of_nonneg hw,hz]

theorem before_sign (Q : Finset ℕ+) (a : ℕ) (ms : Finset ℕ+) (α : ℕ+ → ℂ)
    (x y z : FreeAxis) (X : ℕ) :
    (∑ q ∈ Q, ExtH.tau q ^ 7 * ‖trueClass q a ms α x y z (trunc X)‖) =
    ‖∑ q ∈ Q, ∑ h ∈ modes X q x y z,
      phaseWeight q (trueClass q a ms α x y z (trunc X)) * fullMode q a ms α x y z h‖ := by
  have he (q : ℕ+) (w : ℂ) : phaseWeight q w * w = (weight q.val:ℂ) * (‖w‖:ℂ) := by
    by_cases h : w=0
    · simp [h]
    rw [phaseWeight,mul_assoc,div_mul_cancel₀ _ h]
  simp_rw [← mul_sum,← actual_modes,he,← Complex.ofReal_mul,← Complex.ofReal_sum]
  rw [Complex.norm_real,Real.norm_of_nonneg (by unfold weight; positivity)]
  rfl

#print axioms actual_modes
#print axioms phase_cap
#print axioms before_sign

end PrimeGap37.PreDiv
end

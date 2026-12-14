import Target168PreRowsPeriodic
import Target168PreRowsAxis
import Target168PreRowsPrimeProduct
import Target168PreRowsSecond
/-! 182 (crt) as a finite identity only. The ordered prime product uses
the complete local functions with the prescribed prime twists. All
convergence and physical reindexing are supplied locally. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreSecond
open PreDiv PreShared PreMoving PreCenter
set_option maxHeartbeats 3200000

variable {X a v : ℕ} {H u s l M : ℝ} {t : Triple} {S : Finset ℕ} {R : ℕ → Finset ℕ}
    {r : ℕ × ℕ} {ψ : ℤ → ℝ} {φ : ℝ → ℂ}

open scoped FourierTransform SchwartzMap

def rawFourier (t : Triple) (a v : ℕ) (r p : ℕ × ℕ) (c : ℤ) : ℂ :=
  let U := (reduce r).1
  let V := (reduce r).2
  let W := v*common r
  let J := effective a t
  if c = 0 then kernel0 (a*P t) (b t) U V W p.1 p.2
  else (Real.sqrt ((U:ℝ)*V) : ℂ) *
    (∏ k ∈ U.primeFactors, rawLeg J U V W p.1 c k) *
    star (∏ k ∈ V.primeFactors, rawLeg J V U W p.2 (-c) k) *
    localC J U V W p.1 p.2 c

def CRT (t : Triple) (a : ℕ) : Prop :=
  ∀ (v : ℕ) (r p : ℕ × ℕ), (reduce r).1.Coprime (reduce r).2 →
    ∀ h : InZero (a*P t) (b t) (reduce r).1 (reduce r).2 (v*common r) p.1 p.2,
    letI : NeZero (C v r) := ⟨(C_pos (p:=p) h).ne'⟩
    ∀ c : ℤ, dft (C v r) (G t a v r p) c = rawFourier t a v r p c

theorem complete_to_normalized {p : ℕ × ℕ}
    (huv : (reduce r).1.Coprime (reduce r).2)
    (h : InZero (a*P t) (b t) (reduce r).1 (reduce r).2 (v*common r) p.1 p.2)
    (c : ℤ) :
    rawFourier t a v r p c = fourierG t a v r p c := by
  simp only [rawFourier,fourierG,
    outer_crt (effective a t) c h.sqU huv.symm h.first.2.2.1 h.first.2.2.2,
    outer_crt (effective a t) (-c) h.sqV huv h.second.2.2.1 h.second.2.2.2]

theorem poisson_of_crt (t : Triple) (a : ℕ) (hCRT : CRT t a)
    {Hb : ℝ} (hH : 0 < Hb) (Ψ : 𝓢(ℝ,ℂ)) (hc : HasCompactSupport Ψ)
    (hr : ∀ x : ℝ, ((Ψ x).re:ℂ) = Ψ x) :
    Poisson t a (fun ℓ => (Ψ ((ℓ:ℝ)/Hb)).re) (fun ξ => (Hb:ℂ) * (𝓕 Ψ) (ξ*Hb)) := by
  intro v r p huv h
  let _ : NeZero (C v r) := ⟨(C_pos (p:=p) h).ne'⟩
  have hm := axis_second hH Ψ hc (G t a v r p) (G_period t a v r p)
  simp only [physical,hr]
  refine hm.congr_fun fun c => ?_
  rw [hCRT v r p huv h c,complete_to_normalized (p:=p) huv h c]
  have hC : ((C v r:ℕ):ℝ) = ((reduce r).1:ℝ)*(reduce r).2*((v:ℝ)*common r) := by
    simp only [C,Nat.cast_mul]
  simp only [mode,← hC,PrePoisson.AxisSource.sample,Complex.ofReal_div,Complex.ofReal_natCast]
  rw [show (c:ℝ)/C v r*Hb = (c:ℝ)*Hb/C v r by ring]
  ring

end PrimeGap37.PreSecond
end

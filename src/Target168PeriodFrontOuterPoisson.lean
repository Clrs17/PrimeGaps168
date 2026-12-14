import Target168PeriodFrontOuterSample

/-! research/dhl37/target168_periodfront_outer.md §22. On fixing S and d₀ there is
one CRT class n₀ for every admissible d. The signed k=0 term is kept.
All three original scales are retained. -/
noncomputable section
open Finset
open scoped SchwartzMap FourierTransform
namespace PrimeGap37.PeriodFront.Outer
open Opening Window

variable {c M d d₀ E r L s : ℕ} {S : Finset ℕ} {N C l : ℝ}
  {ψ : 𝓢(ℝ,ℂ)} {φ : ℝ → ℝ}

theorem fixed_face [NeZero c] {e : ℕ} (hd : Nat.ModEq (c*e) d d₀)
    (hr : d*s=r) (hl : L=E*(M*d)) (b i j : ℕ) (ℓ B : ℤ) :
    face c L r b i j ℓ B = face c (E*(M*d₀):ℕ) (d₀*s:ℕ) b i j ℓ B ∧
    lines c r i j ℓ = lines c (d₀*s) i j ℓ := by
  have hc := hd.of_dvd (dvd_mul_right c e)
  have ht : Nat.ModEq c r (d₀*s) := hr ▸ hc.mul_right s
  have hu : Nat.ModEq c L (E*(M*d₀)) := hl.symm ▸ (hc.mul_left M).mul_left E
  rw [(ZMod.natCast_eq_natCast_iff _ _ c).mpr hu,(ZMod.natCast_eq_natCast_iff _ _ c).mpr ht]
  exact ⟨rfl,lines_congr ht i j ℓ⟩

theorem line_poisson [NeZero (c*lineMod S)] (hE : Squarefree E)
    (hc : c.Coprime E) (hS : S∈E.primeFactors.powerset)
    (hn : 0<N) (hl : 0<l) (hs : Function.support φ ⊆ Set.Icc l (C+1))
    (he : ∀ t, ψ t=(φ t:ℂ)) (hf : HasCompactSupport ψ) (M b d₀ : ℕ) (A ρ : Points) (B : ℤ) :
    ∃ n₀ : ZMod (c*lineMod S), ∀ d : ℕ, ∀ [NeZero (M*d)],
      Nat.ModEq (c*lineMod S) d d₀ →
      HasSum (fun k : ℤ =>
        ((N:ℂ)/(((c*lineMod S:ℕ):ℂ)*(Real.sqrt (M*d:ℕ):ℂ))) *
          (𝓕 ψ) ((k:ℝ)*N/(c*lineMod S*(M*d):ℕ)) *
          completed M d c (lineMod S) E n₀ A ρ B k)
        (lineSum c b M d E A ρ B S N C φ) := by
  have hp : ∀ p∈S, Nat.Prime p :=
    fun p h => Nat.prime_of_mem_primeFactors (mem_powerset.mp hS h)
  have hu := hc.of_dvd_right (Window.line_divisor hE hS)
  obtain ⟨n₀,h⟩ := actual_line hp hu ρ d₀ (b:ZMod c)
  refine ⟨n₀,?_⟩
  intro d _ hd
  have hz := physical_hasSum (M:=M) (d:=d) (c:=c) (e:=lineMod S) (E:=E)
    hn ψ hf n₀ A ρ B
  rw [reduced_class hn hl hs he] at hz
  have hx (n : ℕ) : lineTest c b d ρ S n ↔ (n:ZMod (c*lineMod S))=n₀ := by
    simpa only [lineTest,Int.cast_natCast] using h d hd n
  simpa only [lineSum,residual,hx] using hz

#print axioms fixed_face
#print axioms line_poisson
#print axioms PrimeGap37.PeriodFront.Window.actual_line
#print axioms PrimeGap37.PeriodFront.Window.physical_hasSum
end PrimeGap37.PeriodFront.Outer

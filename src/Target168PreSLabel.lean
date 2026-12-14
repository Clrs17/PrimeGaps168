import Target168PreSReal

/-! Bilinear §§5–6. Fix the common CRT origin before all frequency
choices, then instantiate ExtS.Label for the same owners and real
rows. Only the group support and the coefficient inequalities of
the expansion remain to be supplied by the caller. -/
open Finset
open scoped Classical SchwartzMap FourierTransform
noncomputable section
namespace PrimeGap37.PreS
open ExtG PeriodFront PeriodFront.Outer PeriodFront.Bilinear PeriodFront.Window
open PeriodFront.Opening

variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ} {G : ℕ}
    {dual : Bool} {o : Outer.Label} {a : Assigned p S V G dual o} {χ : Palette G}
    {r₀ s₁ s₂ w w' E₁ E₂ d d' : ℕ}

theorem AtRow.fixed_points (u : AtRow a χ r₀ s₁ s₂ w w' E₁ d)
    (v : AtRow a χ r₀ s₁ s₂ w w' E₁ d') (α i j : ℕ) (ℓ : ℤ) :
    localRoot (owner₁ u.t u.t') (owner₂ u.t u.t') α i j =
      localRoot (owner₁ v.t v.t') (owner₂ v.t v.t') α i j ∧
    localShift (owner₂ u.t u.t') (r₀*E₁) ℓ = localShift (owner₂ v.t v.t') (r₀*E₁) ℓ := by
  rw [(u.owners v).1,(u.owners v).2]
  exact ⟨rfl,rfl⟩

/-- The earlier line_poisson theorem binds B before the existential.
Select the origin with actual_line, independent of B, then apply the
same physical_hasSum and reduced_class. -/
theorem all_origins {c E : ℕ} {T : Finset ℕ} [NeZero (c*lineMod T)]
    {N C l : ℝ} {φ : ℝ → ℝ} {ψ : 𝓢(ℝ,ℂ)}
    (hE : Squarefree E) (hc : c.Coprime E) (hT : T ∈ E.primeFactors.powerset)
    (hn : 0 < N) (hl : 0 < l) (hs : Function.support φ ⊆ Set.Icc l (C+1))
    (he : ∀ t, ψ t=(φ t:ℂ)) (hf : HasCompactSupport ψ)
    (b d₀ : ℕ) (ρ : Points) :
    ∃ n₀ : ZMod (c*lineMod T), ∀ (A : Points) (B : ℤ) (M d : ℕ), ∀ [NeZero (M*d)],
      Nat.ModEq (c*lineMod T) d d₀ →
      HasSum (poissonTerm M d c (lineMod T) E n₀ A ρ B N ψ)
        (lineSum c b M d E A ρ B T N C φ) := by
  have hp : ∀ q ∈ T, Nat.Prime q :=
    fun _ h => Nat.prime_of_mem_primeFactors (mem_powerset.mp hT h)
  obtain ⟨n₀,h⟩ := actual_line hp (hc.of_dvd_right (Window.line_divisor hE hT)) ρ d₀ (b:ZMod c)
  refine ⟨n₀,?_⟩
  intro A B M d _ hd
  have hz := physical_hasSum (M:=M) (d:=d) (c:=c) (e:=lineMod T) (E:=E)
    hn ψ hf n₀ A ρ B
  rw [reduced_class hn hl hs he] at hz
  have hx (n : ℕ) : lineTest c b d ρ T n ↔ (n:ZMod (c*lineMod T))=n₀ := by
    simpa only [lineTest,Int.cast_natCast] using h d hd n
  simp only [lineSum,Outer.residual,hx]
  exact hz

theorem actual_label {e d₀ α i j : ℕ} [NeZero (p.c*e)]
    (dy : Dyadic p) (hC : 8 ≤ p.C₁) (hX : 64*p.C₁ < p.x^(0.000002-13*drift))
    (h₁ : 0 < E₁) (h₂ : 0 < E₂) (hdiv : E₂ ∣ lzero r₀ s₁ s₂ w w')
    (he : e ∣ E₁*E₂)
    (hα : α.Coprime G) (hi : i.Coprime G) (hj : j.Coprime G) (ℓ : ℤ)
    (u : AtRow a χ r₀ s₁ s₂ w w' E₁ d)
    (n₀ : ZMod (p.c*e)) (U : Finset ℕ)
    (hU : ∀ d' ∈ U, Nat.ModEq (p.c*e) d' d₀ ∧
      Nonempty (AtRow a χ r₀ s₁ s₂ w w' E₁ d'))
    (F : Finset Triple) (v : Triple → ℂ) (m : ∀ d, ZMod d → ℂ)
    (hF : ∀ t ∈ F, freq_box (detA w w') (detB w w') p.H₀ (p.cutK w w' E₁ E₂ e) t)
    (hv : ∀ t ∈ F, ‖v t‖ ≤ p.Vweight) (hm : ∀ d' ∈ U, ∀ z, ‖m d' z‖ ≤ p.B) :
    ExtS.Label s₁ s₂ w w' E₁ E₂ p.c e p.D (p.Xc w w' E₁ E₂ e) p.H₀ (p.cutK w w' E₁ E₂ e)
      r₀ d₀ n₀ (localRoot (owner₁ u.t u.t') (owner₂ u.t u.t') α i j)
      (localShift (owner₂ u.t u.t') (r₀*E₁) ℓ) U F v m p.N p.B p.Vweight := by
  have hs := (u.valid hdiv).1.of_mul_right.of_mul_left
  have hd := p.hd
  have hx := p.Xpos
  have hc := p.hc
  have ha := p.ha
  have hg := u.pair.gone
  have he' : 0 < e := Nat.pos_of_dvd_of_pos he (Nat.mul_pos h₁ h₂)
  have hpx := p.xone
  refine ⟨h₁,h₂,he,hs.ne_zero,hs,by positivity,?_,
    u.pair.box dy hX u.sizes h₁ h₂ hdiv he,?_,?_,u.pair.wpos,u.pair.w'pos,
    u.pair.freq hC h₁ h₂ e,hF,p.hVw,hv,p.hn.le,p.hB,hm⟩
  · unfold Scales.Xc Scales.Xp Scales.J
    positivity
  · intro d' hd'
    obtain ⟨hmod,⟨r⟩⟩ := hU d' hd'
    exact ⟨(r.valid hdiv).1,(r.valid hdiv).2.1,hmod,r.lengths h₁⟩
  · intro d' hd' q hq
    obtain ⟨r⟩ := (hU d' hd').2
    exact pole_prime_unit (r.valid hdiv).2.2 hα hi hj _ _ q hq

#print axioms AtRow.fixed_points
#print axioms all_origins
#print axioms actual_label
end PrimeGap37.PreS
end

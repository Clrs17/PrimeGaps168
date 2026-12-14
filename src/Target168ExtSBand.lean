import Target168ExtSPeel

/-! research/dhl37/target168_periodfront_bilinear.md §6 and
research/dhl37/target168_periodfront_outer.md §§13–16.

For one fixed group of bilinear §6 (the labels s₁, s₂, w, w', E₁, E₂, e and c
are fixed, as well as the line number) this file performs the actual finite
sum over the external labels r₀ and over the classes d₀ mod c e of the real
object `PrimeGap37.ExtG.groupBand`.  The bound of every label is the one of
`PrimeGap37.ExtG.group_window`; no new weight, window or error function is
introduced, and the three terms of (10) are kept. -/

noncomputable section
open Finset PrimeGap182Audit
open scoped SchwartzMap FourierTransform ComplexConjugate
namespace PrimeGap37.ExtS
open PrimeGap37.ExtG
open PrimeGap37.PeriodFront
open PrimeGap37.PeriodFront.Window
open PrimeGap37.PeriodFront.Bilinear

/-- The actual band of the fixed group, summed over the external labels r₀ and
over the classes d₀ mod c e. -/
def outerBand (s₁ s₂ w w' E₁ E₂ c e : ℕ) [NeZero (c*e)]
    (R0s D0s : Finset ℕ) (n₀ : ℕ → ℕ → ZMod (c*e)) (A ρ : ℕ → ℕ → Points)
    (U : ℕ → ℕ → Finset ℕ) (F : ℕ → ℕ → Finset Triple)
    (v : ℕ → ℕ → Triple → ℂ) (m : ℕ → ℕ → ∀ d, ZMod d → ℂ)
    (N D Mlong : ℝ) (ψ χ : 𝓢(ℝ,ℂ)) : ℂ :=
  ∑ r₀ ∈ R0s, ∑ d₀ ∈ D0s,
    groupBand r₀ s₁ s₂ w w' E₁ E₂ c e (n₀ r₀ d₀) (A r₀ d₀) (ρ r₀ d₀)
      (U r₀ d₀) (F r₀ d₀) (v r₀ d₀) (m r₀ d₀) N D Mlong ψ χ

/-- The hypotheses of `PrimeGap37.ExtG.group_window` for one label of the
fixed group.  They are exactly the hypotheses of that theorem, in its order. -/
structure Label (s₁ s₂ w w' E₁ E₂ c e : ℕ) [NeZero (c*e)] (D X : ℝ) (H K₀ : ℕ)
    (r₀ d₀ : ℕ) (n₀ : ZMod (c*e)) (A ρ : Points) (U : Finset ℕ) (F : Finset Triple)
    (v : Triple → ℂ) (m : ∀ d, ZMod d → ℂ) (N B₀ V : ℝ) : Prop where
  E₁pos : 0 < E₁
  E₂pos : 0 < E₂
  edvd : e ∣ E₁*E₂
  M0 : groupM r₀ s₁ s₂ w w' E₂ ≠ 0
  Msf : Squarefree (groupM r₀ s₁ s₂ w w' E₂)
  Dpos : 0 < D
  Xpos : 0 < X
  box : 2*X < (groupM r₀ s₁ s₂ w w' E₂ : ℝ)
  Ubox : ∀ d ∈ U, Squarefree ((E₁*E₂)*(groupM r₀ s₁ s₂ w w' E₂*d)) ∧
      c.Coprime ((E₁*E₂)*(groupM r₀ s₁ s₂ w w' E₂*d)) ∧
      d ≡ d₀ [MOD c*e] ∧ groupD' D (E₁:ℝ) ≤ (d:ℝ) ∧ (d:ℝ) ≤ 2*groupD' D (E₁:ℝ)
  unit : ∀ d ∈ U, ∀ p ∈ (groupM r₀ s₁ s₂ w w' E₂*d).primeFactors, IsUnit (A p)
  wpos : 0 < w
  w'pos : 0 < w'
  freq : ((detA w w':ℝ)+detB w w')*H*K₀ ≤ ((E₁*E₂:ℕ):ℝ)*X
  Fbox : ∀ t ∈ F, freq_box (detA w w') (detB w w') H K₀ t
  Vnn : 0 ≤ V
  vbound : ∀ t ∈ F, ‖v t‖ ≤ V
  Nnn : 0 ≤ N
  B₀nn : 0 ≤ B₀
  mbound : ∀ d ∈ U, ∀ x, ‖m d x‖ ≤ B₀

/-- The actual finite sum over the labels of one fixed group: the sum of the
real `groupBand` objects over r₀ and over the classes d₀ mod c e is bounded by
the number of classes times the sum over r₀ of the single-window bound of
`PrimeGap37.ExtG.group_window`. -/
theorem outerBand_bound (hK : AllIncidenceRankFourBounds) (ε : ℝ) (hε : 0 < ε) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (s₁ s₂ w w' E₁ E₂ c e : ℕ) [NeZero (c*e)] (R0s D0s : Finset ℕ)
        (n₀ : ℕ → ℕ → ZMod (c*e)) (A ρ : ℕ → ℕ → Points)
        (U : ℕ → ℕ → Finset ℕ) (F : ℕ → ℕ → Finset Triple)
        (v : ℕ → ℕ → Triple → ℂ) (m : ℕ → ℕ → ∀ d, ZMod d → ℂ)
        (D X N B₀ V Mlong : ℝ) (H K₀ : ℕ) (ψ χ : 𝓢(ℝ,ℂ)),
        (∀ r₀ ∈ R0s, ∀ d₀ ∈ D0s, Label s₁ s₂ w w' E₁ E₂ c e D X H K₀ r₀ d₀ (n₀ r₀ d₀)
            (A r₀ d₀) (ρ r₀ d₀) (U r₀ d₀) (F r₀ d₀) (v r₀ d₀) (m r₀ d₀) N B₀ V) →
        ‖outerBand s₁ s₂ w w' E₁ E₂ c e R0s D0s n₀ A ρ U F v m N D Mlong ψ χ‖ ≤
          (D0s.card:ℝ) * ∑ r₀ ∈ R0s,
            (5*(cap ψ χ)^3/2) * Real.sqrt C₀ *
              Real.sqrt ((groupM r₀ s₁ s₂ w w' E₂:ℝ)^ε) * groupD' D (E₁:ℝ) *
              (B₀*N/(((c*e:ℕ):ℝ)*
                Real.sqrt ((groupM r₀ s₁ s₂ w w' E₂:ℝ)*groupD' D (E₁:ℝ)))) *
              V * ((2*H/detB w w'+1:ℕ):ℝ) * X *
              peeledTerms (groupM r₀ s₁ s₂ w w' E₂:ℝ) (groupD' D (E₁:ℝ)) X := by
  obtain ⟨C₀,hC,h⟩ := group_window hK ε hε
  refine ⟨C₀,hC,?_⟩
  intro s₁ s₂ w w' E₁ E₂ c e _ R0s D0s n₀ A ρ U F v m D X N B₀ V Mlong H K₀ ψ χ hL
  have hnorm : ‖outerBand s₁ s₂ w w' E₁ E₂ c e R0s D0s n₀ A ρ U F v m N D Mlong ψ χ‖ ≤
      ∑ r₀ ∈ R0s, ∑ d₀ ∈ D0s,
        ‖groupBand r₀ s₁ s₂ w w' E₁ E₂ c e (n₀ r₀ d₀) (A r₀ d₀) (ρ r₀ d₀)
          (U r₀ d₀) (F r₀ d₀) (v r₀ d₀) (m r₀ d₀) N D Mlong ψ χ‖ := by
    unfold outerBand
    refine (norm_sum_le _ _).trans (sum_le_sum fun r₀ _ => norm_sum_le _ _)
  have hinner : ∀ r₀ ∈ R0s,
      ∑ d₀ ∈ D0s,
        ‖groupBand r₀ s₁ s₂ w w' E₁ E₂ c e (n₀ r₀ d₀) (A r₀ d₀) (ρ r₀ d₀)
          (U r₀ d₀) (F r₀ d₀) (v r₀ d₀) (m r₀ d₀) N D Mlong ψ χ‖ ≤
      (D0s.card:ℝ) *
        ((5*(cap ψ χ)^3/2) * Real.sqrt C₀ *
          Real.sqrt ((groupM r₀ s₁ s₂ w w' E₂:ℝ)^ε) * groupD' D (E₁:ℝ) *
          (B₀*N/(((c*e:ℕ):ℝ)*
            Real.sqrt ((groupM r₀ s₁ s₂ w w' E₂:ℝ)*groupD' D (E₁:ℝ)))) *
          V * ((2*H/detB w w'+1:ℕ):ℝ) * X *
          (Real.sqrt (groupD' D (E₁:ℝ)/X) +
            Real.sqrt (Real.sqrt (groupM r₀ s₁ s₂ w w' E₂:ℝ))/Real.sqrt (groupD' D (E₁:ℝ)) +
            Real.sqrt (Real.sqrt (groupM r₀ s₁ s₂ w w' E₂:ℝ))/Real.sqrt X)) := by
    intro r₀ hr₀
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun d₀ hd₀ => ?_
    obtain ⟨hE₁,hE₂,he,hM0,hM,hD,hX,hq,hu,hA,hw,hw',hfreq,hF,hV,hv,hN,hB₀,hm⟩ := hL r₀ hr₀ d₀ hd₀
    exact h r₀ s₁ s₂ w w' E₁ E₂ c e d₀ hE₁ hE₂ he hM0 hM (n₀ r₀ d₀) (A r₀ d₀) (ρ r₀ d₀)
      D X hD hX hq (U r₀ d₀) hu hA H K₀ hw hw' hfreq (F r₀ d₀) hF (v r₀ d₀) V hV hv
      N B₀ hN hB₀ (m r₀ d₀) hm ψ χ Mlong
  refine hnorm.trans ?_
  refine (sum_le_sum hinner).trans ?_
  rw [← Finset.mul_sum]
  refine le_of_eq ?_
  refine congrArg ((D0s.card:ℝ) * ·) (sum_congr rfl fun r₀ _ => ?_)
  unfold peeledTerms
  ring

#print axioms outerBand
#print axioms Label
#print axioms outerBand_bound
end PrimeGap37.ExtS

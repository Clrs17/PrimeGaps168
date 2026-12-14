import Target168ExtGBand

/-! research/dhl37/target168_periodfront_bilinear.md §§1, 5, 6.

The real scales of the fixed group: the corrected period u = 2t - gamma + sigma + v,
L = x^u, Lambda = L/(c^2 a g E), T' = ce*Lambda/N, M = l0/E2 with
l0 = r0*s1*s2*[w,w'] and D' = D/E1.  All of c, a, g, E1, E2, e are kept. -/

noncomputable section
open Finset PrimeGap182Audit
open scoped SchwartzMap FourierTransform ComplexConjugate
namespace PrimeGap37.ExtG
open PrimeGap37.PeriodFront PrimeGap37.PeriodFront.Window

/-- The corrected period u = 2t - gamma + sigma + v. -/
def periodU (t γ σ v : ℝ) : ℝ := 2*t - γ + σ + v

/-- L = R Q^2 V = x^u. -/
def periodL (x t γ σ v : ℝ) : ℝ := x ^ (periodU t γ σ v)

/-- Lambda = L/(c^2 a g E). -/
def bigLambda (𝓛 c a g E : ℝ) : ℝ := 𝓛 / (c^2*a*g*E)

/-- T' = c e Lambda / N. -/
def scaleT' (ce Λ N : ℝ) : ℝ := ce*Λ/N

/-- M = l0/E2 with l0 = r0 s1 s2 [w,w']. -/
def groupM (r₀ s₁ s₂ w w' E₂ : ℕ) : ℕ := r₀*s₁*s₂*Nat.lcm w w' / E₂

/-- D' = D/E1, the peeled scale of bilinear §6. -/
def groupD' (D E₁ : ℝ) : ℝ := D/E₁

/-- N/(c e sqrt(Lambda)) = sqrt(Lambda)/T', the prefactor of bilinear (10). -/
theorem short_prefactor {N ce Λ : ℝ} (hce : 0 < ce) (hΛ : 0 < Λ) :
    N/(ce*Real.sqrt Λ) = Real.sqrt Λ / scaleT' ce Λ N := by
  unfold scaleT'
  have h1 : Real.sqrt Λ/(ce*Λ/N) = Real.sqrt Λ*N/(ce*Λ) := by rw [div_div_eq_mul_div]
  have h2 : N/(ce*Real.sqrt Λ) = N*Real.sqrt Λ/(ce*Λ) := by
    rw [div_eq_div_iff (mul_ne_zero hce.ne' (Real.sqrt_pos.mpr hΛ).ne')
      (mul_ne_zero hce.ne' hΛ.ne')]
    calc N*(ce*Λ) = N*ce*(Real.sqrt Λ*Real.sqrt Λ) := by
          rw [Real.mul_self_sqrt hΛ.le]; ring
      _ = N*Real.sqrt Λ*(ce*Real.sqrt Λ) := by ring
  rw [h1,h2]
  ring

/-- The same identity for the actual peeled scale: the prefactor
N/(c e sqrt(M D')) of the window bound equals sqrt(M D')/(c e M D'/N). -/
theorem band_prefactor {N ce M D' : ℝ} (hce : 0 < ce) (hM : 0 < M) (hD : 0 < D') :
    N/(ce*Real.sqrt (M*D')) = Real.sqrt (M*D')/(ce*M*D'/N) := by
  have hL : 0 < M*D' := mul_pos hM hD
  have h1 : Real.sqrt (M*D')/(ce*M*D'/N) = Real.sqrt (M*D')*N/(ce*M*D') := by
    rw [div_div_eq_mul_div]
  have h2 : N/(ce*Real.sqrt (M*D')) = N*Real.sqrt (M*D')/(ce*M*D') := by
    rw [div_eq_div_iff (mul_ne_zero hce.ne' (Real.sqrt_pos.mpr hL).ne')
      (mul_ne_zero (mul_ne_zero hce.ne' hM.ne') hD.ne')]
    calc N*(ce*M*D') = N*ce*(Real.sqrt (M*D')*Real.sqrt (M*D')) := by
          rw [Real.mul_self_sqrt hL.le]; ring
      _ = N*Real.sqrt (M*D')*(ce*Real.sqrt (M*D')) := by ring
  rw [h1,h2]
  ring

/-- The band of one real group, with the two long-side scales
M_*/(r0 E1 c s1 s2 w D') and M_*/(r0 E1 c s1 s2 w' D'). -/
def groupBand (r₀ s₁ s₂ w w' E₁ E₂ c e : ℕ) [NeZero (c*e)] (n₀ : ZMod (c*e))
    (A ρ : Points) (U : Finset ℕ) (F : Finset Triple) (v : Triple → ℂ)
    (m : ∀ d, ZMod d → ℂ) (N D Mlong : ℝ) (ψ χ : 𝓢(ℝ,ℂ)) : ℂ :=
  expandedBand (groupM r₀ s₁ s₂ w w' E₂) c e (E₁*E₂) n₀ A ρ U (detA w w') (detB w w')
    F v m N (groupD' D E₁) ψ χ
    (longScale Mlong (r₀:ℝ) (E₁:ℝ) (c:ℝ) (s₁:ℝ) (s₂:ℝ) (w:ℝ) (groupD' D E₁))
    (longScale Mlong (r₀:ℝ) (E₁:ℝ) (c:ℝ) (s₁:ℝ) (s₂:ℝ) (w':ℝ) (groupD' D E₁))

set_option maxHeartbeats 1000000 in
/-- The single-window bound for one real group, with the actual D', X' and
Lambda-scale.  All three terms are retained and the rank-four incidence bound
stays explicit. -/
theorem group_window (hK : AllIncidenceRankFourBounds) (ε : ℝ) (hε : 0 < ε) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (r₀ s₁ s₂ w w' E₁ E₂ c e d₀ : ℕ) [NeZero (c*e)],
        0 < E₁ → 0 < E₂ → e ∣ E₁*E₂ → groupM r₀ s₁ s₂ w w' E₂ ≠ 0 →
        Squarefree (groupM r₀ s₁ s₂ w w' E₂) →
      ∀ (n₀ : ZMod (c*e)) (A ρ : Points) (D X' : ℝ), 0 < D → 0 < X' →
        2*X' < groupM r₀ s₁ s₂ w w' E₂ →
      ∀ (U : Finset ℕ), (∀ d ∈ U, Squarefree ((E₁*E₂)*(groupM r₀ s₁ s₂ w w' E₂*d)) ∧
          c.Coprime ((E₁*E₂)*(groupM r₀ s₁ s₂ w w' E₂*d)) ∧
          d ≡ d₀ [MOD c*e] ∧ groupD' D E₁ ≤ d ∧ (d:ℝ) ≤ 2*groupD' D E₁) →
      (∀ d ∈ U, ∀ p ∈ (groupM r₀ s₁ s₂ w w' E₂*d).primeFactors, IsUnit (A p)) →
      ∀ (H K₀ : ℕ), 0 < w → 0 < w' →
          ((detA w w':ℝ)+detB w w')*H*K₀ ≤ ((E₁*E₂:ℕ):ℝ)*X' →
      ∀ (F : Finset Triple), (∀ t ∈ F, freq_box (detA w w') (detB w w') H K₀ t) →
      ∀ (v : Triple → ℂ) (V : ℝ), 0 ≤ V → (∀ t ∈ F, ‖v t‖ ≤ V) →
      ∀ (N B₀ : ℝ), 0 ≤ N → 0 ≤ B₀ → ∀ (m : ∀ d, ZMod d → ℂ),
        (∀ d ∈ U, ∀ x, ‖m d x‖ ≤ B₀) →
      ∀ (ψ χ : 𝓢(ℝ,ℂ)) (Mlong : ℝ),
      ‖groupBand r₀ s₁ s₂ w w' E₁ E₂ c e n₀ A ρ U F v m N D Mlong ψ χ‖ ≤
        (5*(cap ψ χ)^3/2) * Real.sqrt C₀ *
          Real.sqrt ((groupM r₀ s₁ s₂ w w' E₂:ℝ)^ε) * groupD' D E₁ *
          (B₀*N/(((c*e:ℕ):ℝ)*
            Real.sqrt ((groupM r₀ s₁ s₂ w w' E₂:ℝ)*groupD' D E₁))) *
          V * ((2*H/detB w w'+1:ℕ):ℝ) * X' *
          (Real.sqrt (groupD' D E₁/X') +
            Real.sqrt (Real.sqrt (groupM r₀ s₁ s₂ w w' E₂))/Real.sqrt (groupD' D E₁) +
            Real.sqrt (Real.sqrt (groupM r₀ s₁ s₂ w w' E₂))/Real.sqrt X') := by
  obtain ⟨C₀,hC,h⟩ := band_window hK ε hε
  refine ⟨C₀,hC,?_⟩
  intro r₀ s₁ s₂ w w' E₁ E₂ c e d₀ _ hE₁ hE₂ he hM0 hM n₀ A ρ D X' hD hX' hq U hu hA
    H K₀ hw hw' hX'' F hF v V hV hv N B₀ hN hB₀ m hm ψ χ Mlong
  let : NeZero (groupM r₀ s₁ s₂ w w' E₂) := ⟨hM0⟩
  have hE₁r : (0:ℝ) < E₁ := Nat.cast_pos.mpr hE₁
  have hD' : 0 < groupD' D E₁ := div_pos hD hE₁r
  have hE : 0 < E₁*E₂ := mul_pos hE₁ hE₂
  have hstep := h (groupM r₀ s₁ s₂ w w' E₂) hM d₀ c e (E₁*E₂) hE he n₀ A ρ
    (groupD' D E₁) X' hD' hX' hq U hu hA w w' H K₀ hw hw' hX'' F hF v V hV hv
    N B₀ hN hB₀ m hm ψ χ
    (longScale Mlong (r₀:ℝ) (E₁:ℝ) (c:ℝ) (s₁:ℝ) (s₂:ℝ) (w:ℝ) (groupD' D E₁))
    (longScale Mlong (r₀:ℝ) (E₁:ℝ) (c:ℝ) (s₁:ℝ) (s₂:ℝ) (w':ℝ) (groupD' D E₁))
  unfold groupBand
  exact hstep

#print axioms short_prefactor
#print axioms band_prefactor
#print axioms group_window
end PrimeGap37.ExtG

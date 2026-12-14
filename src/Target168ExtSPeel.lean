import Target168PeriodFrontPrices
import Target168ExtGGroup

/-! research/dhl37/target168_periodfront_bilinear.md §6, from (10) to (11).

This file contains the scale algebra of the peeled window bound: the three terms
of (10) are converted back to the three unpeeled terms of §6, the three
multipliers of (11) are bounded by the already proved `price_one`, `price_two`
and `price_three`, and the prefactor of (10) is folded by `front_price`.
The common factor 1/E₁ is kept.  No new weight, window or error function is
introduced: `peeledTerms` is exactly the bracket of
`PrimeGap37.ExtG.group_window`, and `unpeeledTerms` is the bracket of §6. -/

noncomputable section
open Finset PrimeGap182Audit
open scoped SchwartzMap
namespace PrimeGap37.ExtS
open PrimeGap37.ExtG
open PrimeGap37.PeriodFront.Bilinear

/-- The three terms of bilinear (10), i.e. the bracket of
`PrimeGap37.ExtG.group_window`: sqrt(D'/X') + M^(1/4)/sqrt(D') + M^(1/4)/sqrt(X'). -/
def peeledTerms (M D' X' : ℝ) : ℝ :=
  Real.sqrt (D'/X') + Real.sqrt (Real.sqrt M)/Real.sqrt D' + Real.sqrt (Real.sqrt M)/Real.sqrt X'

/-- The three unpeeled terms of bilinear §6:
sqrt(D/X) + (𝓛/D)^(1/4)/sqrt D + (𝓛/D)^(1/4)/sqrt X. -/
def unpeeledTerms (𝓛 D X : ℝ) : ℝ :=
  Real.sqrt (D/X) + Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt D +
    Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt X

theorem sqrt_sqrt_le {x y : ℝ} (h : x ≤ y) :
    Real.sqrt (Real.sqrt x) ≤ Real.sqrt (Real.sqrt y) :=
  Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)

/-- The first peeled term is exactly R₁ = c a g E/sqrt(E₁ e) times the first
unpeeled term, with D' = D/E₁ and X' = X e/(c a g E)². -/
theorem peel_first {D X a c g e E E₁ : ℝ} (hD : 0 < D) (hX : 0 < X) (ha : 0 < a)
    (hc : 0 < c) (hg : 0 < g) (he : 0 < e) (hE : 0 < E) (h₁ : 0 < E₁) :
    Real.sqrt ((D/E₁)/(X*e/(c*a*g*E)^2)) = firstFactor a c g e E E₁ * Real.sqrt (D/X) := by
  have hq : (D/E₁)/(X*e/(c*a*g*E)^2) = (D/X) * ((c*a*g*E)^2/(E₁*e)) := by field_simp
  rw [hq, Real.sqrt_mul (x := D/X) (y := (c*a*g*E)^2/(E₁*e)) (by positivity)]
  have h1 : Real.sqrt (D/X) = Real.sqrt D/Real.sqrt X := by rw [Real.sqrt_div hD.le]
  have h2 : Real.sqrt ((c*a*g*E)^2/(E₁*e)) = (c*a*g*E)/(Real.sqrt E₁*Real.sqrt e) := by
    rw [Real.sqrt_div (x := (c*a*g*E)^2) (y := E₁*e) (by positivity),
      Real.sqrt_sq (by positivity), Real.sqrt_mul (x := E₁) (y := e) h₁.le]
  rw [h1, h2, firstFactor, Real.sqrt_mul (x := E₁) (y := e) h₁.le]
  ring

/-- The common core of the second and third peeling estimates: under the upper
half of `M ≍ 𝓛/(D c² a g E₂)` of §6 one has
M^(1/4) (c² a g E₂)^(1/4) ≤ K^(1/4) (𝓛/D)^(1/4). -/
theorem peel_core {𝓛 D M a c g E₂ K : ℝ} (hD : 0 < D) (h𝓛 : 0 < 𝓛) (hM : 0 < M)
    (ha : 0 < a) (hc : 0 < c) (hg : 0 < g) (h₂ : 0 < E₂) (hK : 1 ≤ K)
    (hsc : M ≤ K*𝓛/(D*c^2*a*g*E₂)) :
    Real.sqrt (Real.sqrt M) * Real.sqrt (Real.sqrt (c^2*a*g*E₂)) ≤
      Real.sqrt (Real.sqrt K) * Real.sqrt (Real.sqrt (𝓛/D)) := by
  have hmul : M*(c^2*a*g*E₂) ≤ K*(𝓛/D) := by
    refine (mul_le_mul_of_nonneg_right hsc (by positivity : 0 ≤ c^2*a*g*E₂)).trans_eq ?_
    field_simp
  have hL : Real.sqrt (Real.sqrt M) * Real.sqrt (Real.sqrt (c^2*a*g*E₂)) =
      Real.sqrt (Real.sqrt (M*(c^2*a*g*E₂))) := by
    rw [← Real.sqrt_mul (x := Real.sqrt M) (y := Real.sqrt (c^2*a*g*E₂)) (Real.sqrt_nonneg M),
      ← Real.sqrt_mul (x := M) (y := c^2*a*g*E₂) hM.le]
  have hR : Real.sqrt (Real.sqrt K) * Real.sqrt (Real.sqrt (𝓛/D)) =
      Real.sqrt (Real.sqrt (K*(𝓛/D))) := by
    rw [← Real.sqrt_mul (x := Real.sqrt K) (y := Real.sqrt (𝓛/D)) (Real.sqrt_nonneg K),
      ← Real.sqrt_mul (x := K) (y := 𝓛/D) (by positivity)]
  rw [hL, hR]
  exact sqrt_sqrt_le hmul

theorem peel_core_div {𝓛 D M a c g E₂ K : ℝ} (hD : 0 < D) (h𝓛 : 0 < 𝓛) (hM : 0 < M)
    (ha : 0 < a) (hc : 0 < c) (hg : 0 < g) (h₂ : 0 < E₂) (hK : 1 ≤ K)
    (hsc : M ≤ K*𝓛/(D*c^2*a*g*E₂)) :
    Real.sqrt (Real.sqrt M) ≤
      Real.sqrt (Real.sqrt K) * Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt (Real.sqrt (c^2*a*g*E₂)) := by
  have hpos : 0 < Real.sqrt (Real.sqrt (c^2*a*g*E₂)) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  exact (le_div_iff₀ hpos).mpr (peel_core hD h𝓛 hM ha hc hg h₂ hK hsc)

/-- The second peeled term is at most R₂ = sqrt(E₁)/(c² a g E₂)^(1/4) times the
second unpeeled term. -/
theorem peel_second {𝓛 D M a c g E₁ E₂ K : ℝ} (hD : 0 < D) (h𝓛 : 0 < 𝓛) (hM : 0 < M)
    (ha : 0 < a) (hc : 0 < c) (hg : 0 < g) (h₁ : 0 < E₁) (h₂ : 0 < E₂) (hK : 1 ≤ K)
    (hsc : M ≤ K*𝓛/(D*c^2*a*g*E₂)) :
    Real.sqrt (Real.sqrt M)/Real.sqrt (D/E₁) ≤
      Real.sqrt (Real.sqrt K) * secondFactor a c g E₁ E₂ *
        (Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt D) := by
  have hcore := peel_core_div hD h𝓛 hM ha hc hg h₂ hK hsc
  have hD1 : Real.sqrt (D/E₁) = Real.sqrt D/Real.sqrt E₁ := by rw [Real.sqrt_div hD.le]
  rw [hD1, secondFactor]
  have hE₁ : 0 < Real.sqrt E₁ := Real.sqrt_pos.mpr h₁
  have hD0 : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hmul : Real.sqrt (Real.sqrt M) * Real.sqrt E₁ ≤
      (Real.sqrt (Real.sqrt K) * Real.sqrt (Real.sqrt (𝓛/D))/
        Real.sqrt (Real.sqrt (c^2*a*g*E₂))) * Real.sqrt E₁ :=
    mul_le_mul_of_nonneg_right hcore hE₁.le
  have hL : Real.sqrt (Real.sqrt M)/(Real.sqrt D/Real.sqrt E₁) =
      Real.sqrt (Real.sqrt M)*Real.sqrt E₁/Real.sqrt D := by rw [div_div_eq_mul_div]
  have hR : Real.sqrt (Real.sqrt K)*(Real.sqrt E₁/Real.sqrt (Real.sqrt (c^2*a*g*E₂)))*
      (Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt D) =
      ((Real.sqrt (Real.sqrt K) * Real.sqrt (Real.sqrt (𝓛/D))/
        Real.sqrt (Real.sqrt (c^2*a*g*E₂))) * Real.sqrt E₁)/Real.sqrt D := by ring
  rw [hL, hR]
  exact div_le_div_of_nonneg_right hmul hD0.le

/-- The third peeled term is at most R₃ = c a g E/((c² a g E₂)^(1/4) sqrt e)
times the third unpeeled term. -/
theorem peel_third {𝓛 D X M a c g e E E₂ K : ℝ} (hD : 0 < D) (h𝓛 : 0 < 𝓛) (hX : 0 < X)
    (hM : 0 < M) (ha : 0 < a) (hc : 0 < c) (hg : 0 < g) (he : 0 < e) (hE : 0 < E)
    (h₂ : 0 < E₂) (hK : 1 ≤ K) (hsc : M ≤ K*𝓛/(D*c^2*a*g*E₂)) :
    Real.sqrt (Real.sqrt M)/Real.sqrt (X*e/(c*a*g*E)^2) ≤
      Real.sqrt (Real.sqrt K) * thirdFactor a c g e E E₂ *
        (Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt X) := by
  have hcore := peel_core_div hD h𝓛 hM ha hc hg h₂ hK hsc
  have hX' : Real.sqrt (X*e/(c*a*g*E)^2) = Real.sqrt X*Real.sqrt e/(c*a*g*E) := by
    rw [Real.sqrt_div (x := X*e) (y := (c*a*g*E)^2) (by positivity),
      Real.sqrt_mul (x := X) (y := e) hX.le, Real.sqrt_sq (by positivity)]
  rw [hX', thirdFactor]
  have hage : 0 < c*a*g*E := by positivity
  have hXe : 0 < Real.sqrt X*Real.sqrt e := mul_pos (Real.sqrt_pos.mpr hX) (Real.sqrt_pos.mpr he)
  have hmul : Real.sqrt (Real.sqrt M)*(c*a*g*E) ≤
      (Real.sqrt (Real.sqrt K) * Real.sqrt (Real.sqrt (𝓛/D))/
        Real.sqrt (Real.sqrt (c^2*a*g*E₂)))*(c*a*g*E) :=
    mul_le_mul_of_nonneg_right hcore hage.le
  have hL : Real.sqrt (Real.sqrt M)/(Real.sqrt X*Real.sqrt e/(c*a*g*E)) =
      Real.sqrt (Real.sqrt M)*(c*a*g*E)/(Real.sqrt X*Real.sqrt e) := by
    rw [div_div_eq_mul_div]
  have hR : Real.sqrt (Real.sqrt K)*(c*a*g*E/(Real.sqrt (Real.sqrt (c^2*a*g*E₂))*Real.sqrt e))*
      (Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt X) =
      ((Real.sqrt (Real.sqrt K) * Real.sqrt (Real.sqrt (𝓛/D))/
        Real.sqrt (Real.sqrt (c^2*a*g*E₂)))*(c*a*g*E))/(Real.sqrt X*Real.sqrt e) := by ring
  rw [hL, hR]
  exact div_le_div_of_nonneg_right hmul hXe.le

/-- The three peeled terms of (10) are bounded by the three unpeeled terms of §6
with the multipliers R₁, R₂, R₃. -/
theorem peel_total {𝓛 D X M a c g e E E₁ E₂ K : ℝ} (hD : 0 < D) (h𝓛 : 0 < 𝓛) (hX : 0 < X)
    (hM : 0 < M) (ha : 0 < a) (hc : 0 < c) (hg : 0 < g) (he : 0 < e) (hE : 0 < E)
    (h₁ : 0 < E₁) (h₂ : 0 < E₂) (hK : 1 ≤ K) (hsc : M ≤ K*𝓛/(D*c^2*a*g*E₂)) :
    peeledTerms M (D/E₁) (X*e/(c*a*g*E)^2) ≤
      firstFactor a c g e E E₁ * Real.sqrt (D/X) +
        Real.sqrt (Real.sqrt K) * secondFactor a c g E₁ E₂ *
          (Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt D) +
        Real.sqrt (Real.sqrt K) * thirdFactor a c g e E E₂ *
          (Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt X) := by
  unfold peeledTerms
  have h1 := peel_first hD hX ha hc hg he hE h₁
  have h2 := peel_second hD h𝓛 hM ha hc hg h₁ h₂ hK hsc
  have h3 := peel_third hD h𝓛 hX hM ha hc hg he hE h₂ hK hsc
  linarith

/-- Bilinear (11): the three multipliers F R₁, F R₂, F R₃ are at most
2 sqrt g, 2 and 2 g^(1/4). -/
theorem three_multipliers {a c g e E E₁ E₂ : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c) (hg : 1 ≤ g)
    (he : 1 ≤ e) (hE : e ≤ E) (h₁ : 1 ≤ E₁) (h₁' : E₁ ≤ E) (h₂ : 1 ≤ E₂) (hac : a ≤ c^2) :
    common a c g e E * firstFactor a c g e E E₁ ≤ 2*Real.sqrt g ∧
    common a c g e E * secondFactor a c g E₁ E₂ ≤ 2 ∧
    common a c g e E * thirdFactor a c g e E E₂ ≤ 2*Real.sqrt (Real.sqrt g) :=
  ⟨price_one ha hc hg he hE h₁ hac, price_two ha hc hg he hE h₁ h₁' h₂,
    price_three ha hc hg he hE h₂ hac⟩

/-- From (10) to (11): the normalized peeled bracket with the common factor
1/E₁ is at most the three unpeeled terms with the multipliers of (11). -/
theorem ten_to_eleven {R D N W M 𝓛 a c g e E E₁ E₂ K : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hg : 0 < g) (he : 0 < e) (hE : 0 < E)
    (h₁ : 0 < E₁) (h₂ : 0 < E₂) (hr : 0 < R) (hd : 0 < D) (hn : 0 < N) (hW : 0 < W)
    (h𝓛 : 0 < 𝓛) (hM : 0 < M) (hK : 1 ≤ K)
    (hsc : M ≤ K*𝓛/(D*c^2*a*g*E₂))
    (ha1 : 1 ≤ a) (hc1 : 1 ≤ c) (hg1 : 1 ≤ g) (he1 : 1 ≤ e) (hEe : e ≤ E)
    (h₁1 : 1 ≤ E₁) (h₁E : E₁ ≤ E) (h₂1 : 1 ≤ E₂) (hac : a ≤ c^2) :
    let Λ := 𝓛/(c^2*a*g*E)
    let T' := c*e*Λ/N
    let D' := D/E₁
    let X := W*𝓛/N
    let X' := X*e/(c*a*g*E)^2
    (c*e)*(R/D)*foldLoss a c g*(Real.sqrt Λ/T')*D'*X'/(R*c*N) * peeledTerms M D' X' ≤
      (W*Real.sqrt 𝓛/(N*E₁)) *
        (2*Real.sqrt g*Real.sqrt (D/X) +
          2*Real.sqrt (Real.sqrt K)*(Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt D) +
          2*Real.sqrt (Real.sqrt K)*Real.sqrt (Real.sqrt g)*(Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt X)) := by
  dsimp only
  have hT' : 0 < c*e*(𝓛/(c^2*a*g*E))/N := by positivity
  have hX : 0 < W*𝓛/N := by positivity
  have hfold : (c*e)*(R/D)*foldLoss a c g*(Real.sqrt (𝓛/(c^2*a*g*E))/(c*e*(𝓛/(c^2*a*g*E))/N))*
      (D/E₁)*((W*𝓛/N)*e/(c*a*g*E)^2)/(R*c*N) =
      (W*Real.sqrt 𝓛/(N*E₁)) * common a c g e E := by
    have hp := front_price (a:=a) (c:=c) (g:=g) (e:=e) (E:=E) (E₁:=E₁) (R:=R) (D:=D) (N:=N)
      (W:=W) (T:=c*e*(𝓛/(c^2*a*g*E))/N) (U:=𝓛) hc ha hg he hE h₁ hr hd hn hT' h𝓛
    have hXeq : W/(c*a*g*E)*(c*e*(𝓛/(c^2*a*g*E))/N) = (W*𝓛/N)*e/(c*a*g*E)^2 := by
      field_simp
    dsimp only at hp
    rw [hXeq] at hp
    exact hp
  rw [hfold, mul_assoc]
  have hpeel := peel_total (𝓛:=𝓛) (D:=D) (X:=W*𝓛/N) (M:=M) (a:=a) (c:=c) (g:=g) (e:=e)
    (E:=E) (E₁:=E₁) (E₂:=E₂) (K:=K) hd h𝓛 hX hM ha hc hg he hE h₁ h₂ hK hsc
  obtain ⟨hm1,hm2,hm3⟩ := three_multipliers ha1 hc1 hg1 he1 hEe h₁1 h₁E h₂1 hac
  have hpos : 0 ≤ (W*Real.sqrt 𝓛/(N*E₁)) := by positivity
  have hA : 0 ≤ common a c g e E := by
    unfold common foldLoss
    positivity
  have hstep : common a c g e E * peeledTerms M (D/E₁) ((W*𝓛/N)*e/(c*a*g*E)^2) ≤
      common a c g e E * (firstFactor a c g e E E₁ * Real.sqrt (D/(W*𝓛/N)) +
        Real.sqrt (Real.sqrt K) * secondFactor a c g E₁ E₂ *
          (Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt D) +
        Real.sqrt (Real.sqrt K) * thirdFactor a c g e E E₂ *
          (Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt (W*𝓛/N))) :=
    mul_le_mul_of_nonneg_left hpeel hA
  have hdist : common a c g e E * (firstFactor a c g e E E₁ * Real.sqrt (D/(W*𝓛/N)) +
        Real.sqrt (Real.sqrt K) * secondFactor a c g E₁ E₂ *
          (Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt D) +
        Real.sqrt (Real.sqrt K) * thirdFactor a c g e E E₂ *
          (Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt (W*𝓛/N))) =
      (common a c g e E * firstFactor a c g e E E₁) * Real.sqrt (D/(W*𝓛/N)) +
        Real.sqrt (Real.sqrt K) * (common a c g e E * secondFactor a c g E₁ E₂) *
          (Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt D) +
        Real.sqrt (Real.sqrt K) * (common a c g e E * thirdFactor a c g e E E₂) *
          (Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt (W*𝓛/N)) := by ring
  rw [hdist] at hstep
  have hK4 : 0 ≤ Real.sqrt (Real.sqrt K) := Real.sqrt_nonneg _
  have ht1 : (common a c g e E * firstFactor a c g e E E₁) * Real.sqrt (D/(W*𝓛/N)) ≤
      2*Real.sqrt g*Real.sqrt (D/(W*𝓛/N)) :=
    mul_le_mul_of_nonneg_right hm1 (Real.sqrt_nonneg _)
  have ht2 : Real.sqrt (Real.sqrt K) * (common a c g e E * secondFactor a c g E₁ E₂) *
      (Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt D) ≤
      2*Real.sqrt (Real.sqrt K)*(Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt D) := by
    have hnn : 0 ≤ Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt D := by positivity
    have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm2 hK4) hnn
    linarith [show Real.sqrt (Real.sqrt K) * 2 * (Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt D) =
      2*Real.sqrt (Real.sqrt K)*(Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt D) by ring]
  have ht3 : Real.sqrt (Real.sqrt K) * (common a c g e E * thirdFactor a c g e E E₂) *
      (Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt (W*𝓛/N)) ≤
      2*Real.sqrt (Real.sqrt K)*Real.sqrt (Real.sqrt g)*(Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt (W*𝓛/N)) := by
    have hnn : 0 ≤ Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt (W*𝓛/N) := by positivity
    have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm3 hK4) hnn
    linarith [show Real.sqrt (Real.sqrt K) * (2*Real.sqrt (Real.sqrt g)) *
        (Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt (W*𝓛/N)) =
      2*Real.sqrt (Real.sqrt K)*Real.sqrt (Real.sqrt g)*
        (Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt (W*𝓛/N)) by ring]
  have htot : common a c g e E * peeledTerms M (D/E₁) ((W*𝓛/N)*e/(c*a*g*E)^2) ≤
      2*Real.sqrt g*Real.sqrt (D/(W*𝓛/N)) +
        2*Real.sqrt (Real.sqrt K)*(Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt D) +
        2*Real.sqrt (Real.sqrt K)*Real.sqrt (Real.sqrt g)*(Real.sqrt (Real.sqrt (𝓛/D))/Real.sqrt (W*𝓛/N)) := by
    linarith
  exact mul_le_mul_of_nonneg_left htot hpos

#print axioms peeledTerms
#print axioms unpeeledTerms
#print axioms sqrt_sqrt_le
#print axioms peel_first
#print axioms peel_core
#print axioms peel_core_div
#print axioms peel_second
#print axioms peel_third
#print axioms peel_total
#print axioms three_multipliers
#print axioms ten_to_eleven
end PrimeGap37.ExtS

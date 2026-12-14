import Target168PreHighBump
import Target168PreHighDecay
import Target168PreHighFirst
import Target168PreRowsSecond
/-! Pay the actual T sum on a nonempty cell. The second transform
uses the fixed bump at H_b and the joint frequency product of the
original first Poisson modes. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT PreCenter
variable {X : ℕ} {H u s l m : ℝ} {t : Triple} {S : Finset ℕ} {R : ℕ → Finset ℕ}


open MeasureTheory PrePoisson PreMoving PreSecond ExtVRows
open scoped FourierTransform SchwartzMap
open SwitchLocal (tone phase tone_integrable tone_integral phase_norm)

open PreRows PreRegular PreShared ExtV RoughContinuous
theorem hb_pos (Z : Physical) (m : ℝ) (t : Triple) : 0 < commonHb Z m t := by
  have hx := base_pos Z
  unfold commonHb Hb H0
  positivity

theorem price_T {C : ℝ} (hc : 0 < C) {φ : 𝓢(ℝ,ℂ)} (hφ : Cutoff C φ)
    (e r : ℕ) {B : ℝ} (hb : 0 ≤ B) (hw : PreFlat.WeilTwo) (hf : PreFlat.FKM B) :
    ∀ᶠ X : ℕ in atTop,
    ∀ {H u s l m : ℝ} {S : Finset ℕ} {R : ℕ → Finset ℕ} {t : Triple}
      {ms : Finset ℕ+} {α : ℕ+ → ℂ}, Linked X H u s l m t S R →
      MicroGap H l → Shape H u s → 0 ≤ m → m ≤ u+micro → P t ≤ X^3 →
      (∀ n ∈ ms, (n.val:ℝ) ≤ 2*(X:ℝ)^m ∧ n.val ≤ X^2) →
      (∀ n ∈ ms, ‖α n‖ ≤ (Real.log X)^r * ExtH.tau n ^ e) →
      SYPrimitive X 2 2 ((X:ℝ)^m) (litLoss X) ms.card →
      (∀ y : ℕ, 0 < y → y ≤ X → SY828 (labels ms) ((X:ℝ)^m) y (litLoss X)) →
      ∃ Z : Physical, Z.x = X ∧ Minimum Z t S R ∧
      ∀ a : ℕ, (∀ v ∈ S, ∀ d ∈ R v, a.Coprime (b t*v*d)) →
      Poisson t a (weights φ (commonHb Z m t)) (stretchedFT φ (commonHb Z m t)) →
      ∀ β : ℕ → ℕ → ℂ, (∀ v ∈ S, ∀ d ∈ R v, ‖β d v‖ ≤ (X:ℝ)^eps) →
      (X:ℝ)^(eps/2)*outer Z m t *
        Tsum t a S R (labels ms) (coeff α) β (C*commonHb Z m t) ≤
      (X:ℝ)^(1-saving/2)*fee t := by
  have hl : 0 ≤ loss3 φ := by unfold loss3; positivity
  filter_upwards [first_cost hc,complete_price e r hb hw hf,
    power_log eps_pos (loss3 φ) hl 0] with X hF hP hL
  intro H u s l m S R t ms α F hg hsh hm hu ht hn hα hprim hsel
  obtain ⟨Z,hx,hz,hT⟩ := hP F hg hsh hm hu ht hn hα hprim hsel
  refine ⟨Z,hx,hz,?_⟩
  intro a ha hPo β hβ
  have hm1 : m ≤ 1 := by unfold micro at hu; linarith only [hu,hsh.short]
  have hy := hb_pos Z m t
  obtain ⟨hfin,hp,h1⟩ := cutoff_box hφ hy
  refine (hF hx F hz hm1 a _ _ β _ hfin hp h1).trans ?_
  have hs : ∃ I : Finset ℤ, ∀ k ∉ I, weights φ (commonHb Z m t) k = 0 := by
    refine ⟨hfin.toFinset,fun k hk => ?_⟩
    simpa [Function.mem_support] using hk
  rw [t2_eq F ha ms α β hs hPo]
  simp only [pow_zero,mul_one,Real.rpow_zero] at hL
  apply hT _ _ _ hβ
  · rw [stretchedFT,zero_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hy.le,mul_comm]
    have h0 := decay3 φ 0
    simp only [abs_zero,add_zero,Real.one_rpow,mul_one] at h0
    exact mul_le_mul_of_nonneg_right (h0.trans hL) hy.le
  intro d _
  exact scaled_decay φ hy (by unfold period; positivity) hL d.c

#print axioms hb_pos
#print axioms price_T

end PrimeGap37.PreDiv
end


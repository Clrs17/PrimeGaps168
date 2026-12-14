import Target168PreHighMoving
import Target168PreRowsSigned
import Target168PreZeroLinked
/-! The full second Poisson expansion on the physical minimum. Both c=0
and all c≠0 use exactly the same signed coefficients, effective coherent
unit, ordered labels, and transform. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT PreCenter
variable {X : ℕ} {H u s l m : ℝ} {t : Triple} {S : Finset ℕ} {R : ℕ → Finset ℕ}

open PreMoving ExtV ExtVRows PreShared PreRegular RoughContinuous

def physicalPrice (Z : Physical) (m : ℝ) (t : Triple) (z : ℂ) :=
  rowContribution Z.x Z.q m (Z.index (A t)) (Z.index (b t)) (Z.index (P t)) truncEps ‖z‖

theorem physical_triangle (Z : Physical) (m : ℝ) (t : Triple) (z w : ℂ) :
    physicalPrice Z m t (z+w) ≤ physicalPrice Z m t z + physicalPrice Z m t w := by
  unfold physicalPrice rowContribution
  rw [← mul_add,prefactor_eq (base_pos Z)]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, (norm_add_le _ _).trans ?_⟩
  rw [add_sq,Real.sq_sqrt (norm_nonneg _),Real.sq_sqrt (norm_nonneg _)]
  linarith [mul_nonneg (Real.sqrt_nonneg ‖z‖) (Real.sqrt_nonneg ‖w‖)]

def transformed (t : Triple) (S : Finset ℕ) (R : ℕ → Finset ℕ)
    (a : ℕ) (ms : Finset ℕ+) (α : ℕ+ → ℂ) (β : ℕ → ℕ → ℂ) (ψ : ℝ → ℂ) : ℂ :=
  zeroTerm t S R (labels ms) a β (coeff α) (ψ 0) +
  nonzeroTerm S R (b t) (effective a t) (coeff α) (labelAt ms) β ψ

theorem complete_price (e r : ℕ) {B : ℝ} (hb : 0 ≤ B) (hw : PreFlat.WeilTwo)
    (hf : PreFlat.FKM B) :
    ∀ᶠ X : ℕ in atTop,
    ∀ {H u s l m : ℝ} {S : Finset ℕ} {R : ℕ → Finset ℕ} {t : Triple}
      {ms : Finset ℕ+} {α : ℕ+ → ℂ}, Linked X H u s l m t S R →
      MicroGap H l → Shape H u s → 0 ≤ m → m ≤ u+micro → P t ≤ X^3 →
      (∀ n ∈ ms, (n.val:ℝ) ≤ 2*(X:ℝ)^m ∧ n.val ≤ X^2) →
      (∀ n ∈ ms, ‖α n‖ ≤ (Real.log X)^r * ExtH.tau n ^ e) →
      SYPrimitive X 2 2 ((X:ℝ)^m) (litLoss X) ms.card →
      (∀ y : ℕ, 0 < y → y ≤ X → SY828 (labels ms) ((X:ℝ)^m) y (litLoss X)) →
      ∃ Z : Physical, Z.x = X ∧ Minimum Z t S R ∧
      ∀ (a : ℕ) (β : ℕ → ℕ → ℂ) (ψ : ℝ → ℂ),
      (∀ v ∈ S, ∀ d ∈ R v, ‖β d v‖ ≤ (X:ℝ)^eps) →
      ‖ψ 0‖ ≤ (X:ℝ)^eps*commonHb Z m t →
      (∀ d : Raw, within S R d → ‖ψ ((d.c:ℝ)/period d)‖/period d ≤
        (X:ℝ)^eps * poissonWeight (d.c.natAbs:ℝ) (period d/commonHb Z m t)) →
      (X:ℝ)*(X:ℝ)^eps * physicalPrice Z m t (transformed t S R a ms α β ψ) ≤
      (X:ℝ)^(1-saving/2)*fee t := by
  filter_upwards [move_ready e r hb hw hf,zero_linked eps_pos,both_prices,
    eventually_gt_atTop 1] with X hM hZ hp hx
  intro H u s l m S R t ms α h hg hsh hm hu ht hn hα hprim hsel
  obtain ⟨ha,hc,he,hl⟩ := hM hg hsh hm hu hn hα hprim hsel
  obtain ⟨Z,rfl,hz,hmin,h0⟩ := hZ h hg hu hsh
  have hmin' : Minimum Z t S R := ⟨hz,hmin⟩
  refine ⟨Z,rfl,hmin',?_⟩
  intro a β ψ hβ hψ0 hψ
  have hs := h0 (labels ms) a β (coeff α) (ψ 0) (short_labels hn) hψ0 hβ he
  have ht' := ht.trans (Nat.pow_le_pow_right (show 0 < Z.x by omega) (by decide : 3 ≤ 4))
  have hm' := nonzero_linked h hmin' (effective a t) ha hc ht' hl β ψ
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) hβ hψ
  unfold transformed
  exact (mul_le_mul_of_nonneg_left ((physical_triangle _ _ _ _ _).trans
    (add_le_add hs hm')) (by positivity)).trans (hp t)

#print axioms physical_triangle
#print axioms complete_price

end PrimeGap37.PreDiv
end


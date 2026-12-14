import Target168PreHighFrame
import Target168PreZeroBand
/-! Common supports for the second Poisson transform. The two minima
are taken in the same physical cell but may lie on distinct pairs. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT PreCenter
variable {X : ℕ} {H u s l m : ℝ} {t : Triple} {S : Finset ℕ} {R : ℕ → Finset ℕ}

structure Linked (X : ℕ) (H u s l m : ℝ) (t : Triple) (S : Finset ℕ) (R : ℕ → Finset ℕ) : Prop where
  nonempty : S.Nonempty
  active : ∀ v ∈ S, (R v).Nonempty
  witness : ∀ v ∈ S, ∀ r ∈ R v, ExistsLeg X H u s l m t v r
  home : ∀ v ∈ S, ∀ r ∈ R v, b t*v*r ≤ X^2
  same : SameBand t S R

theorem Linked.span (D : Linked X H u s l m t S R) :
    ∃ v ∈ S, ∃ r ∈ R v, ∃ v₀ ∈ S, 0 < v₀ ∧ (v₀:ℝ) ≤ (X:ℝ)^s ∧
    (∀ w ∈ S, (v₀:ℝ) ≤ w ∧ (w:ℝ) ≤ 2*v₀) ∧
    (∀ w ∈ S, ∀ n ∈ R w,
      ((b t*v*r:ℕ):ℝ)/b t ≤ (w:ℝ)*n ∧ (w:ℝ)*n ≤ 2*(((b t*v*r:ℕ):ℝ)/b t)) := by
  obtain ⟨v₀,h₀,hmin⟩ := S.exists_min_image id D.nonempty
  obtain ⟨r₀,h₁⟩ := D.active v₀ h₀
  let U := S.biUnion fun w => ({w}:Finset ℕ) ×ˢ R w
  have hu : ∀ w n, (w,n) ∈ U ↔ w ∈ S ∧ n ∈ R w := by
    intro w n
    simp [U]
  obtain ⟨⟨v,r⟩,h,hq⟩ := U.exists_min_image (fun p : ℕ × ℕ => b t*p.1*p.2)
    ⟨(v₀,r₀),(hu _ _).mpr ⟨h₀,h₁⟩⟩
  obtain ⟨hv,hr⟩ := (hu v r).mp h
  have hf := (D.witness _ h₀ _ h₁).facts
  have he : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  refine ⟨v,hv,r,hr,v₀,h₀,hf.1,hf.2.2.2.2,?_,?_⟩
  · intro w hw
    obtain ⟨n,hn⟩ := D.active w hw
    exact ⟨Nat.cast_le.mpr (hmin w hw),(D.same w hw n hn v₀ h₀ r₀ h₁).1.trans
      (mul_le_mul_of_nonneg_right he (by positivity))⟩
  · intro w hw n hn
    have hb : (0:ℝ) < b t := Nat.cast_pos.mpr (b_pos t)
    have hmin' : ((b t*v*r:ℕ):ℝ) ≤ ((b t*w*n:ℕ):ℝ) :=
      Nat.cast_le.mpr (hq (w,n) ((hu _ _).mpr ⟨hw,hn⟩))
    have hmax := (D.same w hw n hn v hv r hr).2.trans
      (mul_le_mul_of_nonneg_right he (by positivity))
    rw [div_le_iff₀ hb,← mul_div_assoc,le_div_iff₀ hb]
    push_cast at *
    constructor <;> linarith only [hmin',hmax]

theorem Linked.r_le (D : Linked X H u s l m t S R) {v r : ℕ} (hv : v ∈ S) (hr : r ∈ R v) :
    r ≤ X^2 :=
  (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (b_pos t) (D.witness v hv r hr).facts.1)
    (D.witness v hv r hr).facts.2.1) (dvd_mul_left _ _)).trans (D.home v hv r hr)

#print axioms Linked.span
#print axioms Linked.r_le

end PrimeGap37.PreDiv
end


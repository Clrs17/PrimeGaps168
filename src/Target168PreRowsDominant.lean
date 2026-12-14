import Target168PreRowsColumns

/-! The density bound may be a sum of eight columns. Use a maximal column and
charge 8 to the density constant only. Neither branch nor column is assumed. -/
open Finset
noncomputable section
namespace PrimeGap37.PreRows
open ExtV ExtT PreTV

theorem largest_column (f : RoughPeel.Row → ℝ) :
    ∃ j, ∀ k, f k ≤ f j := by
  classical
  let J : Finset RoughPeel.Row :=
    {.hit1, .hit2, .flat1, .flat2, .short1, .short2, .selected1, .selected2}
  have hall : ∀ j, j ∈ J := by intro j; cases j <;> simp [J]
  obtain ⟨j,_,hj⟩ := exists_max_image J f ⟨.hit1, hall _⟩
  exact ⟨j, fun k => hj k (hall k)⟩

variable {P : Physical} {H u s l m : ℝ}
  (S : SixthSelection P H u s l m (lossD H l)) (a : Packet)

def cap :=
  let x : ℝ := P.x
  let M := x^m
  let U := x^(uExp S a)
  let W := x^(wExp S a)
  hit M a.C W (Czero S a) (hRatio S a) +
  flat M (Czero S a) U (hRatio S a) +
  regular M (Czero S a) U W (x^(datum S a).B) (x^(datum S a).G)
    (x^(datum S a).E) (x^sixthE H u s l m)

theorem cap_le : ∃ j, cap S a ≤ 8 * (P.x : ℝ)^dExp S a j := by
  let f := fun j => (P.x : ℝ)^dExp S a j
  obtain ⟨j, hj⟩ := largest_column f
  refine ⟨j, ?_⟩
  have hc := (tv_scales S a).2.2.2.2.2
  have h₁ := hit_columns (base_pos P) m (uExp S a) (wExp S a) (cExp S a)
    (datum S a).E (datum S a).G (datum S a).B (sixthE H u s l m)
  have h₂ := flat_columns (base_pos P) m (uExp S a) (wExp S a) (cExp S a)
    (datum S a).E (datum S a).G (datum S a).B (sixthE H u s l m)
  have h₃ := regular_columns (base_pos P) m (uExp S a) (wExp S a) (cExp S a)
    (datum S a).E (datum S a).G (datum S a).B (sixthE H u s l m)
  rw [hc] at h₁ h₂ h₃
  dsimp only [cap,Czero,hRatio]
  rw [h₁,h₂]
  apply le_trans (add_le_add le_rfl h₃)
  change f .hit1 + f .hit2 + (f .flat1 + f .flat2) +
    (f .short1 + f .short2 + (f .selected1 + f .selected2)) ≤ 8 * f j
  linarith only [hj .hit1, hj .hit2, hj .flat1, hj .flat2,
    hj .short1, hj .short2, hj .selected1, hj .selected2]

def eight (K : Costs) : Costs :=
  { K with density := K.density * 8, hd := mul_nonneg K.hd (by norm_num) }

variable {ι : Type*} {N : ℕ} (I : Finset ι) (σ : ι → ActualSample S a)
  (X Y : ι → Fin N → ℂ) (L : Key → Matrix (Fin N) (Fin N) ℂ)
  (K : Costs) (A B : ℝ)

theorem from_sectors (h : TVGlobal S a I σ X Y L K (cap S a)) :
    ∃ j, TVGlobal S a I σ X Y L (eight K) ((P.x : ℝ)^dExp S a j) := by
  obtain ⟨j,hj⟩ := cap_le S a
  refine ⟨j, h.hc, h.hh, h.hv, h.hu, h.hw, h.hm, h.he, h.hes,
    Real.rpow_nonneg (base_pos P).le _, h.point, h.rowY, h.count,
    h.meanBound, h.sixthBound, ?_⟩
  apply h.densityBound.trans
  exact (mul_le_mul_of_nonneg_left hj K.hd).trans_eq (mul_assoc _ _ _).symm

theorem sectors_paid (h : TVGlobal S a I σ X Y L K (cap S a))
    (hb : TVRanges S a I σ A B) {η : ℝ} (hη : 0 < η)
    (hx0 : (Real.sqrt (A*B*loss (eight K)) * 2 ^ (1/12 : ℝ)) ^ (1/η) ≤ P.x)
    (hg : MicroGap H l) (hq : P.q ≤ l+0.000004) (hm : m ≤ u+micro)
    (hw : RoughContinuous.Shape H u s) :
    shellContribution S a I σ X Y L ≤
      (P.x : ℝ) ^ (-saving - RoughPeel.paid (datum S a).A (datum S a).B
        (datum S a).P (datum S a).G (datum S a).E (datum S a).Es (datum S a).z + η) := by
  obtain ⟨j, hj⟩ := from_sectors S a I σ X Y L K h
  exact tv_paid S a I σ X Y L (eight K) A B j hj hb hη hx0 hg hq hm hw

end PrimeGap37.PreRows
end

import Target168PreHighActual
/-! Full set of bare microfloors for the genuine tricolour rows.
This does not use the B1 cutoff at .515 or extend the bilinear input. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreThree
open ExtT Helmert GateAuditFrozen RoughChoice PreU PreX
open GateAuditCenter (Test)
open RoughSchedule (read)
open GateAuditOrdinary (physical)
variable {X j k q a : ℕ} {T : Test} {i : Box.Owner}
set_option maxHeartbeats 1800000

def floors : Finset ℝ := (Icc 499986 534000).image read

theorem floors_card : floors.card ≤ 34015 :=
  card_image_le.trans (by rw [Nat.card_Icc])

theorem floors_lower {y : ℝ} (h : y ∈ floors) : 0.499986 ≤ y := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp h
  have hn' : (499986:ℝ) ≤ n := Nat.cast_le.mpr (mem_Icc.mp hn).1
  unfold RoughSchedule.read
  linarith

theorem floor_live (hx : 1 < X) (hl : ExtY.Legal T j k)
    (hr : (actualRow T).1 ≤ 534000)
    (hf : PreFRO.LiveFacts T i j k X (Mass.W H X) a q)
    (hy : 0.499986 ≤ bareFloor X q) : bareFloor X q ∈ floors := by
  let n := ⌊1000000*physical X (q / Mass.W H X)⌋₊
  have hm := (PreDiv.at_live hx hl hf rfl).1.nonneg
  have hb : ((actualRow T).1:ℝ) ≤ 534000 := by exact_mod_cast hr
  change 0.499986 ≤ (n:ℝ)/1000000 at hy
  change 0 ≤ ((actualRow T).1:ℝ)/1000000 - (n:ℝ)/1000000 at hm
  refine mem_image.mpr ⟨n,mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
  · exact_mod_cast (show (499986:ℝ) ≤ n by linarith)
  exact_mod_cast (show (n:ℝ) ≤ 534000 by linarith)

theorem split_moduli (hx : 1 < X) (hl : ExtY.Legal T j k)
    (hr : (actualRow T).1 ≤ 534000)
    (hf : ∀ q ∈ moduli i j k X, PreFRO.LiveFacts T i j k X (Mass.W H X) a q)
    (g : ℕ → ℝ) :
    (∑ q ∈ moduli i j k X, g q) = (∑ q ∈ lowModuli i j k X, g q) +
      ∑ y ∈ floors, ∑ q ∈ middleModuli i j k X y, g q := by
  let h := fun q => bareFloor X q < 0.499986
  let S := (moduli i j k X).filter fun q => ¬ h q
  have hh : ∀ q ∈ S, bareFloor X q ∈ floors := fun q hq =>
    floor_live hx hl hr (hf q (mem_filter.mp hq).1) (le_of_not_gt (mem_filter.mp hq).2)
  rw [← sum_filter_add_sum_filter_not (moduli i j k X) h]
  change _ + (∑ q ∈ S, g q) = _
  rw [← sum_fiberwise_of_maps_to hh]
  apply congrArg (fun r : ℝ => (∑ q ∈ lowModuli i j k X, g q) + r)
  refine sum_congr rfl fun y hy => ?_
  have he : S.filter (fun q => bareFloor X q = y) = middleModuli i j k X y := by
    ext q
    simp only [S,h,middleModuli,mem_filter]
    exact ⟨fun v => ⟨v.1.1,v.2⟩,fun v =>
      ⟨⟨v.1,not_lt.mpr ((floors_lower hy).trans v.2.ge)⟩,v.2⟩⟩
  rw [he]

theorem pay_layers (hx : 1 < X) (hl : ExtY.Legal T j k)
    (hr : (actualRow T).1 ≤ 534000)
    (hf : ∀ q ∈ moduli i j k X, PreFRO.LiveFacts T i j k X (Mass.W H X) a q)
    (g : ℕ → ℝ) (A : ℕ)
    (h : ∀ y : ℝ, 0.499986 ≤ y → (middleModuli i j k X y).Nonempty →
      (∑ q ∈ middleModuli i j k X y, g q) ≤ 3*((X:ℝ)/(Real.log X)^A)) :
    (∑ q ∈ moduli i j k X, g q) ≤ (∑ q ∈ lowModuli i j k X, g q) +
      102045*((X:ℝ)/(Real.log X)^A) := by
  rw [split_moduli hx hl hr hf g]
  apply add_le_add le_rfl
  have hL := Real.log_natCast_nonneg X
  refine le_trans (b:=∑ _ ∈ floors, 3*((X:ℝ)/(Real.log X)^A)) (sum_le_sum ?_) ?_
  · intro y hy
    by_cases hne : (middleModuli i j k X y).Nonempty
    · exact h y (floors_lower hy) hne
    rw [not_nonempty_iff_eq_empty.mp hne,sum_empty]
    positivity
  rw [sum_const,nsmul_eq_mul]
  have hc : (floors.card:ℝ) ≤ 34015 := by exact_mod_cast floors_card
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

#print axioms floors_card
#print axioms floors_lower
#print axioms floor_live
#print axioms split_moduli
#print axioms pay_layers
end PrimeGap37.PreThree
end

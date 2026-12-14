import Target168PreUXFullDelta

/-! Preserve both original P subtractions, the original Q minus
sign and the literal group count in the middle. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open RoughLabel (a)
open RoughInner (wt mass)
open GateAuditCenter (Test)
variable {x j k : ℕ} {δ : ℝ} {F : Finset ℕ} {e : ℕ ↪ ℕ} {T : Test}

def jointCap (f : ℕ → ℝ) : Test → ℝ
  | .single k => f k
  | .inner r s => 2*(2*f r*f s)*firstCap
  | .last r => 2*f r*secondCap

theorem joint_pos {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (T : Test) : 0 ≤ jointCap f T := by
  have h1 : 0 ≤ firstCap := by
    have := redCap_pos .wide
    unfold firstCap quadCap
    positivity
  have h2 : 0 ≤ secondCap := by
    have hw := redCap_pos .wide
    have ht := redCap_pos .terminal
    unfold secondCap
    positivity
  cases T with
  | single k => exact hf k
  | inner r s =>
    have hr := hf r
    have hs := hf s
    unfold jointCap
    positivity
  | last r =>
    have hr := hf r
    unfold jointCap
    positivity

def pCap (T : Test) :=
  jointCap fullCap T + jointCap remCap T + 11*(jointCap remCap T+jointCap remCap T)
def middleCap : Test → ℝ
  | .single (k+1) => fullCap (k+1)
  | T => pCap T

namespace SameFaces
variable (h : SameFaces x δ e F)
include h

theorem slot (hl : ExtY.Legal T j k) :
    Near δ (jointCap fullCap T) (slotLabel T x F) (slotLabel T x (F.map e)) := by
  cases T with
  | single r => exact h.raw_near hl.2.2.2.1
  | inner r s =>
    exact ((h.raw_near hl.2.2.1).mul (h.raw_near hl.2.2.2.1)).mul h.first_near
  | last r => exact (h.raw_near hl.2.2.2).mul h.second_near

theorem weight (hl : ExtY.Legal T j k) :
    Near δ (jointCap remCap T) (ExtP.weight T x F) (ExtP.weight T x (F.map e)) := by
  cases T with
  | single r => exact h.remain_near hl.2.2.2.1
  | inner r s =>
    exact ((h.remain_near hl.2.2.1).mul (h.remain_near hl.2.2.2.1)).mul h.first_near
  | last r => exact (h.remain_near hl.2.2.2).mul h.second_near

theorem p_middle_near (hl : ExtY.Legal T j k) :
    Near δ (pCap T) (pMiddleWeight T x F) (pMiddleWeight T x (F.map e)) := by
  let S := F.filter fun p => wt x p < 0.2
  let C := (F \ S).filter fun p => wt x p+mass x S < 0.4
  have hs : S ⊆ F := filter_subset _ _
  have hc : C ⊆ F \ S := filter_subset _ _
  have h4 : (0.4:ℝ) ∈ faces := by simp [faces]
  have heS : (F.map e).filter (fun p => wt x p < 0.2) = S.map e := by
    rw [Finset.filter_map,Finset.map_inj]
    exact filter_congr fun p hp => (h.tag hp (by simp [faces] : (0.2:ℝ) ∈ faces)).symm
  have heC : ((F.map e) \ S.map e).filter (fun p => wt x p+mass x (S.map e) < 0.4) =
      C.map e := by
    rw [←Finset.map_sdiff,Finset.filter_map,Finset.map_inj]
    refine filter_congr fun p hp => ?_
    obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
    have hm := h.low (insert p S) (insert_subset hp hs) _ h4
    have hnp : e p ∉ S.map e := by simpa using hp'
    rw [Finset.map_insert,mass,mass,sum_insert hp',sum_insert hnp] at hm
    exact hm.symm
  have he : (∀ p ∈ F, (0.089:ℝ) < wt x p) ↔ (∀ p ∈ F.map e, (0.089:ℝ) < wt x p) := by
    rw [all_map]
    exact forall_congr' fun p => forall_congr' fun hp => h.above hp (by simp [faces])
  have hr := joint_pos remCap_pos T
  have hf := joint_pos fullCap_pos T
  have hsw := (h.restrict hs).weight hl
  simp only [pMiddleWeight,heS,heC]
  refine Near.branch h.pos (by unfold pCap; positivity) he fun _ => ?_
  rw [sum_map]
  refine ((h.slot hl).sub (Near.branch h.pos hr (h.low S hs _ h4) (fun _ => hsw))).sub ?_
  refine Near.total h.pos (add_nonneg hr hr) ?_ ?_
  · intro p hp
    rw [←Finset.map_insert]
    exact ((h.restrict (insert_subset (mem_sdiff.mp (hc hp)).1 hs)).weight hl).sub hsw
  exact_mod_cast (card_le_card (hc.trans sdiff_subset)).trans h.count

theorem q_middle_near (hk : k < 18) :
    Near δ (fullCap k) (qMiddleWeight k x F) (qMiddleWeight k x (F.map e)) :=
  Near.branch h.pos (fullCap_pos k) (h.lower hk) (fun _ => (h.full_near hk).neg)

theorem middle_near (hl : ExtY.Legal T j k) :
    Near δ (middleCap T) (middleK T x F) (middleK T x (F.map e)) := by
  cases T with
  | inner => exact h.p_middle_near hl
  | last => exact h.p_middle_near hl
  | single r =>
    cases r with
    | zero => exact h.p_middle_near hl
    | succ r => exact h.q_middle_near hl.2.2.2.1

#print axioms slot
#print axioms weight
#print axioms p_middle_near
#print axioms q_middle_near
#print axioms middle_near
end SameFaces
end PrimeGap37.PreUX

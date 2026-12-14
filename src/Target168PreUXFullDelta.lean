import Target168PreUXDelta

/-! Original singles, mark and tricolour sum, then the two
inclusion/exclusion kernels at q ≥ 0.004. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open RoughLabel (a lam edge single inversion coeff mark lowCharge alphaBeta small full)
open RoughInner (wt mass)
open RoughLarge (remaining reduced residual)
open GateAuditOrdinary (Arm radius)
open GateAuditSel (q kernels)
variable {x k : ℕ} {δ : ℝ} {F D : Finset ℕ} {e : ℕ ↪ ℕ}

def fullCap (k : ℕ) :=
  2048*(invCap k+markCap k) + 2048*(2048*|(if k ≤ 5 then 2 else coeff k 4)/6|)
def remCap (k : ℕ) := 1 + 2048*invCap k
def redCap (b : Arm) := 2048*(2*(1+2*(11*2)*|(radius b)⁻¹|))
def quadCap := 2*|(0.996:ℝ)| *(2*redCap .wide*redCap .wide)+|(0.004:ℝ)|
def firstCap := 250 + quadCap*250^2
def secondCap :=
  2*(2*redCap .terminal*(2*|(0.996:ℝ)| *redCap .wide+|(0.004:ℝ)|))*firstCap

theorem fullCap_pos (k : ℕ) : 0 ≤ fullCap k := by
  have hi := invCap_pos k
  have hm := markCap_pos k
  unfold fullCap
  positivity
theorem remCap_pos (k : ℕ) : 0 ≤ remCap k := by
  have := invCap_pos k
  unfold remCap
  positivity
theorem redCap_pos (b : Arm) : 0 ≤ redCap b := by unfold redCap; positivity

namespace SameFaces
variable (h : SameFaces x δ e F)
include h

theorem subsets_total {f : Finset ℕ → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ U ⊆ F, Near δ M (f U) (f (U.map e))) :
    Near δ (2048*M) (∑ U ∈ F.powerset, f U) (∑ U ∈ (F.map e).powerset, f U) := by
  rw [subsets,sum_map]
  exact Near.total h.pos hm (fun U hU => hb U (mem_powerset.mp hU))
    (by exact_mod_cast GateAuditCenter.powers_bound h.count)

theorem full_near (hk : k < 18) : Near δ (fullCap k) (full k x F) (full k x (F.map e)) := by
  have hm := markCap_pos k
  have hi := invCap_pos k
  have hc := h.pos
  rw [full,full,fullCap,←h.three_eq hk]
  refine Near.add (h.subsets_total (add_nonneg hi hm) ?_)
    ((Near.const _ hc).weaken hc (GateAuditCenter.triple_bound _ _ _ h.count))
  intro U hU
  have hu := h.restrict hU
  by_cases hs : small k x U
  · rw [ite_eq_left hs,ite_eq_left ((hu.test hk).mp hs)]
    exact (hu.invert hk).weaken hc (le_add_of_nonneg_right hm)
  rw [ite_eq_right hs,ite_eq_right (mt (hu.test hk).mpr hs)]
  exact (hu.mark_near hk).weaken hc (le_add_of_nonneg_left hi)

theorem raw_near (hk : k < 18) :
    Near δ (fullCap k) (rawA k x F) (rawA k x (F.map e)) := by
  exact Near.branch h.pos (fullCap_pos k)
    (and_congr Iff.rfl (and_congr Iff.rfl (and_congr (h.lower hk) (h.gap_face hk))))
    fun _ => h.full_near hk

theorem remain_near (hk : k < 18) :
    Near δ (remCap k) (remaining k x F) (remaining k x (F.map e)) := by
  simp only [remaining,map_eq_empty]
  split
  · have hi := invCap_pos k
    exact (Near.const _ h.pos).weaken h.pos (by rw [abs_one,remCap]; exact le_add_of_nonneg_right (by positivity))
  exact Near.branch h.pos (remCap_pos k) (and_congr Iff.rfl (h.lower hk)) fun _ =>
    (h.subsets_total (invCap_pos k) (fun _ hu => (h.restrict hu).invert hk)).weaken
      h.pos (le_add_of_nonneg_left (by norm_num))

theorem reduced_near (b : Arm) :
    Near δ (redCap b) (reduced b x F) (reduced b x (F.map e)) := by
  unfold reduced redCap
  refine h.subsets_total (by positivity) ?_
  intro U hU
  rw [card_map]
  have hu := (h.restrict hU).near_mass.div_const (radius b) h.pos
  have hone : Near δ 1 1 1 := by simpa using Near.const (1:ℝ) h.pos
  simpa only [mul_one] using (sign_cap U.card h.pos).mul (hone.sub hu).max_zero

theorem quad_near :
    Near δ quadCap (q (reduced .wide x F)) (q (reduced .wide x (F.map e))) := by
  have hu := h.reduced_near .wide
  unfold quadCap q
  simp only [sq]
  exact ((Near.const _ h.pos).mul (hu.mul hu)).add (Near.const _ h.pos)

theorem first_near :
    Near δ firstCap (residual x F).1 (residual x (F.map e)).1 := by
  simp only [RoughLarge.residual,kernels,one_div]
  exact h.quad_near.inv h.pos (GateAuditSel.q_lower _) (GateAuditSel.q_lower _)

theorem second_near :
    Near δ secondCap (residual x F).2 (residual x (F.map e)).2 := by
  simp only [RoughLarge.residual,kernels,div_eq_mul_inv]
  exact ((h.reduced_near .terminal).mul (((Near.const _ h.pos).mul
    (h.reduced_near .wide)).add (Near.const _ h.pos))).mul
    (h.quad_near.inv h.pos (GateAuditSel.q_lower _) (GateAuditSel.q_lower _))

#print axioms full_near
#print axioms raw_near
#print axioms remain_near
#print axioms reduced_near
#print axioms first_near
#print axioms second_near
end SameFaces
end PrimeGap37.PreUX

import Target168ExtFBound
import Target168ExtRDistribution
import Target168ExtYMain

/-!
The exact finite contraction and coherent class of target168_rough_colouring.md
§§1–2. Both shifted intervals are compared using the original vanishing
statement on the complement of the rough window. No distribution estimate
enters the proof of FInput.
-/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreFRO
open PrimeGap37.Helmert
open Box (Owner)
open Local (Index)
open GateAuditCenter (Test)
open RoughWitness (trial)
open GateAuditFrozen (H)
open RoughChoice (root)

variable {x w : ℕ} {i : Owner}

/-- The support image of the compatible, nonzero F terms equals R's
actual family, including a possible empty support. -/
theorem supportFamily_live (i : Owner) (j k x w : ℕ) :
    ExtF.supportFamily x w i trial j k = ExtR.live i j k x w := by
  ext S
  rw [ExtF.supportFamily, mem_image, ExtR.live, mem_filter]
  constructor
  · rintro ⟨e, he, hs⟩
    obtain ⟨u,v,hc,ha,hcomp⟩ := (mem_filter.mp he).2
    exact ⟨mem_univ _,u,v,e,left_ne_zero_of_mul hc,right_ne_zero_of_mul hc,ha,hcomp,hs⟩
  · rintro ⟨_,u,v,e,hu,hv,ha,hcomp,hs⟩
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,u,v,mul_ne_zero hu hv,ha,hcomp⟩,hs⟩

/-- A single integer for each colouring projects simultaneously on every
subproduct of the actual prime set. -/
theorem projects_coherent (r : ℕ) (ω : ExtF.Colour x w i) (hw : 0 < w) :
    ExtR.Projects r ω (ExtF.coherent x w i r ω hw) :=
  ExtF.modEq_coherent_iff x w i r ω hw

theorem discrepancy_delta (T : Test) (r : ℕ) (ω : ExtF.Colour x w i)
    (hx : 1 < x) (hw : 0 < w) (S : Finset (Index x w)) :
    ExtF.classDiscrepancy T i x w r ω hw S = ExtR.delta T r ω S :=
  (ExtR.delta_eq_projected_window hx (projects_coherent r ω hw) T S).symm

theorem charge_eq (T : Test) (j k r : ℕ) (ω : ExtF.Colour x w i)
    (hx : 1 < x) (hw : 0 < w) :
    (∑ S ∈ ExtF.supportFamily x w i trial j k,
      (108 : ℝ)^S.card * |ExtF.classDiscrepancy T i x w r ω hw S|) =
        ExtR.charge T j k r ω := by
  rw [supportFamily_live, ExtR.charge]
  exact sum_congr rfl fun S _ => by rw [discrepancy_delta T r ω hx hw S]

theorem colour_card (x w : ℕ) (i : Owner) :
    (Fintype.card (ExtR.Colour x w i) : ℝ) = (36 : ℝ)^(Fintype.card (Index x w)) := by
  change (Fintype.card (Index x w → Harmonic.Others i) : ℝ) = _
  rw [Fintype.card_fun, ExtF.card_others]
  norm_cast

/-- The original pre-factor and the average over ALL colourings of
the finite support sum. No assumption on the legal rectangle is needed. -/
theorem finite_bound (T : Test) (i : Owner) (j k : ℕ) : ExtR.FiniteBound T i j k := by
  intro x hw C hc hm
  refine (ExtF.analytic_bound T trial i j k x (Mass.W H x) (root x)
    hw.large hw.pos hw.outside hc hm).trans_eq ?_
  have hsum := fun ω : ExtF.Colour x (Mass.W H x) i =>
    charge_eq T j k (root x) ω hw.large hw.pos
  rw [ExtR.scale, GateAuditCenter.ratio, ExtR.average, colour_card]
  simp_rw [hsum]
  have hnorm (L z y K s : ℝ) : L * z / y * K⁻¹ * s = L * (z / y) * (s / K) := by ring
  exact hnorm _ _ _ _ _

theorem fInput : ExtR.FInput := fun T i j k _ => finite_bound T i j k

/-- The two handoff propositions are definitionally identical, with
the same legal tests, threshold, shifted interval and unit centre. -/
theorem uniform39_eq : ExtY.Uniform39 = ExtR.Uniform39 := rfl

theorem yInput_eq : ExtY.YInput = ExtR.YInput := rfl

theorem yInput_to_R (h : ExtY.YInput) : ExtR.YInput := h

theorem yInput_of_boxes
    (h : ∀ (T : Test) (i : Owner) (j k : ℕ), ExtY.Legal T j k → ExtY.BoxFamily T i j k) :
    ExtR.YInput :=
  yInput_to_R (ExtY.yInput_of_boxes h)

#print axioms supportFamily_live
#print axioms projects_coherent
#print axioms discrepancy_delta
#print axioms charge_eq
#print axioms colour_card
#print axioms finite_bound
#print axioms fInput
#print axioms uniform39_eq
#print axioms yInput_eq
#print axioms yInput_to_R
#print axioms yInput_of_boxes
end PrimeGap37.PreFRO
end

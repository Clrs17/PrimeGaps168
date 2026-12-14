import Target168PreUXTriSource
import Target168PreUXMiddleIdentity

/-! The outer admissibility on the exact three-colour domain.
It follows from the fine set and the original three Phi tests,
before opening the first Möbius sum. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open RoughInner (wt mass)
open RoughLabel (a lam)
open GateAuditCenter (Test)
open ExtP (Three labelProd fineLabels)
variable {x R m j k d : ℕ} {T : Test} {z : TripleTag}

theorem triple_phi_test (h : triPhi T x z.2 ≠ 0) (b : Fin 3) :
    ∀ p ∈ (z.2 b).primeFactors, 1-2*height T ≤ wt x p := by
  by_contra he
  exact h (prod_eq_zero (mem_univ b)
    (show finePhi x (1-2*height T) (z.2 b)=0 from ite_eq_right he))

theorem triPhi_indicator (T : Test) (x : ℕ) (X : Three) :
    triPhi T x X = 0 ∨ triPhi T x X = 1 := by
  by_cases h : triPhi T x X = 0
  · exact Or.inl h
  exact Or.inr (prod_eq_one fun b _ => ite_eq_left (triple_phi_test (z:=(∅,X)) h b))

theorem tri_rough (hh : 0.089 < 1-2*height T) (hz : z ∈ triDomain x m)
    (h : triPhi T x z.2 ≠ 0) : allRough x m := by
  obtain ⟨hs,hp,hX⟩ := tri_domain hz
  have hp0 : 0 < labelProd z.1 := ExtQ.factorProduct_pos hs.1
  have hu (b : Fin 3) : 0 < z.2 b := lt_trans (by decide : 0 < 1)
    (mem_Icc.mp (hX b)).1
  have he : (labelProd z.1).primeFactors = z.1 := ExtQ.factorProduct_primeFactors hs.1
  rw [Fin.prod_univ_three] at hp
  intro p hp'
  rw [←hp,Nat.primeFactors_mul hp0.ne' (Nat.mul_pos (Nat.mul_pos (hu 0) (hu 1)) (hu 2)).ne',
    he,Nat.primeFactors_mul (Nat.mul_pos (hu 0) (hu 1)).ne' (hu 2).ne',
    Nat.primeFactors_mul (hu 0).ne' (hu 1).ne',mem_union,mem_union,mem_union] at hp'
  rcases hp' with h1|((h1|h1)|h1)
  · exact (hs.2 p h1).1
  · exact hh.trans_le (triple_phi_test (z:=z) h 0 p h1)
  · exact hh.trans_le (triple_phi_test (z:=z) h 1 p h1)
  exact hh.trans_le (triple_phi_test (z:=z) h 2 p h1)

theorem tri_support (hl : ExtY.Legal T j k) (h : triSource T x m ≠ 0) : allRough x m := by
  obtain ⟨z,hz,hz'⟩ := exists_ne_zero_of_sum_ne_zero h
  exact tri_rough (by linarith [(height_range hl).2]) hz (left_ne_zero_of_mul hz')

theorem p_exact_unrestricted (T : Test) (hx : 1 < x) (hs : Squarefree m) :
    ExtP.r3R T x m = pThree T x m := by
  by_cases ha : ExtP.admissible x m
  · exact p_three T hx ha
  rw [ExtP.r3R,ite_eq_right ha,p_tri_source]
  symm
  refine sum_eq_zero fun z hz => ?_
  have hphi : (∏ j, pPhi x (z.2 j)) = triPhi (.single 0) x z.2 := by
    simp [triPhi,height,show (1:ℝ)-2*0.4=0.2 by norm_num,pPhi,ExtP.Phi,finePhi]
  rw [hphi]
  have hzero : triPhi (.single 0) x z.2 = 0 := Classical.byContradiction fun h =>
    ha ⟨hs,(ExtP.strict_rough_iff hx).mpr (tri_rough (by norm_num [height]) hz h)⟩
  rw [hzero,zero_mul]

def markCore (T : Test) (x m : ℕ) :=
  if Squarefree m then
    match T with
    | .single (k+1) => qStoppedMark (k+1) x m
    | _ => 0
  else 0

def triCore (T : Test) (x m : ℕ) := if Squarefree m then triSource T x m else 0

theorem others_real (T : Test) (hx : 1 < x) (hm : 0 < m) (hu : m ≤ 2*x) :
    others T x m = markCore T x m + triCore T x m + middleCore T x m := by
  have hp (A : Test) :
      ExtP.r3R A x m + ExtP.middleR A x m =
        (if Squarefree m then pThree A x m else 0) +
        (if Squarefree m then middleSum x 0.4 (pMiddleWeight A x) m else 0) := by
    by_cases hs : Squarefree m
    · rw [ite_eq_left hs,ite_eq_left hs,p_exact_unrestricted A hx hs,p_middle A hx hs]
    have he : ¬ ExtP.admissible x m := fun h => hs h.1
    simp [ExtP.r3R,ExtP.middleR,he,hs]
  simp only [markCore,triCore,middleCore,middle_actual,tri_source_eq]
  cases T with
  | inner a b =>
    simpa only [others,ite_self,zero_add] using hp (.inner a b)
  | last a =>
    simpa only [others,ite_self,zero_add] using hp (.last a)
  | single r =>
    cases r with
    | zero => simpa only [others,ite_self,zero_add] using hp (.single 0)
    | succ r =>
      by_cases hs : Squarefree m
      · rw [q_others r hx hm hu hs]
        simp only [ite_eq_left hs,q_middle _ _ hs,qStoppedMark,sub_eq_add_neg]
      simp [others,hs]

#print axioms triPhi_indicator
#print axioms tri_rough
#print axioms tri_support
#print axioms p_exact_unrestricted
#print axioms others_real
end PrimeGap37.PreUX

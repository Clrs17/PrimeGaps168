import Target168PreUXColumns

/-! The P three-colour correction with its original sign and factorial.
Slot values use the three integers, never their prime factors, when
the Phi tests are opened later. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open RoughInner (wt mass)
open RoughLabel (a lam full small)
open GateAuditCenter (Test label)
open ExtP (TripleSupport Three Original originals weight)
variable {x m : ℕ} {S : Finset ℕ} {X : Three}

def rawA (k x : ℕ) (F : Finset ℕ) : ℝ :=
  if 1 ≤ k ∧ k < 18 ∧ (∀ p ∈ F, lam k ≤ wt x p) ∧
    (∀ D ⊆ F, small k x D ∨ 1-a k < mass x D) then full k x F else 0

def slotLabel (T : Test) (x : ℕ) (F : Finset ℕ) : ℝ :=
  match T with
  | .single k => rawA k x F
  | .inner j k => rawA j x F * rawA k x F * (RoughLarge.residual x F).1
  | .last j => rawA j x F * (RoughLarge.residual x F).2

def pSlot (T : Test) (x : ℕ) (S : Finset ℕ) (X : Three) : ℝ :=
  slotLabel T x (S ∪ univ.image X) + 2*weight T x S -
    ∑ j, weight T x (insert (X j) S)

def pDomain (x m : ℕ) :=
  (m.primeFactors.powerset ×ˢ Fintype.piFinset (fun _ : Fin 3 => Icc 2 m)).filter
    fun z => ExtP.fineLabels x m z.1 ∧ ExtP.labelProd z.1 * (∏ j, z.2 j) = m ∧
      ∀ j, 1 < z.2 j ∧ wt x (z.2 j) + mass x z.1 < 0.4

def pThree (T : Test) (x m : ℕ) :=
  (∑ z ∈ pDomain x m, (∏ j, pPhi x (z.2 j))*pSlot T x z.1 z.2) /
    (Nat.factorial 3 : ℝ)

theorem rawA_actual (k x : ℕ) (hs : Squarefree m) (hp : ¬m.Prime) :
    rawA k x m.primeFactors = RoughLabel.A k x m := by
  simp only [rawA,RoughLabel.A,ite_eq_right hp,RoughLabel.support,hs,true_and]

theorem slot_label (T : Test) (x : ℕ) (hs : Squarefree m) (hp : ¬m.Prime) :
    slotLabel T x m.primeFactors = label T x m := by
  cases T <;> simp only [slotLabel,label,rawA_actual _ _ hs hp] <;> rfl

theorem p_slot_original (T : Test) (hx : 1 < x) (hs : Squarefree m)
    (h : Original x m S X) : pSlot T x S X = ExtP.colourValue T x m (S,X) := by
  obtain ⟨h1,h2⟩ := h.factors hx hs
  have he : S ∪ univ.image X = m.primeFactors := by rw [h1,h2,ExtP.fine_union_coarse]
  have hn : ¬m.Prime := by
    intro hp
    have hh := card_le_card (show m.primeFactors \ RoughInner.fine x m ⊆ m.primeFactors from sdiff_subset)
    rw [show m.primeFactors \ RoughInner.fine x m = RoughInner.coarse x m by rfl,
      (h.support hx hs).1,hp.primeFactors] at hh
    simp at hh
  rw [pSlot,he,slot_label T x hs hn]
  rfl

theorem p_domain_filter (x m : ℕ) : originals x m =
    (pDomain x m).filter fun z => ∀ j, ExtP.Phi x (z.2 j) := by
  ext z
  simp only [originals,mem_filter,pDomain,Original]
  grind

theorem p_three (T : Test) (hx : 1 < x) (hm : ExtP.admissible x m) :
    ExtP.r3R T x m = pThree T x m := by
  rw [ExtP.r3R,ite_eq_left hm,ExtP.r3_ordered T hx hm,ExtP.orderedR3,pThree,
    p_domain_filter,sum_filter]
  apply congrArg (· / (Nat.factorial 3 : ℝ))
  refine sum_congr rfl fun z hz => ?_
  by_cases ht : ∀ j, ExtP.Phi x (z.2 j)
  · have hor : Original x m z.1 z.2 := by
      have hh : z ∈ originals x m := by rw [p_domain_filter]; exact mem_filter.mpr ⟨hz,ht⟩
      exact (mem_filter.mp hh).2
    have he : (∏ j, pPhi x (z.2 j)) = 1 := prod_eq_one (fun j _ => ite_eq_left (ht j))
    rw [ite_eq_left ht,p_slot_original T hx hm.1 hor,he,one_mul]
  rw [ite_eq_right ht]
  push Not at ht
  obtain ⟨j,hj⟩ := ht
  rw [prod_eq_zero (mem_univ j) (show pPhi x (z.2 j)=0 from ite_eq_right hj),zero_mul]

#print axioms rawA_actual
#print axioms p_slot_original
#print axioms p_domain_filter
#print axioms p_three
end PrimeGap37.PreUX

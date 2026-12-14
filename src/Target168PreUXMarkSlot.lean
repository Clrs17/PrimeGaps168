import Target168PreUXMark

/-! Exact dependence on the distinguished marked prime. This prevents
using a representative integer as if it were itself a prime dividing
the anchor. The reciprocal of the whole eligible count is retained. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open RoughLabel (a lam zeta small minimalThree mark removable lowCharge alphaBeta)
open RoughInner (wt mass)
variable {k x d p q : ℕ} {D : Finset ℕ}

def also (k x : ℕ) (z : ℝ) (D : Finset ℕ) :=
  D.filter fun q => wt x q < zeta k ∧ z + mass x (D.erase q) < a k

def lowScalar (k : ℕ) (t : ℝ) :=
  (alphaBeta[k-1]!).1 / (100:ℝ) +
    (alphaBeta[k-1]!).2 / (100:ℝ) / (5*a k-2)*(t-3/5) - 6

def markScalar (k x : ℕ) (z : ℝ) (D : Finset ℕ) :=
  if k ≤ 5 then
    if D.card+1=3 ∧ ∀ q ∈ D, z+mass x (D.erase q)<a k then lowScalar k (z+mass x D)
    else 0
  else if 2 ≤ D.card+1 ∧ D.card+1 ≤ 5 then RoughLabel.coeff k (D.card+1+3) else 0

def slotMark (k x : ℕ) (z : ℝ) (d : ℕ) :=
  if Squarefree d ∧ ExtQ.rough k x d ∧ small k x d.primeFactors ∧
    ¬z+mass x d.primeFactors < a k then
    ((((also k x z d.primeFactors).card+1:ℕ):ℝ))⁻¹ * markScalar k x z d.primeFactors
  else 0

theorem slot_eligible (hp : p ∉ D) (hz : wt x p < zeta k) (hd : small k x D) :
    ExtQ.eligible k x (insert p D) = insert p (also k x (wt x p) D) := by
  ext q
  rw [ExtQ.eligible,GateAuditLabels.eligible,mem_filter,mem_insert,mem_insert,also,mem_filter]
  by_cases he : q=p
  · subst q
    simp [hp,hz,show mass x D < a k from hd]
  have hn : p ∉ D.erase q := fun h => hp (mem_erase.mp h).2
  rw [erase_insert_of_ne (Ne.symm he)]
  have he' : mass x (insert p (D.erase q)) = wt x p + mass x (D.erase q) :=
    sum_insert hn
  rw [he']
  simp [he]

theorem slot_scalar (hp : p ∉ D) (hz : wt x p < zeta k) (hd : small k x D) :
    mark k x (insert p D) = markScalar k x (wt x p) D := by
  have hm : minimalThree k x (insert p D) ↔ D.card+1=3 ∧
      ∀ q ∈ D, wt x p + mass x (D.erase q) < a k := by
    rw [minimalThree,card_insert_of_notMem hp,forall_mem_insert,erase_insert hp]
    simp only [hd,true_and]
    refine and_congr_right fun _ => forall_congr' fun q => forall_congr' fun hq => ?_
    have hne : q ≠ p := fun h => hp (h ▸ hq)
    rw [erase_insert_of_ne hne.symm,small,mass,sum_insert
      (show p ∉ D.erase q from fun h => hp (mem_erase.mp h).2)]
    rfl
  have hr : removable k x (insert p D) :=
    ⟨p,mem_insert_self _ _,hz,by rw [erase_insert hp]; exact hd⟩
  have hl : lowCharge k x (insert p D) = lowScalar k (wt x p+mass x D) := by
    rw [lowCharge,show mass x (insert p D) = wt x p+mass x D from sum_insert hp]
    rfl
  simp only [mark,markScalar,hm,hl,hr,and_true,card_insert_of_notMem hp]

theorem mark_slot (hp : p ∈ marks k x) (hs : Squarefree (d*p)) :
    markJ k x p d = slotMark k x (wt x p) d := by
  obtain ⟨_,hpr,hla,hz⟩ := mem_filter.mp hp
  have hd := sq_div hs (dvd_mul_right d p)
  have hn : p ∉ d.primeFactors := by
    intro h
    have hh := (Nat.mem_primeFactors.mp h).2.1
    exact hpr.not_isUnit (hs p (mul_dvd_mul_right hh p))
  have he : (d*p).primeFactors = insert p d.primeFactors := by
    rw [Nat.primeFactors_mul hd.ne_zero hpr.ne_zero,hpr.primeFactors,union_comm,singleton_union]
  have hr : ExtQ.rough k x (d*p) ↔ ExtQ.rough k x d := by
    simp only [ExtQ.rough,he,forall_mem_insert,hla,true_and]
  have hmass : mass x (insert p d.primeFactors) = wt x p + mass x d.primeFactors :=
    sum_insert hn
  have hsmall : small k x (insert p d.primeFactors) ↔ wt x p + mass x d.primeFactors < a k := by
    rw [small,hmass]
  rw [markJ,qMark,slotMark]
  by_cases h : small k x d.primeFactors
  · have hne : p ∉ also k x (wt x p) d.primeFactors := fun h' => hn (mem_filter.mp h').1
    simp only [he,slot_eligible hn hz h,mem_insert_self,↓reduceIte,
      card_insert_of_notMem hne,hs,hd,h,hr,hsmall,slot_scalar hn hz h,true_and]
    split_ifs <;> simp_all
  have hne : p ∉ ExtQ.eligible k x (d*p).primeFactors := by
    intro h'
    have hh := (mem_filter.mp h').2.2
    rw [he,erase_insert hn] at hh
    exact h hh
  simp [hne,h]

#print axioms slot_eligible
#print axioms slot_scalar
#print axioms mark_slot
end PrimeGap37.PreUX

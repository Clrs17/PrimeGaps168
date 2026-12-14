import Target168PreRowsCanRead
import Target168PreHighUnit
import Target168PreHighSum
/-! Use the same distinct short integers and coefficients for both the
physical centre and the moving rows. Nothing is chosen per shared key. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open PreMoving PreRegular PreShared PrePoisson
variable {X : ℕ} {m L B P₁ Q₁ : ℝ} {ms : Finset ℕ+} {α : ℕ+ → ℂ}

def labels (ms : Finset ℕ+) := ms.image (fun i => i.val)
def labelAt (ms : Finset ℕ+) (i : Fin ms.card) : ℕ := (ms.equivFin.symm i).val.val
def coeff (α : ℕ+ → ℂ) (n : ℕ) := if h : 0 < n then α ⟨n,h⟩ else 0

theorem coeff_pos (α : ℕ+ → ℂ) (n : ℕ+) : coeff α n.val = α n := by
  unfold coeff
  split
  · rfl
  next h => exact (h n.property).elim

theorem label_inj (ms : Finset ℕ+) : Function.Injective (labelAt ms) := by
  intro i k h
  exact ms.equivFin.symm.injective (Subtype.ext (Subtype.ext h))

theorem labels_eq (ms : Finset ℕ+) : interval (labelAt ms) = labels ms := by
  ext n
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨_,(ms.equivFin.symm i).property,rfl⟩
  intro h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨ms.equivFin ⟨x,hx⟩,mem_univ _,by simp [labelAt]⟩

theorem short_labels (h : ∀ n ∈ ms, (n.val:ℝ) ≤ 2*(X:ℝ)^m ∧ n.val ≤ X^2) :
    ∀ n ∈ labels ms, 0 < n ∧ (n:ℝ) ≤ 2*(X:ℝ)^m ∧ n ≤ X^2 := by
  intro n hn
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
  exact ⟨p.property,h p hp⟩

theorem short_coeff (h : ∀ n ∈ ms, ‖α n‖ ≤ L) :
    ∀ n ∈ labels ms, ‖coeff α n‖ ≤ L := by
  intro n hn
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
  rw [coeff_pos]
  exact h _ hp

theorem original_literature (h : ∀ n ∈ ms, (n.val:ℝ) ≤ 2*(X:ℝ)^m ∧ n.val ≤ X^2)
    (ha : ∀ n ∈ ms, ‖α n‖ ≤ L) (hb : 0 ≤ B) (hp : 0 ≤ P₁) (hq : 0 ≤ Q₁)
    (hw : PreFlat.WeilTwo) (hf : PreFlat.FKM B)
    (hprim : SYPrimitive X 2 2 ((X:ℝ)^m) P₁ ms.card)
    (hsel : ∀ r : ℕ, 0 < r → r ≤ X → SY828 (labels ms) ((X:ℝ)^m) r Q₁) :
    Literature X m (coeff α) (labelAt ms) L B P₁ Q₁ := by
  refine ⟨label_inj ms,?_,?_,hb,hp,hq,hw,hf,hprim,by rw [labels_eq]; exact hsel⟩
  · exact fun i => ⟨(ms.equivFin.symm i).val.property,(h _ (ms.equivFin.symm i).property).1⟩
  · intro i
    rw [labelAt,coeff_pos]
    exact ha _ (ms.equivFin.symm i).property

#print axioms coeff_pos
#print axioms label_inj
#print axioms labels_eq
#print axioms short_labels
#print axioms short_coeff
#print axioms original_literature

end PrimeGap37.PreDiv
end

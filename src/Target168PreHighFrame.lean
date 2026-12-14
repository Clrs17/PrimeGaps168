import Target168PreHighTotal
import Target168PreTVRows
/-! First choice on the physical modulus, common to all remaining signed
frequencies. The extra cut is by (q,s), never by the new long label. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT
def ExistsLeg (X : ℕ) (H u s l m : ℝ) (t : Triple) (v r : ℕ) : Prop :=
  ∃ (Z : Physical) (S : SixthSelection Z H u s l m (lossD H l)) (h : Fourier),
    Z.x = X ∧ Z.Q = b t * v * r ∧ triple Z h = t ∧
    Leg.V S h = v ∧ Leg.R S h = r ∧ Z.q ≤ l+0.000004

def SameBand (t : Triple) (S : Finset ℕ) (R : ℕ → Finset ℕ) : Prop :=
  ∀ v ∈ S, ∀ r ∈ R v, ∀ v' ∈ S, ∀ r' ∈ R v',
    (v:ℝ) ≤ Real.sqrt 2 * v' ∧ ((b t*v*r:ℕ):ℝ) ≤ Real.sqrt 2 * ((b t*v'*r':ℕ):ℝ)

variable {X v r : ℕ} {H u s l m : ℝ} {t : Triple}

theorem ExistsLeg.facts (h : ExistsLeg X H u s l m t v r) :
    0 < v ∧ 0 < r ∧ Squarefree (b t*v*r) ∧ v.Coprime r ∧ (v:ℝ) ≤ (X:ℝ)^s := by
  obtain ⟨Z,S,h,rfl,hq,rfl,rfl,rfl,_⟩ := h
  have he := S.peeled_losses (h.removed Z) ∅
    (fun p hp => Z.root_nonneg p (h.removed_sub Z hp)) (by simp)
  rw [← Leg.actualV_mass] at he
  refine ⟨Leg.V_pos S h,Leg.R_pos S h,hq ▸ Z.squarefree,Leg.reduced_coprime S h,?_⟩
  exact (index_rpow Z (Leg.V_pos S h)).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le (base_gt_one Z).le he.2.1)

theorem same_choice {Z : Physical} (S : SixthSelection Z H u s l m (lossD H l))
    {h h' : Fourier} (he : triple Z h = triple Z h') :
    Leg.V S h = Leg.V S h' ∧ Leg.R S h = Leg.R S h' := by
  have hp : h.P Z = h'.P Z := congrArg P he
  have ht : h.removed Z = h'.removed Z := by rw [Fourier.removed,hp]; rfl
  simp only [Leg.V,Leg.R,ht,and_self]

#print axioms ExistsLeg.facts
#print axioms same_choice

end PrimeGap37.PreDiv
end


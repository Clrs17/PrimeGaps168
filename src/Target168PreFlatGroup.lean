import Target168PreFlatLeg
import Target168PreLine
/-! Group twice by the actual prefixes (s,u,c₀),(s,u',c₀'), then
by the signed determinant. No division by the occupancy of a group. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreFlat
open PreRows PreHit PreRegular ExtW6
variable {g e N p : ℕ}
set_option maxHeartbeats 1600000

variable {ι : Type*}
abbrev Prefix := ℕ × ℕ × ℕ × Bool
abbrev Idx (ι : Type*) := Σ _ : ι, ι

def taken (I : Finset ι) (σ : ι → Sample g e) : Finset (Idx ι) :=
  I.sigma fun i => (apart I σ i).filter (fun j => collinear (σ i) (σ j))

theorem inside {I : Finset ι} {σ : ι → Sample g e} {k : Idx ι}
    (h : k ∈ taken I σ) :
    k.1 ∈ I ∧ k.2 ∈ I ∧ group (σ k.1) = group (σ k.2) ∧
      ¬ sameSlope (σ k.1) (σ k.2) ∧ collinear (σ k.1) (σ k.2) := by
  obtain ⟨h1,h2⟩ := mem_sigma.mp h
  obtain ⟨h2,h3⟩ := mem_filter.mp h2
  obtain ⟨h2,h4⟩ := mem_filter.mp h2
  obtain ⟨h2,h5⟩ := mem_filter.mp h2
  exact ⟨h1,h2,h5.symm,h4,h3⟩

theorem by_anchor {α β : Type*} [DecidableEq β] (S : Finset α) (tag : α → β) (f : α → ℝ)
    {B C : ℝ} (hc : 0 ≤ C) (hb : ((S.image tag).card:ℝ) ≤ B)
    (h : ∀ i ∈ S, (∑ j ∈ S.filter (fun j => tag j = tag i), f j) ≤ C) :
    (∑ i ∈ S, f i) ≤ B*C := by
  rw [← sum_fiberwise_of_maps_to (show ∀ i ∈ S, tag i ∈ S.image tag from
    fun i hi => mem_image_of_mem _ hi)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hc)
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun t ht => ?_
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  exact h i hi

theorem second_card (S : Finset (Idx ι)) (σ : ι → Sample g e) (a : Sample g e)
    (h : ∀ k ∈ S, (σ k.2).s = a.s ∧ collinear a (σ k.2)) :
    (S.image (fun k => enc (σ k.2))).card ≤ 2*(a.u.val*a.c₀.natAbs).divisors.card := by
  let T := (a.u.val*a.c₀.natAbs).divisors
  let ψ := fun t : ℕ × Bool => (a.s.val/es e g,t.1,(a.u.val*a.c₀.natAbs)/t.1,t.2)
  have hh : S.image (fun k => enc (σ k.2)) ⊆ (T ×ˢ (univ : Finset Bool)).image ψ := by
    intro t ht
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    obtain ⟨hs,hc⟩ := h k hk
    unfold collinear at hc
    refine mem_image.mpr ⟨((σ k.2).u.val,decide (0 < (σ k.2).c₀)),mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hc.symm ▸ dvd_mul_right _ _,mul_ne_zero a.u.property.ne'
        (Int.natAbs_pos.mpr a.nonzero).ne'⟩,mem_univ _⟩,?_⟩
    simp only [ψ,enc,hs,hc]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    exact Nat.mul_div_cancel_left (σ k.2).c₀.natAbs (σ k.2).u.property
  refine (card_le_card hh).trans (card_image_le.trans ?_)
  rw [card_product,card_univ,Fintype.card_bool,mul_comm]
#print axioms inside
#print axioms by_anchor
#print axioms second_card

end PrimeGap37.PreFlat
end

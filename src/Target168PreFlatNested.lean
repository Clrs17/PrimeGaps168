import Target168PreFlatGroup
/-! Flat sector numerical multiplicity with the exact prefix maps. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreFlat
open PreRows PreHit PreRegular ExtW6
variable {g e N p : ℕ}
set_option maxHeartbeats 1600000

variable {ι : Type*}
def left (σ : ι → Sample g e) (k : Idx ι) := enc (σ k.1)
def right (σ : ι → Sample g e) (k : Idx ι) := enc (σ k.2)

theorem nested (I : Finset ι) (σ : ι → Sample g e) (F : Idx ι → ℝ)
    {V U C0 T R : ℝ} (hg : 0 < g) (he : 0 < e) (hv : 0 < V) (hu : 0 < U) (hc : 0 < C0)
    (ht : 0 ≤ T) (hr : 0 ≤ R) (hwin : ∀ i ∈ I, Window V U C0 (σ i))
    (hp : ∀ i ∈ I, (((σ i).u.val*(σ i).c₀.natAbs).divisors.card:ℝ) ≤ T)
    (h : ∀ l ∈ taken I σ, ∀ S : Finset (Idx ι), S ⊆ taken I σ →
      (∀ i ∈ S, left σ i = left σ l ∧ right σ i = right σ l) → (∑ k ∈ S, F k) ≤ R) :
    (∑ k ∈ taken I σ, F k) ≤ 16*V*U*C0*(2*T)*R := by
  have hE : (1:ℝ) ≤ es e g := by exact_mod_cast es_pos he g
  have h1 : (((taken I σ).image (left σ)).card:ℝ) ≤ 16*V*U*C0 := by
    have hs : (taken I σ).image (left σ) ⊆ I.image (fun i => enc (σ i)) := by
      intro t h'
      obtain ⟨k,hk,rfl⟩ := mem_image.mp h'
      exact mem_image_of_mem _ (inside hk).1
    refine (Nat.cast_le.mpr (card_le_card hs)).trans
      ((enc_card I σ hg he hv hu hc hwin).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (div_le_self hv.le hE) (by norm_num)) hu.le) hc.le
  rw [mul_assoc (16*V*U*C0)]
  refine by_anchor (taken I σ) (left σ) F (C:=2*T*R) (by positivity) h1 ?_
  intro k hk
  let S := (taken I σ).filter (fun i => left σ i = left σ k)
  have h2 : ((S.image (right σ)).card:ℝ) ≤ 2*T := by
    have hh : ∀ i ∈ S, (σ i.2).s = (σ k.1).s ∧ collinear (σ k.1) (σ i.2) := by
      intro i hi
      obtain ⟨hi,hl⟩ := mem_filter.mp hi
      obtain ⟨_,_,hs,_,hcol⟩ := inside hi
      obtain ⟨hs',hu',hc'⟩ := enc_eq (a:=σ i.1) (b:=σ k.1) hg hl
      have hss : (σ i.2).s = (σ i.1).s := Subtype.ext (congrArg Prod.fst hs.symm)
      refine ⟨hss.trans hs',?_⟩
      unfold collinear at hcol ⊢
      rwa [hu',hc'] at hcol
    have hcast := Nat.cast_le (α:=ℝ) |>.mpr (second_card S σ (σ k.1) hh)
    rw [Nat.cast_mul,Nat.cast_ofNat] at hcast
    exact hcast.trans (mul_le_mul_of_nonneg_left (hp _ (inside hk).1) (by norm_num))
  refine by_anchor S (right σ) F hr h2 ?_
  intro l hl
  obtain ⟨hl',hl''⟩ := mem_filter.mp hl
  refine h l hl' _ ((filter_subset _ _).trans (filter_subset _ _)) ?_
  intro i hi
  obtain ⟨h1',h2'⟩ := mem_filter.mp hi
  exact ⟨(mem_filter.mp h1').2.trans hl''.symm,h2'⟩
#print axioms nested

end PrimeGap37.PreFlat
end


import Target168PreHitGeometry
/-! Active tricolour keys. The free colour can be any of 0,1,2
and ranges over the whole coarse strong slab. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreHit
open PreUX PreThree SwitchStopping
open ExtP (labelProd)
open GateAuditCenter (Test)
open Helmert.Box (Owner)
set_option maxHeartbeats 1800000
variable {x n u d A R p c j₀ l₀ : ℕ} {T : Test} {i : Owner} {s : TriKey}
variable {j k l : Fin 3}

def head (x R : ℕ) (B Z : ℝ) (p c : ℕ) :=
  axis (frozenHead start Z B R p) R x c

theorem colour_order (f : Fin 3 → ℕ) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    f 0*f 1*f 2 = f j*f k*f l := by
  have h : ({j,k,l} : Finset (Fin 3)) = univ := by
    apply Finset.eq_univ_of_card
    simp [hjk,hjl,hkl]
  have hp := congrArg (fun S : Finset (Fin 3) => ∏ b ∈ S, f b) h
  simpa [hjk,hjl,hkl,Fin.prod_univ_three,mul_assoc] using hp.symm

theorem active_free (hl : ExtY.Legal T j₀ l₀) (hx : 168 ≤ x)
    (hx8 : (8:ℝ) ≤ (x:ℝ)^(0.05:ℝ)) (hA : 44 ≤ A) (hs : s ∈ activeTriples T i x A)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∀ u ∈ strongSlab A x (s.2 j),
    ∀ d ∈ parts x (height T) (1-2*height T) (tagJoint A x s k l) u,
      (x:ℝ)^(0.05:ℝ) ≤ ((u/d:ℕ):ℝ) := by
  obtain ⟨z,m,hz,he,_⟩ := occupied_witness (mem_filter.mp hs).2
  have hcore : z ∈ coreTags x A m s := mem_filter.mpr ⟨hz.2.2.1,he⟩
  obtain ⟨hp,hu,hprod,hm,h2,_,hb⟩ := active_geometry hl hx hA hs hz.1 hcore
  rw [colour_order z.2 hjk hjl hkl] at hprod
  rw [tagJoint_eq hcore k l]
  intro u ht d hd
  exact strong_free (by omega : 1 < x) (by omega : 4 ≤ A) (height_range hl).2 hx8 hp
    (hu k) (hu l) (core_strong h2 hcore j) (hm.trans_eq hprod.symm)
    (hb k) (hb l) ht hd

#print axioms colour_order
#print axioms active_free
end PrimeGap37.PreHit
end

import Target168PreHighAnchor
/-! The original modulus is counted exactly once at fixed Fourier
divisors and fixed band. The chosen reduced pair does not depend on
the remaining product frequency. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT PrePoisson
variable {X : ℕ} {H u s l m : ℝ} {Q : Finset ℕ+}

namespace Family
variable (G : Family X H u s l m Q) {x y z : FreeAxis}
  {t : Triple} {w : ℕ × ℕ}

theorem sum_active (f : ℕ → ℂ) :
    (∑ q ∈ G.active x y z t w, f q.val.val) =
      ∑ v ∈ G.ss (G.slice x y z t w), ∑ r ∈ G.rr (G.slice x y z t w) v, f (b t*v*r) := by
  let U := G.slice x y z t w
  let V := (G.ss U).sigma (G.rr U)
  let M := fun i : Σ _ : ℕ, ℕ => b t*i.1*i.2
  have hit : ∀ i ∈ V, ∃ p ∈ U, G.vr p = (i.1,i.2) ∧ p.1.val.val = M i := by
    rintro ⟨v,r⟩ hi
    obtain ⟨p,hp,he⟩ := mem_image.mp (mem_sigma.mp hi).2
    obtain ⟨hp,hv⟩ := mem_filter.mp hp
    exact ⟨p,hp,Prod.ext hv he,by rw [← G.modulus_of_point hp,hv,he]⟩
  have inj : Set.InjOn M V := by
    intro i hi j hj he
    obtain ⟨p,hp,hv,hq⟩ := hit i hi
    obtain ⟨p',hp',hv',hq'⟩ := hit j hj
    have hk : G.key p = G.key p' :=
      (mem_filter.mp (mem_filter.mp hp).1).2.trans (mem_filter.mp (mem_filter.mp hp').1).2.symm
    have hh := (G.unique_factor hk).mp
      (Subtype.ext (Subtype.ext (hq.trans (he.trans hq'.symm))))
    have h := hv.symm.trans (hh.trans hv')
    rcases i with ⟨v,r⟩
    rcases j with ⟨v',r'⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    rfl
  let N := fun q : Q => q.val.val
  have hj : Set.InjOn N ↑(G.active x y z t w) :=
    fun _ _ _ _ he => Subtype.ext (Subtype.ext he)
  have cover : (G.active x y z t w).image N = V.image M := by
    ext n
    constructor
    · intro h
      obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      exact mem_image.mpr ⟨⟨(G.vr p).1,(G.vr p).2⟩,mem_sigma.mpr
        ⟨mem_image_of_mem _ hp,mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,rfl⟩,rfl⟩⟩,
        G.modulus_of_point hp⟩
    intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨p,hp,_,he⟩ := hit i hi
    exact mem_image.mpr ⟨_, mem_image_of_mem Prod.fst hp,he⟩
  calc
    _ = ∑ n ∈ (G.active x y z t w).image N, f n := (sum_image hj).symm
    _ = ∑ i ∈ V, f (M i) := by rw [cover,sum_image inj]
    _ = _ := by rw [show V = (G.ss U).sigma (G.rr U) from rfl,sum_sigma]

#print axioms sum_active
end Family

end PrimeGap37.PreDiv
end

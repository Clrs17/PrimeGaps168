import Target168PreHighGroup
import Target168PreHighGrid
import Target168PreHighMin
/-! Each original modulus contributes to exactly one factor pair per
removed triple. The second square uses all such pairs in that cell. -/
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
def cell (p : Q × Fourier) := (halfBin (G.Z p.1).Q,halfBin (G.vr p).1)

theorem cell_mem (p : Q × Fourier) : G.cell p ∈ grid X := by
  have hd : (G.vr p).1 ∣ (G.Z p.1).Q := by
    rw [← G.factor p]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  exact factor_grid (G.cap p.1) hd (Nat.pos_of_ne_zero (G.Z p.1).squarefree.ne_zero)

def slice (x y z : FreeAxis) (t : Triple) (w : ℕ × ℕ) :=
  ((points X Q x y z).filter (fun p => G.key p = t)).filter (fun p => G.cell p = w)

def ss (U : Finset (Q × Fourier)) := U.image (fun p => (G.vr p).1)
def rr (U : Finset (Q × Fourier)) (v : ℕ) :=
  (U.filter fun p => (G.vr p).1 = v).image (fun p => (G.vr p).2)

theorem pair_of_slice {t : Triple} {w : ℕ × ℕ} {v r : ℕ}
    (hr : r ∈ G.rr (G.slice x y z t w) v) :
    ExistsLeg X H u s l m t v r ∧ b t*v*r ≤ X^2 ∧
      (halfBin (b t*v*r),halfBin v) = w := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
  obtain ⟨h,hv⟩ := mem_filter.mp hp
  obtain ⟨hk,hw⟩ := mem_filter.mp h
  have ht := (mem_filter.mp hk).2
  subst v
  subst t
  rw [G.factor]
  refine ⟨⟨G.Z p.1,G.sel p.1,p.2,G.baseX _,(G.factor p).symm,rfl,rfl,rfl,G.upper _⟩,
    G.cap _,hw⟩

theorem linked {t : Triple} {w : ℕ × ℕ} (h : (G.slice x y z t w).Nonempty) :
    Linked X H u s l m t (G.ss (G.slice x y z t w)) (G.rr (G.slice x y z t w)) := by
  refine ⟨h.image _,?_,fun _ _ _ hr => (G.pair_of_slice hr).1,
    fun _ _ _ hr => (G.pair_of_slice hr).2.1,?_⟩
  · intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact ⟨(G.vr p).2,mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,rfl⟩,rfl⟩⟩
  intro v _ r hr v' _ r' hr'
  have hf := (G.pair_of_slice hr').1.facts
  have he := (G.pair_of_slice hr).2.2.trans (G.pair_of_slice hr').2.2.symm
  exact ⟨halfBin_width hf.1 (Prod.mk.inj he).2,
    halfBin_width (Nat.mul_pos (Nat.mul_pos (b_pos _) hf.1) hf.2.1) (Prod.mk.inj he).1⟩

#print axioms cell_mem
#print axioms pair_of_slice
#print axioms linked
end Family

end PrimeGap37.PreDiv
end

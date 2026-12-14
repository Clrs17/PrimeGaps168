import Target168PreHighFibre
import Target168PreHighSum
/-! Exact order of the two finite sums prior to Fourier separation
in q/Q. The variable coprimality mask uses just q/b and |ℓ|. -/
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
  {t : Triple} {w : ℕ × ℕ} {p₀ : Q × Fourier}
def active (x y z : FreeAxis) (t : Triple) (w : ℕ × ℕ) :=
  (G.slice x y z t w).image Prod.fst

theorem common_mask (hp₀ : p₀ ∈ G.slice x y z t w) :
    G.slice x y z t w =
      ((G.active x y z t w) ×ˢ window X p₀.1.val x y z t).filter
        (fun p => (residualAbs t p.2).Coprime (p.1.val.val/b t)) := by
  ext ⟨q,h⟩
  rw [mem_filter,mem_product]
  constructor
  · intro hp
    have hq : q ∈ G.active x y z t w := mem_image_of_mem Prod.fst hp
    have he := (G.cell_fibre hp₀ hq h).mp hp
    exact ⟨⟨hq,he.1⟩,he.2⟩
  exact fun he => (G.cell_fibre hp₀ he.1.1 h).mpr ⟨he.1.2,he.2⟩

theorem before_transform (hp₀ : p₀ ∈ G.slice x y z t w)
    (a : ℕ) (ms : Finset ℕ+) (α : ℕ+ → ℂ) :
    G.piece a ms α x y z t w =
    ∑ h ∈ window X p₀.1.val x y z t, ∑ q ∈ G.active x y z t w,
      if (residualAbs t h).Coprime (q.val.val/b t) then
        phaseWeight q.val (trueClass q.val a ms α x y z (trunc X)) *
        fullMode q.val a ms α x y z h else 0 := by
  rw [piece,G.common_mask hp₀,sum_filter,sum_product,sum_comm]
  rfl

#print axioms common_mask
#print axioms before_transform
end Family

end PrimeGap37.PreDiv
end


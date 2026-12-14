import Target168PreHighMask
import Target168PreHighBand
/-! For every fixed removed triple and occupied cell, the *same*
initial box is used for every modulus in the cell. The remaining
coprimality test depends only on |ℓ| and the reduced modulus. -/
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

def window (X : ℕ) (q : ℕ+) (x y z : FreeAxis) (t : Triple) :=
  (modes X q x y z).filter fun h => divides t h ∧ (residualAbs t h).Coprime (b t)

theorem cell_fibre (hp₀ : p₀ ∈ G.slice x y z t w)
    {q : Q} (hq : q ∈ (G.slice x y z t w).image Prod.fst) (h : Fourier) :
    (q,h) ∈ G.slice x y z t w ↔ h ∈ window X p₀.1.val x y z t ∧
      (residualAbs t h).Coprime (q.val.val / b t) := by
  obtain ⟨⟨q',f⟩,hf,hf'⟩ := mem_image.mp hq
  change q' = q at hf'
  subst q'
  have hfkey : G.key (q,f) = t := (mem_filter.mp (mem_filter.mp hf).1).2
  have hfcell : G.cell (q,f) = w := (mem_filter.mp hf).2
  have hs : (q,h) ∈ points X Q x y z ↔ h ∈ modes X p₀.1.val x y z := by
    rw [mem_points,mem_modes]
    exact G.same_scale hf hp₀ h
  have hd : b t ∣ q.val.val := by
    rw [← hfkey,← G.orig]
    exact f.b_dvd (G.Z q)
  have he : G.key (q,h) = t ↔ divides t h ∧ (residualAbs t h).Coprime q.val.val := by
    rw [← hfkey,← G.orig]
    exact exact_mask (G.Z q) h f
  have hu : (residualAbs t h).Coprime (b t*(q.val.val/b t)) ↔
      (residualAbs t h).Coprime (b t) ∧ (residualAbs t h).Coprime (q.val.val/b t) :=
    Nat.coprime_mul_iff_right
  rw [Nat.mul_div_cancel' hd] at hu
  rw [hu] at he
  rw [slice,mem_filter,mem_filter,window,mem_filter,hs]
  constructor
  · rintro ⟨⟨hx,hk⟩,_⟩
    obtain ⟨hm,hb,hr⟩ := he.mp hk
    exact ⟨⟨hx,hm,hb⟩,hr⟩
  rintro ⟨⟨hx,hm,hb⟩,hr⟩
  have hk := he.mpr ⟨hm,hb,hr⟩
  have hv := (G.unique_factor (hk.trans hfkey.symm)).mp rfl
  refine ⟨⟨hx,hk⟩,?_⟩
  rw [← hfcell,cell,cell,hv]

#print axioms cell_fibre
end Family

end PrimeGap37.PreDiv
end


import Target168PreHighSupport
/-! The actual three integral nonzero coordinates of trueClass as a
single finite set. No absolute values have been taken. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open PrePoisson RoughInitial ExtV
variable {q : ℕ+} {X : ℕ} {x y z : FreeAxis}

def freqSet (X : ℕ) (q : ℕ+) (x y z : FreeAxis) : Finset (ℤ × ℤ × ℤ) :=
  freqBox (x.len q (trunc X)) ×ˢ freqBox (y.len q (trunc X)) ×ˢ freqBox (z.len q (trunc X))

def signedPoint (p : freqSet X q x y z) : Fourier where
  h₁ := p.val.1
  h₂ := p.val.2.1
  h₃ := p.val.2.2
  nz₁ := (ExtH.mem_freqBox.mp (mem_product.mp p.property).1).1
  nz₂ := (ExtH.mem_freqBox.mp (mem_product.mp (mem_product.mp p.property).2).1).1
  nz₃ := (ExtH.mem_freqBox.mp (mem_product.mp (mem_product.mp p.property).2).2).1

def modes (X : ℕ) (q : ℕ+) (x y z : FreeAxis) :=
  (freqSet X q x y z).attach.image (fun p => signedPoint p)

theorem mem_modes {h : Fourier} :
    h ∈ modes X q x y z ↔ supportedAt X q x y z h := by
  constructor
  · intro ha
    obtain ⟨p,_,rfl⟩ := mem_image.mp ha
    exact ⟨(mem_product.mp p.property).1,mem_product.mp (mem_product.mp p.property).2⟩
  · intro ha
    exact mem_image.mpr ⟨⟨(h.h₁,h.h₂,h.h₃),mem_product.mpr ⟨ha.1,mem_product.mpr ha.2⟩⟩,
      mem_attach _ _,rfl⟩

theorem mode_sum (F : ℤ → ℤ → ℤ → ℂ) :
    (∑ h ∈ modes X q x y z, F h.h₁ h.h₂ h.h₃) =
    ∑ a ∈ freqBox (x.len q (trunc X)), ∑ c ∈ freqBox (y.len q (trunc X)),
      ∑ d ∈ freqBox (z.len q (trunc X)), F a c d := by
  have hi : Function.Injective (@signedPoint q X x y z) := by
    intro p p' he
    exact Subtype.ext (congrArg (fun h : Fourier => (h.h₁,h.h₂,h.h₃)) he)
  rw [modes,sum_image hi.injOn]
  change (∑ p ∈ (freqSet X q x y z).attach, F p.val.1 p.val.2.1 p.val.2.2) = _
  rw [sum_attach (freqSet X q x y z) (fun p => F p.1 p.2.1 p.2.2),freqSet,sum_product]
  exact sum_congr rfl fun _ _ => sum_product _ _ _

#print axioms mem_modes
#print axioms mode_sum

end PrimeGap37.PreDiv
end


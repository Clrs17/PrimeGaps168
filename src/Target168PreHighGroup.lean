import Target168PreHighFrame
import Target168PreHighAxes
/-! Original q and ordered frequency, both retained as indices. The
factorisation is selected only as a function of the original modulus. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT PrePoisson
variable {X : ℕ} {H u s l m : ℝ} {Q : Finset ℕ+}

structure Family (X : ℕ) (H u s l m : ℝ) (Q : Finset ℕ+) where
  Z : Q → Physical
  sel : ∀ q, SixthSelection (Z q) H u s l m (lossD H l)
  baseX : ∀ q, (Z q).x = X
  orig : ∀ q, (Z q).Q = q.val.val
  cap : ∀ q, (Z q).Q ≤ X^2
  upper : ∀ q, (Z q).q ≤ l+0.000004

namespace Family
variable (G : Family X H u s l m Q)

def points (X : ℕ) (Q : Finset ℕ+) (x y z : FreeAxis) : Finset (Q × Fourier) :=
  Q.attach.biUnion fun q => ({q} : Finset Q) ×ˢ modes X q.val x y z

theorem mem_points {x y z : FreeAxis} {p : Q × Fourier} :
    p ∈ points X Q x y z ↔ supportedAt X p.1.val x y z p.2 := by
  constructor
  · intro hp
    obtain ⟨q,_,h⟩ := mem_biUnion.mp hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    have he : p.1 = q := mem_singleton.mp h₁
    rw [he]
    exact mem_modes.mp h₂
  exact fun h => mem_biUnion.mpr ⟨p.1,mem_attach _ _,
    mem_product.mpr ⟨mem_singleton_self _,mem_modes.mpr h⟩⟩

def key (p : Q × Fourier) := triple (G.Z p.1) p.2
def keys (x y z : FreeAxis) := (points X Q x y z).image G.key
def vr (p : Q × Fourier) := (Leg.V (G.sel p.1) p.2,Leg.R (G.sel p.1) p.2)

theorem factor (p : Q × Fourier) :
    b (G.key p) * (G.vr p).1 * (G.vr p).2 = (G.Z p.1).Q :=
  Leg.first_product (G.sel p.1) p.2

theorem unique_factor {p p' : Q × Fourier} (he : G.key p = G.key p') :
    p.1 = p'.1 ↔ G.vr p = G.vr p' := by
  constructor
  · rcases p with ⟨q,h⟩
    rcases p' with ⟨q',h'⟩
    intro hq
    change q = q' at hq
    subst q'
    have ha := same_choice (G.sel q) (h:=h) (h':=h') he
    exact Prod.ext ha.1 ha.2
  intro hv
  apply Subtype.ext
  apply Subtype.ext
  change p.1.val.val = p'.1.val.val
  rw [← G.orig,← G.orig,← G.factor p,← G.factor p',he,hv]

theorem keys_paid {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ {H u s l m : ℝ} {Q : Finset ℕ+}
    (G : Family X H u s l m Q) (x y z : FreeAxis),
    1 ≤ x.N → 1 ≤ y.N → 1 ≤ z.N →
    (∑ t ∈ G.keys x y z, fee t) ≤ (X:ℝ)^ε := by
  filter_upwards [supported_sum he] with X h
  intro H u s l m Q G x y z hx hy hz
  apply h x y z _ hx hy hz
  intro t ht
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
  exact ⟨G.Z p.1,p.2,p.1.val,G.orig _,(G.orig p.1) ▸ G.cap p.1,mem_points.mp hp,rfl⟩

#print axioms mem_points
#print axioms factor
#print axioms unique_factor
#print axioms keys_paid
end Family

end PrimeGap37.PreDiv
end

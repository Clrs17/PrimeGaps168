import Target168PreHighCut
/-! Qref is an observed full modulus. The product cutoff is uniform
at that minimum, even if the s-minimum occurs on a different leg. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT PrePoisson
variable {X : ℕ} {H u s l m : ℝ} {Q : Finset ℕ+}

open PreMoving
namespace Family
variable (G : Family X H u s l m Q) {x y z : FreeAxis}
  {t : Triple} {w : ℕ × ℕ} {Z : Physical}

theorem modulus_of_point {p : Q × Fourier} (hp : p ∈ G.slice x y z t w) :
    b t*(G.vr p).1*(G.vr p).2 = p.1.val.val := by
  have ht := (mem_filter.mp (mem_filter.mp hp).1).2
  rw [← ht,G.factor,G.orig]

theorem observed (h : Minimum Z t (G.ss (G.slice x y z t w)) (G.rr (G.slice x y z t w))) :
    ∃ p ∈ G.slice x y z t w, p.1.val.val = Z.Q := by
  obtain ⟨v,_,r,hr,he⟩ := h.occurs
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
  obtain ⟨hp,hv⟩ := mem_filter.mp hp
  exact ⟨p,hp,by rw [he,← hv,G.modulus_of_point hp]⟩

theorem active_units {a : ℕ} (ha : ∀ q ∈ Q, a.Coprime q.val)
    {v r : ℕ} (hr : r ∈ G.rr (G.slice x y z t w) v) : a.Coprime (b t*v*r) := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
  obtain ⟨hp,hv⟩ := mem_filter.mp hp
  rw [← hv,G.modulus_of_point hp]
  exact ha p.1.val p.1.property

theorem common_cut (h : Minimum Z t (G.ss (G.slice x y z t w)) (G.rr (G.slice x y z t w)))
    (hx : Z.x = X) {C : ℝ} (hc : 0 < C)
    (hn : (X:ℝ) ≤ C*(X:ℝ)^m*(x.N*y.N*z.N)) :
    ∃ p ∈ G.slice x y z t w, p.1.val.val = Z.Q ∧
      ∀ f ∈ window X p.1.val x y z t, ell t f ∈ ExtH.freqBox (C*commonHb Z m t) := by
  obtain ⟨p,hp,hq⟩ := G.observed h
  refine ⟨p,hp,hq,?_⟩
  rw [← hx] at hn ⊢
  exact fun _ hf => ell_length Z hq hc hn hf

#print axioms modulus_of_point
#print axioms observed
#print axioms active_units
#print axioms common_cut
end Family

end PrimeGap37.PreDiv
end


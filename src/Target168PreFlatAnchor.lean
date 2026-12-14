import Target168PreFlatLeg
import Target168PreLine
/-! A pair in a fixed prefix fibre differs from its anchors only
through the two varying coordinates v,v'. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreFlat
open PreRows PreHit PreRegular ExtW6
variable {g e N p : ℕ}
set_option maxHeartbeats 1600000

theorem same_entry (a b : Sample g e) (hg : 0 < g) (h : enc a = enc b)
    (J : Roots) (v : ℤ) (n : ℕ) : stretched a J v n = stretched b J v n := by
  obtain ⟨hs,hu,hc⟩ := enc_eq hg h
  simp only [stretched,front,entry,leading,modulus,PreRegular.f,hs,hu,hc]
  rfl

theorem leg_key (m : Fin N → ℕ) (a b : Sample g e) (J : Roots) (ρ : UnitAt (modulus a))
    (hl : leg a (modulus a) J ρ) (hg : 0 < g) (h : enc a = enc b) :
    X m a ρ = stretched b J a.v.val ∘ m := by
  rw [← at_sample m a J ρ hl]
  exact funext fun i => same_entry a b hg h J _ _

theorem in_line (a b x y : Sample g e) (hg : 0 < g) (he : 0 < e)
    (hx : enc x = enc a) (hy : enc y = enc b) (hs : group x = group y) :
    (A b a : ℤ)*x.v.val - (A a b : ℤ)*y.v.val = ((a.s.val*g:ℕ):ℤ)*z x y := by
  obtain ⟨hs',hu,_⟩ := enc_eq hg hx
  obtain ⟨_,hv,_⟩ := enc_eq hg hy
  have h := (det_z x y hg he hs).symm
  simp only [num,A,gamma,hs',hu,hv] at h
  exact h

def along (a b : Sample g e) (J : Roots) (m : Fin N → ℕ) (r s : ℤ) :=
  PreHit.pair (stretched a J r ∘ m) (stretched b J s ∘ m)

theorem extend (a b : Sample g e) (J : Roots) (m : Fin N → ℕ)
    (S : Finset (ℕ × ℕ)) (r s : ℕ)
    (hs : ∀ p ∈ S, p.1 ≤ 4*a.u.val ∧
      (A b a:ℤ)*p.1 - (A a b:ℤ)*p.2 = (A b a:ℤ)*r - (A a b:ℤ)*s) :
    (∑ p ∈ S, along a b J m p.1 p.2) ≤ 5 * ∑ j ∈ range (gamma a b),
      along a b J m ((r%A a b:ℕ) + (A a b:ℤ)*j)
        (((s:ℤ) - (A b a:ℤ)*(r/A a b:ℕ)) + (A b a:ℤ)*j) := by
  have ha : 0 < A a b := Nat.pos_of_mul_pos_left (by rw [gam_A]; exact a.u.property :
    0 < gamma a b * A a b)
  apply line_extend (gam_pos a b) ha (A_cop a b) S r s (along a b J m) (fun i j => sq_nonneg _)
  · intro i j k
    rw [gam_A,gam_A']
    have h (x : Sample g e) (t : ℤ) :
        stretched x J (t+x.u.val*(k:ℤ)) = stretched x J t :=
      funext fun n => stretched_period x J t n k
    rw [along,h,h]
    rfl
  · rwa [gam_A]
#print axioms same_entry
#print axioms leg_key
#print axioms in_line
#print axioms extend

end PrimeGap37.PreFlat
end

import Target168PreRowsLabels
/-! 182 companion (12.9), lines 645–649. After factoring √u√v, the
entire right leg has conjugation and transformed frequency −c. -/
noncomputable section
open Finset
namespace PrimeGap37.PreMoving
open PreRows PreTV PreRegular PreShared PreHit
variable {N e g : ℕ}
set_option maxHeartbeats 2500000

def shortLeg (a : Sample g e) (b : ℕ) (j : Coherent) (α : ℕ → ℂ) (m : ℕ) : ℂ :=
  (if Nat.Coprime m (b*(a.s.val*g)) then α m else 0) *
    PreFlat.stretched a j a.v.val m

def both (a : Sample g e) (b : ℕ) (j : Coherent) (α : ℕ → ℂ) (f : Fin N → ℕ) : ℂ :=
  ∑ i, ∑ k, shortLeg a b j α (f i) * star (shortLeg (reverse a) b j α (f k)) *
    (if Nat.Coprime (f i) (a.s.val*g) ∧ Nat.Coprime (f k) (a.s.val*g) then
      ∏ p ∈ (a.s.val*g).primeFactors, original a j (f i) (f k) p
    else 0)

theorem transformed_abs {ι : Type*} (G : ℕ+) (b : ℕ)
    (σ : ι → Sample G.val e) (ρ : ∀ i, UnitAt (modulus (σ i)))
    (τ : ∀ i, UnitAt (modulus (reverse (σ i)))) (j : Coherent) (α : ℕ → ℂ) (f : Fin N → ℕ)
    (he : 0 < e) (i : ι)
    (h : leg (σ i) (modulus (σ i)) j (ρ i))
    (h' : leg (reverse (σ i)) (modulus (reverse (σ i))) j (τ i)) :
    ‖ExtVRows.rowInner (sharedL G e j f (group (σ i)))
      (first b G.val α f σ ρ i) (second b α f σ τ i)‖ =
      ‖both (σ i) b j α f‖ := by
  rw [raw_abs G (σ i) he]
  have hx : first b G.val α f σ ρ i = fun k => shortLeg (σ i) b j α (f k) := by
    unfold first scaleX vector
    rw [← PreFlat.at_sample f (σ i) j (ρ i) h]
    rfl
  have hy : second b α f σ τ i = fun k => shortLeg (reverse (σ i)) b j α (f k) := by
    unfold second scaleX vector
    simp only [Function.comp_apply]
    rw [← PreFlat.at_sample f (reverse (σ i)) j (τ i) h']
    rfl
  rw [hx,hy]
  rfl

theorem reversed_frequency (a : Sample g e) :
    (e:ℤ)*(reverse a).c₀ = -((e:ℤ)*a.c₀) := by simp only [reverse,mul_neg]

end PrimeGap37.PreMoving
end

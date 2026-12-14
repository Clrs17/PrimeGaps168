import Target168PreHighRemoved
/-! The original phase, exact short coefficients and original
squarefree CRT data before separation of the three smooth factors. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT PrePoisson
variable {X : ℕ} {H u s l m : ℝ} {Q : Finset ℕ+}

open RoughInitial ExtV PreSecond
namespace Family
variable (G : Family X H u s l m Q) {x y z : FreeAxis}
  {t : Triple} {w : ℕ × ℕ} {a : ℕ} {p₀ : Q × Fourier}

def original (X a : ℕ) (ms : Finset ℕ+) (α : ℕ+ → ℂ)
    (x y z : FreeAxis) (n : ℕ) : ℂ :=
  if h : 0 < n then phaseWeight ⟨n,h⟩ (trueClass ⟨n,h⟩ a ms α x y z (trunc X)) else 0

theorem original_pos (X a : ℕ) (ms : Finset ℕ+) (α : ℕ+ → ℂ)
    (x y z : FreeAxis) (n : ℕ+) :
    original X a ms α x y z n.val = phaseWeight n (trueClass n a ms α x y z (trunc X)) := by
  unfold original
  split
  · rfl
  next h => exact (h n.property).elim

def signedLine (t : Triple) (a : ℕ) (ms : Finset ℕ+) (α : ℕ+ → ℂ)
    (h : Fourier) (n : ℕ) : ℂ :=
  if (ell t h).natAbs.Coprime (n/b t) then
    ∑ m ∈ labels ms, if m.Coprime n then
      coeff α m * kl t a (n/b t) m (ell t h) else 0
  else 0

theorem forward {ρ : Triple → ℂ} (hρ : Removed ρ) (ha : ∀ q ∈ Q, a.Coprime q.val)
    (hp₀ : p₀ ∈ G.slice x y z t w) (ms : Finset ℕ+) (α : ℕ+ → ℂ) :
    G.piece a ms α x y z t w = ρ t *
    ∑ h ∈ window X p₀.1.val x y z t,
      ∑ v ∈ G.ss (G.slice x y z t w), ∑ r ∈ G.rr (G.slice x y z t w) v,
        scalar x y z h (b t*v*r) * (original X a ms α x y z (b t*v*r) *
          line t a (labels ms) (coeff α) r v (ell t h)) := by
  rw [G.before_transform hp₀,mul_sum]
  refine sum_congr rfl fun h hh => ?_
  let f := fun n => scalar x y z h n * (original X a ms α x y z n * signedLine t a ms α h n)
  trans ρ t * ∑ q ∈ G.active x y z t w, f q.val.val
  · rw [mul_sum]
    refine sum_congr rfl fun q hq => ?_
    dsimp only [f,signedLine]
    rw [ell_abs (mem_filter.mp hh).2.1]
    by_cases hc : (residualAbs t h).Coprime (q.val.val/b t)
    · rw [ite_eq_left hc,ite_eq_left hc,original_pos]
      have hp := (G.cell_fibre hp₀ hq h).mpr ⟨hh,hc⟩
      have hk : triple (G.Z q) h = t := (mem_filter.mp (mem_filter.mp hp).1).2
      have hs : Squarefree q.val.val := (G.orig q) ▸ (G.Z q).squarefree
      have h₁ : h.b₁ (G.Z q) = t.1.val := congrArg (fun i : Triple => i.1.val) hk
      have h₂ : h.b₂ (G.Z q) = t.2.1.val := congrArg (fun i : Triple => i.2.1.val) hk
      have h₃ : h.b₃ (G.Z q) = t.2.2.val := congrArg (fun i : Triple => i.2.2.val) hk
      simp only [Fourier.b₁,Fourier.b₂,Fourier.b₃,G.orig] at h₁ h₂ h₃
      rw [mode_reduce hρ hs h₁ h₂ h₃ (ha _ q.property)]
      ring
    simp [hc]
  rw [G.sum_active f]
  congr 1
  refine sum_congr rfl fun v _ => sum_congr rfl fun r _ => ?_
  dsimp only [f,signedLine,line]
  rw [mul_assoc (b t),Nat.mul_div_cancel_left _ (b_pos t)]

#print axioms original_pos
#print axioms forward
end Family

end PrimeGap37.PreDiv
end

import Target168PreRowsFormula
/-! Apply the source identity only at unit short labels. Invalid labels
are zeroed by the original q mask, and c=0 is removed exactly once. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreSecond
open PreDiv PreShared PreMoving PreCenter
set_option maxHeartbeats 3200000

variable {X a v : ℕ} {H u s l M : ℝ} {t : Triple} {S : Finset ℕ} {R : ℕ → Finset ℕ}
    {r : ℕ × ℕ} {ψ : ℤ → ℝ} {φ : ℝ → ℂ}

theorem weight_modes (F : Linked X H u s l M t S R)
    (ha : ∀ v ∈ S, ∀ r ∈ R v, Nat.Coprime a (b t*v*r))
    (hv : v ∈ S) (hr : r ∈ R v ×ˢ R v) (p : ℕ × ℕ)
    (β : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (hP : Poisson t a ψ φ) :
    HasSum (fun c => weight t v r p β α * mode t a v r p φ c)
      (weight t v r p β α * physical t a v r p ψ) := by
  by_cases hx : p.1.Coprime (b t*v*r.1)
  · by_cases hy : p.2.Coprime (b t*v*r.2)
    · obtain ⟨hcop,hz⟩ := actual_pair F ha hv hr hx hy
      exact (hP v r p hcop hz).mul_left _
    simp only [weight,masked,ite_eq_right hy,star_zero,mul_zero,zero_mul]
    exact hasSum_zero
  simp only [weight,masked,ite_eq_right hx,zero_mul,mul_zero]
  exact hasSum_zero

theorem masked_eq (t : Triple) (v g u m : ℕ) (β : ℕ → ℕ → ℂ) (α : ℕ → ℂ) :
    legWeight (b t) g u v m β α = masked t v (g*u) m β α := by
  rw [legWeight,masked,show b t*(g*u)*v = b t*v*(g*u) by ring]

theorem center_eq (t : Triple) (a v : ℕ) (r p : ℕ × ℕ)
    (β : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (φ : ℝ → ℂ) :
    weight t v r p β α * mode t a v r p φ 0 =
      origin a (P t) (b t) (common r) (reduce r).1 (reduce r).2 v p.1 p.2 β α (φ 0) := by
  have h₁ : common r*(reduce r).1 = r.1 := congrArg Prod.fst (PreCenter.recover r)
  have h₂ : common r*(reduce r).2 = r.2 := congrArg Prod.snd (PreCenter.recover r)
  rw [origin,masked_eq,masked_eq,h₁,h₂,weight]
  simp only [mode,Int.cast_zero,zero_div,fourierG,ite_true,Complex.ofReal_mul,Complex.ofReal_natCast]
  ring

def pairValue (t : Triple) (a v : ℕ) (r : ℕ × ℕ)
    (I : Finset ℕ) (β : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (ψ : ℤ → ℝ) (φ : ℝ → ℂ) :=
  (∑ p ∈ I ×ˢ I, weight t v r p β α * physical t a v r p ψ) -
  (∑ p ∈ I ×ˢ I, origin a (P t) (b t) (common r) (reduce r).1 (reduce r).2 v p.1 p.2 β α (φ 0))

theorem pair_modes (F : Linked X H u s l M t S R)
    (ha : ∀ v ∈ S, ∀ r ∈ R v, Nat.Coprime a (b t*v*r))
    (hv : v ∈ S) (hr : r ∈ R v ×ˢ R v) (I : Finset ℕ)
    (β : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (hP : Poisson t a ψ φ) :
    HasSum (fun c : ℤ => if c = 0 then 0 else
      ∑ p ∈ I ×ˢ I, weight t v r p β α * mode t a v r p φ c)
      (pairValue t a v r I β α ψ φ) := by
  have h := hasSum_sum (s:= I ×ˢ I) (fun p _ => weight_modes F ha hv hr p β α hP)
  have he := hasSum_ite_sub_hasSum h 0
  simp_rw [center_eq] at he
  exact he

end PrimeGap37.PreSecond
end

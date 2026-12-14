import Target168PreHighLabels
/-! 182 companion, (square) at 607–612. v denotes the shared s.
The actual labelled support and the original integer masks are retained. -/
noncomputable section
open Finset
namespace PrimeGap37.PreSecond
open PreDiv PreShared
set_option maxHeartbeats 2100000

def kl (t : Triple) (a q m : ℕ) (ℓ : ℤ) : ℂ :=
  if h : 0 < q then
    letI : NeZero q := ⟨h.ne'⟩
    RoughInitial.trace3 ZMod.stdAddChar
      (atUnit q (a*P t) * atUnit q (ℓ:ZMod q).val / (atUnit q (b t)^3 * atUnit q m))
  else 0

def line (t : Triple) (a : ℕ) (I : Finset ℕ) (α : ℕ → ℂ) (r v : ℕ) (ℓ : ℤ) :=
  if ℓ.natAbs.Coprime (v*r) then
    ∑ m ∈ I, if m.Coprime (b t*v*r) then α m * kl t a (v*r) m ℓ else 0
  else 0

def T2 (t : Triple) (a : ℕ) (S : Finset ℕ) (R : ℕ → Finset ℕ)
    (I : Finset ℕ) (α : ℕ → ℂ) (β : ℕ → ℕ → ℂ) (ψ : ℤ → ℝ) : ℝ :=
  ∑ v ∈ S, (v:ℝ) * ∑' ℓ : ℤ, ψ ℓ * ‖∑ r ∈ R v, β r v * line t a I α r v ℓ‖^2

theorem T2_nonneg (t : Triple) (a : ℕ) (S : Finset ℕ) (R : ℕ → Finset ℕ)
    (I : Finset ℕ) (α : ℕ → ℂ) (β : ℕ → ℕ → ℂ) (ψ : ℤ → ℝ) (h : ∀ ℓ, 0 ≤ ψ ℓ) :
    0 ≤ T2 t a S R I α β ψ :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
    (tsum_nonneg fun ℓ => mul_nonneg (h ℓ) (sq_nonneg _))

end PrimeGap37.PreSecond
end

import Target168PreRowsObserve
/-! The original X after removing the common diagonal, rows §2, lines 28–34.
The denominator u/f, fixed unit label, short argument, Ramanujan sign and
the individual f-mask are kept before any expansion. -/
noncomputable section
namespace PrimeGap37.PreRegular
open PreRows
variable {g e N : ℕ}

theorem f_pos (a : Sample g e) : 0 < f a := Nat.gcd_pos_of_pos_left _ a.u.property

def modulus (a : Sample g e) : ℕ+ :=
  ⟨a.u.val / f a, Nat.div_pos (Nat.le_of_dvd a.u.property
    (show f a ∣ a.u.val from Nat.gcd_dvd_left _ _)) (f_pos a)⟩

def scalar (F : ℕ) : ℂ :=
  (-1:ℂ)^F.primeFactors.card * ((F:ℝ)^(-(3:ℝ)/2) : ℝ)

def bare (m : Fin N → ℕ) (F : ℕ) (n : ℕ+) (ρ : UnitAt n) (i : Fin N) : ℂ :=
  scalar F * (if Nat.Coprime (m i) F then column n ρ (m i) else 0)

def X (m : Fin N → ℕ) (a : Sample g e) (ρ : UnitAt (modulus a)) :=
  bare m (f a) (modulus a) ρ

theorem f_modulus (a : Sample g e) : f a * (modulus a).val = a.u.val :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

theorem scalar_norm (F : ℕ) : ‖scalar F‖^2 = 1 / (F:ℝ)^3 := by
  rw [scalar,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    Complex.norm_real,Real.norm_eq_abs, sq_abs,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  rw [show -(3:ℝ)/2*(2:ℕ) = -3 by norm_num,Real.rpow_neg (Nat.cast_nonneg _),
    Real.rpow_ofNat,one_div]
end PrimeGap37.PreRegular
end


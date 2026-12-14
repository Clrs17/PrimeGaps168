import Target168PreRowsH
/-! Song--Yue 80:1632–1638. Exact arithmetic after removal of r₀. -/
noncomputable section
namespace PrimeGap37.PreRegular
open PreRows
open PreHit (gamma A gam_A gam_A' A_cop)
variable {g e : ℕ}
set_option maxHeartbeats 1500000

def ac (a b : Sample g e) := coeff a b / r a b
def ar (a b : Sample g e) := A a b / r b a
def hr (a b : Sample g e) := h a b / (r0 a b : ℤ)
def denom (a b : Sample g e) := ac a b * ac b a
def direct (a b : Sample g e) := hr a b * PreHit.z a b

theorem coeff_pos (a b : Sample g e) : 0 < coeff a b :=
  Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr a.nonzero)
    (Nat.gcd_dvd_left _ _)) (t_pos a b)

theorem r_pos (a b : Sample g e) : 0 < r a b := Nat.gcd_pos_of_pos_left _ (coeff_pos a b)

theorem r0_pos (a b : Sample g e) : 0 < r0 a b := Nat.mul_pos (r_pos a b) (r_pos b a)

theorem ac_pos (a b : Sample g e) : 0 < ac a b :=
  Nat.div_pos (Nat.le_of_dvd (coeff_pos a b) (Nat.gcd_dvd_left _ _)) (r_pos a b)

theorem denom_pos (a b : Sample g e) : 0 < denom a b := Nat.mul_pos (ac_pos a b) (ac_pos b a)

theorem r_ac (a b : Sample g e) : r a b * ac a b = coeff a b :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

theorem r_ar (a b : Sample g e) : r b a * ar a b = A a b :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)

theorem r0_denom (a b : Sample g e) : r0 a b * denom a b = coeff a b * coeff b a := by
  rw [r0,denom,mul_mul_mul_comm,r_ac,r_ac]

theorem r0_hr (a b : Sample g e) (hg : 0 < g) (he : 0 < e)
    (hs : group a = group b) (hsign : sameSign a b) :
    (r0 a b:ℤ) * hr a b = h a b := by
  apply Int.mul_ediv_cancel_of_dvd
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact r0_div_h a b hg he hs hsign

theorem hr_eq (a b : Sample g e) (hg : 0 < g) (he : 0 < e)
    (hs : group a = group b) (hsign : sameSign a b) :
    (a.s.val*g/e : ℕ) * hr a b =
    ((ac a b * ar a b : ℕ) : ℤ) - ((ac b a * ar b a : ℕ) : ℤ) := by
  apply mul_left_cancel₀ (show (r0 a b:ℤ) ≠ 0 by exact_mod_cast (r0_pos a b).ne')
  rw [mul_left_comm,r0_hr a b hg he hs hsign,det_h a b hg he hs hsign,mul_sub,
    ← Nat.cast_mul,← Nat.cast_mul,r0,mul_mul_mul_comm (r a b) (r b a) (ac a b),
    r_ac,r_ar,mul_comm (r a b),mul_mul_mul_comm (r b a) (r a b) (ac b a),
    r_ac,r_ar,numerator]

private theorem cop_sub {x y d : ℕ} (hx : d ∣ x) (hy : Nat.Coprime d y) :
    Nat.Coprime ((x:ℤ) - y).natAbs d := by
  apply Nat.coprime_iff_isRelPrime.mpr
  intro k hk hkd
  apply Nat.coprime_iff_isRelPrime.mp hy hkd
  apply Int.natCast_dvd_natCast.mp
  have hkx := Int.natCast_dvd_natCast.mpr (hkd.trans hx)
  have hk' : (k:ℤ) ∣ (x:ℤ) - y := by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact hk
  simpa using dvd_sub hkx hk'

theorem ac_cop (a b : Sample g e) :
    Nat.Coprime (ac a b) (ac b a * ar b a) := by
  have h1 : Nat.Coprime (ac a b) (ac b a) :=
    ((coeff_cop a b).coprime_dvd_left (r_ac a b ▸ dvd_mul_left _ _)).coprime_dvd_right
      (r_ac b a ▸ dvd_mul_left _ _)
  have h2 : Nat.Coprime (ac a b) (ar b a) := Nat.coprime_div_gcd_div_gcd (r_pos a b)
  exact h1.mul_right h2

theorem hr_cop (a b : Sample g e) (hg : 0 < g) (he : 0 < e)
    (hs : group a = group b) (hsign : sameSign a b) :
    Nat.Coprime (hr a b).natAbs (denom a b) := by
  have hl := cop_sub (dvd_mul_right _ (ar a b)) (ac_cop a b)
  have hr' := cop_sub (dvd_mul_right _ (ar b a)) (ac_cop b a)
  rw [← Int.natAbs_neg,neg_sub] at hr'
  have hh := hl.mul_right hr'
  rw [← hr_eq a b hg he hs hsign,Int.natAbs_mul] at hh
  exact hh.coprime_dvd_left (dvd_mul_left _ _)

theorem direct_gcd (a b : Sample g e) (hg : 0 < g) (he : 0 < e)
    (hs : group a = group b) (hsign : sameSign a b) :
    Nat.gcd (direct a b).natAbs (denom a b) = Nat.gcd (PreHit.z a b).natAbs (denom a b) := by
  rw [direct,Int.natAbs_mul,(hr_cop a b hg he hs hsign).gcd_mul_left_cancel]

end PrimeGap37.PreRegular
end


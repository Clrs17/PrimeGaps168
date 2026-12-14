import Target168PreRowsReduced
/-! The exact d/r₀ | ff' estimate of Song--Yue 80:1632. -/
noncomputable section
namespace PrimeGap37.PreRegular
open PreRows
open PreHit (gamma A gam_A gam_A' A_cop)
variable {g e : ℕ}
set_option maxHeartbeats 1500000

def f (a : Sample g e) := Nat.gcd a.u.val (e*a.c₀.natAbs)
def D (a b : Sample g e) := Nat.gcd (A a b * A b a) (t a b * (coeff a b * coeff b a))
def q (a b : Sample g e) := A a b * A b a / D a b

theorem D_factor (a b : Sample g e) :
    D a b = r0 a b * Nat.gcd (ar a b * ar b a) (t a b * denom a b) := by
  rw [← Nat.gcd_mul_left,mul_left_comm (r0 a b) (t a b),r0_denom,
    show r0 a b = r b a * r a b from mul_comm _ _,mul_mul_mul_comm,r_ar,r_ar,D]

theorem D_divided (a b : Sample g e) :
    D a b / r0 a b = Nat.gcd (ar a b * ar b a) (t a b * denom a b) := by
  rw [D_factor,Nat.mul_div_cancel_left _ (r0_pos a b)]

theorem f_one (a b : Sample g e) :
    Nat.gcd (ar a b) (t a b * denom a b) ∣ f a := by
  have hc : Nat.Coprime (ar a b) (ac b a) :=
    (Nat.coprime_div_gcd_div_gcd (r_pos b a)).symm
  rw [denom,← mul_assoc,hc.symm.gcd_mul_right_cancel_right,f]
  apply Nat.dvd_gcd
  · exact (Nat.gcd_dvd_left _ _).trans
      ((show ar a b ∣ A a b from r_ar a b ▸ dvd_mul_left _ _).trans
         (gam_A a b ▸ dvd_mul_left _ _))
  · refine (Nat.gcd_dvd_right _ _).trans (dvd_mul_of_dvd_right ?_ _)
    rw [← t_coeff a b]
    exact Nat.mul_dvd_mul_left _ (r_ac a b ▸ dvd_mul_left _ _)

theorem D_cost (a b : Sample g e) : D a b / r0 a b ∣ f a * f b := by
  rw [D_divided]
  apply (Nat.gcd_mul_left_dvd_mul_gcd _ _ _).trans
  apply Nat.mul_dvd_mul (f_one a b)
  rw [show t a b = t b a from Nat.gcd_comm _ _,
      show denom a b = denom b a from Nat.mul_comm _ _]
  exact f_one b a

theorem D_full_cost (a b : Sample g e) : D a b ∣ r0 a b * (f a * f b) := by
  have hd := Nat.mul_dvd_mul_left (r0 a b) (D_cost a b)
  rwa [Nat.mul_div_cancel' (show r0 a b ∣ D a b by rw [D_factor]; exact dvd_mul_right _ _)] at hd

theorem A_pos (a b : Sample g e) : 0 < A a b :=
  Nat.div_pos (Nat.le_of_dvd a.u.property (Nat.gcd_dvd_left _ _)) (PreHit.gam_pos a b)

theorem D_pos (a b : Sample g e) : 0 < D a b :=
  Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (A_pos a b) (A_pos b a))

theorem q_pos (a b : Sample g e) : 0 < q a b :=
  Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos (A_pos a b) (A_pos b a))
    (Nat.gcd_dvd_left _ _)) (D_pos a b)

theorem D_q (a b : Sample g e) : D a b * q a b = A a b * A b a :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

theorem q_cop (a b : Sample g e) (hsq : Squarefree (A a b * A b a)) :
    Nat.Coprime (q a b) (t a b * (coeff a b * coeff b a)) :=
  Nat.coprime_div_gcd_of_squarefree hsq
    (Nat.mul_pos (t_pos a b) (Nat.mul_pos (coeff_pos a b) (coeff_pos b a))).ne'

theorem q_denom (a b : Sample g e) (hsq : Squarefree (A a b * A b a)) :
    Nat.Coprime (q a b) (denom a b) := by
  apply (q_cop a b hsq).coprime_dvd_right
  rw [← r0_denom]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

end PrimeGap37.PreRegular
end

import Target168PreDirection

/-! Song--Yue 80:1628–1636 and target168_periodfront_rows §§3–4.
The c₀ sign is fixed before taking the positive square. -/
noncomputable section
namespace PrimeGap37.PreRegular
open PreRows
open PreHit (gamma A gam_A gam_A' A_cop)
variable {g e : ℕ}
set_option maxHeartbeats 1500000

def sameSign (a b : Sample g e) :=
  (0 ≤ a.c₀ ∧ 0 ≤ b.c₀) ∨ (a.c₀ ≤ 0 ∧ b.c₀ ≤ 0)
def t (a b : Sample g e) := Nat.gcd a.c₀.natAbs b.c₀.natAbs
def coeff (a b : Sample g e) := a.c₀.natAbs / t a b
def numerator (a b : Sample g e) : ℤ :=
  ((coeff a b * A a b : ℕ) : ℤ) - ((coeff b a * A b a : ℕ) : ℤ)
def h (a b : Sample g e) := numerator a b / (a.s.val * g / e : ℕ)
def r (a b : Sample g e) := Nat.gcd (coeff a b) (A b a)
def r0 (a b : Sample g e) := r a b * r b a

theorem t_pos (a b : Sample g e) : 0 < t a b :=
  Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr a.nonzero)

theorem t_coeff (a b : Sample g e) : t a b * coeff a b = a.c₀.natAbs :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

theorem t_coeff' (a b : Sample g e) : t a b * coeff b a = b.c₀.natAbs := by
  rw [show t a b = t b a from Nat.gcd_comm _ _,t_coeff]

theorem coeff_cop (a b : Sample g e) : Nat.Coprime (coeff a b) (coeff b a) := by
  unfold coeff
  rw [show t b a = t a b from Nat.gcd_comm _ _]
  exact Nat.coprime_div_gcd_div_gcd (t_pos a b)

theorem abs_cong (a b : Sample g e) (hg : 0 < g) (he : 0 < e)
    (hs : group a = group b) (hsign : sameSign a b) :
    Nat.ModEq (a.s.val*g/e) (a.c₀.natAbs*a.u.val) (b.c₀.natAbs*b.u.val) := by
  have hsb : a.s.val = b.s.val := congrArg Prod.fst hs
  have hu := congrArg (fun c : Key => c.2.1) hs
  change (k a*a.u.val) % (a.s.val*g) = (k b*b.u.val) % (b.s.val*g) at hu
  rw [← hsb] at hu
  have hu' : Nat.ModEq (a.s.val*g) (k a*a.u.val) (k b*b.u.val) := hu
  let d := a.s.val*g/e
  let _ : NeZero d := ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos a.s.property hg)
    a.edvd) he).ne'⟩
  have hkb := (k_spec b).1
  rw [← hsb] at hkb
  have hx := (((k_spec a).1.mul_right a.u.val).symm.trans
    (hu'.of_dvd (Nat.div_dvd_of_dvd a.edvd))).trans (hkb.mul_right b.u.val)
  have hz := (ZMod.natCast_eq_natCast_iff _ _ d).mpr hx
  change (((a.c₀ : ZMod d).val*a.u.val : ℕ) : ZMod d) =
    (((b.c₀ : ZMod d).val*b.u.val : ℕ) : ZMod d) at hz
  rw [Nat.cast_mul,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at hz
  apply (ZMod.natCast_eq_natCast_iff _ _ d).mp
  rw [Nat.cast_mul,Nat.cast_mul,← Int.cast_natCast a.c₀.natAbs,
     ← Int.cast_natCast b.c₀.natAbs,Int.natCast_natAbs,Int.natCast_natAbs]
  rcases hsign with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rwa [abs_of_nonneg ha,abs_of_nonneg hb]
  · rwa [abs_of_nonpos ha,abs_of_nonpos hb,Int.cast_neg,Int.cast_neg,
      neg_mul,neg_mul,neg_inj]

theorem det_h (a b : Sample g e) (hg : 0 < g) (he : 0 < e)
    (hs : group a = group b) (hsign : sameSign a b) :
    (a.s.val*g/e : ℕ) * h a b = numerator a b := by
  have ht : Nat.Coprime (t a b) (a.s.val*g/e) :=
    a.primitive.coprime_dvd_left (Nat.gcd_dvd_left _ _)
  have hγ : Nat.Coprime (gamma a b) (a.s.val*g/e) :=
    (a.coprimeU.coprime_dvd_left (Nat.gcd_dvd_left _ _)).coprime_dvd_right
      (Nat.div_dvd_of_dvd a.edvd)
  have hc : Nat.ModEq (a.s.val*g/e) (coeff a b*A a b) (coeff b a*A b a) := by
    apply Nat.ModEq.cancel_left_of_coprime (ht.mul_left hγ).symm.gcd_eq_one
    rw [mul_mul_mul_comm (t a b) _ (coeff a b),
      mul_mul_mul_comm (t a b) (gamma a b) (coeff b a),t_coeff,t_coeff',gam_A,gam_A']
    exact abs_cong a b hg he hs hsign
  exact Int.mul_ediv_cancel_of_dvd (Nat.modEq_iff_dvd.mp hc.symm)

theorem h_ne (a b : Sample g e) (hg : 0 < g) (he : 0 < e)
    (hs : group a = group b) (hsign : sameSign a b)
    (hn : ¬ a.u.val*a.c₀.natAbs = b.u.val*b.c₀.natAbs) : h a b ≠ 0 := by
  intro hz
  have hx := det_h a b hg he hs hsign
  rw [hz,mul_zero,numerator,eq_comm,sub_eq_zero] at hx
  have hy : coeff a b * A a b = coeff b a * A b a := by exact_mod_cast hx
  have hz' := congrArg (fun n => t a b * gamma a b * n) hy
  rw [mul_mul_mul_comm (t a b) _ (coeff a b),
      mul_mul_mul_comm (t a b) (gamma a b) (coeff b a),t_coeff,t_coeff',gam_A,gam_A'] at hz'
  exact hn (by rwa [mul_comm a.u.val,mul_comm b.u.val])

theorem r0_div (a b : Sample g e) : r0 a b ∣ coeff a b * A a b :=
  Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

theorem r0_div_h (a b : Sample g e) (hg : 0 < g) (he : 0 < e)
    (hs : group a = group b) (hsign : sameSign a b) : r0 a b ∣ (h a b).natAbs := by
  have hc : Nat.Coprime (coeff a b) (a.s.val*g/e) :=
    a.primitive.coprime_dvd_left (t_coeff a b ▸ dvd_mul_left _ _)
  have hu : Nat.Coprime (A a b) (a.s.val*g/e) :=
    (a.coprimeU.coprime_dvd_left (gam_A a b ▸ dvd_mul_left _ _)).coprime_dvd_right
      (Nat.div_dvd_of_dvd a.edvd)
  have hd : Nat.Coprime (r0 a b) (a.s.val*g/e) :=
    (hc.mul_left hu).coprime_dvd_left (r0_div a b)
  apply hd.dvd_of_dvd_mul_left
  rw [← Int.natAbs_natCast (a.s.val*g/e),← Int.natAbs_mul,det_h a b hg he hs hsign,
    ← Int.natAbs_natCast (r0 a b), Int.natAbs_dvd_natAbs,numerator]
  apply dvd_sub
  · exact_mod_cast r0_div a b
  · rw [show r0 a b = r0 b a from Nat.mul_comm _ _]
    exact_mod_cast r0_div b a

theorem h_bound_nat (a b : Sample g e) (hg : 0 < g) (he : 0 < e)
    (hs : group a = group b) (hsign : sameSign a b) :
    t a b * gamma a b * (a.s.val*g/e * (h a b).natAbs) ≤
      a.c₀.natAbs*a.u.val + b.c₀.natAbs*b.u.val := by
  rw [← Int.natAbs_natCast (a.s.val*g/e),← Int.natAbs_mul,det_h a b hg he hs hsign,numerator]
  refine (Nat.mul_le_mul_left _ (Int.natAbs_sub_le _ _)).trans ?_
  rw [Int.natAbs_natCast,Int.natAbs_natCast,mul_add,mul_mul_mul_comm (t a b) _ (coeff a b),
      mul_mul_mul_comm (t a b) (gamma a b) (coeff b a),t_coeff,t_coeff',gam_A,gam_A']

theorem z_bound_nat (a b : Sample g e) (hg : 0 < g) (he : 0 < e)
    (hs : group a = group b) :
    gamma a b * (a.s.val*g * (PreHit.z a b).natAbs) ≤
      b.u.val*a.v.val + a.u.val*b.v.val := by
  rw [← Int.natAbs_natCast (a.s.val*g),← Int.natAbs_mul,PreHit.det_z a b hg he hs,PreHit.num]
  refine (Nat.mul_le_mul_left _ (Int.natAbs_sub_le _ _)).trans ?_
  simp only [Int.natAbs_mul,Int.natAbs_natCast,mul_add,← mul_assoc,gam_A,gam_A',le_refl]

end PrimeGap37.PreRegular
end

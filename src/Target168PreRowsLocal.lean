import Target168PreRowsDirection

/-! Song--Yue 80:1632–1636 and target168_periodfront_rows:32, 61.
The primitive local row label ρ still includes the fixed arithmetic unit j.
The short variable m belongs to the corrected column, not to ρ. -/
noncomputable section
namespace PrimeGap37.PreRegular
open PreRows
open PreHit (A z)
variable {g e p : ℕ}
set_option maxHeartbeats 2000000

def sign (a : Sample g e) : ℤ := if 0 ≤ a.c₀ then 1 else -1

theorem c_sign (a b : Sample g e) :
    a.c₀ = sign a * (t a b:ℤ) * coeff a b := by
  rw [mul_assoc,← Nat.cast_mul,t_coeff,Int.natCast_natAbs,sign]
  split
  · rw [one_mul,abs_of_nonneg (by assumption)]
  · rw [neg_one_mul,abs_of_nonpos (by omega),neg_neg]

def rowEq (a : Sample g e) (j ρ : ZMod p) :=
  ρ*((e:ZMod p)*a.c₀*((a.s.val*g:ℕ):ZMod p)^2*((a.u.val/p:ℕ):ZMod p)^2) =
    -j*(a.v.val:ZMod p)

def ratio (a b : Sample g e) (p : ℕ) [Fact p.Prime] : ZMod p :=
  ((direct a b:ℤ):ZMod p)/(denom a b:ZMod p)

theorem cast_h (a b : Sample g e) (hg : 0 < g) (he : 0 < e)
    (hs : group a = group b) (hsign : sameSign a b) (hp : p ∣ A a b) :
    ((a.s.val*g:ℕ):ZMod p) * (h a b:ZMod p) =
    -(e:ZMod p)*(coeff b a:ZMod p)*(A b a:ZMod p) := by
  have hh := congrArg (fun n : ℤ => (n:ZMod p)) (det_h a b hg he hs hsign)
  have h0 := (ZMod.natCast_eq_zero_iff (A a b) p).mpr hp
  simp only [numerator,Int.cast_mul,Int.cast_natCast,Int.cast_sub,Nat.cast_mul,h0,mul_zero,
    zero_sub] at hh
  rw [← Nat.mul_div_cancel' a.edvd,Nat.cast_mul,mul_assoc,hh]
  ring

theorem cast_z (a b : Sample g e) (hg : 0 < g) (he : 0 < e)
    (hs : group a = group b) (hp : p ∣ A a b) :
    ((a.s.val*g:ℕ):ZMod p) * (z a b:ZMod p) =
    (A b a:ZMod p)*(a.v.val:ZMod p) := by
  have hz := congrArg (fun n : ℤ => (n:ZMod p)) (PreHit.det_z a b hg he hs)
  have h0 := (ZMod.natCast_eq_zero_iff (A a b) p).mpr hp
  simpa only [PreHit.num,Int.cast_mul,Int.cast_natCast,Int.cast_sub,Nat.cast_mul,h0,
    zero_mul,sub_zero] using hz

theorem ratio_eq [Fact p.Prime] (a b : Sample g e) (hg : 0 < g) (he : 0 < e)
    (hs : group a = group b) (hsign : sameSign a b)
    (hsq : Squarefree (A a b*A b a)) (hp : p ∣ q a b) :
    ratio a b p * ((coeff a b:ZMod p)*coeff b a) =
      (h a b:ZMod p) * (z a b:ZMod p) := by
  have hc := (q_denom a b hsq).coprime_dvd_left hp
  have hne := ((ZMod.isUnit_iff_coprime (denom a b) p).mpr hc.symm).ne_zero
  rw [ratio,← Nat.cast_mul,← r0_denom,Nat.cast_mul,mul_comm (r0 a b:ZMod p),
    ← mul_assoc,div_mul_cancel₀ _ hne,direct,Int.cast_mul,
    ← r0_hr a b hg he hs hsign,Int.cast_mul,Int.cast_natCast]
  ring

theorem observed [Fact p.Prime] (a b : Sample g e) (hg : 0 < g) (he : 0 < e)
    (hs : group a = group b) (hsign : sameSign a b)
    (hsq : Squarefree (A a b*A b a)) (hp : p ∣ q a b) (hA : p ∣ A a b)
    (j ρ : ZMod p) (hρ : rowEq a j ρ) :
    j * ratio a b p = ρ * (sign a:ZMod p) * e^2 * t a b *
      (((a.u.val/p:ℕ):ZMod p)*(A b a:ZMod p))^2 := by
  have hc := (q_cop a b hsq).coprime_dvd_left hp
  have hcc : Nat.Coprime (coeff a b*coeff b a) p :=
    hc.symm.coprime_dvd_left (dvd_mul_left _ _)
  have hu : p ∣ a.u.val := hA.trans (PreHit.gam_A a b ▸ dvd_mul_left _ _)
  have hw := ((ZMod.isUnit_iff_coprime (a.s.val*g) p).mpr
    (a.coprimeU.coprime_dvd_left hu).symm).ne_zero
  have hcc' := ((ZMod.isUnit_iff_coprime (coeff a b*coeff b a) p).mpr hcc).ne_zero
  rw [Nat.cast_mul] at hcc'
  apply mul_right_cancel₀ (mul_ne_zero hcc' (pow_ne_zero 2 hw))
  unfold rowEq at hρ
  rw [c_sign a b,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast] at hρ
  calc
    _ = j * (ratio a b p * ((coeff a b:ZMod p)*coeff b a)) *
      ((a.s.val*g:ℕ):ZMod p)^2 := by ring
    _ = j * (((a.s.val*g:ℕ):ZMod p)*(h a b:ZMod p)) *
      (((a.s.val*g:ℕ):ZMod p)*(z a b:ZMod p)) := by
      rw [ratio_eq a b hg he hs hsign hsq hp]
      ring
    _ = -j*(a.v.val:ZMod p) * ((e:ZMod p)*coeff b a*(A b a:ZMod p)^2) := by
      rw [cast_h a b hg he hs hsign hA,cast_z a b hg he hs hA]
      ring
    _ = _ := by rw [← hρ]; ring

end PrimeGap37.PreRegular
end


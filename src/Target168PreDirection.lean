import Target168PreSample
/-! §3 of target168_periodfront_rows. The signed determinant is
integral at the true modulus w, even where e>1. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreHit
open PreRows
variable {g e : ℕ}
set_option maxHeartbeats 1800000

theorem k_unit (a : Sample g e) (hg : 0 < g) (he : 0 < e) :
    Nat.Coprime (k a) (a.s.val*g) := by
  let d := a.s.val*g/e
  have hp : 0 < a.s.val*g := Nat.mul_pos a.s.property hg
  let _ : NeZero d := ⟨(Nat.div_pos (Nat.le_of_dvd hp a.edvd) he).ne'⟩
  have hc : IsUnit (a.c₀ : ZMod d) := by
    have h := (ZMod.isUnit_iff_coprime a.c₀.natAbs d).mpr a.primitive
    rw [← Int.cast_natCast,Int.natCast_natAbs] at h
    rcases le_total 0 a.c₀ with h0|h0
    · rwa [abs_of_nonneg h0] at h
    · rw [abs_of_nonpos h0,Int.cast_neg] at h
      simpa using h
  have h1 : Nat.Coprime (k a) d := by
    rw [← ZMod.isUnit_iff_coprime,(ZMod.natCast_eq_natCast_iff _ _ d).mpr (k_spec a).1,
      ZMod.natCast_zmod_val]
    exact hc
  have h2 : Nat.Coprime (k a) e := by
    rw [Nat.coprime_iff_gcd_eq_one,(k_spec a).2.gcd_eq,Nat.gcd_one_left]
  have h := h1.mul_right h2
  rwa [show d*e = a.s.val*g from Nat.div_mul_cancel a.edvd] at h

theorem det_cong (a b : Sample g e) (hg : 0 < g) (he : 0 < e)
    (h : group a = group b) :
    Nat.ModEq (a.s.val*g) (a.u.val*b.v.val) (b.u.val*a.v.val) := by
  have hs : a.s.val = b.s.val := congrArg Prod.fst h
  have hu := congrArg (fun t : Key => t.2.1) h
  have hv := congrArg (fun t : Key => t.2.2) h
  change (k a*a.u.val) % (a.s.val*g) = (k b*b.u.val) % (b.s.val*g) at hu
  change (k a*a.v.val) % (a.s.val*g) = (k b*b.v.val) % (b.s.val*g) at hv
  rw [← hs] at hu hv
  have hu' : Nat.ModEq (a.s.val*g) (k a*a.u.val) (k b*b.u.val) := hu
  have hv' : Nat.ModEq (a.s.val*g) (k a*a.v.val) (k b*b.v.val) := hv
  apply Nat.ModEq.cancel_left_of_coprime (k_unit a hg he).symm.gcd_eq_one
  rw [← mul_assoc, mul_comm b.u.val,← mul_assoc]
  exact (hu'.mul_right _).trans (by rw [mul_right_comm (k b)]; exact (hv'.mul_right _).symm)

def gamma (a b : Sample g e) := Nat.gcd a.u.val b.u.val
def A (a b : Sample g e) := a.u.val / gamma a b
def num (a b : Sample g e) := (A b a:ℤ)*a.v.val - (A a b:ℤ)*b.v.val
def z (a b : Sample g e) := num a b / (a.s.val*g:ℕ)

theorem gam_pos (a b : Sample g e) : 0 < gamma a b :=
  Nat.gcd_pos_of_pos_left _ a.u.property
theorem gam_A (a b : Sample g e) : gamma a b * A a b = a.u.val :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
theorem gam_A' (a b : Sample g e) : gamma a b * A b a = b.u.val := by
  rw [show gamma a b = gamma b a from Nat.gcd_comm _ _,gam_A]
theorem A_cop (a b : Sample g e) : Nat.Coprime (A a b) (A b a) := by
  unfold A
  rw [show gamma b a = gamma a b from Nat.gcd_comm _ _]
  exact Nat.coprime_div_gcd_div_gcd (gam_pos a b)

theorem det_z (a b : Sample g e) (hg : 0 < g) (he : 0 < e)
    (h : group a = group b) : (a.s.val*g:ℕ) * z a b = num a b := by
  have hd : Nat.Coprime (gamma a b) (a.s.val*g) :=
    a.coprimeU.coprime_dvd_left (Nat.gcd_dvd_left _ _)
  have hh : Nat.ModEq (a.s.val*g) (A a b * b.v.val) (A b a * a.v.val) := by
    apply Nat.ModEq.cancel_left_of_coprime hd.symm.gcd_eq_one
    rw [← mul_assoc,← mul_assoc,gam_A,gam_A']
    exact det_cong a b hg he h
  unfold z
  apply Int.mul_ediv_cancel_of_dvd
  have hx := Nat.modEq_iff_dvd.mp hh
  simp only [Nat.cast_mul] at hx
  simpa only [num,Nat.cast_mul] using hx

theorem z_ne (a b : Sample g e) (hg : 0 < g) (he : 0 < e)
    (h : group a = group b) (hn : ¬ sameSlope a b) : z a b ≠ 0 := by
  intro hz
  have ht := det_z a b hg he h
  rw [hz,mul_zero,num,eq_comm,sub_eq_zero] at ht
  have h' : A b a * a.v.val = A a b * b.v.val := by exact_mod_cast ht
  apply hn
  unfold sameSlope
  simpa only [← mul_assoc,gam_A,gam_A'] using congrArg (fun t => gamma a b*t) h'

theorem flat_coprime (a b : Sample g e) (h : a.u.val*a.c₀.natAbs = b.u.val*b.c₀.natAbs) :
    A a b ∣ b.c₀.natAbs ∧ A b a ∣ a.c₀.natAbs := by
  have hh : A a b*a.c₀.natAbs = A b a*b.c₀.natAbs := by
    apply Nat.eq_of_mul_eq_mul_left (gam_pos a b)
    rw [← mul_assoc,← mul_assoc,gam_A,gam_A']
    exact h
  exact ⟨(A_cop a b).dvd_of_dvd_mul_left (hh ▸ dvd_mul_right _ _),
    (A_cop b a).dvd_of_dvd_mul_left (hh.symm ▸ dvd_mul_right _ _)⟩

#print axioms k_unit
#print axioms det_cong
#print axioms det_z
#print axioms z_ne
#print axioms flat_coprime
end PrimeGap37.PreHit
end

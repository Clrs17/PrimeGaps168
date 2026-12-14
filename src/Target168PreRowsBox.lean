import Target168PreRowsModulus
/-! The real bounding rectangle of Song--Yue 80:1638, with explicit constants.
We use the actual integer lower cut w ≥ W and PreHit.Window. -/
noncomputable section
namespace PrimeGap37.PreRegular
open PreRows
open PreHit (gamma A gam_A gam_A' A_cop Window z)
variable {g e : ℕ} {V U C0 W : ℝ}
set_option maxHeartbeats 1800000

theorem h_bound (a b : Sample g e) (hg : 0 < g) (he : 0 < e)
    (hs : group a = group b) (hsign : sameSign a b)
    (ha : Window V U C0 a) (hb : Window V U C0 b)
    (hw : 0 < W) (hl : W ≤ (a.s.val*g:ℕ)) :
    ((h a b).natAbs:ℝ) ≤ 8*(C0/t a b)*e*U/(gamma a b * W) := by
  have ht : 0 < (t a b:ℝ) := by exact_mod_cast t_pos a b
  have hγ : 0 < (gamma a b:ℝ) := by exact_mod_cast PreHit.gam_pos a b
  have hc : 0 ≤ 2*C0 := (Nat.cast_nonneg _).trans ha.c
  have hn := h_bound_nat a b hg he hs hsign
  have hh : (t a b:ℝ) * gamma a b * ((a.s.val*g/e:ℕ) * ((h a b).natAbs:ℝ)) ≤
      (a.c₀.natAbs:ℝ)*a.u.val + (b.c₀.natAbs:ℝ)*b.u.val := by exact_mod_cast hn
  have hx := hh.trans (add_le_add (mul_le_mul ha.c ha.u (Nat.cast_nonneg _) hc)
    (mul_le_mul hb.c hb.u (Nat.cast_nonneg _) hc))
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ ht
  calc
    _ ≤ (t a b:ℝ) * ((h a b).natAbs * ((gamma a b:ℝ) * ((a.s.val*g:ℕ):ℝ))) := by
      gcongr
    _ = ((t a b:ℝ) * gamma a b * ((a.s.val*g/e:ℕ) * ((h a b).natAbs:ℝ))) * e := by
      have ht' : ((a.s.val*g:ℕ):ℝ) = ((a.s.val*g/e:ℕ):ℝ)*e := by
        exact_mod_cast (Nat.div_mul_cancel a.edvd).symm
      rw [ht']
      ring
    _ ≤ (2*C0*(2*U)+2*C0*(2*U)) * e := by exact mul_le_mul_of_nonneg_right hx (by positivity)
    _ = _ := by field_simp; ring

theorem z_bound (a b : Sample g e) (hg : 0 < g) (he : 0 < e)
    (hs : group a = group b) (ha : Window V U C0 a) (hb : Window V U C0 b)
    (hw : 0 < W) (hl : W ≤ (a.s.val*g:ℕ)) :
    ((z a b).natAbs:ℝ) ≤ 8*(U^2/W)/gamma a b := by
  have hγ : 0 < (gamma a b:ℝ) := by exact_mod_cast PreHit.gam_pos a b
  have hu : 0 ≤ 2*U := (Nat.cast_nonneg _).trans ha.u
  have hh : (gamma a b:ℝ) * ((a.s.val*g:ℕ) * ((z a b).natAbs:ℝ)) ≤
      (b.u.val:ℝ)*a.v.val + (a.u.val:ℝ)*b.v.val := by exact_mod_cast z_bound_nat a b hg he hs
  have hx := hh.trans (add_le_add (mul_le_mul hb.u ha.v (Nat.cast_nonneg _) hu)
    (mul_le_mul ha.u hb.v (Nat.cast_nonneg _) hu))
  rw [le_div_iff₀ hγ,← mul_div_assoc,le_div_iff₀ hw]
  calc
    _ ≤ ((z a b).natAbs:ℝ)*gamma a b*((a.s.val*g:ℕ):ℝ) := by gcongr
    _ = (gamma a b:ℝ) * ((a.s.val*g:ℕ) * ((z a b).natAbs:ℝ)) := by ring
    _ ≤ _ := hx.trans_eq (by ring)

theorem direct_bound (a b : Sample g e) (hg : 0 < g) (he : 0 < e)
    (hs : group a = group b) (hsign : sameSign a b)
    (ha : Window V U C0 a) (hb : Window V U C0 b)
    (hw : 0 < W) (hl : W ≤ (a.s.val*g:ℕ)) :
    ((direct a b).natAbs:ℝ) ≤
      64*(C0/t a b)*e*U*(U^2/W)/((gamma a b:ℝ)^2 * W * r0 a b) := by
  have hγ : 0 < (gamma a b:ℝ) := by exact_mod_cast PreHit.gam_pos a b
  have hr : 0 < (r0 a b:ℝ) := by exact_mod_cast r0_pos a b
  have ht : 0 < (t a b:ℝ) := by exact_mod_cast t_pos a b
  have hh := h_bound a b hg he hs hsign ha hb hw hl
  have hz := z_bound a b hg he hs ha hb hw hl
  have hx := mul_le_mul hh hz (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hh)
  rw [← r0_hr a b hg he hs hsign,Int.natAbs_mul,Int.natAbs_natCast,
    Nat.cast_mul,mul_assoc] at hx
  rw [direct,Int.natAbs_mul,Nat.cast_mul]
  apply le_of_mul_le_mul_left _ hr
  exact hx.trans_eq (by field_simp; ring)

theorem denom_bound (a b : Sample g e) (ha : Window V U C0 a) (hb : Window V U C0 b) :
    (denom a b:ℝ) ≤ 4*(C0/t a b)^2/r0 a b := by
  have ht : 0 < (t a b:ℝ) := by exact_mod_cast t_pos a b
  have hr : 0 < (r0 a b:ℝ) := by exact_mod_cast r0_pos a b
  have hc := mul_le_mul ha.c hb.c (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ha.c)
  rw [← t_coeff a b,← t_coeff' a b,← Nat.cast_mul,
    mul_mul_mul_comm,← r0_denom,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at hc
  apply le_of_mul_le_mul_left _ (show 0 < (t a b:ℝ) * t a b * r0 a b by positivity)
  rw [mul_assoc]
  exact hc.trans_eq (by field_simp; ring)

end PrimeGap37.PreRegular
end


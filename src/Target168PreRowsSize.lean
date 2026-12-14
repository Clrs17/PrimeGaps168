import Target168PreRowsLoss
/-! All four determinant costs and the flat cost have polynomial
size in a common *moving* scale. No polynomial cutoff on c. -/
noncomputable section
namespace PrimeGap37.PreMoving
open PreRows PreRegular
variable {g e y : ℕ}
set_option maxHeartbeats 2000000

def Small (y : ℕ) (a : Sample g e) :=
  a.u.val ≤ y^6 ∧ a.v.val ≤ y^6 ∧ a.c₀.natAbs ≤ y^6

theorem prod_size {i j : ℕ} (hi : i ≤ y^6) (hj : j ≤ y^6) : i*j ≤ y^12 :=
  (Nat.mul_le_mul hi hj).trans_eq (pow_add y 6 6).symm

theorem divided_size {n : ℕ} {i j : ℤ} (hn : 0 < n) (h : (n:ℤ)*i=j) :
    i.natAbs ≤ j.natAbs := by
  rw [← h,Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.le_mul_of_pos_left _ hn

theorem size_pair (a b : Sample g e) (hg : 0 < g) (he : 0 < e)
    (hs : group a = group b) (hsign : sameSign a b) (hy : 1 ≤ y)
    (ha : Small y a) (hb : Small y b) :
    (numerator a b).natAbs ≤ y^24 ∧ (direct a b).natAbs ≤ y^24 ∧
    denom a b ≤ y^24 ∧ PreHit.A a b * PreHit.A b a ≤ y^24 := by
  have hA : PreHit.A a b ≤ y^6 := (Nat.div_le_self _ _).trans ha.1
  have hB : PreHit.A b a ≤ y^6 := (Nat.div_le_self _ _).trans hb.1
  have hC : coeff a b ≤ y^6 := (Nat.div_le_self _ _).trans ha.2.2
  have hD : coeff b a ≤ y^6 := (Nat.div_le_self _ _).trans hb.2.2
  have h₁ : (numerator a b).natAbs ≤ y^12 := by
    have h := prod_size hC hA
    have h' := prod_size hD hB
    unfold numerator
    omega
  have h₂ : (PreHit.num a b).natAbs ≤ y^12 := by
    have h := prod_size hB ha.2.1
    have h' := prod_size hA hb.2.1
    rw [PreHit.num,← Nat.cast_mul,← Nat.cast_mul]
    omega
  have h₃ := (divided_size (Nat.div_pos
    (Nat.le_of_dvd (Nat.mul_pos a.s.property hg) a.edvd) he)
    (det_h a b hg he hs hsign)).trans h₁
  have h₄ := (divided_size (r0_pos a b) (r0_hr a b hg he hs hsign)).trans h₃
  have h₅ := (divided_size (Nat.mul_pos a.s.property hg)
    (PreHit.det_z a b hg he hs)).trans h₂
  have h₆ : y^12 ≤ y^24 := pow_le_pow_right₀ hy (by decide)
  refine ⟨h₁.trans h₆,?_,(prod_size ((Nat.div_le_self _ _).trans hC)
    ((Nat.div_le_self _ _).trans hD)).trans h₆,(prod_size hA hB).trans h₆⟩
  rw [direct,Int.natAbs_mul]
  exact (Nat.mul_le_mul h₄ h₅).trans_eq (pow_add y 12 12).symm

theorem sample_size (a : Sample g e) {V U C0 : ℝ} (hw : PreHit.Window V U C0 a)
    (hu : 2*U ≤ (y:ℝ)^6) (hc : 2*C0 ≤ (y:ℝ)^6) : Small y a :=
  ⟨by exact_mod_cast hw.u.trans hu,by exact_mod_cast hw.v.trans hu,by exact_mod_cast hw.c.trans hc⟩

end PrimeGap37.PreMoving
end

import Target168PreRowsFormula
/-! The exact period of the two units is the product U V W. Both legs
are evaluated modulo the corresponding divisors U W and V W. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreSecond
open PreDiv PreShared PreMoving PreCenter
set_option maxHeartbeats 3200000

variable {X a v : ℕ} {H u s l M : ℝ} {t : Triple} {S : Finset ℕ} {R : ℕ → Finset ℕ}
    {r : ℕ × ℕ} {ψ : ℤ → ℝ} {φ : ℝ → ℂ}

def C (v : ℕ) (r : ℕ × ℕ) : ℕ := (reduce r).1*(reduce r).2*(v*common r)

theorem leg_moduli (v : ℕ) (r : ℕ × ℕ) :
    v*r.1 = (reduce r).1*(v*common r) ∧
    v*r.2 = (reduce r).2*(v*common r) := by
  have h₁ : common r*(reduce r).1 = r.1 := congrArg Prod.fst (PreCenter.recover r)
  have h₂ : common r*(reduce r).2 = r.2 := congrArg Prod.snd (PreCenter.recover r)
  constructor
  · conv_lhs => rw [← h₁]
    ring
  · conv_lhs => rw [← h₂]
    ring

theorem leg_divides (v : ℕ) (r : ℕ × ℕ) : v*r.1 ∣ C v r ∧ v*r.2 ∣ C v r := by
  rw [(leg_moduli v r).1,(leg_moduli v r).2,C]
  exact ⟨Nat.mul_dvd_mul (dvd_mul_right _ _) (dvd_refl _), Nat.mul_dvd_mul (dvd_mul_left _ _) (dvd_refl _)⟩

theorem unit_int (q : ℕ) (ℓ : ℤ) : IsUnit (ℓ:ZMod q) ↔ ℓ.natAbs.Coprime q := by
  rw [← ZMod.isUnit_iff_coprime]
  cases ℓ with
  | ofNat n => simp
  | negSucc n =>
    simp [Int.cast_negSucc]
    rw [← neg_add_rev,IsUnit.neg_iff]

theorem kl_mod {q q' : ℕ} (t : Triple) (a m : ℕ) (hd : q ∣ q')
    {x y : ℤ} (h : (x:ZMod q') = (y:ZMod q')) : kl t a q m x = kl t a q m y := by
  have he : (x:ZMod q) = (y:ZMod q) := by
    simpa only [map_intCast] using congrArg (ZMod.castHom hd (ZMod q)) h
  unfold kl
  split
  next => rw [he]
  next => rfl

theorem G_period (t : Triple) (a v : ℕ) (r p : ℕ × ℕ) [NeZero (C v r)] (ℓ : ℤ) :
    G t a v r p ((ℓ:ZMod (C v r)).val) = G t a v r p ℓ := by
  have h : (((ℓ:ZMod (C v r)).val:ℤ):ZMod (C v r)) = ℓ := by simp
  have he : ((ℓ:ZMod (C v r)).val:ℤ).natAbs.Coprime (C v r) ↔ ℓ.natAbs.Coprime (C v r) := by
    rw [← unit_int,← unit_int,h]
  unfold C at he
  unfold G
  rw [kl_mod t a _ (leg_divides v r).1 h,kl_mod t a _ (leg_divides v r).2 h]
  split
  next h' => rw [ite_eq_left (he.mp h')]
  next h' => rw [ite_eq_right (he.not.mp h')]

theorem C_pos {p : ℕ × ℕ}
    (h : InZero (a*P t) (b t) (reduce r).1 (reduce r).2 (v*common r) p.1 p.2) :
    0 < C v r :=
  Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero h.sqU.ne_zero h.sqV.ne_zero) h.sqW.ne_zero)

end PrimeGap37.PreSecond
end

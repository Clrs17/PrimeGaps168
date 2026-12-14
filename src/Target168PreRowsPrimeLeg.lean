import Target168PreRowsFormula
/-! Separate the raw complete CRT factors (182 L642–649) from the
chosen normalization. This uses ExtW6's checked rank-three prime formula
including its exact sign at frequency zero. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreSecond
open PreDiv PreShared PreMoving PreCenter
set_option maxHeartbeats 3200000

variable {X a v : ℕ} {H u s l M : ℝ} {t : Triple} {S : Finset ℕ} {R : ℕ → Finset ℕ}
    {r : ℕ × ℕ} {ψ : ℤ → ℝ} {φ : ℝ → ℂ}

open ExtW6
variable {p U V W m : ℕ}

def rawLeg (j : Coherent) (U V W m : ℕ) (c : ℤ) (p : ℕ) : ℂ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    normalizedTransform3 ZMod.stdAddChar
      (j p / (atUnit p m * (atUnit p W * atUnit p (U/p))^3))
      ((c:ZMod p)*((atUnit p V * atUnit p W * atUnit p (U/p))⁻¹).val)
  else 0

theorem raw_zero_leg (j : Coherent) (U V W m : ℕ) (c : ℤ)
    (hp : p.Prime) (hc : p ∣ c.natAbs) :
    rawLeg j U V W m c p = -threeHalfInv p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have he : (c:ZMod p) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact hc
  rw [rawLeg,dite_eq_left hp,he,zero_mul]
  exact normalizedTransform3_zero _ ZMod.injective_stdAddChar _

theorem raw_good_leg (j : Coherent) (c : ℤ) (hp : p.Prime)
    (hc : ¬p ∣ c.natAbs) (hs : Squarefree U) (hd : p ∣ U)
    (hv : V.Coprime U) (hw : W.Coprime U) (hm : m.Coprime U) :
    rawLeg j U V W m c p =
    PreFlat.corrAt p (-(j p).val * ((c:ZMod p)*(W:ZMod p)^2*
        ((U/p:ℕ):ZMod p)^2)⁻¹ * (V:ZMod p)) m := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hu : (U/p).Coprime p := Nat.coprime_of_squarefree_mul
    (by rw [Nat.div_mul_cancel hd];exact hs)
  have h := hv.coprime_dvd_right hd
  have w := hw.coprime_dvd_right hd
  have hm' := hm.coprime_dvd_right hd
  have hc' : (c:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact hc
  let C := (isUnit_iff_ne_zero.mpr hc').unit
  let d := C / (atUnit p V * atUnit p W * atUnit p (U/p))
  let A := j p / (atUnit p m * (atUnit p W * atUnit p (U/p))^3)
  let z := -A / d * atUnit p m
  have hd' : d.val = (c:ZMod p)*((atUnit p V * atUnit p W * atUnit p (U/p))⁻¹).val := by
    rw [show d = C * (atUnit p V * atUnit p W * atUnit p (U/p))⁻¹ from div_eq_mul_inv _ _,Units.val_mul]
    rfl
  have hz : z.val = -(j p).val * ((c:ZMod p)*(W:ZMod p)^2*
        ((U/p:ℕ):ZMod p)^2)⁻¹ * (V:ZMod p) := by
    have hv' := (at_val h).symm
    have hw' := (at_val w).symm
    have hu' := (at_val hu).symm
    have hc'' : C.val = (c:ZMod p) := rfl
    rw [hv',hw',hu',← hc'']
    simp only [z,A,d,Units.val_mul,Units.val_div_eq_div_val,Units.val_neg,
      Units.val_pow_eq_pow_val]
    field_simp [Units.ne_zero]
  rw [rawLeg,dite_eq_left hp,← hd', normalizedTransform3_nonzero _ ZMod.injective_stdAddChar,
    ← hz,PreFlat.corrAt,dite_eq_left hp,dite_eq_left z.isUnit,← at_val hm',
    correctedColumn_of_unit _ _ (atUnit p m).isUnit]
  have hz' : z.isUnit.unit = z := Units.ext z.isUnit.unit_spec
  have hm'' : (atUnit p m).isUnit.unit = atUnit p m := Units.ext (atUnit p m).isUnit.unit_spec
  rw [hz',hm'',show z / atUnit p m = -A/d from mul_div_cancel_right _ _]

end PrimeGap37.PreSecond
end

import Target168PreWMask
import Target168PreCenterPrice
/-! 182 companion (crt), c=0. The common coherent unit cancels
in the equality test. This is the D used by PreCenter.mass. -/
open Finset
noncomputable section
namespace PrimeGap37.PreW
open RoughInitial PreCenter
variable {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 1500000

def arg (a : Root p) (m u : ℕ) (hm : m.Coprime p) (hu : u.Coprime p) : Root p :=
  a / (ZMod.unitOfCoprime m hm * ZMod.unitOfCoprime u hu ^ 3)

theorem arg_eq (a : Root p) (m n u v : ℕ) (hm : m.Coprime p) (hn : n.Coprime p)
    (hu : u.Coprime p) (hv : v.Coprime p) :
    arg a m u hm hu = arg a n v hn hv ↔ p ∣ D u v m n := by
  have h0 : (p ∣ D u v m n) ↔ ((m:ZMod p)*u^3=(n:ZMod p)*v^3) := by
    rw [D,← Int.natCast_dvd_natCast,Int.natCast_natAbs,dvd_abs,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,sub_eq_zero]
  rw [arg,arg,div_eq_mul_inv,div_eq_mul_inv,mul_left_cancel_iff,inv_inj,← Units.val_inj,h0]
  simp only [Units.val_mul,Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime]

theorem center_local (χ : AddChar (ZMod p) ℂ) (hχ : Function.Injective χ)
    (a : Root p) (m n u v : ℕ) (hm : m.Coprime p) (hn : n.Coprime p)
    (hu : u.Coprime p) (hv : v.Coprime p) :
    ‖sharedZero χ (arg a m u hm hu) (arg a n v hn hv)‖ ≤
      4 * if p ∣ D u v m n then (p:ℝ) else 1 := by
  have hp : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  rw [shared_zero_exact χ hχ]
  simp only [arg_eq]
  refine (norm_sub_le _ _).trans ?_
  have hh := kappa3_norm (Fact.out : p.Prime)
  split <;> simp only [mul_one,mul_zero,norm_zero,Complex.norm_natCast] <;> linarith

#print axioms arg_eq
#print axioms center_local
end PrimeGap37.PreW
end

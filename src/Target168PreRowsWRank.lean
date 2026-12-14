import Target168PreRowsWMean
/-! Raw local kernel of Song--Yue 80:899 and 80:1529. Its zero
frequency is the complete shared correction, including the constant
frequency restored in Target168PreWParseval. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreShared
open PreW RoughInitial
variable {p q : ℕ}
set_option maxHeartbeats 1900000

def atUnit (q n : ℕ) : Unit q :=
  if h : Nat.Coprime n q then ZMod.unitOfCoprime n h else 1

theorem at_val {n : ℕ} (h : Nat.Coprime n q) : (atUnit q n).val = (n:ZMod q) := by
  rw [atUnit,dite_eq_left h,ZMod.coe_unitOfCoprime]

theorem at_eq {n : ℕ} (u : Unit q) (h : (n:ZMod q) = u.val) :
    atUnit q n = u := by
  have hn := (ZMod.isUnit_iff_coprime n q).mp (h.symm ▸ u.isUnit)
  exact Units.ext ((at_val hn).trans h)

theorem down_at {n : ℕ} (hp : p ∣ q) (h : Nat.Coprime n q) :
    down hp (atUnit q n) = atUnit p n := by
  apply Units.ext
  rw [down_val,at_val h,map_natCast,at_val (h.coprime_dvd_right hp)]

theorem down_code [NeZero q] (hp : p ∣ q) (u : Unit q) :
    atUnit p u.val.val = down hp u := by
  apply at_eq
  rw [down_val,← map_natCast (ZMod.castHom hp (ZMod p)),ZMod.natCast_zmod_val]

variable [Fact p.Prime]

def raw (A B : Unit p) (d : ZMod p) : ℂ :=
  ∑ h : Unit p, trace3 ZMod.stdAddChar (A*h) * star (trace3 ZMod.stdAddChar (B*h)) *
    phase ZMod.stdAddChar d h

theorem raw_one (A B d : Unit p) :
    raw A B d.val = raw (A/d) (B/d) 1 := by
  apply Fintype.sum_equiv (Equiv.mulLeft d)
  intro h
  rw [show Equiv.mulLeft d h = d*h from rfl,
    ← mul_assoc (A/d),div_mul_cancel,← mul_assoc (B/d),div_mul_cancel]
  simp only [phase,one_mul,Units.val_mul]

theorem raw_zero (A B : Unit p) :
    raw A B 0 = (p:ℂ) * (if A = B then 1 else 0) - kappa3 p := by
  rw [← shared_zero_exact ZMod.stdAddChar ZMod.injective_stdAddChar A B]
  simp [raw,phase,sharedZero]

theorem inactive (a m n u v w : Unit p) :
    raw (a / (m*(u*w)^3)) (a / (n*(v*w)^3)) 0 = localMask m n (u/v) := by
  have h : a / (m*(u*w)^3) = a / (n*(v*w)^3) ↔ n = (u/v)^3 * m := by
    rw [div_eq_mul_inv,div_eq_mul_inv,mul_left_cancel_iff,inv_inj,mul_pow,mul_pow,
      ← mul_assoc,← mul_assoc,mul_right_cancel_iff,div_pow,mul_comm _ m,
      ← mul_div_assoc,eq_div_iff_mul_eq']
    exact eq_comm
  rw [raw_zero,localMask]
  split_ifs <;> first | tauto | simp

theorem active (a m n u v w e k : Unit p) :
    raw (a / (m*(u*w)^3)) (a / (n*(v*w)^3)) ((e*k/(u*v*w):Unit p).val) =
      raw (a/(e*w^2) * ((k*v)/(k*u)^2) / m)
        (a/(e*w^2) * ((k*u)/(k*v)^2) / n) 1 := by
  rw [raw_one]
  congr 1 <;> rw [div_div_eq_mul_div,div_mul_eq_mul_div,div_div,div_mul_div_comm,div_div,div_eq_div_iff_mul_eq_mul] <;>
    simp only [pow_succ,pow_zero,one_mul] <;> ac_rfl

end PrimeGap37.PreShared
end

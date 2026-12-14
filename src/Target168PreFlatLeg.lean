import Target168PreRowsX
import Target168PreSectors
/-! Rows §§2–3. Extend the original corrected column to all signed
line parameters before opening its positive square. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreFlat
open PreRows PreHit PreRegular ExtW6
variable {g e N p : ℕ}
set_option maxHeartbeats 1600000

abbrev Roots := ∀ p : ℕ, (ZMod p)ˣ
def leading (a : Sample g e) (J : Roots) (p : ℕ) : ZMod p :=
  -(J p).val * ((e:ZMod p)*a.c₀*((a.s.val*g:ℕ):ZMod p)^2*((a.u.val/p:ℕ):ZMod p)^2)⁻¹
def corrAt (p : ℕ) (z m : ZMod p) : ℂ :=
  if h : p.Prime then
    letI : Fact p.Prime := ⟨h⟩
    if hz : IsUnit z then correctedColumn ZMod.stdAddChar hz.unit m else 0
  else 0

def entry (a : Sample g e) (J : Roots) (p : ℕ) (v : ZMod p) (m : ℕ) : ℂ :=
  if p ∣ (modulus a).val then corrAt p (leading a J p*v) m else 1

def front (a : Sample g e) (m : ℕ) : ℂ :=
  scalar (f a) * (if Nat.Coprime m (f a) then 1 else 0)

def stretched (a : Sample g e) (J : Roots) (v : ℤ) (m : ℕ) : ℂ :=
  front a m * ∏ p ∈ a.u.val.primeFactors, entry a J p v m

theorem coeff_root (a : Sample g e) (J : Roots) (ρ : UnitAt (modulus a))
    (hl : leg a (modulus a) J ρ) [hp : Fact p.Prime] (hd : p ∣ (modulus a).val) :
    leading a J p*a.v.val = ZMod.castHom hd (ZMod p) ρ.val := by
  have hu : p ∣ a.u.val := (f_modulus a) ▸ hd.trans (dvd_mul_left _ _)
  have hv : (a.v.val:ZMod p) ≠ 0 := isUnit_iff_ne_zero.mp
    ((ZMod.isUnit_iff_coprime _ _).mpr (a.coprimeUV.coprime_dvd_left hu).symm)
  have h := hl.2 p hp.out hd
  unfold rowEq at h
  have hn := right_ne_zero_of_mul (h ▸ mul_ne_zero (neg_ne_zero.mpr (Units.ne_zero (J p))) hv :
    ZMod.castHom hd (ZMod p) ρ.val *
    ((e:ZMod p)*a.c₀*((a.s.val*g:ℕ):ZMod p)^2*((a.u.val/p:ℕ):ZMod p)^2) ≠ 0)
  unfold leading
  rw [mul_right_comm,← h,mul_inv_cancel_right₀ hn]

theorem entry_column (a : Sample g e) (J : Roots) (ρ : UnitAt (modulus a))
    (hl : leg a (modulus a) J ρ) (m : ℕ) :
    (∏ p ∈ a.u.val.primeFactors, entry a J p a.v.val m) = column (modulus a) ρ m := by
  have sub : (modulus a).val.primeFactors ⊆ a.u.val.primeFactors := by
    intro p hp
    apply Nat.mem_primeFactors.mpr
    exact ⟨Nat.prime_of_mem_primeFactors hp,(Nat.dvd_of_mem_primeFactors hp).trans
      (show (modulus a).val ∣ a.u.val by rw [← f_modulus];exact dvd_mul_left _ _),a.u.property.ne'⟩
  rw [← prod_subset sub (fun p hp h => by
      have hd : ¬p ∣ (modulus a).val :=
        fun hc => h (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hc,
          (modulus a).property.ne'⟩)
      simp [entry,hd]),← prod_attach]
  unfold column
  refine prod_congr rfl fun p _ => ?_
  let hp : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  have hd := Nat.dvd_of_mem_primeFactors p.property
  let z := Units.map (ZMod.castHom hd (ZMod p.val)).toMonoidHom ρ
  have hz : leading a J p.val * a.v.val = z.val := coeff_root a J ρ hl hd
  have he : z.isUnit.unit = z := Units.ext z.isUnit.unit_spec
  rw [entry,ite_eq_left hd,corrAt,dite_eq_left hp.out,hz,dite_eq_left z.isUnit,he]

theorem at_sample (m : Fin N → ℕ) (a : Sample g e) (J : Roots) (ρ : UnitAt (modulus a))
    (hl : leg a (modulus a) J ρ) :
    (fun i => stretched a J a.v.val (m i)) = X m a ρ := by
  funext i
  simp only [stretched,Int.cast_natCast,entry_column a J ρ hl,front,X,bare]
  split <;> ring

theorem stretched_period (a : Sample g e) (J : Roots) (v : ℤ) (m k : ℕ) :
    stretched a J (v + a.u.val*(k:ℤ)) m = stretched a J v m := by
  unfold stretched
  congr 1
  refine prod_congr rfl fun p hp => ?_
  rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mem_primeFactors hp),zero_mul,add_zero]

#print axioms coeff_root
#print axioms entry_column
#print axioms at_sample
#print axioms stretched_period

end PrimeGap37.PreFlat
end

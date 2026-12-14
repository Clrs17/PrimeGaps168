import Target168PreRowsFormula
/-! Verify the support extension of the nonzero T factors. In particular
labels excluded at a prime of u/f contribute zero through correctedColumn
and those excluded at a prime of f vanish through the original front. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreSecond
open PreDiv PreShared PreMoving PreCenter
set_option maxHeartbeats 3200000

variable {X a v : ℕ} {H u s l M : ℝ} {t : Triple} {S : Finset ℕ} {R : ℕ → Finset ℕ}
    {r : ℕ × ℕ} {ψ : ℤ → ℝ} {φ : ℝ → ℂ}

open PreRegular PreFlat
variable {g e : ℕ}

theorem stretched_unit (z : PreRows.Sample g e) (j : Coherent) (m : ℕ)
    (h : stretched z j z.v.val m ≠ 0) : Nat.Coprime m z.u.val := by
  have hm : Nat.Coprime m (f z) := by
    by_contra h'
    apply h
    simp only [stretched,front,ite_eq_right h',mul_zero,zero_mul]
  rw [← f_modulus z,Nat.coprime_mul_iff_right]
  refine ⟨hm,?_⟩
  apply Nat.coprime_of_dvd
  intro p hp hpm hpd
  have hd : p ∣ z.u.val := (f_modulus z) ▸ hpd.trans (dvd_mul_left _ _)
  have hi : p ∈ z.u.val.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,hd,z.u.property.ne'⟩
  have ho : entry z j p ((z.v.val:ℤ):ZMod p) m = 0 := by
    rw [entry,ite_eq_left hpd,corrAt,dite_eq_left hp]
    split
    next =>
      let _ : Fact p.Prime := ⟨hp⟩
      rw [(ZMod.natCast_eq_zero_iff _ p).mpr hpm,ExtW6.correctedColumn_zero]
    next => rfl
  exact h (by rw [stretched,prod_eq_zero hi ho,mul_zero])

theorem stretched_eq (z : PreRows.Sample g e) (j : Coherent) (m : ℕ)
    (h : Nat.Coprime m z.u.val) :
    stretched z j z.v.val m =
      localT j z.u.val z.v.val (z.s.val*g) m ((e:ℤ)*z.c₀) := by
  have hm : Nat.Coprime m (f z) := h.coprime_dvd_right (Nat.gcd_dvd_left _ _)
  rw [stretched,front,ite_eq_left hm,mul_one,localT,Int.natAbs_mul,Int.natAbs_natCast]
  unfold entry leading modulus f
  simp only [Int.cast_mul,Int.cast_natCast]
  rfl

theorem leg_eq (z : PreRows.Sample g e) (j : Coherent) (t : Triple) (m : ℕ)
    (α : ℕ → ℂ) (β : ℕ → ℕ → ℂ) :
    β (g*z.u.val) z.s.val * shortLeg z (b t) j α m =
      masked t z.s.val (g*z.u.val) m β α *
        localT j z.u.val z.v.val (z.s.val*g) m ((e:ℤ)*z.c₀) := by
  have he : b t*z.s.val*(g*z.u.val) = b t*(z.s.val*g)*z.u.val := by ring
  rw [shortLeg,masked,he]
  by_cases hu : Nat.Coprime m z.u.val
  · rw [stretched_eq z j m hu]
    by_cases hc : Nat.Coprime m (b t*(z.s.val*g))
    · rw [ite_eq_left hc,ite_eq_left (hc.mul_right hu),mul_assoc]
    rw [ite_eq_right hc,ite_eq_right (fun h => hc (Nat.coprime_mul_iff_right.mp h).1),zero_mul,mul_zero]
  have hz : stretched z j z.v.val m = 0 := Classical.byContradiction fun hh => hu (stretched_unit z j m hh)
  rw [hz,mul_zero,mul_zero,ite_eq_right (fun h => hu (Nat.coprime_mul_iff_right.mp h).2),zero_mul]

theorem shared_eq (z : PreRows.Sample g e) (j : Coherent) (m n : ℕ) :
    (∏ p ∈ (z.s.val*g).primeFactors, PreShared.original z j m n p) =
    localC j z.u.val z.v.val (z.s.val*g) m n ((e:ℤ)*z.c₀) := by
  unfold localC PreShared.original frequency
  simp only [Int.cast_mul,Int.cast_natCast]

end PrimeGap37.PreSecond
end

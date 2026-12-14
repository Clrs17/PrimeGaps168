import Mathlib

/-!
Finite-field local factors of target168_switch_typeii.md (2),
target168_switch_divisor.md §2 and target168_switch_operator.md (1).
The additive character and the unit mask include k = 0 mod p.
-/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace PrimeGap37.SwitchLocal

variable {p : ℕ} [Fact p.Prime]

def raw (t : ZMod p) : ℂ :=
  ∑ x : ZMod p, if x = 0 then (0:ℂ) else ZMod.stdAddChar (x+t/x)

def kl (t : ZMod p) : ℂ := raw t / (Real.sqrt p : ℂ)

theorem raw_zero : raw (p:=p) 0 = -1 := by
  have hn : (ZMod.stdAddChar : AddChar (ZMod p) ℂ) ≠ 1 := by
    intro h
    have hm : ZMod.stdAddChar (0:ZMod p) = ZMod.stdAddChar (1:ZMod p) := by
      rw [h]; rfl
    exact zero_ne_one (ZMod.injective_stdAddChar hm)
  have hs := AddChar.sum_eq_zero_of_ne_one hn
  unfold raw
  simp only [zero_div,add_zero]
  rw [← sum_erase_add _ _ (mem_univ (0:ZMod p)),ite_eq_left rfl,add_zero]
  rw [← sum_erase_add _ _ (mem_univ (0:ZMod p)),AddChar.map_zero_eq_one] at hs
  rw [show (-1:ℂ) = ∑ x ∈ univ.erase (0:ZMod p), ZMod.stdAddChar x by
        exact (eq_neg_of_add_eq_zero_left hs).symm]
  exact sum_congr rfl (fun _ hx => ite_eq_right (mem_erase.mp hx).1)

theorem kl_real (t : ZMod p) : conj (kl t) = kl t := by
  simp only [kl, map_div₀, Complex.conj_ofReal, raw, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ ?_
  intro y
  change _ = if -y = 0 then (0:ℂ) else ZMod.stdAddChar (-y+t/(-y))
  by_cases hy : y = 0
  · simp [hy]
  simp only [ite_eq_right hy, neg_eq_zero, div_neg]
  have hchar : 0 < ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n]
    exact (Fact.out : p.Prime).pos
  rw [AddChar.starComp_apply hchar, AddChar.inv_apply]
  congr 1
  ring

/-- Unit substitution x ↦ A/x. No invertibility condition on the dual k. -/
theorem complete (A k τ : ZMod p) (hA : A ≠ 0) :
    (∑ x : ZMod p, if x = 0 then (0:ℂ)
         else ZMod.stdAddChar (A/x+k*(x-τ))) =
      (Real.sqrt p : ℂ)*kl (A*k)*ZMod.stdAddChar (-k*τ) := by
  have hp := (Fact.out : p.Prime).pos
  have hz : (Real.sqrt p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hp)).ne'
  rw [kl, mul_div_cancel₀ _ hz, raw, sum_mul]
  refine Fintype.sum_equiv ((Equiv.inv (ZMod p)).trans (Equiv.mulLeft₀ A hA)) _ _ ?_
  intro x
  change _ = (if A*x⁻¹ = 0 then (0:ℂ)
     else ZMod.stdAddChar (A*x⁻¹+A*k/(A*x⁻¹))) * _
  by_cases hx : x = 0
  · simp [hx]
  rw [ite_eq_right hx, ite_eq_right (mul_ne_zero hA (inv_ne_zero hx)), ← AddChar.map_add_eq_mul]
  congr 1
  field_simp
  ring

/-- Local CRT inverse factors when l' = M d' and m = M/p. -/
theorem fixed_factor (A B k c e m d : ZMod p)
    (hc : c ≠ 0) (he : e ≠ 0) (hm : m ≠ 0) (hd : d ≠ 0) :
    (A*B/(c*(m*d))) * (k/(c*e*(m*d))) =
      (A/(c^2*e*m^2)) * (B*k) / d^2 := by
  field_simp

theorem fixed_shift (k τ c e m d : ZMod p) (hd : d ≠ 0) :
    -(k/(c*e*(m*d)))*(τ*d) = -(k/(c*e*m))*τ := by
  simp only [← mul_assoc,div_eq_mul_inv,mul_inv_rev]
  linear_combination -k * m⁻¹ * e⁻¹ * c⁻¹ * τ * (inv_mul_cancel₀ hd)

def kernel (A : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.of fun x y => if x=y then 0 else kl (A*x/(x-y)^2)*kl (A*y/(x-y)^2)

theorem hermitian (A : ZMod p) : (kernel A).IsHermitian := by
  ext x y
  by_cases h : x=y
  · simp [kernel,h]
  have hs : (y-x)^2 = (x-y)^2 := by ring
  simp [kernel,h,Ne.symm h,hs,kl_real,mul_comm]

/-- This is the actual coefficient after switching d to z=(x-y)/d. -/
theorem switch_pair (η x y z d : ZMod p)
    (hz : z ≠ 0) (hd : d ≠ 0) (ha : x-y=z*d) :
    kl (η*x/d^2) * conj (kl (η*y/d^2)) =
      kernel (η*z^2) x y := by
  have h : x ≠ y := sub_ne_zero.mp (ha ▸ mul_ne_zero hz hd)
  rw [kernel, Matrix.of_apply, ite_eq_right h, ha, kl_real]
  congr 2 <;> field_simp

theorem nonunit_switch (η x y z d : ZMod p) (hz : z ≠ 0) (ha : x-y=z*d) :
    (if d=0 then (0:ℂ) else kl (η*x/d^2) * conj (kl (η*y/d^2))) =
      kernel (η*z^2) x y := by
  split
  next hd =>
    have h : x=y := sub_eq_zero.mp (by rw [ha,hd,mul_zero])
    simp [kernel,h]
  next hd => exact switch_pair η x y z d hz hd ha

#print axioms raw_zero
#print axioms kl_real
#print axioms complete
#print axioms fixed_factor
#print axioms fixed_shift
#print axioms hermitian
#print axioms switch_pair
#print axioms nonunit_switch
end PrimeGap37.SwitchLocal

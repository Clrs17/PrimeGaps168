import Target168PreRowsPrimeLeg
/-! Ordered CRT product of all normalized outer prime transforms, including
the full imprimitive set f=(U,c) and the empty product for U=1. -/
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

theorem inv_pow (p : ℕ) (hp : 0 < p) :
    -threeHalfInv p = (-1:ℂ)*(((p:ℝ)^(-(3:ℝ)/2):ℝ):ℂ) := by
  have hh : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  rw [threeHalfInv,show -(3:ℝ)/2 = -(1+1/2:ℝ) by norm_num,
    Real.rpow_neg hh.le,Real.rpow_add hh,Real.rpow_one,← Real.sqrt_eq_rpow,
    Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_natCast,neg_one_mul]

theorem scalar_prod {f : ℕ} (hs : Squarefree f) :
    (∏ p ∈ f.primeFactors, -threeHalfInv p) = PreRegular.scalar f := by
  have h : (∏ p ∈ f.primeFactors, -threeHalfInv p) =
      ∏ p ∈ f.primeFactors, (-1:ℂ)*(((p:ℝ)^(-(3:ℝ)/2):ℝ):ℂ) :=
    prod_congr rfl (fun p hp => inv_pow p (Nat.prime_of_mem_primeFactors hp).pos)
  rw [h,prod_mul_distrib,prod_const,← Complex.ofReal_prod,
      Real.finsetProd_rpow f.primeFactors (fun p : ℕ => (p:ℝ)) (fun p _ => Nat.cast_nonneg p),
      ← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
  rfl

theorem outer_crt (j : Coherent) (c : ℤ) (hs : Squarefree U)
    (hv : V.Coprime U) (hw : W.Coprime U) (hm : m.Coprime U) :
    (∏ p ∈ U.primeFactors, rawLeg j U V W m c p) = localT j U V W m c := by
  let f := U.gcd c.natAbs
  let n := U/f
  have hf : f ∣ U := Nat.gcd_dvd_left _ _
  have hfn : f*n = U := Nat.mul_div_cancel' hf
  have hcop := Nat.coprime_of_squarefree_mul (show Squarefree (f*n) by rw [hfn];exact hs)
  have hpf : U.primeFactors = f.primeFactors ∪ n.primeFactors :=
    (congrArg Nat.primeFactors hfn.symm).trans hcop.primeFactors_mul
  have hn : n ∣ U := hfn ▸ dvd_mul_left _ _
  let col := fun p : ℕ => if p ∣ n then
      PreFlat.corrAt p (-(j p).val * ((c:ZMod p)*(W:ZMod p)^2*
        ((U/p:ℕ):ZMod p)^2)⁻¹ * (V:ZMod p)) m else 1
  have h₁ : (∏ p ∈ f.primeFactors, rawLeg j U V W m c p) = PreRegular.scalar f := by
    rw [← scalar_prod (hs.squarefree_of_dvd hf)]
    exact prod_congr rfl fun p hp => raw_zero_leg j U V W m c
      (Nat.prime_of_mem_primeFactors hp)
      ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_right U c.natAbs))
  have h₂ : (∏ p ∈ f.primeFactors, col p) = 1 := by
    refine prod_eq_one fun p hp => ?_
    have he := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
    exact ite_eq_right he
  have h₃ : (∏ p ∈ n.primeFactors, rawLeg j U V W m c p) = ∏ p ∈ n.primeFactors, col p := by
    refine prod_congr rfl fun p hp => ?_
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hd' := hd.trans hn
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hne : ¬p ∣ c.natAbs := fun hc =>
      hpr.coprime_iff_not_dvd.mp (hcop.symm.coprime_dvd_left hd) (Nat.dvd_gcd hd' hc)
    unfold col
    rw [ite_eq_left hd]
    exact raw_good_leg j c hpr hne hs hd' hv hw hm
  change _ = PreRegular.scalar f * ∏ p ∈ U.primeFactors, col p
  rw [hpf,prod_union hcop.disjoint_primeFactors,prod_union hcop.disjoint_primeFactors,
    h₁,h₂,one_mul,h₃]

end PrimeGap37.PreSecond
end

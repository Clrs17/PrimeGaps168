import Target168ExtSixthMeanInterface
/-! The Gram of corrected columns in 80:1585 sums unit frequencies.
The shared correlation at c=0 in 182, finite_exceptional_type_iii.tex
114, 669, 721, includes also the zero Fourier coordinate. Restore p⁻³. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreW
open RoughInitial ExtW6 ExtSixthMean
variable {p : ℕ} [Fact p.Prime] (χ : AddChar (ZMod p) ℂ)
set_option maxHeartbeats 2000000

def sharedZero (A B : Root p) : ℂ :=
  ∑ h : Root p, trace3 χ (A*h) * star (trace3 χ (B*h))

def kappa3 (p : ℕ) : ℂ := 1 + (p:ℂ)⁻¹ + ((p:ℂ)⁻¹)^2

theorem phase_pair (hi : Function.Injective χ) (h k : Root p) :
    (∑ d : Root p, phase χ (d:ZMod p) h * star (phase χ (d:ZMod p) k)) =
      (p:ℂ) * (if h=k then 1 else 0) - 1 := by
  have he : (h:ZMod p) - (k:ZMod p) = 0 ↔ h=k := sub_eq_zero.trans Units.val_inj
  simp only [← he]
  rw [← ram_indicator χ hi]
  refine sum_congr rfl fun d _ => ?_
  have hn : star (phase χ (d:ZMod p) k) = χ (-((d:ZMod p)*k)) := by
    rw [AddChar.map_neg_eq_inv]
    apply Eq.symm
    apply inv_eq_of_mul_eq_one_right
    change phase χ (d:ZMod p) k * _ = _
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_phase]
    norm_num
  rw [hn,phase,phase,← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem transform_pair (hi : Function.Injective χ) (A B : Root p) :
    (∑ d : Root p, transform3 χ A d * star (transform3 χ B d)) =
      p * sharedZero χ A B - ((p:ℂ)⁻¹)^2 := by
  have h0 (h k : Root p) :
      (∑ d : Root p, trace3 χ (A*h) * phase χ d h * star (trace3 χ (B*k) * phase χ d k)) =
      (if h=k then p * (trace3 χ (A*h) * star (trace3 χ (B*k))) else 0) -
        trace3 χ (A*h) * star (trace3 χ (B*k)) := by
    have hx := congrArg (fun z => (trace3 χ (A*h) * star (trace3 χ (B*k)))*z)
      (phase_pair χ hi h k)
    rw [mul_sum] at hx
    refine (sum_congr rfl fun d _ => ?_).trans (hx.trans ?_)
    · rw [star_mul]; ring
    · split <;> ring
  unfold transform3
  simp only [star_sum,sum_mul,mul_sum]
  rw [sum_comm]
  conv_lhs =>
    arg 2; ext h
    rw [sum_comm]
  simp only [h0,sum_sub_distrib]
  simp only [← mul_sum, ← sum_mul,← star_sum, sum_trace3 χ hi, sharedZero]
  simp [mul_sum]
  ring

theorem unit_eval (hi : Function.Injective χ) (A d : Root p) :
    normalizedTransform3 χ A (d:ZMod p) =
      correctedColumn χ d⁻¹ (((-A)⁻¹:Root p):ZMod p) := by
  rw [normalizedTransform3_nonzero χ hi,correctedColumn_of_unit χ _ (Units.isUnit _)]
  have he : (Units.isUnit ((-A)⁻¹)).unit = (-A)⁻¹ :=
    Units.ext (Units.isUnit ((-A)⁻¹)).unit_spec
  rw [he,div_eq_mul_inv,div_eq_mul_inv,inv_inv,mul_comm]

theorem unit_fourier (hi : Function.Injective χ) (A B : Root p) :
    (∑ d : Root p, normalizedTransform3 χ A d * star (normalizedTransform3 χ B d)) =
      p * (if A=B then 1 else 0) - kappa p := by
  simp_rw [unit_eval χ hi]
  refine Eq.trans (b:=unitGram χ (-A)⁻¹ (-B)⁻¹) (Equiv.sum_comp (Equiv.inv (Root p)) (fun z =>
      correctedColumn χ z (((-A)⁻¹:Root p):ZMod p) *
      star (correctedColumn χ z (((-B)⁻¹:Root p):ZMod p)))) ?_
  rw [unitGram_eq χ hi]
  simp

theorem shared_zero_exact (hi : Function.Injective χ) (A B : Root p) :
    sharedZero χ A B = p * (if A=B then 1 else 0) - kappa3 p := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hs : (Real.sqrt p:ℂ) * (Real.sqrt p:ℂ) = p := by
    rw [← sq,← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  have hu := unit_fourier χ hi A B
  have hm (d : Root p) : normalizedTransform3 χ A d * star (normalizedTransform3 χ B d) =
      (transform3 χ A d * star (transform3 χ B d))/(p:ℂ) := by
    unfold normalizedTransform3
    rw [Complex.star_def,map_div₀,Complex.conj_ofReal,div_mul_div_comm,hs]
  simp_rw [hm] at hu
  rw [← sum_div,transform_pair χ hi,div_eq_iff hp,kappa] at hu
  unfold kappa3
  apply mul_left_cancel₀ hp
  rw [sub_eq_iff_eq_add.mp hu]
  field_simp
  ring

#print axioms phase_pair
#print axioms transform_pair
#print axioms unit_eval
#print axioms unit_fourier
#print axioms shared_zero_exact
end PrimeGap37.PreW
end

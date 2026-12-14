import Target168PeriodFrontPhysical
import Target168PeriodFrontGram

/-! target168_periodfront_window.md §16. The two separate axes of the signed
input, before and after the second Poisson summation. -/
noncomputable section
open Finset
namespace PrimeGap37.PeriodFront.Window

theorem local_zero (M : ℕ) (η : Points) (d : ℕ) : local_sum M η d 0 = zero_factor M := by
  refine prod_congr rfl fun p hp => ?_
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  simp only [prime_factor,dite_eq_left (Nat.prime_of_mem_primeFactors hp),
    Int.cast_zero,mul_zero,zero_div]

theorem completed_zero {M d c e E : ℕ} [NeZero (c*e)]
    (hL : Squarefree (M*d)) (hE : E.Coprime (M*d)) (hC : (c*e).Coprime (M*d))
    (n₀ : ZMod (c*e)) (A ρ : Points)
    (hA : ∀ p ∈ (M*d).primeFactors, IsUnit (A p))
    {B : ℤ} (hB : (E:ℤ)∣B) (hb : (M*d).Coprime (B/(E:ℤ)).natAbs) :
    ‖completed M d c e E n₀ A ρ B 0‖^2 = ((M*d:ℕ):ℝ)⁻¹ := by
  rw [completed_eq hL hE hC (Nat.ModEq.refl d) n₀ A ρ hA hB hb,
    mul_zero,local_zero,local_zero,norm_mul,line_norm,one_mul,norm_mul,mul_pow,
    zero_factor_energy hL.of_mul_right,zero_factor_energy hL.of_mul_left,
    Nat.cast_mul,mul_inv_rev]

theorem normalized_zero {M d c e E : ℕ} [NeZero (c*e)]
    (hL : Squarefree (M*d)) (hE : E.Coprime (M*d)) (hC : (c*e).Coprime (M*d))
    (n₀ : ZMod (c*e)) (A ρ : Points)
    (hA : ∀ p ∈ (M*d).primeFactors, IsUnit (A p))
    {B : ℤ} (hB : (E:ℤ)∣B) (hb : (M*d).Coprime (B/(E:ℤ)).natAbs)
    {N : ℝ} (hN : 0≤N) :
    ‖((N/((c*e:ℕ)*Real.sqrt (M*d:ℕ)):ℝ):ℂ) * completed M d c e E n₀ A ρ B 0‖ =
      N/(((c*e:ℕ):ℝ)*(M*d:ℕ)) := by
  have hz := completed_zero hL hE hC n₀ A ρ hA hB hb
  have hu : ‖completed M d c e E n₀ A ρ B 0‖ = (Real.sqrt (M*d:ℕ))⁻¹ := by
    rw [← Real.sqrt_inv,← hz,Real.sqrt_sq (norm_nonneg _)]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),hu,
    ← div_eq_mul_inv,div_div, mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)]

theorem diagonal_count {a b : ℕ} (hab : a.Coprime b) (hb : 0<b)
    {H : ℝ} (hH : 0<H) (S : Finset (ℤ × ℤ))
    (hS : ∀ t ∈ S, t.1≠0 ∧ |(t.1:ℝ)|≤H ∧ t.1*a-t.2*b=0) :
    (S.card:ℝ)≤2*(H/b) := by
  let f (t : ℤ × ℤ) := t.1/(b:ℤ)
  have hp : (b:ℤ)≠0 := by exact_mod_cast hb.ne'
  have ht (t : ℤ × ℤ) (h : t∈S) : t.1=b*f t ∧ t.2=a*f t := by
    obtain ⟨k,h₁,h₂⟩ :=
      (Gram.det_zero_iff (u:=(0,t.1,t.2)) hab.symm.isCoprime hp).mp (hS t h).2.2
    change t.1=(b:ℤ)*k at h₁
    change t.2=(a:ℤ)*k at h₂
    have he : f t = k := by rw [show f t = t.1/(b:ℤ) from rfl,h₁,Int.mul_ediv_cancel_left _ hp]
    exact he.symm ▸ ⟨h₁,h₂⟩
  have hi : Set.InjOn f (S:Set (ℤ × ℤ)) := by
    intro t h u h' he
    exact Prod.ext ((ht t h).1.trans ((congrArg (fun z => (b:ℤ)*z) he).trans (ht u h').1.symm))
      ((ht t h).2.trans ((congrArg (fun z => (a:ℤ)*z) he).trans (ht u h').2.symm))
  rw [← card_image_of_injOn hi]
  refine signed_support hb hH _ ?_
  intro n hn
  obtain ⟨t,ht',rfl⟩ := mem_image.mp hn
  have he := (ht t ht').1
  have hh := (hS t ht').2.1
  rw [he,Int.cast_mul,Int.cast_natCast] at hh
  exact ⟨right_ne_zero_of_mul (he.symm.trans_ne (hS t ht').1),hh⟩

#print axioms local_zero
#print axioms completed_zero
#print axioms normalized_zero
#print axioms diagonal_count
#print axioms Gram.det_zero_iff
end PrimeGap37.PeriodFront.Window


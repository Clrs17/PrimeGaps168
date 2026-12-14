import Target168PreWCrt
import Target168ExtHRam
/-! Both exterior transforms and the shared zero mode for c=0,
in the normalization of PreCenter.sliceCost. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreW
open RoughInitial ExtW6 PreCenter
set_option maxHeartbeats 2000000

theorem transform_zero_abs {q : ℕ} [NeZero q] (hq : Squarefree q)
    (χ : AddChar (ZMod q) ℂ) (hi : Function.Injective χ) (A : Root q) :
    ‖transform3 χ A 0‖ ≤ 1/(q:ℝ) := by
  unfold transform3 trace3
  simp only [phase_zero,mul_one]
  rw [← sum_div]
  change ‖(∑ h, complete χ ((Equiv.mulLeft A) h) 1 1 1)/(q:ℂ)‖ ≤ _
  have h := ExtH.norm_ram_le_gcd hq χ hi 1
  simp only [Int.cast_one,Int.natAbs_one,Nat.gcd_one_right,Nat.cast_one] at h
  rw [Equiv.sum_comp (Equiv.mulLeft A) (fun B => complete χ B 1 1 1),complete_all,
    norm_div,norm_mul,norm_mul,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [norm_nonneg (ram χ 1),mul_nonneg (norm_nonneg (ram χ 1))
    (show 0 ≤ 1 - ‖ram χ 1‖^2 by nlinarith [norm_nonneg (ram χ 1)])]

theorem corr_abs {q : ℕ} [NeZero q] (hq : Squarefree q)
    (χ : AddChar (ZMod q) ℂ) (hi : Function.Injective χ) (A B : Root q)
    (a b : ℕ) (he : (A:ZMod q)*a=(B:ZMod q)*b) (hb : b.Coprime q) :
    ‖corr χ A B‖ ≤ (4:ℝ)^q.primeFactors.card * Nat.gcd q ((a:ℤ)-b).natAbs := by
  let D := ((a:ℤ)-b).natAbs
  have hz : Nat.gcd q D ≠ 0 := (Nat.gcd_pos_of_pos_left _ (NeZero.pos q)).ne'
  have hf : (q.primeFactors.filter (fun p => p ∣ D)) = (Nat.gcd q D).primeFactors := by
    ext p
    simp only [mem_filter,Nat.mem_primeFactors,Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨h.1.1,⟨h.1.2.1,h.2⟩,hz⟩,fun h => ⟨⟨h.1,h.2.1.1,NeZero.ne q⟩,h.2.1.2⟩⟩
  rw [corr_prod hq χ hi A B a b he hb,norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (g:=fun p => 4 * (if p ∣ D then (p:ℝ) else 1)) ?_).trans_eq ?_
  · intro p hp
    have hh := Nat.prime_of_mem_primeFactors hp
    have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hh.one_le
    have h2 := kappa3_norm hh
    apply (norm_sub_le _ _).trans
    unfold D
    split <;> simp only [norm_zero,mul_one,mul_zero,Complex.norm_natCast] <;> linarith
  · rw [prod_mul_distrib,prod_const,← prod_filter,hf,← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree (hq.squarefree_of_dvd (Nat.gcd_dvd_left q D))]

theorem zero_product {w u v : ℕ} [NeZero w] [NeZero u] [NeZero v]
    (hw : Squarefree w) (hu : Squarefree u) (hv : Squarefree v)
    (χ : AddChar (ZMod w) ℂ) (ψ : AddChar (ZMod u) ℂ) (θ : AddChar (ZMod v) ℂ)
    (hχ : Function.Injective χ) (hψ : Function.Injective ψ) (hθ : Function.Injective θ)
    (A B : Root w) (C : Root u) (D' : Root v) (m n : ℕ)
    (hc : (A:ZMod w)*(m*u^3)=(B:ZMod w)*(n*v^3))
    (hb : Nat.Coprime (n*v^3) w) :
    ‖transform3 ψ C 0 * star (transform3 θ D' 0) * corr χ A B‖ ≤
      1/(u:ℝ)*(1/v)*((4:ℝ)^w.primeFactors.card * Nat.gcd w (D u v m n)) := by
  have h := corr_abs hw χ hχ A B (m*u^3) (n*v^3) (by push_cast; exact hc) hb
  simp only [Nat.cast_mul,Nat.cast_pow] at h
  rw [norm_mul,norm_mul,norm_star]
  exact mul_le_mul (mul_le_mul (transform_zero_abs hu ψ hψ C)
    (transform_zero_abs hv θ hθ D') (norm_nonneg _) (by positivity))
      h (norm_nonneg _) (by positivity)

#print axioms transform_zero_abs
#print axioms corr_abs
#print axioms zero_product
end PrimeGap37.PreW
end

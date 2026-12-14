import Target168PreZeroPhysical
/-! The c=0 term of the physical square. The same factorization
coefficient η and the same short sequence α occur on the two legs. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreCenter
open RoughInitial ExtW6 PreW
set_option maxHeartbeats 1800000

def legWeight (b g u s m : ℕ) (η : ℕ → ℕ → ℂ) (α : ℕ → ℂ) : ℂ :=
  if m.Coprime (b*(g*u)*s) then η (g*u) s * α m else 0

def origin (a P b g u v s m n : ℕ) (η : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (ψ0 : ℂ) :=
  (s:ℂ)*ψ0/((u:ℂ)*v*(s*g)) *
    (legWeight b g u s m η α * star (legWeight b g v s n η α)) *
    kernel0 (a*P) b u v (s*g) m n

theorem leg_bound (b g u s m : ℕ) (η : ℕ → ℕ → ℂ) (α : ℕ → ℂ) {L : ℝ}
    (hl : 0 ≤ L) (he : ‖η (g*u) s‖ ≤ L) (ha : ‖α m‖ ≤ L) :
    ‖legWeight b g u s m η α‖ ≤ L^2 := by
  unfold legWeight
  split
  · rw [norm_mul,sq]; exact mul_le_mul he ha (norm_nonneg _) hl
  · rw [norm_zero]; positivity

theorem origin_bound (a P b g u v s m n : ℕ) (η : ℕ → ℕ → ℂ) (α : ℕ → ℂ)
    (ψ0 : ℂ) {L Hb : ℝ} (hl : 0 ≤ L) (hh : 0 ≤ Hb)
    (hg : 0 < g) (hu : 0 < u) (hv : 0 < v) (hs : 0 < s)
    (he : ‖η (g*u) s‖ ≤ L) (hf : ‖η (g*v) s‖ ≤ L)
    (ha : ‖α m‖ ≤ L) (hb : ‖α n‖ ≤ L)
    (hψ : ‖ψ0‖ ≤ L*Hb) (hω : (4:ℝ)^(s*g).primeFactors.card ≤ L) :
    ‖origin a P b g u v s m n η α ψ0‖ ≤
      L^6 * (Hb/((g:ℝ)*u^2*v^2)) * Nat.gcd (s*g) (D u v m n) := by
  rw [origin,norm_mul,norm_mul,norm_div,norm_mul,norm_mul,norm_mul,norm_mul,
    norm_mul,norm_star]
  simp only [Complex.norm_natCast]
  have h1 := mul_le_mul (leg_bound b g u s m η α hl he ha) (leg_bound b g v s n η α hl hf hb)
    (norm_nonneg _) (sq_nonneg _)
  have h2 := (kernel0_bound (a*P) b u v (s*g) m n).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hω (Nat.cast_nonneg _))
      (by positivity))
  have h3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hψ (Nat.cast_nonneg s))
    (show 0 ≤ (u:ℝ)*v*(s*g) by positivity)
  refine (mul_le_mul (mul_le_mul h3 h1 (by positivity) (by positivity))
    h2 (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp

#print axioms leg_bound
#print axioms origin_bound

end PrimeGap37.PreCenter
end

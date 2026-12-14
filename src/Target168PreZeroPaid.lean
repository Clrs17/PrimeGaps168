import Target168PreZeroReal
/-! Both central rows now on the original s,r,r',m,n ordered sum.
η includes the family cut, modulus sign and seventh divisor weight. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreCenter
open RoughInitial ExtW6 PreW
set_option maxHeartbeats 1800000

open ExtV ExtVRows RoughContinuous SixthRows SwitchSixthAudit

theorem zero_paid {x H u s l q m v d V K L : ℝ} (hx : 1 ≤ x)
    (hw : Shape H u s) (hb : ExtV.Box H u s l q m v d)
    (p : Peeled) (hp : PeeledOK p) (hS : V ≤ x^s) (hk : 1 ≤ K)
    (A : Band (x^q/x^p.B) V (x^m) K)
    (a P b : ℕ) (η : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (ψ0 : ℂ) (hl : 0 ≤ L)
    (hψ : ‖ψ0‖ ≤ L*Hb x q m p.P truncEps)
    (he : ∀ s ∈ A.S, ∀ r ∈ A.R s, ‖η r s‖ ≤ L)
    (ha : ∀ m ∈ A.I, ‖α m‖ ≤ L)
    (hω : ∀ s ∈ A.S, ∀ r ∈ A.R s, ∀ g : ℕ, g ∣ r → (4:ℝ)^(s*g).primeFactors.card ≤ L) :
    rowContribution x q m p.A p.B p.P truncEps ‖A.raw a P b η α ψ0‖ ≤
      L^3 * (2 * Real.sqrt (262144*K) * x ^ (-saving - (5*p.B/2 + (p.P-p.A)))) := by
  have hx0 := zero_lt_one.trans_le hx
  have hh : 0 ≤ Hb x q m p.P truncEps := by unfold Hb H0; positivity
  have hF : 0 ≤ prefactor x q m p.A p.B p.P truncEps := by rw [prefactor_eq hx0]; positivity
  have h := central_rows hx hw hb p hp A.vpos hS hk (commonSet A.S A.R)
    (fun _ hg => A.physical hg) (fun _ hg => (A.g_cap hg).2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (pow_nonneg hl 3))
  unfold rowContribution
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (A.raw_bound a P b η α ψ0 hl hh hψ he ha hω)) hF).trans_eq ?_
  rw [show L^6=(L^3)^2 by ring,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  ring
#print axioms zero_paid

end PrimeGap37.PreCenter
end


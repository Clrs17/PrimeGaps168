import Target168PreCenterPrice
import Target168ExtVRowsShell
import Target168ExtVThreeSmooth
/-! rows §1. Both exponent columns for the physical pre-factor.
No independent central T₂ estimate is assumed in 'central_rows'. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreCenter
open ExtV ExtVRows RoughContinuous SixthRows SwitchSixthAudit
set_option maxHeartbeats 1200000

theorem centre_power {x : ℝ} (hx : 0 < x) (q m v d s : ℝ) (p : Peeled)
    (t : Bool) :
    prefactor x q m p.A p.B p.P truncEps *
      Real.sqrt (Hb x q m p.P truncEps * (x^q/x^p.B) *
        (if t then x^m*x^s else (x^m)^2)) =
      x ^ termExp q m v d s (if t then .centre1 else .centre2) p := by
  rw [prefactor_eq hx]
  have h : Hb x q m p.P truncEps = x ^ logHb q m p.P truncEps := by
    unfold Hb H0 logHb logH0
    rw [← Real.rpow_add hx,← Real.rpow_sub hx]
  rw [h, ← Real.rpow_sub hx, ← Real.rpow_add hx]
  cases t
  · simp only [Bool.false_eq_true,↓reduceIte,termExp]
    rw [sq,← Real.rpow_add hx,← Real.rpow_add hx,sqrt_rpow hx.le,← Real.rpow_add hx]
    congr 1
    unfold prefactorExp logHb logH0
    ring
  · simp only [↓reduceIte,termExp]
    rw [← Real.rpow_add hx,← Real.rpow_add hx,sqrt_rpow hx.le,← Real.rpow_add hx]
    congr 1
    unfold prefactorExp logHb logH0
    ring

theorem central_rows {x H u s l q m v d V K : ℝ} (hx : 1 ≤ x)
    (hw : Shape H u s) (hb : ExtV.Box H u s l q m v d)
    (p : Peeled) (hp : PeeledOK p) (hV : 0 < V) (hS : V ≤ x^s) (hk : 1 ≤ K)
    (G : Finset ℕ) (A : ∀ g, g ∈ G → Slice g (x^m) V K)
    (hG : ∀ g ∈ G, (g:ℝ) ≤ 2*(x^q/x^p.B)/V) :
    rowContribution x q m p.A p.B p.P truncEps
      (∑ g : G, sliceCost (A g.val g.property) (Hb x q m p.P truncEps)) ≤
    2 * Real.sqrt (262144*K) * x ^ (-saving - (5*p.B/2 + (p.P-p.A))) := by
  have hx0 := zero_lt_one.trans_le hx
  have hk0 : 0 < K := zero_lt_one.trans_le hk
  have hh : 0 ≤ Hb x q m p.P truncEps := by unfold Hb H0; positivity
  have hF : 0 ≤ prefactor x q m p.A p.B p.P truncEps := by rw [prefactor_eq hx0]; positivity
  have h := summed_g G A hh (by positivity) hV hk (by positivity) hS hG
  unfold rowContribution
  apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) hF).trans
  let Z := Hb x q m p.P truncEps * (x^q/x^p.B)
  rw [show 262144*K*Hb x q m p.P truncEps*(x^q/x^p.B)*((x^m)^2 + x^m*x^s) =
    262144*K*(Z*(x^m*x^s)+Z*(x^m)^2) by unfold Z; ring,Real.sqrt_mul (by positivity)]
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hsub {a b : ℝ} (ha : 0 ≤ a) (hb' : 0 ≤ b) :
      Real.sqrt (a+b) ≤ Real.sqrt a + Real.sqrt b := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    rw [add_sq,Real.sq_sqrt ha,Real.sq_sqrt hb']
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hsub (by positivity) (by positivity)) (Real.sqrt_nonneg _)) hF).trans ?_
  rw [mul_left_comm, mul_add]
  dsimp only [Z]
  rw [show prefactor x q m p.A p.B p.P truncEps *
      Real.sqrt (Hb x q m p.P truncEps * (x^q/x^p.B) * (x^m*x^s)) =
        x ^ termExp q m v d s .centre1 p from centre_power hx0 q m v d s p true,
      show prefactor x q m p.A p.B p.P truncEps *
      Real.sqrt (Hb x q m p.P truncEps * (x^q/x^p.B) * (x^m)^2) =
        x ^ termExp q m v d s .centre2 p from centre_power hx0 q m v d s p false]
  have h1 := Real.rpow_le_rpow_of_exponent_le hx (term_le hw hb .centre1 hp)
  have h2 := Real.rpow_le_rpow_of_exponent_le hx (term_le hw hb .centre2 hp)
  simp only [paidOf] at h1 h2
  exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Real.sqrt_nonneg _)).trans_eq (by ring)

#print axioms centre_power
#print axioms central_rows
end PrimeGap37.PreCenter
end

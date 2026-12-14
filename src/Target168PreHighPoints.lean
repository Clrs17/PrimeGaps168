import Target168PreHighGroup
import Target168PreHighLinear
/-! Replace the signed modulus expression by a single exact sum over
original points. No choice after the absolute-value linearisation. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT PrePoisson
variable {X : ℕ} {H u s l m : ℝ} {Q : Finset ℕ+}

namespace Family
def summand (Q : Finset ℕ+) (a : ℕ) (ms : Finset ℕ+) (α : ℕ+ → ℂ)
    (x y z : FreeAxis) (X : ℕ) (p : Q × Fourier) :=
  phaseWeight p.1.val (trueClass p.1.val a ms α x y z (trunc X)) *
    fullMode p.1.val a ms α x y z p.2

theorem sum_points (Q : Finset ℕ+) (a : ℕ) (ms : Finset ℕ+) (α : ℕ+ → ℂ)
    (x y z : FreeAxis) (X : ℕ) :
    (∑ q ∈ Q, ExtH.tau q ^ 7 * ‖trueClass q a ms α x y z (trunc X)‖) =
    ‖∑ p ∈ points X Q x y z, summand Q a ms α x y z X p‖ := by
  rw [before_sign,points,sum_biUnion]
  · simp only [sum_product,sum_singleton,summand]
    rw [sum_attach Q (fun q => ∑ h ∈ modes X q x y z,
      phaseWeight q (trueClass q a ms α x y z (trunc X)) * fullMode q a ms α x y z h)]
  · intro q _ q' _ hn
    exact disjoint_left.mpr fun _ hp hp' => hn
      ((mem_singleton.mp (mem_product.mp hp).1).symm.trans (mem_singleton.mp (mem_product.mp hp').1))

theorem phase_weight_cap {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ+), q.val ≤ X^2 → ∀ z : ℂ,
      ‖phaseWeight q z‖ ≤ (X:ℝ)^ε := by
  filter_upwards [tau_cap 2 _ (show 0 < ε/7 by positivity),eventually_gt_atTop 1] with X h hx
  intro q hq z
  refine (phase_cap _ _).trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) (h q.val hq) 7).trans_eq ?_)
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

#print axioms sum_points
#print axioms phase_weight_cap
end Family

end PrimeGap37.PreDiv
end


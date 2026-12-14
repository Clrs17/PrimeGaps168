import Target168PreRowsAxisJet
import Target168PreRowsPhysicalLoss
/-! The compact extension is one physical function for each triple h.
Its Fourier norm is bounded by a fixed cutoff factor times the product
of the original three axis seminorm bounds and N₁N₂N₃/Q². -/
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical SchwartzMap ContDiff FourierTransform
namespace PrimeGap37.PreProfile
open PreDiv PrePoisson ExtT ExtV ExtVRows PreTV
set_option maxHeartbeats 3000000


def fee (w : Cutoff) := normFee * 8^3 * cap w.A * (5*D w^3)^3

theorem fee_nn (w : Cutoff) : 0 ≤ fee w := by
  have h := normFee_pos
  have h₁ := cap_nn w.A
  have h₂ := D_one w
  unfold fee
  positivity

def mass (Z : Physical) (x y z : FreeAxis) := x.N*y.N*z.N/(Z.Q:ℝ)^2

theorem mass_nn (Z : Physical) (x y z : FreeAxis) : 0 ≤ mass Z x y z :=
  div_nonneg (mul_nonneg (mul_nonneg x.hn.le y.hn.le) z.hn.le) (sq_nonneg _)

def extension (w : Cutoff) (Z : Physical) (x y z : FreeAxis) (h : Fourier) : ℝ → ℂ :=
  fun d => (mass Z x y z:ℂ) * ((⇑w.A) * factor w x h.h₁ Z.Q *
    factor w y h.h₂ Z.Q * factor w z h.h₃ Z.Q) d

theorem extension_eq (w : Cutoff) (Z : Physical) (x y z : FreeAxis) (h : Fourier)
    (d : ℝ) (hl : 1 ≤ d) (hu : d ≤ 2) :
    extension w Z x y z h d = shapeAt x y z h (d*Z.Q) := by
  have hd : d ∈ annulus := ⟨by linarith,by linarith⟩
  simp only [extension,mass,Pi.mul_apply,factor_eq w _ _ _ hd,w.val d hl hu,shapeAt,
    Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_mul,mul_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem extension_supp (w : Cutoff) (Z : Physical) (x y z : FreeAxis) (h : Fourier) :
    Function.support (extension w Z x y z h) ⊆ annulus := by
  intro d hd
  apply w.supp
  intro he
  exact hd (by simp only [extension,Pi.mul_apply,he,zero_mul,mul_zero])

theorem extension_fee (w : Cutoff) (Z : Physical) (x y z : FreeAxis) (h : Fourier)
    {B₁ B₂ B₃ : ℝ} (h₁ : 0 ≤ B₁) (h₂ : 0 ≤ B₂) (h₃ : 0 ≤ B₃)
    (hx : axisBound x B₁) (hy : axisBound y B₂) (hz : axisBound z B₃) :
    ∃ φ : 𝓢(ℝ,ℂ), (∀ d : ℝ, 1 ≤ d → d ≤ 2 → φ d = shapeAt x y z h (d*Z.Q)) ∧
      loss3 φ ≤ fee w * B₁ * B₂ * B₃ * mass Z x y z := by
  let T := 5*D w^3
  let K := mass Z x y z * (8*(8*(8*cap w.A*(T*B₁))*(T*B₂))*(T*B₃))
  have he (d : ℝ) (hd : d ∈ annulus) : Jet (extension w Z x y z h) d K := by
    have ha : Jet w.A d (cap w.A) :=
      ⟨w.A.smooth ⊤,cap_nn _,cap_bound w.A d⟩
    have hb := ha.mul (factor_bound w x h.h₁ Z.Q hd h₁ hx)
    have hc := hb.mul (factor_bound w y h.h₂ Z.Q hd h₂ hy)
    have hh := (hc.mul (factor_bound w z h.h₃ Z.Q hd h₃ hz)).scale (mass Z x y z:ℂ)
    rw [Complex.norm_real,Real.norm_of_nonneg (mass_nn _ _ _ _)] at hh
    exact hh
  have hl := he 1 (show (1:ℝ) ∈ annulus from ⟨by norm_num,by norm_num⟩)
  have hs := extension_supp w Z x y z h
  have hc : HasCompactSupport (extension w Z x y z h) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  let φ := hc.toSchwartzMap hl.smooth
  exact ⟨φ,extension_eq w Z x y z h,
    (physical_loss φ hs hl.nn (fun d hd => (he d hd).bound)).trans_eq
      (by unfold K T fee;ring)⟩

end PrimeGap37.PreProfile
end

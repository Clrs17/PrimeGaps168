import Target168PreRowsCompose
/-! Use the genuine signed Fourier coordinate in each scaled axis. There
is no lower bound on |h| and no restriction on the size of h here. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical SchwartzMap ContDiff FourierTransform
namespace PrimeGap37.PreProfile
open PreDiv PrePoisson ExtT ExtV ExtVRows PreTV
set_option maxHeartbeats 3000000


def D (w : Cutoff) := 1+3*cap w.R

theorem D_one (w : Cutoff) : 1 ≤ D w :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (cap_nn w.R))

def scaled (w : Cutoff) (κ : ℝ) := fun d => κ*w.R d

theorem ratio (w : Cutoff) (κ : ℝ) {d : ℝ} (hd : d ∈ annulus) (j : ℕ) (hj : j ≤ 3) :
    ‖iteratedDeriv j (scaled w κ) d‖ ≤ D w * |scaled w κ d| := by
  have hp : 0 < d := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hd.1
  have h₀ : 0 ≤ cap w.R := cap_nn _
  have h₁ : cap w.R * |d| ≤ D w := by
    rw [abs_of_pos hp,D]
    nlinarith [hd.2]
  unfold scaled
  rw [iteratedDeriv_const_mul_field κ w.R,norm_mul,Real.norm_eq_abs,w.inv _ hd,
      ← div_eq_mul_inv,abs_div,← mul_div_assoc,le_div_iff₀ (abs_pos.mpr hp.ne'),mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (cap_bound w.R d j hj) (abs_nonneg d)) (abs_nonneg κ)) ?_
  rw [mul_comm (D w)]
  exact mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)

def factor (w : Cutoff) (x : FreeAxis) (k : ℤ) (Q : ℝ) : ℝ → ℂ :=
  x.ft ∘ scaled w ((k:ℝ)*x.N/Q)

def axisBound (x : FreeAxis) (B : ℝ) :=
  ∀ j : ℕ, j ≤ 3 → SchwartzMap.seminorm ℝ j j (𝓕 x.F) ≤ B

theorem factor_bound (w : Cutoff) (x : FreeAxis) (k : ℤ) (Q : ℝ)
    {d B : ℝ} (hd : d ∈ annulus) (hb : 0 ≤ B) (hf : axisBound x B) :
    Jet (factor w x k Q) d (5*D w^3*B) :=
  chain_bound (g:=𝓕 x.F) (D_one w) hb hf
    (contDiff_const.mul (w.R.smooth ⊤)) (ratio w ((k:ℝ)*x.N/Q) hd)

theorem factor_eq (w : Cutoff) (x : FreeAxis) (k : ℤ) (Q : ℝ)
    {d : ℝ} (hd : d ∈ annulus) :
    factor w x k Q d = x.ft ((k:ℝ)*x.N/(d*Q)) := by
  rw [factor,Function.comp_apply,scaled,w.inv _ hd]
  congr 1
  rw [← div_eq_mul_inv,div_div,mul_comm Q]

end PrimeGap37.PreProfile
end

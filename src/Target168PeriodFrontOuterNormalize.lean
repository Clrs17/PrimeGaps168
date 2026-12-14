import Target168PeriodFrontOuterFinite
import Target168PeriodFrontOuterProfile

/-! target168_periodfront_outer.md §§8–9. The closing scale at the
actual first frequency band. -/
noncomputable section
open Finset Filter PrimeGap186
open scoped SchwartzMap FourierTransform
namespace PrimeGap37.PeriodFront.Outer
open Opening Sieved

theorem discard_tail {C D : ℝ} (hc : 1≤C) (hd : 0≤D) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ (M N R : ℝ), 0<M → 0<N → 0<R →
      x/C≤M*N → R≤x^(-0.000001:ℝ)*N →
      D/x^103 ≤ M*N^2/R*(Real.log x)^(-A) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),log_power 0 0.000001 C D A 0
    (by norm_num) (zero_lt_one.trans_le hc)] with x hx hp
  intro M N R hm hn hr hl hR
  rw [Real.rpow_zero,mul_one,pow_zero,mul_one] at hp
  refine (div_le_self hd (one_le_pow₀ hx)).trans
    ((le_mul_of_one_le_right hd hx).trans (hp.trans ?_))
  have hlog := Real.log_nonneg hx
  exact mul_le_mul_of_nonneg_right
    (diagonal_scale (zero_lt_one.trans_le hx) hm hn hr hl hR) (by positivity)

theorem finite_scale {C X L H M N R E Y : ℝ} {P : ℕ} (A : ℝ)
    (hm : 0<M) (hn : 0<N) (hr : 0<R) (hl : 0<L)
    (hh : 0≤H) (hscale : M*N≤C*X)
    (he : E ≤ M*N^2/R*L^(-(2*A+(P:ℝ))))
    (ht : Y ≤ M*N^2/R*L^(-(2*A+(P:ℝ)))) :
    Real.sqrt (2*H*R*M*L^P*(E+Y)) ≤ C*Real.sqrt (4*H)*X/L^A := by
  have h := square_root (Q:=2) (E:=0) (P:=P) (J:=H*M*L^P) (r:=2*R)
    (Z:=E+Y) A hm hn hr hl hh (by norm_num) le_rfl (by positivity) (by positivity)
    hscale le_rfl le_rfl ((add_le_add he ht).trans_eq (by ring))
  rw [show 2*R*(H*M*L^P)=2*H*R*M*L^P by ring,show 2*H*2=4*H by ring,
    mul_zero,Real.sqrt_zero,add_zero] at h
  exact h

#print axioms discard_tail
#print axioms finite_scale
end PrimeGap37.PeriodFront.Outer

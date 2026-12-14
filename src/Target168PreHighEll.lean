import Target168PreHighExchange
/-! The signed common product ℓ, its exact removed factor P and the
cutoff of the original Fourier box, before smoothing in ℓ. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT PrePoisson
variable {X : ℕ} {H u s l m : ℝ} {Q : Finset ℕ+}

def ell (t : Triple) (h : Fourier) : ℤ := h.h₁*h.h₂*h.h₃ / (P t:ℤ)

theorem residual_mul {t : Triple} {h : Fourier} (hd : divides t h) :
    P t * residualAbs t h = h.h₁.natAbs*h.h₂.natAbs*h.h₃.natAbs := by
  unfold P residualAbs
  calc
    _ = (t.1.val*(h.h₁.natAbs/t.1.val))*(t.2.1.val*(h.h₂.natAbs/t.2.1.val))*
      (t.2.2.val*(h.h₃.natAbs/t.2.2.val)) := by ring
    _ = _ := by rw [Nat.mul_div_cancel' hd.1,Nat.mul_div_cancel' hd.2.1,Nat.mul_div_cancel' hd.2.2]

theorem ell_mul {t : Triple} {h : Fourier} (hd : divides t h) :
    (P t:ℤ)*ell t h = h.h₁*h.h₂*h.h₃ := by
  have hd' : P t ∣ (h.h₁*h.h₂*h.h₃).natAbs :=
    ⟨residualAbs t h,by simp only [Int.natAbs_mul,residual_mul hd]⟩
  exact Int.mul_ediv_cancel' (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd'))

theorem ell_abs {t : Triple} {h : Fourier} (hd : divides t h) :
    (ell t h).natAbs = residualAbs t h := by
  have hh := congrArg Int.natAbs (ell_mul hd)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at hh
  exact Nat.eq_of_mul_eq_mul_left (P_pos t) (hh.trans (residual_mul hd).symm)

theorem ell_box {x y z : FreeAxis} {t : Triple} {q : ℕ+} {h : Fourier}
    (hh : h ∈ Family.window X q x y z t) :
    ell t h ≠ 0 ∧
    |(ell t h:ℝ)| * P t * (x.N*y.N*z.N) ≤ (trunc X * scale q)^3 := by
  obtain ⟨hu,hd,_⟩ := mem_filter.mp hh
  obtain ⟨h1,h2,h3⟩ := mem_modes.mp hu
  refine ⟨fun he => (mul_ne_zero (mul_ne_zero h.nz₁ h.nz₂) h.nz₃)
    (by rw [← ell_mul hd,he,mul_zero]),?_⟩
  have h0 : 0 ≤ trunc X * scale q := by unfold trunc scale; positivity
  have hl (a : FreeAxis) (r : ℤ) (hr : r ∈ ExtH.freqBox (a.len q (trunc X))) :
      |(r:ℝ)| * a.N ≤ trunc X * scale q :=
    (le_div_iff₀ a.hn).mp (by simpa only [Int.cast_abs,FreeAxis.len] using (ExtH.mem_freqBox.mp hr).2)
  have hA := x.hn
  have hB := y.hn
  have hC := z.hn
  have he := congrArg (fun n : ℤ => |(n:ℝ)|) (ell_mul hd)
  simp only [Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast] at he
  rw [mul_comm _ (P t:ℝ),he]
  have h' := mul_le_mul (mul_le_mul (hl _ _ h1) (hl _ _ h2) (by positivity) h0)
    (hl _ _ h3) (by positivity) (mul_nonneg h0 h0)
  exact le_trans (le_of_eq (by ring)) (h'.trans_eq (by ring))

#print axioms residual_mul
#print axioms ell_mul
#print axioms ell_abs
#print axioms ell_box

end PrimeGap37.PreDiv
end

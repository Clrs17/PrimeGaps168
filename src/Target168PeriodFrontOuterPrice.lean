import Target168PeriodFrontOuterBox

/-! target168_periodfront_outer.md §5. Scalar absorption for the actual
zero displacement and the long coefficient square. -/
noncomputable section
open Finset Filter PrimeGap186
namespace PrimeGap37.PeriodFront.Outer

theorem log_power (ρ δ C D A : ℝ) (l : ℕ) (hρ : ρ<δ) (hC : 0<C) :
    ∀ᶠ x : ℝ in atTop, D*x*x^ρ*(Real.log x)^l ≤
      x/C*x^δ*(Real.log x)^(-A) := by
  have hs := ((isLittleO_log_rpow_rpow_atTop ((l:ℝ)+A) (sub_pos.mpr hρ)).const_mul_left
    (C*D)).eventuallyLE
  filter_upwards [hs,eventually_gt_atTop (1:ℝ)] with x hx hx'
  have hp := zero_lt_one.trans hx'
  have hl := Real.log_pos hx'
  have h : C*D*(Real.log x)^((l:ℝ)+A) ≤ x^(δ-ρ) := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hp _)] at hx
    exact (le_abs_self _).trans hx
  have hL : (Real.log x)^((l:ℝ)+A) * (Real.log x)^(-A) = (Real.log x)^l := by
    rw [← Real.rpow_add hl,show (l:ℝ)+A+(-A)=(l:ℝ) by ring,Real.rpow_natCast]
  calc
    _ = x/C*x^ρ*(C*D*(Real.log x)^((l:ℝ)+A))*(Real.log x)^(-A) := by
      rw [← hL]
      field_simp
    _ ≤ x/C*x^ρ*x^(δ-ρ)*(Real.log x)^(-A) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
    _ = _ := by rw [mul_assoc (x/C),← Real.rpow_add hp,show ρ+(δ-ρ)=δ by ring]

theorem diagonal_scale {x M N R C : ℝ} (hx : 0<x) (hM : 0<M) (hN : 0<N)
    (hR : 0<R) (hl : x/C ≤ M*N) (hr : R ≤ x^(-0.000001:ℝ)*N) :
    x/C*x^(0.000001:ℝ) ≤ M*N^2/R := by
  rw [Real.rpow_neg hx.le,inv_mul_eq_div] at hr
  have hd := (le_div_iff₀ (Real.rpow_pos_of_pos hx _)).mp hr
  calc
    _ ≤ M*N*x^(0.000001:ℝ) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ ≤ _ := by
      rw [le_div_iff₀ hR]
      convert mul_le_mul_of_nonneg_left hd (mul_nonneg hM.le hN.le) using 1 <;> ring

theorem log_factor {X U V F x : ℝ} (hlog : 1 ≤ Real.log x)
    (hU : 1≤U) (hV : 1≤V) (hu : U≤x) (hv : V≤x)
    (hX : 0≤X) (hc : X≤F*x) (hs : V*U^2≤x) :
    X*(1+Real.log V)*(1+Real.log U)^2*(2+Real.log U)+V*U^2 ≤
      (24*F+1)*x*(Real.log x)^4 := by
  have hl := zero_le_one.trans hlog
  have hx := zero_lt_one.trans_le (hU.trans hu)
  have lv := Real.log_nonneg hV
  have lu := Real.log_nonneg hU
  have hv' : 1+Real.log V ≤ 2*Real.log x := by
    linarith only [hlog,Real.log_le_log (zero_lt_one.trans_le hV) hv]
  have hu' : 1+Real.log U ≤ 2*Real.log x := by
    linarith only [hlog,Real.log_le_log (zero_lt_one.trans_le hU) hu]
  have hu'' : 2+Real.log U ≤ 3*Real.log x := by linarith only [hu',hlog]
  have hf := hX.trans hc
  have hpow := one_le_pow₀ (n:=4) hlog
  calc
    _ ≤ (F*x)*(2*Real.log x)*(2*Real.log x)^2*(3*Real.log x)+x*(Real.log x)^4 := by
      refine add_le_add ?_ (hs.trans (le_mul_of_one_le_right hx.le hpow))
      exact mul_le_mul (mul_le_mul (mul_le_mul hc hv' (by positivity) hf)
        (pow_le_pow_left₀ (by positivity) hu' _) (sq_nonneg _) (by positivity))
        hu'' (by positivity) (by positivity)
    _ = _ := by ring

theorem diagonal_envelope {X U V F x K W B ρ : ℝ} {k : ℕ}
    (hx : 0<x) (hρ : 0≤ρ) (hK : 0<K) (_hW : 0≤W) (hB : 0≤B)
    (hlog : 1 ≤ Real.log x) (hU : 1≤U) (hV : 1≤V) (hu : U≤x) (hv : V≤x)
    (hX : 0≤X) (hF : 0<F) (hc : X≤F*x) (hs : V*U^2≤x) :
    K * (W*(Real.log x)^k)^2 * B * X^ρ *
      (X*(1+Real.log V)*(1+Real.log U)^2*(2+Real.log U)+V*U^2) ≤
    (K*W^2*B*F^ρ*(24*F+1))*x*x^ρ*(Real.log x)^(2*k+4) := by
  have hl := zero_le_one.trans hlog
  have hf := log_factor hlog hU hV hu hv hX hc hs
  have hv' := Real.log_nonneg hV
  have hu' := Real.log_nonneg hU
  calc
    _ ≤ K * (W*(Real.log x)^k)^2 * B * (F*x)^ρ * ((24*F+1)*x*(Real.log x)^4) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hX hc hρ) (by positivity)) hf (by positivity) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hF.le hx.le,pow_add,Nat.mul_comm 2 k,pow_mul]
      ring

theorem cap_level {x : ℕ} (hx : 1<x) {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    1 ≤ (⌊(x:ℝ)^t⌋₊:ℝ) ∧ (⌊(x:ℝ)^t⌋₊:ℝ) ≤ x := by
  have h1 : (1:ℝ)<x := by exact_mod_cast hx
  have h0 := zero_lt_one.trans h1
  have hm := Real.one_le_rpow h1.le ht
  have hh := (Real.rpow_le_rpow_of_exponent_le h1.le ht').trans_eq (Real.rpow_one _)
  refine ⟨?_,(Nat.floor_le (zero_le_one.trans hm)).trans hh⟩
  have h : 1 ≤ ⌊(x:ℝ)^t⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hm)
  exact_mod_cast h

theorem long_energy {x M c C W : ℝ} {k : ℕ} {α : ℕ →₀ ℂ}
    (hc : 0<c) (hC : 1≤C) (hW : 0≤W) (hlog : 1≤Real.log x)
    (hM : 1≤M) (hm : (top C M:ℝ) ≤ x^(2:ℝ)) (hx : 0<x)
    (h : supported x M c C W k α) :
    (∑ m ∈ α.support, ‖α m‖^2) ≤
    W^2 * (Real.log x ^ k)^2 * ((C+1)*M) *
      (3*Real.log x)^(2^(2*k)-1:ℕ) := by
  have hl := zero_le_one.trans hlog
  have htop := top_bounds hC hM
  have h₁ := hM.trans htop.1
  have hl₁ := Real.log_nonneg h₁
  have hu := Real.log_le_log (zero_lt_one.trans_le h₁) hm
  rw [Real.log_rpow hx] at hu
  have h2 : 1+Real.log (top C M) ≤ 3*Real.log x := by linarith only [hlog,hu]
  refine (sum_norm_sq_le_of_divisor_power_bound α (top C M) k W ((Real.log x)^k)
    hW (by positivity) (top_support hc (zero_lt_one.trans_le hM) h)
    (fun n hn => (h n hn).2.2)).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left htop.2.1 (by positivity))
    (pow_le_pow_left₀ (by positivity) h2 _) (by positivity) (by positivity)

#print axioms log_power
#print axioms diagonal_scale
#print axioms log_factor
#print axioms diagonal_envelope
#print axioms cap_level
#print axioms long_energy
#print axioms PrimeGap186.sum_norm_sq_le_of_divisor_power_bound
end PrimeGap37.PeriodFront.Outer



import Target168PeriodFrontOuterTerms

/-! target168_periodfront_outer.md §6.
Everything inside the square except the signed nonzero Fourier series. -/
noncomputable section
open Finset Filter PrimeGap186
open scoped SchwartzMap FourierTransform
namespace PrimeGap37.PeriodFront.Outer
open Opening

def high (S : Finset (ℕ × ℕ)) (β : ℕ →₀ ℂ) (z : ℕ × ℕ → ℂ)
    (M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a b : ℕ) :=
  ∑' h : ℤ, if h=0 then 0 else contrast (away S β z M ψ a h) a b

def axisConstant (ψ : 𝓢(ℝ,ℂ)) (C : ℝ) := 4+‖(𝓕 ψ) 0‖*(C+1)^2
def logLoss (k : ℕ) : ℕ := 2*k+(2^(2*k)-1)
def longConstant (W C : ℝ) (k : ℕ) := W^2 * (C+1) * 3^(2^(2*k)-1:ℕ)

theorem contrast_bound {f : ℕ → ℕ → ℂ} {E : ℝ}
    (h : ∀ i j, ‖f i j‖ ≤ E) (a b : ℕ) :
    ‖contrast f a b‖ ≤ 4*E := by
  unfold contrast
  calc
    _ ≤ ‖f a a-f a b-f b a‖ + ‖f b b‖ := norm_add_le _ _
    _ ≤ ‖f a a-f a b‖ + ‖f b a‖ + ‖f b b‖ :=
      add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ‖f a a‖ + ‖f a b‖ + ‖f b a‖ + ‖f b b‖ :=
      add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
    _ ≤ _ := by linarith only [h a a,h a b,h b a,h b b]

theorem long_sq {x M c C W : ℝ} {k : ℕ} {α : ℕ →₀ ℂ}
    (hc : 0<c) (hC : 1≤C) (hW : 0≤W) (hlog : 1≤Real.log x)
    (hM : 1≤M) (hm : (top C M:ℝ) ≤ x^(2:ℝ)) (hx : 0<x)
    (h : supported x M c C W k α) :
    (∑ m ∈ α.support, ‖α m‖^2) ≤ longConstant W C k * M * (Real.log x)^(logLoss k) := by
  refine (long_energy hc hC hW hlog hM hm hx h).trans_eq ?_
  unfold longConstant logLoss
  rw [pow_add,mul_pow (3:ℝ),Nat.mul_comm 2 k,pow_mul]
  ring

theorem square_bound {c C W B : ℝ} (k : ℕ) (hc : 0<c) (hC : 1≤C) (hW : 0≤W)
    (hB : 0≤B) (A : ℝ) :
    ∀ᶠ x : ℕ in atTop,
      ∀ (M N : ℝ) (α β : ℕ →₀ ℂ) (φ : ℝ → ℝ) (ψ : 𝓢(ℝ,ℂ)) (R : ℕ) (S : Finset (ℕ × ℕ)),
      valid x M N c C W k α β → (∀ t, |φ t| ≤ B) →
      HasCompactSupport ψ →
      sampled (longSupport M (C+1)) (longWeight M φ) M ψ →
      0 < ∑ m ∈ longSupport M (C+1), longWeight M φ m →
      0<R → S.Nonempty → (∀ p ∈ S, Bounds x N p) → (∀ p ∈ S, R ≤ p.2 ∧ p.2 ≤ 2*R) →
      ∀ z : ℕ × ℕ → ℂ, (∀ p ∈ S, ‖z p‖ = 1) →
      ∀ G a b : ℕ, 0 < G → a.Coprime G → b.Coprime G → (∀ p ∈ S, p.1*p.2∣G) →
        (contrast (mixedCorrelation (longSupport M (C+1)) (longWeight M φ) S β z a) a b).re ≤
          axisConstant ψ C * (M*N^2/R)*(Real.log x)^(-A) + ‖high S β z M ψ a b‖ := by
  filter_upwards [asymptotic_scales C,diagonal_saving k hc hC hW hB A,
    zero_saving k hc hC hW A] with x hx h₁ h₂
  intro M N α β φ ψ R S hd hφ hψ hs hw hR hS hb hbox z hz G a b hG ha hbb hg
  have hr := r_saving hS hb hbox
  have d := h₁ M N α β φ R S hd hφ hR hr hb z hz
  have hunit : (a*a*b).Coprime G := (ha.mul_left ha).mul_left hbb
  have t := h₂ M N α β φ ψ R S hd hw hR hr hb hbox z hz a b
    (fun p hp => hunit.of_dvd_right (hg p hp))
  have h1 : (1:ℝ)<x := by exact_mod_cast hx.1
  have hm := zero_lt_one.trans_le (top_pair h1.le hC hx.2.1 hd).1
  have hcop : ∀ p ∈ S, p.1.Coprime p.2 ∧ p.1*p.2∣G :=
    fun p hp => ⟨(hb p hp).centre.2.2.2.2,hg p hp⟩
  rw [signed_split hG ha hbb hcop hm hψ hs β z,Complex.add_re,Complex.add_re]
  unfold axisConstant high
  have hdi := (Complex.re_le_norm _).trans (contrast_bound (d a) a b)
  have hze := (Complex.re_le_norm _).trans t
  exact add_le_add ((add_le_add hdi hze).trans_eq (by ring)) (Complex.re_le_norm _)

theorem sqrt_split {u v : ℝ} (hu : 0≤u) (hv : 0≤v) :
    Real.sqrt (u+v) ≤ Real.sqrt u + Real.sqrt v := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  nlinarith only [Real.sq_sqrt hu,Real.sq_sqrt hv,
    mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]

theorem square_root {x M N R L C H Q E Z r J : ℝ} {P : ℕ} (A : ℝ)
    (hm : 0<M) (hn : 0<N) (hr : 0<R) (hl : 0<L)
    (hh : 0≤H) (hq : 0≤Q) (he : 0≤E) (hr' : 0≤r) (hj : 0≤J)
    (hscale : M*N ≤ C*x) (hcard : r ≤ 2*R) (hmean : J ≤ H*M*L^P)
    (hz : Z ≤ Q * (M*N^2/R)*L^(-(2*A+(P:ℝ))) + E) :
    Real.sqrt (r*J*Z) ≤ C*Real.sqrt (2*H*Q)*x/L^A + Real.sqrt (2*H*R*M*L^P*E) := by
  have hc : r*J ≤ 2*H*R*M*L^P :=
    (mul_le_mul hcard hmean hj (by positivity)).trans_eq (by ring)
  have h1 : L^P * L^(-(2*A+(P:ℝ))) = ((L^A)⁻¹)^2 := by
    rw [←Real.rpow_natCast,←Real.rpow_add hl,
      show (P:ℝ)+(-(2*A+(P:ℝ)))=(-A)*(↑(2:ℕ):ℝ) by push_cast; ring,
      Real.rpow_mul_natCast hl.le,Real.rpow_neg hl.le]
  have h2 : 2*H*R*M*L^P*(Q*(M*N^2/R)*L^(-(2*A+(P:ℝ)))) =
      2*H*Q*(M*N/L^A)^2 := by
    calc
      _ = 2*H*Q*(M*N)^2*(L^P*L^(-(2*A+(P:ℝ)))) := by field_simp
      _ = _ := by rw [h1,div_eq_mul_inv,mul_pow]; ring
  have h3 := (mul_le_mul_of_nonneg_left hz (mul_nonneg hr' hj)).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [mul_add,h2] at h3
  refine (Real.sqrt_le_sqrt h3).trans ((sqrt_split (by positivity) (by positivity)).trans ?_)
  rw [Real.sqrt_mul (by positivity : 0≤2*H*Q),Real.sqrt_sq (by positivity)]
  exact add_le_add ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hscale
    (by positivity : 0≤L^A)) (Real.sqrt_nonneg (2*H*Q))).trans_eq (by ring)) le_rfl

#print axioms contrast_bound
#print axioms long_sq
#print axioms square_bound
#print axioms sqrt_split
#print axioms square_root
end PrimeGap37.PeriodFront.Outer



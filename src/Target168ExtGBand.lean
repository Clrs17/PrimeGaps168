import Target168PeriodFrontPhysical

/-! research/dhl37/target168_periodfront_bilinear.md §6 and
research/dhl37/target168_periodfront_window.md §§13-14.

For one fixed group (s1,s2,w,w', the line number, r0,E1,E2,e and the class
d mod ce) this file gives the exact equality from the expanded, truncated,
nonzero-frequency part of the second Poisson sum to `Window.complete_profile`,
and then the finite-band constant form of bilinear (10).  The original modulus
weight, the two long-side and the one short-side Fourier weights and the
non-unit mask gcd(|B|,E*M*d)=E are all retained.  Nothing here assumes
(k,M*d)=1. -/

noncomputable section
open Finset PrimeGap182Audit
open scoped SchwartzMap FourierTransform ComplexConjugate
namespace PrimeGap37.ExtG
open PrimeGap37.PeriodFront PrimeGap37.PeriodFront.Window

/-! ### The real determinant coefficients and the three Poisson scales -/

/-- a = w'/g with g = (w,w'), the first reduced determinant coefficient. -/
def detA (w w' : ℕ) : ℕ := w' / Nat.gcd w w'

/-- b = w/g with g = (w,w'), the second reduced determinant coefficient. -/
def detB (w w' : ℕ) : ℕ := w / Nat.gcd w w'

theorem detA_coprime_detB {w w' : ℕ} (hw : 0 < w) : (detA w w').Coprime (detB w w') := by
  have hgw : Nat.gcd w w' ∣ w := Nat.gcd_dvd_left w w'
  have hgw' : Nat.gcd w w' ∣ w' := Nat.gcd_dvd_right w w'
  have hg : 0 < Nat.gcd w w' := Nat.pos_of_dvd_of_pos hgw hw
  show Nat.gcd (w' / Nat.gcd w w') (w / Nat.gcd w w') = 1
  rw [Nat.gcd_div hgw' hgw, Nat.gcd_comm w' w, Nat.div_self hg]

theorem detB_pos {w w' : ℕ} (hw : 0 < w) : 0 < detB w w' := by
  have hgw : Nat.gcd w w' ∣ w := Nat.gcd_dvd_left w w'
  have hg : 0 < Nat.gcd w w' := Nat.pos_of_dvd_of_pos hgw hw
  exact Nat.div_pos (Nat.le_of_dvd hw hgw) hg

/-- Long-side Poisson scale M_*/(r0 E1 c s1 s2 w D') of window §13,
with the peeled scale D' = D/E1 of bilinear §6. -/
def longScale (Mlong : ℝ) (r₀ E₁ c s₁ s₂ w D' : ℝ) : ℝ :=
  Mlong / (r₀ * E₁ * c * s₁ * s₂ * w * D')

/-- Short-side Poisson scale N/(c e M D'). -/
def shortScale (N ce M D' : ℝ) : ℝ := N / (ce * M * D')

/-! ### The second-Poisson prefactor as a modulus weight -/

/-- The real factor N/(ce*sqrt(M d)) of the second Poisson step, lifted to C. -/
def bandFactor (N : ℝ) (ce M d : ℕ) : ℂ :=
  ((N / ((ce:ℝ) * Real.sqrt ((M*d:ℕ):ℝ)) : ℝ) : ℂ)

/-- The factor N/(c e sqrt(M d)) of the second Poisson step, absorbed into the
original modulus weight so that the remaining object is `complete_profile`. -/
def bandWeight (N : ℝ) (M c e : ℕ) (m : ∀ d, ZMod d → ℂ) (d : ℕ) (x : ZMod d) : ℂ :=
  m d x * bandFactor N (c*e) M d

theorem bandWeight_norm {N B₀ : ℝ} (hN : 0 ≤ N) (hB₀ : 0 ≤ B₀) {M c e d : ℕ}
    [NeZero (c*e)] [NeZero M] {D' : ℝ} (hD : 0 < D') (hd : D' ≤ (d:ℝ))
    {m : ∀ d, ZMod d → ℂ} {x : ZMod d} (hm : ‖m d x‖ ≤ B₀) :
    ‖bandWeight N M c e m d x‖ ≤ B₀ * N / (((c*e:ℕ):ℝ) * Real.sqrt ((M:ℝ) * D')) := by
  have hdpos : 0 < d := Nat.cast_pos.mp (lt_of_lt_of_le hD hd)
  have hce : 0 < ((c*e:ℕ):ℝ) := Nat.cast_pos.mpr (NeZero.pos (c*e))
  have hMd : 0 < (M:ℝ) * D' := mul_pos (Nat.cast_pos.mpr (NeZero.pos M)) hD
  have hMdr : 0 < ((M*d:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (NeZero.pos M) hdpos
  have hden1 : 0 < ((c*e:ℕ):ℝ) * Real.sqrt ((M:ℝ) * D') :=
    mul_pos hce (Real.sqrt_pos.mpr hMd)
  have hden2 : 0 < ((c*e:ℕ):ℝ) * Real.sqrt ((M*d:ℕ):ℝ) :=
    mul_pos hce (Real.sqrt_pos.mpr hMdr)
  rw [bandWeight, bandFactor, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hN (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)))]
  have hle : ((c*e:ℕ):ℝ) * Real.sqrt ((M:ℝ) * D') ≤
      ((c*e:ℕ):ℝ) * Real.sqrt ((M*d:ℕ):ℝ) := by
    refine mul_le_mul_of_nonneg_left ?_ hce.le
    refine Real.sqrt_le_sqrt ?_
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg M)
  have hdiv : N / (((c*e:ℕ):ℝ) * Real.sqrt ((M*d:ℕ):ℝ)) ≤
      N / (((c*e:ℕ):ℝ) * Real.sqrt ((M:ℝ) * D')) := by
    rw [div_le_div_iff₀ hden2 hden1]
    exact mul_le_mul_of_nonneg_left hle hN
  calc ‖m d x‖ * (N / (((c*e:ℕ):ℝ) * Real.sqrt ((M*d:ℕ):ℝ)))
      ≤ B₀ * (N / (((c*e:ℕ):ℝ) * Real.sqrt ((M*d:ℕ):ℝ))) :=
        mul_le_mul_of_nonneg_right hm (div_nonneg hN hden2.le)
    _ ≤ B₀ * (N / (((c*e:ℕ):ℝ) * Real.sqrt ((M:ℝ) * D'))) :=
        mul_le_mul_of_nonneg_left hdiv hB₀
    _ = B₀ * N / (((c*e:ℕ):ℝ) * Real.sqrt ((M:ℝ) * D')) := by ring

/-! ### The expanded truncated nonzero-frequency part -/

/-- The expanded second-Poisson sum over one fixed group, with the actual
short-side argument kN/(ceMd), the two long-side Fourier weights at the scale
D'/d and the original non-unit mask gcd(|B|,E*M*d)=E. -/
def expandedBand (M c e E : ℕ) [NeZero (c*e)] (n₀ : ZMod (c*e)) (A ρ : Points)
    (U : Finset ℕ) (a b : ℕ) (F : Finset Triple) (v : Triple → ℂ)
    (m : ∀ d, ZMod d → ℂ) (N D' : ℝ) (ψ χ : 𝓢(ℝ,ℂ)) (r s : ℝ) : ℂ :=
  ∑ d ∈ U, ∑ t ∈ F, if (det b a t).natAbs.gcd (E*(M*d)) = E then
    (m d (value b a E t) * bandFactor N (c*e) M d *
      (𝓕 χ) (((t.2:ℝ)*N) / (((c*e:ℕ):ℝ) * (M:ℝ) * (d:ℝ)))) *
      completed M d c e E n₀ A ρ (det b a t) t.2 *
      (v t * ((𝓕 ψ) (r*(t.1.1:ℝ)*(D'/(d:ℝ))) *
              conj ((𝓕 ψ) (s*(t.1.2:ℝ)*(D'/(d:ℝ))))))
  else 0

/-- Exact identification with `Window.complete_profile`: the short-side scale
lambda3 = N/(ceMD') evaluated at D'/d is the actual Poisson argument kN/(ceMd). -/
theorem expandedBand_eq_complete_profile {M c e E : ℕ} [NeZero (c*e)] [NeZero M]
    (n₀ : ZMod (c*e)) (A ρ : Points) (U : Finset ℕ) (hd : ∀ d ∈ U, 0 < d)
    (a b : ℕ) (F : Finset Triple) (v : Triple → ℂ) (m : ∀ d, ZMod d → ℂ)
    {N D' : ℝ} (hD : 0 < D') (ψ χ : 𝓢(ℝ,ℂ)) (r s : ℝ) :
    expandedBand M c e E n₀ A ρ U a b F v m N D' ψ χ r s =
      complete_profile M c e E n₀ A ρ U a b F v (bandWeight N M c e m) D' ψ χ r s
        (shortScale N ((c*e:ℕ):ℝ) (M:ℝ) D') := by
  rw [expandedBand, complete_profile]
  refine sum_congr rfl fun d hd' => sum_congr rfl fun t _ => ?_
  split_ifs with h
  · have hk : ((t.2:ℝ)*N) / (((c*e:ℕ):ℝ) * (M:ℝ) * (d:ℝ)) =
        shortScale N ((c*e:ℕ):ℝ) (M:ℝ) D' * (t.2:ℝ) * (D'/(d:ℝ)) := by
      unfold shortScale
      have hce : ((c*e:ℕ):ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne (c*e))
      have hM : (M:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne M)
      have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast (hd d hd').ne'
      have hD0 : D' ≠ 0 := hD.ne'
      field_simp
    rw [profile, ← hk]
    simp only [bandWeight, bandFactor]
    ring
  · rfl

/-- The truncated nonzero-frequency support 0 < |k| <= K0. -/
def truncSupport (K₀ : ℕ) (F : Finset Triple) : Finset Triple :=
  F.filter (fun t => t.2 ≠ 0 ∧ |t.2| ≤ K₀)

/-- On the real three-frequency support the truncation is exact: `freq_box`
already contains k != 0, B != 0 and |k| <= K0. -/
theorem truncSupport_eq {a b H K₀ : ℕ} {F : Finset Triple}
    (hF : ∀ t ∈ F, freq_box a b H K₀ t) : truncSupport K₀ F = F := by
  ext t
  simp only [truncSupport, mem_filter]
  exact ⟨fun h => h.1, fun h => ⟨h, (hF t h).2.2.1, (hF t h).2.2.2.2.2.2⟩⟩

theorem expandedBand_trunc {M c e E : ℕ} [NeZero (c*e)]
    (n₀ : ZMod (c*e)) (A ρ : Points) (U : Finset ℕ)
    {a b H K₀ : ℕ} (F : Finset Triple) (hF : ∀ t ∈ F, freq_box a b H K₀ t)
    (v : Triple → ℂ) (m : ∀ d, ZMod d → ℂ) (N D' : ℝ)
    (ψ χ : 𝓢(ℝ,ℂ)) (r s : ℝ) :
    expandedBand M c e E n₀ A ρ U a b (truncSupport K₀ F) v m N D' ψ χ r s =
      expandedBand M c e E n₀ A ρ U a b F v m N D' ψ χ r s := by
  rw [truncSupport_eq hF]

/-- Both sums of the band are finite, so the order of the d- and t-sums may be
taken before or after the truncation of the k-support. -/
theorem expandedBand_sum_comm {M c e E : ℕ} [NeZero (c*e)] (n₀ : ZMod (c*e))
    (A ρ : Points) (U : Finset ℕ) (a b : ℕ) (F : Finset Triple) (v : Triple → ℂ)
    (m : ∀ d, ZMod d → ℂ) (N D' : ℝ) (ψ χ : 𝓢(ℝ,ℂ)) (r s : ℝ) :
    expandedBand M c e E n₀ A ρ U a b F v m N D' ψ χ r s =
      ∑ t ∈ F, ∑ d ∈ U, if (det b a t).natAbs.gcd (E*(M*d)) = E then
        (m d (value b a E t) * bandFactor N (c*e) M d *
          (𝓕 χ) (((t.2:ℝ)*N) / (((c*e:ℕ):ℝ) * (M:ℝ) * (d:ℝ)))) *
          completed M d c e E n₀ A ρ (det b a t) t.2 *
          (v t * ((𝓕 ψ) (r*(t.1.1:ℝ)*(D'/(d:ℝ))) *
                  conj ((𝓕 ψ) (s*(t.1.2:ℝ)*(D'/(d:ℝ))))))
      else 0 := by
  rw [expandedBand, sum_comm]

/-! ### The three terms of the window, in the form of bilinear (10) -/

theorem sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a+b) ≤ Real.sqrt a + Real.sqrt b := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Real.sq_sqrt (by positivity)]
  have h : (Real.sqrt a + Real.sqrt b)^2 = a + 2*(Real.sqrt a*Real.sqrt b) + b := by
    calc (Real.sqrt a + Real.sqrt b)^2
        = Real.sqrt a^2 + 2*(Real.sqrt a*Real.sqrt b) + Real.sqrt b^2 := by ring
      _ = a + 2*(Real.sqrt a*Real.sqrt b) + b := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
  rw [h]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- The three window terms D', X*sqrt(M)/D' and sqrt(M) are all kept. -/
theorem three_terms {D' X M : ℝ} (hD : 0 < D') (hX : 0 < X) (hM : 0 < M) :
    Real.sqrt (D'+X*Real.sqrt M/D'+Real.sqrt M) ≤
      Real.sqrt D' + Real.sqrt X*Real.sqrt (Real.sqrt M)/Real.sqrt D' +
        Real.sqrt (Real.sqrt M) := by
  have h1 : Real.sqrt (D'+X*Real.sqrt M/D'+Real.sqrt M) ≤
      Real.sqrt (D'+X*Real.sqrt M/D') + Real.sqrt (Real.sqrt M) :=
    sqrt_add_le (by positivity) (Real.sqrt_nonneg M)
  have h2 : Real.sqrt (D'+X*Real.sqrt M/D') ≤
      Real.sqrt D' + Real.sqrt (X*Real.sqrt M/D') :=
    sqrt_add_le (by positivity) (by positivity)
  have h3 : Real.sqrt (X*Real.sqrt M/D') = Real.sqrt X*Real.sqrt (Real.sqrt M)/Real.sqrt D' := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hX.le]
  linarith

theorem three_term_shape {D' X M : ℝ} (hD : 0 < D') (hX : 0 < X) (hM : 0 < M) :
    Real.sqrt (D'+X*Real.sqrt M/D'+Real.sqrt M) ≤
      Real.sqrt X*(Real.sqrt (D'/X) + Real.sqrt (Real.sqrt M)/Real.sqrt D' +
        Real.sqrt (Real.sqrt M)/Real.sqrt X) := by
  have h1 := three_terms hD hX hM
  have hx : Real.sqrt X ≠ 0 := (Real.sqrt_pos.mpr hX).ne'
  have t1 : Real.sqrt X * Real.sqrt (D'/X) = Real.sqrt D' := by
    rw [← Real.sqrt_mul hX.le, mul_div_cancel₀ _ hX.ne']
  have t2 : Real.sqrt X * (Real.sqrt (Real.sqrt M)/Real.sqrt D') =
      Real.sqrt X*Real.sqrt (Real.sqrt M)/Real.sqrt D' := by ring
  have t3 : Real.sqrt X * (Real.sqrt (Real.sqrt M)/Real.sqrt X) = Real.sqrt (Real.sqrt M) :=
    mul_div_cancel₀ _ hx
  calc Real.sqrt (D'+X*Real.sqrt M/D'+Real.sqrt M)
      ≤ Real.sqrt D' + Real.sqrt X*Real.sqrt (Real.sqrt M)/Real.sqrt D' +
          Real.sqrt (Real.sqrt M) := h1
    _ = Real.sqrt X*(Real.sqrt (D'/X) + Real.sqrt (Real.sqrt M)/Real.sqrt D' +
          Real.sqrt (Real.sqrt M)/Real.sqrt X) := by
        simp only [mul_add]
        rw [t1, t2, t3]

/-! ### The finite-band constant form of bilinear §6 (10) -/

set_option maxHeartbeats 1000000 in
/-- The single-window bound for one fixed group, in the form of bilinear (10):
the prefactor N/(ce*sqrt(M D')) = sqrt(M D')/T' is kept as the modulus weight
bound, and the three terms sqrt(D'/X), M^(1/4)/sqrt(D') and M^(1/4)/sqrt(X) are
all retained.  The rank-four incidence bound is an explicit hypothesis. -/
theorem band_window (hK : AllIncidenceRankFourBounds) (ε : ℝ) (hε : 0 < ε) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (M : ℕ) [NeZero M], Squarefree M →
      ∀ (d₀ c e E : ℕ) [NeZero (c*e)], 0 < E → e ∣ E →
      ∀ (n₀ : ZMod (c*e)) (A ρ : Points) (D' X : ℝ), 0 < D' → 0 < X → 2*X < M →
      ∀ (U : Finset ℕ), (∀ d ∈ U, Squarefree (E*(M*d)) ∧ c.Coprime (E*(M*d)) ∧
          d ≡ d₀ [MOD c*e] ∧ D' ≤ d ∧ (d:ℝ) ≤ 2*D') →
      (∀ d ∈ U, ∀ p ∈ (M*d).primeFactors, IsUnit (A p)) →
      ∀ (w w' H K₀ : ℕ), 0 < w → 0 < w' →
          ((detA w w':ℝ)+detB w w')*H*K₀ ≤ E*X →
      ∀ (F : Finset Triple), (∀ t ∈ F, freq_box (detA w w') (detB w w') H K₀ t) →
      ∀ (v : Triple → ℂ) (V : ℝ), 0 ≤ V → (∀ t ∈ F, ‖v t‖ ≤ V) →
      ∀ (N B₀ : ℝ), 0 ≤ N → 0 ≤ B₀ → ∀ (m : ∀ d, ZMod d → ℂ),
        (∀ d ∈ U, ∀ x, ‖m d x‖ ≤ B₀) →
      ∀ (ψ χ : 𝓢(ℝ,ℂ)) (r s : ℝ),
      ‖expandedBand M c e E n₀ A ρ U (detA w w') (detB w w') F v m N D' ψ χ r s‖ ≤
        (5*(cap ψ χ)^3/2) * Real.sqrt C₀ * Real.sqrt ((M:ℝ)^ε) * D' *
          (B₀*N/(((c*e:ℕ):ℝ)*Real.sqrt ((M:ℝ)*D'))) *
          V * ((2*H/detB w w'+1:ℕ):ℝ) * X *
          (Real.sqrt (D'/X) + Real.sqrt (Real.sqrt M)/Real.sqrt D' +
            Real.sqrt (Real.sqrt M)/Real.sqrt X) := by
  obtain ⟨C₀,hC,h⟩ := physical_window hK ε hε
  refine ⟨C₀,hC,?_⟩
  intro M _ hM d₀ c e E _ hE he n₀ A ρ D' X hD hX hq U hu hA w w' H K₀ hw hw' hX'
    F hF v V hV hv N B₀ hN hB₀ m hm ψ χ r s
  have hab : (detA w w').Coprime (detB w w') := detA_coprime_detB hw
  have hb : 0 < detB w w' := detB_pos hw
  have hdU : ∀ d ∈ U, 0 < d := fun d hd =>
    Nat.cast_pos.mp (lt_of_lt_of_le hD (hu d hd).2.2.2.1)
  have hMpos : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hTpos : 0 ≤ D'+X*Real.sqrt M/D'+Real.sqrt M := by
    have : 0 ≤ X*Real.sqrt M/D' := by positivity
    positivity
  have hcap : 0 ≤ cap ψ χ := by
    have := (cap_bounds ψ χ).1
    linarith
  have hce' : 0 < ((c*e:ℕ):ℝ) := Nat.cast_pos.mpr (NeZero.pos (c*e))
  have hden' : 0 < ((c*e:ℕ):ℝ) * Real.sqrt ((M:ℝ)*D') :=
    mul_pos hce' (Real.sqrt_pos.mpr (mul_pos hMpos hD))
  have hBw : ∀ d ∈ U, ∀ x, ‖bandWeight N M c e m d x‖ ≤
      B₀*N/(((c*e:ℕ):ℝ)*Real.sqrt ((M:ℝ)*D')) :=
    fun d hd x => bandWeight_norm hN hB₀ hD (hu d hd).2.2.2.1 (hm d hd x)
  have hmain := h M hM d₀ c e E hE he n₀ A ρ D' X hD hX hq U hu hA
    (detA w w') (detB w w') H K₀ hab hb hX' F hF v V hV hv
    (B₀*N/(((c*e:ℕ):ℝ)*Real.sqrt ((M:ℝ)*D'))) (bandWeight N M c e m) hBw ψ χ r s
    (shortScale N ((c*e:ℕ):ℝ) (M:ℝ) D')
  rw [← expandedBand_eq_complete_profile n₀ A ρ U hdU (detA w w') (detB w w') F v m
    hD ψ χ r s] at hmain
  have hP : ‖expandedBand M c e E n₀ A ρ U (detA w w') (detB w w') F v m N D' ψ χ r s‖ ≤
      (5*(cap ψ χ)^3/2) * Real.sqrt C₀ * Real.sqrt ((M:ℝ)^ε) * D' *
        (B₀*N/(((c*e:ℕ):ℝ)*Real.sqrt ((M:ℝ)*D'))) *
        Real.sqrt (D'+X*Real.sqrt M/D'+Real.sqrt M) * V *
        ((2*H/detB w w'+1:ℕ):ℝ) * Real.sqrt X := by
    have hsq : ‖expandedBand M c e E n₀ A ρ U (detA w w') (detB w w') F v m N D' ψ χ r s‖^2 ≤
        ((5*(cap ψ χ)^3/2) * Real.sqrt C₀ * Real.sqrt ((M:ℝ)^ε) * D' *
          (B₀*N/(((c*e:ℕ):ℝ)*Real.sqrt ((M:ℝ)*D'))) *
          Real.sqrt (D'+X*Real.sqrt M/D'+Real.sqrt M) * V *
          ((2*H/detB w w'+1:ℕ):ℝ) * Real.sqrt X)^2 := by
      refine hmain.trans (le_of_eq ?_)
      simp only [mul_pow, Real.sq_sqrt hC.le,
        Real.sq_sqrt (Real.rpow_nonneg (Nat.cast_nonneg M) ε),
        Real.sq_sqrt hTpos, Real.sq_sqrt hX.le]
      ring
    exact le_of_sq_le_sq hsq (by positivity)
  have hnn : 0 ≤ (5*(cap ψ χ)^3/2) * Real.sqrt C₀ * Real.sqrt ((M:ℝ)^ε) * D' *
      (B₀*N/(((c*e:ℕ):ℝ)*Real.sqrt ((M:ℝ)*D'))) * V * ((2*H/detB w w'+1:ℕ):ℝ) := by
    positivity
  calc ‖expandedBand M c e E n₀ A ρ U (detA w w') (detB w w') F v m N D' ψ χ r s‖
      ≤ (5*(cap ψ χ)^3/2) * Real.sqrt C₀ * Real.sqrt ((M:ℝ)^ε) * D' *
          (B₀*N/(((c*e:ℕ):ℝ)*Real.sqrt ((M:ℝ)*D'))) *
          Real.sqrt (D'+X*Real.sqrt M/D'+Real.sqrt M) * V *
          ((2*H/detB w w'+1:ℕ):ℝ) * Real.sqrt X := hP
    _ = ((5*(cap ψ χ)^3/2) * Real.sqrt C₀ * Real.sqrt ((M:ℝ)^ε) * D' *
          (B₀*N/(((c*e:ℕ):ℝ)*Real.sqrt ((M:ℝ)*D'))) * V *
          ((2*H/detB w w'+1:ℕ):ℝ)) *
          (Real.sqrt X * Real.sqrt (D'+X*Real.sqrt M/D'+Real.sqrt M)) := by ring
    _ ≤ ((5*(cap ψ χ)^3/2) * Real.sqrt C₀ * Real.sqrt ((M:ℝ)^ε) * D' *
          (B₀*N/(((c*e:ℕ):ℝ)*Real.sqrt ((M:ℝ)*D'))) * V *
          ((2*H/detB w w'+1:ℕ):ℝ)) *
          (Real.sqrt X * (Real.sqrt X * (Real.sqrt (D'/X) +
            Real.sqrt (Real.sqrt M)/Real.sqrt D' +
            Real.sqrt (Real.sqrt M)/Real.sqrt X))) := by
        refine mul_le_mul_of_nonneg_left ?_ hnn
        exact mul_le_mul_of_nonneg_left (three_term_shape hD hX hMpos) (Real.sqrt_nonneg X)
    _ = ((5*(cap ψ χ)^3/2) * Real.sqrt C₀ * Real.sqrt ((M:ℝ)^ε) * D' *
          (B₀*N/(((c*e:ℕ):ℝ)*Real.sqrt ((M:ℝ)*D'))) * V *
          ((2*H/detB w w'+1:ℕ):ℝ)) * (X *
          (Real.sqrt (D'/X) + Real.sqrt (Real.sqrt M)/Real.sqrt D' +
            Real.sqrt (Real.sqrt M)/Real.sqrt X)) := by
        rw [← mul_assoc (Real.sqrt X), Real.mul_self_sqrt hX.le]
    _ = (5*(cap ψ χ)^3/2) * Real.sqrt C₀ * Real.sqrt ((M:ℝ)^ε) * D' *
          (B₀*N/(((c*e:ℕ):ℝ)*Real.sqrt ((M:ℝ)*D'))) *
          V * ((2*H/detB w w'+1:ℕ):ℝ) * X *
          (Real.sqrt (D'/X) + Real.sqrt (Real.sqrt M)/Real.sqrt D' +
            Real.sqrt (Real.sqrt M)/Real.sqrt X) := by ring

#print axioms detA_coprime_detB
#print axioms detB_pos
#print axioms bandWeight_norm
#print axioms expandedBand_eq_complete_profile
#print axioms truncSupport_eq
#print axioms expandedBand_trunc
#print axioms expandedBand_sum_comm
#print axioms three_terms
#print axioms three_term_shape
#print axioms band_window
#print axioms PrimeGap37.PeriodFront.Window.physical_window
end PrimeGap37.ExtG

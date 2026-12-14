import Target168MovingFarey

/-!
The Poisson step in §1 of research/dhl38/target168_moving_farey.md.
In F the second coordinate j/N is already fixed. No estimate for
the exceptional-modulus angular sum is assumed.
-/
noncomputable section

open MeasureTheory
open scoped FourierTransform ContDiff
namespace PrimeGap37.MovingFarey

def wave (t : ℝ) : ℂ := (Real.fourierChar t : ℂ)

theorem wave_add (s t : ℝ) : wave (s+t) = wave s * wave t := by
  simp only [wave,AddChar.map_add_eq_mul,Circle.coe_mul]

theorem wave_integer (k : ℤ) : wave k = 1 := by
  rw [wave,Real.fourierChar_apply,← Complex.exp_int_mul_two_pi_mul_I k]
  push_cast
  congr 1
  ring

def residueWave (e n : ℤ) : ℂ := wave ((n:ℝ)/e)

theorem residueWave_mod {e s t : ℤ} (he : e ≠ 0) (h : s ≡ t [ZMOD e]) :
    residueWave e s = residueWave e t := by
  obtain ⟨k,hk⟩ := h.dvd
  have h₀ : (e:ℝ) ≠ 0 := by exact_mod_cast he
  have ht : (t:ℝ)-s = (e:ℝ)*k := by exact_mod_cast hk
  have hur : (t:ℝ)/e = s/e+(k:ℝ) := by
    field_simp
    linarith
  rw [residueWave,residueWave,hur,wave_add,wave_integer,mul_one]

def input (F : ℝ → ℂ) (σ δ : ℝ) (t : ℝ) : ℂ := wave (δ*t)*F (σ*t)

theorem input_smooth (F : ℝ → ℂ) (hg : ContDiff ℝ ∞ F) (σ δ : ℝ) :
    ContDiff ℝ ∞ (input F σ δ) := by
  apply ContDiff.mul
  · simp only [wave,Real.fourierChar_apply]
    have h : ContDiff ℝ ∞ (fun x : ℝ => ((2 * Real.pi * (δ*x) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_const.mul contDiff_id))
    fun_prop
  · exact hg.comp (contDiff_const.mul contDiff_id)

theorem input_compact (F : ℝ → ℂ) (hf : HasCompactSupport F) {σ : ℝ} (hσ : σ ≠ 0)
    (δ : ℝ) : HasCompactSupport (input F σ δ) := by
  exact (hf.comp_homeomorph (Homeomorph.mulLeft₀ σ hσ)).mul_left
    (f:=fun t => wave (δ*t))

theorem input_fourier (F : ℝ → ℂ) {σ : ℝ} (hσ : 0 < σ) (δ t : ℝ) :
    𝓕 (input F σ δ) t = (σ⁻¹:ℝ) • 𝓕 F ((t-δ)/σ) := by
  rw [Real.fourier_real_eq,Real.fourier_real_eq]
  conv_rhs => rw [← abs_of_pos (inv_pos.mpr hσ),← Measure.integral_comp_mul_left]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Circle.smul_def,smul_eq_mul,input,← mul_assoc]
  change wave (-(x*t)) * wave (δ*x) * F (σ*x) = wave (-(σ*x*((t-δ)/σ))) * F (σ*x)
  rw [← wave_add]
  rw [show -(x*t)+δ*x = -(σ*x*((t-δ)/σ)) by field_simp; ring]

theorem scaled_poisson (F : ℝ → ℂ) (hf : HasCompactSupport F) (hg : ContDiff ℝ ∞ F)
    {σ : ℝ} (hσ : 0 < σ) (δ y : ℝ) :
    (∑' m : ℤ, wave (δ*(y+m))*F (σ*(y+m))) =
    ∑' m : ℤ, ((σ⁻¹:ℝ) • 𝓕 F (((m:ℝ)-δ)/σ)) * wave (m*y) := by
  let G := (input_compact F hf hσ.ne' δ).toSchwartzMap (input_smooth F hg σ δ)
  change (∑' m : ℤ, G (y+m)) = _
  rw [G.tsum_eq_tsum_fourier]
  apply tsum_congr
  intro m
  have hu : (fourier m (y:UnitAddCircle)) = wave (m*y) := by
    rw [fourier_coe_apply,wave,Real.fourierChar_apply]
    push_cast
    congr 1
    ring
  rw [hu,SchwartzMap.fourier_coe]
  exact congrArg (· * wave (m*y)) (input_fourier F hσ δ m)

variable {q e j A B c z d b : ℤ}

/-- One actual arithmetic progression, including its cutoff and the additive
twist. The index of every Fourier term is a solution of the shifted congruence. -/
theorem shifted_poisson (F : ℝ → ℂ) (hf : HasCompactSupport F) (hg : ContDiff ℝ ∞ F)
    {U : ℝ} (hU : 0 < U) (hq : 0 < q) (he : 0 < e)
    (hd : q ∣ e*d-1) (hb : e ∣ b*q-1) (hz : q ∣ (j+e*B)*z-A)
    (hu : IsCoprime q (j+e*B)) (H c : ℤ) :
    (∑' l : ℤ, residueWave q ((d*z+H)*(e*l-c*j)) *
        F (((e*l-c*j:ℤ):ℝ)/U)) =
    ∑' x : {x : ℤ // q ∣ (j+e*B)*(x+e*H)+A},
      ((U/(e:ℝ)) • 𝓕 F (((x.1:ℝ)*U)/(e*(q:ℝ)))) * residueWave e (-c*b*j*x.1) := by
  have he' : (0:ℝ) < e := by exact_mod_cast he
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  let δ := (e:ℝ)*((d:ℝ)*z+H)/q
  let y := -(c:ℝ)*j/e
  have hp := scaled_poisson F hf hg (div_pos he' hU) δ y
  refine Eq.trans ?_ (Eq.trans hp ?_)
  · refine tsum_congr fun l => ?_
    unfold residueWave δ y
    push_cast
    congr 2 <;> field_simp <;> ring
  rw [← (modeEquiv hq.ne' hd hz hu H).tsum_eq]
  refine tsum_congr fun m => ?_
  change _ = _ * residueWave e (-c*b*j*freq q e d z H m)
  rw [← residueWave_mod he.ne' (product_phase hb _ _ _ _ _ _),inv_div]
  change _ = (U/(e:ℝ)) • 𝓕 F (((freq q e d z H m:ℤ):ℝ)*U/(e*(q:ℝ))) *
    residueWave e (-c*j*m)
  unfold residueWave δ y freq
  push_cast
  have h₁ : ((m:ℝ)-(e:ℝ)*(d*z+(H:ℝ))/q)/(e/U) =
      ((q:ℝ)*m-e*(d*z+(H:ℝ)))*U/(e*(q:ℝ)) := by field_simp
  have h₂ : (m:ℝ)*(-c*j/(e:ℝ)) = -(c:ℝ)*j*m/e := by ring
  rw [h₁,h₂]

#print axioms wave_add
#print axioms wave_integer
#print axioms residueWave_mod
#print axioms input_smooth
#print axioms input_compact
#print axioms input_fourier
#print axioms scaled_poisson
#print axioms shifted_poisson
end PrimeGap37.MovingFarey
